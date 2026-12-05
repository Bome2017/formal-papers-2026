module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: M. F. P. ten Eikelder, A. Brunk, "Symmetric
   structure-preserving discretization of N-phase incompressible fluid mixtures with arbitrary
   density ratios", arXiv:2606.12256, https://arxiv.org/abs/2606.12256. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.EllipticBoundarySystems.VectorSobolev
public import PaperLib.Analysis.NonlinearParabolicRegularity.SmoothDomainTrace
public import PaperLib.NumericalAnalysis.FiniteElement.SimplexLattice
public import Mathlib.Algebra.Ring.Periodic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.OpenPos

/-!
# Discrete Time Grid, Discrete Calculus Identities, Conforming Lagrange Spaces, and Sobolev IBP

This module formalizes the time-discretization primitives, discrete chain-rule and quadratic
identities, continuous `H¹(Ω) ∩ C⁰(cl Ω)` and conforming `P_k` Lagrange finite element spaces,
zero-mean scalar pressure spaces, and `H¹` / periodic Gauss--Green integration-by-parts identities
for the N-phase Navier--Stokes--Cahn--Hilliard scheme (Section 4.1--4.2, standard Lean axioms).

## Main declarations

* Time grid and discrete derivatives: `gridTime`, `discreteDeriv`, `timeAvgPartialPsi0`,
  `timeAvgPartialPsi0_eq_timeIntegral`, `sum_timeAvgPartialPsi0_mul_discreteDeriv`,
  `setIntegral_sum_timeAvgPartialPsi0_mul_discreteDeriv`, `discreteDeriv_kinetic_identity`,
  `discreteDeriv_symm_quadratic_identity`.
* Continuous and conforming finite element spaces: `h1ContinuousSubmodule`, `continuousRep`,
  `coordW1p`, `continuousRep_eq_zero_of_integral_sq_eq_zero`, `lagrangeSpace`,
  `zeroMeanScalarSubmodule`, `vectorLagrangeSubmodule`.
* Sobolev and periodic integration by parts: `ibp_sobolevDivL_w1p`,
  `ibp_zeroNormalFlux_of_smoothDomain`, `smoothDomainZeroNormalSubmodule`,
  `ibp_zeroNormalFlux_smoothDomainZeroNormalSubmodule`, `ibp_zeroNormalFlux_of_periodic`,
  `ibp_zeroNormalFlux_of_periodic_euclidean`.
-/

public section

noncomputable section

open Filter MeasureTheory Set TopologicalSpace
open scoped BigOperators ContDiff ENNReal InnerProductSpace RealInnerProductSpace Topology

namespace Papers.arxiv_2606_12256

/-! ### Section 1: Time Grid, Discrete Derivatives, and Discrete Calculus Identities -/

section TimeDiscretization

/-- Cumulative time node `t^k = ∑_{i < k} τ_i` on a nonuniform time partition `τ : Fin nT → ℝ`.
-/
@[expose]
def gridTime {nT : ℕ} (τ : Fin nT → ℝ) (k : Fin (nT + 1)) : ℝ :=
  ∑ i : Fin nT, if (i : ℕ) < (k : ℕ) then τ i else 0

theorem gridTime_def {nT : ℕ} (τ : Fin nT → ℝ) (k : Fin (nT + 1)) :
    gridTime τ k = ∑ i : Fin nT, if (i : ℕ) < (k : ℕ) then τ i else 0 := rfl

@[simp]
theorem gridTime_zero {nT : ℕ} (τ : Fin nT → ℝ) : gridTime τ 0 = 0 := by
  simp [gridTime_def]

/-- Restriction of `gridTime` to `k.castSucc` sums steps `i < k`. -/
theorem gridTime_castSucc {nT : ℕ} (τ : Fin nT → ℝ) (k : Fin nT) :
    gridTime τ k.castSucc = ∑ i : Fin nT, if i < k then τ i else 0 := by
  rw [gridTime_def]
  exact Finset.sum_congr rfl fun _ _ ↦ rfl

@[simp]
theorem gridTime_succ {nT : ℕ} (τ : Fin nT → ℝ) (k : Fin nT) :
    gridTime τ k.succ = gridTime τ k.castSucc + τ k := by
  rw [gridTime_def, gridTime_def]
  have hterm :
      (fun i : Fin nT ↦ if (i : ℕ) < (k.succ : ℕ) then τ i else 0) =
        fun i : Fin nT ↦ (if (i : ℕ) < (k.castSucc : ℕ) then τ i else 0) +
          (if i = k then τ i else 0) := by
    ext i
    simp only [Fin.val_succ, Fin.val_castSucc, Nat.lt_succ_iff_lt_or_eq]
    by_cases hlt : (i : ℕ) < (k : ℕ)
    · have hne : i ≠ k := fun h ↦ Nat.lt_irrefl _ (h ▸ hlt)
      simp [hlt, hne]
    · by_cases heq : (i : ℕ) = (k : ℕ)
      · have hik : i = k := Fin.ext heq
        simp [hik]
      · have hne : i ≠ k := fun h ↦ heq (congrArg Fin.val h)
        simp [hlt, heq, hne]
  rw [hterm, Finset.sum_add_distrib]
  simp [Finset.sum_ite_eq']

/-- At the final node `Fin.last nT`, `gridTime` equals the total time `∑ i, τ i`. -/
@[simp]
theorem gridTime_last {nT : ℕ} (τ : Fin nT → ℝ) :
    gridTime τ (Fin.last nT) = ∑ i : Fin nT, τ i := by
  rw [gridTime_def]
  exact Finset.sum_congr rfl fun _ _ ↦ by simp

/-- Backward Euler discrete time derivative `d_τ u = τ⁻¹ • (uNext - uPrev)`. -/
@[expose]
def discreteDeriv {V : Type*} [AddCommGroup V] [Module ℝ V] (τ : ℝ) (uPrev uNext : V) : V :=
  τ⁻¹ • (uNext - uPrev)

theorem discreteDeriv_def {V : Type*} [AddCommGroup V] [Module ℝ V] (τ : ℝ) (uPrev uNext : V) :
    discreteDeriv τ uPrev uNext = τ⁻¹ • (uNext - uPrev) := rfl

@[simp]
theorem discreteDeriv_apply {α V : Type*} [AddCommGroup V] [Module ℝ V]
    (τ : ℝ) (uPrev uNext : α → V) (x : α) :
    discreteDeriv τ uPrev uNext x = discreteDeriv τ (uPrev x) (uNext x) := rfl

@[simp]
theorem discreteDeriv_piLp_apply {p : ENNReal} {ι : Type*} {V : ι → Type*}
    [∀ i, AddCommGroup (V i)] [∀ i, Module ℝ (V i)]
    (τ : ℝ) (uPrev uNext : PiLp p V) (i : ι) :
    discreteDeriv τ uPrev uNext i = discreteDeriv τ (uPrev i) (uNext i) := rfl

@[simp]
theorem discreteDeriv_real (τ a b : ℝ) : discreteDeriv τ a b = (b - a) / τ := by
  rw [discreteDeriv_def, smul_eq_mul, mul_comm, div_eq_mul_inv]

/-- Any `ℝ`-linear map commutes with `discreteDeriv`. -/
theorem map_discreteDeriv {V W F : Type*} [AddCommGroup V] [Module ℝ V]
    [AddCommGroup W] [Module ℝ W] [FunLike F V W] [LinearMapClass F ℝ V W]
    (f : F) (τ : ℝ) (uPrev uNext : V) :
    f (discreteDeriv τ uPrev uNext) = discreteDeriv τ (f uPrev) (f uNext) := by
  rw [discreteDeriv_def, map_smul, map_sub, discreteDeriv_def]

/-- Time-averaged partial derivative `∫₀¹ ∂_α ψ₀(φ₀ + u (φ₁ - φ₀)) du` of a scalar potential
`ψ₀ : (Fin N → ℝ) → ℝ`. -/
@[expose]
def timeAvgPartialPsi0 {N : ℕ} (ψ₀ : (Fin N → ℝ) → ℝ) (φ₀ φ₁ : Fin N → ℝ) (α : Fin N) : ℝ :=
  ∫ u in (0 : ℝ)..1, fderiv ℝ ψ₀ (fun β ↦ φ₀ β + u * (φ₁ β - φ₀ β)) (Pi.single α 1)

theorem timeAvgPartialPsi0_def {N : ℕ} (ψ₀ : (Fin N → ℝ) → ℝ) (φ₀ φ₁ : Fin N → ℝ)
    (α : Fin N) :
    timeAvgPartialPsi0 ψ₀ φ₀ φ₁ α =
      ∫ u in (0 : ℝ)..1, fderiv ℝ ψ₀ (fun β ↦ φ₀ β + u * (φ₁ β - φ₀ β)) (Pi.single α 1) :=
  rfl

/-- Reparameterization equivalence between `timeAvgPartialPsi0` and the time average over
`[t₀, t₀ + τ]` along the linear interpolant `φ(s) = (φ₁ - φ₀) * (s - (t₀ + τ)) / τ + φ₁`. -/
theorem timeAvgPartialPsi0_eq_timeIntegral {N : ℕ} (ψ₀ : (Fin N → ℝ) → ℝ)
    (φ₀ φ₁ : Fin N → ℝ) (α : Fin N) {t₀ τ : ℝ} (hτ : τ ≠ 0) :
    timeAvgPartialPsi0 ψ₀ φ₀ φ₁ α =
      (1 / τ) * ∫ s in t₀..(t₀ + τ),
        fderiv ℝ ψ₀ (fun β ↦ (φ₁ β - φ₀ β) * ((s - (t₀ + τ)) / τ) + φ₁ β) (Pi.single α 1) := by
  let g : ℝ → ℝ := fun u ↦
    fderiv ℝ ψ₀ (fun β ↦ φ₀ β + u * (φ₁ β - φ₀ β)) (Pi.single α 1)
  have hlin : ∀ s : ℝ,
      (fun β ↦ (φ₁ β - φ₀ β) * ((s - (t₀ + τ)) / τ) + φ₁ β) =
        fun β ↦ φ₀ β + (τ⁻¹ * s - t₀ / τ) * (φ₁ β - φ₀ β) := fun s ↦ by
    ext β; field_simp [hτ]; ring
  have hsub : (∫ s in t₀..(t₀ + τ), g (τ⁻¹ * s - t₀ / τ)) =
      (τ⁻¹)⁻¹ • ∫ u in (τ⁻¹ * t₀ - t₀ / τ)..(τ⁻¹ * (t₀ + τ) - t₀ / τ), g u :=
    intervalIntegral.integral_comp_mul_sub g (inv_ne_zero hτ) (t₀ / τ)
  have ha : τ⁻¹ * t₀ - t₀ / τ = 0 := by field_simp [hτ]; ring
  have hb : τ⁻¹ * (t₀ + τ) - t₀ / τ = 1 := by field_simp [hτ]; ring
  simp_rw [hlin]
  change timeAvgPartialPsi0 ψ₀ φ₀ φ₁ α = (1 / τ) * ∫ s in t₀..(t₀ + τ), g (τ⁻¹ * s - t₀ / τ)
  rw [hsub, ha, hb, inv_inv, smul_eq_mul, ← mul_assoc, one_div, inv_mul_cancel₀ hτ, one_mul]
  rfl

/-- Discrete chain rule for `timeAvgPartialPsi0`: summing `timeAvgPartialPsi0 ψ₀ φ₀ φ₁ α`
against `discreteDeriv τ (φ₀ α) (φ₁ α)` yields `discreteDeriv τ (ψ₀ φ₀) (ψ₀ φ₁)`. -/
theorem sum_timeAvgPartialPsi0_mul_discreteDeriv {N : ℕ} {ψ₀ : (Fin N → ℝ) → ℝ}
    (hψ₀ : ContDiff ℝ 1 ψ₀) (φ₀ φ₁ : Fin N → ℝ) (τ : ℝ) :
    ∑ α : Fin N, timeAvgPartialPsi0 ψ₀ φ₀ φ₁ α * discreteDeriv τ (φ₀ α) (φ₁ α) =
      discreteDeriv τ (ψ₀ φ₀) (ψ₀ φ₁) := by
  let γ : ℝ → (Fin N → ℝ) := fun u β ↦ φ₀ β + u * (φ₁ β - φ₀ β)
  have hγ_cont : Continuous γ :=
    continuous_pi fun _ ↦ continuous_const.add (continuous_id.mul continuous_const)
  have hγ_deriv : ∀ u : ℝ, HasDerivAt γ (φ₁ - φ₀) u := fun u ↦ by
    have hγ' : γ = fun t ↦ φ₀ + t • (φ₁ - φ₀) := by ext t β; rfl
    rw [hγ']
    simpa using (hasDerivAt_const u φ₀).fun_add ((hasDerivAt_id u).smul_const (φ₁ - φ₀))
  have hfderiv_cont : Continuous (fderiv ℝ ψ₀) := hψ₀.continuous_fderiv (by simp)
  have hcomp_deriv : ∀ u : ℝ,
      HasDerivAt (fun t ↦ ψ₀ (γ t)) (fderiv ℝ ψ₀ (γ u) (φ₁ - φ₀)) u := fun u ↦
    ((hψ₀.differentiable (by simp) (γ u)).hasFDerivAt).comp_hasDerivAt u (hγ_deriv u)
  have hstep_int : IntervalIntegrable (fun u ↦ fderiv ℝ ψ₀ (γ u) (φ₁ - φ₀)) volume 0 1 :=
    ((hfderiv_cont.comp hγ_cont).clm_apply continuous_const).intervalIntegrable 0 1
  have hftc : ∫ u in (0 : ℝ)..1, fderiv ℝ ψ₀ (γ u) (φ₁ - φ₀) = ψ₀ φ₁ - ψ₀ φ₀ := by
    have hγ0 : γ 0 = φ₀ := by ext β; simp [γ]
    have hγ1 : γ 1 = φ₁ := by ext β; simp [γ]
    simpa [hγ0, hγ1] using
      intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u _ ↦ hcomp_deriv u) hstep_int
  have hexpand : ∀ u : ℝ,
      fderiv ℝ ψ₀ (γ u) (φ₁ - φ₀) =
        ∑ α : Fin N, fderiv ℝ ψ₀ (γ u) (Pi.single α 1) * (φ₁ α - φ₀ α) := fun u ↦ by
    have hvec : φ₁ - φ₀ = ∑ α : Fin N, (φ₁ α - φ₀ α) • (Pi.single α (1 : ℝ) : Fin N → ℝ) := by
      ext β; simp [Pi.single_apply]
    conv_lhs => rw [hvec, map_sum]
    exact Finset.sum_congr rfl fun α _ ↦ by rw [map_smul, smul_eq_mul, mul_comm]
  have hterm_int : ∀ α : Fin N,
      IntervalIntegrable (fun u ↦ fderiv ℝ ψ₀ (γ u) (Pi.single α 1) * (φ₁ α - φ₀ α))
        volume 0 1 := fun α ↦
    (((hfderiv_cont.comp hγ_cont).clm_apply continuous_const).mul
      continuous_const).intervalIntegrable 0 1
  have hfinset_int : ∀ s : Finset (Fin N),
      IntervalIntegrable (fun u ↦ ∑ α ∈ s, fderiv ℝ ψ₀ (γ u) (Pi.single α 1) * (φ₁ α - φ₀ α))
        volume 0 1 ∧
      (∑ α ∈ s, ∫ u in (0 : ℝ)..1, fderiv ℝ ψ₀ (γ u) (Pi.single α 1) * (φ₁ α - φ₀ α)) =
        ∫ u in (0 : ℝ)..1, ∑ α ∈ s, fderiv ℝ ψ₀ (γ u) (Pi.single α 1) * (φ₁ α - φ₀ α) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih =>
      have hsum_eq :
          (fun u ↦ ∑ α ∈ insert a s, fderiv ℝ ψ₀ (γ u) (Pi.single α 1) * (φ₁ α - φ₀ α)) =
            fun u ↦ fderiv ℝ ψ₀ (γ u) (Pi.single a 1) * (φ₁ a - φ₀ a) +
              ∑ α ∈ s, fderiv ℝ ψ₀ (γ u) (Pi.single α 1) * (φ₁ α - φ₀ α) := by
        ext u; exact Finset.sum_insert ha
      refine ⟨?_, ?_⟩
      · rw [hsum_eq]
        exact (hterm_int a).add ih.1
      · rw [Finset.sum_insert ha, ih.2, hsum_eq,
          intervalIntegral.integral_add (hterm_int a) ih.1]
  have hsum_int :
      ∑ α : Fin N, timeAvgPartialPsi0 ψ₀ φ₀ φ₁ α * (φ₁ α - φ₀ α) = ψ₀ φ₁ - ψ₀ φ₀ := by
    calc
      ∑ α : Fin N, timeAvgPartialPsi0 ψ₀ φ₀ φ₁ α * (φ₁ α - φ₀ α)
          = ∑ α : Fin N, ∫ u in (0 : ℝ)..1,
              fderiv ℝ ψ₀ (γ u) (Pi.single α 1) * (φ₁ α - φ₀ α) :=
            Finset.sum_congr rfl fun α _ ↦ by
              rw [timeAvgPartialPsi0_def,
                ← intervalIntegral.integral_mul_const (φ₁ α - φ₀ α)
                  (fun u ↦ fderiv ℝ ψ₀ (γ u) (Pi.single α 1))]
      _ = ∫ u in (0 : ℝ)..1, ∑ α : Fin N,
            fderiv ℝ ψ₀ (γ u) (Pi.single α 1) * (φ₁ α - φ₀ α) :=
            (hfinset_int Finset.univ).2
      _ = ∫ u in (0 : ℝ)..1, fderiv ℝ ψ₀ (γ u) (φ₁ - φ₀) :=
            intervalIntegral.integral_congr fun u _ ↦ (hexpand u).symm
      _ = ψ₀ φ₁ - ψ₀ φ₀ := hftc
  simp only [discreteDeriv_real, div_eq_mul_inv]
  calc
    ∑ α : Fin N, timeAvgPartialPsi0 ψ₀ φ₀ φ₁ α * ((φ₁ α - φ₀ α) * τ⁻¹)
        = (∑ α : Fin N, timeAvgPartialPsi0 ψ₀ φ₀ φ₁ α * (φ₁ α - φ₀ α)) * τ⁻¹ := by
          rw [Finset.sum_mul]
          exact Finset.sum_congr rfl fun α _ ↦ by ring
    _ = (ψ₀ φ₁ - ψ₀ φ₀) * τ⁻¹ := by rw [hsum_int]

/-- Spatial integral form of the discrete chain rule over a bounded open domain `Ω`, for
continuous bounded field pairs `φ₀, φ₁ : EuclideanSpace ℝ (Fin d) → Fin N → ℝ`. -/
theorem setIntegral_sum_timeAvgPartialPsi0_mul_discreteDeriv {d N : ℕ}
    {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hbdd : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d))))
    {ψ₀ : (Fin N → ℝ) → ℝ} (hψ₀ : ContDiff ℝ 1 ψ₀)
    {φ₀ φ₁ : EuclideanSpace ℝ (Fin d) → Fin N → ℝ}
    (hφ₀ : ContinuousOn φ₀ (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (hφ₁ : ContinuousOn φ₁ (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (hφ₀_bd : ∃ M₀ : ℝ, ∀ x ∈ (Ω : Set (EuclideanSpace ℝ (Fin d))), ‖φ₀ x‖ ≤ M₀)
    (hφ₁_bd : ∃ M₁ : ℝ, ∀ x ∈ (Ω : Set (EuclideanSpace ℝ (Fin d))), ‖φ₁ x‖ ≤ M₁)
    (τ : ℝ) :
    ∑ α : Fin N, ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
        timeAvgPartialPsi0 ψ₀ (φ₀ x) (φ₁ x) α * discreteDeriv τ (φ₀ x α) (φ₁ x α) =
      discreteDeriv τ
        (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))), ψ₀ (φ₀ x))
        (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))), ψ₀ (φ₁ x)) := by
  obtain ⟨M₀, hM₀⟩ := hφ₀_bd
  obtain ⟨M₁, hM₁⟩ := hφ₁_bd
  let R : ℝ := max 0 (2 * max 0 M₀ + max 0 M₁)
  have : IsFiniteMeasure (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) :=
    ⟨by simpa using hbdd.measure_lt_top⟩
  have hψ₀_int : ∀ {φ : EuclideanSpace ℝ (Fin d) → Fin N → ℝ} {M : ℝ},
      ContinuousOn φ (Ω : Set (EuclideanSpace ℝ (Fin d))) →
      (∀ x ∈ (Ω : Set (EuclideanSpace ℝ (Fin d))), ‖φ x‖ ≤ M) →
      IntegrableOn (fun x ↦ ψ₀ (φ x)) (Ω : Set (EuclideanSpace ℝ (Fin d))) := by
    intro φ M hφ hM
    obtain ⟨C, hC⟩ := (isCompact_closedBall (0 : Fin N → ℝ) (max 0 M)).exists_bound_of_continuousOn
      hψ₀.continuous.norm.continuousOn
    refine Integrable.of_mem_Icc (-max 0 C) (max 0 C)
      ((hψ₀.continuous.comp_continuousOn hφ).aemeasurable Ω.isOpen.measurableSet) ?_
    filter_upwards [ae_restrict_mem Ω.isOpen.measurableSet] with x hx
    have hxB : φ x ∈ Metric.closedBall (0 : Fin N → ℝ) (max 0 M) := by
      simpa [Metric.mem_closedBall, dist_zero_right] using (hM x hx).trans (le_max_right 0 M)
    have hbd : |ψ₀ (φ x)| ≤ max 0 C := by
      have h1 : |ψ₀ (φ x)| ≤ C := by simpa [Real.norm_eq_abs, norm_norm] using hC (φ x) hxB
      exact h1.trans (le_max_right 0 C)
    exact abs_le.mp hbd
  have hint₀ := hψ₀_int hφ₀ hM₀
  have hint₁ := hψ₀_int hφ₁ hM₁
  have hint_term : ∀ α : Fin N,
      IntegrableOn
        (fun x ↦ timeAvgPartialPsi0 ψ₀ (φ₀ x) (φ₁ x) α * discreteDeriv τ (φ₀ x α) (φ₁ x α))
        (Ω : Set (EuclideanSpace ℝ (Fin d))) := by
    intro α
    let F : EuclideanSpace ℝ (Fin d) → ℝ → ℝ := fun x u ↦
      fderiv ℝ ψ₀ (fun β ↦ φ₀ x β + u * (φ₁ x β - φ₀ x β)) (Pi.single α 1)
    have hgrad_cont : Continuous (fun q : Fin N → ℝ ↦ fderiv ℝ ψ₀ q (Pi.single α 1)) :=
      (hψ₀.continuous_fderiv (by simp)).clm_apply continuous_const
    have hF_cont : ContinuousOn (Function.uncurry F)
        ((Ω : Set (EuclideanSpace ℝ (Fin d))) ×ˢ Ioc (0 : ℝ) 1) := by
      refine hgrad_cont.comp_continuousOn (continuousOn_pi.2 fun β ↦ ?_)
      have hp₀ : ContinuousOn (fun p : EuclideanSpace ℝ (Fin d) × ℝ ↦ φ₀ p.1 β)
          ((Ω : Set _) ×ˢ Ioc (0 : ℝ) 1) :=
        ((continuous_apply β).comp_continuousOn hφ₀).comp continuousOn_fst fun _ hp ↦ hp.1
      have hp₁ : ContinuousOn (fun p : EuclideanSpace ℝ (Fin d) × ℝ ↦ φ₁ p.1 β)
          ((Ω : Set _) ×ˢ Ioc (0 : ℝ) 1) :=
        ((continuous_apply β).comp_continuousOn hφ₁).comp continuousOn_fst fun _ hp ↦ hp.1
      exact hp₀.add (continuousOn_snd.mul (hp₁.sub hp₀))
    have hprod_meas :
        MeasurableSet ((Ω : Set (EuclideanSpace ℝ (Fin d))) ×ˢ Ioc (0 : ℝ) 1) :=
      Ω.isOpen.measurableSet.prod measurableSet_Ioc
    obtain ⟨C, hC⟩ := (isCompact_closedBall (0 : Fin N → ℝ) R).exists_bound_of_continuousOn
      hgrad_cont.norm.continuousOn
    have hF_int : Integrable (Function.uncurry F)
        ((volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))).prod
          (volume.restrict (Ioc (0 : ℝ) 1))) := by
      have : IsFiniteMeasure (volume.restrict (Ioc (0 : ℝ) 1)) := ⟨by simp [Real.volume_Ioc]⟩
      refine Integrable.of_bound
        (by rw [Measure.prod_restrict]
            exact hF_cont.aestronglyMeasurable hprod_meas) (max 0 C) ?_
      rw [Measure.prod_restrict]
      filter_upwards [ae_restrict_mem hprod_meas] with p hp
      have hseg_norm : ‖fun β ↦ φ₀ p.1 β + p.2 * (φ₁ p.1 β - φ₀ p.1 β)‖ ≤ R := by
        have h1 : ‖φ₀ p.1‖ ≤ max 0 M₀ := (hM₀ p.1 hp.1).trans (le_max_right 0 M₀)
        have h2 : ‖φ₁ p.1‖ ≤ max 0 M₁ := (hM₁ p.1 hp.1).trans (le_max_right 0 M₁)
        calc
          ‖φ₀ p.1 + p.2 • (φ₁ p.1 - φ₀ p.1)‖
              ≤ ‖φ₀ p.1‖ + |p.2| * ‖φ₁ p.1 - φ₀ p.1‖ := by
                simpa [norm_smul, Real.norm_eq_abs] using
                  norm_add_le (φ₀ p.1) (p.2 • (φ₁ p.1 - φ₀ p.1))
          _ ≤ max 0 M₀ + 1 * (‖φ₁ p.1‖ + ‖φ₀ p.1‖) := by
                gcongr
                · exact abs_le.mpr ⟨by linarith [hp.2.1], hp.2.2⟩
                · exact norm_sub_le _ _
          _ ≤ R := (by linarith : max 0 M₀ + 1 * (‖φ₁ p.1‖ + ‖φ₀ p.1‖) ≤
                2 * max 0 M₀ + max 0 M₁).trans (le_max_right 0 _)
      have hFp : ‖Function.uncurry F p‖ ≤ C := by
        simpa [Function.uncurry, F, norm_norm] using
          hC (fun β ↦ φ₀ p.1 β + p.2 * (φ₁ p.1 β - φ₀ p.1 β))
            (by simpa [Metric.mem_closedBall, dist_zero_right] using hseg_norm)
      exact hFp.trans (le_max_right 0 C)
    have hint_avg : Integrable (fun x ↦ timeAvgPartialPsi0 ψ₀ (φ₀ x) (φ₁ x) α)
        (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) :=
      hF_int.integral_prod_left.congr (Eventually.of_forall fun x ↦ by
        simp [timeAvgPartialPsi0_def, F, intervalIntegral.integral_of_le zero_le_one])
    have hd_meas : AEStronglyMeasurable (fun x ↦ discreteDeriv τ (φ₀ x α) (φ₁ x α))
        (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) := by
      have hcont_d : ContinuousOn (fun x ↦ discreteDeriv τ (φ₀ x α) (φ₁ x α))
          (Ω : Set (EuclideanSpace ℝ (Fin d))) := by
        simp only [discreteDeriv_real]
        exact (((continuous_apply α).comp_continuousOn hφ₁).sub
          ((continuous_apply α).comp_continuousOn hφ₀)).div_const τ
      exact hcont_d.aestronglyMeasurable Ω.isOpen.measurableSet
    refine (hint_avg.bdd_mul (c := (M₀ + M₁) / |τ|) hd_meas ?_).congr
      (Eventually.of_forall fun x ↦ mul_comm _ _)
    filter_upwards [ae_restrict_mem Ω.isOpen.measurableSet] with x hx
    have hα₀ : |φ₀ x α| ≤ M₀ := (norm_le_pi_norm (φ₀ x) α).trans (hM₀ x hx)
    have hα₁ : |φ₁ x α| ≤ M₁ := (norm_le_pi_norm (φ₁ x) α).trans (hM₁ x hx)
    simp only [discreteDeriv_real, Real.norm_eq_abs, abs_div]
    exact (div_le_div_of_nonneg_right ((abs_sub _ _).trans (add_le_add hα₁ hα₀))
      (abs_nonneg τ)).trans_eq (by rw [add_comm])
  rw [← integral_finsetSum Finset.univ fun α _ ↦ hint_term α]
  have hpoint :
      (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
          ∑ α : Fin N, timeAvgPartialPsi0 ψ₀ (φ₀ x) (φ₁ x) α *
            discreteDeriv τ (φ₀ x α) (φ₁ x α)) =
        ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
          discreteDeriv τ (ψ₀ (φ₀ x)) (ψ₀ (φ₁ x)) :=
    integral_congr_ae (Eventually.of_forall fun x ↦
      sum_timeAvgPartialPsi0_mul_discreteDeriv hψ₀ (φ₀ x) (φ₁ x) τ)
  rw [hpoint]
  simp only [discreteDeriv_real, div_eq_mul_inv]
  rw [integral_mul_const, integral_sub hint₁ hint₀]

/-- Pointwise discrete kinetic energy identity (Eq. (909)--(910) of the paper). -/
theorem discreteDeriv_kinetic_identity {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (rPrev rNext τ : ℝ) (vPrev vNext : E) (hτ : τ ≠ 0) :
    (1 / 2 : ℝ) * ((rNext - rPrev) / τ) * ‖vNext‖ ^ 2 +
        rPrev * ⟪τ⁻¹ • (vNext - vPrev), vNext⟫_ℝ =
      (1 / τ) * ((1 / 2 : ℝ) * rNext * ‖vNext‖ ^ 2 - (1 / 2 : ℝ) * rPrev * ‖vPrev‖ ^ 2) +
        τ * (rPrev / 2) * ‖τ⁻¹ • (vNext - vPrev)‖ ^ 2 := by
  have hsq : ‖vPrev‖ ^ 2 = ‖vNext - (vNext - vPrev)‖ ^ 2 := by congr 1; abel_nf
  rw [norm_sub_sq_real, real_inner_comm] at hsq
  have hinner : ⟪vNext - vPrev, vNext⟫_ℝ =
      (1 / 2 : ℝ) * (‖vNext‖ ^ 2 - ‖vPrev‖ ^ 2 + ‖vNext - vPrev‖ ^ 2) := by linarith
  have hnorm_smul : ‖τ⁻¹ • (vNext - vPrev)‖ ^ 2 = (τ⁻¹) ^ 2 * ‖vNext - vPrev‖ ^ 2 := by
    rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
  rw [real_inner_smul_left, hinner, hnorm_smul]
  field_simp [hτ]
  ring

/-- Pointwise discrete symmetric quadratic gradient identity (Eq. (950)--(958) of the paper). -/
theorem discreteDeriv_symm_quadratic_identity {N : ℕ} {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (κ : Fin N → Fin N → ℝ) (hκ : ∀ α β, κ α β = κ β α)
    (a b : Fin N → E) (τ : ℝ) (hτ : τ ≠ 0) :
    ∑ α : Fin N, ∑ β : Fin N, κ α β * ⟪b β, τ⁻¹ • (b α - a α)⟫_ℝ =
      (2 * τ)⁻¹ *
          (∑ α : Fin N, ∑ β : Fin N, κ α β * ⟪b α, b β⟫_ℝ -
            ∑ α : Fin N, ∑ β : Fin N, κ α β * ⟪a α, a β⟫_ℝ) +
        (τ / 2) *
          ∑ α : Fin N, ∑ β : Fin N, κ α β * ⟪τ⁻¹ • (b α - a α), τ⁻¹ • (b β - a β)⟫_ℝ := by
  have hpol : ∀ α β : Fin N,
      ⟪b α, b β⟫_ℝ - ⟪a α, a β⟫_ℝ + ⟪b α - a α, b β - a β⟫_ℝ =
        ⟪b α, b β - a β⟫_ℝ + ⟪b α - a α, b β⟫_ℝ := fun α β ↦ by
    have h1 : ⟪b α - (b α - a α), b β - (b β - a β)⟫_ℝ =
        ⟪b α, b β - (b β - a β)⟫_ℝ - ⟪b α - a α, b β - (b β - a β)⟫_ℝ :=
      inner_sub_left _ _ _
    have h2 : ⟪b α, b β - (b β - a β)⟫_ℝ = ⟪b α, b β⟫_ℝ - ⟪b α, b β - a β⟫_ℝ :=
      inner_sub_right _ _ _
    have h3 : ⟪b α - a α, b β - (b β - a β)⟫_ℝ =
        ⟪b α - a α, b β⟫_ℝ - ⟪b α - a α, b β - a β⟫_ℝ :=
      inner_sub_right _ _ _
    have hab : ⟪a α, a β⟫_ℝ =
        ⟪b α, b β⟫_ℝ - ⟪b α, b β - a β⟫_ℝ - ⟪b α - a α, b β⟫_ℝ + ⟪b α - a α, b β - a β⟫_ℝ := by
      calc
        ⟪a α, a β⟫_ℝ = ⟪b α - (b α - a α), b β - (b β - a β)⟫_ℝ := by
          congr 1 <;> abel_nf
        _ = ⟪b α, b β⟫_ℝ - ⟪b α, b β - a β⟫_ℝ - ⟪b α - a α, b β⟫_ℝ + ⟪b α - a α, b β - a β⟫_ℝ := by
          rw [h1, h2, h3]; ring
    linarith
  have hsym1 :
      (∑ α : Fin N, ∑ β : Fin N, κ α β * ⟪b α, b β - a β⟫_ℝ) =
        ∑ α : Fin N, ∑ β : Fin N, κ α β * ⟪b β, b α - a α⟫_ℝ := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun α _ ↦ Finset.sum_congr rfl fun β _ ↦ by rw [hκ β α]
  have hsym2 :
      (∑ α : Fin N, ∑ β : Fin N, κ α β * ⟪b α - a α, b β⟫_ℝ) =
        ∑ α : Fin N, ∑ β : Fin N, κ α β * ⟪b β, b α - a α⟫_ℝ :=
    Finset.sum_congr rfl fun α _ ↦ Finset.sum_congr rfl fun β _ ↦ by rw [real_inner_comm]
  have hsum_pol :
      (∑ α : Fin N, ∑ β : Fin N, κ α β * ⟪b α, b β⟫_ℝ -
        ∑ α : Fin N, ∑ β : Fin N, κ α β * ⟪a α, a β⟫_ℝ) +
        ∑ α : Fin N, ∑ β : Fin N, κ α β * ⟪b α - a α, b β - a β⟫_ℝ =
      2 * ∑ α : Fin N, ∑ β : Fin N, κ α β * ⟪b β, b α - a α⟫_ℝ := by
    calc
      _ = ∑ α : Fin N, ∑ β : Fin N,
            (κ α β * ⟪b α, b β - a β⟫_ℝ + κ α β * ⟪b α - a α, b β⟫_ℝ) := by
          simp only [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib, ← mul_sub, ← mul_add]
          exact Finset.sum_congr rfl fun α _ ↦ Finset.sum_congr rfl fun β _ ↦ by
            rw [hpol α β, mul_add]
      _ = 2 * ∑ α : Fin N, ∑ β : Fin N, κ α β * ⟪b β, b α - a α⟫_ℝ := by
          simp only [Finset.sum_add_distrib, hsym1, hsym2, two_mul]
  have hlhs :
      ∑ α : Fin N, ∑ β : Fin N, κ α β * ⟪b β, τ⁻¹ • (b α - a α)⟫_ℝ =
        τ⁻¹ * ∑ α : Fin N, ∑ β : Fin N, κ α β * ⟪b β, b α - a α⟫_ℝ := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun α _ ↦ by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun β _ ↦ by rw [real_inner_smul_right]; ring
  have hrhs :
      ∑ α : Fin N, ∑ β : Fin N, κ α β * ⟪τ⁻¹ • (b α - a α), τ⁻¹ • (b β - a β)⟫_ℝ =
        (τ⁻¹ * τ⁻¹) * ∑ α : Fin N, ∑ β : Fin N, κ α β * ⟪b α - a α, b β - a β⟫_ℝ := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun α _ ↦ by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun β _ ↦ by
        rw [real_inner_smul_left, real_inner_smul_right]; ring
  rw [hlhs, hrhs]
  have hcomb :
      (2 * τ)⁻¹ *
          (∑ α : Fin N, ∑ β : Fin N, κ α β * ⟪b α, b β⟫_ℝ -
            ∑ α : Fin N, ∑ β : Fin N, κ α β * ⟪a α, a β⟫_ℝ) +
        (τ / 2) * ((τ⁻¹ * τ⁻¹) *
          ∑ α : Fin N, ∑ β : Fin N, κ α β * ⟪b α - a α, b β - a β⟫_ℝ) =
      (2 * τ)⁻¹ *
        ((∑ α : Fin N, ∑ β : Fin N, κ α β * ⟪b α, b β⟫_ℝ -
          ∑ α : Fin N, ∑ β : Fin N, κ α β * ⟪a α, a β⟫_ℝ) +
          ∑ α : Fin N, ∑ β : Fin N, κ α β * ⟪b α - a α, b β - a β⟫_ℝ) := by
    field_simp [hτ]
  rw [hcomb, hsum_pol]
  field_simp [hτ]

end TimeDiscretization

/-! ### Section 2: Continuous `H¹(Ω) ∩ C⁰(cl Ω)` and Conforming Lagrange Finite Element Spaces -/

section ConformingSpaces

variable {d : ℕ}

/-- Two functions continuous on `closure s` into a Hausdorff space that agree on `s` agree on
all of `closure s`. -/
theorem eqOn_closure_of_continuousOn {X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] [T2Space Y] {s : Set X} {f g : X → Y}
    (hf : ContinuousOn f (closure s)) (hg : ContinuousOn g (closure s))
    (h : Set.EqOn f g s) : Set.EqOn f g (closure s) := fun x hx ↦ by
  have : Filter.NeBot (𝓝[s] x) := mem_closure_iff_nhdsWithin_neBot.mp hx
  exact tendsto_nhds_unique ((hf x hx).mono_left (nhdsWithin_mono x subset_closure))
    (((hg x hx).mono_left (nhdsWithin_mono x subset_closure)).congr'
      (EventuallyEq.symm (eventually_nhdsWithin_of_forall h)))

/-- Subspace `H¹(Ω) ∩ C⁰(cl Ω)` of `W^{1,2}(Ω)` functions admitting a representative continuous
on `closure Ω`. -/
@[expose]
def h1ContinuousSubmodule (Ω : Opens (EuclideanSpace ℝ (Fin d))) :
    Submodule ℝ (TauCeti.W1p MeasureTheory.volume Ω 2) where
  carrier := {u | ∃ f : EuclideanSpace ℝ (Fin d) → ℝ,
    ContinuousOn f (closure (Ω : Set (EuclideanSpace ℝ (Fin d)))) ∧
    (TauCeti.W1p.value u : EuclideanSpace ℝ (Fin d) → ℝ)
      =ᵐ[volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))] f}
  zero_mem' := ⟨fun _ ↦ 0, continuousOn_const, by
    rw [← TauCeti.W1p.valueL_apply, map_zero]; exact Lp.coeFn_zero ℝ 2 _⟩
  add_mem' := by
    rintro u v ⟨f, hf_cont, hf_ae⟩ ⟨g, hg_cont, hg_ae⟩
    refine ⟨f + g, hf_cont.add hg_cont, ?_⟩
    filter_upwards [TauCeti.W1p.value_add_ae u v, hf_ae, hg_ae] with x h1 h2 h3
    simp only [Pi.add_apply] at h1 ⊢; rw [h1, h2, h3]
  smul_mem' := by
    rintro c u ⟨f, hf_cont, hf_ae⟩
    refine ⟨fun x ↦ c * f x, continuousOn_const.mul hf_cont, ?_⟩
    filter_upwards [TauCeti.W1p.value_smul_ae c u, hf_ae] with x h1 h2
    simp only [Pi.smul_apply, smul_eq_mul] at h1 ⊢; rw [h1, h2]

@[simp]
theorem mem_h1ContinuousSubmodule_iff (Ω : Opens (EuclideanSpace ℝ (Fin d)))
    (u : TauCeti.W1p MeasureTheory.volume Ω 2) :
    u ∈ h1ContinuousSubmodule Ω ↔
      ∃ f : EuclideanSpace ℝ (Fin d) → ℝ,
        ContinuousOn f (closure (Ω : Set (EuclideanSpace ℝ (Fin d)))) ∧
        (TauCeti.W1p.value u : EuclideanSpace ℝ (Fin d) → ℝ)
          =ᵐ[volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))] f :=
  Iff.rfl

/-- Canonical continuous representative on `closure Ω` for any `u ∈ h1ContinuousSubmodule Ω`. -/
@[expose]
def continuousRep {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    {u : TauCeti.W1p MeasureTheory.volume Ω 2} (hu : u ∈ h1ContinuousSubmodule Ω) :
    EuclideanSpace ℝ (Fin d) → ℝ :=
  Classical.choose ((mem_h1ContinuousSubmodule_iff Ω u).mp hu)

theorem continuousOn_continuousRep {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    {u : TauCeti.W1p MeasureTheory.volume Ω 2} (hu : u ∈ h1ContinuousSubmodule Ω) :
    ContinuousOn (continuousRep hu) (closure (Ω : Set (EuclideanSpace ℝ (Fin d)))) :=
  (Classical.choose_spec ((mem_h1ContinuousSubmodule_iff Ω u).mp hu)).1

theorem value_ae_eq_continuousRep {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    {u : TauCeti.W1p MeasureTheory.volume Ω 2} (hu : u ∈ h1ContinuousSubmodule Ω) :
    (TauCeti.W1p.value u : EuclideanSpace ℝ (Fin d) → ℝ)
      =ᵐ[volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))] continuousRep hu :=
  (Classical.choose_spec ((mem_h1ContinuousSubmodule_iff Ω u).mp hu)).2

/-- Any function `f` continuous on `Ω` agreeing a.e. with `W1p.value u` coincides with
`continuousRep hu` everywhere on `Ω`. -/
theorem continuousRep_eqOn_of_ae_eq {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    {u : TauCeti.W1p MeasureTheory.volume Ω 2} (hu : u ∈ h1ContinuousSubmodule Ω)
    {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf_cont : ContinuousOn f (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (hf_ae : (TauCeti.W1p.value u : EuclideanSpace ℝ (Fin d) → ℝ)
      =ᵐ[volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))] f) :
    Set.EqOn (continuousRep hu) f (Ω : Set (EuclideanSpace ℝ (Fin d))) :=
  Measure.eqOn_open_of_ae_eq ((value_ae_eq_continuousRep hu).symm.trans hf_ae) Ω.isOpen
    ((continuousOn_continuousRep hu).mono subset_closure) hf_cont

/-- Any function `f` continuous on `closure Ω` agreeing a.e. with `W1p.value u` coincides with
`continuousRep hu` everywhere on `closure Ω`. -/
theorem continuousRep_eqOn_closure_of_ae_eq {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    {u : TauCeti.W1p MeasureTheory.volume Ω 2} (hu : u ∈ h1ContinuousSubmodule Ω)
    {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf_cont : ContinuousOn f (closure (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    (hf_ae : (TauCeti.W1p.value u : EuclideanSpace ℝ (Fin d) → ℝ)
      =ᵐ[volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))] f) :
    Set.EqOn (continuousRep hu) f (closure (Ω : Set (EuclideanSpace ℝ (Fin d)))) :=
  eqOn_closure_of_continuousOn (continuousOn_continuousRep hu) hf_cont
    (continuousRep_eqOn_of_ae_eq hu (hf_cont.mono subset_closure) hf_ae)

theorem continuousRep_zero_apply {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hz : (0 : TauCeti.W1p MeasureTheory.volume Ω 2) ∈ h1ContinuousSubmodule Ω)
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ (Ω : Set (EuclideanSpace ℝ (Fin d)))) :
    continuousRep hz x = 0 :=
  continuousRep_eqOn_of_ae_eq hz continuousOn_const (by
    rw [← TauCeti.W1p.valueL_apply, map_zero]; exact Lp.coeFn_zero ℝ 2 _) hx

theorem continuousRep_add_apply {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    {u v : TauCeti.W1p MeasureTheory.volume Ω 2}
    (hu : u ∈ h1ContinuousSubmodule Ω) (hv : v ∈ h1ContinuousSubmodule Ω)
    (huv : u + v ∈ h1ContinuousSubmodule Ω)
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ (Ω : Set (EuclideanSpace ℝ (Fin d)))) :
    continuousRep huv x = continuousRep hu x + continuousRep hv x := by
  refine continuousRep_eqOn_of_ae_eq huv
    (((continuousOn_continuousRep hu).add (continuousOn_continuousRep hv)).mono subset_closure)
    ?_ hx
  filter_upwards [TauCeti.W1p.value_add_ae u v, value_ae_eq_continuousRep hu,
    value_ae_eq_continuousRep hv] with y h1 h2 h3
  simp only [Pi.add_apply] at h1 ⊢; rw [h1, h2, h3]

theorem continuousRep_smul_apply {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (c : ℝ) {u : TauCeti.W1p MeasureTheory.volume Ω 2}
    (hu : u ∈ h1ContinuousSubmodule Ω) (hcu : c • u ∈ h1ContinuousSubmodule Ω)
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ (Ω : Set (EuclideanSpace ℝ (Fin d)))) :
    continuousRep hcu x = c * continuousRep hu x := by
  refine continuousRep_eqOn_of_ae_eq hcu
    (((continuousOn_continuousRep hu).const_smul c).mono subset_closure) ?_ hx
  filter_upwards [TauCeti.W1p.value_smul_ae c u, value_ae_eq_continuousRep hu] with y h1 h2
  simp only [Pi.smul_apply, smul_eq_mul] at h1 ⊢; rw [h1, h2]

theorem continuousRep_sub_apply {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    {u v : TauCeti.W1p MeasureTheory.volume Ω 2}
    (hu : u ∈ h1ContinuousSubmodule Ω) (hv : v ∈ h1ContinuousSubmodule Ω)
    (huv : u - v ∈ h1ContinuousSubmodule Ω)
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ (Ω : Set (EuclideanSpace ℝ (Fin d)))) :
    continuousRep huv x = continuousRep hu x - continuousRep hv x := by
  refine continuousRep_eqOn_of_ae_eq huv
    (((continuousOn_continuousRep hu).sub (continuousOn_continuousRep hv)).mono subset_closure)
    ?_ hx
  filter_upwards [TauCeti.W1p.value_sub_ae u v, value_ae_eq_continuousRep hu,
    value_ae_eq_continuousRep hv] with y h1 h2 h3
  simp only [Pi.sub_apply] at h1 ⊢; rw [h1, h2, h3]

theorem continuousRep_finsetSum_apply {ι : Type*} (s : Finset ι)
    {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    {u : ι → TauCeti.W1p MeasureTheory.volume Ω 2}
    (hu : ∀ i, u i ∈ h1ContinuousSubmodule Ω)
    (hsum : (∑ i ∈ s, u i) ∈ h1ContinuousSubmodule Ω)
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ (Ω : Set (EuclideanSpace ℝ (Fin d)))) :
    continuousRep hsum x = ∑ i ∈ s, continuousRep (hu i) x := by
  classical
  have hsum_cont : ContinuousOn (fun y ↦ ∑ i ∈ s, continuousRep (hu i) y)
      (closure (Ω : Set (EuclideanSpace ℝ (Fin d)))) := by
    clear hsum
    induction s using Finset.induction_on with
    | empty => simp [continuousOn_const]
    | @insert a s ha ih =>
      have hfun : (fun y ↦ ∑ i ∈ insert a s, continuousRep (hu i) y) =
          fun y ↦ continuousRep (hu a) y + ∑ i ∈ s, continuousRep (hu i) y := by
        ext y; exact Finset.sum_insert ha
      rw [hfun]
      exact (continuousOn_continuousRep (hu a)).add ih
  refine continuousRep_eqOn_of_ae_eq hsum (hsum_cont.mono subset_closure) ?_ hx
  have hae : ∀ᵐ y ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))),
      ∀ i ∈ s, TauCeti.W1p.value (u i) y = continuousRep (hu i) y := by
    clear hsum hsum_cont
    induction s using Finset.induction_on with
    | empty => exact Eventually.of_forall fun _ _ h ↦ False.elim (Finset.notMem_empty _ h)
    | @insert a s ha ih =>
      filter_upwards [value_ae_eq_continuousRep (hu a), ih] with y hya hys i hi
      rcases Finset.mem_insert.mp hi with rfl | his
      · exact hya
      · exact hys i his
  filter_upwards [TauCeti.W1p.value_finsetSum_ae s u, hae] with y h1 h2
  rw [h1]; exact Finset.sum_congr rfl fun i hi ↦ h2 i hi

theorem constW1p_mem_h1ContinuousSubmodule {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hfin : volume (Ω : Set (EuclideanSpace ℝ (Fin d))) < ⊤) (c : ℝ) :
    TauCeti.PDE.constW1p hfin c ∈ h1ContinuousSubmodule Ω :=
  ⟨fun _ ↦ c, continuousOn_const, TauCeti.PDE.value_constW1p_ae hfin c⟩

@[simp]
theorem continuousRep_constW1p_apply {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hfin : volume (Ω : Set (EuclideanSpace ℝ (Fin d))) < ⊤) (c : ℝ)
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ (Ω : Set (EuclideanSpace ℝ (Fin d)))) :
    continuousRep (constW1p_mem_h1ContinuousSubmodule hfin c) x = c :=
  continuousRep_eqOn_of_ae_eq (constW1p_mem_h1ContinuousSubmodule hfin c)
    continuousOn_const (TauCeti.PDE.value_constW1p_ae hfin c) hx

/-- Coordinate function `x ↦ x i` embedded in `W^{1,2}(Ω)` on any bounded open domain `Ω`. -/
@[expose]
def coordW1p (Ω : Opens (EuclideanSpace ℝ (Fin d)))
    (hbdd : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d)))) (i : Fin d) :
    TauCeti.W1p MeasureTheory.volume Ω 2 :=
  Classical.choose (TauCeti.W1p.exists_value_gradient_ae_eq_continuousLinearMap
    (mu := volume) (p := 2) hbdd (EuclideanSpace.proj i))

theorem value_coordW1p_ae {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hbdd : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d)))) (i : Fin d) :
    (TauCeti.W1p.value (coordW1p Ω hbdd i) : EuclideanSpace ℝ (Fin d) → ℝ)
      =ᵐ[volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))] fun x ↦ x i :=
  (Classical.choose_spec (TauCeti.W1p.exists_value_gradient_ae_eq_continuousLinearMap
    (mu := volume) (p := 2) hbdd (EuclideanSpace.proj i))).1

theorem gradient_coordW1p_ae {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hbdd : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d)))) (i : Fin d) :
    (TauCeti.W1p.gradient (coordW1p Ω hbdd i) :
        EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
      =ᵐ[volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))]
      fun _ ↦ EuclideanSpace.single i (1 : ℝ) := by
  have h : (TauCeti.W1p.gradient (coordW1p Ω hbdd i) :
      EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
      =ᵐ[volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))]
      fun _ ↦ (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))).symm
        (EuclideanSpace.proj i) :=
    (Classical.choose_spec (TauCeti.W1p.exists_value_gradient_ae_eq_continuousLinearMap
      (mu := volume) (p := 2) hbdd (EuclideanSpace.proj i))).2
  have hdual :
      (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))).symm (EuclideanSpace.proj i) =
        EuclideanSpace.single i (1 : ℝ) := by
    apply (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))).injective
    rw [LinearIsometryEquiv.apply_symm_apply]
    ext y
    simp [InnerProductSpace.toDual_apply_apply, EuclideanSpace.inner_single_left]
  filter_upwards [h] with x hx
  rw [hx, hdual]

theorem w1pPartialDerivL_coordW1p_ae {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hbdd : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d)))) (i j : Fin d) :
    (TauCeti.PDE.w1pPartialDerivL j (coordW1p Ω hbdd i) : EuclideanSpace ℝ (Fin d) → ℝ)
      =ᵐ[volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))]
      fun _ ↦ if i = j then (1 : ℝ) else 0 := by
  filter_upwards [TauCeti.PDE.w1pPartialDerivL_apply_ae j (coordW1p Ω hbdd i),
    gradient_coordW1p_ae hbdd i] with x hx hg
  rw [hx, hg, EuclideanSpace.inner_single_left, PiLp.single_apply]
  by_cases hij : i = j
  · subst hij; simp
  · simp

theorem coordW1p_mem_h1ContinuousSubmodule (Ω : Opens (EuclideanSpace ℝ (Fin d)))
    (hbdd : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d)))) (i : Fin d) :
    coordW1p Ω hbdd i ∈ h1ContinuousSubmodule Ω :=
  ⟨fun x ↦ x i, (EuclideanSpace.proj i).continuous.continuousOn, value_coordW1p_ae hbdd i⟩

@[simp]
theorem continuousRep_coordW1p_apply {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hbdd : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d)))) (i : Fin d)
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ (Ω : Set (EuclideanSpace ℝ (Fin d)))) :
    continuousRep (coordW1p_mem_h1ContinuousSubmodule Ω hbdd i) x = x i :=
  continuousRep_eqOn_of_ae_eq (coordW1p_mem_h1ContinuousSubmodule Ω hbdd i)
    (EuclideanSpace.proj i).continuous.continuousOn (value_coordW1p_ae hbdd i) hx

/-- If `∫_Ω (W1p.value u)² = 0` for `u ∈ h1ContinuousSubmodule Ω`, then its continuous
representative vanishes pointwise everywhere on `Ω`. -/
theorem continuousRep_eq_zero_of_integral_sq_eq_zero {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    {u : TauCeti.W1p MeasureTheory.volume Ω 2} (hu : u ∈ h1ContinuousSubmodule Ω)
    (hint : ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
      (TauCeti.W1p.value u x) ^ 2 = 0) :
    ∀ x ∈ (Ω : Set (EuclideanSpace ℝ (Fin d))), continuousRep hu x = 0 := by
  have hint_sq : Integrable (fun x ↦ (TauCeti.W1p.value u x) ^ 2)
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) :=
    ((Lp.memLp (TauCeti.W1p.value u)).norm.integrable_sq).congr
      (Eventually.of_forall fun _ ↦ by simp [Real.norm_eq_abs, sq_abs])
  have hint_rep : Integrable (fun x ↦ (continuousRep hu x) ^ 2)
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) :=
    hint_sq.congr (by filter_upwards [value_ae_eq_continuousRep hu] with x hx; rw [hx])
  have hzero_int :
      ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))), (continuousRep hu x) ^ 2 = 0 := by
    rw [← hint]
    exact integral_congr_ae (by filter_upwards [value_ae_eq_continuousRep hu] with x hx; rw [hx])
  have hae : continuousRep hu =ᵐ[volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))] 0 := by
    filter_upwards [(integral_eq_zero_iff_of_nonneg (fun _ ↦ sq_nonneg _) hint_rep).mp hzero_int]
      with x hx
    exact sq_eq_zero_iff.mp hx
  exact Measure.eqOn_open_of_ae_eq hae Ω.isOpen
    ((continuousOn_continuousRep hu).mono subset_closure) continuousOn_const

/-- Conforming degree-`k` Lagrange finite element space over `cells`: elements of
`H¹(Ω) ∩ C⁰(cl Ω)` whose continuous representative agrees with a degree-`≤ k` polynomial on each
`K ∩ cl Ω` for `K ∈ cells`. -/
@[expose]
def lagrangeSpace (Ω : Opens (EuclideanSpace ℝ (Fin d)))
    (cells : Set (Set (EuclideanSpace ℝ (Fin d)))) (k : ℕ) :
    Submodule ℝ (TauCeti.W1p MeasureTheory.volume Ω 2) where
  carrier := {u | ∃ hu : u ∈ h1ContinuousSubmodule Ω, ∀ K ∈ cells,
    ∃ p ∈ Module.polyFunSubmodule (EuclideanSpace ℝ (Fin d)) k,
      Set.EqOn (continuousRep hu) p (K ∩ closure (Ω : Set (EuclideanSpace ℝ (Fin d))))}
  zero_mem' := ⟨zero_mem _, fun _ _ ↦ ⟨0, zero_mem _, fun _ hx ↦
    eqOn_closure_of_continuousOn (continuousOn_continuousRep (zero_mem _))
      continuousOn_const (fun _ hy ↦ continuousRep_zero_apply _ hy) hx.2⟩⟩
  add_mem' := by
    rintro u v ⟨hu, hpu⟩ ⟨hv, hpv⟩
    refine ⟨add_mem hu hv, fun K hK ↦ ?_⟩
    obtain ⟨pu, hpu_mem, hpu_eq⟩ := hpu K hK
    obtain ⟨pv, hpv_mem, hpv_eq⟩ := hpv K hK
    refine ⟨pu + pv, add_mem hpu_mem hpv_mem, fun x hx ↦ ?_⟩
    have hsum := eqOn_closure_of_continuousOn (continuousOn_continuousRep (add_mem hu hv))
      ((continuousOn_continuousRep hu).add (continuousOn_continuousRep hv))
      (fun y hy ↦ continuousRep_add_apply hu hv _ hy)
    rw [hsum hx.2, Pi.add_apply, hpu_eq hx, hpv_eq hx, Pi.add_apply]
  smul_mem' := by
    rintro c u ⟨hu, hpu⟩
    refine ⟨Submodule.smul_mem _ c hu, fun K hK ↦ ?_⟩
    obtain ⟨pu, hpu_mem, hpu_eq⟩ := hpu K hK
    refine ⟨c • pu, Submodule.smul_mem _ c hpu_mem, fun x hx ↦ ?_⟩
    have hsmul := eqOn_closure_of_continuousOn
      (continuousOn_continuousRep (Submodule.smul_mem _ c hu))
      ((continuousOn_continuousRep hu).const_smul c)
      (fun y hy ↦ continuousRep_smul_apply c hu _ hy)
    have hx' : continuousRep (Submodule.smul_mem _ c hu) x = c * continuousRep hu x := hsmul hx.2
    rw [hx', hpu_eq hx, Pi.smul_apply, smul_eq_mul]

@[simp]
theorem mem_lagrangeSpace_iff (Ω : Opens (EuclideanSpace ℝ (Fin d)))
    (cells : Set (Set (EuclideanSpace ℝ (Fin d)))) (k : ℕ)
    (u : TauCeti.W1p MeasureTheory.volume Ω 2) :
    u ∈ lagrangeSpace Ω cells k ↔
      ∃ hu : u ∈ h1ContinuousSubmodule Ω, ∀ K ∈ cells,
        ∃ p ∈ Module.polyFunSubmodule (EuclideanSpace ℝ (Fin d)) k,
          Set.EqOn (continuousRep hu) p (K ∩ closure (Ω : Set (EuclideanSpace ℝ (Fin d)))) :=
  Iff.rfl

theorem lagrangeSpace_le_h1ContinuousSubmodule (Ω : Opens (EuclideanSpace ℝ (Fin d)))
    (cells : Set (Set (EuclideanSpace ℝ (Fin d)))) (k : ℕ) :
    lagrangeSpace Ω cells k ≤ h1ContinuousSubmodule Ω :=
  fun _ hu ↦ hu.1

theorem lagrangeSpace_mono (Ω : Opens (EuclideanSpace ℝ (Fin d)))
    (cells : Set (Set (EuclideanSpace ℝ (Fin d)))) {k m : ℕ} (hkm : k ≤ m) :
    lagrangeSpace Ω cells k ≤ lagrangeSpace Ω cells m := by
  rintro u ⟨hu, hpu⟩
  refine ⟨hu, fun K hK ↦ ?_⟩
  obtain ⟨p, hp, hpeq⟩ := hpu K hK
  exact ⟨p, Module.polyFunSubmodule_mono hkm hp, hpeq⟩

theorem constW1p_mem_lagrangeSpace {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hfin : volume (Ω : Set (EuclideanSpace ℝ (Fin d))) < ⊤)
    (cells : Set (Set (EuclideanSpace ℝ (Fin d)))) (k : ℕ) (c : ℝ) :
    TauCeti.PDE.constW1p hfin c ∈ lagrangeSpace Ω cells k := by
  refine ⟨constW1p_mem_h1ContinuousSubmodule hfin c, fun _ _ ↦ ⟨fun _ ↦ c, ?_, fun _ hx ↦ ?_⟩⟩
  · rw [Module.mem_polyFunSubmodule_euclidean_iff]
    refine ⟨MvPolynomial.C c, ?_, fun _ ↦ by simp⟩
    rw [MvPolynomial.mem_restrictTotalDegree, MvPolynomial.totalDegree_C]
    exact Nat.zero_le k
  · exact continuousRep_eqOn_closure_of_ae_eq (constW1p_mem_h1ContinuousSubmodule hfin c)
      continuousOn_const (TauCeti.PDE.value_constW1p_ae hfin c) hx.2

theorem coordW1p_mem_lagrangeSpace {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hbdd : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (cells : Set (Set (EuclideanSpace ℝ (Fin d)))) {k : ℕ} (hk : 1 ≤ k) (i : Fin d) :
    coordW1p Ω hbdd i ∈ lagrangeSpace Ω cells k := by
  refine ⟨coordW1p_mem_h1ContinuousSubmodule Ω hbdd i,
    fun _ _ ↦ ⟨fun x ↦ x i, ?_, fun _ hx ↦ ?_⟩⟩
  · rw [Module.mem_polyFunSubmodule_euclidean_iff]
    refine ⟨MvPolynomial.X i, ?_, fun _ ↦ by simp⟩
    rw [MvPolynomial.mem_restrictTotalDegree]
    exact (MvPolynomial.totalDegree_X i).le.trans hk
  · exact continuousRep_eqOn_closure_of_ae_eq (coordW1p_mem_h1ContinuousSubmodule Ω hbdd i)
      (EuclideanSpace.proj i).continuous.continuousOn (value_coordW1p_ae hbdd i) hx.2

/-- Zero-mean scalar subspace `Q_h = { v ∈ V_h : ∫_Ω v = 0 }` (requiring integrability on
general `Ω` to avoid Bochner zero-default; equivalent to `∫_Ω v = 0` when `volume Ω < ⊤`). -/
@[expose]
def zeroMeanScalarSubmodule (Ω : Opens (EuclideanSpace ℝ (Fin d)))
    (Vh : Submodule ℝ (TauCeti.W1p MeasureTheory.volume Ω 2)) : Submodule ℝ Vh :=
  (TauCeti.PDE.l2ZeroMeanSubmodule Ω).comap
    (TauCeti.W1p.valueL.toLinearMap.comp Vh.subtype)

@[simp]
theorem zeroMeanScalarSubmodule_mem_iff (Ω : Opens (EuclideanSpace ℝ (Fin d)))
    (Vh : Submodule ℝ (TauCeti.W1p MeasureTheory.volume Ω 2)) (v : Vh) :
    v ∈ zeroMeanScalarSubmodule Ω Vh ↔
      Integrable (TauCeti.W1p.value (v : TauCeti.W1p MeasureTheory.volume Ω 2) :
          EuclideanSpace ℝ (Fin d) → ℝ)
        (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) ∧
      ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
        TauCeti.W1p.value (v : TauCeti.W1p MeasureTheory.volume Ω 2) x = 0 := by
  rw [zeroMeanScalarSubmodule, Submodule.mem_comap, LinearMap.comp_apply,
    Submodule.coe_subtype, ContinuousLinearMap.coe_coe, TauCeti.W1p.valueL_apply,
    TauCeti.PDE.mem_l2ZeroMeanSubmodule_iff]

theorem zeroMeanScalarSubmodule_mem_iff_of_measure_lt_top
    {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hfin : volume (Ω : Set (EuclideanSpace ℝ (Fin d))) < ⊤)
    (Vh : Submodule ℝ (TauCeti.W1p MeasureTheory.volume Ω 2)) (v : Vh) :
    v ∈ zeroMeanScalarSubmodule Ω Vh ↔
      ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
        TauCeti.W1p.value (v : TauCeti.W1p MeasureTheory.volume Ω 2) x = 0 := by
  simpa [zeroMeanScalarSubmodule] using
    TauCeti.PDE.mem_l2ZeroMeanSubmodule_iff_of_measure_lt_top hfin
      (TauCeti.W1p.value (v : TauCeti.W1p MeasureTheory.volume Ω 2))

/-- Equivalence between `zeroMeanScalarSubmodule Ω Vh` and the intersection submodule
`Vh ⊓ (l2ZeroMeanSubmodule Ω).comap W1p.valueL.toLinearMap` in `W^{1,2}(Ω)`. -/
def zeroMeanScalarSubmoduleEquiv (Ω : Opens (EuclideanSpace ℝ (Fin d)))
    (Vh : Submodule ℝ (TauCeti.W1p MeasureTheory.volume Ω 2)) :
    zeroMeanScalarSubmodule Ω Vh ≃ₗ[ℝ]
      ↥(Vh ⊓ (TauCeti.PDE.l2ZeroMeanSubmodule Ω).comap TauCeti.W1p.valueL.toLinearMap) where
  toFun v := ⟨v.1.1, v.1.2, v.2⟩
  invFun w := ⟨⟨w.1, w.2.1⟩, w.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Vector-valued conforming degree-`k` Lagrange finite element space `(V_h^k)^d ⊆ H¹(Ω; ℝ^d)`. -/
@[expose]
def vectorLagrangeSubmodule (Ω : Opens (EuclideanSpace ℝ (Fin d)))
    (cells : Set (Set (EuclideanSpace ℝ (Fin d)))) (k : ℕ) :
    Submodule ℝ (TauCeti.PDE.SobolevH1Vec Ω) where
  carrier := {v | ∀ i : Fin d, v i ∈ lagrangeSpace Ω cells k}
  zero_mem' := fun _ ↦ zero_mem _
  add_mem' := fun hu hv i ↦ add_mem (hu i) (hv i)
  smul_mem' := fun c _ hu i ↦ Submodule.smul_mem _ c (hu i)

@[simp]
theorem mem_vectorLagrangeSubmodule_iff (Ω : Opens (EuclideanSpace ℝ (Fin d)))
    (cells : Set (Set (EuclideanSpace ℝ (Fin d)))) (k : ℕ)
    (v : TauCeti.PDE.SobolevH1Vec Ω) :
    v ∈ vectorLagrangeSubmodule Ω cells k ↔ ∀ i : Fin d, v i ∈ lagrangeSpace Ω cells k :=
  Iff.rfl

end ConformingSpaces

/-! ### Section 3: Sobolev `H¹` Gauss--Green IBP and Zero-Normal-Flux Spaces -/

section IntegrationByParts

variable {d : ℕ}

private theorem integrable_w1pPartialDerivL_mul_value
    {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (w ψ : TauCeti.W1p MeasureTheory.volume Ω 2) (i : Fin d) :
    Integrable (fun x ↦ TauCeti.PDE.w1pPartialDerivL i w x * TauCeti.W1p.value ψ x)
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) :=
  (Lp.memLp (TauCeti.PDE.w1pPartialDerivL i w)).integrable_mul
    (Lp.memLp (TauCeti.W1p.value ψ))

private theorem integrable_value_mul_w1pPartialDerivL
    {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (w ψ : TauCeti.W1p MeasureTheory.volume Ω 2) (i : Fin d) :
    Integrable (fun x ↦ TauCeti.W1p.value w x * TauCeti.PDE.w1pPartialDerivL i ψ x)
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) :=
  (Lp.memLp (TauCeti.W1p.value w)).integrable_mul
    (Lp.memLp (TauCeti.PDE.w1pPartialDerivL i ψ))

private theorem integrable_smoothDomainTrace_mul_grad (hd : 2 ≤ d)
    {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ : TauCeti.PDE.IsSmoothBoundedDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    {ρ : EuclideanSpace ℝ (Fin d) → ℝ} (hρ_cd : ContDiff ℝ ∞ ρ)
    (w ψ : TauCeti.W1p MeasureTheory.volume Ω 2) (i : Fin d) :
    Integrable (fun x ↦ TauCeti.PDE.smoothDomainTrace hd hΩ ψ x *
      (TauCeti.PDE.smoothDomainTrace hd hΩ w x * gradient ρ x i))
      (TauCeti.PDE.surfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d)))) := by
  have hfr_cpt : IsCompact (frontier (Ω : Set (EuclideanSpace ℝ (Fin d)))) :=
    hΩ.isCompact_closure.of_isClosed_subset isClosed_frontier frontier_subset_closure
  have hgrad_ρ_cont : Continuous (gradient ρ) :=
    (InnerProductSpace.toDual ℝ _).symm.continuous.comp (hρ_cd.continuous_fderiv (by simp))
  have hprod : Integrable (fun x ↦ TauCeti.PDE.smoothDomainTrace hd hΩ ψ x *
      TauCeti.PDE.smoothDomainTrace hd hΩ w x)
      (TauCeti.PDE.surfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d)))) :=
    (Lp.memLp (TauCeti.PDE.smoothDomainTrace hd hΩ ψ)).integrable_mul
      (Lp.memLp (TauCeti.PDE.smoothDomainTrace hd hΩ w))
  have hbd_cont : Continuous (fun x ↦ gradient ρ x i) :=
    (EuclideanSpace.proj i).continuous.comp hgrad_ρ_cont
  obtain ⟨M, hM⟩ := hfr_cpt.exists_bound_of_continuousOn hbd_cont.norm.continuousOn
  refine (hprod.bdd_mul hbd_cont.aestronglyMeasurable (by
    filter_upwards [TauCeti.PDE.ae_surfaceMeasure_frontier
      (Ω : Set (EuclideanSpace ℝ (Fin d)))] with x hx
    simpa [norm_norm] using hM x hx)).congr (Eventually.of_forall fun x ↦ by ring)

private theorem ibp_w1p_partialDeriv_component (hd : 2 ≤ d)
    {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ : TauCeti.PDE.IsSmoothBoundedDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    {ρ : EuclideanSpace ℝ (Fin d) → ℝ} (hρ_cd : ContDiff ℝ ∞ ρ)
    (hρ_pos : ∀ x ∈ (Ω : Set (EuclideanSpace ℝ (Fin d))), 0 < ρ x)
    (hρ_zero : ∀ x ∈ frontier (Ω : Set (EuclideanSpace ℝ (Fin d))), ρ x = 0)
    (hρ_norm : ∀ x ∈ frontier (Ω : Set (EuclideanSpace ℝ (Fin d))), ‖gradient ρ x‖ = 1)
    (w ψ : TauCeti.W1p MeasureTheory.volume Ω 2) (i : Fin d) :
    ((∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
        TauCeti.PDE.w1pPartialDerivL i w x * TauCeti.W1p.value ψ x) +
      ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
        TauCeti.W1p.value w x * TauCeti.PDE.w1pPartialDerivL i ψ x) =
      -∫ x, TauCeti.PDE.smoothDomainTrace hd hΩ ψ x *
        (TauCeti.PDE.smoothDomainTrace hd hΩ w x * gradient ρ x i)
          ∂TauCeti.PDE.surfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d))) := by
  have hibp := TauCeti.PDE.ibp_w1p_mul_contDiff hd hΩ hρ_cd hρ_pos hρ_zero hρ_norm
    (w := fun _ ↦ EuclideanSpace.single i (1 : ℝ)) contDiff_const w ψ
  have hlhs_ae :
      (fun x ↦ TauCeti.W1p.value w x *
          ⟪TauCeti.W1p.gradient ψ x, EuclideanSpace.single i (1 : ℝ)⟫_ℝ +
        TauCeti.W1p.value ψ x *
          ⟪TauCeti.W1p.gradient w x, EuclideanSpace.single i (1 : ℝ)⟫_ℝ +
        TauCeti.W1p.value w x * TauCeti.W1p.value ψ x *
          TauCeti.PDE.divVec (fun _ ↦ EuclideanSpace.single i (1 : ℝ)) x)
        =ᵐ[volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))]
      fun x ↦ TauCeti.PDE.w1pPartialDerivL i w x * TauCeti.W1p.value ψ x +
        TauCeti.W1p.value w x * TauCeti.PDE.w1pPartialDerivL i ψ x := by
    filter_upwards [TauCeti.PDE.w1pPartialDerivL_apply_ae i ψ,
      TauCeti.PDE.w1pPartialDerivL_apply_ae i w] with x hψ_ae hw_ae
    have hdiv : TauCeti.PDE.divVec (fun _ ↦ EuclideanSpace.single i (1 : ℝ)) x = 0 := by
      rw [TauCeti.PDE.divVec_eq_sum_single (differentiableAt_const _)]; simp
    rw [hψ_ae, hw_ae, hdiv]; ring
  have hrhs_eq :
      (fun x ↦ TauCeti.PDE.smoothDomainTrace hd hΩ w x *
          TauCeti.PDE.smoothDomainTrace hd hΩ ψ x *
          ⟪EuclideanSpace.single i (1 : ℝ), gradient ρ x⟫_ℝ) =
        fun x ↦ TauCeti.PDE.smoothDomainTrace hd hΩ ψ x *
          (TauCeti.PDE.smoothDomainTrace hd hΩ w x * gradient ρ x i) := by
    ext x
    simp only [EuclideanSpace.inner_single_left, conj_trivial, one_mul]
    ring
  have h1 :
      (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
          TauCeti.W1p.value w x *
              ⟪TauCeti.W1p.gradient ψ x, EuclideanSpace.single i (1 : ℝ)⟫_ℝ +
            TauCeti.W1p.value ψ x *
              ⟪TauCeti.W1p.gradient w x, EuclideanSpace.single i (1 : ℝ)⟫_ℝ +
            TauCeti.W1p.value w x * TauCeti.W1p.value ψ x *
              TauCeti.PDE.divVec (fun _ ↦ EuclideanSpace.single i (1 : ℝ)) x) =
        (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
            TauCeti.PDE.w1pPartialDerivL i w x * TauCeti.W1p.value ψ x) +
          ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
            TauCeti.W1p.value w x * TauCeti.PDE.w1pPartialDerivL i ψ x :=
    (integral_congr_ae hlhs_ae).trans
      (integral_add (integrable_w1pPartialDerivL_mul_value w ψ i)
        (integrable_value_mul_w1pPartialDerivL w ψ i))
  have h2 :
      (-∫ x, TauCeti.PDE.smoothDomainTrace hd hΩ w x *
          TauCeti.PDE.smoothDomainTrace hd hΩ ψ x *
          ⟪EuclideanSpace.single i (1 : ℝ), gradient ρ x⟫_ℝ
            ∂TauCeti.PDE.surfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d)))) =
        -∫ x, TauCeti.PDE.smoothDomainTrace hd hΩ ψ x *
          (TauCeti.PDE.smoothDomainTrace hd hΩ w x * gradient ρ x i)
            ∂TauCeti.PDE.surfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d))) :=
    congrArg Neg.neg (congrArg (integral (TauCeti.PDE.surfaceMeasure _)) hrhs_eq)
  exact h1.symm.trans (hibp.trans h2)

/-- Sobolev `H¹` Gauss--Green integration-by-parts identity on any smooth bounded domain
`Ω ⊆ ℝ^d` (`d ≥ 2`) with smooth defining function `ρ` (`∇ρ` is the inward unit normal). -/
theorem ibp_sobolevDivL_w1p (hd : 2 ≤ d) {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ : TauCeti.PDE.IsSmoothBoundedDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    {ρ : EuclideanSpace ℝ (Fin d) → ℝ} (hρ_cd : ContDiff ℝ ∞ ρ)
    (hρ_pos : ∀ x ∈ (Ω : Set (EuclideanSpace ℝ (Fin d))), 0 < ρ x)
    (hρ_zero : ∀ x ∈ frontier (Ω : Set (EuclideanSpace ℝ (Fin d))), ρ x = 0)
    (hρ_norm : ∀ x ∈ frontier (Ω : Set (EuclideanSpace ℝ (Fin d))), ‖gradient ρ x‖ = 1)
    (v : TauCeti.PDE.SobolevH1Vec Ω) (ψ : TauCeti.W1p MeasureTheory.volume Ω 2) :
    (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
        TauCeti.PDE.sobolevDivL v x * TauCeti.W1p.value ψ x) +
      (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
        ∑ i : Fin d, TauCeti.W1p.value (v i) x * TauCeti.PDE.w1pPartialDerivL i ψ x) =
      -∫ x, TauCeti.PDE.smoothDomainTrace hd hΩ ψ x *
        (∑ i : Fin d, TauCeti.PDE.smoothDomainTrace hd hΩ (v i) x * gradient ρ x i)
          ∂TauCeti.PDE.surfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d))) := by
  have hdiv_ae :
      (fun x ↦ TauCeti.PDE.sobolevDivL v x * TauCeti.W1p.value ψ x)
        =ᵐ[volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))]
      fun x ↦ ∑ i : Fin d, TauCeti.PDE.w1pPartialDerivL i (v i) x * TauCeti.W1p.value ψ x := by
    have hsum_lp :
        (TauCeti.PDE.sobolevDivL v : EuclideanSpace ℝ (Fin d) → ℝ)
          =ᵐ[volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))]
        fun x ↦ ∑ i : Fin d, TauCeti.PDE.w1pPartialDerivL i (v i) x := by
      rw [TauCeti.PDE.sobolevDivL_apply]
      exact Lp.coeFn_fun_finsetSum Finset.univ fun i ↦ TauCeti.PDE.w1pPartialDerivL i (v i)
    filter_upwards [hsum_lp] with x hx; rw [hx, Finset.sum_mul]
  have hvol1 :
      (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
          TauCeti.PDE.sobolevDivL v x * TauCeti.W1p.value ψ x) =
        ∑ i : Fin d, ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
          TauCeti.PDE.w1pPartialDerivL i (v i) x * TauCeti.W1p.value ψ x := by
    rw [integral_congr_ae hdiv_ae,
      integral_finsetSum Finset.univ fun i _ ↦ integrable_w1pPartialDerivL_mul_value (v i) ψ i]
  have hvol2 :
      (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
          ∑ i : Fin d, TauCeti.W1p.value (v i) x * TauCeti.PDE.w1pPartialDerivL i ψ x) =
        ∑ i : Fin d, ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
          TauCeti.W1p.value (v i) x * TauCeti.PDE.w1pPartialDerivL i ψ x :=
    integral_finsetSum Finset.univ fun i _ ↦ integrable_value_mul_w1pPartialDerivL (v i) ψ i
  have hsurf :
      (∑ i : Fin d,
        -∫ x, TauCeti.PDE.smoothDomainTrace hd hΩ ψ x *
          (TauCeti.PDE.smoothDomainTrace hd hΩ (v i) x * gradient ρ x i)
            ∂TauCeti.PDE.surfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d)))) =
      -∫ x, TauCeti.PDE.smoothDomainTrace hd hΩ ψ x *
        (∑ i : Fin d, TauCeti.PDE.smoothDomainTrace hd hΩ (v i) x * gradient ρ x i)
          ∂TauCeti.PDE.surfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d))) := by
    rw [Finset.sum_neg_distrib]
    congr 1
    rw [← integral_finsetSum (μ := TauCeti.PDE.surfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d))))
      Finset.univ fun i _ ↦ integrable_smoothDomainTrace_mul_grad hd hΩ hρ_cd (v i) ψ i]
    exact integral_congr_ae (Eventually.of_forall fun x ↦ (Finset.mul_sum _ _ _).symm)
  rw [hvol1, hvol2, ← Finset.sum_add_distrib]
  refine (Finset.sum_congr rfl fun i _ ↦ ?_).trans hsurf
  exact ibp_w1p_partialDeriv_component hd hΩ hρ_cd hρ_pos hρ_zero hρ_norm (v i) ψ i

/-- Zero-normal-flux corollary of `ibp_sobolevDivL_w1p` on smooth bounded domains. -/
theorem ibp_zeroNormalFlux_of_smoothDomain (hd : 2 ≤ d)
    {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ : TauCeti.PDE.IsSmoothBoundedDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    {ρ : EuclideanSpace ℝ (Fin d) → ℝ} (hρ_cd : ContDiff ℝ ∞ ρ)
    (hρ_pos : ∀ x ∈ (Ω : Set (EuclideanSpace ℝ (Fin d))), 0 < ρ x)
    (hρ_zero : ∀ x ∈ frontier (Ω : Set (EuclideanSpace ℝ (Fin d))), ρ x = 0)
    (hρ_norm : ∀ x ∈ frontier (Ω : Set (EuclideanSpace ℝ (Fin d))), ‖gradient ρ x‖ = 1)
    {v : TauCeti.PDE.SobolevH1Vec Ω}
    (hflux :
      (fun x ↦ ∑ i : Fin d, TauCeti.PDE.smoothDomainTrace hd hΩ (v i) x * gradient ρ x i)
        =ᵐ[TauCeti.PDE.surfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d)))] 0)
    (ψ : TauCeti.W1p MeasureTheory.volume Ω 2) :
    (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
        TauCeti.PDE.sobolevDivL v x * TauCeti.W1p.value ψ x) +
      (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
        ∑ i : Fin d, TauCeti.W1p.value (v i) x * TauCeti.PDE.w1pPartialDerivL i ψ x) = 0 := by
  rw [ibp_sobolevDivL_w1p hd hΩ hρ_cd hρ_pos hρ_zero hρ_norm v ψ]
  have h0 :
      ∫ x, TauCeti.PDE.smoothDomainTrace hd hΩ ψ x *
        (∑ i : Fin d, TauCeti.PDE.smoothDomainTrace hd hΩ (v i) x * gradient ρ x i)
          ∂TauCeti.PDE.surfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d))) = 0 :=
    integral_eq_zero_of_ae (by filter_upwards [hflux] with x hx; simp [hx])
  rw [h0, neg_zero]

/-- Conforming `P₂` vector Lagrange subspace with vanishing normal trace on a smooth bounded
domain `Ω`. -/
@[expose]
def smoothDomainZeroNormalSubmodule (hd : 2 ≤ d)
    {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ : TauCeti.PDE.IsSmoothBoundedDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (ρ : EuclideanSpace ℝ (Fin d) → ℝ)
    (cells : Set (Set (EuclideanSpace ℝ (Fin d)))) :
    Submodule ℝ (TauCeti.PDE.SobolevH1Vec Ω) where
  carrier := {v | v ∈ vectorLagrangeSubmodule Ω cells 2 ∧
    (fun x ↦ ∑ i : Fin d, TauCeti.PDE.smoothDomainTrace hd hΩ (v i) x * gradient ρ x i)
      =ᵐ[TauCeti.PDE.surfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d)))] 0}
  zero_mem' := by
    refine ⟨zero_mem _, ?_⟩
    filter_upwards [Lp.coeFn_zero ℝ 2
      (TauCeti.PDE.surfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d))))] with x hx
    simp only [Pi.zero_apply] at hx ⊢
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    have h0 : ((0 : TauCeti.PDE.SobolevH1Vec Ω) i) = 0 := PiLp.zero_apply _ i
    rw [h0, map_zero, hx, zero_mul]
  add_mem' := by
    rintro u v ⟨hu_mem, hu_flux⟩ ⟨hv_mem, hv_flux⟩
    refine ⟨add_mem hu_mem hv_mem, ?_⟩
    have hae : ∀ i : Fin d,
        (TauCeti.PDE.smoothDomainTrace hd hΩ (u i + v i) : EuclideanSpace ℝ (Fin d) → ℝ)
          =ᵐ[TauCeti.PDE.surfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d)))]
        fun x ↦ TauCeti.PDE.smoothDomainTrace hd hΩ (u i) x +
          TauCeti.PDE.smoothDomainTrace hd hΩ (v i) x := fun i ↦ by
      rw [map_add]; exact Lp.coeFn_add _ _
    filter_upwards [ae_all_iff.2 hae, hu_flux, hv_flux] with x hadd hu0 hv0
    simp only [Pi.zero_apply] at hu0 hv0 ⊢
    have hsplit :
        (∑ i : Fin d, TauCeti.PDE.smoothDomainTrace hd hΩ ((u + v) i) x * gradient ρ x i) =
          (∑ i : Fin d, TauCeti.PDE.smoothDomainTrace hd hΩ (u i) x * gradient ρ x i) +
            ∑ i : Fin d, TauCeti.PDE.smoothDomainTrace hd hΩ (v i) x * gradient ρ x i := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hci : (u + v) i = u i + v i := PiLp.add_apply _ u v i
      rw [hci, hadd i, add_mul]
    rw [hsplit, hu0, hv0, add_zero]
  smul_mem' := by
    rintro c u ⟨hu_mem, hu_flux⟩
    refine ⟨Submodule.smul_mem _ c hu_mem, ?_⟩
    have hae : ∀ i : Fin d,
        (TauCeti.PDE.smoothDomainTrace hd hΩ (c • u i) : EuclideanSpace ℝ (Fin d) → ℝ)
          =ᵐ[TauCeti.PDE.surfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d)))]
        fun x ↦ c * TauCeti.PDE.smoothDomainTrace hd hΩ (u i) x := fun i ↦ by
      rw [map_smul]; exact Lp.coeFn_smul c _
    filter_upwards [ae_all_iff.2 hae, hu_flux] with x hsm hu0
    simp only [Pi.zero_apply] at hu0 ⊢
    have hpull :
        (∑ i : Fin d, TauCeti.PDE.smoothDomainTrace hd hΩ ((c • u) i) x * gradient ρ x i) =
          c * ∑ i : Fin d, TauCeti.PDE.smoothDomainTrace hd hΩ (u i) x * gradient ρ x i := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hci : (c • u) i = c • u i := PiLp.smul_apply _ c u i
      rw [hci, hsm i, mul_assoc]
    rw [hpull, hu0, mul_zero]

@[simp]
theorem mem_smoothDomainZeroNormalSubmodule_iff (hd : 2 ≤ d)
    {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ : TauCeti.PDE.IsSmoothBoundedDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (ρ : EuclideanSpace ℝ (Fin d) → ℝ)
    (cells : Set (Set (EuclideanSpace ℝ (Fin d)))) (v : TauCeti.PDE.SobolevH1Vec Ω) :
    v ∈ smoothDomainZeroNormalSubmodule hd hΩ ρ cells ↔
      v ∈ vectorLagrangeSubmodule Ω cells 2 ∧
      (fun x ↦ ∑ i : Fin d, TauCeti.PDE.smoothDomainTrace hd hΩ (v i) x * gradient ρ x i)
        =ᵐ[TauCeti.PDE.surfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d)))] 0 :=
  Iff.rfl

theorem smoothDomainZeroNormalSubmodule_le_vectorLagrangeSubmodule (hd : 2 ≤ d)
    {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ : TauCeti.PDE.IsSmoothBoundedDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (ρ : EuclideanSpace ℝ (Fin d) → ℝ)
    (cells : Set (Set (EuclideanSpace ℝ (Fin d)))) :
    smoothDomainZeroNormalSubmodule hd hΩ ρ cells ≤ vectorLagrangeSubmodule Ω cells 2 :=
  fun _ hv ↦ hv.1

theorem zero_mem_smoothDomainZeroNormalSubmodule (hd : 2 ≤ d)
    {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ : TauCeti.PDE.IsSmoothBoundedDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (ρ : EuclideanSpace ℝ (Fin d) → ℝ)
    (cells : Set (Set (EuclideanSpace ℝ (Fin d)))) :
    (0 : TauCeti.PDE.SobolevH1Vec Ω) ∈ smoothDomainZeroNormalSubmodule hd hΩ ρ cells :=
  zero_mem _

theorem ibp_zeroNormalFlux_smoothDomainZeroNormalSubmodule (hd : 2 ≤ d)
    {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ : TauCeti.PDE.IsSmoothBoundedDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    {ρ : EuclideanSpace ℝ (Fin d) → ℝ} (hρ_cd : ContDiff ℝ ∞ ρ)
    (hρ_pos : ∀ x ∈ (Ω : Set (EuclideanSpace ℝ (Fin d))), 0 < ρ x)
    (hρ_zero : ∀ x ∈ frontier (Ω : Set (EuclideanSpace ℝ (Fin d))), ρ x = 0)
    (hρ_norm : ∀ x ∈ frontier (Ω : Set (EuclideanSpace ℝ (Fin d))), ‖gradient ρ x‖ = 1)
    {cells : Set (Set (EuclideanSpace ℝ (Fin d)))}
    {v : TauCeti.PDE.SobolevH1Vec Ω}
    (hv : v ∈ smoothDomainZeroNormalSubmodule hd hΩ ρ cells)
    (ψ : TauCeti.W1p MeasureTheory.volume Ω 2) :
    (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
        TauCeti.PDE.sobolevDivL v x * TauCeti.W1p.value ψ x) +
      (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
        ∑ i : Fin d, TauCeti.W1p.value (v i) x * TauCeti.PDE.w1pPartialDerivL i ψ x) = 0 :=
  ibp_zeroNormalFlux_of_smoothDomain hd hΩ hρ_cd hρ_pos hρ_zero hρ_norm hv.2 ψ

/-- Periodic Gauss--Green integration by parts on the hypercube `(0, L)^d ⊆ Fin d → ℝ` for `C¹`
`L`-periodic functions `(v, ψ)`. -/
theorem ibp_zeroNormalFlux_of_periodic {d : ℕ} {L : ℝ} (hL : 0 < L)
    {v : (Fin d → ℝ) → (Fin d → ℝ)} {ψ : (Fin d → ℝ) → ℝ}
    (hv : ContDiff ℝ 1 v) (hψ : ContDiff ℝ 1 ψ)
    (hv_per : ∀ i : Fin d, Function.Periodic v (Pi.single i L))
    (hψ_per : ∀ i : Fin d, Function.Periodic ψ (Pi.single i L)) :
    (∫ x in Set.univ.pi (fun _ : Fin d ↦ Set.Ioo (0 : ℝ) L),
        (∑ i : Fin d, fderiv ℝ (fun y ↦ v y i) x (Pi.single i 1)) * ψ x) +
      (∫ x in Set.univ.pi (fun _ : Fin d ↦ Set.Ioo (0 : ℝ) L),
        ∑ i : Fin d, v x i * fderiv ℝ ψ x (Pi.single i 1)) = 0 := by
  cases d with
  | zero => simp
  | succ n =>
    let Q : Set (Fin (n + 1) → ℝ) := Set.univ.pi fun _ ↦ Set.Ioo (0 : ℝ) L
    let Qcl : Set (Fin (n + 1) → ℝ) := Set.univ.pi fun _ ↦ Set.Icc (0 : ℝ) L
    have hQcl_cpt : IsCompact Qcl := isCompact_univ_pi fun _ ↦ isCompact_Icc
    have hvol_Ioo : IsFiniteMeasure (volume.restrict (Set.Ioo (0 : ℝ) L)) :=
      ⟨by simp [Real.volume_Ioo]⟩
    have hμ_eq : volume.restrict Q =
        Measure.pi (fun _ : Fin (n + 1) ↦ volume.restrict (Set.Ioo (0 : ℝ) L)) := by
      rw [MeasureTheory.volume_pi, Measure.restrict_pi_pi]
    have hv_diff : Differentiable ℝ v := hv.differentiable (by simp)
    have hψ_diff : Differentiable ℝ ψ := hψ.differentiable (by simp)
    have hcont_dv : ∀ i : Fin (n + 1),
        Continuous (fun x ↦ fderiv ℝ (fun y ↦ v y i) x (Pi.single i 1)) := fun i ↦
      (((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (n + 1) ↦ ℝ) i).contDiff.comp
        hv).continuous_fderiv (by simp)).clm_apply continuous_const
    have hcont_dψ : ∀ i : Fin (n + 1),
        Continuous (fun x ↦ fderiv ℝ ψ x (Pi.single i 1)) := fun i ↦
      (hψ.continuous_fderiv (by simp)).clm_apply continuous_const
    have hint_Q : ∀ (F : (Fin (n + 1) → ℝ) → ℝ), Continuous F → Integrable F (volume.restrict Q) :=
      fun F hF ↦ by
        obtain ⟨C, hC⟩ := hQcl_cpt.exists_bound_of_continuousOn hF.norm.continuousOn
        have : IsFiniteMeasure (volume.restrict Q) := by rw [hμ_eq]; infer_instance
        refine Integrable.of_bound hF.aestronglyMeasurable (max 0 C) ?_
        filter_upwards [ae_restrict_mem (MeasurableSet.univ_pi fun _ ↦ measurableSet_Ioo)]
          with x hx
        have hbx : |F x| ≤ C := by
          simpa [Real.norm_eq_abs, norm_norm] using
            hC x (Set.pi_mono (fun _ _ ↦ Ioo_subset_Icc_self) hx)
        simpa [Real.norm_eq_abs] using hbx.trans (le_max_right 0 C)
    have hint1 : ∀ i : Fin (n + 1),
        Integrable (fun x ↦ fderiv ℝ (fun y ↦ v y i) x (Pi.single i 1) * ψ x)
          (volume.restrict Q) := fun i ↦ hint_Q _ ((hcont_dv i).mul hψ.continuous)
    have hint2 : ∀ i : Fin (n + 1),
        Integrable (fun x ↦ v x i * fderiv ℝ ψ x (Pi.single i 1))
          (volume.restrict Q) := fun i ↦
      hint_Q _ (((continuous_apply i).comp hv.continuous).mul (hcont_dψ i))
    have hcomp : ∀ i : Fin (n + 1),
        ((∫ x in Q, fderiv ℝ (fun y ↦ v y i) x (Pi.single i 1) * ψ x) +
          ∫ x in Q, v x i * fderiv ℝ ψ x (Pi.single i 1)) = 0 := fun i ↦ by
      let F : (Fin (n + 1) → ℝ) → ℝ := fun x ↦
        fderiv ℝ (fun y ↦ v y i) x (Pi.single i 1) * ψ x +
          v x i * fderiv ℝ ψ x (Pi.single i 1)
      have hF_cont : Continuous F :=
        ((hcont_dv i).mul hψ.continuous).add
          (((continuous_apply i).comp hv.continuous).mul (hcont_dψ i))
      rw [← integral_add (hint1 i) (hint2 i)]
      change ∫ x in Q, F x = 0
      rw [hμ_eq]
      let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) ↦ ℝ) i
      have hmp := measurePreserving_piFinSuccAbove
        (fun _ : Fin (n + 1) ↦ volume.restrict (Set.Ioo (0 : ℝ) L)) i
      have hF_intQ : Integrable F
          (Measure.pi (fun _ : Fin (n + 1) ↦ volume.restrict (Set.Ioo (0 : ℝ) L))) := by
        rw [← hμ_eq]
        exact hint_Q F hF_cont
      have hF_prod : Integrable (fun p : ℝ × (Fin n → ℝ) ↦ F (e.symm p))
          ((volume.restrict (Set.Ioo (0 : ℝ) L)).prod
            (Measure.pi fun _ : Fin n ↦ volume.restrict (Set.Ioo (0 : ℝ) L))) :=
        hmp.symm.integrable_comp_of_integrable hF_intQ
      rw [(hmp.symm.integral_comp' F).symm, integral_prod_symm _ hF_prod]
      refine integral_eq_zero_of_ae (Eventually.of_forall fun y ↦ ?_)
      change ∫ t in Set.Ioo (0 : ℝ) L, F (Fin.insertNth i t y) = 0
      let γ : ℝ → (Fin (n + 1) → ℝ) := fun t ↦ Fin.insertNth i t y
      have hγ_add : ∀ t : ℝ, γ t = γ 0 + t • (Pi.single i 1 : Fin (n + 1) → ℝ) := fun t ↦ by
        ext j
        rcases lt_trichotomy j i with hlt | rfl | hgt
        · simp [γ, Fin.insertNth_apply_below hlt, hlt.ne]
        · simp [γ]
        · simp [γ, Fin.insertNth_apply_above hgt, hgt.ne']
      have hγ_deriv : ∀ t : ℝ, HasDerivAt γ (Pi.single i 1) t := fun t ↦ by
        have hγ' : γ = fun s ↦ γ 0 + s • (Pi.single i 1 : Fin (n + 1) → ℝ) := funext hγ_add
        rw [hγ']
        simpa using
          (hasDerivAt_const t (γ 0)).fun_add ((hasDerivAt_id t).smul_const (Pi.single i 1))
      have hvi_diff : Differentiable ℝ (fun z ↦ v z i) :=
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (n + 1) ↦ ℝ) i).differentiable.comp
          hv_diff
      let g : ℝ → ℝ := fun t ↦ v (γ t) i * ψ (γ t)
      have hg_deriv : ∀ t : ℝ, HasDerivAt g (F (γ t)) t := fun t ↦ by
        have h1 := (hvi_diff (γ t)).hasFDerivAt.comp_hasDerivAt t (hγ_deriv t)
        have h2 := (hψ_diff (γ t)).hasFDerivAt.comp_hasDerivAt t (hγ_deriv t)
        simpa [g, F] using h1.fun_mul h2
      have hslice_int : IntervalIntegrable (fun t ↦ F (γ t)) volume 0 L :=
        (hF_cont.comp (by
          rw [continuous_pi_iff]
          intro j
          rcases lt_trichotomy j i with hlt | rfl | hgt
          · simp [γ, Fin.insertNth_apply_below hlt, continuous_const]
          · simp only [γ, Fin.insertNth_apply_same]; exact continuous_id
          · simp [γ, Fin.insertNth_apply_above hgt, continuous_const])).intervalIntegrable 0 L
      have hIoo_eq : ∫ t in Set.Ioo (0 : ℝ) L, F (γ t) = ∫ t in (0 : ℝ)..L, F (γ t) := by
        rw [Measure.restrict_congr_set Ioo_ae_eq_Ioc, intervalIntegral.integral_of_le hL.le]
      rw [hIoo_eq, intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦ hg_deriv t) hslice_int]
      have hγL : γ L = γ 0 + Pi.single i L := by
        rw [hγ_add L]; congr 1; ext j; simp [Pi.single_apply]
      simp only [g, hγL, hv_per i (γ 0), hψ_per i (γ 0), sub_self]
    calc
      (∫ x in Q, (∑ i : Fin (n + 1), fderiv ℝ (fun y ↦ v y i) x (Pi.single i 1)) * ψ x) +
          ∫ x in Q, ∑ i : Fin (n + 1), v x i * fderiv ℝ ψ x (Pi.single i 1)
          = (∑ i : Fin (n + 1), ∫ x in Q, fderiv ℝ (fun y ↦ v y i) x (Pi.single i 1) * ψ x) +
              ∑ i : Fin (n + 1), ∫ x in Q, v x i * fderiv ℝ ψ x (Pi.single i 1) := by
            congr 1
            · rw [integral_congr_ae (Eventually.of_forall fun x ↦ Finset.sum_mul ..),
                integral_finsetSum Finset.univ fun i _ ↦ hint1 i]
            · rw [integral_finsetSum Finset.univ fun i _ ↦ hint2 i]
      _ = ∑ i : Fin (n + 1),
            ((∫ x in Q, fderiv ℝ (fun y ↦ v y i) x (Pi.single i 1) * ψ x) +
              ∫ x in Q, v x i * fderiv ℝ ψ x (Pi.single i 1)) := by
            rw [← Finset.sum_add_distrib]
      _ = 0 := by simp [hcomp]

/-- Euclidean-space version of `ibp_zeroNormalFlux_of_periodic` over the hypercube
`{x : EuclideanSpace ℝ (Fin d) | ∀ i, x i ∈ Set.Ioo 0 L}`, stated with `TauCeti.PDE.divVec`. -/
theorem ibp_zeroNormalFlux_of_periodic_euclidean {d : ℕ} {L : ℝ} (hL : 0 < L)
    {v : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {ψ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hv : ContDiff ℝ 1 v) (hψ : ContDiff ℝ 1 ψ)
    (hv_per : ∀ i : Fin d, Function.Periodic v (EuclideanSpace.single i L))
    (hψ_per : ∀ i : Fin d, Function.Periodic ψ (EuclideanSpace.single i L)) :
    (∫ x in {x : EuclideanSpace ℝ (Fin d) | ∀ i, x i ∈ Set.Ioo (0 : ℝ) L},
        TauCeti.PDE.divVec v x * ψ x) +
      (∫ x in {x : EuclideanSpace ℝ (Fin d) | ∀ i, x i ∈ Set.Ioo (0 : ℝ) L},
        ∑ i : Fin d, v x i * fderiv ℝ ψ x (EuclideanSpace.single i 1)) = 0 := by
  let toE : (Fin d → ℝ) ≃L[ℝ] EuclideanSpace ℝ (Fin d) :=
    (WithLp.linearEquiv 2 ℝ (Fin d → ℝ)).symm.toContinuousLinearEquiv
  let v₀ : (Fin d → ℝ) → (Fin d → ℝ) := fun x ↦ (v (toE x)).ofLp
  let ψ₀ : (Fin d → ℝ) → ℝ := fun x ↦ ψ (toE x)
  have hv₀ : ContDiff ℝ 1 v₀ :=
    (WithLp.linearEquiv 2 ℝ (Fin d → ℝ)).toContinuousLinearEquiv.contDiff.comp
      (hv.comp toE.contDiff)
  have hψ₀ : ContDiff ℝ 1 ψ₀ := hψ.comp toE.contDiff
  have hsingle : ∀ (x : Fin d → ℝ) (i : Fin d),
      toE (x + Pi.single i L) = toE x + EuclideanSpace.single i L := fun x i ↦ by
    ext j; simp [toE, PiLp.single_apply]
  have hv₀_per : ∀ i : Fin d, Function.Periodic v₀ (Pi.single i L) := fun i x ↦ by
    simp only [v₀, hsingle, hv_per i (toE x)]
  have hψ₀_per : ∀ i : Fin d, Function.Periodic ψ₀ (Pi.single i L) := fun i x ↦ by
    simp only [ψ₀, hsingle, hψ_per i (toE x)]
  have hibp := ibp_zeroNormalFlux_of_periodic hL hv₀ hψ₀ hv₀_per hψ₀_per
  have hmp : MeasurePreserving (MeasurableEquiv.toLp 2 (Fin d → ℝ)).symm
      (volume : Measure (EuclideanSpace ℝ (Fin d))) (volume : Measure (Fin d → ℝ)) :=
    EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin d)
  have hpre :
      {x : EuclideanSpace ℝ (Fin d) | ∀ i, x i ∈ Set.Ioo (0 : ℝ) L} =
        (MeasurableEquiv.toLp 2 (Fin d → ℝ)).symm ⁻¹'
          (Set.univ.pi fun _ : Fin d ↦ Set.Ioo (0 : ℝ) L) := by ext x; simp
  have hmp_res := hmp.restrict_preimage_emb
    (MeasurableEquiv.toLp 2 (Fin d → ℝ)).symm.measurableEmbedding
    (Set.univ.pi fun _ : Fin d ↦ Set.Ioo (0 : ℝ) L)
  rw [← hpre] at hmp_res
  have hd_v : ∀ x : Fin d → ℝ,
      TauCeti.PDE.divVec v (toE x) =
        ∑ i : Fin d, fderiv ℝ (fun y ↦ v₀ y i) x (Pi.single i 1) := fun x ↦ by
    rw [TauCeti.PDE.divVec_eq_sum_single (hv.differentiable (by simp) (toE x))]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hfd : fderiv ℝ (fun y ↦ v₀ y i) x =
        (fderiv ℝ (fun z ↦ v z i) (toE x)).comp
          (toE : (Fin d → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin d)) := by
      have hcomp :
          fderiv ℝ ((fun z ↦ v z i) ∘ toE) x =
            (fderiv ℝ (fun z ↦ v z i) (toE x)).comp (fderiv ℝ toE x) :=
        fderiv_comp x
          (((EuclideanSpace.proj i).differentiable.comp (hv.differentiable (by simp))) (toE x))
          toE.differentiableAt
      rw [toE.fderiv] at hcomp
      exact hcomp
    rw [hfd, ContinuousLinearMap.comp_apply]
    congr 1
  have hd_ψ : ∀ (i : Fin d) (x : Fin d → ℝ),
      fderiv ℝ ψ (toE x) (EuclideanSpace.single i 1) = fderiv ℝ ψ₀ x (Pi.single i 1) := fun i x ↦ by
    have hfd : fderiv ℝ ψ₀ x =
        (fderiv ℝ ψ (toE x)).comp (toE : (Fin d → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin d)) := by
      have hcomp : fderiv ℝ (ψ ∘ toE) x = (fderiv ℝ ψ (toE x)).comp (fderiv ℝ toE x) :=
        fderiv_comp x (hψ.differentiable (by simp) (toE x)) toE.differentiableAt
      rw [toE.fderiv] at hcomp
      exact hcomp
    rw [hfd, ContinuousLinearMap.comp_apply]
    congr 1
  have hI1 :
      ∫ x in {x : EuclideanSpace ℝ (Fin d) | ∀ i, x i ∈ Set.Ioo (0 : ℝ) L},
          TauCeti.PDE.divVec v x * ψ x =
        ∫ y in Set.univ.pi (fun _ : Fin d ↦ Set.Ioo (0 : ℝ) L),
          (∑ i : Fin d, fderiv ℝ (fun z ↦ v₀ z i) y (Pi.single i 1)) * ψ₀ y := by
    have h1 := hmp_res.integral_comp' (fun y : Fin d → ℝ ↦
      (∑ i : Fin d, fderiv ℝ (fun z ↦ v₀ z i) y (Pi.single i 1)) * ψ₀ y)
    refine (integral_congr_ae (Eventually.of_forall fun x ↦ ?_)).trans h1
    have hx : (MeasurableEquiv.toLp 2 (Fin d → ℝ)).symm x = x.ofLp := rfl
    have hx2 : toE x.ofLp = x := by ext j; rfl
    rw [hx, ← hd_v x.ofLp, hx2]
    rfl
  have hI2 :
      ∫ x in {x : EuclideanSpace ℝ (Fin d) | ∀ i, x i ∈ Set.Ioo (0 : ℝ) L},
          ∑ i : Fin d, v x i * fderiv ℝ ψ x (EuclideanSpace.single i 1) =
        ∫ y in Set.univ.pi (fun _ : Fin d ↦ Set.Ioo (0 : ℝ) L),
          ∑ i : Fin d, v₀ y i * fderiv ℝ ψ₀ y (Pi.single i 1) := by
    have h2 := hmp_res.integral_comp' (fun y : Fin d → ℝ ↦
      ∑ i : Fin d, v₀ y i * fderiv ℝ ψ₀ y (Pi.single i 1))
    refine (integral_congr_ae (Eventually.of_forall fun x ↦ ?_)).trans h2
    have hx : (MeasurableEquiv.toLp 2 (Fin d → ℝ)).symm x = x.ofLp := rfl
    have hx2 : toE x.ofLp = x := by ext j; rfl
    dsimp only; rw [hx]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← hd_ψ i x.ofLp, hx2]; rfl
  rw [hI1, hI2]
  exact hibp

end IntegrationByParts

end Papers.arxiv_2606_12256
