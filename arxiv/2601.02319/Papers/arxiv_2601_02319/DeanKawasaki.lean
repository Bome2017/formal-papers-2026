module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Soumyabrata Saha, Sandeep Jangid, Thibaut
   Arnoulx de Pirey, Juliane U. Klamser, Tridib Sadhu, "A bottom-up approach to fluctuating
   hydrodynamics: Coarse-graining of stochastic lattice gases and the Dean-Kawasaki equation",
   arXiv:2601.02319 (v1), https://arxiv.org/abs/2601.02319. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Topology.Separation.Basic
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Topology.Order.OrderClosed

/-!
# Interacting Brownian Particles and Microscopic Dean–Kawasaki Stress (`arXiv:2601.02319v1`)

This module formalizes the microscopic overdamped Langevin and Dean–Kawasaki identities from
Section 3 (`sec:continuum`) of Saha, Jangid, Arnoulx de Pirey, Klamser, and Sadhu
(`arXiv:2601.02319v1`) under standard Lean axioms.

## Main declarations

- **Overdamped Langevin drift** (`langevinDetDrift`, `sum_langevinDetDrift_eq_zero`): pairwise
  force summation and total-drift cancellation for symmetric `C¹` potentials.
- **Deterministic Dean–Kawasaki current & Irving–Kirkwood 1D stress potential**
  (`dkDetCurrent`, `irvingKirkwoodStress`, `irvingKirkwood_stress_identity`,
  `deriv_irvingKirkwoodStress_eq_neg_dkDetCurrent`): rigorous proof that `j_det(X) = -∂_X Π[ϱ](X)`
  for bounded `C¹` densities `ϱ`.
- **Microscopic Dean–Kawasaki Hamiltonian** (`microDKHamiltonian`,
  `microDKHamiltonian_eq_irvingKirkwood`): integration by parts transferring the spatial derivative
  from the Irving–Kirkwood stress potential onto the response field.
- **Distributional & empirical-measure Irving–Kirkwood calculus** (`empiricalMeasure`,
  `weakDKDetCurrentPairing`, `weakIrvingKirkwoodStressPairing`,
  `weak_irvingKirkwood_stress_identity`, `empirical_irvingKirkwood_stress_identity_force`,
  `empirical_irvingKirkwood_stress_identity`, `empiricalDKHamiltonian`,
  `empirical_microDKHamiltonian_eq_irvingKirkwood`,
  `empirical_microDKHamiltonian_eq_irvingKirkwood_potential`,
  `weakDKDetCurrentPairing_withDensity_eq`, `weakIrvingKirkwoodStressPairing_withDensity_eq`):
  general measure-theoretic weak form covering empirical point-mass densities `∑ δ_{X_i}` and
  singular-at-zero potentials, plus consistency with smooth `C_b¹` densities.

## Source correspondence (`manuscript.tex`, `arXiv:2601.02319v1`)

- Section 3 (`sec:continuum`): `eq:Langevian_eq`, `eq:DK full`, `eq:det_micro_curr`,
  `eq:DK_action_micro`, `eq:micro_DK_Hamiltonian`, and `eq:Irv-Kirk`.

## Axioms

All results are proved unconditionally using only the standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`).
-/

public section
noncomputable section

namespace Papers.arxiv_2601_02319

open MeasureTheory Filter Topology

/-! ### 1. Overdamped Langevin Dynamics -/

/-- Deterministic drift `-μ ∑_{j ≠ i} V'(X_i - X_j)` of the `i`-th particle in the overdamped
Langevin system. -/
@[expose] def langevinDetDrift (μ : ℝ) (V : ℝ → ℝ) {N : ℕ} (X : Fin N → ℝ) (i : Fin N) : ℝ :=
  -μ * ∑ j ∈ Finset.univ.erase i, deriv V (X i - X j)

/-- Unapplied definition of `langevinDetDrift`. -/
theorem langevinDetDrift_def (μ : ℝ) (V : ℝ → ℝ) {N : ℕ} :
    langevinDetDrift μ V (N := N) =
      fun X i ↦ -μ * ∑ j ∈ Finset.univ.erase i, deriv V (X i - X j) :=
  rfl

/-- Evaluation of `langevinDetDrift`. -/
@[simp]
theorem langevinDetDrift_apply (μ : ℝ) (V : ℝ → ℝ) {N : ℕ} (X : Fin N → ℝ) (i : Fin N) :
    langevinDetDrift μ V X i = -μ * ∑ j ∈ Finset.univ.erase i, deriv V (X i - X j) :=
  rfl

private lemma deriv_even_eq_neg {V : ℝ → ℝ} (hV : ContDiff ℝ 1 V)
    (hV_even : ∀ r : ℝ, V (-r) = V r) (r : ℝ) :
    deriv V (-r) = -deriv V r := by
  have hd1 : HasDerivAt (fun t : ℝ ↦ V (-t)) (deriv V (-r) * (-1)) r :=
    (hV.differentiable one_ne_zero (-r)).hasDerivAt.comp r (hasDerivAt_neg r)
  have hd2 : HasDerivAt (fun t : ℝ ↦ V (-t)) (deriv V r) r := by
    have hfun : (fun t : ℝ ↦ V (-t)) = V := funext hV_even
    rw [hfun]
    exact (hV.differentiable one_ne_zero r).hasDerivAt
  linarith [hd1.unique hd2]

/-- For an even `C¹` pair potential `V`, the total deterministic drift across all `N` Brownian
particles vanishes by pairwise force antisymmetry. -/
theorem sum_langevinDetDrift_eq_zero {μ : ℝ} {V : ℝ → ℝ} (hV : ContDiff ℝ 1 V)
    (hV_even : ∀ r : ℝ, V (-r) = V r) {N : ℕ} (X : Fin N → ℝ) :
    ∑ i : Fin N, langevinDetDrift μ V X i = 0 := by
  simp only [langevinDetDrift_apply, ← Finset.mul_sum]
  suffices hsum : ∑ i : Fin N, ∑ j ∈ Finset.univ.erase i, deriv V (X i - X j) = 0 by
    rw [hsum, mul_zero]
  have hdiag : ∀ i : Fin N, deriv V (X i - X i) = 0 := fun i ↦ by
    have h0 := deriv_even_eq_neg hV hV_even 0
    simp only [neg_zero] at h0
    have : deriv V 0 = 0 := by linarith
    simpa [sub_self] using this
  have hfull :
      ∑ i : Fin N, ∑ j ∈ Finset.univ.erase i, deriv V (X i - X j) =
        ∑ i : Fin N, ∑ j : Fin N, deriv V (X i - X j) := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i), hdiag i, zero_add]
  rw [hfull]
  have hswap :
      ∑ i : Fin N, ∑ j : Fin N, deriv V (X i - X j) =
        ∑ i : Fin N, ∑ j : Fin N, deriv V (X j - X i) :=
    Finset.sum_comm
  have hneg :
      ∑ i : Fin N, ∑ j : Fin N, deriv V (X j - X i) =
        -(∑ i : Fin N, ∑ j : Fin N, deriv V (X i - X j)) := by
    simp_rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    have := deriv_even_eq_neg hV hV_even (X i - X j)
    rw [neg_sub] at this
    linarith
  linarith

/-! ### 2. Deterministic Dean–Kawasaki Current and Irving–Kirkwood Stress Potential -/

/-- Deterministic Dean–Kawasaki current `j_det(X) = -D_0 ∂_X ϱ(X) - μ ϱ(X) ∫ V'(X - Y) ϱ(Y) dY`.
-/
@[expose] def dkDetCurrent (D0 μ : ℝ) (V ϱ : ℝ → ℝ) (X : ℝ) : ℝ :=
  -D0 * deriv ϱ X - μ * ϱ X * ∫ Y : ℝ, deriv V (X - Y) * ϱ Y

/-- Unapplied definition of `dkDetCurrent`. -/
theorem dkDetCurrent_def (D0 μ : ℝ) (V ϱ : ℝ → ℝ) :
    dkDetCurrent D0 μ V ϱ =
      fun X ↦ -D0 * deriv ϱ X - μ * ϱ X * ∫ Y : ℝ, deriv V (X - Y) * ϱ Y :=
  rfl

/-- Evaluation of `dkDetCurrent`. -/
@[simp]
theorem dkDetCurrent_apply (D0 μ : ℝ) (V ϱ : ℝ → ℝ) (X : ℝ) :
    dkDetCurrent D0 μ V ϱ X =
      -D0 * deriv ϱ X - μ * ϱ X * ∫ Y : ℝ, deriv V (X - Y) * ϱ Y :=
  rfl

/-- One-dimensional Irving–Kirkwood stress potential:
`Π[ϱ](X) = D_0 ϱ(X) - (μ / 2) ∫ V'(Y) Y (∫_0^1 ϱ(X - λ Y) ϱ(X + (1 - λ) Y) dλ) dY`. -/
@[expose] def irvingKirkwoodStress (D0 μ : ℝ) (V ϱ : ℝ → ℝ) (X : ℝ) : ℝ :=
  D0 * ϱ X - (μ / 2) * ∫ Y : ℝ,
    deriv V Y * Y * ∫ lam in (0 : ℝ)..1, ϱ (X - lam * Y) * ϱ (X + (1 - lam) * Y)

/-- Unapplied definition of `irvingKirkwoodStress`. -/
theorem irvingKirkwoodStress_def (D0 μ : ℝ) (V ϱ : ℝ → ℝ) :
    irvingKirkwoodStress D0 μ V ϱ = fun X ↦ D0 * ϱ X - (μ / 2) * ∫ Y : ℝ,
      deriv V Y * Y * ∫ lam in (0 : ℝ)..1, ϱ (X - lam * Y) * ϱ (X + (1 - lam) * Y) :=
  rfl

/-- Evaluation of `irvingKirkwoodStress`. -/
@[simp]
theorem irvingKirkwoodStress_apply (D0 μ : ℝ) (V ϱ : ℝ → ℝ) (X : ℝ) :
    irvingKirkwoodStress D0 μ V ϱ X = D0 * ϱ X - (μ / 2) * ∫ Y : ℝ,
      deriv V Y * Y * ∫ lam in (0 : ℝ)..1, ϱ (X - lam * Y) * ϱ (X + (1 - lam) * Y) :=
  rfl

private lemma exists_abs_bound_of_hasCompactSupport {f : ℝ → ℝ}
    (hf_cont : Continuous f) (hf_supp : HasCompactSupport f) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ x : ℝ, |f x| ≤ M := by
  by_cases hne : (tsupport f).Nonempty
  · obtain ⟨x₀, _, hx₀⟩ := hf_supp.isCompact.exists_isMaxOn hne hf_cont.norm.continuousOn
    refine ⟨‖f x₀‖, norm_nonneg _, fun x ↦ ?_⟩
    by_cases hx : x ∈ tsupport f
    · exact hx₀ hx
    · have hf0 : f x = 0 := image_eq_zero_of_notMem_tsupport hx
      rw [hf0, abs_zero]
      exact norm_nonneg _
  · refine ⟨0, le_rfl, fun x ↦ ?_⟩
    have hx : x ∉ tsupport f := fun h ↦ hne ⟨x, h⟩
    rw [image_eq_zero_of_notMem_tsupport hx, abs_zero]

private lemma hasCompactSupport_deriv_of_hasCompactSupport {f : ℝ → ℝ}
    (hf_supp : HasCompactSupport f) :
    HasCompactSupport (deriv f) :=
  HasCompactSupport.of_support_subset_isCompact hf_supp.isCompact support_deriv_subset

private lemma hasCompactSupport_eventually_eq_zero_atBot {f : ℝ → ℝ}
    (hf_supp : HasCompactSupport f) :
    f =ᶠ[Filter.atBot] 0 := by
  obtain ⟨B, hB⟩ := hf_supp.isCompact.bddBelow
  rw [Filter.eventuallyEq_iff_exists_mem]
  refine ⟨Set.Iio B, Filter.Iio_mem_atBot B, fun x hx ↦ ?_⟩
  by_cases hmem : x ∈ tsupport f
  · exact absurd (hB hmem) (not_le.mpr hx)
  · exact image_eq_zero_of_notMem_tsupport hmem

private lemma hasCompactSupport_eventually_eq_zero_atTop {f : ℝ → ℝ}
    (hf_supp : HasCompactSupport f) :
    f =ᶠ[Filter.atTop] 0 := by
  obtain ⟨B, hB⟩ := hf_supp.isCompact.bddAbove
  rw [Filter.eventuallyEq_iff_exists_mem]
  refine ⟨Set.Ioi B, Filter.Ioi_mem_atTop B, fun x hx ↦ ?_⟩
  by_cases hmem : x ∈ tsupport f
  · exact absurd (hB hmem) (not_le.mpr hx)
  · exact image_eq_zero_of_notMem_tsupport hmem

private lemma hasCompactSupport_sq {f : ℝ → ℝ} (hf_supp : HasCompactSupport f) :
    HasCompactSupport (f ^ 2) := by
  have hfun : f ^ 2 = f * f := sq f
  rw [hfun]
  exact hf_supp.mul_right

private lemma hasDerivAt_pairProduct_shift {ϱ : ℝ → ℝ} (hϱ : ContDiff ℝ 1 ϱ)
    (x Y lam : ℝ) :
    HasDerivAt (fun t : ℝ ↦ ϱ (t - lam * Y) * ϱ (t + (1 - lam) * Y))
      (deriv ϱ (x - lam * Y) * ϱ (x + (1 - lam) * Y) +
        ϱ (x - lam * Y) * deriv ϱ (x + (1 - lam) * Y)) x := by
  have hsub : HasDerivAt (fun t : ℝ ↦ t - lam * Y) 1 x :=
    (hasDerivAt_id x).sub_const (lam * Y)
  have hadd : HasDerivAt (fun t : ℝ ↦ t + (1 - lam) * Y) 1 x :=
    (hasDerivAt_id x).add_const ((1 - lam) * Y)
  have hd1 : HasDerivAt (fun t : ℝ ↦ ϱ (t - lam * Y)) (deriv ϱ (x - lam * Y)) x := by
    simpa only [Function.comp_def, mul_one] using
      (hϱ.differentiable one_ne_zero (x - lam * Y)).hasDerivAt.comp x hsub
  have hd2 : HasDerivAt (fun t : ℝ ↦ ϱ (t + (1 - lam) * Y))
      (deriv ϱ (x + (1 - lam) * Y)) x := by
    simpa only [Function.comp_def, mul_one] using
      (hϱ.differentiable one_ne_zero (x + (1 - lam) * Y)).hasDerivAt.comp x hadd
  exact hd1.mul hd2

private lemma hasDerivAt_pairProduct_param {ϱ : ℝ → ℝ} (hϱ : ContDiff ℝ 1 ϱ)
    (X Y lam : ℝ) :
    HasDerivAt (fun s : ℝ ↦ ϱ (X - s * Y) * ϱ (X + (1 - s) * Y))
      (-Y * (deriv ϱ (X - lam * Y) * ϱ (X + (1 - lam) * Y) +
        ϱ (X - lam * Y) * deriv ϱ (X + (1 - lam) * Y))) lam := by
  have h1 : HasDerivAt (fun s : ℝ ↦ X - s * Y) (-Y) lam := by
    simpa using ((hasDerivAt_id lam).mul_const Y).const_sub X
  have h2 : HasDerivAt (fun s : ℝ ↦ X + (1 - s) * Y) (-Y) lam := by
    have h1s : HasDerivAt (fun s : ℝ ↦ (1 - s) * Y) (-1 * Y) lam :=
      ((hasDerivAt_id lam).const_sub 1).mul_const Y
    simpa using h1s.const_add X
  have hd1 : HasDerivAt (fun s : ℝ ↦ ϱ (X - s * Y)) (deriv ϱ (X - lam * Y) * (-Y)) lam :=
    (hϱ.differentiable one_ne_zero (X - lam * Y)).hasDerivAt.comp lam h1
  have hd2 : HasDerivAt (fun s : ℝ ↦ ϱ (X + (1 - s) * Y))
      (deriv ϱ (X + (1 - lam) * Y) * (-Y)) lam :=
    (hϱ.differentiable one_ne_zero (X + (1 - lam) * Y)).hasDerivAt.comp lam h2
  exact (hd1.mul hd2).congr_deriv (by ring)

private lemma hasDerivAt_ikInnerIntegral {ϱ : ℝ → ℝ} (hϱ : ContDiff ℝ 1 ϱ)
    {M₀ M₁ : ℝ} (hM₀_nn : 0 ≤ M₀) (hM₁_nn : 0 ≤ M₁)
    (hM₀ : ∀ x : ℝ, |ϱ x| ≤ M₀) (hM₁ : ∀ x : ℝ, |deriv ϱ x| ≤ M₁)
    (x₀ Y : ℝ) :
    HasDerivAt
      (fun x : ℝ ↦ ∫ lam in (0 : ℝ)..1, ϱ (x - lam * Y) * ϱ (x + (1 - lam) * Y))
      (∫ lam in (0 : ℝ)..1,
        (deriv ϱ (x₀ - lam * Y) * ϱ (x₀ + (1 - lam) * Y) +
          ϱ (x₀ - lam * Y) * deriv ϱ (x₀ + (1 - lam) * Y))) x₀ := by
  have hc1 : Continuous ϱ := hϱ.continuous
  have hc2 : Continuous (deriv ϱ) := hϱ.continuous_deriv le_rfl
  have hcont_F : ∀ x : ℝ, Continuous (fun lam : ℝ ↦ ϱ (x - lam * Y) * ϱ (x + (1 - lam) * Y)) :=
    fun x ↦ by fun_prop
  have hcont_F' : Continuous (fun lam : ℝ ↦
      deriv ϱ (x₀ - lam * Y) * ϱ (x₀ + (1 - lam) * Y) +
        ϱ (x₀ - lam * Y) * deriv ϱ (x₀ + (1 - lam) * Y)) := by
    fun_prop
  have hres := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := volume.restrict (Set.Ioc (0 : ℝ) 1)) (s := Set.univ) Filter.univ_mem
    (Filter.Eventually.of_forall fun x ↦ (hcont_F x).aestronglyMeasurable)
    ((hcont_F x₀).integrableOn_Ioc)
    hcont_F'.aestronglyMeasurable
    (Filter.Eventually.of_forall fun lam x _ ↦ by
      rw [Real.norm_eq_abs]
      calc |deriv ϱ (x - lam * Y) * ϱ (x + (1 - lam) * Y) +
              ϱ (x - lam * Y) * deriv ϱ (x + (1 - lam) * Y)|
          ≤ |deriv ϱ (x - lam * Y)| * |ϱ (x + (1 - lam) * Y)| +
              |ϱ (x - lam * Y)| * |deriv ϱ (x + (1 - lam) * Y)| := by
            simpa [abs_mul] using abs_add_le
              (deriv ϱ (x - lam * Y) * ϱ (x + (1 - lam) * Y))
              (ϱ (x - lam * Y) * deriv ϱ (x + (1 - lam) * Y))
        _ ≤ M₁ * M₀ + M₀ * M₁ := by
            gcongr
            · exact hM₁ _
            · exact hM₀ _
            · exact hM₀ _
            · exact hM₁ _)
    (integrable_const (M₁ * M₀ + M₀ * M₁))
    (Filter.Eventually.of_forall fun lam x _ ↦ hasDerivAt_pairProduct_shift hϱ x Y lam)
  simp_rw [intervalIntegral.integral_of_le zero_le_one]
  exact hres.2

private lemma mul_ikInnerDeriv_eq_sub {ϱ : ℝ → ℝ} (hϱ : ContDiff ℝ 1 ϱ) (X Y : ℝ) :
    Y * (∫ lam in (0 : ℝ)..1,
      (deriv ϱ (X - lam * Y) * ϱ (X + (1 - lam) * Y) +
        ϱ (X - lam * Y) * deriv ϱ (X + (1 - lam) * Y))) =
      ϱ X * ϱ (X + Y) - ϱ (X - Y) * ϱ X := by
  have hc1 : Continuous ϱ := hϱ.continuous
  have hc2 : Continuous (deriv ϱ) := hϱ.continuous_deriv le_rfl
  have hcont : Continuous (fun lam : ℝ ↦
      -Y * (deriv ϱ (X - lam * Y) * ϱ (X + (1 - lam) * Y) +
        ϱ (X - lam * Y) * deriv ϱ (X + (1 - lam) * Y))) := by
    fun_prop
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (a := (0 : ℝ)) (b := 1)
    (fun lam _ ↦ hasDerivAt_pairProduct_param hϱ X Y lam)
    (hcont.intervalIntegrable 0 1)
  rw [intervalIntegral.integral_const_mul] at hftc
  simp only [zero_mul, sub_zero, one_mul, sub_self, add_zero] at hftc
  linarith

private lemma continuous_ikInnerIntegral {ϱ : ℝ → ℝ} (hϱ : ContDiff ℝ 1 ϱ)
    {M₀ : ℝ} (hM₀_nn : 0 ≤ M₀) (hM₀ : ∀ x : ℝ, |ϱ x| ≤ M₀) (x : ℝ) :
    Continuous (fun Y : ℝ ↦ ∫ lam in (0 : ℝ)..1,
      ϱ (x - lam * Y) * ϱ (x + (1 - lam) * Y)) := by
  have hc : Continuous ϱ := hϱ.continuous
  rw [continuous_iff_continuousAt]
  intro Y₀
  have hcont_F : ∀ Y : ℝ, Continuous (fun lam : ℝ ↦ ϱ (x - lam * Y) * ϱ (x + (1 - lam) * Y)) :=
    fun Y ↦ by fun_prop
  have hcont_Y : ∀ lam : ℝ, Continuous (fun Y : ℝ ↦ ϱ (x - lam * Y) * ϱ (x + (1 - lam) * Y)) :=
    fun lam ↦ by fun_prop
  have hres := continuousAt_of_dominated
    (μ := volume.restrict (Set.Ioc (0 : ℝ) 1)) (x₀ := Y₀)
    (Filter.Eventually.of_forall fun Y ↦ (hcont_F Y).aestronglyMeasurable)
    (Filter.Eventually.of_forall fun Y ↦ Filter.Eventually.of_forall fun lam ↦ by
      rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_mul (hM₀ _) (hM₀ _) (abs_nonneg _) hM₀_nn)
    (integrable_const (M₀ * M₀))
    (Filter.Eventually.of_forall fun lam ↦ (hcont_Y lam).continuousAt)
  simp_rw [intervalIntegral.integral_of_le zero_le_one]
  exact hres

private lemma hasDerivAt_ikOuterIntegral {V ϱ : ℝ → ℝ}
    (hV : ContDiff ℝ 1 V) (hV_int : Integrable (fun Y : ℝ ↦ ‖deriv V Y‖ * (1 + |Y|)))
    (hϱ : ContDiff ℝ 1 ϱ) {M₀ M₁ : ℝ} (hM₀_nn : 0 ≤ M₀) (hM₁_nn : 0 ≤ M₁)
    (hM₀ : ∀ x : ℝ, |ϱ x| ≤ M₀) (hM₁ : ∀ x : ℝ, |deriv ϱ x| ≤ M₁) (X : ℝ) :
    HasDerivAt
      (fun x : ℝ ↦ ∫ Y : ℝ, deriv V Y * Y *
        ∫ lam in (0 : ℝ)..1, ϱ (x - lam * Y) * ϱ (x + (1 - lam) * Y))
      (∫ Y : ℝ, deriv V Y * (ϱ X * ϱ (X + Y) - ϱ (X - Y) * ϱ X)) X := by
  have hc : Continuous ϱ := hϱ.continuous
  have hcont_V' : Continuous (deriv V) := hV.continuous_deriv le_rfl
  have hcont_G : ∀ x : ℝ, Continuous (fun Y : ℝ ↦ deriv V Y * Y *
      ∫ lam in (0 : ℝ)..1, ϱ (x - lam * Y) * ϱ (x + (1 - lam) * Y)) :=
    fun x ↦ (hcont_V'.mul continuous_id).mul (continuous_ikInnerIntegral hϱ hM₀_nn hM₀ x)
  have hcont_G' : Continuous (fun Y : ℝ ↦
      deriv V Y * (ϱ X * ϱ (X + Y) - ϱ (X - Y) * ϱ X)) := by
    fun_prop
  have hG0_int : Integrable (fun Y : ℝ ↦ deriv V Y * Y *
      ∫ lam in (0 : ℝ)..1, ϱ (X - lam * Y) * ϱ (X + (1 - lam) * Y)) := by
    refine (hV_int.const_mul (M₀ * M₀)).mono' (hcont_G X).aestronglyMeasurable
      (Filter.Eventually.of_forall fun Y ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_mul]
    have hinner : |∫ lam in (0 : ℝ)..1, ϱ (X - lam * Y) * ϱ (X + (1 - lam) * Y)| ≤ M₀ * M₀ := by
      rw [intervalIntegral.integral_of_le zero_le_one]
      calc ‖∫ lam in Set.Ioc (0 : ℝ) 1, ϱ (X - lam * Y) * ϱ (X + (1 - lam) * Y)‖
          ≤ (M₀ * M₀) * volume.real (Set.Ioc (0 : ℝ) 1) :=
            norm_setIntegral_le_of_norm_le_const (by simp) fun lam _ ↦ by
              rw [Real.norm_eq_abs, abs_mul]
              exact mul_le_mul (hM₀ _) (hM₀ _) (abs_nonneg _) hM₀_nn
        _ = M₀ * M₀ := by simp
    have hY_le : |Y| ≤ 1 + |Y| := by linarith
    calc |deriv V Y| * |Y| *
            |∫ lam in (0 : ℝ)..1, ϱ (X - lam * Y) * ϱ (X + (1 - lam) * Y)|
        ≤ |deriv V Y| * (1 + |Y|) * (M₀ * M₀) := by
          gcongr
      _ = M₀ * M₀ * (‖deriv V Y‖ * (1 + |Y|)) := by
          rw [Real.norm_eq_abs]
          ring
  have hres := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := volume) (s := Set.univ) (x₀ := X)
    (F := fun x Y ↦ deriv V Y * Y *
      ∫ lam in (0 : ℝ)..1, ϱ (x - lam * Y) * ϱ (x + (1 - lam) * Y))
    (F' := fun x Y ↦ deriv V Y * (ϱ x * ϱ (x + Y) - ϱ (x - Y) * ϱ x))
    Filter.univ_mem
    (Filter.Eventually.of_forall fun x ↦ (hcont_G x).aestronglyMeasurable)
    hG0_int
    hcont_G'.aestronglyMeasurable
    (Filter.Eventually.of_forall fun Y x _ ↦ by
      rw [Real.norm_eq_abs, abs_mul]
      have hdiff_le : |ϱ x * ϱ (x + Y) - ϱ (x - Y) * ϱ x| ≤ 2 * (M₀ * M₀) := by
        calc |ϱ x * ϱ (x + Y) - ϱ (x - Y) * ϱ x|
            ≤ |ϱ x * ϱ (x + Y)| + |ϱ (x - Y) * ϱ x| := abs_sub _ _
          _ = |ϱ x| * |ϱ (x + Y)| + |ϱ (x - Y)| * |ϱ x| := by simp [abs_mul]
          _ ≤ M₀ * M₀ + M₀ * M₀ := by
              gcongr
              · exact hM₀ _
              · exact hM₀ _
              · exact hM₀ _
              · exact hM₀ _
          _ = 2 * (M₀ * M₀) := by ring
      have h1Y : (1 : ℝ) ≤ 1 + |Y| := le_add_of_nonneg_right (abs_nonneg Y)
      calc |deriv V Y| * |ϱ x * ϱ (x + Y) - ϱ (x - Y) * ϱ x|
          ≤ |deriv V Y| * (2 * (M₀ * M₀)) := by gcongr
        _ ≤ |deriv V Y| * (2 * (M₀ * M₀)) * (1 + |Y|) :=
            le_mul_of_one_le_right (by positivity) h1Y
        _ = 2 * (M₀ * M₀) * (‖deriv V Y‖ * (1 + |Y|)) := by
            rw [Real.norm_eq_abs]
            ring)
    (hV_int.const_mul (2 * (M₀ * M₀)))
    (Filter.Eventually.of_forall fun Y x _ ↦ by
      have hd := (hasDerivAt_ikInnerIntegral hϱ hM₀_nn hM₁_nn hM₀ hM₁ x Y).const_mul
        (deriv V Y * Y)
      have hfun : (fun t : ℝ ↦ (deriv V Y * Y) *
          ∫ lam in (0 : ℝ)..1, ϱ (t - lam * Y) * ϱ (t + (1 - lam) * Y)) =
          fun t : ℝ ↦ deriv V Y * Y *
            ∫ lam in (0 : ℝ)..1, ϱ (t - lam * Y) * ϱ (t + (1 - lam) * Y) := by
        ext t; ring
      rw [hfun] at hd
      rw [mul_assoc, mul_ikInnerDeriv_eq_sub hϱ x Y] at hd
      exact hd)
  exact hres.2

private lemma integrable_deriv_potential {V : ℝ → ℝ}
    (hV : ContDiff ℝ 1 V) (hV_int : Integrable (fun Y : ℝ ↦ ‖deriv V Y‖ * (1 + |Y|))) :
    Integrable (fun Y : ℝ ↦ ‖deriv V Y‖) := by
  have hcont_V' : Continuous (deriv V) := hV.continuous_deriv le_rfl
  refine hV_int.mono' hcont_V'.norm.aestronglyMeasurable (Filter.Eventually.of_forall fun Y ↦ ?_)
  rw [Real.norm_eq_abs, abs_norm]
  exact le_mul_of_one_le_right (norm_nonneg _) (le_add_of_nonneg_right (abs_nonneg Y))

private lemma integral_odd_force_pair_eq {V ϱ : ℝ → ℝ}
    (hV : ContDiff ℝ 1 V) (hV_even : ∀ r : ℝ, V (-r) = V r)
    (hV_int : Integrable (fun Y : ℝ ↦ ‖deriv V Y‖ * (1 + |Y|)))
    (hϱ : ContDiff ℝ 1 ϱ) {M₀ : ℝ} (hM₀_nn : 0 ≤ M₀) (hM₀ : ∀ x : ℝ, |ϱ x| ≤ M₀)
    (X : ℝ) :
    ∫ Y : ℝ, deriv V Y * (ϱ X * ϱ (X + Y) - ϱ (X - Y) * ϱ X) =
      -2 * ϱ X * ∫ Z : ℝ, deriv V (X - Z) * ϱ Z := by
  have hcont_V' : Continuous (deriv V) := hV.continuous_deriv le_rfl
  have hcont_ϱ : Continuous ϱ := hϱ.continuous
  have hV'_int : Integrable (fun Y : ℝ ↦ ‖deriv V Y‖) := integrable_deriv_potential hV hV_int
  have hint1 : Integrable (fun Y : ℝ ↦ deriv V Y * (ϱ X * ϱ (X + Y))) := by
    refine (hV'_int.const_mul (M₀ * M₀)).mono'
      (by fun_prop : Continuous fun Y : ℝ ↦ deriv V Y * (ϱ X * ϱ (X + Y))).aestronglyMeasurable
      (Filter.Eventually.of_forall fun Y ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_mul, Real.norm_eq_abs]
    calc |deriv V Y| * (|ϱ X| * |ϱ (X + Y)|)
        ≤ |deriv V Y| * (M₀ * M₀) := by gcongr <;> exact hM₀ _
      _ = M₀ * M₀ * |deriv V Y| := by ring
  have hint2 : Integrable (fun Y : ℝ ↦ deriv V Y * (ϱ (X - Y) * ϱ X)) := by
    refine (hV'_int.const_mul (M₀ * M₀)).mono'
      (by fun_prop : Continuous fun Y : ℝ ↦ deriv V Y * (ϱ (X - Y) * ϱ X)).aestronglyMeasurable
      (Filter.Eventually.of_forall fun Y ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_mul, Real.norm_eq_abs]
    calc |deriv V Y| * (|ϱ (X - Y)| * |ϱ X|)
        ≤ |deriv V Y| * (M₀ * M₀) := by gcongr <;> exact hM₀ _
      _ = M₀ * M₀ * |deriv V Y| := by ring
  have hsplit :
      ∫ Y : ℝ, deriv V Y * (ϱ X * ϱ (X + Y) - ϱ (X - Y) * ϱ X) =
        (∫ Y : ℝ, deriv V Y * (ϱ X * ϱ (X + Y))) -
          (∫ Y : ℝ, deriv V Y * (ϱ (X - Y) * ϱ X)) := by
    simp_rw [mul_sub]
    exact integral_sub hint1 hint2
  have hneg_var :
      ∫ Y : ℝ, deriv V Y * (ϱ X * ϱ (X + Y)) =
        -(∫ Y : ℝ, deriv V Y * (ϱ (X - Y) * ϱ X)) := by
    rw [← integral_neg_eq_self]
    simp_rw [deriv_even_eq_neg hV hV_even, ← sub_eq_add_neg]
    have hfun : (fun Y : ℝ ↦ -deriv V Y * (ϱ X * ϱ (X - Y))) =
        fun Y : ℝ ↦ -(deriv V Y * (ϱ (X - Y) * ϱ X)) := by
      ext Y
      ring
    rw [hfun, integral_neg]
  have hshift :
      ∫ Y : ℝ, deriv V Y * (ϱ (X - Y) * ϱ X) =
        ϱ X * ∫ Z : ℝ, deriv V (X - Z) * ϱ Z := by
    have hmul : (fun Y : ℝ ↦ deriv V Y * (ϱ (X - Y) * ϱ X)) =
        fun Y : ℝ ↦ ϱ X * (deriv V Y * ϱ (X - Y)) := by
      ext Y
      ring
    rw [hmul, integral_const_mul]
    congr 1
    have hsub := integral_sub_left_eq_self (fun Z : ℝ ↦ deriv V (X - Z) * ϱ Z) volume X
    simp only [sub_sub_cancel] at hsub
    exact hsub
  rw [hsplit, hneg_var, hshift]
  ring

/-- **Irving–Kirkwood 1D Stress Identity (Bounded `C¹` Densities)**:
for an even `C¹` pair potential `V` with `‖V'(Y)‖ (1 + |Y|) ∈ L¹(ℝ)` and any `C¹` density `ϱ`
with bounded `ϱ` and `∂_X ϱ`, the deterministic Dean–Kawasaki current equals `-∂_X Π[ϱ](X)`. -/
theorem irvingKirkwood_stress_identity {D0 μ : ℝ} {V ϱ : ℝ → ℝ}
    (hV : ContDiff ℝ 1 V) (hV_even : ∀ r : ℝ, V (-r) = V r)
    (hV_int : Integrable (fun Y : ℝ ↦ ‖deriv V Y‖ * (1 + |Y|)))
    (hϱ : ContDiff ℝ 1 ϱ)
    (hϱ_bdd : ∃ M₀ : ℝ, ∀ x : ℝ, |ϱ x| ≤ M₀)
    (hdϱ_bdd : ∃ M₁ : ℝ, ∀ x : ℝ, |deriv ϱ x| ≤ M₁) (X : ℝ) :
    HasDerivAt (irvingKirkwoodStress D0 μ V ϱ) (-dkDetCurrent D0 μ V ϱ X) X := by
  obtain ⟨M₀, hM₀⟩ := hϱ_bdd
  obtain ⟨M₁, hM₁⟩ := hdϱ_bdd
  have hM₀_nn : 0 ≤ M₀ := (abs_nonneg (ϱ 0)).trans (hM₀ 0)
  have hM₁_nn : 0 ≤ M₁ := (abs_nonneg (deriv ϱ 0)).trans (hM₁ 0)
  have hd1 : HasDerivAt (fun x : ℝ ↦ D0 * ϱ x) (D0 * deriv ϱ X) X :=
    (hϱ.differentiable one_ne_zero X).hasDerivAt.const_mul D0
  have hd2 : HasDerivAt
      (fun x : ℝ ↦ (μ / 2) * ∫ Y : ℝ, deriv V Y * Y *
        ∫ lam in (0 : ℝ)..1, ϱ (x - lam * Y) * ϱ (x + (1 - lam) * Y))
      ((μ / 2) * ∫ Y : ℝ, deriv V Y * (ϱ X * ϱ (X + Y) - ϱ (X - Y) * ϱ X)) X :=
    (hasDerivAt_ikOuterIntegral hV hV_int hϱ hM₀_nn hM₁_nn hM₀ hM₁ X).const_mul (μ / 2)
  rw [irvingKirkwoodStress_def]
  convert hd1.sub hd2 using 1
  rw [integral_odd_force_pair_eq hV hV_even hV_int hϱ hM₀_nn hM₀ X, dkDetCurrent_apply]
  ring

/-- Corollary of `irvingKirkwood_stress_identity` in `deriv` form. -/
theorem deriv_irvingKirkwoodStress_eq_neg_dkDetCurrent {D0 μ : ℝ} {V ϱ : ℝ → ℝ}
    (hV : ContDiff ℝ 1 V) (hV_even : ∀ r : ℝ, V (-r) = V r)
    (hV_int : Integrable (fun Y : ℝ ↦ ‖deriv V Y‖ * (1 + |Y|)))
    (hϱ : ContDiff ℝ 1 ϱ)
    (hϱ_bdd : ∃ M₀ : ℝ, ∀ x : ℝ, |ϱ x| ≤ M₀)
    (hdϱ_bdd : ∃ M₁ : ℝ, ∀ x : ℝ, |deriv ϱ x| ≤ M₁) (X : ℝ) :
    deriv (irvingKirkwoodStress D0 μ V ϱ) X = -dkDetCurrent D0 μ V ϱ X :=
  (irvingKirkwood_stress_identity hV hV_even hV_int hϱ hϱ_bdd hdϱ_bdd X).deriv

/-! ### 3. Microscopic Dean–Kawasaki Hamiltonian Integration by Parts -/

/-- Microscopic Dean–Kawasaki Hamiltonian
`ℋ(ϱ̂, ϱ) = ∫ ∂_X ϱ̂ (D_0 ϱ ∂_X ϱ̂ + j_det) dX`. -/
@[expose] def microDKHamiltonian (D0 μ : ℝ) (V ϱHat ϱ : ℝ → ℝ) : ℝ :=
  ∫ X : ℝ, deriv ϱHat X * (D0 * ϱ X * deriv ϱHat X + dkDetCurrent D0 μ V ϱ X)

/-- Unapplied definition of `microDKHamiltonian`. -/
theorem microDKHamiltonian_def (D0 μ : ℝ) (V ϱHat ϱ : ℝ → ℝ) :
    microDKHamiltonian D0 μ V ϱHat ϱ =
      ∫ X : ℝ, deriv ϱHat X * (D0 * ϱ X * deriv ϱHat X + dkDetCurrent D0 μ V ϱ X) :=
  rfl

/-- Evaluation of `microDKHamiltonian`. -/
@[simp]
theorem microDKHamiltonian_apply (D0 μ : ℝ) (V ϱHat ϱ : ℝ → ℝ) :
    microDKHamiltonian D0 μ V ϱHat ϱ =
      ∫ X : ℝ, deriv ϱHat X * (D0 * ϱ X * deriv ϱHat X + dkDetCurrent D0 μ V ϱ X) :=
  rfl

private lemma continuous_dkDetCurrent {D0 μ : ℝ} {V ϱ : ℝ → ℝ}
    (hV : ContDiff ℝ 1 V) (hV_int : Integrable (fun Y : ℝ ↦ ‖deriv V Y‖ * (1 + |Y|)))
    (hϱ : ContDiff ℝ 1 ϱ) {M₀ : ℝ} (hM₀ : ∀ x : ℝ, |ϱ x| ≤ M₀) :
    Continuous (dkDetCurrent D0 μ V ϱ) := by
  have hcont_V' : Continuous (deriv V) := hV.continuous_deriv le_rfl
  have hcont_ϱ : Continuous ϱ := hϱ.continuous
  have hcont_dϱ : Continuous (deriv ϱ) := hϱ.continuous_deriv le_rfl
  have hV'_int : Integrable (fun Z : ℝ ↦ ‖deriv V Z‖) := integrable_deriv_potential hV hV_int
  have hconv_eq : ∀ X : ℝ, ∫ Y : ℝ, deriv V (X - Y) * ϱ Y =
      ∫ Z : ℝ, deriv V Z * ϱ (X - Z) := by
    intro X
    have hsub := integral_sub_left_eq_self (fun Z : ℝ ↦ deriv V Z * ϱ (X - Z)) volume X
    simpa [sub_sub_cancel] using hsub
  have hconv : Continuous (fun X : ℝ ↦ ∫ Z : ℝ, deriv V Z * ϱ (X - Z)) := by
    rw [continuous_iff_continuousAt]
    intro X₀
    refine continuousAt_of_dominated
      (Filter.Eventually.of_forall fun X ↦
        (by fun_prop : Continuous fun Z : ℝ ↦ deriv V Z * ϱ (X - Z)).aestronglyMeasurable)
      (Filter.Eventually.of_forall fun X ↦ Filter.Eventually.of_forall fun Z ↦ by
        rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs]
        calc |deriv V Z| * |ϱ (X - Z)|
            ≤ |deriv V Z| * M₀ := by gcongr; exact hM₀ _
          _ = M₀ * |deriv V Z| := by ring)
      (hV'_int.const_mul M₀)
      (Filter.Eventually.of_forall fun Z ↦
        (by fun_prop : Continuous fun X : ℝ ↦ deriv V Z * ϱ (X - Z)).continuousAt)
  rw [dkDetCurrent_def]
  simp_rw [hconv_eq]
  fun_prop

/-- **Microscopic Dean–Kawasaki Hamiltonian Integration by Parts**:
replacing `j_det` by `-∂_X Π[ϱ]` and integrating by parts against a compactly supported `C²`
response field `ϱ̂` gives
`ℋ(ϱ̂, ϱ) = ∫ (D_0 ϱ (∂_X ϱ̂)^2 + ∂_X^2 ϱ̂ Π[ϱ]) dX` for any bounded `C¹` density `ϱ`. -/
theorem microDKHamiltonian_eq_irvingKirkwood {D0 μ : ℝ} {V ϱHat ϱ : ℝ → ℝ}
    (hV : ContDiff ℝ 1 V) (hV_even : ∀ r : ℝ, V (-r) = V r)
    (hV_int : Integrable (fun Y : ℝ ↦ ‖deriv V Y‖ * (1 + |Y|)))
    (hϱHat : ContDiff ℝ 2 ϱHat) (hϱHat_supp : HasCompactSupport ϱHat)
    (hϱ : ContDiff ℝ 1 ϱ)
    (hϱ_bdd : ∃ M₀ : ℝ, ∀ x : ℝ, |ϱ x| ≤ M₀)
    (hdϱ_bdd : ∃ M₁ : ℝ, ∀ x : ℝ, |deriv ϱ x| ≤ M₁) :
    microDKHamiltonian D0 μ V ϱHat ϱ =
      ∫ X : ℝ, (D0 * ϱ X * (deriv ϱHat X) ^ 2 +
        deriv (deriv ϱHat) X * irvingKirkwoodStress D0 μ V ϱ X) := by
  obtain ⟨M₀, hM₀⟩ := hϱ_bdd
  have hM₀_nn : 0 ≤ M₀ := (abs_nonneg (ϱ 0)).trans (hM₀ 0)
  let stress := irvingKirkwoodStress D0 μ V ϱ
  let j := dkDetCurrent D0 μ V ϱ
  have hd_ϱHat : ContDiff ℝ 1 (deriv ϱHat) := hϱHat.deriv'
  have hsupp_d1 : HasCompactSupport (deriv ϱHat) :=
    hasCompactSupport_deriv_of_hasCompactSupport hϱHat_supp
  have hsupp_d2 : HasCompactSupport (deriv (deriv ϱHat)) :=
    hasCompactSupport_deriv_of_hasCompactSupport hsupp_d1
  have hsupp_prod : HasCompactSupport (deriv ϱHat * stress) := hsupp_d1.mul_right
  have hcont_stress : Continuous stress :=
    continuous_iff_continuousAt.mpr fun X ↦
      (irvingKirkwood_stress_identity hV hV_even hV_int hϱ ⟨M₀, hM₀⟩ hdϱ_bdd X).continuousAt
  have hcont_j : Continuous j := continuous_dkDetCurrent hV hV_int hϱ hM₀
  have hcont_d1 : Continuous (deriv ϱHat) := hd_ϱHat.continuous
  have hcont_d2 : Continuous (deriv (deriv ϱHat)) := hd_ϱHat.continuous_deriv le_rfl
  have hint_d2stress : Integrable (fun X : ℝ ↦ deriv (deriv ϱHat) X * stress X) :=
    (hcont_d2.mul hcont_stress).integrable_of_hasCompactSupport hsupp_d2.mul_right
  have hint_d1j : Integrable (fun X : ℝ ↦ deriv ϱHat X * j X) :=
    (hcont_d1.mul hcont_j).integrable_of_hasCompactSupport hsupp_d1.mul_right
  have hibp := MeasureTheory.integral_deriv_mul_eq_sub
    (u := deriv ϱHat) (v := stress)
    (u' := deriv (deriv ϱHat)) (v' := fun X ↦ -j X)
    (fun X _ ↦ (hd_ϱHat.differentiable one_ne_zero X).hasDerivAt)
    (fun X _ ↦ irvingKirkwood_stress_identity hV hV_even hV_int hϱ ⟨M₀, hM₀⟩ hdϱ_bdd X)
    (by
      have hfun : deriv (deriv ϱHat) * stress + deriv ϱHat * (fun X ↦ -j X) =
          fun X ↦ deriv (deriv ϱHat) X * stress X - deriv ϱHat X * j X := by
        ext X
        simp [sub_eq_add_neg]
      rw [hfun]
      exact hint_d2stress.sub hint_d1j)
    (tendsto_nhds_of_eventually_eq (hasCompactSupport_eventually_eq_zero_atBot hsupp_prod))
    (tendsto_nhds_of_eventually_eq (hasCompactSupport_eventually_eq_zero_atTop hsupp_prod))
  have hibp_split :
      ∫ X : ℝ, (deriv (deriv ϱHat) X * stress X - deriv ϱHat X * j X) = 0 := by
    simpa [sub_eq_add_neg] using hibp
  rw [integral_sub hint_d2stress hint_d1j] at hibp_split
  have hj_eq_stress :
      ∫ X : ℝ, deriv ϱHat X * j X = ∫ X : ℝ, deriv (deriv ϱHat) X * stress X := by
    linarith
  have hint_kin : Integrable (fun X : ℝ ↦ D0 * ϱ X * (deriv ϱHat X) ^ 2) := by
    have hcont_kin : Continuous (fun X : ℝ ↦ D0 * ϱ X * (deriv ϱHat X) ^ 2) := by
      have hc : Continuous ϱ := hϱ.continuous
      fun_prop
    exact hcont_kin.integrable_of_hasCompactSupport (hasCompactSupport_sq hsupp_d1).mul_left
  rw [microDKHamiltonian_apply]
  have hexpand :
      (fun X : ℝ ↦ deriv ϱHat X * (D0 * ϱ X * deriv ϱHat X + j X)) =
        fun X : ℝ ↦ D0 * ϱ X * (deriv ϱHat X) ^ 2 + deriv ϱHat X * j X := by
    ext X
    ring
  rw [hexpand, integral_add hint_kin hint_d1j, integral_add hint_kin hint_d2stress, hj_eq_stress]

/-! ### 4. Distributional Irving–Kirkwood Identity, Empirical Density, and Singular Potentials -/

/-- Microscopic empirical density measure `ϱ_X = ∑_{i=1}^N δ_{X_i}` of an `N`-particle
configuration `X : Fin N → ℝ`. -/
@[expose] def empiricalMeasure {N : ℕ} (X : Fin N → ℝ) : Measure ℝ :=
  ∑ i : Fin N, Measure.dirac (X i)

/-- Unapplied definition of `empiricalMeasure`. -/
theorem empiricalMeasure_def {N : ℕ} (X : Fin N → ℝ) :
    empiricalMeasure X = ∑ i : Fin N, Measure.dirac (X i) :=
  rfl

/-- Distributional pairing `⟨j_det[ν], ψ⟩` of the deterministic Dean–Kawasaki current for a
density measure `ν` and pair force `F` (`F = V'` off-diagonal) against a `C¹` test function `ψ`:
`D_0 ∫ ψ'(x) dν(x) - μ ∬_{x ≠ y} ψ(x) F(x - y) dν(x) dν(y)`. -/
@[expose] def weakDKDetCurrentPairing (D0 μ : ℝ) (F : ℝ → ℝ) (ν : Measure ℝ)
    (ψ : ℝ → ℝ) : ℝ :=
  D0 * ∫ x : ℝ, deriv ψ x ∂ν -
    μ * ∫ p in {p : ℝ × ℝ | p.1 ≠ p.2}, ψ p.1 * F (p.1 - p.2) ∂(ν.prod ν)

/-- Unapplied definition of `weakDKDetCurrentPairing`. -/
theorem weakDKDetCurrentPairing_def (D0 μ : ℝ) (F : ℝ → ℝ) (ν : Measure ℝ) (ψ : ℝ → ℝ) :
    weakDKDetCurrentPairing D0 μ F ν ψ =
      D0 * ∫ x : ℝ, deriv ψ x ∂ν -
        μ * ∫ p in {p : ℝ × ℝ | p.1 ≠ p.2}, ψ p.1 * F (p.1 - p.2) ∂(ν.prod ν) :=
  rfl

/-- Distributional pairing `⟨-∂_X Π[ν], ψ⟩ = ⟨Π[ν], ψ'⟩` of the 1D Irving–Kirkwood stress
tensor for a density measure `ν` and pair force `F` against a `C¹` test function `ψ`:
`D_0 ∫ ψ'(x) dν(x) - (μ / 2) ∬_{x ≠ y} F(y - x)(y - x) (∫_0^1 ψ'((1 - λ) x + λ y) dλ) dν(x) dν(y)`.
-/
@[expose] def weakIrvingKirkwoodStressPairing (D0 μ : ℝ) (F : ℝ → ℝ) (ν : Measure ℝ)
    (ψ : ℝ → ℝ) : ℝ :=
  D0 * ∫ x : ℝ, deriv ψ x ∂ν -
    (μ / 2) * ∫ p in {p : ℝ × ℝ | p.1 ≠ p.2},
      F (p.2 - p.1) * (p.2 - p.1) *
        (∫ lam in (0 : ℝ)..1, deriv ψ ((1 - lam) * p.1 + lam * p.2)) ∂(ν.prod ν)

/-- Unapplied definition of `weakIrvingKirkwoodStressPairing`. -/
theorem weakIrvingKirkwoodStressPairing_def (D0 μ : ℝ) (F : ℝ → ℝ) (ν : Measure ℝ) (ψ : ℝ → ℝ) :
    weakIrvingKirkwoodStressPairing D0 μ F ν ψ =
      D0 * ∫ x : ℝ, deriv ψ x ∂ν -
        (μ / 2) * ∫ p in {p : ℝ × ℝ | p.1 ≠ p.2},
          F (p.2 - p.1) * (p.2 - p.1) *
            (∫ lam in (0 : ℝ)..1, deriv ψ ((1 - lam) * p.1 + lam * p.2)) ∂(ν.prod ν) :=
  rfl

private lemma mul_intervalIntegral_deriv_segment {ψ : ℝ → ℝ} (hψ : ContDiff ℝ 1 ψ)
    (x y : ℝ) :
    (y - x) * ∫ lam in (0 : ℝ)..1, deriv ψ ((1 - lam) * x + lam * y) = ψ y - ψ x := by
  have hcont : Continuous (fun lam : ℝ ↦ deriv ψ ((1 - lam) * x + lam * y) * (y - x)) := by
    have hc : Continuous (deriv ψ) := hψ.continuous_deriv le_rfl
    fun_prop
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (a := (0 : ℝ)) (b := 1)
    (fun lam _ ↦ by
      have haff : HasDerivAt (fun s : ℝ ↦ (1 - s) * x + s * y) (y - x) lam := by
        have h1 : HasDerivAt (fun s : ℝ ↦ (1 - s) * x) (-x) lam := by
          simpa using ((hasDerivAt_id lam).const_sub 1).mul_const x
        have h2 : HasDerivAt (fun s : ℝ ↦ s * y) y lam := by
          simpa using (hasDerivAt_id lam).mul_const y
        exact (h1.add h2).congr_deriv (by ring)
      exact (hψ.differentiable one_ne_zero _).hasDerivAt.comp lam haff)
    (hcont.intervalIntegrable 0 1)
  rw [intervalIntegral.integral_mul_const] at hftc
  simp only [Function.comp_apply] at hftc
  have h0 : (1 - (0 : ℝ)) * x + 0 * y = x := by ring
  have h1 : (1 - (1 : ℝ)) * x + 1 * y = y := by ring
  rw [h0, h1] at hftc
  linarith

/-- **Distributional Irving–Kirkwood Stress Identity (General Measure)**:
for any `SFinite` measure `ν` on `ℝ`, any antisymmetric pair force `F` (`F (-r) = -F r`), and
any `C¹` test function `ψ` satisfying off-diagonal integrability of `ψ(x) F(x - y)` and
`F(y - x) ψ(y)` with respect to `ν ⊗ ν`, the distributional stress pairing equals the
distributional deterministic current pairing: `⟨Π[ν], ψ'⟩ = ⟨j_det[ν], ψ⟩`. -/
theorem weak_irvingKirkwood_stress_identity (D0 μ : ℝ) {F : ℝ → ℝ}
    (hF_odd : ∀ r : ℝ, F (-r) = -F r) {ν : Measure ℝ} [SFinite ν]
    {ψ : ℝ → ℝ} (hψ : ContDiff ℝ 1 ψ)
    (hint₁ : Integrable (fun p : ℝ × ℝ ↦ ψ p.1 * F (p.1 - p.2))
      ((ν.prod ν).restrict {p : ℝ × ℝ | p.1 ≠ p.2}))
    (hint₂ : Integrable (fun p : ℝ × ℝ ↦ F (p.2 - p.1) * ψ p.2)
      ((ν.prod ν).restrict {p : ℝ × ℝ | p.1 ≠ p.2})) :
    weakIrvingKirkwoodStressPairing D0 μ F ν ψ = weakDKDetCurrentPairing D0 μ F ν ψ := by
  have hpoint :
      (fun p : ℝ × ℝ ↦ F (p.2 - p.1) * (p.2 - p.1) *
        ∫ lam in (0 : ℝ)..1, deriv ψ ((1 - lam) * p.1 + lam * p.2)) =
      fun p : ℝ × ℝ ↦ F (p.2 - p.1) * ψ p.2 + ψ p.1 * F (p.1 - p.2) := by
    ext p
    have hftc := mul_intervalIntegral_deriv_segment hψ p.1 p.2
    have hodd : F (p.2 - p.1) = -F (p.1 - p.2) := by
      have := hF_odd (p.1 - p.2)
      rw [neg_sub] at this
      exact this
    calc F (p.2 - p.1) * (p.2 - p.1) *
          ∫ lam in (0 : ℝ)..1, deriv ψ ((1 - lam) * p.1 + lam * p.2)
        = F (p.2 - p.1) * ((p.2 - p.1) *
            ∫ lam in (0 : ℝ)..1, deriv ψ ((1 - lam) * p.1 + lam * p.2)) := by ring
      _ = F (p.2 - p.1) * (ψ p.2 - ψ p.1) := by rw [hftc]
      _ = F (p.2 - p.1) * ψ p.2 + ψ p.1 * (-F (p.2 - p.1)) := by ring
      _ = F (p.2 - p.1) * ψ p.2 + ψ p.1 * F (p.1 - p.2) := by rw [hodd, neg_neg]
  have hs : MeasurableSet {p : ℝ × ℝ | p.1 ≠ p.2} :=
    (isClosed_eq continuous_fst continuous_snd).isOpen_compl.measurableSet
  have hmap : Measure.map Prod.swap ((ν.prod ν).restrict {p : ℝ × ℝ | p.1 ≠ p.2}) =
      (ν.prod ν).restrict {p : ℝ × ℝ | p.1 ≠ p.2} := by
    have hpre : Prod.swap ⁻¹' {p : ℝ × ℝ | p.1 ≠ p.2} = {p : ℝ × ℝ | p.1 ≠ p.2} := by
      ext p; simp [ne_comm]
    calc Measure.map Prod.swap ((ν.prod ν).restrict {p : ℝ × ℝ | p.1 ≠ p.2})
        = Measure.map Prod.swap ((ν.prod ν).restrict (Prod.swap ⁻¹' {p : ℝ × ℝ | p.1 ≠ p.2})) := by
            rw [hpre]
      _ = (Measure.map Prod.swap (ν.prod ν)).restrict {p : ℝ × ℝ | p.1 ≠ p.2} :=
            (Measure.restrict_map measurable_swap hs).symm
      _ = (ν.prod ν).restrict {p : ℝ × ℝ | p.1 ≠ p.2} := by
            rw [Measure.prod_swap]
  have hswap_eq :
      (∫ p in {p : ℝ × ℝ | p.1 ≠ p.2}, F (p.2 - p.1) * ψ p.2 ∂(ν.prod ν)) =
        ∫ p in {p : ℝ × ℝ | p.1 ≠ p.2}, ψ p.1 * F (p.1 - p.2) ∂(ν.prod ν) := by
    have hAES : AEStronglyMeasurable (fun q : ℝ × ℝ ↦ ψ q.1 * F (q.1 - q.2))
        (Measure.map Prod.swap ((ν.prod ν).restrict {p : ℝ × ℝ | p.1 ≠ p.2})) := by
      rw [hmap]
      exact hint₁.aestronglyMeasurable
    calc ∫ p in {p : ℝ × ℝ | p.1 ≠ p.2}, F (p.2 - p.1) * ψ p.2 ∂(ν.prod ν)
        = ∫ p in {p : ℝ × ℝ | p.1 ≠ p.2}, ψ p.2 * F (p.2 - p.1) ∂(ν.prod ν) := by
            refine integral_congr_ae (Filter.Eventually.of_forall fun p ↦ ?_); ring
      _ = ∫ p, (fun q : ℝ × ℝ ↦ ψ q.1 * F (q.1 - q.2)) (Prod.swap p)
            ∂((ν.prod ν).restrict {p : ℝ × ℝ | p.1 ≠ p.2}) := rfl
      _ = ∫ q, ψ q.1 * F (q.1 - q.2)
            ∂(Measure.map Prod.swap ((ν.prod ν).restrict {p : ℝ × ℝ | p.1 ≠ p.2})) := by
            rw [integral_map measurable_swap.aemeasurable hAES]
      _ = ∫ q in {p : ℝ × ℝ | p.1 ≠ p.2}, ψ q.1 * F (q.1 - q.2) ∂(ν.prod ν) := by
            rw [hmap]
  rw [weakIrvingKirkwoodStressPairing_def, weakDKDetCurrentPairing_def, hpoint,
    integral_add hint₂ hint₁, hswap_eq]
  ring

private lemma integrable_finset_sum_dirac {ι α : Type*} [MeasurableSpace α]
    [MeasurableSingletonClass α] (s : Finset ι) (x : ι → α) (f : α → ℝ) :
    Integrable f (∑ i ∈ s, Measure.dirac (x i)) := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, integrable_add_measure]
    exact ⟨integrable_dirac eNorm_lt_top, ih⟩

private lemma integral_finset_sum_dirac {ι α : Type*} [MeasurableSpace α]
    [MeasurableSingletonClass α] (s : Finset ι) (x : ι → α) (f : α → ℝ) :
    ∫ z : α, f z ∂(∑ i ∈ s, Measure.dirac (x i)) = ∑ i ∈ s, f (x i) := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, integral_add_measure (integrable_dirac eNorm_lt_top)
      (integrable_finset_sum_dirac s x f), integral_dirac, ih, Finset.sum_insert ha]

private lemma sfinite_finset_sum {ι α : Type*} [MeasurableSpace α]
    (s : Finset ι) (μ : ι → Measure α) [∀ i, SFinite (μ i)] :
    SFinite (∑ i ∈ s, μ i) := by
  classical
  induction s using Finset.induction with
  | empty => simp only [Finset.sum_empty]; infer_instance
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha]
    infer_instance

private lemma prod_finset_sum_left {ι α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (s : Finset ι) (μ : ι → Measure α) [∀ i, SFinite (μ i)] (ν : Measure β) [SFinite ν] :
    (∑ i ∈ s, μ i).prod ν = ∑ i ∈ s, (μ i).prod ν := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | @insert a s ha ih =>
    have := sfinite_finset_sum s μ
    rw [Finset.sum_insert ha, Measure.add_prod, ih, Finset.sum_insert ha]

private lemma prod_finset_sum_right {ι α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (μ : Measure α) [SFinite μ] (s : Finset ι) (ν : ι → Measure β)
    [∀ i, SFinite (ν i)] :
    μ.prod (∑ i ∈ s, ν i) = ∑ i ∈ s, μ.prod (ν i) := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | @insert a s ha ih =>
    have := sfinite_finset_sum s ν
    rw [Finset.sum_insert ha, Measure.prod_add, ih, Finset.sum_insert ha]

private lemma empiricalMeasure_prod_eq {N : ℕ} (X : Fin N → ℝ) :
    (empiricalMeasure X).prod (empiricalMeasure X) =
      ∑ p : Fin N × Fin N, Measure.dirac (X p.1, X p.2) := by
  rw [empiricalMeasure_def]
  have : SFinite (∑ j : Fin N, Measure.dirac (X j)) := inferInstance
  rw [prod_finset_sum_left]
  simp_rw [prod_finset_sum_right, Measure.dirac_prod_dirac]
  rw [Fintype.sum_prod_type]

private lemma integrable_offDiag_empiricalMeasure_prod {N : ℕ} (X : Fin N → ℝ)
    (g : ℝ × ℝ → ℝ) :
    Integrable g (((empiricalMeasure X).prod (empiricalMeasure X)).restrict
      {p : ℝ × ℝ | p.1 ≠ p.2}) := by
  rw [empiricalMeasure_prod_eq]
  exact (integrable_finset_sum_dirac Finset.univ (fun p : Fin N × Fin N ↦ (X p.1, X p.2))
    g).restrict

private lemma setIntegral_offDiag_empiricalMeasure_prod {N : ℕ} (X : Fin N → ℝ)
    (g : ℝ × ℝ → ℝ) :
    ∫ p in {p : ℝ × ℝ | p.1 ≠ p.2}, g p ∂((empiricalMeasure X).prod (empiricalMeasure X)) =
      ∑ i : Fin N, ∑ j : Fin N, if X i ≠ X j then g (X i, X j) else 0 := by
  have hs : MeasurableSet {p : ℝ × ℝ | p.1 ≠ p.2} :=
    (isClosed_eq continuous_fst continuous_snd).isOpen_compl.measurableSet
  rw [← integral_indicator hs, empiricalMeasure_prod_eq,
    integral_finset_sum_dirac Finset.univ (fun p : Fin N × Fin N ↦ (X p.1, X p.2))
      ({p : ℝ × ℝ | p.1 ≠ p.2}.indicator g),
    Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  by_cases hij : X i ≠ X j
  · simp [hij, Set.indicator_of_mem]
  · simp [hij, Set.indicator_of_notMem]

/-- **Irving–Kirkwood Identity for Empirical Particle Densities (Antisymmetric Force)**:
for `ϱ_X = ∑_{i=1}^N δ_{X_i}`, any odd pair force `F` (`F (-r) = -F r`, possibly arising from a
potential singular at `0`), and any `C¹` test function `ψ`,
`⟨Π[ϱ_X], ψ'⟩ = D_0 ∑_i ψ'(X_i) - μ ∑_{i, j : X_i ≠ X_j} ψ(X_i) F(X_i - X_j)`. -/
theorem empirical_irvingKirkwood_stress_identity_force (D0 μ : ℝ) {F : ℝ → ℝ}
    (hF_odd : ∀ r : ℝ, F (-r) = -F r) {N : ℕ} (X : Fin N → ℝ)
    {ψ : ℝ → ℝ} (hψ : ContDiff ℝ 1 ψ) :
    weakIrvingKirkwoodStressPairing D0 μ F (empiricalMeasure X) ψ =
      D0 * ∑ i : Fin N, deriv ψ (X i) -
        μ * ∑ i : Fin N, ∑ j : Fin N, if X i ≠ X j then ψ (X i) * F (X i - X j) else 0 := by
  have : SFinite (empiricalMeasure X) := by
    rw [empiricalMeasure_def]; infer_instance
  rw [weak_irvingKirkwood_stress_identity D0 μ hF_odd hψ
      (integrable_offDiag_empiricalMeasure_prod X _)
      (integrable_offDiag_empiricalMeasure_prod X _),
    weakDKDetCurrentPairing_def,
    empiricalMeasure_def, integral_finset_sum_dirac,
    ← empiricalMeasure_def, setIntegral_offDiag_empiricalMeasure_prod]

private lemma deriv_even_eq_neg_of_ne_zero {V : ℝ → ℝ}
    (hV_diff : ∀ r : ℝ, r ≠ 0 → DifferentiableAt ℝ V r)
    (hV_even : ∀ r : ℝ, V (-r) = V r) {r : ℝ} (hr : r ≠ 0) :
    deriv V (-r) = -deriv V r := by
  have hd1 : HasDerivAt (fun t : ℝ ↦ V (-t)) (deriv V (-r) * (-1)) r :=
    (hV_diff (-r) (neg_ne_zero.mpr hr)).hasDerivAt.comp r (hasDerivAt_neg r)
  have hd2 : HasDerivAt (fun t : ℝ ↦ V (-t)) (deriv V r) r := by
    have hfun : (fun t : ℝ ↦ V (-t)) = V := funext hV_even
    rw [hfun]
    exact (hV_diff r hr).hasDerivAt
  linarith [hd1.unique hd2]

/-- **Irving–Kirkwood Identity for Empirical Densities and Singular-at-Zero Potentials**:
for any even pair potential `V : ℝ → ℝ` that is differentiable on `ℝ \ {0}` (allowing singularities
at `r = 0`), any non-overlapping `N`-particle configuration `X` (`Function.Injective X`), and any
`C¹` test function `ψ`,
`⟨Π[ϱ_X], ψ'⟩ = D_0 ∑_i ψ'(X_i) + ∑_i ψ(X_i) · langevinDetDrift μ V X i`. -/
theorem empirical_irvingKirkwood_stress_identity (D0 μ : ℝ) {V : ℝ → ℝ}
    (hV_diff : ∀ r : ℝ, r ≠ 0 → DifferentiableAt ℝ V r)
    (hV_even : ∀ r : ℝ, V (-r) = V r)
    {N : ℕ} {X : Fin N → ℝ} (hX : Function.Injective X)
    {ψ : ℝ → ℝ} (hψ : ContDiff ℝ 1 ψ) :
    weakIrvingKirkwoodStressPairing D0 μ (fun r ↦ if r = 0 then 0 else deriv V r)
        (empiricalMeasure X) ψ =
      D0 * ∑ i : Fin N, deriv ψ (X i) + ∑ i : Fin N, ψ (X i) * langevinDetDrift μ V X i := by
  let F : ℝ → ℝ := fun r ↦ if r = 0 then 0 else deriv V r
  have hF_odd : ∀ r : ℝ, F (-r) = -F r := by
    intro r
    by_cases hr : r = 0
    · simp [F, hr]
    · have hnr : -r ≠ 0 := neg_ne_zero.mpr hr
      simp only [F, hnr, hr, ↓reduceIte]
      exact deriv_even_eq_neg_of_ne_zero hV_diff hV_even hr
  rw [empirical_irvingKirkwood_stress_identity_force D0 μ hF_odd X hψ]
  have hsum :
      -μ * ∑ i : Fin N, ∑ j : Fin N, (if X i ≠ X j then ψ (X i) * F (X i - X j) else 0) =
        ∑ i : Fin N, ψ (X i) * langevinDetDrift μ V X i := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hinner :
        ∑ j : Fin N, (if X i ≠ X j then ψ (X i) * F (X i - X j) else 0) =
          ψ (X i) * ∑ j ∈ Finset.univ.erase i, deriv V (X i - X j) := by
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i)]
      simp only [ne_eq, not_true_eq_false, ↓reduceIte, zero_add, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hij : i ≠ j := (Finset.mem_erase.mp hj).1.symm
      have hXij : X i ≠ X j := fun heq ↦ hij (hX heq)
      have hsub : X i - X j ≠ 0 := sub_ne_zero.mpr hXij
      simp [F, hXij, hsub]
    rw [hinner, langevinDetDrift_apply]
    ring
  linarith

/-- Microscopic Dean–Kawasaki Hamiltonian evaluated directly on an `N`-particle empirical density
`ϱ_X = ∑_{i=1}^N δ_{X_i}` against a `C²` response field `ϱ̂`:
`ℋ(ϱ̂, ϱ_X) = D_0 ∑_i (∂_X ϱ̂(X_i))^2 + ⟨j_det[ϱ_X], ∂_X ϱ̂⟩`. -/
@[expose] def empiricalDKHamiltonian (D0 μ : ℝ) (F : ℝ → ℝ) (ϱHat : ℝ → ℝ)
    {N : ℕ} (X : Fin N → ℝ) : ℝ :=
  D0 * ∑ i : Fin N, (deriv ϱHat (X i)) ^ 2 +
    weakDKDetCurrentPairing D0 μ F (empiricalMeasure X) (deriv ϱHat)

/-- Unapplied definition of `empiricalDKHamiltonian`. -/
theorem empiricalDKHamiltonian_def (D0 μ : ℝ) (F : ℝ → ℝ) (ϱHat : ℝ → ℝ)
    {N : ℕ} (X : Fin N → ℝ) :
    empiricalDKHamiltonian D0 μ F ϱHat X =
      D0 * ∑ i : Fin N, (deriv ϱHat (X i)) ^ 2 +
        weakDKDetCurrentPairing D0 μ F (empiricalMeasure X) (deriv ϱHat) :=
  rfl

/-- **Microscopic Dean–Kawasaki Hamiltonian in Irving–Kirkwood Form (Empirical Density)**:
for `ϱ_X = ∑_{i=1}^N δ_{X_i}`, any odd pair force `F`, and any `C²` response field `ϱ̂`,
`ℋ(ϱ̂, ϱ_X) = D_0 ∑_i (∂_X ϱ̂(X_i))^2 + ⟨Π[ϱ_X], ∂_X^2 ϱ̂⟩`. -/
theorem empirical_microDKHamiltonian_eq_irvingKirkwood (D0 μ : ℝ) {F : ℝ → ℝ}
    (hF_odd : ∀ r : ℝ, F (-r) = -F r) {ϱHat : ℝ → ℝ} (hϱHat : ContDiff ℝ 2 ϱHat)
    {N : ℕ} (X : Fin N → ℝ) :
    empiricalDKHamiltonian D0 μ F ϱHat X =
      D0 * ∑ i : Fin N, (deriv ϱHat (X i)) ^ 2 +
        weakIrvingKirkwoodStressPairing D0 μ F (empiricalMeasure X) (deriv ϱHat) := by
  have : SFinite (empiricalMeasure X) := by
    rw [empiricalMeasure_def]; infer_instance
  rw [empiricalDKHamiltonian_def,
    weak_irvingKirkwood_stress_identity D0 μ hF_odd hϱHat.deriv'
      (integrable_offDiag_empiricalMeasure_prod X _)
      (integrable_offDiag_empiricalMeasure_prod X _)]

/-- **Microscopic Dean–Kawasaki Hamiltonian for Singular-at-Zero Potentials**:
specialization of `empirical_microDKHamiltonian_eq_irvingKirkwood` to an even potential
`V : ℝ → ℝ` differentiable on `ℝ \ {0}` and non-overlapping particles (`Function.Injective X`),
expressing `ℋ(ϱ̂, ϱ_X)` via `langevinDetDrift` and `weakIrvingKirkwoodStressPairing`. -/
theorem empirical_microDKHamiltonian_eq_irvingKirkwood_potential (D0 μ : ℝ) {V : ℝ → ℝ}
    (hV_diff : ∀ r : ℝ, r ≠ 0 → DifferentiableAt ℝ V r)
    (hV_even : ∀ r : ℝ, V (-r) = V r)
    {ϱHat : ℝ → ℝ} (hϱHat : ContDiff ℝ 2 ϱHat)
    {N : ℕ} {X : Fin N → ℝ} (hX : Function.Injective X) :
    D0 * ∑ i : Fin N, (deriv ϱHat (X i)) ^ 2 +
        D0 * ∑ i : Fin N, deriv (deriv ϱHat) (X i) +
        ∑ i : Fin N, deriv ϱHat (X i) * langevinDetDrift μ V X i =
      D0 * ∑ i : Fin N, (deriv ϱHat (X i)) ^ 2 +
        weakIrvingKirkwoodStressPairing D0 μ (fun r ↦ if r = 0 then 0 else deriv V r)
          (empiricalMeasure X) (deriv ϱHat) := by
  rw [empirical_irvingKirkwood_stress_identity D0 μ hV_diff hV_even hX hϱHat.deriv']
  ring

/-! ### 5. Consistency Between Distributional and Smooth Formulations -/

private lemma integral_withDensity_ofReal_eq {ϱ f : ℝ → ℝ}
    (hϱ_cont : Continuous ϱ) (hϱ_nn : ∀ x : ℝ, 0 ≤ ϱ x) :
    ∫ x : ℝ, f x ∂(volume.withDensity (fun x ↦ ENNReal.ofReal (ϱ x))) =
      ∫ x : ℝ, ϱ x * f x := by
  let w : ℝ → NNReal := fun x ↦ ⟨ϱ x, hϱ_nn x⟩
  have hof : (fun x : ℝ ↦ ENNReal.ofReal (ϱ x)) = fun x : ℝ ↦ (w x : ENNReal) := by
    ext x
    exact ENNReal.ofReal_eq_coe_nnreal (hϱ_nn x)
  have hw_meas : Measurable w := hϱ_cont.measurable.subtype_mk
  rw [hof, integral_withDensity_eq_integral_smul hw_meas]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
  dsimp only
  rw [NNReal.smul_def, smul_eq_mul]
  rfl

private lemma integrable_withDensity_ofReal_iff {ϱ f : ℝ → ℝ}
    (hϱ_cont : Continuous ϱ) (hϱ_nn : ∀ x : ℝ, 0 ≤ ϱ x) :
    Integrable f (volume.withDensity (fun x ↦ ENNReal.ofReal (ϱ x))) ↔
      Integrable (fun x : ℝ ↦ ϱ x * f x) volume := by
  rw [integrable_withDensity_iff hϱ_cont.measurable.ennreal_ofReal
    (Filter.Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
  refine integrable_congr (Filter.Eventually.of_forall fun x ↦ ?_)
  dsimp only
  rw [ENNReal.toReal_ofReal (hϱ_nn x), mul_comm]

private lemma locallyFinite_withDensity_of_bdd {ϱ : ℝ → ℝ}
    {M₀ : ℝ} (hM₀ : ∀ x : ℝ, |ϱ x| ≤ M₀) :
    IsLocallyFiniteMeasure (volume.withDensity (fun x ↦ ENNReal.ofReal (ϱ x))) := by
  refine ⟨fun x ↦ ⟨Set.Ioo (x - 1) (x + 1), Ioo_mem_nhds (by linarith) (by linarith), ?_⟩⟩
  rw [withDensity_apply _ measurableSet_Ioo]
  calc ∫⁻ y in Set.Ioo (x - 1) (x + 1), ENNReal.ofReal (ϱ y)
      ≤ ∫⁻ _ in Set.Ioo (x - 1) (x + 1), ENNReal.ofReal M₀ :=
        setLIntegral_mono' measurableSet_Ioo fun y _ ↦
          ENNReal.ofReal_le_ofReal ((le_abs_self _).trans (hM₀ y))
    _ = ENNReal.ofReal M₀ * volume (Set.Ioo (x - 1) (x + 1)) := by
        rw [setLIntegral_const]
    _ < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top (by simp)

private lemma integrable_prod_withDensity_force {V ϱHat ϱ : ℝ → ℝ}
    (hV : ContDiff ℝ 1 V) (hV_int : Integrable (fun Y : ℝ ↦ ‖deriv V Y‖ * (1 + |Y|)))
    (hϱHat : ContDiff ℝ 2 ϱHat) (hϱHat_supp : HasCompactSupport ϱHat)
    (hϱ : ContDiff ℝ 1 ϱ) (hϱ_nn : ∀ x : ℝ, 0 ≤ ϱ x)
    {M₀ : ℝ} (hM₀ : ∀ x : ℝ, |ϱ x| ≤ M₀) :
    Integrable (fun p : ℝ × ℝ ↦ deriv ϱHat p.1 * deriv V (p.1 - p.2))
      ((volume.withDensity (fun x ↦ ENNReal.ofReal (ϱ x))).prod
        (volume.withDensity (fun x ↦ ENNReal.ofReal (ϱ x)))) := by
  let ν : Measure ℝ := volume.withDensity (fun x ↦ ENNReal.ofReal (ϱ x))
  have : IsLocallyFiniteMeasure ν := locallyFinite_withDensity_of_bdd hM₀
  have hcont_V' : Continuous (deriv V) := hV.continuous_deriv le_rfl
  have hd_ϱHat : ContDiff ℝ 1 (deriv ϱHat) := hϱHat.deriv'
  have hcont_d1 : Continuous (deriv ϱHat) := hd_ϱHat.continuous
  have hsupp_d1 : HasCompactSupport (deriv ϱHat) :=
    hasCompactSupport_deriv_of_hasCompactSupport hϱHat_supp
  have hV'_int : Integrable (fun Z : ℝ ↦ ‖deriv V Z‖) := integrable_deriv_potential hV hV_int
  have hcont_prod : Continuous (fun p : ℝ × ℝ ↦ deriv ϱHat p.1 * deriv V (p.1 - p.2)) :=
    (hcont_d1.comp continuous_fst).mul (hcont_V'.comp (continuous_fst.sub continuous_snd))
  rw [integrable_prod_iff hcont_prod.aestronglyMeasurable]
  refine ⟨Filter.Eventually.of_forall fun x ↦ ?_, ?_⟩
  · rw [integrable_withDensity_ofReal_iff hϱ.continuous hϱ_nn]
    have hV'_sub : Integrable (fun y : ℝ ↦ ‖deriv V (x - y)‖) := by
      simpa using hV'_int.comp_sub_left x
    refine (hV'_sub.const_mul (M₀ * |deriv ϱHat x|)).mono'
      (by fun_prop : Continuous fun y ↦ ϱ y * (deriv ϱHat x * deriv V (x - y))).aestronglyMeasurable
      (Filter.Eventually.of_forall fun y ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_mul, Real.norm_eq_abs]
    calc |ϱ y| * (|deriv ϱHat x| * |deriv V (x - y)|)
        ≤ M₀ * (|deriv ϱHat x| * |deriv V (x - y)|) := by gcongr; exact hM₀ y
      _ = M₀ * |deriv ϱHat x| * |deriv V (x - y)| := by ring
  · rw [integrable_withDensity_ofReal_iff hϱ.continuous hϱ_nn]
    let C : ℝ := ∫ Z : ℝ, ‖deriv V Z‖
    have hC_nn : 0 ≤ C := integral_nonneg fun _ ↦ norm_nonneg _
    have hint_d1_abs : Integrable (fun x : ℝ ↦ |deriv ϱHat x|) :=
      hcont_d1.abs.integrable_of_hasCompactSupport hsupp_d1.abs
    have hmeas_outer : AEStronglyMeasurable
        (fun x : ℝ ↦ ϱ x * ∫ y : ℝ, ‖deriv ϱHat x * deriv V (x - y)‖ ∂ν) volume := by
      have hmeas1 : AEStronglyMeasurable
          (fun x : ℝ ↦ ∫ y : ℝ, ‖deriv ϱHat x * deriv V (x - y)‖ ∂ν) volume :=
        (hcont_prod.norm.stronglyMeasurable.integral_prod_right).aestronglyMeasurable
      exact hϱ.continuous.aestronglyMeasurable.mul hmeas1
    refine (hint_d1_abs.const_mul (M₀ * (M₀ * C))).mono' hmeas_outer
      (Filter.Eventually.of_forall fun x ↦ ?_)
    have hinner_eq :
        ∫ y : ℝ, ‖deriv ϱHat x * deriv V (x - y)‖ ∂ν =
          ∫ y : ℝ, ϱ y * (|deriv ϱHat x| * |deriv V (x - y)|) := by
      rw [integral_withDensity_ofReal_eq hϱ.continuous hϱ_nn]
      refine integral_congr_ae (Filter.Eventually.of_forall fun y ↦ ?_)
      simp [Real.norm_eq_abs]
    have hinner_le :
        ∫ y : ℝ, ϱ y * (|deriv ϱHat x| * |deriv V (x - y)|) ≤
          M₀ * |deriv ϱHat x| * C := by
      have hV'_sub : Integrable (fun y : ℝ ↦ ‖deriv V (x - y)‖) := by
        simpa using hV'_int.comp_sub_left x
      have hint_lhs : Integrable (fun y : ℝ ↦ ϱ y * (|deriv ϱHat x| * |deriv V (x - y)|)) := by
        refine (hV'_sub.const_mul (M₀ * |deriv ϱHat x|)).mono'
          (by fun_prop : Continuous fun y ↦
            ϱ y * (|deriv ϱHat x| * |deriv V (x - y)|)).aestronglyMeasurable
          (Filter.Eventually.of_forall fun y ↦ ?_)
        rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_abs, abs_abs, Real.norm_eq_abs,
          abs_of_nonneg (hϱ_nn y)]
        calc ϱ y * (|deriv ϱHat x| * |deriv V (x - y)|)
            ≤ M₀ * (|deriv ϱHat x| * |deriv V (x - y)|) := by
              gcongr; exact (le_abs_self (ϱ y)).trans (hM₀ y)
          _ = M₀ * |deriv ϱHat x| * |deriv V (x - y)| := by ring
      have hmono := integral_mono hint_lhs (hV'_sub.const_mul (M₀ * |deriv ϱHat x|))
        (fun y ↦ by
          rw [Real.norm_eq_abs]
          calc ϱ y * (|deriv ϱHat x| * |deriv V (x - y)|)
              ≤ M₀ * (|deriv ϱHat x| * |deriv V (x - y)|) := by
                gcongr; exact (le_abs_self (ϱ y)).trans (hM₀ y)
            _ = M₀ * |deriv ϱHat x| * |deriv V (x - y)| := by ring)
      have hrhs : ∫ y : ℝ, M₀ * |deriv ϱHat x| * ‖deriv V (x - y)‖ =
          M₀ * |deriv ϱHat x| * C := by
        rw [integral_const_mul]
        congr 1
        exact integral_sub_left_eq_self (fun Z : ℝ ↦ ‖deriv V Z‖) volume x
      exact hmono.trans_eq hrhs
    have hinner_nn : 0 ≤ ∫ y : ℝ, ‖deriv ϱHat x * deriv V (x - y)‖ ∂ν :=
      integral_nonneg fun _ ↦ norm_nonneg _
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hinner_nn]
    calc |ϱ x| * ∫ y : ℝ, ‖deriv ϱHat x * deriv V (x - y)‖ ∂ν
        ≤ |ϱ x| * (M₀ * |deriv ϱHat x| * C) :=
          mul_le_mul_of_nonneg_left (hinner_eq ▸ hinner_le) (abs_nonneg _)
      _ ≤ M₀ * (M₀ * |deriv ϱHat x| * C) :=
          mul_le_mul_of_nonneg_right (hM₀ x)
            (mul_nonneg (mul_nonneg ((abs_nonneg _).trans (hM₀ 0)) (abs_nonneg _)) hC_nn)
      _ = M₀ * (M₀ * C) * |deriv ϱHat x| := by ring

/-- **Consistency of Distributional and Smooth Current Pairings**:
for a nonnegative `C_b¹` density `ϱ` and `ν = ϱ dx`, the distributional pairing
`⟨j_det[ν], ∂_X ϱ̂⟩` agrees with `∫ ∂_X ϱ̂(X) j_det[ϱ](X) dX`. -/
theorem weakDKDetCurrentPairing_withDensity_eq {D0 μ : ℝ} {V ϱHat ϱ : ℝ → ℝ}
    (hV : ContDiff ℝ 1 V) (hV_int : Integrable (fun Y : ℝ ↦ ‖deriv V Y‖ * (1 + |Y|)))
    (hϱHat : ContDiff ℝ 2 ϱHat) (hϱHat_supp : HasCompactSupport ϱHat)
    (hϱ : ContDiff ℝ 1 ϱ) (hϱ_nn : ∀ x : ℝ, 0 ≤ ϱ x)
    (hϱ_bdd : ∃ M₀ : ℝ, ∀ x : ℝ, |ϱ x| ≤ M₀) :
    weakDKDetCurrentPairing D0 μ (deriv V)
        (volume.withDensity (fun x ↦ ENNReal.ofReal (ϱ x))) (deriv ϱHat) =
      ∫ X : ℝ, deriv ϱHat X * dkDetCurrent D0 μ V ϱ X := by
  obtain ⟨M₀, hM₀⟩ := hϱ_bdd
  let ν : Measure ℝ := volume.withDensity (fun x ↦ ENNReal.ofReal (ϱ x))
  have : IsLocallyFiniteMeasure ν := locallyFinite_withDensity_of_bdd hM₀
  have hcont_V' : Continuous (deriv V) := hV.continuous_deriv le_rfl
  have hcont_ϱ : Continuous ϱ := hϱ.continuous
  have hcont_dϱ : Continuous (deriv ϱ) := hϱ.continuous_deriv le_rfl
  have hd_ϱHat : ContDiff ℝ 1 (deriv ϱHat) := hϱHat.deriv'
  have hcont_d1 : Continuous (deriv ϱHat) := hd_ϱHat.continuous
  have hcont_d2 : Continuous (deriv (deriv ϱHat)) := hd_ϱHat.continuous_deriv le_rfl
  have hsupp_d1 : HasCompactSupport (deriv ϱHat) :=
    hasCompactSupport_deriv_of_hasCompactSupport hϱHat_supp
  have hsupp_d2 : HasCompactSupport (deriv (deriv ϱHat)) :=
    hasCompactSupport_deriv_of_hasCompactSupport hsupp_d1
  have hsupp_prod : HasCompactSupport (deriv ϱHat * ϱ) := hsupp_d1.mul_right
  have hint_d2ϱ : Integrable (fun X : ℝ ↦ deriv (deriv ϱHat) X * ϱ X) :=
    (hcont_d2.mul hcont_ϱ).integrable_of_hasCompactSupport hsupp_d2.mul_right
  have hint_d1dϱ : Integrable (fun X : ℝ ↦ deriv ϱHat X * deriv ϱ X) :=
    (hcont_d1.mul hcont_dϱ).integrable_of_hasCompactSupport hsupp_d1.mul_right
  have hibp_diff :
      ∫ X : ℝ, ϱ X * deriv (deriv ϱHat) X = -∫ X : ℝ, deriv ϱHat X * deriv ϱ X := by
    have hibp := MeasureTheory.integral_deriv_mul_eq_sub
      (u := deriv ϱHat) (v := ϱ)
      (u' := deriv (deriv ϱHat)) (v' := deriv ϱ)
      (fun X _ ↦ (hd_ϱHat.differentiable one_ne_zero X).hasDerivAt)
      (fun X _ ↦ (hϱ.differentiable one_ne_zero X).hasDerivAt)
      (hint_d2ϱ.add hint_d1dϱ)
      (tendsto_nhds_of_eventually_eq (hasCompactSupport_eventually_eq_zero_atBot hsupp_prod))
      (tendsto_nhds_of_eventually_eq (hasCompactSupport_eventually_eq_zero_atTop hsupp_prod))
    rw [integral_add hint_d2ϱ hint_d1dϱ, sub_self] at hibp
    have hcomm : ∫ X : ℝ, ϱ X * deriv (deriv ϱHat) X =
        ∫ X : ℝ, deriv (deriv ϱHat) X * ϱ X :=
      integral_congr_ae (Filter.Eventually.of_forall fun X ↦ mul_comm _ _)
    linarith
  have hdiff_part :
      ∫ x : ℝ, deriv (deriv ϱHat) x ∂ν = -∫ X : ℝ, deriv ϱHat X * deriv ϱ X := by
    rw [integral_withDensity_ofReal_eq hcont_ϱ hϱ_nn, hibp_diff]
  have hprod_int := integrable_prod_withDensity_force hV hV_int hϱHat hϱHat_supp hϱ hϱ_nn hM₀
  have hs : MeasurableSet {p : ℝ × ℝ | p.1 ≠ p.2} :=
    (isClosed_eq continuous_fst continuous_snd).isOpen_compl.measurableSet
  have hdrift_part :
      (∫ p in {p : ℝ × ℝ | p.1 ≠ p.2},
          deriv ϱHat p.1 * deriv V (p.1 - p.2) ∂(ν.prod ν)) =
        ∫ X : ℝ, deriv ϱHat X * (ϱ X * ∫ Y : ℝ, deriv V (X - Y) * ϱ Y) := by
    rw [← integral_indicator hs,
      integral_prod _ (hprod_int.indicator hs),
      integral_withDensity_ofReal_eq hcont_ϱ hϱ_nn]
    refine integral_congr_ae (Filter.Eventually.of_forall fun X ↦ ?_)
    have hinner_nu :
        (∫ Y : ℝ, ({p : ℝ × ℝ | p.1 ≠ p.2}.indicator
          (fun p : ℝ × ℝ ↦ deriv ϱHat p.1 * deriv V (p.1 - p.2)) (X, Y))
          ∂volume.withDensity fun x ↦ ENNReal.ofReal (ϱ x)) =
          deriv ϱHat X * ∫ Y : ℝ, deriv V (X - Y) * ϱ Y := by
      rw [integral_withDensity_ofReal_eq hcont_ϱ hϱ_nn]
      have hae_ne : ∀ᵐ Y : ℝ ∂volume, Y ≠ X := by
        rw [ae_iff]
        simp [measure_singleton]
      have hae : (fun Y : ℝ ↦ ϱ Y * ({p : ℝ × ℝ | p.1 ≠ p.2}.indicator
          (fun p : ℝ × ℝ ↦ deriv ϱHat p.1 * deriv V (p.1 - p.2)) (X, Y))) =ᶠ[ae volume]
          fun Y : ℝ ↦ deriv ϱHat X * (deriv V (X - Y) * ϱ Y) := by
        filter_upwards [hae_ne] with Y hYX
        have hmem : (X, Y) ∈ {p : ℝ × ℝ | p.1 ≠ p.2} := hYX.symm
        simp only [Set.indicator_of_mem hmem]
        ring
      rw [integral_congr_ae hae, integral_const_mul]
    dsimp only
    rw [hinner_nu]
    ring
  have hint_diff : Integrable (fun X : ℝ ↦ deriv ϱHat X * (-D0 * deriv ϱ X)) := by
    have : (fun X : ℝ ↦ deriv ϱHat X * (-D0 * deriv ϱ X)) =
        fun X : ℝ ↦ -D0 * (deriv ϱHat X * deriv ϱ X) := by ext X; ring
    rw [this]
    exact hint_d1dϱ.const_mul (-D0)
  have hint_drift : Integrable
      (fun X : ℝ ↦ deriv ϱHat X * (μ * ϱ X * ∫ Y : ℝ, deriv V (X - Y) * ϱ Y)) := by
    have hcont_j := continuous_dkDetCurrent (D0 := D0) (μ := μ) hV hV_int hϱ hM₀
    have hint_j : Integrable (fun X : ℝ ↦ deriv ϱHat X * dkDetCurrent D0 μ V ϱ X) :=
      (hcont_d1.mul hcont_j).integrable_of_hasCompactSupport hsupp_d1.mul_right
    have heq : (fun X : ℝ ↦ deriv ϱHat X * (μ * ϱ X * ∫ Y : ℝ, deriv V (X - Y) * ϱ Y)) =
        fun X : ℝ ↦ deriv ϱHat X * (-D0 * deriv ϱ X) -
          deriv ϱHat X * dkDetCurrent D0 μ V ϱ X := by
      ext X
      simp [dkDetCurrent_apply]
      ring
    rw [heq]
    exact hint_diff.sub hint_j
  rw [weakDKDetCurrentPairing_def, hdiff_part, hdrift_part]
  have hrhs_eq :
      (fun X : ℝ ↦ deriv ϱHat X * dkDetCurrent D0 μ V ϱ X) =
        fun X : ℝ ↦ deriv ϱHat X * (-D0 * deriv ϱ X) -
          deriv ϱHat X * (μ * ϱ X * ∫ Y : ℝ, deriv V (X - Y) * ϱ Y) := by
    ext X
    simp [dkDetCurrent_apply]
    ring
  rw [hrhs_eq, integral_sub hint_diff hint_drift]
  have h1 : ∫ X : ℝ, deriv ϱHat X * (-D0 * deriv ϱ X) =
      -D0 * ∫ X : ℝ, deriv ϱHat X * deriv ϱ X := by
    have : (fun X : ℝ ↦ deriv ϱHat X * (-D0 * deriv ϱ X)) =
        fun X : ℝ ↦ -D0 * (deriv ϱHat X * deriv ϱ X) := by ext X; ring
    rw [this, integral_const_mul]
  have h2 : ∫ X : ℝ, deriv ϱHat X * (μ * ϱ X * ∫ Y : ℝ, deriv V (X - Y) * ϱ Y) =
      μ * ∫ X : ℝ, deriv ϱHat X * (ϱ X * ∫ Y : ℝ, deriv V (X - Y) * ϱ Y) := by
    have : (fun X : ℝ ↦ deriv ϱHat X * (μ * ϱ X * ∫ Y : ℝ, deriv V (X - Y) * ϱ Y)) =
        fun X : ℝ ↦ μ * (deriv ϱHat X * (ϱ X * ∫ Y : ℝ, deriv V (X - Y) * ϱ Y)) := by
      ext X; ring
    rw [this, integral_const_mul]
  rw [h1, h2]
  ring

/-- **Consistency of Distributional and Smooth Irving–Kirkwood Stress Pairings**:
for an even `C¹` potential `V` with `‖V'(Y)‖ (1 + |Y|) ∈ L¹(ℝ)`, a nonnegative `C_b¹` density `ϱ`
(`ν = ϱ dx`), and a compactly supported `C²` response field `ϱ̂`,
`⟨Π[ν], ∂_X^2 ϱ̂⟩ = ∫ ∂_X^2 ϱ̂(X) Π[ϱ](X) dX`. -/
theorem weakIrvingKirkwoodStressPairing_withDensity_eq {D0 μ : ℝ} {V ϱHat ϱ : ℝ → ℝ}
    (hV : ContDiff ℝ 1 V) (hV_even : ∀ r : ℝ, V (-r) = V r)
    (hV_int : Integrable (fun Y : ℝ ↦ ‖deriv V Y‖ * (1 + |Y|)))
    (hϱHat : ContDiff ℝ 2 ϱHat) (hϱHat_supp : HasCompactSupport ϱHat)
    (hϱ : ContDiff ℝ 1 ϱ) (hϱ_nn : ∀ x : ℝ, 0 ≤ ϱ x)
    (hϱ_bdd : ∃ M₀ : ℝ, ∀ x : ℝ, |ϱ x| ≤ M₀)
    (hdϱ_bdd : ∃ M₁ : ℝ, ∀ x : ℝ, |deriv ϱ x| ≤ M₁) :
    weakIrvingKirkwoodStressPairing D0 μ (deriv V)
        (volume.withDensity (fun x ↦ ENNReal.ofReal (ϱ x))) (deriv ϱHat) =
      ∫ X : ℝ, deriv (deriv ϱHat) X * irvingKirkwoodStress D0 μ V ϱ X := by
  obtain ⟨M₀, hM₀⟩ := hϱ_bdd
  let ν : Measure ℝ := volume.withDensity (fun x ↦ ENNReal.ofReal (ϱ x))
  have : IsLocallyFiniteMeasure ν := locallyFinite_withDensity_of_bdd hM₀
  have hprod_int := integrable_prod_withDensity_force hV hV_int hϱHat hϱHat_supp hϱ hϱ_nn hM₀
  have hprod_swap : Integrable
      (fun p : ℝ × ℝ ↦ deriv V (p.2 - p.1) * deriv ϱHat p.2) (ν.prod ν) := by
    have heq : (fun p : ℝ × ℝ ↦ deriv V (p.2 - p.1) * deriv ϱHat p.2) =
        fun p : ℝ × ℝ ↦
          (fun q : ℝ × ℝ ↦ deriv ϱHat q.1 * deriv V (q.1 - q.2)) (Prod.swap p) := by
      ext p
      simp [mul_comm]
    rw [heq]
    rw [← Measure.prod_swap] at hprod_int
    exact hprod_int.comp_measurable measurable_swap
  rw [weak_irvingKirkwood_stress_identity D0 μ (deriv_even_eq_neg hV hV_even) hϱHat.deriv'
      hprod_int.restrict hprod_swap.restrict,
    weakDKDetCurrentPairing_withDensity_eq hV hV_int hϱHat hϱHat_supp hϱ hϱ_nn ⟨M₀, hM₀⟩]
  have hham := microDKHamiltonian_eq_irvingKirkwood (D0 := D0) (μ := μ)
    hV hV_even hV_int hϱHat hϱHat_supp hϱ ⟨M₀, hM₀⟩ hdϱ_bdd
  rw [microDKHamiltonian_apply] at hham
  have hd_ϱHat : ContDiff ℝ 1 (deriv ϱHat) := hϱHat.deriv'
  have hsupp_d1 : HasCompactSupport (deriv ϱHat) :=
    hasCompactSupport_deriv_of_hasCompactSupport hϱHat_supp
  have hsupp_d2 : HasCompactSupport (deriv (deriv ϱHat)) :=
    hasCompactSupport_deriv_of_hasCompactSupport hsupp_d1
  have hcont_kin : Continuous (fun X : ℝ ↦ D0 * ϱ X * (deriv ϱHat X) ^ 2) := by
    have hc := hϱ.continuous
    have hc1 := hd_ϱHat.continuous
    fun_prop
  have hint_kin : Integrable (fun X : ℝ ↦ D0 * ϱ X * (deriv ϱHat X) ^ 2) :=
    hcont_kin.integrable_of_hasCompactSupport (hasCompactSupport_sq hsupp_d1).mul_left
  have hcont_j := continuous_dkDetCurrent (D0 := D0) (μ := μ) hV hV_int hϱ hM₀
  have hint_d1j : Integrable (fun X : ℝ ↦ deriv ϱHat X * dkDetCurrent D0 μ V ϱ X) :=
    (hd_ϱHat.continuous.mul hcont_j).integrable_of_hasCompactSupport hsupp_d1.mul_right
  have hcont_stress : Continuous (irvingKirkwoodStress D0 μ V ϱ) :=
    continuous_iff_continuousAt.mpr fun X ↦
      (irvingKirkwood_stress_identity hV hV_even hV_int hϱ ⟨M₀, hM₀⟩ hdϱ_bdd X).continuousAt
  have hint_d2stress : Integrable
      (fun X : ℝ ↦ deriv (deriv ϱHat) X * irvingKirkwoodStress D0 μ V ϱ X) :=
    ((hd_ϱHat.continuous_deriv le_rfl).mul hcont_stress).integrable_of_hasCompactSupport
      hsupp_d2.mul_right
  have hexpand :
      (fun X : ℝ ↦ deriv ϱHat X * (D0 * ϱ X * deriv ϱHat X + dkDetCurrent D0 μ V ϱ X)) =
        fun X : ℝ ↦ D0 * ϱ X * (deriv ϱHat X) ^ 2 +
          deriv ϱHat X * dkDetCurrent D0 μ V ϱ X := by
    ext X; ring
  have hadd1 := integral_add hint_kin hint_d1j
  have hadd2 := integral_add hint_kin hint_d2stress
  rw [hexpand] at hham
  linarith

end Papers.arxiv_2601_02319
