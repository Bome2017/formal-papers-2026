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
  `deriv_irvingKirkwoodStress_eq_neg_dkDetCurrent`): rigorous proof that `j_det(X) = -∂_X Π[ϱ](X)`.
- **Microscopic Dean–Kawasaki Hamiltonian** (`microDKHamiltonian`,
  `microDKHamiltonian_eq_irvingKirkwood`): integration by parts transferring the spatial derivative
  from the Irving–Kirkwood stress potential onto the response field.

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
    (hϱ_supp : HasCompactSupport ϱ) (x₀ Y : ℝ) :
    HasDerivAt
      (fun x : ℝ ↦ ∫ lam in (0 : ℝ)..1, ϱ (x - lam * Y) * ϱ (x + (1 - lam) * Y))
      (∫ lam in (0 : ℝ)..1,
        (deriv ϱ (x₀ - lam * Y) * ϱ (x₀ + (1 - lam) * Y) +
          ϱ (x₀ - lam * Y) * deriv ϱ (x₀ + (1 - lam) * Y))) x₀ := by
  have hc1 : Continuous ϱ := hϱ.continuous
  have hc2 : Continuous (deriv ϱ) := hϱ.continuous_deriv le_rfl
  obtain ⟨M₀, hM₀_nn, hM₀⟩ := exists_abs_bound_of_hasCompactSupport hc1 hϱ_supp
  obtain ⟨M₁, hM₁_nn, hM₁⟩ := exists_abs_bound_of_hasCompactSupport
    hc2 (hasCompactSupport_deriv_of_hasCompactSupport hϱ_supp)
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
    (hϱ_supp : HasCompactSupport ϱ) (x : ℝ) :
    Continuous (fun Y : ℝ ↦ ∫ lam in (0 : ℝ)..1,
      ϱ (x - lam * Y) * ϱ (x + (1 - lam) * Y)) := by
  have hc : Continuous ϱ := hϱ.continuous
  obtain ⟨M₀, hM₀_nn, hM₀⟩ := exists_abs_bound_of_hasCompactSupport hc hϱ_supp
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
    (hϱ : ContDiff ℝ 1 ϱ) (hϱ_supp : HasCompactSupport ϱ) (X : ℝ) :
    HasDerivAt
      (fun x : ℝ ↦ ∫ Y : ℝ, deriv V Y * Y *
        ∫ lam in (0 : ℝ)..1, ϱ (x - lam * Y) * ϱ (x + (1 - lam) * Y))
      (∫ Y : ℝ, deriv V Y * (ϱ X * ϱ (X + Y) - ϱ (X - Y) * ϱ X)) X := by
  have hc : Continuous ϱ := hϱ.continuous
  obtain ⟨M₀, hM₀_nn, hM₀⟩ := exists_abs_bound_of_hasCompactSupport hc hϱ_supp
  have hcont_V' : Continuous (deriv V) := hV.continuous_deriv le_rfl
  have hcont_G : ∀ x : ℝ, Continuous (fun Y : ℝ ↦ deriv V Y * Y *
      ∫ lam in (0 : ℝ)..1, ϱ (x - lam * Y) * ϱ (x + (1 - lam) * Y)) :=
    fun x ↦ (hcont_V'.mul continuous_id).mul (continuous_ikInnerIntegral hϱ hϱ_supp x)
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
      have hd := (hasDerivAt_ikInnerIntegral hϱ hϱ_supp x Y).const_mul (deriv V Y * Y)
      have hfun : (fun t : ℝ ↦ (deriv V Y * Y) *
          ∫ lam in (0 : ℝ)..1, ϱ (t - lam * Y) * ϱ (t + (1 - lam) * Y)) =
          fun t : ℝ ↦ deriv V Y * Y *
            ∫ lam in (0 : ℝ)..1, ϱ (t - lam * Y) * ϱ (t + (1 - lam) * Y) := by
        ext t; ring
      rw [hfun] at hd
      rw [mul_assoc, mul_ikInnerDeriv_eq_sub hϱ x Y] at hd
      exact hd)
  exact hres.2

private lemma integral_odd_force_pair_eq {V ϱ : ℝ → ℝ}
    (hV : ContDiff ℝ 1 V) (hV_even : ∀ r : ℝ, V (-r) = V r)
    (hϱ : ContDiff ℝ 1 ϱ) (hϱ_supp : HasCompactSupport ϱ) (X : ℝ) :
    ∫ Y : ℝ, deriv V Y * (ϱ X * ϱ (X + Y) - ϱ (X - Y) * ϱ X) =
      -2 * ϱ X * ∫ Z : ℝ, deriv V (X - Z) * ϱ Z := by
  have hcont_V' : Continuous (deriv V) := hV.continuous_deriv le_rfl
  have hcont_ϱ : Continuous ϱ := hϱ.continuous
  have hsupp_add : HasCompactSupport (fun Y : ℝ ↦ ϱ (X + Y)) := by
    have hcomp := hϱ_supp.comp_homeomorph (Homeomorph.addRight X)
    simpa [Function.comp_def, add_comm] using hcomp
  have hsupp_sub : HasCompactSupport (fun Y : ℝ ↦ ϱ (X - Y)) := by
    have hcomp := hϱ_supp.comp_homeomorph (Homeomorph.subLeft X)
    simpa [Function.comp_def] using hcomp
  have hint1 : Integrable (fun Y : ℝ ↦ deriv V Y * (ϱ X * ϱ (X + Y))) :=
    (by fun_prop : Continuous fun Y : ℝ ↦ deriv V Y * (ϱ X * ϱ (X + Y)))
      |>.integrable_of_hasCompactSupport ((hsupp_add.mul_left).mul_left)
  have hint2 : Integrable (fun Y : ℝ ↦ deriv V Y * (ϱ (X - Y) * ϱ X)) :=
    (by fun_prop : Continuous fun Y : ℝ ↦ deriv V Y * (ϱ (X - Y) * ϱ X))
      |>.integrable_of_hasCompactSupport ((hsupp_sub.mul_right).mul_left)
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

/-- **Irving–Kirkwood 1D Stress Identity**:
for an even `C¹` pair potential `V` with `‖V'(Y)‖ (1 + |Y|) ∈ L¹(ℝ)` and a compactly supported
`C¹` density `ϱ`, the deterministic Dean–Kawasaki current equals `-∂_X Π[ϱ](X)`. -/
theorem irvingKirkwood_stress_identity {D0 μ : ℝ} {V ϱ : ℝ → ℝ}
    (hV : ContDiff ℝ 1 V) (hV_even : ∀ r : ℝ, V (-r) = V r)
    (hV_int : Integrable (fun Y : ℝ ↦ ‖deriv V Y‖ * (1 + |Y|)))
    (hϱ : ContDiff ℝ 1 ϱ) (hϱ_supp : HasCompactSupport ϱ) (X : ℝ) :
    HasDerivAt (irvingKirkwoodStress D0 μ V ϱ) (-dkDetCurrent D0 μ V ϱ X) X := by
  have hd1 : HasDerivAt (fun x : ℝ ↦ D0 * ϱ x) (D0 * deriv ϱ X) X :=
    (hϱ.differentiable one_ne_zero X).hasDerivAt.const_mul D0
  have hd2 : HasDerivAt
      (fun x : ℝ ↦ (μ / 2) * ∫ Y : ℝ, deriv V Y * Y *
        ∫ lam in (0 : ℝ)..1, ϱ (x - lam * Y) * ϱ (x + (1 - lam) * Y))
      ((μ / 2) * ∫ Y : ℝ, deriv V Y * (ϱ X * ϱ (X + Y) - ϱ (X - Y) * ϱ X)) X :=
    (hasDerivAt_ikOuterIntegral hV hV_int hϱ hϱ_supp X).const_mul (μ / 2)
  rw [irvingKirkwoodStress_def]
  convert hd1.sub hd2 using 1
  rw [integral_odd_force_pair_eq hV hV_even hϱ hϱ_supp X, dkDetCurrent_apply]
  ring

/-- Corollary of `irvingKirkwood_stress_identity` in `deriv` form. -/
theorem deriv_irvingKirkwoodStress_eq_neg_dkDetCurrent {D0 μ : ℝ} {V ϱ : ℝ → ℝ}
    (hV : ContDiff ℝ 1 V) (hV_even : ∀ r : ℝ, V (-r) = V r)
    (hV_int : Integrable (fun Y : ℝ ↦ ‖deriv V Y‖ * (1 + |Y|)))
    (hϱ : ContDiff ℝ 1 ϱ) (hϱ_supp : HasCompactSupport ϱ) (X : ℝ) :
    deriv (irvingKirkwoodStress D0 μ V ϱ) X = -dkDetCurrent D0 μ V ϱ X :=
  (irvingKirkwood_stress_identity hV hV_even hV_int hϱ hϱ_supp X).deriv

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
    (hV : ContDiff ℝ 1 V) (hϱ : ContDiff ℝ 1 ϱ) (hϱ_supp : HasCompactSupport ϱ) :
    Continuous (dkDetCurrent D0 μ V ϱ) := by
  have hcont_V' : Continuous (deriv V) := hV.continuous_deriv le_rfl
  have hcont_ϱ : Continuous ϱ := hϱ.continuous
  have hcont_dϱ : Continuous (deriv ϱ) := hϱ.continuous_deriv le_rfl
  obtain ⟨R, hR⟩ := hϱ_supp.isCompact.isBounded.subset_closedBall (0 : ℝ)
  have hconv : Continuous (fun X : ℝ ↦ ∫ Y : ℝ, deriv V (X - Y) * ϱ Y) := by
    rw [continuous_iff_continuousAt]
    intro X₀
    let K : Set ℝ := Set.Icc (X₀ - 1 - max R 0) (X₀ + 1 + max R 0)
    have hKne : K.Nonempty := ⟨X₀, Set.mem_Icc.mpr ⟨by linarith [le_max_right R 0],
      by linarith [le_max_right R 0]⟩⟩
    obtain ⟨M_V, _, hMV⟩ := isCompact_Icc.exists_isMaxOn hKne hcont_V'.norm.continuousOn
    obtain ⟨M₀, hM₀_nn, hM₀⟩ := exists_abs_bound_of_hasCompactSupport hcont_ϱ hϱ_supp
    let bound : ℝ → ℝ := (tsupport ϱ).indicator (fun _ ↦ ‖deriv V M_V‖ * M₀)
    have hbound_int : Integrable bound :=
      (integrableOn_const (hs := hϱ_supp.isCompact.measure_lt_top.ne)).integrable_indicator
        hϱ_supp.isCompact.measurableSet
    refine continuousAt_of_dominated
      (Filter.Eventually.of_forall fun X ↦
        (by fun_prop : Continuous fun Y : ℝ ↦ deriv V (X - Y) * ϱ Y).aestronglyMeasurable)
      (Filter.Eventually.mono (Icc_mem_nhds (a := X₀ - 1) (b := X₀ + 1) (by linarith) (by linarith))
        fun X hX ↦ Filter.Eventually.of_forall fun Y ↦ ?_)
      hbound_int
      (Filter.Eventually.of_forall fun Y ↦
        (by fun_prop : Continuous fun X : ℝ ↦ deriv V (X - Y) * ϱ Y).continuousAt)
    by_cases hY : Y ∈ tsupport ϱ
    · simp only [bound, Set.indicator_of_mem hY, Real.norm_eq_abs, abs_mul]
      have hY_ball : |Y| ≤ R := by
        simpa [Real.dist_eq] using hR hY
      have hY_abs : |Y| ≤ max R 0 := hY_ball.trans (le_max_left R 0)
      obtain ⟨hY_lo, hY_hi⟩ := abs_le.mp hY_abs
      have hmem : X - Y ∈ K := Set.mem_Icc.mpr
        ⟨by linarith [hX.1, hY_hi], by linarith [hX.2, hY_lo]⟩
      exact mul_le_mul (hMV hmem) (hM₀ Y) (abs_nonneg _) (abs_nonneg _)
    · have hϱ0 : ϱ Y = 0 := image_eq_zero_of_notMem_tsupport hY
      simp [bound, Set.indicator_of_notMem hY, hϱ0]
  rw [dkDetCurrent_def]
  fun_prop

/-- **Microscopic Dean–Kawasaki Hamiltonian Integration by Parts**:
replacing `j_det` by `-∂_X Π[ϱ]` and integrating by parts against a compactly supported `C²`
response field `ϱ̂` gives
`ℋ(ϱ̂, ϱ) = ∫ (D_0 ϱ (∂_X ϱ̂)^2 + ∂_X^2 ϱ̂ Π[ϱ]) dX`. -/
theorem microDKHamiltonian_eq_irvingKirkwood {D0 μ : ℝ} {V ϱHat ϱ : ℝ → ℝ}
    (hV : ContDiff ℝ 1 V) (hV_even : ∀ r : ℝ, V (-r) = V r)
    (hV_int : Integrable (fun Y : ℝ ↦ ‖deriv V Y‖ * (1 + |Y|)))
    (hϱHat : ContDiff ℝ 2 ϱHat) (hϱHat_supp : HasCompactSupport ϱHat)
    (hϱ : ContDiff ℝ 1 ϱ) (hϱ_supp : HasCompactSupport ϱ) :
    microDKHamiltonian D0 μ V ϱHat ϱ =
      ∫ X : ℝ, (D0 * ϱ X * (deriv ϱHat X) ^ 2 +
        deriv (deriv ϱHat) X * irvingKirkwoodStress D0 μ V ϱ X) := by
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
      (irvingKirkwood_stress_identity hV hV_even hV_int hϱ hϱ_supp X).continuousAt
  have hcont_j : Continuous j := continuous_dkDetCurrent hV hϱ hϱ_supp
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
    (fun X _ ↦ irvingKirkwood_stress_identity hV hV_even hV_int hϱ hϱ_supp X)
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

end Papers.arxiv_2601_02319
