module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Peter V Dovbush, Steven G Krantz, "A
   Canonical Characterization of Normal Functions", arXiv:2601.20603,
   https://arxiv.org/abs/2601.20603. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.SeveralComplexVariables.MonomialSeries.Abel
public import Mathlib.Analysis.Analytic.OfScalars
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.RingTheory.PowerSeries.Basic

import Mathlib.Analysis.Calculus.ContDiff.CPolynomial
import Mathlib.Analysis.Calculus.TaylorIntegral
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Complex.TaylorSeries
import Mathlib.Topology.Baire.CompleteMetrizable
import Mathlib.Topology.Baire.Lemmas
import TauCeti.Analysis.Complex.PowerSeries.Polydisc
import TauCeti.MeasureTheory.Integral.Torus.Basic

/-!
# Formal Power Series Convergence, Baire Cone Bounds, and Hartogs's Theorem

Formalizes univariate and multivariate formal power series convergence, Baire-category
cone-to-sphere bounds for holomorphic homogeneous functions, Hartogs's theorem on convergence of
formal power series from convergence along complex lines through the origin, and homogeneous Taylor
polynomial and Baire-cone local ball boundedness and zero-free inverse helpers.

## Main declarations

* `IsConvergentPowerSeries`, `isConvergentPowerSeries_def`, `isConvergentPowerSeries_iff`,
  `isConvergentPowerSeries_iff_exists_bound`, `isConvergentPowerSeries_iff_exists_pow_bound`,
  `isConvergentPowerSeries_zero`, `isConvergentPowerSeries_const_one`,
  `not_isConvergentPowerSeries_factorial`:
  convergence of univariate complex formal power series and equivalent coefficient bounds.
* `restrictLine`, `restrictLine_def`,
  `restrictLine_coeff`, `restrictLine_zero`,
  `restrictLine_smul`: restriction of a multivariate formal power series to a complex
  line through the origin.
* `homogPart`, `homogPart_def`, `homogPart_apply`,
  `homogPart_eq_restrictLine_coeff`, `homogPart_zero`,
  `homogPart_succ_zero`, `homogPart_zero_fun`,
  `homogPart_smul`, `differentiable_homogPart`:
  homogeneous polynomial components on `EuclideanSpace ℂ (Fin n)`.
* `IsConvergentMvPowerSeries`, `isConvergentMvPowerSeries_def`,
  `isConvergentMvPowerSeries_iff`, `isConvergentMvPowerSeries_iff_exists_ball_summable`,
  `isConvergentMvPowerSeries_iff_exists_norm_le`, `isConvergentMvPowerSeries_zero`,
  `isConvergentMvPowerSeries_const_one`, `not_isConvergentMvPowerSeries_factorial`,
  `exists_isConvergentMvPowerSeries_and_not`:
  convergence of multivariate complex formal power series and non-vacuity / separation witnesses.
* `exists_sphere_ball_subset_of_iUnion_eq_univ`,
  `norm_le_of_homogeneous_of_norm_le_sphere_ball`:
  Baire-category cone-to-sphere bound for holomorphic homogeneous functions.
* `isConvergentMvPowerSeries_of_forall_sphere_restrictLine`,
  `isConvergentMvPowerSeries_of_forall_restrictLine`:
  Hartogs's theorem on convergence of formal power series from line restrictions.
* `homogTaylorPoly`, `homogTaylorPoly_def`, `homogTaylorPoly_apply`,
  `homogTaylorPoly_zero`, `homogTaylorPoly_succ_zero`,
  `homogTaylorPoly_zero_fun`, `homogTaylorPoly_smul`,
  `differentiable_homogTaylorPoly`, `hasSum_homogTaylorPoly_of_ball`,
  `norm_homogTaylorPoly_le_of_line_bound`,
  `exists_ball_norm_le_of_sphere_cone_bound`,
  `exists_ball_ne_zero_inv_norm_le_of_sphere_cone_lower_bound`:
  homogeneous Taylor polynomials and Baire-cone local ball boundedness / zero-free inverse helpers.

## Source correspondence

Corresponds to `separate-normality.tex` (`arXiv:2601.20603v2`,
Section 3, `lines 415–462`):

* `lines 415–423` (convergent power series $\mathbb{C}\{z_1,\ldots,z_n\}$, formal power series
  $\mathbb{C}[[z_1,\ldots,z_n]]$, and restrictions to complex lines through the origin):
  `IsConvergentPowerSeries`, `restrictLine`, `homogPart`, `IsConvergentMvPowerSeries`.
* `lines 429–462` (Corollary 3.5, ):
  `isConvergentMvPowerSeries_of_forall_restrictLine`,
  `isConvergentMvPowerSeries_of_forall_sphere_restrictLine` (see also
  `LocalSeparateNormality.lean` for the proof route via the local version of Theorem 3.1).

## Formalization notes

None. Formal power series are modeled directly on `MvPowerSeries (Fin n) ℂ` and convergent power
series via `IsConvergentMvPowerSeries`.
-/

@[expose] public section

namespace Papers.arxiv_2601_20603

open Filter MeasureTheory Metric Set Topology
open scoped ENNReal NNReal Real ContDiff

/-! ### Univariate formal power series convergence -/

section UnivariatePowerSeries

/-- A complex formal power series `f : PowerSeries ℂ` is *convergent* if its associated scalar
multilinear series has positive radius of convergence. -/
def IsConvergentPowerSeries (f : PowerSeries ℂ) : Prop :=
  0 < (FormalMultilinearSeries.ofScalars ℂ fun m ↦ f.coeff m).radius

/-- Definitional unfolding of `IsConvergentPowerSeries`. -/
theorem isConvergentPowerSeries_def (f : PowerSeries ℂ) :
    IsConvergentPowerSeries f =
      (0 < (FormalMultilinearSeries.ofScalars ℂ fun m ↦ f.coeff m).radius) :=
  rfl

/-- Equivalence characterization of `IsConvergentPowerSeries`. -/
@[simp, grind =]
theorem isConvergentPowerSeries_iff {f : PowerSeries ℂ} :
    IsConvergentPowerSeries f ↔
      0 < (FormalMultilinearSeries.ofScalars ℂ fun m ↦ f.coeff m).radius :=
  Iff.rfl

/-- A univariate formal power series `f : PowerSeries ℂ` is convergent if and only if there exist
`r > 0` and `M : ℝ` such that `‖f.coeff m‖ * r ^ m ≤ M` for all `m : ℕ`. -/
theorem isConvergentPowerSeries_iff_exists_bound {f : PowerSeries ℂ} :
    IsConvergentPowerSeries f ↔ ∃ r > 0, ∃ M : ℝ, ∀ m : ℕ, ‖f.coeff m‖ * r ^ m ≤ M := by
  let p : FormalMultilinearSeries ℂ ℂ ℂ :=
    FormalMultilinearSeries.ofScalars ℂ fun m ↦ f.coeff m
  have hp_norm (m : ℕ) : ‖p m‖ = ‖f.coeff m‖ :=
    FormalMultilinearSeries.ofScalars_norm ℂ (fun m ↦ f.coeff m) m
  constructor
  · intro hf
    obtain ⟨r, hr_pos, hr_lt⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp hf
    obtain ⟨M, _, hM⟩ := p.norm_mul_pow_le_of_lt_radius hr_lt
    have hr_real_pos : (0 : ℝ) < r := NNReal.coe_pos.mpr (ENNReal.coe_pos.mp hr_pos)
    refine ⟨r, hr_real_pos, M, fun m ↦ ?_⟩
    simpa only [hp_norm m] using hM m
  · rintro ⟨r, hr_pos, M, hM⟩
    lift r to ℝ≥0 using hr_pos.le
    have hr_nn : (0 : ℝ≥0) < r := by exact_mod_cast hr_pos
    refine lt_of_lt_of_le (ENNReal.coe_pos.mpr hr_nn) (p.le_radius_of_bound M fun m ↦ ?_)
    simpa only [hp_norm m] using hM m

/-- A univariate formal power series `f : PowerSeries ℂ` is convergent if and only if there exists
`K ≥ 1` such that `‖f.coeff m‖ ≤ K ^ m` for all `m ≥ 1` (allowing arbitrary constant term
`f.coeff 0`). -/
theorem isConvergentPowerSeries_iff_exists_pow_bound {f : PowerSeries ℂ} :
    IsConvergentPowerSeries f ↔ ∃ K ≥ 1, ∀ m ≥ 1, ‖f.coeff m‖ ≤ K ^ m := by
  rw [isConvergentPowerSeries_iff_exists_bound]
  constructor
  · rintro ⟨r, hr, M, hM⟩
    let M₁ : ℝ := max M 1
    let R₁ : ℝ := max r⁻¹ 1
    have hM₁ : 1 ≤ M₁ := le_max_right _ _
    have hR₁ : 1 ≤ R₁ := le_max_right _ _
    refine ⟨M₁ * R₁, one_le_mul_of_one_le_of_one_le hM₁ hR₁, fun m hm ↦ ?_⟩
    have hpowM : M₁ ≤ M₁ ^ m := by
      simpa only [pow_one] using pow_le_pow_right₀ hM₁ hm
    have hr_pow : ‖f.coeff m‖ ≤ M₁ * R₁ ^ m := by
      calc
        ‖f.coeff m‖ = (‖f.coeff m‖ * r ^ m) * r⁻¹ ^ m := by
          rw [mul_assoc, ← mul_pow, mul_inv_cancel₀ hr.ne', one_pow, mul_one]
        _ ≤ M₁ * R₁ ^ m := by
          gcongr
          · exact (hM m).trans (le_max_left _ _)
          · exact le_max_left _ _
    calc
      ‖f.coeff m‖ ≤ M₁ * R₁ ^ m := hr_pow
      _ ≤ M₁ ^ m * R₁ ^ m := by gcongr
      _ = (M₁ * R₁) ^ m := (mul_pow M₁ R₁ m).symm
  · rintro ⟨K, hK, hKm⟩
    refine ⟨K⁻¹, inv_pos.mpr (by positivity), max ‖f.coeff 0‖ 1, fun m ↦ ?_⟩
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · simp
    · calc
        ‖f.coeff m‖ * (K⁻¹) ^ m ≤ K ^ m * (K⁻¹) ^ m := by
          gcongr
          exact hKm m hm
        _ = 1 := by
          rw [← mul_pow, mul_inv_cancel₀ (by positivity), one_pow]
        _ ≤ max ‖f.coeff 0‖ 1 := le_max_right _ _

/-- The zero power series is convergent. -/
theorem isConvergentPowerSeries_zero : IsConvergentPowerSeries (0 : PowerSeries ℂ) :=
  isConvergentPowerSeries_iff_exists_bound.mpr ⟨1, zero_lt_one, 0, fun _ ↦ by simp⟩

/-- The constant-one geometric power series `∑ X^m` is convergent. -/
theorem isConvergentPowerSeries_const_one :
    IsConvergentPowerSeries (PowerSeries.mk fun _ ↦ (1 : ℂ)) :=
  isConvergentPowerSeries_iff_exists_bound.mpr ⟨1, zero_lt_one, 1, fun _ ↦ by simp⟩

/-- The factorial power series `∑ m! X^m` is not convergent. -/
theorem not_isConvergentPowerSeries_factorial :
    ¬ IsConvergentPowerSeries (PowerSeries.mk fun m ↦ (m.factorial : ℂ)) := by
  intro h
  obtain ⟨r, hr, M, hM⟩ := isConvergentPowerSeries_iff_exists_bound.mp h
  obtain ⟨K, hK⟩ := exists_nat_ge (2 / r)
  have hKr : 2 ≤ (K : ℝ) * r := (div_le_iff₀ hr).mp hK
  have hgrow : ∀ t : ℕ,
      2 ^ t * ((K.factorial : ℝ) * r ^ K) ≤ ((K + t).factorial : ℝ) * r ^ (K + t) := by
    intro t
    induction t with
    | zero => simp
    | succ t ih =>
      have hle : (K : ℝ) ≤ (K + t + 1 : ℕ) := by exact_mod_cast (by omega : K ≤ K + t + 1)
      have hstep : 2 ≤ ((K + t + 1 : ℕ) : ℝ) * r := hKr.trans (mul_le_mul_of_nonneg_right hle hr.le)
      have hmul := mul_le_mul hstep ih (by positivity) (by positivity)
      rw [← add_assoc, Nat.factorial_succ, pow_succ, pow_succ, Nat.cast_mul]
      linarith
  have hbase : 0 < (K.factorial : ℝ) * r ^ K :=
    mul_pos (Nat.cast_pos.mpr (Nat.factorial_pos K)) (pow_pos hr K)
  obtain ⟨t, ht⟩ := exists_nat_gt (M / ((K.factorial : ℝ) * r ^ K))
  have ht2 : (t : ℝ) < (2 : ℝ) ^ t := by exact_mod_cast t.lt_two_pow_self
  have hcontr := hM (K + t)
  simp only [PowerSeries.coeff_mk, Complex.norm_natCast] at hcontr
  linarith [hgrow t, (div_lt_iff₀ hbase).mp (ht.trans ht2)]

end UnivariatePowerSeries

/-! ### Multivariate formal power series: line restrictions, homogeneous parts, convergence -/

section MultivariatePowerSeries

private lemma mem_degree_eq_toFinset_iff {n m : ℕ} {α : Fin n →₀ ℕ} :
    α ∈ (Finsupp.finite_of_degree_eq (σ := Fin n) m).toFinset ↔ ∑ i, α i = m := by
  simp only [Set.Finite.mem_toFinset, Set.mem_ofPred_eq, Finsupp.degree_eq_sum]

/-- Restrict a multivariate formal power series `F : MvPowerSeries (Fin n) ℂ` to the complex line
`ζ ↦ ζ • c` through the origin, yielding the univariate formal power series whose `m`-th
coefficient is `∑_{|α| = m} F.coeff α * ∏ i, c i ^ α i`. -/
noncomputable def restrictLine {n : ℕ} (F : MvPowerSeries (Fin n) ℂ) (c : Fin n → ℂ) :
    PowerSeries ℂ :=
  PowerSeries.mk fun m ↦
    ∑ α ∈ (Finsupp.finite_of_degree_eq (σ := Fin n) m).toFinset, F.coeff α * ∏ i, c i ^ α i

/-- Definitional unfolding of `restrictLine`. -/
theorem restrictLine_def {n : ℕ} (F : MvPowerSeries (Fin n) ℂ) (c : Fin n → ℂ) :
    restrictLine F c = PowerSeries.mk fun m ↦
      ∑ α ∈ (Finsupp.finite_of_degree_eq (σ := Fin n) m).toFinset,
        F.coeff α * ∏ i, c i ^ α i :=
  rfl

/-- The `m`-th coefficient of `restrictLine F c` is the sum of `F.coeff α * ∏ i, c i ^ α i` over
multi-indices `α` of total degree `m`. -/
@[simp, grind =]
theorem restrictLine_coeff {n : ℕ} (F : MvPowerSeries (Fin n) ℂ) (c : Fin n → ℂ) (m : ℕ) :
    (restrictLine F c).coeff m =
      ∑ α ∈ (Finsupp.finite_of_degree_eq (σ := Fin n) m).toFinset,
        F.coeff α * ∏ i, c i ^ α i := by
  rw [restrictLine_def, PowerSeries.coeff_mk]

/-- Restricting the zero multivariate power series to any complex line gives `0`. -/
@[simp, grind =]
theorem restrictLine_zero {n : ℕ} (c : Fin n → ℂ) :
    restrictLine (0 : MvPowerSeries (Fin n) ℂ) c = 0 := by
  ext m
  simp

/-- Scaling the direction vector `c` by `t : ℂ` scales the `m`-th coefficient of
`restrictLine F c` by `t ^ m`. -/
theorem restrictLine_smul {n : ℕ} (F : MvPowerSeries (Fin n) ℂ) (t : ℂ) (c : Fin n → ℂ)
    (m : ℕ) :
    (restrictLine F (t • c)).coeff m = t ^ m * (restrictLine F c).coeff m := by
  rw [restrictLine_coeff, restrictLine_coeff, Finset.mul_sum]
  refine Finset.sum_congr rfl fun α hα ↦ ?_
  have hdeg : ∑ i, α i = m := mem_degree_eq_toFinset_iff.mp hα
  have hprod : (∏ i, (t • c) i ^ α i) = t ^ m * ∏ i, c i ^ α i := by
    simp only [Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib,
      Finset.prod_pow_eq_pow_sum, hdeg]
  rw [hprod]
  ring

/-- The degree-`m` homogeneous polynomial component of `F : MvPowerSeries (Fin n) ℂ`, evaluated on
`EuclideanSpace ℂ (Fin n)`. -/
noncomputable def homogPart {n : ℕ} (F : MvPowerSeries (Fin n) ℂ) (m : ℕ)
    (z : EuclideanSpace ℂ (Fin n)) : ℂ :=
  ∑ α ∈ (Finsupp.finite_of_degree_eq (σ := Fin n) m).toFinset, F.coeff α * ∏ i, z i ^ α i

/-- Definitional unfolding of `homogPart`. -/
theorem homogPart_def {n : ℕ} (F : MvPowerSeries (Fin n) ℂ) (m : ℕ)
    (z : EuclideanSpace ℂ (Fin n)) :
    homogPart F m z =
      ∑ α ∈ (Finsupp.finite_of_degree_eq (σ := Fin n) m).toFinset,
        F.coeff α * ∏ i, z i ^ α i :=
  rfl

/-- Evaluation of `homogPart`. -/
theorem homogPart_apply {n : ℕ} (F : MvPowerSeries (Fin n) ℂ) (m : ℕ)
    (z : EuclideanSpace ℂ (Fin n)) :
    homogPart F m z =
      ∑ α ∈ (Finsupp.finite_of_degree_eq (σ := Fin n) m).toFinset,
        F.coeff α * ∏ i, z i ^ α i :=
  rfl

/-- `homogPart F m z` agrees with the `m`-th coefficient of `restrictLine F z.ofLp`. -/
theorem homogPart_eq_restrictLine_coeff {n : ℕ} (F : MvPowerSeries (Fin n) ℂ) (m : ℕ)
    (z : EuclideanSpace ℂ (Fin n)) :
    homogPart F m z = (restrictLine F z.ofLp).coeff m := by
  rw [homogPart_def, restrictLine_coeff]

/-- The degree-`0` homogeneous component is constantly `F.coeff 0`. -/
@[simp, grind =]
theorem homogPart_zero {n : ℕ} (F : MvPowerSeries (Fin n) ℂ) (z : EuclideanSpace ℂ (Fin n)) :
    homogPart F 0 z = F.coeff 0 := by
  rw [homogPart_def]
  have h0 : (Finsupp.finite_of_degree_eq (σ := Fin n) 0).toFinset = {0} := by
    ext α
    simp [Finsupp.degree_eq_zero_iff]
  rw [h0, Finset.sum_singleton]
  simp

/-- At `z = 0`, any homogeneous component of degree `m + 1` vanishes. -/
@[simp, grind =]
theorem homogPart_succ_zero {n : ℕ} (F : MvPowerSeries (Fin n) ℂ) (m : ℕ) :
    homogPart F (m + 1) 0 = 0 := by
  rw [homogPart_def]
  refine Finset.sum_eq_zero fun α hα ↦ ?_
  have hdeg : ∑ i, α i = m + 1 := mem_degree_eq_toFinset_iff.mp hα
  have hne : α ≠ 0 := fun h0 ↦ by simp [h0] at hdeg
  obtain ⟨i, hi⟩ := DFunLike.ne_iff.mp hne
  have hi' : α i ≠ 0 := hi
  have hprod : (∏ j : Fin n, (0 : EuclideanSpace ℂ (Fin n)) j ^ α j) = 0 :=
    Finset.prod_eq_zero (Finset.mem_univ i) (by simp [zero_pow hi'])
  rw [hprod, mul_zero]

/-- Every homogeneous component of the zero multivariate power series is zero. -/
@[simp, grind =]
theorem homogPart_zero_fun {n : ℕ} (m : ℕ) (z : EuclideanSpace ℂ (Fin n)) :
    homogPart (0 : MvPowerSeries (Fin n) ℂ) m z = 0 := by
  rw [homogPart_def]
  simp

/-- Homogeneity of `homogPart`: `homogPart F m (c • z) = c ^ m * homogPart F m z`. -/
@[simp, grind =]
theorem homogPart_smul {n : ℕ} (F : MvPowerSeries (Fin n) ℂ) (m : ℕ) (c : ℂ)
    (z : EuclideanSpace ℂ (Fin n)) :
    homogPart F m (c • z) = c ^ m * homogPart F m z := by
  rw [homogPart_eq_restrictLine_coeff, homogPart_eq_restrictLine_coeff]
  exact restrictLine_smul F c z.ofLp m

private lemma differentiable_finset_prod_univ {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] {κ : Type*} (s : Finset κ) {g : κ → E → ℂ}
    (hg : ∀ i ∈ s, Differentiable ℂ (g i)) :
    Differentiable ℂ (fun x : E ↦ ∏ i ∈ s, g i x) := by
  classical
  induction s using Finset.induction with
  | empty => simpa only [Finset.prod_empty] using differentiable_const 1
  | insert a s ha ih =>
    simp_rw [Finset.prod_insert ha]
    exact (hg a (Finset.mem_insert_self a s)).mul
      (ih fun i hi ↦ hg i (Finset.mem_insert_of_mem hi))

/-- Each homogeneous component `z ↦ homogPart F m z` is entire (`Differentiable ℂ`) on
`EuclideanSpace ℂ (Fin n)`. -/
theorem differentiable_homogPart {n : ℕ} (F : MvPowerSeries (Fin n) ℂ) (m : ℕ) :
    Differentiable ℂ (homogPart F m) := by
  have hfun : homogPart F m = fun z ↦
      ∑ α ∈ (Finsupp.finite_of_degree_eq (σ := Fin n) m).toFinset,
        F.coeff α * ∏ i, z i ^ α i := by
    ext z
    rfl
  rw [hfun]
  refine Differentiable.fun_sum fun α _ ↦ ?_
  refine Differentiable.const_mul ?_ _
  refine differentiable_finset_prod_univ Finset.univ fun i _ ↦ ?_
  have hcoord : Differentiable ℂ (fun z : EuclideanSpace ℂ (Fin n) ↦ z i) := by
    let e := (WithLp.linearEquiv 2 ℂ (Fin n → ℂ)).toContinuousLinearEquiv.toContinuousLinearMap
    exact ((ContinuousLinearMap.proj i).comp e).differentiable
  exact hcoord.pow (α i)

/-- A multivariate formal power series `F : MvPowerSeries (Fin n) ℂ` is *convergent* if the origin
belongs to the open domain of absolute convergence `Complex.monomialConvDomain` of its
coefficients. -/
def IsConvergentMvPowerSeries {n : ℕ} (F : MvPowerSeries (Fin n) ℂ) : Prop :=
  (0 : Fin n → ℂ) ∈ Complex.monomialConvDomain
    (fun α : Fin n → ℕ ↦ MvPowerSeries.coeff (Finsupp.equivFunOnFinite.symm α) F)

/-- Definitional unfolding of `IsConvergentMvPowerSeries`. -/
theorem isConvergentMvPowerSeries_def {n : ℕ} (F : MvPowerSeries (Fin n) ℂ) :
    IsConvergentMvPowerSeries F = ((0 : Fin n → ℂ) ∈ Complex.monomialConvDomain
      (fun α : Fin n → ℕ ↦ MvPowerSeries.coeff (Finsupp.equivFunOnFinite.symm α) F)) :=
  rfl

/-- Equivalence characterization of `IsConvergentMvPowerSeries`. -/
@[simp, grind =]
theorem isConvergentMvPowerSeries_iff {n : ℕ} {F : MvPowerSeries (Fin n) ℂ} :
    IsConvergentMvPowerSeries F ↔ (0 : Fin n → ℂ) ∈ Complex.monomialConvDomain
      (fun α : Fin n → ℕ ↦ MvPowerSeries.coeff (Finsupp.equivFunOnFinite.symm α) F) :=
  Iff.rfl

/-- A multivariate formal power series `F : MvPowerSeries (Fin n) ℂ` is convergent if and only if
the monomial norm series `∑_α ‖F.coeff α * ∏ i, z i ^ α i‖` is summable on some open polydisc
`Metric.ball (0 : Fin n → ℂ) r` (`r > 0`). -/
theorem isConvergentMvPowerSeries_iff_exists_ball_summable {n : ℕ} {F : MvPowerSeries (Fin n) ℂ} :
    IsConvergentMvPowerSeries F ↔ ∃ r > 0, ∀ z ∈ Metric.ball (0 : Fin n → ℂ) r,
      Summable fun α : Fin n →₀ ℕ ↦ ‖F.coeff α * ∏ i, z i ^ α i‖ := by
  let c : (Fin n → ℕ) → ℂ := fun α ↦ F.coeff (Finsupp.equivFunOnFinite.symm α)
  have heq (z : Fin n → ℂ) :
      (fun α : Fin n → ℕ ↦ ‖(∏ i, z i ^ α i) • c α‖) =
        (fun α : Fin n →₀ ℕ ↦ ‖F.coeff α * ∏ i, z i ^ α i‖) ∘
          Finsupp.equivFunOnFinite.symm := by
    ext α
    simp [c, mul_comm]
  constructor
  · intro hF
    rw [isConvergentMvPowerSeries_iff] at hF
    obtain ⟨r, hr, hball⟩ :=
      Metric.isOpen_iff.mp (Complex.isOpen_monomialConvDomain c) 0 hF
    refine ⟨r, hr, fun z hz ↦ ?_⟩
    have hs := Complex.summable_norm_of_mem_monomialConvDomain (hball hz)
    rw [heq z] at hs
    exact (Equiv.summable_iff Finsupp.equivFunOnFinite.symm).mp hs
  · rintro ⟨r, hr, hball⟩
    rw [isConvergentMvPowerSeries_iff, Complex.monomialConvDomain_def]
    refine mem_interior.mpr ⟨Metric.ball (0 : Fin n → ℂ) r, fun z hz ↦ ?_,
      Metric.isOpen_ball, Metric.mem_ball_self hr⟩
    change Summable fun α : Fin n → ℕ ↦ ‖(∏ i, z i ^ α i) • c α‖
    rw [heq z]
    exact (Equiv.summable_iff Finsupp.equivFunOnFinite.symm).mpr (hball z hz)

/-- A multivariate formal power series `F : MvPowerSeries (Fin n) ℂ` is convergent if and only if
there exist `r > 0` and `M : ℝ` such that `‖F.coeff α‖ * r ^ (∑ i, α i) ≤ M` for all
multi-indices `α : Fin n →₀ ℕ`. -/
theorem isConvergentMvPowerSeries_iff_exists_norm_le {n : ℕ} {F : MvPowerSeries (Fin n) ℂ} :
    IsConvergentMvPowerSeries F ↔
      ∃ r > 0, ∃ M : ℝ, ∀ α : Fin n →₀ ℕ, ‖F.coeff α‖ * r ^ (∑ i, α i) ≤ M := by
  let c : (Fin n → ℕ) → ℂ := fun α ↦ F.coeff (Finsupp.equivFunOnFinite.symm α)
  constructor
  · intro hF
    rw [isConvergentMvPowerSeries_iff] at hF
    obtain ⟨r, hr, hball⟩ :=
      Metric.isOpen_iff.mp (Complex.isOpen_monomialConvDomain c) 0 hF
    have hw_mem : (fun _ : Fin n ↦ ((r / 2 : ℝ) : ℂ)) ∈
        Complex.monomialConvDomain c := by
      refine hball ((ball_pi (0 : Fin n → ℂ) hr).symm ▸ fun i _ ↦ ?_)
      simp only [Pi.zero_apply, Metric.mem_ball, dist_zero_right, Complex.norm_real,
        Real.norm_of_nonneg (half_pos hr).le]
      exact half_lt_self hr
    rw [Complex.monomialConvDomain_eq_interior_monomialBoundedSet] at hw_mem
    obtain ⟨M, hM⟩ := Complex.mem_monomialBoundedSet_iff.mp (interior_subset hw_mem)
    refine ⟨r / 2, half_pos hr, M, fun α ↦ ?_⟩
    have hα := hM (Finsupp.equivFunOnFinite α)
    have heq : ‖(∏ i, ((r / 2 : ℝ) : ℂ) ^ α i) • c (Finsupp.equivFunOnFinite α)‖ =
        ‖F.coeff α‖ * (r / 2) ^ (∑ i, α i) := by
      simp only [c, Equiv.symm_apply_apply, smul_eq_mul, norm_mul, Finset.prod_pow_eq_pow_sum,
        norm_pow, Complex.norm_real, Real.norm_of_nonneg (half_pos hr).le]
      ring
    exact heq ▸ hα
  · rintro ⟨r, hr, M, hM⟩
    let w : Fin n → ℂ := fun _ ↦ (r : ℂ)
    have hw_bdd : w ∈ Complex.monomialBoundedSet c := by
      refine Complex.mem_monomialBoundedSet_iff.mpr ⟨M, fun α ↦ ?_⟩
      have hα := hM (Finsupp.equivFunOnFinite.symm α)
      have hsum : (∑ i, (Finsupp.equivFunOnFinite.symm α) i) = ∑ i, α i := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rfl
      rw [hsum] at hα
      have heq : ‖(∏ i, w i ^ α i) • c α‖ =
          ‖F.coeff (Finsupp.equivFunOnFinite.symm α)‖ * r ^ (∑ i, α i) := by
        simp only [w, c, smul_eq_mul, norm_mul, Finset.prod_pow_eq_pow_sum, norm_pow,
          Complex.norm_real, Real.norm_of_nonneg hr.le]
        ring
      exact heq ▸ hα
    rw [isConvergentMvPowerSeries_iff]
    refine Complex.pi_ball_subset_monomialConvDomain_of_mem_monomialBoundedSet hw_bdd fun i _ ↦ ?_
    rw [mem_ball_zero_iff]
    simp only [w, Pi.zero_apply, norm_zero, Complex.norm_real, Real.norm_of_nonneg hr.le]
    exact hr

/-- The zero multivariate formal power series is convergent. -/
theorem isConvergentMvPowerSeries_zero {n : ℕ} :
    IsConvergentMvPowerSeries (0 : MvPowerSeries (Fin n) ℂ) :=
  isConvergentMvPowerSeries_iff_exists_norm_le.mpr ⟨1, zero_lt_one, 0, fun _ ↦ by simp⟩

/-- The constant-one geometric series `∑ z^α` is convergent. -/
theorem isConvergentMvPowerSeries_const_one (n : ℕ) :
    IsConvergentMvPowerSeries (fun _ : Fin n →₀ ℕ ↦ (1 : ℂ)) := by
  refine isConvergentMvPowerSeries_iff_exists_norm_le.mpr ⟨1, zero_lt_one, 1, fun α ↦ ?_⟩
  change ‖(1 : ℂ)‖ * (1 : ℝ) ^ (∑ i, α i) ≤ 1
  simp

/-- In dimension `n ≥ 1`, the factorial series `∑ (α₀)! z^α` is not convergent. -/
theorem not_isConvergentMvPowerSeries_factorial {n : ℕ} (hn : 1 ≤ n) :
    ¬ IsConvergentMvPowerSeries (fun α : Fin n →₀ ℕ ↦ ((α ⟨0, hn⟩).factorial : ℂ)) := by
  intro h
  let F : MvPowerSeries (Fin n) ℂ := fun α ↦ ((α ⟨0, hn⟩).factorial : ℂ)
  obtain ⟨r, hr, M, hM⟩ :=
    isConvergentMvPowerSeries_iff_exists_norm_le.mp (h : IsConvergentMvPowerSeries F)
  refine not_isConvergentPowerSeries_factorial
    (isConvergentPowerSeries_iff_exists_bound.mpr ⟨r, hr, M, fun m ↦ ?_⟩)
  have hα := hM (Finsupp.single ⟨0, hn⟩ m)
  rw [PowerSeries.coeff_mk]
  have hdeg : (∑ i : Fin n, (Finsupp.single ⟨0, hn⟩ m) i) = m := by simp
  have hval : F.coeff (Finsupp.single ⟨0, hn⟩ m) = (m.factorial : ℂ) := by
    rw [MvPowerSeries.coeff_apply]
    simp [F]
  rwa [hdeg, hval] at hα

/-- Non-vacuity and separation witness for `IsConvergentMvPowerSeries` when `1 ≤ n`: the geometric
series converges while the factorial series in the zeroth coordinate does not. -/
theorem exists_isConvergentMvPowerSeries_and_not {n : ℕ} (hn : 1 ≤ n) :
    ∃ F₁ F₂ : MvPowerSeries (Fin n) ℂ,
      IsConvergentMvPowerSeries F₁ ∧ ¬ IsConvergentMvPowerSeries F₂ :=
  ⟨fun _ ↦ 1, fun α ↦ ((α ⟨0, hn⟩).factorial : ℂ),
    isConvergentMvPowerSeries_const_one n, not_isConvergentMvPowerSeries_factorial hn⟩

end MultivariatePowerSeries

/-! ### Baire-category cone-to-sphere bounds for holomorphic homogeneous functions -/

section BaireSphereBounds

/-- **Baire category theorem on the Euclidean unit sphere.** For `1 ≤ n`, if a countable family of
closed subsets `S : ℕ → Set (EuclideanSpace ℂ (Fin n))` covers `Metric.sphere 0 1`, then some `S k`
contains a nonempty sphere-ball `Metric.sphere 0 1 ∩ Metric.ball u₀ η` centered at a unit vector
`u₀ ∈ Metric.sphere 0 1` with `0 < η`. -/
theorem exists_sphere_ball_subset_of_iUnion_eq_univ {n : ℕ} (hn : 1 ≤ n)
    {S : ℕ → Set (EuclideanSpace ℂ (Fin n))} (hS_closed : ∀ k, IsClosed (S k))
    (hS_cover : Metric.sphere (0 : EuclideanSpace ℂ (Fin n)) 1 ⊆ ⋃ k, S k) :
    ∃ (k : ℕ) (u₀ : EuclideanSpace ℂ (Fin n)) (η : ℝ),
      u₀ ∈ Metric.sphere (0 : EuclideanSpace ℂ (Fin n)) 1 ∧ 0 < η ∧
      Metric.sphere (0 : EuclideanSpace ℂ (Fin n)) 1 ∩ Metric.ball u₀ η ⊆ S k := by
  let X := Metric.sphere (0 : EuclideanSpace ℂ (Fin n)) 1
  have : CompleteSpace X := Metric.isClosed_sphere.completeSpace_coe
  let v₀ : EuclideanSpace ℂ (Fin n) := WithLp.toLp 2 (Pi.single ⟨0, hn⟩ (1 : ℂ))
  have hv₀ : v₀ ∈ X := by
    rw [Metric.mem_sphere, dist_zero_right, EuclideanSpace.norm_eq]
    have hsum : (∑ i : Fin n, ‖v₀ i‖ ^ 2) = 1 := by
      rw [Finset.sum_eq_single ⟨0, hn⟩]
      · simp [v₀]
      · intro i _ hi
        simp [v₀, Pi.single_eq_of_ne hi]
      · intro hmem; exact (hmem (Finset.mem_univ _)).elim
    simp [hsum]
  have : Nonempty X := ⟨⟨v₀, hv₀⟩⟩
  let T : ℕ → Set X := fun k ↦ Subtype.val ⁻¹' S k
  have hT_closed : ∀ k, IsClosed (T k) := fun k ↦
    (hS_closed k).preimage continuous_subtype_val
  have hT_cover : (⋃ k, T k) = Set.univ := by
    ext ⟨u, hu⟩
    simp only [Set.mem_iUnion, Set.mem_preimage, Set.mem_univ, iff_true, T]
    exact Set.mem_iUnion.mp (hS_cover hu)
  obtain ⟨k, hv_int⟩ := nonempty_interior_of_iUnion_of_closed hT_closed hT_cover
  obtain ⟨u_sub, hu₀_int⟩ := hv_int
  obtain ⟨η, hη, hball⟩ := Metric.isOpen_iff.mp isOpen_interior u_sub hu₀_int
  refine ⟨k, u_sub.1, η, u_sub.2, hη, fun v hv ↦ ?_⟩
  have hv_mem : (⟨v, hv.1⟩ : X) ∈ Metric.ball u_sub η := by
    simpa [Metric.mem_ball, Subtype.dist_eq] using hv.2
  exact interior_subset (s := T k) (hball hv_mem)

private lemma iteratedDeriv_line_eq_mul_factorial_of_homogeneous
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {P : E → ℂ} (hP_diff : Differentiable ℂ P) {m : ℕ} (hm : 1 ≤ m)
    (hP_hom : ∀ (c : ℂ) (z : E), P (c • z) = c ^ m * P z)
    (w₀ v : E) :
    iteratedDeriv m (fun ζ : ℂ ↦ P (w₀ + ζ • v)) 0 = (m.factorial : ℂ) * P v := by
  let h : ℂ → ℂ := fun ζ ↦ P (w₀ + ζ • v)
  let φ : ℂ → ℂ := fun τ ↦ P (τ • w₀ + v)
  let q : ℂ → ℂ := fun ζ ↦ h ζ - P v * ζ ^ m
  have h_diff : Differentiable ℂ h :=
    hP_diff.comp ((differentiable_id.smul_const v).const_add w₀)
  have φ_diff : Differentiable ℂ φ :=
    hP_diff.comp ((differentiable_id.smul_const w₀).add_const v)
  have q_diff : Differentiable ℂ q :=
    h_diff.sub ((differentiable_id.pow m).const_mul (P v))
  have hφ0 : φ 0 = P v := by simp [φ]
  obtain ⟨C₀, hC₀_pos, hC₀⟩ := (φ_diff.differentiableAt (x := 0)).isBigO_sub.exists_pos
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.eventually_nhds_iff.mp (Asymptotics.isBigOWith_iff.mp hC₀)
  have hq_zero : iteratedDeriv m q 0 = 0 := by
    refine norm_le_zero_iff.mp (le_of_forall_pos_le_add fun ε hε ↦ ?_)
    let R : ℝ := max (δ⁻¹ + 1) (((m.factorial : ℝ) * C₀) / ε + 1)
    have hR_pos : 0 < R := lt_of_lt_of_le (by positivity) (le_max_left _ _)
    have hR_delta : δ⁻¹ < R := lt_of_lt_of_le (by linarith) (le_max_left _ _)
    have hR_eps : ((m.factorial : ℝ) * C₀) / ε < R :=
      lt_of_lt_of_le (by linarith) (le_max_right _ _)
    have hq_bdd : ∀ ζ ∈ Metric.sphere (0 : ℂ) R, ‖q ζ‖ ≤ C₀ * R ^ (m - 1) := by
      intro ζ hζ
      have hζ_norm : ‖ζ‖ = R := by simpa using hζ
      have hζ_ne : ζ ≠ 0 := norm_ne_zero_iff.mp (by rw [hζ_norm]; exact hR_pos.ne')
      have hζ_inv : dist ζ⁻¹ (0 : ℂ) < δ := by
        rw [dist_zero_right, norm_inv, hζ_norm]
        exact inv_lt_of_inv_lt₀ hδ_pos hR_delta
      have hφ_bound : ‖φ ζ⁻¹ - P v‖ ≤ C₀ * R⁻¹ := by
        have hstep := @hδ ζ⁻¹ hζ_inv
        simpa [hφ0, norm_inv, hζ_norm] using hstep
      have h_id : w₀ + ζ • v = ζ • (ζ⁻¹ • w₀ + v) := by
        rw [smul_add, smul_smul, mul_inv_cancel₀ hζ_ne, one_smul]
      have h_val : q ζ = ζ ^ m * (φ ζ⁻¹ - P v) := by
        simp only [q, h, φ]
        rw [h_id, hP_hom ζ (ζ⁻¹ • w₀ + v)]
        ring
      calc
        ‖q ζ‖ = R ^ m * ‖φ ζ⁻¹ - P v‖ := by rw [h_val, norm_mul, norm_pow, hζ_norm]
        _ ≤ R ^ m * (C₀ * R⁻¹) := mul_le_mul_of_nonneg_left hφ_bound (pow_nonneg hR_pos.le m)
        _ = C₀ * (R ^ m * R⁻¹) := by ring
        _ = C₀ * R ^ (m - 1) := by
          congr 1
          obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
          simp [pow_succ, hR_pos.ne']
    have hder := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le m hR_pos
      q_diff.diffContOnCl hq_bdd
    calc
      ‖iteratedDeriv m q 0‖ ≤ (m.factorial : ℝ) * (C₀ * R ^ (m - 1)) / R ^ m := hder
      _ = ((m.factorial : ℝ) * C₀) / R := by
        obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
        simp only [Nat.add_one_sub_one, pow_succ]
        field_simp [hR_pos.ne']
      _ ≤ ε := by
        rw [div_le_iff₀ hR_pos]
        exact ((div_lt_iff₀' hε).mp hR_eps).le
      _ = 0 + ε := (zero_add ε).symm
  have hsub : iteratedDeriv m q 0 =
      iteratedDeriv m h 0 - P v * (m.factorial : ℂ) := by
    have hcd1 : ContDiffAt ℂ m h 0 := (h_diff.contDiff (n := m)).contDiffAt
    have hcd2 : ContDiffAt ℂ m (fun ζ : ℂ ↦ P v * ζ ^ m) 0 :=
      (contDiff_const.mul (contDiff_id.pow m)).contDiffAt
    have h1 : iteratedDeriv m q 0 =
        iteratedDeriv m h 0 - iteratedDeriv m (fun ζ : ℂ ↦ P v * ζ ^ m) 0 :=
      iteratedDeriv_sub hcd1 hcd2
    have h2 : iteratedDeriv m (fun ζ : ℂ ↦ P v * ζ ^ m) 0 = P v * (m.factorial : ℂ) := by
      rw [iteratedDeriv_const_mul_field, iteratedDeriv_fun_pow_zero, ite_eq_left rfl]
    rw [h1, h2]
  rw [hq_zero] at hsub
  have heq : iteratedDeriv m h 0 = P v * (m.factorial : ℂ) := sub_eq_zero.mp hsub.symm
  rw [heq, mul_comm]

/-- **Baire-category cone-to-sphere bound for holomorphic homogeneous functions.** Given a unit
vector `u₀` and radius `η > 0`, there exists a constant `C > 0` (independent of `P`, `m`, and `A`
— explicitly `(min (1 / 4) (η / 9) / 2)⁻¹`) such that any entire function
`P : EuclideanSpace ℂ (Fin n) → ℂ` homogeneous of degree `m ≥ 1` satisfying `‖P v‖ ≤ A` on
`Metric.sphere 0 1 ∩ Metric.ball u₀ η` satisfies `‖P v‖ ≤ A * C ^ m` on the entire unit sphere
`Metric.sphere 0 1`. -/
theorem norm_le_of_homogeneous_of_norm_le_sphere_ball {n : ℕ}
    {u₀ : EuclideanSpace ℂ (Fin n)} (hu₀ : u₀ ∈ Metric.sphere (0 : EuclideanSpace ℂ (Fin n)) 1)
    {η : ℝ} (hη : 0 < η) :
    ∃ C > 0, ∀ (m : ℕ), 1 ≤ m → ∀ (A : ℝ), 0 ≤ A →
      ∀ (P : EuclideanSpace ℂ (Fin n) → ℂ), Differentiable ℂ P →
        (∀ (c : ℂ) (z : EuclideanSpace ℂ (Fin n)), P (c • z) = c ^ m * P z) →
        (∀ v ∈ Metric.sphere (0 : EuclideanSpace ℂ (Fin n)) 1 ∩ Metric.ball u₀ η, ‖P v‖ ≤ A) →
        ∀ v ∈ Metric.sphere (0 : EuclideanSpace ℂ (Fin n)) 1, ‖P v‖ ≤ A * C ^ m := by
  let ρ : ℝ := min (1 / 4 : ℝ) (η / 9)
  have hρ_pos : 0 < ρ := lt_min (by norm_num) (by positivity)
  have hρ_fourth : ρ ≤ 1 / 4 := min_le_left _ _
  have hρ_eta : ρ ≤ η / 9 := min_le_right _ _
  let r : ℝ := ρ / 2
  have hr_pos : 0 < r := half_pos hρ_pos
  let C : ℝ := r⁻¹
  have hC_pos : 0 < C := inv_pos.mpr hr_pos
  refine ⟨C, hC_pos, fun m hm A hA P hP_diff hP_hom hP_bdd v hv ↦ ?_⟩
  let w₀ : EuclideanSpace ℂ (Fin n) := ((1 / 2 : ℝ) : ℂ) • u₀
  have hu₀_norm : ‖u₀‖ = 1 := by simpa using hu₀
  have hw₀_norm : ‖w₀‖ = 1 / 2 := by
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (by norm_num), hu₀_norm, mul_one]
  have hball_bdd : ∀ w ∈ Metric.closedBall w₀ ρ, ‖P w‖ ≤ A := by
    intro w hw
    have hdist : ‖w - w₀‖ ≤ ρ := by simpa [Metric.mem_closedBall, dist_eq_norm] using hw
    have hw_lower : 1 / 4 ≤ ‖w‖ := by
      have htri : ‖w₀‖ ≤ ‖w₀ - w‖ + ‖w‖ := by
        calc
          ‖w₀‖ = ‖(w₀ - w) + w‖ := by congr 1; abel
          _ ≤ ‖w₀ - w‖ + ‖w‖ := norm_add_le _ _
      rw [norm_sub_rev] at htri
      linarith [hw₀_norm, hdist, hρ_fourth]
    have hw_upper : ‖w‖ ≤ 1 := by
      have htri : ‖w‖ ≤ ‖w - w₀‖ + ‖w₀‖ := by
        calc
          ‖w‖ = ‖(w - w₀) + w₀‖ := by congr 1; abel
          _ ≤ ‖w - w₀‖ + ‖w₀‖ := norm_add_le _ _
      linarith [hw₀_norm, hdist, hρ_fourth]
    have hw_pos : 0 < ‖w‖ := lt_of_lt_of_le (by norm_num) hw_lower
    let v' : EuclideanSpace ℂ (Fin n) := ((‖w‖ : ℝ) : ℂ)⁻¹ • w
    have hv'_sphere : v' ∈ Metric.sphere (0 : EuclideanSpace ℂ (Fin n)) 1 := by
      rw [Metric.mem_sphere, dist_zero_right, norm_smul, norm_inv, Complex.norm_real,
        Real.norm_of_nonneg hw_pos.le, inv_mul_cancel₀ hw_pos.ne']
    have hv'_ball : v' ∈ Metric.ball u₀ η := by
      rw [Metric.mem_ball, dist_eq_norm]
      have hnorm_diff : |1 / 2 - ‖w‖| ≤ ρ := by
        have hab : |‖w‖ - ‖w₀‖| ≤ ‖w - w₀‖ := abs_norm_sub_norm_le w w₀
        rw [hw₀_norm, abs_sub_comm] at hab
        exact hab.trans hdist
      have hsub_eq : v' - u₀ = ((‖w‖ : ℝ) : ℂ)⁻¹ • (w - ((‖w‖ : ℝ) : ℂ) • u₀) := by
        simp only [v', smul_sub, smul_smul]
        rw [inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr hw_pos.ne'), one_smul]
      have hinner : ‖w - ((‖w‖ : ℝ) : ℂ) • u₀‖ ≤ 2 * ρ := by
        calc
          ‖w - ((‖w‖ : ℝ) : ℂ) • u₀‖
              = ‖(w - w₀) + (((1 / 2 : ℝ) - ‖w‖ : ℝ) : ℂ) • u₀‖ := by
                congr 1
                simp only [w₀, Complex.ofReal_sub, sub_smul]
                abel
          _ ≤ ‖w - w₀‖ + ‖(((1 / 2 : ℝ) - ‖w‖ : ℝ) : ℂ) • u₀‖ := norm_add_le _ _
          _ = ‖w - w₀‖ + |1 / 2 - ‖w‖| := by
            rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, hu₀_norm, mul_one]
          _ ≤ ρ + ρ := add_le_add hdist hnorm_diff
          _ = 2 * ρ := by ring
      calc
        ‖v' - u₀‖ = ‖w‖⁻¹ * ‖w - ((‖w‖ : ℝ) : ℂ) • u₀‖ := by
          rw [hsub_eq, norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hw_pos.le]
        _ ≤ 4 * (2 * ρ) := by
          refine mul_le_mul (inv_le_of_inv_le₀ (by norm_num) (by linarith)) hinner
            (norm_nonneg _) (by norm_num)
        _ = 8 * ρ := by ring
        _ < η := by linarith [hρ_eta, hη]
    have hw_eq : w = ((‖w‖ : ℝ) : ℂ) • v' := by
      simp [v', smul_smul, hw_pos.ne']
    have hPw : P w = ((‖w‖ : ℝ) : ℂ) ^ m * P v' := by
      conv_lhs => rw [hw_eq]
      exact hP_hom ((‖w‖ : ℝ) : ℂ) v'
    calc
      ‖P w‖ = ‖((‖w‖ : ℝ) : ℂ) ^ m * P v'‖ := by rw [hPw]
      _ = ‖w‖ ^ m * ‖P v'‖ := by
        rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hw_pos.le]
      _ ≤ 1 * A := by
        refine mul_le_mul (pow_le_one₀ hw_pos.le hw_upper) (hP_bdd v' ⟨hv'_sphere, hv'_ball⟩)
          (norm_nonneg _) zero_le_one
      _ = A := one_mul A
  have hv_norm : ‖v‖ = 1 := by simpa using hv
  let h : ℂ → ℂ := fun ζ ↦ P (w₀ + ζ • v)
  have h_diff : Differentiable ℂ h :=
    hP_diff.comp ((differentiable_id.smul_const v).const_add w₀)
  have h_sphere_bdd : ∀ ζ ∈ Metric.sphere (0 : ℂ) r, ‖h ζ‖ ≤ A := by
    intro ζ hζ
    refine hball_bdd (w₀ + ζ • v) ?_
    rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul, hv_norm, mul_one]
    have hζr : ‖ζ‖ = r := by simpa using hζ
    rw [hζr]
    dsimp [r]
    linarith [hρ_pos]
  have hder := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le m hr_pos
    h_diff.diffContOnCl h_sphere_bdd
  have h_id := iteratedDeriv_line_eq_mul_factorial_of_homogeneous hP_diff hm hP_hom w₀ v
  have hfac_pos : (0 : ℝ) < m.factorial := Nat.cast_pos.mpr (Nat.factorial_pos m)
  rw [h_id, norm_mul, Complex.norm_natCast] at hder
  calc
    ‖P v‖ = (m.factorial : ℝ)⁻¹ * ((m.factorial : ℝ) * ‖P v‖) := by
      rw [← mul_assoc, inv_mul_cancel₀ hfac_pos.ne', one_mul]
    _ ≤ (m.factorial : ℝ)⁻¹ * ((m.factorial : ℝ) * A / r ^ m) :=
      mul_le_mul_of_nonneg_left hder (inv_nonneg.mpr hfac_pos.le)
    _ = A * C ^ m := by
      simp only [C, inv_pow]
      field_simp [hfac_pos.ne', hr_pos.ne']

end BaireSphereBounds

/-! ### Corollary Hartogs: convergence from line restrictions -/

section HartogsFormalPowerSeries

private lemma coeff_eq_cauchy_homogPart {n : ℕ} (F : MvPowerSeries (Fin n) ℂ) {m : ℕ}
    {α : Fin n →₀ ℕ} (hα : ∑ i, α i = m) :
    ((2 * Real.pi * Complex.I : ℂ) ^ n)⁻¹ *
        (∯ z in T((0 : Fin n → ℂ), fun _ ↦ (1 : ℝ)),
          (∏ i, (z i)⁻¹ ^ (α i + 1)) • homogPart F m (WithLp.toLp 2 z)) =
      F.coeff α := by
  classical
  have hR : ∀ i : Fin n, (0 : ℝ) < 1 := fun _ ↦ zero_lt_one
  have heq :
      (fun z : Fin n → ℂ ↦
          (∏ i, (z i)⁻¹ ^ (α i + 1)) • homogPart F m (WithLp.toLp 2 z)) =
        fun z : Fin n → ℂ ↦
          ∑ β ∈ (Finsupp.finite_of_degree_eq (σ := Fin n) m).toFinset,
            (∏ i, z i ^ β i / z i ^ (α i + 1)) • F.coeff β := by
    ext z
    rw [homogPart_def, smul_eq_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun β _ ↦ ?_
    change (∏ i, (z i)⁻¹ ^ (α i + 1)) * (F.coeff β * ∏ i, z i ^ β i) =
      (∏ i, z i ^ β i / z i ^ (α i + 1)) * F.coeff β
    have hprod : (∏ i, (z i)⁻¹ ^ (α i + 1)) * (∏ i, z i ^ β i) =
        ∏ i, z i ^ β i / z i ^ (α i + 1) := by
      rw [← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      simp [div_eq_mul_inv, mul_comm]
    calc
      (∏ i, (z i)⁻¹ ^ (α i + 1)) * (F.coeff β * ∏ i, z i ^ β i)
          = ((∏ i, (z i)⁻¹ ^ (α i + 1)) * ∏ i, z i ^ β i) * F.coeff β := by ring
      _ = (∏ i, z i ^ β i / z i ^ (α i + 1)) * F.coeff β := by rw [hprod]
  have hint : ∀ β ∈ (Finsupp.finite_of_degree_eq (σ := Fin n) m).toFinset,
      TorusIntegrable
        (fun z : Fin n → ℂ ↦ (∏ i, z i ^ β i / z i ^ (α i + 1)) • F.coeff β)
        0 (fun _ ↦ (1 : ℝ)) := by
    intro β _
    have hcont_fn : Continuous (fun θ : Fin n → ℝ ↦
        (∏ i, (torusMap (0 : Fin n → ℂ) (fun _ ↦ (1 : ℝ)) θ i) ^ β i /
          (torusMap (0 : Fin n → ℂ) (fun _ ↦ (1 : ℝ)) θ i) ^ (α i + 1)) • F.coeff β) := by
      have hprod_cont : Continuous (fun θ : Fin n → ℝ ↦
          ∏ i, (torusMap (0 : Fin n → ℂ) (fun _ ↦ (1 : ℝ)) θ i) ^ β i /
            (torusMap (0 : Fin n → ℂ) (fun _ ↦ (1 : ℝ)) θ i) ^ (α i + 1)) := by
        refine continuous_finsetProd (Finset.univ : Finset (Fin n)) fun i _ ↦ ?_
        have hcoord : Continuous (fun θ : Fin n → ℝ ↦
            torusMap (0 : Fin n → ℂ) (fun _ ↦ (1 : ℝ)) θ i) :=
          (continuous_apply i).comp (TauCeti.continuous_torusMap (0 : Fin n → ℂ) (fun _ ↦ (1 : ℝ)))
        refine (hcoord.pow (β i)).div (hcoord.pow (α i + 1)) fun θ ↦ ?_
        have hn := TauCeti.norm_torusMap_apply_sub_center (c := (0 : Fin n → ℂ))
          (R := fun _ ↦ (1 : ℝ)) θ i zero_le_one
        rw [Pi.zero_apply, sub_zero] at hn
        exact pow_ne_zero _ (norm_ne_zero_iff.mp (by rw [hn]; exact one_ne_zero))
      exact hprod_cont.smul continuous_const
    exact hcont_fn.integrableOn_Icc
  rw [heq, TauCeti.torusIntegral_finsetSum _ hint]
  simp_rw [TauCeti.torusIntegral_smul_const, TauCeti.torusIntegral_prod_pow_div_pow _ _ hR]
  have hα_mem : α ∈ (Finsupp.finite_of_degree_eq (σ := Fin n) m).toFinset :=
    mem_degree_eq_toFinset_iff.mpr hα
  rw [Finset.sum_eq_single α]
  · simp only [↓reduceIte, smul_eq_mul]
    rw [← mul_assoc, inv_mul_cancel₀ (pow_ne_zero _ Complex.two_pi_I_ne_zero), one_mul]
  · intro β _ hne
    have hfun : (fun i ↦ β i) ≠ (fun i ↦ α i) := fun h ↦ hne (DFunLike.ext' h)
    simp [hfun]
  · intro hnot
    exact (hnot hα_mem).elim

/-- **Unit-sphere Hartogs theorem for formal power series.** If a multivariate formal power series
`F : MvPowerSeries (Fin n) ℂ` restricts to a convergent univariate power series along every unit
direction `u ∈ Metric.sphere (0 : EuclideanSpace ℂ (Fin n)) 1`, then `F` is convergent. -/
theorem isConvergentMvPowerSeries_of_forall_sphere_restrictLine {n : ℕ}
    {F : MvPowerSeries (Fin n) ℂ}
    (h : ∀ u ∈ Metric.sphere (0 : EuclideanSpace ℂ (Fin n)) 1,
      IsConvergentPowerSeries (restrictLine F u.ofLp)) :
    IsConvergentMvPowerSeries F := by
  cases n with
  | zero =>
    refine isConvergentMvPowerSeries_iff_exists_norm_le.mpr
      ⟨1, zero_lt_one, ‖F.coeff 0‖, fun α ↦ ?_⟩
    rw [Subsingleton.elim α 0]
    simp
  | succ n =>
    let S : ℕ → Set (EuclideanSpace ℂ (Fin (n + 1))) := fun N ↦
      {u | u ∈ Metric.sphere (0 : EuclideanSpace ℂ (Fin (n + 1))) 1 ∧
        ∀ m ≥ 1, ‖homogPart F m u‖ ≤ ((N + 1 : ℕ) : ℝ) ^ m}
    have hS_closed : ∀ N, IsClosed (S N) := by
      intro N
      have heq : S N = Metric.sphere (0 : EuclideanSpace ℂ (Fin (n + 1))) 1 ∩
          ⋂ m : ℕ, ⋂ (_ : 1 ≤ m),
            {u : EuclideanSpace ℂ (Fin (n + 1)) | ‖homogPart F m u‖ ≤ ((N + 1 : ℕ) : ℝ) ^ m} := by
        ext u
        simp [S]
      rw [heq]
      refine Metric.isClosed_sphere.inter (isClosed_iInter fun m ↦ isClosed_iInter fun _ ↦ ?_)
      exact isClosed_Iic.preimage (differentiable_homogPart F m).continuous.norm
    have hS_cover : Metric.sphere (0 : EuclideanSpace ℂ (Fin (n + 1))) 1 ⊆ ⋃ N, S N := by
      intro u hu
      obtain ⟨K, hK_ge, hK⟩ := isConvergentPowerSeries_iff_exists_pow_bound.mp (h u hu)
      obtain ⟨N, hKN⟩ := exists_nat_ge K
      refine Set.mem_iUnion.mpr ⟨N, hu, fun m hm ↦ ?_⟩
      rw [homogPart_eq_restrictLine_coeff]
      have hK_le : K ≤ ((N + 1 : ℕ) : ℝ) := hKN.trans (by exact_mod_cast Nat.le_succ N)
      exact (hK m hm).trans (pow_le_pow_left₀ (by linarith) hK_le m)
    obtain ⟨N₀, u₀, η, hu₀, hη, hsub⟩ :=
      exists_sphere_ball_subset_of_iUnion_eq_univ (Nat.succ_pos n) hS_closed hS_cover
    obtain ⟨C, _, hC⟩ := norm_le_of_homogeneous_of_norm_le_sphere_ball hu₀ hη
    let K₀ : ℝ := ((N₀ + 1 : ℕ) : ℝ)
    have hsphere_bdd : ∀ m ≥ 1, ∀ v ∈ Metric.sphere (0 : EuclideanSpace ℂ (Fin (n + 1))) 1,
        ‖homogPart F m v‖ ≤ (K₀ * C) ^ m := by
      intro m hm v hv
      have hloc : ∀ u ∈ Metric.sphere (0 : EuclideanSpace ℂ (Fin (n + 1))) 1 ∩ Metric.ball u₀ η,
          ‖homogPart F m u‖ ≤ K₀ ^ m :=
        fun u hu ↦ (hsub hu).2 m hm
      have hres := hC m hm (K₀ ^ m) (pow_nonneg (by positivity) m) (homogPart F m)
        (differentiable_homogPart F m) (fun c z ↦ homogPart_smul F m c z) hloc v hv
      simpa [mul_pow] using hres
    let sqN : ℝ := Real.sqrt (n + 1 : ℝ)
    have hsqN_pos : 0 < sqN := Real.sqrt_pos.mpr (by positivity)
    let K₁ : ℝ := max (sqN * (K₀ * C)) 1
    have hK₁_ge : 1 ≤ K₁ := le_max_right _ _
    have hK₁_pos : 0 < K₁ := lt_of_lt_of_le zero_lt_one hK₁_ge
    refine isConvergentMvPowerSeries_iff_exists_norm_le.mpr
      ⟨K₁⁻¹, inv_pos.mpr hK₁_pos, max ‖F.coeff 0‖ 1, fun α ↦ ?_⟩
    rcases Nat.eq_zero_or_pos (∑ i, α i) with hm0 | hm_pos
    · have hα0 : α = 0 := by
        ext i
        exact Nat.eq_zero_of_le_zero (hm0 ▸ Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _)
          (Finset.mem_univ i))
      subst hα0
      simp
    · set m : ℕ := ∑ i, α i
      have hm1 : 1 ≤ m := hm_pos
      have htorus_bdd : ∀ z ∈ Set.univ.pi (fun _ : Fin (n + 1) ↦ Metric.sphere (0 : ℂ) 1),
          ‖homogPart F m (WithLp.toLp 2 z)‖ ≤ K₁ ^ m := by
        intro z hz
        have hznorm : ‖WithLp.toLp 2 z‖ = sqN := by
          rw [EuclideanSpace.norm_eq]
          have hsum : (∑ i : Fin (n + 1), ‖(WithLp.toLp 2 z) i‖ ^ 2) = (n + 1 : ℝ) := by
            have h1 (i : Fin (n + 1)) : ‖(WithLp.toLp 2 z) i‖ ^ 2 = 1 := by
              have hi := Metric.mem_sphere.mp (hz i trivial)
              rw [dist_zero_right] at hi
              change ‖z i‖ ^ 2 = 1
              simp [hi]
            simp [h1]
          rw [hsum]
        let u : EuclideanSpace ℂ (Fin (n + 1)) := ((sqN⁻¹ : ℝ) : ℂ) • WithLp.toLp 2 z
        have hu_sphere : u ∈ Metric.sphere (0 : EuclideanSpace ℂ (Fin (n + 1))) 1 := by
          rw [Metric.mem_sphere, dist_zero_right, norm_smul, Complex.norm_real,
            Real.norm_of_nonneg (inv_nonneg.mpr hsqN_pos.le), hznorm, inv_mul_cancel₀ hsqN_pos.ne']
        have hzeq : WithLp.toLp 2 z = (sqN : ℂ) • u := by
          simp [u, smul_smul, hsqN_pos.ne']
        calc
          ‖homogPart F m (WithLp.toLp 2 z)‖ = sqN ^ m * ‖homogPart F m u‖ := by
            rw [hzeq, homogPart_smul, norm_mul, norm_pow, Complex.norm_real,
              Real.norm_of_nonneg hsqN_pos.le]
          _ ≤ sqN ^ m * (K₀ * C) ^ m := by
            gcongr
            exact hsphere_bdd m hm1 u hu_sphere
          _ = (sqN * (K₀ * C)) ^ m := (mul_pow _ _ _).symm
          _ ≤ K₁ ^ m := pow_le_pow_left₀ (by positivity) (le_max_left _ _) m
      have hcoeff_bdd := TauCeti.norm_torusIntegral_cauchyCoeff_le (c := (0 : Fin (n + 1) → ℂ))
        (R := fun _ ↦ (1 : ℝ)) (fun _ ↦ zero_lt_one) htorus_bdd α
      have hcoeff_eq := coeff_eq_cauchy_homogPart F (m := m) rfl
      simp only [inv_one, one_pow, Finset.prod_const_one, mul_one] at hcoeff_bdd
      have hint_congr :
          (∯ z in T((0 : Fin (n + 1) → ℂ), fun _ ↦ (1 : ℝ)),
              (∏ i, (z i - (0 : Fin (n + 1) → ℂ) i) ^ (α i + 1))⁻¹ •
                homogPart F m (WithLp.toLp 2 z)) =
            ∯ z in T((0 : Fin (n + 1) → ℂ), fun _ ↦ (1 : ℝ)),
              (∏ i, (z i)⁻¹ ^ (α i + 1)) • homogPart F m (WithLp.toLp 2 z) := by
        congr 1; ext z; congr 1
        rw [← Finset.prod_inv_distrib]
        refine Finset.prod_congr rfl fun i _ ↦ ?_
        rw [Pi.zero_apply, sub_zero, inv_pow]
      have hcoeff_le : ‖F.coeff α‖ ≤ K₁ ^ m := by
        rw [← hcoeff_eq]
        rw [hint_congr] at hcoeff_bdd
        simpa only [smul_eq_mul, inv_pow] using hcoeff_bdd
      calc
        ‖F.coeff α‖ * (K₁⁻¹) ^ m ≤ K₁ ^ m * (K₁⁻¹) ^ m := by gcongr
        _ = 1 := by rw [← mul_pow, mul_inv_cancel₀ hK₁_pos.ne', one_pow]
        _ ≤ max ‖F.coeff 0‖ 1 := le_max_right _ _

/-- **Hartogs's theorem on formal power series.** If the restriction `restrictLine F c` of a
multivariate formal power series `F : MvPowerSeries (Fin n) ℂ` to every complex line through the
origin is convergent, then `F` is convergent. -/
theorem isConvergentMvPowerSeries_of_forall_restrictLine {n : ℕ} {F : MvPowerSeries (Fin n) ℂ}
    (h : ∀ c : Fin n → ℂ, IsConvergentPowerSeries (restrictLine F c)) :
    IsConvergentMvPowerSeries F :=
  isConvergentMvPowerSeries_of_forall_sphere_restrictLine fun u _ ↦ h u.ofLp

end HartogsFormalPowerSeries

/-! ### Homogeneous Taylor polynomials and Baire-cone local ball bounds -/


section HomogTaylorPoly

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- The degree-`m` homogeneous Taylor polynomial of `f : E → ℂ` at the origin:
`homogTaylorPoly f m z = (m! : ℂ)⁻¹ * iteratedFDeriv ℂ m f 0 (fun _ ↦ z)`. -/
noncomputable def homogTaylorPoly (f : E → ℂ) (m : ℕ) (z : E) : ℂ :=
  ((m.factorial : ℂ)⁻¹) * iteratedFDeriv ℂ m f 0 (fun _ ↦ z)

/-- Definitional unfolding of `homogTaylorPoly`. -/
theorem homogTaylorPoly_def (f : E → ℂ) (m : ℕ) (z : E) :
    homogTaylorPoly f m z = ((m.factorial : ℂ)⁻¹) * iteratedFDeriv ℂ m f 0 (fun _ ↦ z) :=
  rfl

/-- Evaluation of `homogTaylorPoly`. -/
theorem homogTaylorPoly_apply (f : E → ℂ) (m : ℕ) (z : E) :
    homogTaylorPoly f m z = ((m.factorial : ℂ)⁻¹) * iteratedFDeriv ℂ m f 0 (fun _ ↦ z) :=
  rfl

/-- The degree-`0` homogeneous Taylor polynomial at `0` is constantly `f 0`. -/
@[simp, grind =]
theorem homogTaylorPoly_zero (f : E → ℂ) (z : E) :
    homogTaylorPoly f 0 z = f 0 := by
  simp [homogTaylorPoly_def]

/-- At `z = 0`, any homogeneous Taylor polynomial of positive degree `m + 1` vanishes. -/
@[simp, grind =]
theorem homogTaylorPoly_succ_zero (f : E → ℂ) (m : ℕ) :
    homogTaylorPoly f (m + 1) 0 = 0 := by
  rw [homogTaylorPoly_def]
  have hzero : iteratedFDeriv ℂ (m + 1) f 0 (fun _ : Fin (m + 1) ↦ (0 : E)) = 0 :=
    (iteratedFDeriv ℂ (m + 1) f 0).map_coord_zero (0 : Fin (m + 1)) rfl
  rw [hzero, mul_zero]

/-- Every homogeneous Taylor polynomial of the zero function is zero. -/
@[simp, grind =]
theorem homogTaylorPoly_zero_fun (m : ℕ) (z : E) :
    homogTaylorPoly (0 : E → ℂ) m z = 0 := by
  simp [homogTaylorPoly_def]

/-- Homogeneity of `homogTaylorPoly`:
`homogTaylorPoly f m (c • z) = c ^ m * homogTaylorPoly f m z`. -/
@[simp, grind =]
theorem homogTaylorPoly_smul (f : E → ℂ) (m : ℕ) (c : ℂ) (z : E) :
    homogTaylorPoly f m (c • z) = c ^ m * homogTaylorPoly f m z := by
  rw [homogTaylorPoly_def, homogTaylorPoly_def]
  have hsmul : iteratedFDeriv ℂ m f 0 (fun _ : Fin m ↦ c • z) =
      c ^ m * iteratedFDeriv ℂ m f 0 (fun _ : Fin m ↦ z) := by
    have h := (iteratedFDeriv ℂ m f 0).map_smul_univ (fun _ : Fin m ↦ c) (fun _ : Fin m ↦ z)
    simpa [Finset.prod_const, Finset.card_fin] using h
  rw [hsmul]
  ring

/-- Each homogeneous Taylor polynomial `z ↦ homogTaylorPoly f m z` is entire (`Differentiable ℂ`)
on `E`. -/
theorem differentiable_homogTaylorPoly (f : E → ℂ) (m : ℕ) :
    Differentiable ℂ (homogTaylorPoly f m) := by
  have hdiag : Differentiable ℂ (fun z : E ↦ iteratedFDeriv ℂ m f 0 (fun _ : Fin m ↦ z)) :=
    ((iteratedFDeriv ℂ m f 0).contDiff.differentiable one_ne_zero).comp
      (differentiable_pi.mpr fun _ ↦ differentiable_id)
  exact hdiag.const_mul ((m.factorial : ℂ)⁻¹)

private lemma iteratedDeriv_slice_eq_iteratedFDeriv_of_contDiffAt
    {f : E → ℂ} {m : ℕ} (hf : ContDiffAt ℂ m f 0) (z : E) :
    iteratedDeriv m (fun ζ : ℂ ↦ f (ζ • z)) 0 = iteratedFDeriv ℂ m f 0 (fun _ ↦ z) := by
  have haux : ∀ k ≤ m, ∀ᶠ ζ in 𝓝 (0 : ℂ),
      iteratedDeriv k (fun t : ℂ ↦ f (t • z)) ζ = iteratedFDeriv ℂ k f (ζ • z) (fun _ ↦ z) := by
    intro k hk
    induction k with
    | zero =>
      exact Filter.Eventually.of_forall fun ζ ↦ by simp
    | succ k ih =>
      have hk' : k ≤ m := Nat.le_of_succ_le hk
      have hcd_ev : ∀ᶠ y in 𝓝 (0 : E), ContDiffAt ℂ (k + 1) f y :=
        (hf.of_le (by exact_mod_cast hk)).eventually (by simp)
      have hline_tend : Tendsto (fun ζ : ℂ ↦ ζ • z) (𝓝 (0 : ℂ)) (𝓝 (0 : E)) := by
        have hcont : Continuous (fun ζ : ℂ ↦ ζ • z) := continuous_id.smul continuous_const
        simpa using hcont.tendsto (0 : ℂ)
      have hcd_slice : ∀ᶠ ζ in 𝓝 (0 : ℂ), ContDiffAt ℂ (k + 1) f ((0 : E) + ζ • z) := by
        simpa only [zero_add] using hline_tend.eventually hcd_ev
      filter_upwards [(ih hk').eventually_nhds, hcd_slice] with ζ hζ_eq hζ_cd
      rw [iteratedDeriv_succ, Filter.EventuallyEq.deriv_eq hζ_eq]
      have hstep := hζ_cd.deriv_fderiv_add_smul
      simpa only [zero_add] using hstep
  simpa using (haux m le_rfl).self_of_nhds

/-- **Homogeneous Taylor expansion on an open ball.** If `f : E → ℂ` is complex differentiable on
`Metric.ball 0 r` (`r > 0`) on a finite-dimensional complex normed space `E`, then for every
`z ∈ Metric.ball 0 r` the homogeneous Taylor series `∑' m, homogTaylorPoly f m z` converges to
`f z`. -/
theorem hasSum_homogTaylorPoly_of_ball [FiniteDimensional ℂ E] {f : E → ℂ} {r : ℝ}
    (hf : DifferentiableOn ℂ f (Metric.ball (0 : E) r)) {z : E} (hz : z ∈ Metric.ball (0 : E) r) :
    HasSum (fun m : ℕ ↦ homogTaylorPoly f m z) (f z) := by
  have hr : 0 < r := Metric.pos_of_mem_ball hz
  have hcd : ContDiffOn ℂ ω f (Metric.ball (0 : E) r) :=
    hf.contDiffOn_of_finiteDimensional Metric.isOpen_ball
  have hcd0 : ContDiffAt ℂ ω f 0 :=
    hcd.contDiffAt (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hr))
  by_cases hz0 : z = 0
  · subst hz0
    have hsingle : ∀ m : ℕ, m ≠ 0 → homogTaylorPoly f m 0 = 0 := by
      intro m hm
      obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm
      exact homogTaylorPoly_succ_zero f k
    simpa [homogTaylorPoly_zero] using hasSum_single (0 : ℕ) hsingle
  · have hz_norm_pos : 0 < ‖z‖ := norm_pos_iff.mpr hz0
    have hz_lt_r : ‖z‖ < r := by simpa using hz
    let R : ℝ := r / ‖z‖
    have hR_gt_one : 1 < R := (one_lt_div hz_norm_pos).mpr hz_lt_r
    let φ : ℂ → ℂ := fun ζ ↦ f (ζ • z)
    have hmaps : MapsTo (fun ζ : ℂ ↦ ζ • z) (Metric.ball (0 : ℂ) R) (Metric.ball (0 : E) r) := by
      intro ζ hζ
      rw [mem_ball_zero_iff] at hζ ⊢
      rw [norm_smul]
      exact (lt_div_iff₀ hz_norm_pos).mp hζ
    have hφ_diff : DifferentiableOn ℂ φ (Metric.ball (0 : ℂ) R) :=
      hf.comp (differentiable_id.smul_const z).differentiableOn hmaps
    have h1_mem : (1 : ℂ) ∈ Metric.ball (0 : ℂ) R := by
      simpa [mem_ball_zero_iff] using hR_gt_one
    have hsum := Complex.hasSum_taylorSeries_on_ball hφ_diff h1_mem
    have hsum' : HasSum (fun m : ℕ ↦ homogTaylorPoly f m z) (φ 1) := by
      refine hsum.congr_fun fun m ↦ ?_
      have hterm : ((m.factorial : ℂ)⁻¹) • ((1 - 0 : ℂ) ^ m • iteratedDeriv m φ 0) =
          ((m.factorial : ℂ)⁻¹) * iteratedDeriv m φ 0 := by
        simp [smul_eq_mul]
      rw [hterm, homogTaylorPoly_def,
        iteratedDeriv_slice_eq_iteratedFDeriv_of_contDiffAt (hcd0.of_le le_top) z]
    simpa [φ] using hsum'

/-- **One-variable Cauchy slice bound for homogeneous Taylor polynomials.** If `f : E → ℂ` on a
finite-dimensional complex normed space is complex differentiable on `Metric.ball 0 r` and
satisfies `‖f (ζ • u)‖ ≤ M` for all `ζ ∈ Metric.closedBall 0 ρ` (`0 < ρ < r` when `‖u‖ = 1`, or
more generally whenever `ζ • u ∈ Metric.ball 0 r` for all `ζ ∈ Metric.closedBall 0 ρ`), then
`‖homogTaylorPoly f m u‖ ≤ M / ρ ^ m` for every `m : ℕ`. -/
theorem norm_homogTaylorPoly_le_of_line_bound [FiniteDimensional ℂ E] {f : E → ℂ} {r : ℝ}
    (hf : DifferentiableOn ℂ f (Metric.ball (0 : E) r)) {u : E} {ρ M : ℝ} (hρ : 0 < ρ)
    (hmaps : MapsTo (fun ζ : ℂ ↦ ζ • u) (Metric.closedBall (0 : ℂ) ρ) (Metric.ball (0 : E) r))
    (hbdd : ∀ ζ ∈ Metric.closedBall (0 : ℂ) ρ, ‖f (ζ • u)‖ ≤ M) (m : ℕ) :
    ‖homogTaylorPoly f m u‖ ≤ M / ρ ^ m := by
  have h0_mem : (0 : E) ∈ Metric.ball (0 : E) r := by
    simpa using hmaps (Metric.mem_closedBall_self hρ.le)
  have hcd0 : ContDiffAt ℂ ω f 0 :=
    (hf.contDiffOn_of_finiteDimensional Metric.isOpen_ball).contDiffAt
      (Metric.isOpen_ball.mem_nhds h0_mem)
  let φ : ℂ → ℂ := fun ζ ↦ f (ζ • u)
  have hφ_diff : DifferentiableOn ℂ φ (Metric.closedBall (0 : ℂ) ρ) :=
    hf.comp (differentiable_id.smul_const u).differentiableOn hmaps
  have hder := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le m hρ
    (hφ_diff.mono closure_ball_subset_closedBall).diffContOnCl
    fun ζ hζ ↦ hbdd ζ (Metric.sphere_subset_closedBall hζ)
  have hid := iteratedDeriv_slice_eq_iteratedFDeriv_of_contDiffAt (m := m) (hcd0.of_le le_top) u
  have hfac_pos : (0 : ℝ) < m.factorial := Nat.cast_pos.mpr (Nat.factorial_pos m)
  rw [homogTaylorPoly_def, ← hid, norm_mul, norm_inv, Complex.norm_natCast]
  calc
    (m.factorial : ℝ)⁻¹ * ‖iteratedDeriv m φ 0‖
        ≤ (m.factorial : ℝ)⁻¹ * ((m.factorial : ℝ) * M / ρ ^ m) :=
      mul_le_mul_of_nonneg_left hder (inv_nonneg.mpr hfac_pos.le)
    _ = M / ρ ^ m := by field_simp [hfac_pos.ne', hρ.ne']

end HomogTaylorPoly

section BaireConeLocalBounds

private lemma isClosed_sphere_inter_preimage_norm_smul {n : ℕ} {r : ℝ} (hr : 0 < r)
    {f : EuclideanSpace ℂ (Fin n) → ℂ}
    (hf : DifferentiableOn ℂ f (Metric.ball (0 : EuclideanSpace ℂ (Fin n)) r))
    {ζ : ℂ} (hζ : ‖ζ‖ ≤ r / 2) {s : Set ℝ} (hs : IsClosed s) :
    IsClosed (Metric.sphere (0 : EuclideanSpace ℂ (Fin n)) 1 ∩
      (fun u : EuclideanSpace ℂ (Fin n) ↦ ‖f (ζ • u)‖) ⁻¹' s) := by
  have hmaps : MapsTo (fun u : EuclideanSpace ℂ (Fin n) ↦ ζ • u)
      (Metric.sphere (0 : EuclideanSpace ℂ (Fin n)) 1) (Metric.ball 0 r) := fun u hu ↦ by
    have hu1 : ‖u‖ = 1 := by simpa using hu
    rw [mem_ball_zero_iff, norm_smul, hu1, mul_one]; linarith
  have hcont : ContinuousOn (fun u : EuclideanSpace ℂ (Fin n) ↦ ‖f (ζ • u)‖)
      (Metric.sphere (0 : EuclideanSpace ℂ (Fin n)) 1) :=
    (hf.continuousOn.comp (continuous_const_smul ζ).continuousOn hmaps).norm
  exact hcont.preimage_isClosed_of_isClosed Metric.isClosed_sphere hs

private lemma norm_homogTaylorPoly_le_of_sphere_bound {n : ℕ} {f : EuclideanSpace ℂ (Fin n) → ℂ}
    {K q : ℝ} {m : ℕ} (hm : 1 ≤ m) (hK : 0 ≤ K) (hq : 0 ≤ q)
    (hsphere : ∀ v ∈ Metric.sphere (0 : EuclideanSpace ℂ (Fin n)) 1,
      ‖homogTaylorPoly f m v‖ ≤ K * q ^ m)
    {z : EuclideanSpace ℂ (Fin n)} {t : ℝ} (hzt : ‖z‖ * q ≤ t) :
    ‖homogTaylorPoly f m z‖ ≤ K * t ^ m := by
  by_cases hz0 : z = 0
  · obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
    rw [hz0, homogTaylorPoly_succ_zero, norm_zero]
    have ht : 0 ≤ t := (mul_nonneg (norm_nonneg _) hq).trans hzt
    positivity
  · have hz_pos : 0 < ‖z‖ := norm_pos_iff.mpr hz0
    let v : EuclideanSpace ℂ (Fin n) := ((‖z‖ : ℝ) : ℂ)⁻¹ • z
    have hv : v ∈ Metric.sphere (0 : EuclideanSpace ℂ (Fin n)) 1 := by
      rw [Metric.mem_sphere, dist_zero_right, norm_smul, norm_inv, Complex.norm_real,
        Real.norm_of_nonneg hz_pos.le, inv_mul_cancel₀ hz_pos.ne']
    have hzeq : z = ((‖z‖ : ℝ) : ℂ) • v := by simp [v, smul_smul, hz_pos.ne']
    have hpoly : homogTaylorPoly f m z = ((‖z‖ : ℝ) : ℂ) ^ m * homogTaylorPoly f m v := by
      conv_lhs => rw [hzeq]
      exact homogTaylorPoly_smul f m ((‖z‖ : ℝ) : ℂ) v
    calc
      ‖homogTaylorPoly f m z‖ = ‖z‖ ^ m * ‖homogTaylorPoly f m v‖ := by
        rw [hpoly, norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hz_pos.le]
      _ ≤ ‖z‖ ^ m * (K * q ^ m) := by gcongr; exact hsphere v hv
      _ = K * (‖z‖ * q) ^ m := by rw [mul_pow]; ring
      _ ≤ K * t ^ m := by gcongr

private lemma mapsTo_smul_closedBall_of_le_half {n : ℕ} {r ρ : ℝ} (hr : 0 < r) (hρ : ρ ≤ r / 2)
    {u : EuclideanSpace ℂ (Fin n)} (hu : u ∈ Metric.sphere (0 : EuclideanSpace ℂ (Fin n)) 1) :
    MapsTo (fun ζ : ℂ ↦ ζ • u) (Metric.closedBall (0 : ℂ) ρ)
      (Metric.ball (0 : EuclideanSpace ℂ (Fin n)) r) := fun ζ hζ ↦ by
  have hu1 : ‖u‖ = 1 := by simpa using hu
  have hζ' : ‖ζ‖ ≤ ρ := by simpa using hζ
  rw [mem_ball_zero_iff, norm_smul, hu1, mul_one]; linarith

/-- **Baire-cone local ball boundedness.** Let `1 ≤ n`, `r > 0`, and let
`g : ℕ → EuclideanSpace ℂ (Fin n) → ℂ` be holomorphic on `Metric.ball 0 r` with `‖g k 0‖ ≤ B`
uniformly in `k`. Suppose every unit direction `u ∈ Metric.sphere 0 1` admits `N ≥ 1` such that
`‖g k (ζ • u)‖ ≤ N` for all `k : ℕ` and all `ζ ∈ Metric.closedBall 0 (min (r / 2) (N : ℝ)⁻¹)`.
Then there exist `δ > 0` (`δ ≤ r`) and `M : ℝ` such that `‖g k z‖ ≤ M` for all `k : ℕ` and all
`z ∈ Metric.ball 0 δ`. -/
theorem exists_ball_norm_le_of_sphere_cone_bound {n : ℕ} (hn : 1 ≤ n) {r B : ℝ} (hr : 0 < r)
    {g : ℕ → EuclideanSpace ℂ (Fin n) → ℂ}
    (hg : ∀ k, DifferentiableOn ℂ (g k) (Metric.ball (0 : EuclideanSpace ℂ (Fin n)) r))
    (h0 : ∀ k, ‖g k 0‖ ≤ B)
    (hcone : ∀ u ∈ Metric.sphere (0 : EuclideanSpace ℂ (Fin n)) 1,
      ∃ N : ℕ, 1 ≤ N ∧ ∀ k : ℕ, ∀ ζ ∈ Metric.closedBall (0 : ℂ) (min (r / 2) (N : ℝ)⁻¹),
        ‖g k (ζ • u)‖ ≤ N) :
    ∃ δ > 0, δ ≤ r ∧ ∃ M : ℝ, ∀ k : ℕ, ∀ z ∈ Metric.ball (0 : EuclideanSpace ℂ (Fin n)) δ,
      ‖g k z‖ ≤ M := by
  let rad : ℕ → ℝ := fun N ↦ min (r / 2) ((N + 1 : ℕ) : ℝ)⁻¹
  have hrad_pos (N : ℕ) : 0 < rad N := lt_min (half_pos hr) (by positivity)
  let S : ℕ → Set (EuclideanSpace ℂ (Fin n)) := fun N ↦
    {u | u ∈ Metric.sphere (0 : EuclideanSpace ℂ (Fin n)) 1 ∧
      ∀ k : ℕ, ∀ ζ ∈ Metric.closedBall (0 : ℂ) (rad N), ‖g k (ζ • u)‖ ≤ (N + 1 : ℕ)}
  have hS_closed : ∀ N, IsClosed (S N) := by
    intro N
    have heq : S N = Metric.sphere (0 : EuclideanSpace ℂ (Fin n)) 1 ∩
        ⋂ k : ℕ, ⋂ ζ : ℂ, ⋂ (_ : ζ ∈ Metric.closedBall (0 : ℂ) (rad N)),
          (Metric.sphere (0 : EuclideanSpace ℂ (Fin n)) 1 ∩
            (fun u : EuclideanSpace ℂ (Fin n) ↦ ‖g k (ζ • u)‖) ⁻¹' Set.Iic ((N + 1 : ℕ) : ℝ)) := by
      ext u; simp only [S, mem_ofPred_eq, mem_inter_iff, mem_iInter, mem_preimage, mem_Iic]
      exact ⟨fun ⟨hu, h⟩ ↦ ⟨hu, fun k ζ hζ ↦ ⟨hu, h k ζ hζ⟩⟩,
        fun ⟨hu, h⟩ ↦ ⟨hu, fun k ζ hζ ↦ (h k ζ hζ).2⟩⟩
    rw [heq]
    refine Metric.isClosed_sphere.inter (isClosed_iInter fun k ↦ isClosed_iInter fun ζ ↦
      isClosed_iInter fun hζ ↦ isClosed_sphere_inter_preimage_norm_smul hr (hg k)
        ((by simpa using hζ : ‖ζ‖ ≤ rad N).trans (min_le_left _ _)) isClosed_Iic)
  have hS_cover : Metric.sphere (0 : EuclideanSpace ℂ (Fin n)) 1 ⊆ ⋃ N, S N := fun u hu ↦ by
    obtain ⟨N, hN1, hNbdd⟩ := hcone u hu
    refine Set.mem_iUnion.mpr ⟨N - 1, hu, fun k ζ hζ ↦ ?_⟩
    have hN_eq : N - 1 + 1 = N := Nat.sub_add_cancel hN1
    simpa only [hN_eq] using hNbdd k ζ (by simpa only [rad, hN_eq] using hζ)
  obtain ⟨N₀, u₀, η, hu₀, hη, hsub⟩ :=
    exists_sphere_ball_subset_of_iUnion_eq_univ hn hS_closed hS_cover
  obtain ⟨C, hC_pos, hC⟩ := norm_le_of_homogeneous_of_norm_le_sphere_ball hu₀ hη
  let ρ₀ : ℝ := rad N₀
  have hρ₀_pos : 0 < ρ₀ := hrad_pos N₀
  let K₀ : ℝ := ((N₀ + 1 : ℕ) : ℝ)
  have hterm_sphere : ∀ (k m : ℕ), 1 ≤ m →
      ∀ v ∈ Metric.sphere (0 : EuclideanSpace ℂ (Fin n)) 1,
        ‖homogTaylorPoly (g k) m v‖ ≤ K₀ * (C / ρ₀) ^ m := by
    intro k m hm v hv
    have hloc : ∀ u ∈ Metric.sphere (0 : EuclideanSpace ℂ (Fin n)) 1 ∩ Metric.ball u₀ η,
        ‖homogTaylorPoly (g k) m u‖ ≤ K₀ / ρ₀ ^ m := fun u hu ↦
      norm_homogTaylorPoly_le_of_line_bound (hg k) hρ₀_pos
        (mapsTo_smul_closedBall_of_le_half hr (min_le_left _ _) hu.1)
        (fun ζ hζ ↦ (hsub hu).2 k ζ hζ) m
    have hres := hC m hm (K₀ / ρ₀ ^ m) (by positivity) (homogTaylorPoly (g k) m)
      (differentiable_homogTaylorPoly (g k) m) (fun c z ↦ homogTaylorPoly_smul (g k) m c z)
      hloc v hv
    calc ‖homogTaylorPoly (g k) m v‖ ≤ (K₀ / ρ₀ ^ m) * C ^ m := hres
      _ = K₀ * (C / ρ₀) ^ m := by rw [div_pow]; ring
  let δ : ℝ := min r (ρ₀ / (2 * C))
  have hδ_pos : 0 < δ := lt_min hr (by positivity)
  have hδ_le_r : δ ≤ r := min_le_left _ _
  have hδ_le_half : δ * (C / ρ₀) ≤ 1 / 2 := by
    calc δ * (C / ρ₀) ≤ (ρ₀ / (2 * C)) * (C / ρ₀) := by gcongr; exact min_le_right _ _
      _ = 1 / 2 := by field_simp [hρ₀_pos.ne', hC_pos.ne']
  refine ⟨δ, hδ_pos, hδ_le_r, max B 0 + K₀, fun k z hz ↦ ?_⟩
  have hsum := hasSum_homogTaylorPoly_of_ball (hg k) (Metric.ball_subset_ball hδ_le_r hz)
  have hz_norm : ‖z‖ < δ := by simpa using hz
  let b : ℕ → ℝ := fun m ↦ if m = 0 then max B 0 else K₀ * (1 / 2 : ℝ) ^ m
  have hterm_le : ∀ m : ℕ, ‖homogTaylorPoly (g k) m z‖ ≤ b m := fun m ↦ by
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · simpa [b] using (h0 k).trans (le_max_left B 0)
    · rw [show b m = K₀ * (1 / 2 : ℝ) ^ m by simp [b, hm.ne']]
      exact norm_homogTaylorPoly_le_of_sphere_bound hm (by positivity) (by positivity)
        (hterm_sphere k m hm) ((mul_le_mul_of_nonneg_right hz_norm.le (by positivity)).trans
          hδ_le_half)
  have hb_hasSum : HasSum b (max B 0 + K₀) := by
    have h1 : HasSum (fun m : ℕ ↦ (1 / 2 : ℝ) ^ m) 2 := by
      simpa [one_div] using hasSum_geometric_two
    have hshift : HasSum (fun m : ℕ ↦ b (m + 1)) (max B 0 + K₀ - ∑ i ∈ Finset.range 1, b i) := by
      have hsub_val : max B 0 + K₀ - ∑ i ∈ Finset.range 1, b i = K₀ := by simp [b]
      rw [hsub_val]
      have hscaled := h1.mul_left (K₀ * (1 / 2 : ℝ))
      have hsum_val : K₀ * (1 / 2 : ℝ) * 2 = K₀ := by ring
      rw [hsum_val] at hscaled
      refine hscaled.congr_fun fun m ↦ ?_
      simp only [b, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, pow_succ']
      ring
    exact (hasSum_nat_add_iff' (f := b) 1).mp hshift
  exact hsum.norm_le_of_bounded hb_hasSum hterm_le

/-- **Baire-cone local ball lower bound / zero-free inverse estimate.** Let `1 ≤ n`, `r > 0`, and
let `g : ℕ → EuclideanSpace ℂ (Fin n) → ℂ` be holomorphic on `Metric.ball 0 r` with `1 ≤ ‖g k 0‖`
for all `k`. Suppose every unit direction `u ∈ Metric.sphere 0 1` admits `N ≥ 1` such that
`1 ≤ ‖g k (ζ • u)‖` for all `k ≥ N` and all `ζ ∈ Metric.closedBall 0 (min (r / 2) (N : ℝ)⁻¹)`.
Then there exist `k₀ : ℕ` and `δ > 0` (`δ ≤ r`) such that for all `k ≥ k₀` and all
`z ∈ Metric.ball 0 δ`, `g k z ≠ 0` and `‖(g k z)⁻¹‖ ≤ 2`. -/
theorem exists_ball_ne_zero_inv_norm_le_of_sphere_cone_lower_bound {n : ℕ} (hn : 1 ≤ n)
    {r : ℝ} (hr : 0 < r) {g : ℕ → EuclideanSpace ℂ (Fin n) → ℂ}
    (hg : ∀ k, DifferentiableOn ℂ (g k) (Metric.ball (0 : EuclideanSpace ℂ (Fin n)) r))
    (h0 : ∀ k, 1 ≤ ‖g k 0‖)
    (hcone : ∀ u ∈ Metric.sphere (0 : EuclideanSpace ℂ (Fin n)) 1,
      ∃ N : ℕ, 1 ≤ N ∧ ∀ k ≥ N, ∀ ζ ∈ Metric.closedBall (0 : ℂ) (min (r / 2) (N : ℝ)⁻¹),
        1 ≤ ‖g k (ζ • u)‖) :
    ∃ (k₀ : ℕ) (δ : ℝ), 0 < δ ∧ δ ≤ r ∧
      ∀ k ≥ k₀, ∀ z ∈ Metric.ball (0 : EuclideanSpace ℂ (Fin n)) δ,
        g k z ≠ 0 ∧ ‖(g k z)⁻¹‖ ≤ 2 := by
  let rad : ℕ → ℝ := fun N ↦ min (r / 2) ((N + 1 : ℕ) : ℝ)⁻¹
  have hrad_pos (N : ℕ) : 0 < rad N := lt_min (half_pos hr) (by positivity)
  let S : ℕ → Set (EuclideanSpace ℂ (Fin n)) := fun N ↦
    {u | u ∈ Metric.sphere (0 : EuclideanSpace ℂ (Fin n)) 1 ∧
      ∀ k ≥ N + 1, ∀ ζ ∈ Metric.closedBall (0 : ℂ) (rad N), 1 ≤ ‖g k (ζ • u)‖}
  have hS_closed : ∀ N, IsClosed (S N) := by
    intro N
    have heq : S N = Metric.sphere (0 : EuclideanSpace ℂ (Fin n)) 1 ∩
        ⋂ k : ℕ, ⋂ (_ : N + 1 ≤ k), ⋂ ζ : ℂ, ⋂ (_ : ζ ∈ Metric.closedBall (0 : ℂ) (rad N)),
          (Metric.sphere (0 : EuclideanSpace ℂ (Fin n)) 1 ∩
            (fun u : EuclideanSpace ℂ (Fin n) ↦ ‖g k (ζ • u)‖) ⁻¹' Set.Ici (1 : ℝ)) := by
      ext u; simp only [S, mem_ofPred_eq, mem_inter_iff, mem_iInter, mem_preimage, mem_Ici]
      exact ⟨fun ⟨hu, h⟩ ↦ ⟨hu, fun k hk ζ hζ ↦ ⟨hu, h k hk ζ hζ⟩⟩,
        fun ⟨hu, h⟩ ↦ ⟨hu, fun k hk ζ hζ ↦ (h k hk ζ hζ).2⟩⟩
    rw [heq]
    refine Metric.isClosed_sphere.inter (isClosed_iInter fun k ↦ isClosed_iInter fun _ ↦
      isClosed_iInter fun ζ ↦ isClosed_iInter fun hζ ↦ isClosed_sphere_inter_preimage_norm_smul hr
        (hg k) ((by simpa using hζ : ‖ζ‖ ≤ rad N).trans (min_le_left _ _)) isClosed_Ici)
  have hS_cover : Metric.sphere (0 : EuclideanSpace ℂ (Fin n)) 1 ⊆ ⋃ N, S N := fun u hu ↦ by
    obtain ⟨N, hN1, hNlb⟩ := hcone u hu
    refine Set.mem_iUnion.mpr ⟨N - 1, hu, fun k hk ζ hζ ↦ ?_⟩
    have hN_eq : N - 1 + 1 = N := Nat.sub_add_cancel hN1
    rw [hN_eq] at hk
    exact hNlb k hk ζ (by simpa only [rad, hN_eq] using hζ)
  obtain ⟨N₀, u₀, η, hu₀, hη, hsub⟩ :=
    exists_sphere_ball_subset_of_iUnion_eq_univ hn hS_closed hS_cover
  obtain ⟨C, hC_pos, hC⟩ := norm_le_of_homogeneous_of_norm_le_sphere_ball hu₀ hη
  let k₀ : ℕ := N₀ + 1
  let ρ₀ : ℝ := rad N₀
  have hρ₀_pos : 0 < ρ₀ := hrad_pos N₀
  have hinv_diff : ∀ k ≥ k₀, ∃ rₖ > 0, rₖ ≤ r ∧
      (∀ z ∈ Metric.ball (0 : EuclideanSpace ℂ (Fin n)) rₖ, g k z ≠ 0) ∧
      DifferentiableOn ℂ (fun z ↦ (g k z)⁻¹) (Metric.ball (0 : EuclideanSpace ℂ (Fin n)) rₖ) := by
    intro k _
    have hg0_ne : g k 0 ≠ 0 := norm_pos_iff.mp (lt_of_lt_of_le zero_lt_one (h0 k))
    have hcont0 : ContinuousAt (g k) 0 :=
      (hg k).continuousOn.continuousAt (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hr))
    obtain ⟨r₁, hr₁, hr₁_ne⟩ := Metric.eventually_nhds_iff.mp (hcont0.eventually_ne hg0_ne)
    refine ⟨min r r₁, lt_min hr hr₁, min_le_left _ _,
      fun z hz ↦ hr₁_ne (lt_of_lt_of_le (Metric.mem_ball.mp hz) (min_le_right _ _)),
      fun z hz ↦ ((hg k).mono (Metric.ball_subset_ball (min_le_left _ _)) z hz).inv
        (hr₁_ne (lt_of_lt_of_le (Metric.mem_ball.mp hz) (min_le_right _ _)))⟩
  have hinv_poly_sphere : ∀ k ≥ k₀, ∀ m ≥ 1,
      ∀ v ∈ Metric.sphere (0 : EuclideanSpace ℂ (Fin n)) 1,
        ‖homogTaylorPoly (fun z ↦ (g k z)⁻¹) m v‖ ≤ 1 * (C / ρ₀) ^ m := by
    intro k hk m hm v hv
    obtain ⟨rₖ, hrₖ_pos, _, _, hrₖ_diff⟩ := hinv_diff k hk
    have hcd0 : ContDiffAt ℂ ω (fun z ↦ (g k z)⁻¹) 0 :=
      (hrₖ_diff.contDiffOn_of_finiteDimensional Metric.isOpen_ball).contDiffAt
        (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hrₖ_pos))
    have hloc : ∀ u ∈ Metric.sphere (0 : EuclideanSpace ℂ (Fin n)) 1 ∩ Metric.ball u₀ η,
        ‖homogTaylorPoly (fun z ↦ (g k z)⁻¹) m u‖ ≤ 1 / ρ₀ ^ m := by
      intro u hu
      have hmaps := mapsTo_smul_closedBall_of_le_half hr (ρ := ρ₀) (min_le_left _ _) hu.1
      let φ : ℂ → ℂ := fun ζ ↦ (g k (ζ • u))⁻¹
      have hφ_diff : DifferentiableOn ℂ φ (Metric.closedBall (0 : ℂ) ρ₀) := fun ζ hζ ↦
        ((hg k).comp (differentiable_id.smul_const u).differentiableOn hmaps ζ hζ).inv
          (norm_pos_iff.mp (lt_of_lt_of_le zero_lt_one ((hsub hu).2 k hk ζ hζ)))
      have hder := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le m hρ₀_pos
        (hφ_diff.mono closure_ball_subset_closedBall).diffContOnCl fun ζ hζ ↦ by
          rw [norm_inv]
          exact inv_le_one_of_one_le₀ ((hsub hu).2 k hk ζ (Metric.sphere_subset_closedBall hζ))
      have hid := iteratedDeriv_slice_eq_iteratedFDeriv_of_contDiffAt (m := m) (hcd0.of_le le_top) u
      have hfac_pos : (0 : ℝ) < m.factorial := Nat.cast_pos.mpr (Nat.factorial_pos m)
      rw [homogTaylorPoly_def, ← hid, norm_mul, norm_inv, Complex.norm_natCast]
      calc (m.factorial : ℝ)⁻¹ * ‖iteratedDeriv m φ 0‖
            ≤ (m.factorial : ℝ)⁻¹ * ((m.factorial : ℝ) * 1 / ρ₀ ^ m) :=
          mul_le_mul_of_nonneg_left hder (inv_nonneg.mpr hfac_pos.le)
        _ = 1 / ρ₀ ^ m := by field_simp [hfac_pos.ne', hρ₀_pos.ne']
    have hres := hC m hm (1 / ρ₀ ^ m) (by positivity)
      (homogTaylorPoly (fun z ↦ (g k z)⁻¹) m) (differentiable_homogTaylorPoly _ m)
      (fun c z ↦ homogTaylorPoly_smul _ m c z) hloc v hv
    calc ‖homogTaylorPoly (fun z ↦ (g k z)⁻¹) m v‖ ≤ (1 / ρ₀ ^ m) * C ^ m := hres
      _ = 1 * (C / ρ₀) ^ m := by rw [div_pow]; ring
  let δ : ℝ := min r (ρ₀ / (2 * C))
  have hδ_pos : 0 < δ := lt_min hr (by positivity)
  have hδ_le_r : δ ≤ r := min_le_left _ _
  have hδ_le_half : δ * (C / ρ₀) ≤ 1 / 2 := by
    calc δ * (C / ρ₀) ≤ (ρ₀ / (2 * C)) * (C / ρ₀) := by gcongr; exact min_le_right _ _
      _ = 1 / 2 := by field_simp [hρ₀_pos.ne', hC_pos.ne']
  refine ⟨k₀, δ, hδ_pos, hδ_le_r, fun k hk z hz ↦ ?_⟩
  obtain ⟨rₖ, hrₖ_pos, _, hrₖ_ne, hrₖ_diff⟩ := hinv_diff k hk
  have hz_norm : ‖z‖ < δ := by simpa using hz
  let p_term : ℕ → ℂ := fun m ↦ homogTaylorPoly (fun w ↦ (g k w)⁻¹) m z
  let H : ℂ → ℂ := fun ζ ↦ ∑' m : ℕ, ζ ^ m * p_term m
  have hp_bound : ∀ m : ℕ, ‖p_term m‖ ≤ (1 / 2 : ℝ) ^ m := fun m ↦ by
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · simpa [p_term] using inv_le_one_of_one_le₀ (h0 k)
    · simpa using norm_homogTaylorPoly_le_of_sphere_bound hm zero_le_one (by positivity)
        (hinv_poly_sphere k hk m hm)
        ((mul_le_mul_of_nonneg_right hz_norm.le (by positivity)).trans hδ_le_half)
  let q_series : FormalMultilinearSeries ℂ ℂ ℂ := FormalMultilinearSeries.ofScalars ℂ p_term
  have hrad_ge : ((2 : ℝ≥0) : ℝ≥0∞) ≤ q_series.radius := by
    refine q_series.le_radius_of_bound 1 fun m ↦ ?_
    rw [FormalMultilinearSeries.ofScalars_norm, show ((2 : ℝ≥0) : ℝ) = 2 by norm_num]
    calc ‖p_term m‖ * (2 : ℝ) ^ m ≤ (1 / 2 : ℝ) ^ m * 2 ^ m := by gcongr; exact hp_bound m
      _ = 1 := by rw [← mul_pow]; norm_num
  have hR_open : ∃ R > (1 : ℝ), R ≤ 2 ∧ MapsTo (fun ζ : ℂ ↦ ζ • z) (Metric.ball (0 : ℂ) R)
      (Metric.ball (0 : EuclideanSpace ℂ (Fin n)) r) := by
    by_cases hz0 : z = 0
    · exact ⟨3 / 2, by norm_num, by norm_num, fun ζ _ ↦ by simp [hz0, hr]⟩
    · have hz_pos : 0 < ‖z‖ := norm_pos_iff.mpr hz0
      refine ⟨min 2 (r / ‖z‖), lt_min (by norm_num) ((one_lt_div hz_pos).mpr
        (hz_norm.trans_le hδ_le_r)), min_le_left _ _, fun ζ hζ ↦ ?_⟩
      rw [mem_ball_zero_iff] at hζ ⊢
      rw [norm_smul]
      exact (lt_div_iff₀ hz_pos).mp (hζ.trans_le (min_le_right _ _))
  obtain ⟨R, hR_gt1, hR_le2, hmaps_R⟩ := hR_open
  have hH_analytic : AnalyticOnNhd ℂ H (Metric.ball (0 : ℂ) R) := by
    have hH_eq : H = q_series.sum := by
      ext ζ
      change ∑' m : ℕ, ζ ^ m * p_term m = FormalMultilinearSeries.ofScalarsSum p_term ζ
      rw [FormalMultilinearSeries.ofScalars_sum_eq]
      exact tsum_congr fun m ↦ by simp [smul_eq_mul, mul_comm]
    rw [hH_eq]
    have hpos : 0 < q_series.radius := lt_of_lt_of_le (by norm_num) hrad_ge
    refine (q_series.hasFPowerSeriesOnBall hpos).analyticOnNhd.mono fun ζ hζ ↦ ?_
    rw [mem_eball_zero_iff]
    exact (eNorm_lt_coe.mpr (by exact_mod_cast (mem_ball_zero_iff.mp hζ).trans_le hR_le2)).trans_le
      hrad_ge
  have hprod_analytic : AnalyticOnNhd ℂ (fun ζ : ℂ ↦ g k (ζ • z) * H ζ) (Metric.ball (0 : ℂ) R) :=
    (((hg k).comp (differentiable_id.smul_const z).differentiableOn hmaps_R).analyticOnNhd
      Metric.isOpen_ball).mul hH_analytic
  have hprod_ev : (fun ζ : ℂ ↦ g k (ζ • z) * H ζ) =ᶠ[𝓝 (0 : ℂ)] fun _ ↦ (1 : ℂ) := by
    have h0_nhds : Metric.ball (0 : EuclideanSpace ℂ (Fin n)) rₖ ∈ 𝓝 ((0 : ℂ) • z) := by
      rw [zero_smul]; exact Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hrₖ_pos)
    have hcont_line : ContinuousAt (fun ζ : ℂ ↦ ζ • z) 0 :=
      (continuous_id.smul continuous_const).continuousAt
    have hnhds_ball := hcont_line.preimage_mem_nhds h0_nhds
    filter_upwards [hnhds_ball] with ζ hζ_ball
    have hsum_inv := hasSum_homogTaylorPoly_of_ball hrₖ_diff hζ_ball
    have hH_val : H ζ = (g k (ζ • z))⁻¹ := by
      have hcongr : (fun m : ℕ ↦ ζ ^ m * p_term m) =
          fun m : ℕ ↦ homogTaylorPoly (fun w ↦ (g k w)⁻¹) m (ζ • z) :=
        funext fun m ↦ (homogTaylorPoly_smul (fun w ↦ (g k w)⁻¹) m ζ z).symm
      dsimp only [H]; rw [hcongr, hsum_inv.tsum_eq]
    rw [hH_val, mul_inv_cancel₀ (hrₖ_ne (ζ • z) hζ_ball)]
  have h1_mem : (1 : ℂ) ∈ Metric.ball (0 : ℂ) R := by
    simpa [mem_ball_zero_iff] using hR_gt1
  have hprod_one : g k z * H 1 = 1 := by
    have heq := hprod_analytic.eqOn_of_preconnected_of_eventuallyEq analyticOnNhd_const
      (convex_ball (0 : ℂ) R).isPreconnected (Metric.mem_ball_self (by linarith)) hprod_ev h1_mem
    simpa using heq
  have hgk_ne : g k z ≠ 0 := left_ne_zero_of_mul_eq_one hprod_one
  have hinv_eq : (g k z)⁻¹ = H 1 := by
    have hmul := congrArg (fun w : ℂ ↦ (g k z)⁻¹ * w) hprod_one
    simpa [← mul_assoc, inv_mul_cancel₀ hgk_ne] using hmul.symm
  refine ⟨hgk_ne, ?_⟩
  rw [hinv_eq]
  have hgeom2 : HasSum (fun m : ℕ ↦ (1 / 2 : ℝ) ^ m) 2 := by
    simpa [one_div] using hasSum_geometric_two
  have hH1_hasSum : HasSum (fun m : ℕ ↦ (1 : ℂ) ^ m * p_term m) (H 1) :=
    (Summable.of_norm_bounded hgeom2.summable fun m ↦ by simpa using hp_bound m).hasSum
  exact hH1_hasSum.norm_le_of_bounded hgeom2 fun m ↦ by simpa using hp_bound m

end BaireConeLocalBounds

end Papers.arxiv_2601_20603
