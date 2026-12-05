module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Boris Shapiro, "Frenet turns",
   arXiv:2606.10606, https://arxiv.org/abs/2606.10606v1. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Order.Lattice.Nat
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.ContDiff.WithLp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.GroupTheory.Perm.Sign
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

/-!
# Frenet Turns: Literal `C^n` Perturbations

This module formalizes the literal `C^n` curve perturbation results in Sections 1 and 2 of Boris
Shapiro's *Frenet Turns* (`arXiv:2606.10606`), proving under standard Lean axioms that the
once-covered plane circle admits arbitrarily `C^n`-small closed nondegenerate perturbations in
dimension `n = 2` and in every dimension `n ≥ 4` (so `k(2) = 1` and `k(n) = 1` for `n ≥ 4`; for
`n = 3`, Section 2 recalls the classical Fenchel--Milnor value `k(3) = 2` from the literature).

## Main declarations

* `Papers.arxiv_2606_10606.wronskian`, `Papers.arxiv_2606_10606.IsPeriodicCurve`,
  `Papers.arxiv_2606_10606.IsNondegenerateCurve`, `Papers.arxiv_2606_10606.coveredCircle`,
  `Papers.arxiv_2606_10606.AdmitsSmallCnNondegenPerturb`,
  `Papers.arxiv_2606_10606.minPerturbTurns`: Wronskian nondegeneracy, `2π`-periodicity, covered
  plane circles `c_m(t) = (sin(mt), cos(mt), 0, ..., 0)`, and the minimal turn number `k(n)`.
* `Papers.arxiv_2606_10606.ZeroFirstHarmonic`,
  `Papers.arxiv_2606_10606.exists_auxiliary_curve`: inductive existence of smooth `2π`-periodic
  nondegenerate curves `A : ℝ → ℝ^q` with vanishing first Fourier harmonic in every dimension
  `q ≥ 2`.
* `Papers.arxiv_2606_10606.liftODEPrimitive`, `Papers.arxiv_2606_10606.liftedCurve`,
  `Papers.arxiv_2606_10606.wronskian_liftedCurve`, `Papers.arxiv_2606_10606.prop_Cn_lift`:
  explicit `2π`-periodic solution to `(D² + 1) Y = A`, Wronskian reduction identity
  `W_{γ_σ}(t) = -σ^q W_A(t)`, and `C^n`-small nondegenerate perturbations in every dimension
  `n ≥ 4`.
* `Papers.arxiv_2606_10606.thm_Cn_main_two`,
  `Papers.arxiv_2606_10606.thm_Cn_main_ge_four`: proof that `k(2) = 1` and `k(n) = 1` for all
  `n ≥ 4`.

## Source correspondence

* `NumberOfTurnsFF_Checked.tex`:
  - Section 1: `wronskian`, `IsPeriodicCurve`, `IsNondegenerateCurve`,
    `coveredCircle`, `AdmitsSmallCnNondegenPerturb`, `minPerturbTurns`.
  - Section 1: `thm_Cn_main_two` (`n = 2`) and `thm_Cn_main_ge_four`
    (`n ≥ 4`).
  - Section 2: `ZeroFirstHarmonic`, `exists_auxiliary_curve`.
  - Section 2: `liftODEPrimitive`, `liftedCurve`, `wronskian_liftedCurve`,
    `prop_Cn_lift`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2606_10606

open Real Matrix
open scoped ContDiff

/-! ### Section 1: Wronskian, Periodicity, Nondegeneracy, and Covered Circles -/

/-- The Wronskian determinant `det(γ'(t), γ''(t), ..., γ^(n)(t))` of a curve `γ : ℝ → ℝⁿ`. -/
noncomputable def wronskian (n : ℕ) (γ : ℝ → EuclideanSpace ℝ (Fin n)) (t : ℝ) : ℝ :=
  Matrix.det (Matrix.of fun i j : Fin n ↦ iteratedDeriv (j.val + 1) γ t i)

theorem wronskian_def (n : ℕ) (γ : ℝ → EuclideanSpace ℝ (Fin n)) (t : ℝ) :
    wronskian n γ t =
      Matrix.det (Matrix.of fun i j : Fin n ↦ iteratedDeriv (j.val + 1) γ t i) := rfl

@[simp, grind =]
theorem wronskian_apply (n : ℕ) (γ : ℝ → EuclideanSpace ℝ (Fin n)) (t : ℝ) :
    wronskian n γ t =
      Matrix.det (Matrix.of fun i j : Fin n ↦ iteratedDeriv (j.val + 1) γ t i) := rfl

/-- A curve `γ : ℝ → ℝⁿ` is closed (`2π`-periodic) if `γ (t + 2π) = γ t` for all `t`. -/
def IsPeriodicCurve (n : ℕ) (γ : ℝ → EuclideanSpace ℝ (Fin n)) : Prop :=
  Function.Periodic γ (2 * Real.pi)

theorem isPeriodicCurve_def (n : ℕ) (γ : ℝ → EuclideanSpace ℝ (Fin n)) :
    IsPeriodicCurve n γ ↔ Function.Periodic γ (2 * Real.pi) := Iff.rfl

@[simp, grind =]
theorem isPeriodicCurve_iff (n : ℕ) (γ : ℝ → EuclideanSpace ℝ (Fin n)) :
    IsPeriodicCurve n γ ↔ Function.Periodic γ (2 * Real.pi) := Iff.rfl

/-- A curve `γ : ℝ → ℝⁿ` is nondegenerate if it is `C^n`, `2π`-periodic, and its Wronskian
vanishes nowhere on `ℝ`. -/
def IsNondegenerateCurve (n : ℕ) (γ : ℝ → EuclideanSpace ℝ (Fin n)) : Prop :=
  ContDiff ℝ n γ ∧ IsPeriodicCurve n γ ∧ ∀ t : ℝ, wronskian n γ t ≠ 0

theorem isNondegenerateCurve_def (n : ℕ) (γ : ℝ → EuclideanSpace ℝ (Fin n)) :
    IsNondegenerateCurve n γ ↔
      ContDiff ℝ n γ ∧ IsPeriodicCurve n γ ∧ ∀ t : ℝ, wronskian n γ t ≠ 0 := Iff.rfl

@[simp, grind =]
theorem isNondegenerateCurve_iff (n : ℕ) (γ : ℝ → EuclideanSpace ℝ (Fin n)) :
    IsNondegenerateCurve n γ ↔
      ContDiff ℝ n γ ∧ IsPeriodicCurve n γ ∧ ∀ t : ℝ, wronskian n γ t ≠ 0 := Iff.rfl

/-- The `m`-times covered planar circle `t ↦ (sin(mt), cos(mt), 0, ..., 0)` in `ℝⁿ`. -/
noncomputable def coveredCircle (n m : ℕ) (t : ℝ) : EuclideanSpace ℝ (Fin n) :=
  (WithLp.equiv 2 (Fin n → ℝ)).symm fun j : Fin n ↦
    if j.val = 0 then Real.sin (m * t) else if j.val = 1 then Real.cos (m * t) else 0

theorem coveredCircle_def (n m : ℕ) (t : ℝ) :
    coveredCircle n m t =
      (WithLp.equiv 2 (Fin n → ℝ)).symm fun j : Fin n ↦
        if j.val = 0 then Real.sin (m * t) else if j.val = 1 then Real.cos (m * t) else 0 := rfl

@[simp, grind =]
theorem coveredCircle_apply (n m : ℕ) (t : ℝ) (j : Fin n) :
    coveredCircle n m t j =
      if j.val = 0 then Real.sin (m * t) else if j.val = 1 then Real.cos (m * t) else 0 := rfl

theorem coveredCircle_zero {n : ℕ} (hn : 0 < n) (m : ℕ) (t : ℝ) :
    coveredCircle n m t ⟨0, hn⟩ = Real.sin (m * t) := by simp

theorem coveredCircle_one {n : ℕ} (hn : 1 < n) (m : ℕ) (t : ℝ) :
    coveredCircle n m t ⟨1, hn⟩ = Real.cos (m * t) := by simp

theorem coveredCircle_of_two_le {n : ℕ} (m : ℕ) (t : ℝ) {j : Fin n} (hj : 2 ≤ j.val) :
    coveredCircle n m t j = 0 := by
  simp [show j.val ≠ 0 by omega, show j.val ≠ 1 by omega]

/-- Predicate asserting that `coveredCircle n m` admits arbitrarily `C^n`-small closed
nondegenerate perturbations in `ℝⁿ`. -/
def AdmitsSmallCnNondegenPerturb (n m : ℕ) : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ γ : ℝ → EuclideanSpace ℝ (Fin n),
    IsNondegenerateCurve n γ ∧
    ∀ k : ℕ, k ≤ n → ∀ t : ℝ,
      ‖iteratedDeriv k γ t - iteratedDeriv k (coveredCircle n m) t‖ < δ

theorem admitsSmallCnNondegenPerturb_def (n m : ℕ) :
    AdmitsSmallCnNondegenPerturb n m ↔
      ∀ δ : ℝ, 0 < δ → ∃ γ : ℝ → EuclideanSpace ℝ (Fin n),
        IsNondegenerateCurve n γ ∧
        ∀ k : ℕ, k ≤ n → ∀ t : ℝ,
          ‖iteratedDeriv k γ t - iteratedDeriv k (coveredCircle n m) t‖ < δ := Iff.rfl

@[simp, grind =]
theorem admitsSmallCnNondegenPerturb_iff (n m : ℕ) :
    AdmitsSmallCnNondegenPerturb n m ↔
      ∀ δ : ℝ, 0 < δ → ∃ γ : ℝ → EuclideanSpace ℝ (Fin n),
        IsNondegenerateCurve n γ ∧
        ∀ k : ℕ, k ≤ n → ∀ t : ℝ,
          ‖iteratedDeriv k γ t - iteratedDeriv k (coveredCircle n m) t‖ < δ := Iff.rfl

/-- Least positive integer `m` such that `coveredCircle n m` admits arbitrarily `C^n`-small
nondegenerate perturbations in `ℝⁿ` (`0` if no such `m ≥ 1` exists). -/
noncomputable def minPerturbTurns (n : ℕ) : ℕ :=
  sInf {m : ℕ | 1 ≤ m ∧ AdmitsSmallCnNondegenPerturb n m}

theorem minPerturbTurns_def (n : ℕ) :
    minPerturbTurns n = sInf {m : ℕ | 1 ≤ m ∧ AdmitsSmallCnNondegenPerturb n m} := rfl

/-! #### Private Calculus, Periodicity, and Fourier Helpers -/

private lemma clm_iteratedDeriv {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (L : E →L[ℝ] F) :
    ∀ (k : ℕ) {f : ℝ → E}, ContDiff ℝ k f →
      iteratedDeriv k (fun t ↦ L (f t)) = fun t ↦ L (iteratedDeriv k f t)
  | 0, f, _ => by simp
  | k + 1, f, hf => by
    have hk : ContDiff ℝ k f := hf.of_le (by norm_num)
    have ih := clm_iteratedDeriv L k hk
    have hlt : ((k : ℕ) : WithTop ℕ∞) < ((k + 1 : ℕ) : WithTop ℕ∞) := by
      exact_mod_cast Nat.lt_succ_self k
    have hdiff : Differentiable ℝ (iteratedDeriv k f) := hf.differentiable_iteratedDeriv k hlt
    funext t; rw [iteratedDeriv_succ, iteratedDeriv_succ]
    have hd : HasDerivAt (fun x ↦ L (iteratedDeriv k f x))
        (L (deriv (iteratedDeriv k f) t)) t :=
      L.hasFDerivAt.comp_hasDerivAt t (hdiff t).hasDerivAt
    rw [show iteratedDeriv k (fun x ↦ L (f x)) = fun x ↦ L (iteratedDeriv k f x) from ih]
    exact hd.deriv

@[simp]
private lemma withLp_symm_apply {n : ℕ} (f : Fin n → ℝ) (i : Fin n) :
    ((WithLp.equiv 2 (Fin n → ℝ)).symm f) i = f i := rfl

private lemma euc_iteratedDeriv_apply {n : ℕ} {γ : ℝ → EuclideanSpace ℝ (Fin n)} {k : ℕ}
    (hγ : ContDiff ℝ k γ) (i : Fin n) (t : ℝ) :
    iteratedDeriv k γ t i = iteratedDeriv k (fun s ↦ γ s i) t :=
  (congrFun (clm_iteratedDeriv (PiLp.proj 2 (fun _ : Fin n ↦ ℝ) i) k hγ) t).symm

private lemma euc_contDiff_iff {n : ℕ} {m : WithTop ℕ∞} {f : ℝ → Fin n → ℝ} :
    ContDiff ℝ m (fun t ↦ (WithLp.equiv 2 (Fin n → ℝ)).symm (f t)) ↔
      ∀ i : Fin n, ContDiff ℝ m (fun t ↦ f t i) := by
  let e := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin n ↦ ℝ)).symm
  rw [show (fun t ↦ (WithLp.equiv 2 (Fin n → ℝ)).symm (f t)) = e ∘ f from rfl,
    e.comp_contDiff_iff, contDiff_pi]

private lemma periodic_iteratedDeriv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → E} {T : ℝ} (hf : Function.Periodic f T) (k : ℕ) :
    Function.Periodic (iteratedDeriv k f) T := fun t ↦ by
  rw [← congrFun (iteratedDeriv_comp_add_const k f T) t,
    show (fun z ↦ f (z + T)) = f from funext hf]

private lemma periodic_wronskian {q : ℕ} {A : ℝ → EuclideanSpace ℝ (Fin q)}
    (hA : IsPeriodicCurve q A) :
    Function.Periodic (wronskian q A) (2 * Real.pi) := fun t ↦ by
  simp only [wronskian_apply]
  congr 1; ext i j
  exact congrArg (fun v : EuclideanSpace ℝ (Fin q) ↦ v i) (periodic_iteratedDeriv hA (j.val + 1) t)

private lemma continuous_wronskian {q : ℕ} {A : ℝ → EuclideanSpace ℝ (Fin q)}
    (hA : ContDiff ℝ q A) : Continuous (wronskian q A) := by
  let proj : Fin q → (EuclideanSpace ℝ (Fin q) →L[ℝ] ℝ) :=
    fun i ↦ PiLp.proj 2 (fun _ : Fin q ↦ ℝ) i
  let M : ℝ → Matrix (Fin q) (Fin q) ℝ := fun t ↦
    Matrix.of fun i j ↦ iteratedDeriv (j.val + 1) A t i
  have hM : Continuous M := continuous_matrix fun i j ↦
    (proj i).continuous.comp (hA.continuous_iteratedDeriv (j.val + 1) (by exact_mod_cast j.isLt))
  exact hM.matrix_det

private lemma exists_pos_le_abs_wronskian {q : ℕ} {A : ℝ → EuclideanSpace ℝ (Fin q)}
    (hAc : ContDiff ℝ q A) (hAp : IsPeriodicCurve q A) (hAn : ∀ t : ℝ, wronskian q A t ≠ 0) :
    ∃ m₀ : ℝ, 0 < m₀ ∧ ∀ t : ℝ, m₀ ≤ |wronskian q A t| := by
  obtain ⟨t₀, _, ht₀⟩ := isCompact_Icc.exists_isMinOn (Set.nonempty_Icc.mpr Real.two_pi_pos.le)
    (continuous_abs.comp (continuous_wronskian hAc)).continuousOn
  exact ⟨|wronskian q A t₀|, abs_pos.mpr (hAn t₀), fun t ↦ by
    obtain ⟨s, hs, hts⟩ := (periodic_wronskian hAp).exists_mem_Ico₀ Real.two_pi_pos t
    rw [hts]; exact ht₀ (Set.Ico_subset_Icc_self hs)⟩

private lemma iteratedDeriv_one_eq {f f' : ℝ → ℝ} (h1 : ∀ x, HasDerivAt f (f' x) x) :
    iteratedDeriv 1 f = f' :=
  funext fun x ↦ by rw [iteratedDeriv_one]; exact (h1 x).deriv

private lemma iteratedDeriv_two_eq {f f' f'' : ℝ → ℝ}
    (h1 : ∀ x, HasDerivAt f (f' x) x) (h2 : ∀ x, HasDerivAt f' (f'' x) x) :
    iteratedDeriv 2 f = f'' :=
  funext fun x ↦ by rw [iteratedDeriv_succ, iteratedDeriv_one_eq h1]; exact (h2 x).deriv

private lemma iteratedDeriv_three_eq {f f' f'' f''' : ℝ → ℝ}
    (h1 : ∀ x, HasDerivAt f (f' x) x) (h2 : ∀ x, HasDerivAt f' (f'' x) x)
    (h3 : ∀ x, HasDerivAt f'' (f''' x) x) :
    iteratedDeriv 3 f = f''' :=
  funext fun x ↦ by rw [iteratedDeriv_succ, iteratedDeriv_two_eq h1 h2]; exact (h3 x).deriv

private lemma sin_int_mul_two_pi (k : ℤ) : Real.sin ((k : ℝ) * (2 * Real.pi)) = 0 := by
  rw [show (k : ℝ) * (2 * Real.pi) = ((2 * k : ℤ) : ℝ) * Real.pi by push_cast; ring,
    Real.sin_int_mul_pi]

private lemma cos_int_mul_two_pi (k : ℤ) : Real.cos ((k : ℝ) * (2 * Real.pi)) = 1 := by
  rw [show (k : ℝ) * (2 * Real.pi) = ((2 * k : ℤ) : ℝ) * Real.pi by push_cast; ring,
    Real.cos_int_mul_pi, _root_.zpow_mul]
  norm_num

private lemma integral_cos_mul_cos_eq_zero {m k : ℤ} (h1 : m ≠ k) (h2 : m + k ≠ 0) :
    (∫ t in (0 : ℝ)..2 * Real.pi, Real.cos (m * t) * Real.cos (k * t)) = 0 := by
  let a : ℝ := ((m - k : ℤ) : ℝ)
  let b : ℝ := ((m + k : ℤ) : ℝ)
  have ha : a ≠ 0 := Int.cast_ne_zero.mpr (sub_ne_zero.mpr h1)
  have hb : b ≠ 0 := Int.cast_ne_zero.mpr h2
  let F : ℝ → ℝ := fun t ↦ Real.sin (a * t) / (2 * a) + Real.sin (b * t) / (2 * b)
  have hd : ∀ t ∈ Set.uIcc (0 : ℝ) (2 * Real.pi),
      HasDerivAt F (Real.cos (m * t) * Real.cos (k * t)) t := fun t _ ↦ by
    have d1 := ((Real.hasDerivAt_sin (a * t)).comp t
      ((hasDerivAt_id t).const_mul a)).div_const (2 * a)
    have d2 := ((Real.hasDerivAt_sin (b * t)).comp t
      ((hasDerivAt_id t).const_mul b)).div_const (2 * b)
    have hd' : HasDerivAt F _ t :=
      (d1.add d2).congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ ↦ rfl)
    refine hd'.congr_deriv ?_
    have htrig : Real.cos (a * t) + Real.cos (b * t) =
        2 * (Real.cos (m * t) * Real.cos (k * t)) := by
      simp only [a, b]; push_cast; rw [sub_mul, add_mul, Real.cos_sub, Real.cos_add]; ring
    have h1' : Real.cos (a * t) * (a * 1) / (2 * a) = Real.cos (a * t) / 2 := by field_simp
    have h2' : Real.cos (b * t) * (b * 1) / (2 * b) = Real.cos (b * t) / 2 := by field_simp
    rw [h1', h2']; linear_combination htrig / 2
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    (Continuous.intervalIntegrable (by fun_prop) 0 (2 * Real.pi))]
  simp only [F, a, b, sin_int_mul_two_pi, mul_zero, Real.sin_zero]; ring

private lemma integral_sin_mul_cos_eq_zero {m k : ℤ} (h1 : m ≠ k) (h2 : m + k ≠ 0) :
    (∫ t in (0 : ℝ)..2 * Real.pi, Real.sin (m * t) * Real.cos (k * t)) = 0 := by
  let a : ℝ := ((m - k : ℤ) : ℝ)
  let b : ℝ := ((m + k : ℤ) : ℝ)
  have ha : a ≠ 0 := Int.cast_ne_zero.mpr (sub_ne_zero.mpr h1)
  have hb : b ≠ 0 := Int.cast_ne_zero.mpr h2
  let F : ℝ → ℝ := fun t ↦ -Real.cos (a * t) / (2 * a) - Real.cos (b * t) / (2 * b)
  have hd : ∀ t ∈ Set.uIcc (0 : ℝ) (2 * Real.pi),
      HasDerivAt F (Real.sin (m * t) * Real.cos (k * t)) t := fun t _ ↦ by
    have d1 := ((Real.hasDerivAt_cos (a * t)).comp t
      ((hasDerivAt_id t).const_mul a)).neg.div_const (2 * a)
    have d2 := ((Real.hasDerivAt_cos (b * t)).comp t
      ((hasDerivAt_id t).const_mul b)).div_const (2 * b)
    have hd' : HasDerivAt F _ t :=
      (d1.sub d2).congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ ↦ rfl)
    refine hd'.congr_deriv ?_
    have htrig : Real.sin (a * t) + Real.sin (b * t) =
        2 * (Real.sin (m * t) * Real.cos (k * t)) := by
      simp only [a, b]; push_cast; rw [sub_mul, add_mul, Real.sin_sub, Real.sin_add]; ring
    have h1' : -(-Real.sin (a * t) * (a * 1)) / (2 * a) = Real.sin (a * t) / 2 := by field_simp
    have h2' : -Real.sin (b * t) * (b * 1) / (2 * b) = -(Real.sin (b * t) / 2) := by field_simp
    rw [h1', h2']; linear_combination htrig / 2
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    (Continuous.intervalIntegrable (by fun_prop) 0 (2 * Real.pi))]
  simp only [F, a, b, cos_int_mul_two_pi, mul_zero, Real.cos_zero]; ring

private lemma integral_cos_mul_sin_eq_zero {m k : ℤ} (h1 : m ≠ k) (h2 : m + k ≠ 0) :
    (∫ t in (0 : ℝ)..2 * Real.pi, Real.cos (m * t) * Real.sin (k * t)) = 0 := by
  simpa [mul_comm] using integral_sin_mul_cos_eq_zero (Ne.symm h1) (add_comm m k ▸ h2)

private lemma integral_sin_mul_sin_eq_zero {m k : ℤ} (h1 : m ≠ k) (h2 : m + k ≠ 0) :
    (∫ t in (0 : ℝ)..2 * Real.pi, Real.sin (m * t) * Real.sin (k * t)) = 0 := by
  let a : ℝ := ((m - k : ℤ) : ℝ)
  let b : ℝ := ((m + k : ℤ) : ℝ)
  have ha : a ≠ 0 := Int.cast_ne_zero.mpr (sub_ne_zero.mpr h1)
  have hb : b ≠ 0 := Int.cast_ne_zero.mpr h2
  let F : ℝ → ℝ := fun t ↦ Real.sin (a * t) / (2 * a) - Real.sin (b * t) / (2 * b)
  have hd : ∀ t ∈ Set.uIcc (0 : ℝ) (2 * Real.pi),
      HasDerivAt F (Real.sin (m * t) * Real.sin (k * t)) t := fun t _ ↦ by
    have d1 := ((Real.hasDerivAt_sin (a * t)).comp t
      ((hasDerivAt_id t).const_mul a)).div_const (2 * a)
    have d2 := ((Real.hasDerivAt_sin (b * t)).comp t
      ((hasDerivAt_id t).const_mul b)).div_const (2 * b)
    have hd' : HasDerivAt F _ t :=
      (d1.sub d2).congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ ↦ rfl)
    refine hd'.congr_deriv ?_
    have htrig : Real.cos (a * t) - Real.cos (b * t) =
        2 * (Real.sin (m * t) * Real.sin (k * t)) := by
      simp only [a, b]; push_cast; rw [sub_mul, add_mul, Real.cos_sub, Real.cos_add]; ring
    have h1' : Real.cos (a * t) * (a * 1) / (2 * a) = Real.cos (a * t) / 2 := by field_simp
    have h2' : Real.cos (b * t) * (b * 1) / (2 * b) = Real.cos (b * t) / 2 := by field_simp
    rw [h1', h2']; linear_combination htrig / 2
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    (Continuous.intervalIntegrable (by fun_prop) 0 (2 * Real.pi))]
  simp only [F, a, b, sin_int_mul_two_pi, mul_zero, Real.sin_zero]; ring

/-! ### Section 2: Auxiliary Curves in Dimensions `q ≥ 2` -/

/-- A curve `A : ℝ → ℝ^q` has vanishing first Fourier harmonic if every coordinate is orthogonal
to `cos t` and `sin t` on `[0, 2π]`. -/
def ZeroFirstHarmonic (q : ℕ) (A : ℝ → EuclideanSpace ℝ (Fin q)) : Prop :=
  ∀ i : Fin q,
    (∫ t in (0 : ℝ)..2 * Real.pi, A t i * Real.cos t) = 0 ∧
    (∫ t in (0 : ℝ)..2 * Real.pi, A t i * Real.sin t) = 0

theorem zeroFirstHarmonic_def (q : ℕ) (A : ℝ → EuclideanSpace ℝ (Fin q)) :
    ZeroFirstHarmonic q A ↔
      ∀ i : Fin q,
        (∫ t in (0 : ℝ)..2 * Real.pi, A t i * Real.cos t) = 0 ∧
        (∫ t in (0 : ℝ)..2 * Real.pi, A t i * Real.sin t) = 0 :=
  Iff.rfl

@[simp, grind =]
theorem zeroFirstHarmonic_iff (q : ℕ) (A : ℝ → EuclideanSpace ℝ (Fin q)) :
    ZeroFirstHarmonic q A ↔
      ∀ i : Fin q,
        (∫ t in (0 : ℝ)..2 * Real.pi, A t i * Real.cos t) = 0 ∧
        (∫ t in (0 : ℝ)..2 * Real.pi, A t i * Real.sin t) = 0 :=
  Iff.rfl

private noncomputable def auxCurveTwo (t : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  (WithLp.equiv 2 (Fin 2 → ℝ)).symm ![Real.cos (2 * t), Real.sin (2 * t)]

private lemma contDiff_auxCurveTwo : ContDiff ℝ ∞ auxCurveTwo := by
  rw [show auxCurveTwo = fun t ↦ (WithLp.equiv 2 (Fin 2 → ℝ)).symm
    ![Real.cos (2 * t), Real.sin (2 * t)] from rfl, euc_contDiff_iff]
  intro i; fin_cases i
  · simp only [Fin.zero_eta, Fin.isValue, Matrix.cons_val_zero]; fun_prop
  · simp only [Fin.mk_one, Fin.isValue, Matrix.cons_val_one, Matrix.cons_val_fin_one]; fun_prop

private lemma periodic_auxCurveTwo : IsPeriodicCurve 2 auxCurveTwo := by
  intro t; ext i; fin_cases i
  · simp only [Fin.zero_eta, Fin.isValue, auxCurveTwo, withLp_symm_apply, Matrix.cons_val_zero]
    rw [show 2 * (t + 2 * Real.pi) = 2 * t + ((2 : ℕ) : ℝ) * (2 * Real.pi) by ring,
      Real.cos_add_nat_mul_two_pi]
  · simp only [Fin.mk_one, Fin.isValue, auxCurveTwo, withLp_symm_apply, Matrix.cons_val_one,
      Matrix.cons_val_fin_one]
    rw [show 2 * (t + 2 * Real.pi) = 2 * t + ((2 : ℕ) : ℝ) * (2 * Real.pi) by ring,
      Real.sin_add_nat_mul_two_pi]

private lemma wronskian_auxCurveTwo (t : ℝ) : wronskian 2 auxCurveTwo t = 8 := by
  have d0_1 : ∀ x, HasDerivAt (fun s ↦ Real.cos (2 * s)) (-2 * Real.sin (2 * x)) x := fun x ↦ by
    simpa [Function.comp_def, mul_comm] using
      (Real.hasDerivAt_cos (2 * x)).comp x ((hasDerivAt_id x).const_mul 2)
  have d0_2 : ∀ x, HasDerivAt (fun s ↦ -2 * Real.sin (2 * s)) (-4 * Real.cos (2 * x)) x :=
    fun x ↦ (((Real.hasDerivAt_sin (2 * x)).comp x ((hasDerivAt_id x).const_mul 2)).const_mul
      (-2)).congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ ↦ rfl) |>.congr_deriv
      (by ring)
  have d1_1 : ∀ x, HasDerivAt (fun s ↦ Real.sin (2 * s)) (2 * Real.cos (2 * x)) x := fun x ↦ by
    simpa [Function.comp_def, mul_comm] using
      (Real.hasDerivAt_sin (2 * x)).comp x ((hasDerivAt_id x).const_mul 2)
  have d1_2 : ∀ x, HasDerivAt (fun s ↦ 2 * Real.cos (2 * s)) (-4 * Real.sin (2 * x)) x :=
    fun x ↦ (((Real.hasDerivAt_cos (2 * x)).comp x ((hasDerivAt_id x).const_mul 2)).const_mul
      2).congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ ↦ rfl) |>.congr_deriv
      (by ring)
  have hc := contDiff_auxCurveTwo
  rw [wronskian_apply, Matrix.det_fin_two]; simp only [Matrix.of_apply, Fin.val_zero, Fin.val_one]
  rw [euc_iteratedDeriv_apply (hc.of_le (by simp)) 0 t,
    euc_iteratedDeriv_apply (hc.of_le (by simp)) 1 t]
  rw [euc_iteratedDeriv_apply (hc.of_le (by simp)) 0 t,
    euc_iteratedDeriv_apply (hc.of_le (by simp)) 1 t]
  change iteratedDeriv 1 (fun s ↦ auxCurveTwo s 0) t *
      iteratedDeriv 2 (fun s ↦ auxCurveTwo s 1) t -
    iteratedDeriv 2 (fun s ↦ auxCurveTwo s 0) t *
      iteratedDeriv 1 (fun s ↦ auxCurveTwo s 1) t = 8
  rw [show (fun s ↦ auxCurveTwo s 0) = fun s ↦ Real.cos (2 * s) from funext fun s ↦ rfl,
    show (fun s ↦ auxCurveTwo s 1) = fun s ↦ Real.sin (2 * s) from funext fun s ↦ rfl,
    iteratedDeriv_one_eq d0_1, iteratedDeriv_two_eq d0_1 d0_2,
    iteratedDeriv_one_eq d1_1, iteratedDeriv_two_eq d1_1 d1_2]
  nlinarith [Real.sin_sq_add_cos_sq (2 * t)]

private lemma zeroFirstHarmonic_auxCurveTwo : ZeroFirstHarmonic 2 auxCurveTwo := by
  intro i; fin_cases i <;> constructor
  · simpa [auxCurveTwo] using integral_cos_mul_cos_eq_zero (m := 2) (k := 1) (by decide) (by decide)
  · simpa [auxCurveTwo] using integral_cos_mul_sin_eq_zero (m := 2) (k := 1) (by decide) (by decide)
  · simpa [auxCurveTwo] using integral_sin_mul_cos_eq_zero (m := 2) (k := 1) (by decide) (by decide)
  · simpa [auxCurveTwo] using integral_sin_mul_sin_eq_zero (m := 2) (k := 1) (by decide) (by decide)

private noncomputable def auxCurveThreeBase (t : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  (WithLp.equiv 2 (Fin 3 → ℝ)).symm
    ![(3 + Real.cos (3 * t)) * Real.cos t,
      (3 + Real.cos (3 * t)) * Real.sin t,
      Real.sin (3 * t)]

private lemma contDiff_auxCurveThreeBase : ContDiff ℝ ∞ auxCurveThreeBase := by
  rw [show auxCurveThreeBase = fun t ↦ (WithLp.equiv 2 (Fin 3 → ℝ)).symm
    ![(3 + Real.cos (3 * t)) * Real.cos t, (3 + Real.cos (3 * t)) * Real.sin t,
      Real.sin (3 * t)] from rfl, euc_contDiff_iff]
  intro i; fin_cases i
  · simp only [Fin.zero_eta, Fin.isValue, Matrix.cons_val_zero]; fun_prop
  · simp only [Fin.mk_one, Fin.isValue, Matrix.cons_val_one, Matrix.cons_val_zero]; fun_prop
  · simp only [Fin.reduceFinMk, Matrix.cons_val_two, Matrix.tail_cons,
      Matrix.head_cons]; fun_prop

private lemma periodic_auxCurveThreeBase : IsPeriodicCurve 3 auxCurveThreeBase := by
  intro t; ext i; fin_cases i
  · simp only [Fin.zero_eta, Fin.isValue, auxCurveThreeBase, withLp_symm_apply,
      Matrix.cons_val_zero]
    rw [show 3 * (t + 2 * Real.pi) = 3 * t + ((3 : ℕ) : ℝ) * (2 * Real.pi) by ring,
      Real.cos_add_nat_mul_two_pi, Real.cos_add_two_pi]
  · simp only [Fin.mk_one, Fin.isValue, auxCurveThreeBase, withLp_symm_apply, Matrix.cons_val_one,
      Matrix.cons_val_zero]
    rw [show 3 * (t + 2 * Real.pi) = 3 * t + ((3 : ℕ) : ℝ) * (2 * Real.pi) by ring,
      Real.cos_add_nat_mul_two_pi, Real.sin_add_two_pi]
  · simp only [Fin.reduceFinMk, auxCurveThreeBase, withLp_symm_apply,
      Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]
    rw [show 3 * (t + 2 * Real.pi) = 3 * t + ((3 : ℕ) : ℝ) * (2 * Real.pi) by ring,
      Real.sin_add_nat_mul_two_pi]

private lemma wronskian_auxCurveThreeBase_le (t : ℝ) :
    wronskian 3 auxCurveThreeBase t ≤ -147 := by
  let b0 : ℝ → ℝ := fun x ↦ (3 + Real.cos (3 * x)) * Real.cos x
  let b0' : ℝ → ℝ :=
    fun x ↦ -3 * Real.sin (3 * x) * Real.cos x - (3 + Real.cos (3 * x)) * Real.sin x
  let b0'' : ℝ → ℝ :=
    fun x ↦ (-10 * Real.cos (3 * x) - 3) * Real.cos x + 6 * Real.sin (3 * x) * Real.sin x
  let b0''' : ℝ → ℝ :=
    fun x ↦ 36 * Real.sin (3 * x) * Real.cos x + (28 * Real.cos (3 * x) + 3) * Real.sin x
  let b1 : ℝ → ℝ := fun x ↦ (3 + Real.cos (3 * x)) * Real.sin x
  let b1' : ℝ → ℝ :=
    fun x ↦ -3 * Real.sin (3 * x) * Real.sin x + (3 + Real.cos (3 * x)) * Real.cos x
  let b1'' : ℝ → ℝ :=
    fun x ↦ (-10 * Real.cos (3 * x) - 3) * Real.sin x - 6 * Real.sin (3 * x) * Real.cos x
  let b1''' : ℝ → ℝ :=
    fun x ↦ 36 * Real.sin (3 * x) * Real.sin x - (28 * Real.cos (3 * x) + 3) * Real.cos x
  let b2 : ℝ → ℝ := fun x ↦ Real.sin (3 * x)
  let b2' : ℝ → ℝ := fun x ↦ 3 * Real.cos (3 * x)
  let b2'' : ℝ → ℝ := fun x ↦ -9 * Real.sin (3 * x)
  let b2''' : ℝ → ℝ := fun x ↦ -27 * Real.cos (3 * x)
  have hc3 : ∀ x, HasDerivAt (fun u ↦ Real.cos (3 * u)) (-3 * Real.sin (3 * x)) x := fun x ↦ by
    simpa [Function.comp_def, mul_comm] using
      (Real.hasDerivAt_cos (3 * x)).comp x ((hasDerivAt_id x).const_mul 3)
  have hs3 : ∀ x, HasDerivAt (fun u ↦ Real.sin (3 * u)) (3 * Real.cos (3 * x)) x := fun x ↦ by
    simpa [Function.comp_def, mul_comm] using
      (Real.hasDerivAt_sin (3 * x)).comp x ((hasDerivAt_id x).const_mul 3)
  have h3c : ∀ x, HasDerivAt (fun u ↦ 3 + Real.cos (3 * u)) (-3 * Real.sin (3 * x)) x := fun x ↦
    ((hasDerivAt_const x 3).add (hc3 x)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun _ ↦ rfl) |>.congr_deriv (zero_add _)
  have d0_1 : ∀ x, HasDerivAt b0 (b0' x) x := fun x ↦
    ((h3c x).mul (Real.hasDerivAt_cos x)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun _ ↦ rfl) |>.congr_deriv (by dsimp [b0']; ring)
  have d0_2 : ∀ x, HasDerivAt b0' (b0'' x) x := fun x ↦
    ((((hs3 x).const_mul (-3)).mul (Real.hasDerivAt_cos x)).sub
      ((h3c x).mul (Real.hasDerivAt_sin x))).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun _ ↦ rfl) |>.congr_deriv (by dsimp [b0'']; ring)
  have d0_3 : ∀ x, HasDerivAt b0'' (b0''' x) x := fun x ↦
    (((((hc3 x).const_mul (-10)).sub (hasDerivAt_const x 3)).mul (Real.hasDerivAt_cos x)).add
      (((hs3 x).const_mul 6).mul (Real.hasDerivAt_sin x))).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun _ ↦ rfl) |>.congr_deriv (by dsimp [b0''']; ring)
  have d1_1 : ∀ x, HasDerivAt b1 (b1' x) x := fun x ↦
    ((h3c x).mul (Real.hasDerivAt_sin x)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun _ ↦ rfl) |>.congr_deriv (by dsimp [b1'])
  have d1_2 : ∀ x, HasDerivAt b1' (b1'' x) x := fun x ↦
    ((((hs3 x).const_mul (-3)).mul (Real.hasDerivAt_sin x)).add
      ((h3c x).mul (Real.hasDerivAt_cos x))).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun _ ↦ rfl) |>.congr_deriv (by dsimp [b1'']; ring)
  have d1_3 : ∀ x, HasDerivAt b1'' (b1''' x) x := fun x ↦
    (((((hc3 x).const_mul (-10)).sub (hasDerivAt_const x 3)).mul (Real.hasDerivAt_sin x)).sub
      (((hs3 x).const_mul 6).mul (Real.hasDerivAt_cos x))).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun _ ↦ rfl) |>.congr_deriv (by dsimp [b1''']; ring)
  have d2_2 : ∀ x, HasDerivAt b2' (b2'' x) x := fun x ↦
    ((hc3 x).const_mul 3).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun _ ↦ rfl) |>.congr_deriv (by dsimp [b2'']; ring)
  have d2_3 : ∀ x, HasDerivAt b2'' (b2''' x) x := fun x ↦
    ((hs3 x).const_mul (-9)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun _ ↦ rfl) |>.congr_deriv (by dsimp [b2''']; ring)
  have hcoord : ∀ (k : ℕ) (i : Fin 3),
      iteratedDeriv k auxCurveThreeBase t i = iteratedDeriv k (fun s ↦ auxCurveThreeBase s i) t :=
    fun k i ↦ euc_iteratedDeriv_apply (contDiff_auxCurveThreeBase.of_le (by simp)) i t
  rw [wronskian_apply, Matrix.det_fin_three]
  simp only [Matrix.of_apply, Fin.val_zero, Fin.val_one, Fin.val_two]
  rw [hcoord 1 0, hcoord 2 0, hcoord 3 0, hcoord 1 1, hcoord 2 1, hcoord 3 1,
    hcoord 1 2, hcoord 2 2, hcoord 3 2,
    show (fun s ↦ auxCurveThreeBase s 0) = b0 from funext fun s ↦ rfl,
    show (fun s ↦ auxCurveThreeBase s 1) = b1 from funext fun s ↦ rfl,
    show (fun s ↦ auxCurveThreeBase s 2) = b2 from funext fun s ↦ rfl,
    iteratedDeriv_one_eq d0_1, iteratedDeriv_two_eq d0_1 d0_2,
    iteratedDeriv_three_eq d0_1 d0_2 d0_3, iteratedDeriv_one_eq d1_1,
    iteratedDeriv_two_eq d1_1 d1_2, iteratedDeriv_three_eq d1_1 d1_2 d1_3,
    iteratedDeriv_one_eq hs3, iteratedDeriv_two_eq hs3 d2_2, iteratedDeriv_three_eq hs3 d2_2 d2_3]
  set c1 := Real.cos t; set s1 := Real.sin t; set c3 := Real.cos (3 * t); set s3 := Real.sin (3 * t)
  have hdet : b0' t * b1'' t * b2''' t - b0' t * b1''' t * b2'' t -
      b0'' t * b1' t * b2''' t + b0'' t * b1''' t * b2' t +
      b0''' t * b1' t * b2'' t - b0''' t * b1'' t * b2' t =
      -891 + 378 * c3 + 342 * c3 ^ 2 - 24 * c3 ^ 3 := by
    simp only [b0', b0'', b0''', b1', b1'', b1''', b2', b2'', b2''']
    linear_combination (-891 + 378 * c3 + 342 * c3 ^ 2 - 24 * c3 ^ 3) *
      Real.sin_sq_add_cos_sq t +
      (594 * c3 - 891) * (s1 ^ 2 + c1 ^ 2) * Real.sin_sq_add_cos_sq (3 * t)
  have hsq : c3 ^ 2 ≤ 1 := by nlinarith [Real.cos_le_one (3 * t), Real.neg_one_le_cos (3 * t)]
  have hcu : -1 ≤ c3 ^ 3 := by nlinarith [Real.cos_le_one (3 * t), Real.neg_one_le_cos (3 * t)]
  rw [hdet]; linarith [Real.cos_le_one (3 * t), Real.neg_one_le_cos (3 * t)]

private noncomputable def auxCurveThree (t : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  auxCurveThreeBase (2 * t)

private lemma contDiff_auxCurveThree : ContDiff ℝ ∞ auxCurveThree :=
  contDiff_auxCurveThreeBase.comp (contDiff_const.mul contDiff_id)

private lemma periodic_auxCurveThree : IsPeriodicCurve 3 auxCurveThree := by
  intro t; simp only [auxCurveThree]
  rw [show 2 * (t + 2 * Real.pi) = (2 * t + 2 * Real.pi) + 2 * Real.pi by ring,
    periodic_auxCurveThreeBase, periodic_auxCurveThreeBase]

private lemma wronskian_comp_const_mul {n : ℕ} {γ : ℝ → EuclideanSpace ℝ (Fin n)}
    (hγ : ContDiff ℝ n γ) (c t : ℝ) :
    wronskian n (fun s ↦ γ (c * s)) t =
      c ^ (∑ j : Fin n, (j.val + 1)) * wronskian n γ (c * t) := by
  rw [wronskian_apply, wronskian_apply]
  have hcol : Matrix.of (fun i j : Fin n ↦ iteratedDeriv (j.val + 1) (fun s ↦ γ (c * s)) t i) =
      Matrix.of (fun i j : Fin n ↦ c ^ (j.val + 1) * iteratedDeriv (j.val + 1) γ (c * t) i) := by
    ext i j
    have hj : ((j.val + 1 : ℕ) : WithTop ℕ∞) ≤ n := by exact_mod_cast j.isLt
    have hcomp : iteratedDeriv (j.val + 1) (fun s ↦ γ (c * s)) t =
        c ^ (j.val + 1) • iteratedDeriv (j.val + 1) γ (c * t) := by
      simpa [smul_eq_mul] using congrFun (iteratedDeriv_comp_const_smul (hγ.of_le hj) c) t
    simp only [Matrix.of_apply, hcomp, PiLp.smul_apply, smul_eq_mul]
  rw [hcol]
  exact (Matrix.det_mul_row (fun j : Fin n ↦ c ^ (j.val + 1))
    (Matrix.of fun i j ↦ iteratedDeriv (j.val + 1) γ (c * t) i)).trans
    (by simp [Finset.prod_pow_eq_pow_sum])

private lemma wronskian_auxCurveThree_le (t : ℝ) :
    wronskian 3 auxCurveThree t ≤ -9408 := by
  have hc : ContDiff ℝ 3 auxCurveThreeBase := contDiff_auxCurveThreeBase.of_le (by norm_num)
  have hcomp := wronskian_comp_const_mul hc 2 t
  have hsum : (∑ j : Fin 3, (j.val + 1)) = 6 := by decide
  rw [show auxCurveThree = fun s ↦ auxCurveThreeBase (2 * s) from rfl, hcomp, hsum]
  linarith [wronskian_auxCurveThreeBase_le (2 * t)]

private lemma zeroFirstHarmonic_auxCurveThree : ZeroFirstHarmonic 3 auxCurveThree := by
  have hcos6 : ∀ t, Real.cos (6 * t) * Real.cos (2 * t) =
      (Real.cos (8 * t) + Real.cos (4 * t)) / 2 := fun t ↦ by
    rw [show 8 * t = 6 * t + 2 * t by ring, show 4 * t = 6 * t - 2 * t by ring,
      Real.cos_add, Real.cos_sub]; ring
  have hsin6 : ∀ t, Real.cos (6 * t) * Real.sin (2 * t) =
      (Real.sin (8 * t) - Real.sin (4 * t)) / 2 := fun t ↦ by
    rw [show 8 * t = 6 * t + 2 * t by ring, show 4 * t = 6 * t - 2 * t by ring,
      Real.sin_add, Real.sin_sub]; ring
  have hint3 : ∀ (f g2 g8 g4 : ℝ → ℝ), Continuous g2 → Continuous g8 → Continuous g4 →
      (∫ t in (0 : ℝ)..2 * Real.pi, g2 t) = 0 →
      (∫ t in (0 : ℝ)..2 * Real.pi, g8 t) = 0 →
      (∫ t in (0 : ℝ)..2 * Real.pi, g4 t) = 0 →
      (∀ t, f t = 3 * g2 t + (1 / 2 : ℝ) * g8 t + (1 / 2 : ℝ) * g4 t) →
      (∫ t in (0 : ℝ)..2 * Real.pi, f t) = 0 := by
    intro f g2 g8 g4 c2 c8 c4 i2 i8 i4 hfg
    rw [show f = fun t ↦ 3 * g2 t + (1 / 2 : ℝ) * g8 t + (1 / 2 : ℝ) * g4 t from funext hfg,
      intervalIntegral.integral_add, intervalIntegral.integral_add,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul, i2, i8, i4]
    · norm_num
    all_goals exact Continuous.intervalIntegrable (by fun_prop) 0 (2 * Real.pi)
  have h4c : (∫ t in (0 : ℝ)..2 * Real.pi, -(Real.sin (4 * t) * Real.cos t)) = 0 := by
    rw [intervalIntegral.integral_neg,
      show (∫ t in (0 : ℝ)..2 * Real.pi, Real.sin (4 * t) * Real.cos t) = 0 from by
        simpa using integral_sin_mul_cos_eq_zero (m := 4) (k := 1) (by decide) (by decide),
      neg_zero]
  have h4s : (∫ t in (0 : ℝ)..2 * Real.pi, -(Real.sin (4 * t) * Real.sin t)) = 0 := by
    rw [intervalIntegral.integral_neg,
      show (∫ t in (0 : ℝ)..2 * Real.pi, Real.sin (4 * t) * Real.sin t) = 0 from by
        simpa using integral_sin_mul_sin_eq_zero (m := 4) (k := 1) (by decide) (by decide),
      neg_zero]
  intro i; fin_cases i <;> dsimp
  · constructor
    · refine hint3 _ (fun t ↦ Real.cos (2 * t) * Real.cos t)
        (fun t ↦ Real.cos (8 * t) * Real.cos t) (fun t ↦ Real.cos (4 * t) * Real.cos t)
        (by fun_prop) (by fun_prop) (by fun_prop)
        (by simpa using integral_cos_mul_cos_eq_zero (m := 2) (k := 1) (by decide) (by decide))
        (by simpa using integral_cos_mul_cos_eq_zero (m := 8) (k := 1) (by decide) (by decide))
        (by simpa using integral_cos_mul_cos_eq_zero (m := 4) (k := 1) (by decide) (by decide))
        fun t ↦ ?_
      simp only [auxCurveThree, auxCurveThreeBase, withLp_symm_apply]
      change (3 + Real.cos (3 * (2 * t))) * Real.cos (2 * t) * Real.cos t = _
      rw [show 3 * (2 * t) = 6 * t by ring]; linear_combination (Real.cos t) * hcos6 t
    · refine hint3 _ (fun t ↦ Real.cos (2 * t) * Real.sin t)
        (fun t ↦ Real.cos (8 * t) * Real.sin t) (fun t ↦ Real.cos (4 * t) * Real.sin t)
        (by fun_prop) (by fun_prop) (by fun_prop)
        (by simpa using integral_cos_mul_sin_eq_zero (m := 2) (k := 1) (by decide) (by decide))
        (by simpa using integral_cos_mul_sin_eq_zero (m := 8) (k := 1) (by decide) (by decide))
        (by simpa using integral_cos_mul_sin_eq_zero (m := 4) (k := 1) (by decide) (by decide))
        fun t ↦ ?_
      simp only [auxCurveThree, auxCurveThreeBase, withLp_symm_apply]
      change (3 + Real.cos (3 * (2 * t))) * Real.cos (2 * t) * Real.sin t = _
      rw [show 3 * (2 * t) = 6 * t by ring]; linear_combination (Real.sin t) * hcos6 t
  · constructor
    · refine hint3 _ (fun t ↦ Real.sin (2 * t) * Real.cos t)
        (fun t ↦ Real.sin (8 * t) * Real.cos t) (fun t ↦ -(Real.sin (4 * t) * Real.cos t))
        (by fun_prop) (by fun_prop) (by fun_prop)
        (by simpa using integral_sin_mul_cos_eq_zero (m := 2) (k := 1) (by decide) (by decide))
        (by simpa using integral_sin_mul_cos_eq_zero (m := 8) (k := 1) (by decide) (by decide))
        h4c fun t ↦ ?_
      simp only [auxCurveThree, auxCurveThreeBase, withLp_symm_apply]
      change (3 + Real.cos (3 * (2 * t))) * Real.sin (2 * t) * Real.cos t = _
      rw [show 3 * (2 * t) = 6 * t by ring]; linear_combination (Real.cos t) * hsin6 t
    · refine hint3 _ (fun t ↦ Real.sin (2 * t) * Real.sin t)
        (fun t ↦ Real.sin (8 * t) * Real.sin t) (fun t ↦ -(Real.sin (4 * t) * Real.sin t))
        (by fun_prop) (by fun_prop) (by fun_prop)
        (by simpa using integral_sin_mul_sin_eq_zero (m := 2) (k := 1) (by decide) (by decide))
        (by simpa using integral_sin_mul_sin_eq_zero (m := 8) (k := 1) (by decide) (by decide))
        h4s fun t ↦ ?_
      simp only [auxCurveThree, auxCurveThreeBase, withLp_symm_apply]
      change (3 + Real.cos (3 * (2 * t))) * Real.sin (2 * t) * Real.sin t = _
      rw [show 3 * (2 * t) = 6 * t by ring]; linear_combination (Real.sin t) * hsin6 t
  · constructor
    · change (∫ t in (0 : ℝ)..2 * Real.pi, Real.sin (3 * (2 * t)) * Real.cos t) = 0
      simpa [show ∀ t : ℝ, Real.sin (3 * (2 * t)) = Real.sin ((6 : ℤ) * t) by intro t; ring_nf]
        using integral_sin_mul_cos_eq_zero (m := 6) (k := 1) (by decide) (by decide)
    · change (∫ t in (0 : ℝ)..2 * Real.pi, Real.sin (3 * (2 * t)) * Real.sin t) = 0
      simpa [show ∀ t : ℝ, Real.sin (3 * (2 * t)) = Real.sin ((6 : ℤ) * t) by intro t; ring_nf]
        using integral_sin_mul_sin_eq_zero (m := 6) (k := 1) (by decide) (by decide)

private noncomputable def auxStepCurve (q M : ℕ) (A : ℝ → EuclideanSpace ℝ (Fin q)) (t : ℝ) :
    EuclideanSpace ℝ (Fin (q + 2)) :=
  (WithLp.equiv 2 (Fin (q + 2) → ℝ)).symm fun j : Fin (q + 2) ↦
    if h : j.val < q then A t ⟨j.val, h⟩
    else if j.val = q then Real.cos (M * t)
    else Real.sin (M * t)

private lemma contDiff_auxStepCurve {q : ℕ} (M : ℕ) {A : ℝ → EuclideanSpace ℝ (Fin q)}
    (hA : ContDiff ℝ ∞ A) : ContDiff ℝ ∞ (auxStepCurve q M A) := by
  rw [show auxStepCurve q M A = fun t ↦ (WithLp.equiv 2 (Fin (q + 2) → ℝ)).symm
    fun j : Fin (q + 2) ↦ if h : j.val < q then A t ⟨j.val, h⟩
      else if j.val = q then Real.cos (M * t) else Real.sin (M * t) from rfl, euc_contDiff_iff]
  intro j; split_ifs with h1
  · exact (PiLp.proj 2 (fun _ : Fin q ↦ ℝ) ⟨j.val, h1⟩).contDiff.comp hA
  · fun_prop
  · fun_prop

private lemma periodic_auxStepCurve {q : ℕ} (M : ℕ) {A : ℝ → EuclideanSpace ℝ (Fin q)}
    (hA : IsPeriodicCurve q A) : IsPeriodicCurve (q + 2) (auxStepCurve q M A) := by
  intro t; ext j; simp only [auxStepCurve, withLp_symm_apply]
  by_cases h1 : j.val < q
  · simp only [dite_eq_left_of_eq_true (eq_true h1)]
    exact congrArg (fun v : EuclideanSpace ℝ (Fin q) ↦ v ⟨j.val, h1⟩) (hA t)
  · rw [dite_eq_right_of_eq_false (eq_false h1)]; split_ifs
    · rw [mul_add, Real.cos_add_nat_mul_two_pi]
    · rw [mul_add, Real.sin_add_nat_mul_two_pi]

private lemma zeroFirstHarmonic_auxStepCurve {q M : ℕ} (hM : 2 ≤ M)
    {A : ℝ → EuclideanSpace ℝ (Fin q)} (hAz : ZeroFirstHarmonic q A) :
    ZeroFirstHarmonic (q + 2) (auxStepCurve q M A) := by
  intro j; simp only [auxStepCurve, withLp_symm_apply]; split_ifs with h1 h2
  · exact hAz ⟨j.val, h1⟩
  · constructor
    · simpa using integral_cos_mul_cos_eq_zero (m := M) (k := 1) (by omega) (by omega)
    · simpa using integral_cos_mul_sin_eq_zero (m := M) (k := 1) (by omega) (by omega)
  · constructor
    · simpa using integral_sin_mul_cos_eq_zero (m := M) (k := 1) (by omega) (by omega)
    · simpa using integral_sin_mul_sin_eq_zero (m := M) (k := 1) (by omega) (by omega)

private lemma iteratedDeriv_succ_cos_mul (r : ℝ) :
    ∀ k : ℕ, iteratedDeriv (k + 1) (fun x ↦ Real.cos (r * x)) =
      fun x ↦ -r * iteratedDeriv k (fun y ↦ Real.sin (r * y)) x
  | 0 => by
    funext x; rw [iteratedDeriv_one, iteratedDeriv_zero]
    exact (by simpa [Function.comp_def, mul_comm] using
      (Real.hasDerivAt_cos (r * x)).comp x ((hasDerivAt_id x).const_mul r) :
      HasDerivAt (fun u ↦ Real.cos (r * u)) (-r * Real.sin (r * x)) x).deriv
  | k + 1 => by
    funext x; rw [iteratedDeriv_succ, iteratedDeriv_succ_cos_mul r k]
    have hcd : ContDiff ℝ (k + 1) (fun y : ℝ ↦ Real.sin (r * y)) :=
      (Real.contDiff_sin.comp (contDiff_const.mul contDiff_id)).of_le le_top
    rw [((hcd.differentiable_iteratedDeriv k
      (by exact_mod_cast Nat.lt_succ_self k) x).hasDerivAt.const_mul (-r)).deriv,
      ← iteratedDeriv_succ]

private lemma iteratedDeriv_succ_sin_mul (r : ℝ) :
    ∀ k : ℕ, iteratedDeriv (k + 1) (fun x ↦ Real.sin (r * x)) =
      fun x ↦ r * iteratedDeriv k (fun y ↦ Real.cos (r * y)) x
  | 0 => by
    funext x; rw [iteratedDeriv_one, iteratedDeriv_zero]
    exact (by simpa [Function.comp_def, mul_comm] using
      (Real.hasDerivAt_sin (r * x)).comp x ((hasDerivAt_id x).const_mul r) :
      HasDerivAt (fun u ↦ Real.sin (r * u)) (r * Real.cos (r * x)) x).deriv
  | k + 1 => by
    funext x; rw [iteratedDeriv_succ, iteratedDeriv_succ_sin_mul r k]
    have hcd : ContDiff ℝ (k + 1) (fun y : ℝ ↦ Real.cos (r * y)) :=
      (Real.contDiff_cos.comp (contDiff_const.mul contDiff_id)).of_le le_top
    rw [((hcd.differentiable_iteratedDeriv k
      (by exact_mod_cast Nat.lt_succ_self k) x).hasDerivAt.const_mul r).deriv,
      ← iteratedDeriv_succ]

private lemma sq_add_sq_iteratedDeriv_cos_sin (r t : ℝ) :
    ∀ k : ℕ,
      iteratedDeriv k (fun x ↦ Real.cos (r * x)) t ^ 2 +
        iteratedDeriv k (fun x ↦ Real.sin (r * x)) t ^ 2 = r ^ (2 * k)
  | 0 => by simp [Real.cos_sq_add_sin_sq]
  | k + 1 => by
    rw [iteratedDeriv_succ_cos_mul r k, iteratedDeriv_succ_sin_mul r k,
      show 2 * (k + 1) = 2 * k + 2 by ring, pow_add]
    nlinarith [sq_add_sq_iteratedDeriv_cos_sin r t k]

private lemma abs_iteratedDeriv_cos_mul_le {r : ℝ} (hr : 0 ≤ r) (t : ℝ) (k : ℕ) :
    |iteratedDeriv k (fun x ↦ Real.cos (r * x)) t| ≤ r ^ k :=
  abs_le.mpr (abs_le_of_sq_le_sq' (by
    rw [show (r ^ k) ^ 2 = r ^ (2 * k) by ring]
    linarith [sq_add_sq_iteratedDeriv_cos_sin r t k,
      sq_nonneg (iteratedDeriv k (fun x ↦ Real.sin (r * x)) t)]) (pow_nonneg hr k))

private lemma abs_iteratedDeriv_sin_mul_le {r : ℝ} (hr : 0 ≤ r) (t : ℝ) (k : ℕ) :
    |iteratedDeriv k (fun x ↦ Real.sin (r * x)) t| ≤ r ^ k :=
  abs_le.mpr (abs_le_of_sq_le_sq' (by
    rw [show (r ^ k) ^ 2 = r ^ (2 * k) by ring]
    linarith [sq_add_sq_iteratedDeriv_cos_sin r t k,
      sq_nonneg (iteratedDeriv k (fun x ↦ Real.cos (r * x)) t)]) (pow_nonneg hr k))

private lemma trig_wronskian_pair (r t : ℝ) (q : ℕ) :
    iteratedDeriv (q + 1) (fun x ↦ Real.cos (r * x)) t *
        iteratedDeriv (q + 2) (fun x ↦ Real.sin (r * x)) t -
      iteratedDeriv (q + 2) (fun x ↦ Real.cos (r * x)) t *
        iteratedDeriv (q + 1) (fun x ↦ Real.sin (r * x)) t = r ^ (2 * q + 3) := by
  rw [show q + 2 = (q + 1) + 1 by ring, iteratedDeriv_succ_sin_mul r (q + 1),
    iteratedDeriv_succ_cos_mul r (q + 1), show 2 * q + 3 = 2 * (q + 1) + 1 by ring, pow_succ]
  dsimp; linear_combination r * sq_add_sq_iteratedDeriv_cos_sin r t (q + 1)

private def topPairPerm (q : ℕ) (p : Equiv.Perm (Fin q) × Bool) : Equiv.Perm (Fin (q + 2)) :=
  let base := p.1.viaFintypeEmbedding (Fin.castAddEmb 2)
  if p.2 then base * Equiv.swap ⟨q, by omega⟩ ⟨q + 1, by omega⟩ else base

private lemma sign_topPairPerm (q : ℕ) (τ : Equiv.Perm (Fin q)) (b : Bool) :
    (Equiv.Perm.sign (topPairPerm q (τ, b)) : ℝ) =
      if b then -(Equiv.Perm.sign τ : ℝ) else (Equiv.Perm.sign τ : ℝ) := by
  cases b
  · simp [topPairPerm]
  · have hne : (⟨q, by omega⟩ : Fin (q + 2)) ≠ ⟨q + 1, by omega⟩ :=
      fun h ↦ absurd (Fin.ext_iff.mp h) (by dsimp; omega)
    simp [topPairPerm, Equiv.Perm.sign_mul, Equiv.Perm.sign_swap hne]

private lemma topPairPerm_lt {q : ℕ} (τ : Equiv.Perm (Fin q)) (b : Bool) (i : Fin q) :
    topPairPerm q (τ, b) ⟨i.val, by omega⟩ = ⟨(τ i).val, by omega⟩ := by
  have hi1 : (⟨i.val, by omega⟩ : Fin (q + 2)) ≠ ⟨q, by omega⟩ :=
    fun h ↦ absurd (Fin.ext_iff.mp h) (by dsimp; omega)
  have hi2 : (⟨i.val, by omega⟩ : Fin (q + 2)) ≠ ⟨q + 1, by omega⟩ :=
    fun h ↦ absurd (Fin.ext_iff.mp h) (by dsimp; omega)
  have hbase : (τ.viaFintypeEmbedding (Fin.castAddEmb 2)) ⟨i.val, by omega⟩ =
      ⟨(τ i).val, by omega⟩ := Equiv.Perm.viaFintypeEmbedding_apply_image τ (Fin.castAddEmb 2) i
  cases b
  · simpa [topPairPerm] using hbase
  · simp only [topPairPerm, ↓reduceIte, Equiv.Perm.mul_apply]
    rw [Equiv.swap_apply_of_ne_of_ne hi1 hi2, hbase]

private lemma topPairPerm_via_ge {q : ℕ} (τ : Equiv.Perm (Fin q)) (k : Fin (q + 2))
    (hk : q ≤ k.val) : (τ.viaFintypeEmbedding (Fin.castAddEmb 2)) k = k :=
  Equiv.Perm.viaFintypeEmbedding_apply_notMem_range _ _
    (by rintro ⟨i, hi⟩; have := Fin.ext_iff.mp hi; simp at this; omega)

private lemma topPairPerm_q_false {q : ℕ} (τ : Equiv.Perm (Fin q)) :
    topPairPerm q (τ, false) ⟨q, by omega⟩ = ⟨q, by omega⟩ := by
  simp [topPairPerm, topPairPerm_via_ge]

private lemma topPairPerm_q1_false {q : ℕ} (τ : Equiv.Perm (Fin q)) :
    topPairPerm q (τ, false) ⟨q + 1, by omega⟩ = ⟨q + 1, by omega⟩ := by
  simp [topPairPerm, topPairPerm_via_ge]

private lemma topPairPerm_q_true {q : ℕ} (τ : Equiv.Perm (Fin q)) :
    topPairPerm q (τ, true) ⟨q, by omega⟩ = ⟨q + 1, by omega⟩ := by
  simp [topPairPerm, topPairPerm_via_ge]

private lemma topPairPerm_q1_true {q : ℕ} (τ : Equiv.Perm (Fin q)) :
    topPairPerm q (τ, true) ⟨q + 1, by omega⟩ = ⟨q, by omega⟩ := by
  simp [topPairPerm, topPairPerm_via_ge]

private def isTopPair (q : ℕ) (σ : Equiv.Perm (Fin (q + 2))) : Prop :=
  ∀ i : Fin q, (σ ⟨i.val, by omega⟩).val < q

private instance (q : ℕ) : DecidablePred (isTopPair q) :=
  fun _ ↦ Fintype.decidableForallFintype

private noncomputable def topPairEquiv (q : ℕ) :
    Equiv.Perm (Fin q) × Bool ≃ {σ : Equiv.Perm (Fin (q + 2)) // isTopPair q σ} where
  toFun p := ⟨topPairPerm q p, fun i ↦ by rw [topPairPerm_lt]; exact (p.1 i).isLt⟩
  invFun s :=
    let f : Fin q → Fin q := fun i ↦ ⟨(s.1 ⟨i.val, by omega⟩).val, s.2 i⟩
    have hf_inj : Function.Injective f := fun i₁ i₂ h ↦ by
      have hv : (f i₁).val = (f i₂).val := congrArg Fin.val h
      have hs : s.1 ⟨i₁.val, by omega⟩ = s.1 ⟨i₂.val, by omega⟩ := Fin.ext hv
      have hval : (⟨i₁.val, by omega⟩ : Fin (q + 2)).val =
          (⟨i₂.val, by omega⟩ : Fin (q + 2)).val := Fin.ext_iff.mp (s.1.injective hs)
      exact Fin.ext hval
    (Equiv.ofBijective f hf_inj.bijective_of_finite,
      decide (s.1 ⟨q, by omega⟩ = ⟨q + 1, by omega⟩))
  left_inv p := by
    rcases p with ⟨τ, b⟩; ext x
    · simp [topPairPerm_lt]
    · cases b
      · have hne : (⟨q, by omega⟩ : Fin (q + 2)) ≠ ⟨q + 1, by omega⟩ :=
          fun h ↦ absurd (Fin.ext_iff.mp h) (by dsimp; omega)
        simp [topPairPerm_q_false, hne]
      · simp [topPairPerm_q_true]
  right_inv s := by
    rcases s with ⟨σ, hσ⟩; ext x; dsimp
    set f : Fin q → Fin q := fun i ↦ ⟨(σ ⟨i.val, by omega⟩).val, hσ i⟩
    have hf_inj : Function.Injective f := fun i₁ i₂ h ↦ by
      have hv : (f i₁).val = (f i₂).val := congrArg Fin.val h
      have hs : σ ⟨i₁.val, by omega⟩ = σ ⟨i₂.val, by omega⟩ := Fin.ext hv
      have hval : (⟨i₁.val, by omega⟩ : Fin (q + 2)).val =
          (⟨i₂.val, by omega⟩ : Fin (q + 2)).val := Fin.ext_iff.mp (σ.injective hs)
      exact Fin.ext hval
    have hbij := hf_inj.bijective_of_finite
    set τ : Equiv.Perm (Fin q) := Equiv.ofBijective f hbij
    have hk_eq : ∀ k : Fin (q + 2), q ≤ k.val →
        k = ⟨q, by omega⟩ ∨ k = ⟨q + 1, by omega⟩ := fun k hk ↦ by
      rcases Nat.eq_or_lt_of_le hk with h | h
      · exact Or.inl (Fin.ext h.symm)
      · have hk' : k.val = q + 1 := by have := k.isLt; omega
        exact Or.inr (Fin.ext hk')
    let q₀ : Fin (q + 2) := ⟨q, by omega⟩
    let q₁ : Fin (q + 2) := ⟨q + 1, by omega⟩
    have hq01 : q₀ ≠ q₁ := Fin.ext_iff.ne.mpr (Nat.ne_of_lt (Nat.lt_succ_self q))
    have hge : ∀ k : Fin (q + 2), q ≤ k.val → q ≤ (σ k).val := fun k hk ↦ by
      by_contra hlt; push Not at hlt
      obtain ⟨i₀, hi₀⟩ := hbij.2 ⟨(σ k).val, hlt⟩
      have hv : (f i₀).val = (⟨(σ k).val, hlt⟩ : Fin q).val := congrArg Fin.val hi₀
      exact absurd (congrArg Fin.val (σ.injective (Fin.ext hv)))
        (by change i₀.val ≠ k.val; omega)
    have hq_mem := hk_eq (σ q₀) (hge q₀ (by simp [q₀]))
    have hq1_mem := hk_eq (σ q₁) (hge q₁ (by simp [q₁]))
    rcases lt_or_ge x.val q with hx | hx
    · exact congrArg Fin.val
        (by simpa [τ, f] using topPairPerm_lt τ (decide (σ q₀ = q₁)) ⟨x.val, hx⟩)
    · by_cases hq1 : σ q₀ = q₁
      · have hq1_val : σ q₁ = q₀ :=
          hq1_mem.resolve_right (fun h ↦ hq01 (σ.injective (hq1.trans h.symm)))
        rw [decide_eq_true hq1]
        rcases hk_eq x hx with rfl | rfl
        · exact congrArg Fin.val ((topPairPerm_q_true τ).trans hq1.symm)
        · exact congrArg Fin.val ((topPairPerm_q1_true τ).trans hq1_val.symm)
      · have hq0 : σ q₀ = q₀ := hq_mem.resolve_right hq1
        have hq1_val : σ q₁ = q₁ :=
          hq1_mem.resolve_left (fun h ↦ hq01 (σ.injective (hq0.trans h.symm)))
        rw [decide_eq_false hq1]
        rcases hk_eq x hx with rfl | rfl
        · exact congrArg Fin.val ((topPairPerm_q_false τ).trans hq0.symm)
        · exact congrArg Fin.val ((topPairPerm_q1_false τ).trans hq1_val.symm)

private lemma wronskian_auxStepCurve_decomp {q : ℕ}
    {A : ℝ → EuclideanSpace ℝ (Fin q)} (hAc : ContDiff ℝ ∞ A) (hAp : IsPeriodicCurve q A) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (M : ℕ), 1 ≤ M → ∀ t : ℝ,
      |wronskian (q + 2) (auxStepCurve q M A) t - (M : ℝ) ^ (2 * q + 3) * wronskian q A t| ≤
        K * (M : ℝ) ^ (2 * q + 2) := by
  have hA_bound : ∀ (i : Fin q) (k : ℕ), k ≤ q + 2 →
      ∃ C : ℝ, 0 ≤ C ∧ ∀ t : ℝ, |iteratedDeriv k A t i| ≤ C := fun i k _ ↦ by
    let proj : EuclideanSpace ℝ (Fin q) →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin q ↦ ℝ) i
    obtain ⟨t₀, _, ht₀⟩ := isCompact_Icc.exists_isMaxOn (Set.nonempty_Icc.mpr Real.two_pi_pos.le)
      (continuous_abs.comp (proj.continuous.comp
        (hAc.continuous_iteratedDeriv k (by simp)))).continuousOn
    exact ⟨|iteratedDeriv k A t₀ i|, abs_nonneg _, fun t ↦ by
      obtain ⟨s, hs, hts⟩ := (periodic_iteratedDeriv hAp k).exists_mem_Ico₀ Real.two_pi_pos t
      rw [hts]; exact ht₀ (Set.Ico_subset_Icc_self hs)⟩
  choose C_fn hC_nonneg hC_bound using hA_bound
  let C_perm : Equiv.Perm (Fin (q + 2)) → ℝ := fun σ ↦
    ∏ i : Fin q, C_fn i ((σ ⟨i.val, by omega⟩).val + 1) (by omega)
  refine ⟨∑ σ ∈ Finset.univ.filter (fun σ : Equiv.Perm (Fin (q + 2)) ↦ ¬ isTopPair q σ),
    C_perm σ, Finset.sum_nonneg fun σ _ ↦ Finset.prod_nonneg fun i _ ↦ hC_nonneg i _ _,
    fun M hM t ↦ ?_⟩
  have hM_nonneg : (0 : ℝ) ≤ (M : ℝ) := Nat.cast_nonneg M
  have hM_ge_one : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
  let W : Matrix (Fin (q + 2)) (Fin (q + 2)) ℝ :=
    Matrix.of fun i j ↦ iteratedDeriv (j.val + 1) (auxStepCurve q M A) t i
  have hW_lt : ∀ (i : Fin q) (j : Fin (q + 2)),
      W ⟨i.val, by omega⟩ j = iteratedDeriv (j.val + 1) A t i := fun i j ↦ by
    simp only [W, Matrix.of_apply]
    rw [euc_iteratedDeriv_apply ((contDiff_auxStepCurve M hAc).of_le (by simp)) ⟨i.val, by omega⟩ t,
      euc_iteratedDeriv_apply (hAc.of_le (by simp)) i t]
    congr 1; ext s; simp [auxStepCurve, i.isLt]
  have hW_q : ∀ j : Fin (q + 2),
      W ⟨q, by omega⟩ j =
        iteratedDeriv (j.val + 1) (fun x ↦ Real.cos ((M : ℝ) * x)) t := fun j ↦ by
    simp only [W, Matrix.of_apply]
    rw [euc_iteratedDeriv_apply ((contDiff_auxStepCurve M hAc).of_le (by simp)) ⟨q, by omega⟩ t]
    congr 1; ext s; simp [auxStepCurve]
  have hW_q1 : ∀ j : Fin (q + 2),
      W ⟨q + 1, by omega⟩ j =
        iteratedDeriv (j.val + 1) (fun x ↦ Real.sin ((M : ℝ) * x)) t := fun j ↦ by
    simp only [W, Matrix.of_apply]
    rw [euc_iteratedDeriv_apply ((contDiff_auxStepCurve M hAc).of_le (by simp)) ⟨q + 1, by omega⟩ t]
    congr 1; ext s; have hne1 : ¬ (q + 1 < q) := by omega
    change (if h : (⟨q + 1, by omega⟩ : Fin (q + 2)).val < q then A s ⟨_, h⟩
      else if (⟨q + 1, by omega⟩ : Fin (q + 2)).val = q then Real.cos (M * s)
      else Real.sin (M * s)) = Real.sin (M * s)
    rw [dite_eq_right_of_eq_false (eq_false hne1)]
    exact ite_eq_right (by have hv : (⟨q + 1, by omega⟩ : Fin (q + 2)).val = q + 1 := rfl; omega)
  have hprod_split : ∀ f : Fin (q + 2) → ℝ,
      (∏ i : Fin (q + 2), f i) =
        (∏ i : Fin q, f ⟨i.val, by omega⟩) * (f ⟨q, by omega⟩ * f ⟨q + 1, by omega⟩) := fun f ↦ by
    rw [Fin.prod_univ_castSucc, Fin.prod_univ_castSucc]
    have h1 : (Fin.last q).castSucc = (⟨q, by omega⟩ : Fin (q + 2)) := Fin.ext (by simp)
    have h2 : Fin.last (q + 1) = (⟨q + 1, by omega⟩ : Fin (q + 2)) := Fin.ext (by simp)
    rw [h1, h2, mul_assoc]; congr 1
  rw [wronskian_apply, show (Matrix.of fun i j : Fin (q + 2) ↦
    iteratedDeriv (j.val + 1) (auxStepCurve q M A) t i) = W from rfl,
    ← Matrix.det_transpose, Matrix.det_apply']
  simp only [Matrix.transpose_apply]
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (isTopPair q)]
  have htop_sum :
      (∑ x ∈ Finset.univ.filter (isTopPair q),
        (Equiv.Perm.sign x : ℝ) * ∏ i : Fin (q + 2), W i (x i)) =
      (M : ℝ) ^ (2 * q + 3) * wronskian q A t := by
    rw [Finset.sum_subtype (Finset.univ.filter (isTopPair q))
        (fun x ↦ Finset.mem_filter.trans (and_iff_right (Finset.mem_univ x))),
      ← Equiv.sum_comp (topPairEquiv q), Fintype.sum_prod_type]
    have hterm : ∀ τ : Equiv.Perm (Fin q),
        (∑ b : Bool, (Equiv.Perm.sign (topPairEquiv q (τ, b)).1 : ℝ) *
          ∏ i : Fin (q + 2), W i ((topPairEquiv q (τ, b)).1 i)) =
        (M : ℝ) ^ (2 * q + 3) *
          ((Equiv.Perm.sign τ : ℝ) * ∏ i : Fin q, iteratedDeriv ((τ i).val + 1) A t i) := fun τ ↦ by
      change (∑ b : Bool, (Equiv.Perm.sign (topPairPerm q (τ, b)) : ℝ) *
        ∏ i : Fin (q + 2), W i ((topPairPerm q (τ, b)) i)) = _
      rw [Fintype.sum_bool, sign_topPairPerm q τ false, sign_topPairPerm q τ true]
      simp only [Bool.false_eq_true, ↓reduceIte]; rw [hprod_split, hprod_split]
      have hp1 : (∏ i : Fin q, W ⟨i.val, by omega⟩ (topPairPerm q (τ, false) ⟨i.val, by omega⟩)) =
          ∏ i : Fin q, iteratedDeriv ((τ i).val + 1) A t i :=
        Finset.prod_congr rfl fun i _ ↦ by rw [topPairPerm_lt, hW_lt]
      have hp2 : (∏ i : Fin q, W ⟨i.val, by omega⟩ (topPairPerm q (τ, true) ⟨i.val, by omega⟩)) =
          ∏ i : Fin q, iteratedDeriv ((τ i).val + 1) A t i :=
        Finset.prod_congr rfl fun i _ ↦ by rw [topPairPerm_lt, hW_lt]
      rw [hp1, hp2, topPairPerm_q_false, topPairPerm_q1_false, topPairPerm_q_true,
        topPairPerm_q1_true, hW_q, hW_q1, hW_q, hW_q1]
      change -(Equiv.Perm.sign τ : ℝ) *
          ((∏ i : Fin q, iteratedDeriv ((τ i).val + 1) A t i) *
            (iteratedDeriv (q + 2) (fun x ↦ Real.cos ((M : ℝ) * x)) t *
              iteratedDeriv (q + 1) (fun x ↦ Real.sin ((M : ℝ) * x)) t)) +
        (Equiv.Perm.sign τ : ℝ) *
          ((∏ i : Fin q, iteratedDeriv ((τ i).val + 1) A t i) *
            (iteratedDeriv (q + 1) (fun x ↦ Real.cos ((M : ℝ) * x)) t *
              iteratedDeriv (q + 2) (fun x ↦ Real.sin ((M : ℝ) * x)) t)) = _
      linear_combination ((Equiv.Perm.sign τ : ℝ) *
        ∏ i : Fin q, iteratedDeriv ((τ i).val + 1) A t i) * trig_wronskian_pair (M : ℝ) t q
    rw [Finset.sum_congr rfl fun τ _ ↦ hterm τ, ← Finset.mul_sum]; congr 1
    rw [wronskian_apply, ← Matrix.det_transpose, Matrix.det_apply']
    simp only [Matrix.transpose_apply, Matrix.of_apply]
  rw [htop_sum, add_sub_cancel_left, Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun σ hσ ↦ ?_)
  have hnot : ¬ isTopPair q σ := (Finset.mem_filter.mp hσ).2
  simp only [isTopPair, not_forall, not_lt] at hnot
  obtain ⟨i₀, hi₀⟩ := hnot
  let k₀ : Fin (q + 2) := ⟨i₀.val, by omega⟩
  let k₁ : Fin (q + 2) := ⟨q, by omega⟩
  let k₂ : Fin (q + 2) := ⟨q + 1, by omega⟩
  have hk₀ : q ≤ (σ k₀).val := hi₀
  have hdeg_le : (σ k₁).val + (σ k₂).val ≤ 2 * q := by
    have hlt0 := (σ k₀).isLt; have hlt1 := (σ k₁).isLt; have hlt2 := (σ k₂).isLt
    have hv12 : (σ k₁).val ≠ (σ k₂).val :=
      fun h ↦ absurd (Fin.ext_iff.mp (σ.injective (Fin.ext h))) (by dsimp [k₁, k₂]; omega)
    have hv10 : (σ k₁).val ≠ (σ k₀).val :=
      fun h ↦ absurd (Fin.ext_iff.mp (σ.injective (Fin.ext h))) (by dsimp [k₁, k₀]; omega)
    have hv20 : (σ k₂).val ≠ (σ k₀).val :=
      fun h ↦ absurd (Fin.ext_iff.mp (σ.injective (Fin.ext h))) (by dsimp [k₂, k₀]; omega)
    omega
  rw [hprod_split, abs_mul, abs_mul]
  have hsign : |(Equiv.Perm.sign σ : ℝ)| = 1 := by
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
  rw [hsign, one_mul, abs_mul]
  have htail_le : |W k₁ (σ k₁)| * |W k₂ (σ k₂)| ≤ (M : ℝ) ^ (2 * q + 2) := by
    have hq_abs : |W k₁ (σ k₁)| ≤ (M : ℝ) ^ ((σ k₁).val + 1) := by
      rw [hW_q]; exact abs_iteratedDeriv_cos_mul_le hM_nonneg t _
    have hq1_abs : |W k₂ (σ k₂)| ≤ (M : ℝ) ^ ((σ k₂).val + 1) := by
      rw [hW_q1]; exact abs_iteratedDeriv_sin_mul_le hM_nonneg t _
    refine (mul_le_mul hq_abs hq1_abs (abs_nonneg _) (pow_nonneg hM_nonneg _)).trans ?_
    rw [← pow_add]; exact pow_le_pow_right₀ hM_ge_one (by omega)
  have hhead_le : |∏ i : Fin q, W ⟨i.val, by omega⟩ (σ ⟨i.val, by omega⟩)| ≤ C_perm σ := by
    rw [Finset.abs_prod]; refine Finset.prod_le_prod₀ (fun i _ ↦ abs_nonneg _) fun i _ ↦ ?_
    rw [hW_lt]; exact hC_bound i ((σ ⟨i.val, by omega⟩).val + 1) (by omega) t
  exact mul_le_mul hhead_le htail_le (mul_nonneg (abs_nonneg _) (abs_nonneg _))
    (Finset.prod_nonneg fun i _ ↦ hC_nonneg i _ _)

private lemma exists_auxStepCurve_nondegenerate {q : ℕ}
    {A : ℝ → EuclideanSpace ℝ (Fin q)} (hAc : ContDiff ℝ ∞ A) (hAp : IsPeriodicCurve q A)
    (hAn : ∀ t : ℝ, wronskian q A t ≠ 0) :
    ∃ M : ℕ, 2 ≤ M ∧ ∀ t : ℝ, wronskian (q + 2) (auxStepCurve q M A) t ≠ 0 := by
  obtain ⟨m₀, hm₀_pos, hm₀⟩ := exists_pos_le_abs_wronskian (hAc.of_le (by norm_num)) hAp hAn
  obtain ⟨K, _, hK⟩ := wronskian_auxStepCurve_decomp hAc hAp
  obtain ⟨N, hN⟩ := exists_nat_gt (K / m₀)
  refine ⟨max N 2, le_max_right N 2, fun t ↦ ?_⟩
  set M : ℕ := max N 2
  have hM_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (by omega : 0 < M)
  have hKm : K < (M : ℝ) * m₀ :=
    (div_lt_iff₀ hm₀_pos).mp (lt_of_lt_of_le hN (by exact_mod_cast le_max_left N 2))
  have hrem := hK M (by omega) t
  have htri : (M : ℝ) ^ (2 * q + 3) * |wronskian q A t| - K * (M : ℝ) ^ (2 * q + 2) ≤
      |wronskian (q + 2) (auxStepCurve q M A) t| := by
    have h1 : (M : ℝ) ^ (2 * q + 3) * |wronskian q A t| =
        |(M : ℝ) ^ (2 * q + 3) * wronskian q A t| := by rw [abs_mul, abs_of_pos (pow_pos hM_pos _)]
    have h2 := abs_sub_abs_le_abs_sub
      ((M : ℝ) ^ (2 * q + 3) * wronskian q A t) (wronskian (q + 2) (auxStepCurve q M A) t)
    rw [abs_sub_comm] at h2; linarith
  have hMm : (M : ℝ) * m₀ ≤ (M : ℝ) * |wronskian q A t| :=
    mul_le_mul_of_nonneg_left (hm₀ t) hM_pos.le
  have hmain : (M : ℝ) ^ (2 * q + 2) * ((M : ℝ) * m₀ - K) ≤
      (M : ℝ) ^ (2 * q + 3) * |wronskian q A t| - K * (M : ℝ) ^ (2 * q + 2) := by
    rw [pow_succ' (M : ℝ) (2 * q + 2)]; nlinarith [pow_nonneg hM_pos.le (2 * q + 2), hMm]
  exact abs_pos.mp (by
    have hmul : 0 < (M : ℝ) ^ (2 * q + 2) * ((M : ℝ) * m₀ - K) :=
      mul_pos (pow_pos hM_pos _) (sub_pos.mpr hKm)
    linarith)

/-- Existence of smooth `2π`-periodic nondegenerate curves with vanishing first Fourier harmonic
in every dimension `q ≥ 2`. -/
theorem exists_auxiliary_curve (q : ℕ) (hq : 2 ≤ q) :
    ∃ A : ℝ → EuclideanSpace ℝ (Fin q),
      ContDiff ℝ ∞ A ∧ IsPeriodicCurve q A ∧
      (∀ t : ℝ, wronskian q A t ≠ 0) ∧ ZeroFirstHarmonic q A := by
  induction q using Nat.strong_induction_on with
  | ind q ih =>
    rcases eq_or_lt_of_le hq with rfl | hq2
    · exact ⟨auxCurveTwo, contDiff_auxCurveTwo, periodic_auxCurveTwo,
        fun t ↦ by rw [wronskian_auxCurveTwo]; norm_num, zeroFirstHarmonic_auxCurveTwo⟩
    · rcases eq_or_lt_of_le (by omega : 3 ≤ q) with rfl | hq3
      · exact ⟨auxCurveThree, contDiff_auxCurveThree, periodic_auxCurveThree,
          fun t ↦ ne_of_lt (lt_of_le_of_lt (wronskian_auxCurveThree_le t) (by norm_num)),
          zeroFirstHarmonic_auxCurveThree⟩
      · obtain ⟨q', rfl⟩ : ∃ q', q = q' + 2 := ⟨q - 2, by omega⟩
        obtain ⟨A, hAc, hAp, hAn, hAz⟩ := ih q' (by omega) (by omega)
        obtain ⟨M, hM2, hMn⟩ := exists_auxStepCurve_nondegenerate hAc hAp hAn
        exact ⟨auxStepCurve q' M A, contDiff_auxStepCurve M hAc, periodic_auxStepCurve M hAp,
          hMn, zeroFirstHarmonic_auxStepCurve hM2 hAz⟩

/-! ### Section 3: Lifted Curve and `C^n`-Small One-Turn Perturbations -/

/-- Explicit `2π`-periodic solution `Y(t) = sin t ∫₀ᵗ A(s) cos s ds - cos t ∫₀ᵗ A(s) sin s ds`
to `(D² + 1) Y = A` for a curve `A` with vanishing first harmonic. -/
noncomputable def liftODEPrimitive {q : ℕ} (A : ℝ → EuclideanSpace ℝ (Fin q)) (t : ℝ) :
    EuclideanSpace ℝ (Fin q) :=
  Real.sin t • (∫ s in (0 : ℝ)..t, Real.cos s • A s) -
    Real.cos t • (∫ s in (0 : ℝ)..t, Real.sin s • A s)

theorem liftODEPrimitive_def {q : ℕ} (A : ℝ → EuclideanSpace ℝ (Fin q)) (t : ℝ) :
    liftODEPrimitive A t =
      Real.sin t • (∫ s in (0 : ℝ)..t, Real.cos s • A s) -
        Real.cos t • (∫ s in (0 : ℝ)..t, Real.sin s • A s) := rfl

private lemma contDiff_intervalIntegral_of_contDiff {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] {f : ℝ → E} (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (fun t ↦ ∫ s in (0 : ℝ)..t, f s) := by
  rw [contDiff_infty_iff_deriv]
  refine ⟨fun t ↦ (intervalIntegral.integral_hasDerivAt_right (hf.continuous.intervalIntegrable 0 t)
    (hf.continuous.stronglyMeasurableAtFilter _ _) hf.continuous.continuousAt).differentiableAt, ?_⟩
  have hderiv : deriv (fun t ↦ ∫ s in (0 : ℝ)..t, f s) = f := funext fun t ↦
    (intervalIntegral.integral_hasDerivAt_right (hf.continuous.intervalIntegrable 0 t)
      (hf.continuous.stronglyMeasurableAtFilter _ _) hf.continuous.continuousAt).deriv
  rwa [hderiv]

private lemma contDiff_liftODEPrimitive {q : ℕ} {A : ℝ → EuclideanSpace ℝ (Fin q)}
    (hA : ContDiff ℝ ∞ A) : ContDiff ℝ ∞ (liftODEPrimitive A) :=
  (contDiff_sin.smul (contDiff_intervalIntegral_of_contDiff (contDiff_cos.smul hA))).sub
    (contDiff_cos.smul (contDiff_intervalIntegral_of_contDiff (contDiff_sin.smul hA)))

private lemma hasDerivAt_liftODEPrimitive {q : ℕ} {A : ℝ → EuclideanSpace ℝ (Fin q)}
    (hA : ContDiff ℝ ∞ A) (t : ℝ) :
    HasDerivAt (liftODEPrimitive A)
      (Real.cos t • (∫ s in (0 : ℝ)..t, Real.cos s • A s) +
        Real.sin t • (∫ s in (0 : ℝ)..t, Real.sin s • A s)) t := by
  have hc : Continuous (fun s ↦ Real.cos s • A s) := continuous_cos.smul hA.continuous
  have hs : Continuous (fun s ↦ Real.sin s • A s) := continuous_sin.smul hA.continuous
  have h1 := ((Real.hasDerivAt_sin t).smul (intervalIntegral.integral_hasDerivAt_right
    (hc.intervalIntegrable 0 t) (hc.stronglyMeasurableAtFilter _ _) hc.continuousAt)).fun_sub
    ((Real.hasDerivAt_cos t).smul (intervalIntegral.integral_hasDerivAt_right
      (hs.intervalIntegrable 0 t) (hs.stronglyMeasurableAtFilter _ _) hs.continuousAt))
  convert h1 using 1
  · ext x; simp [liftODEPrimitive]
  · rw [smul_smul, smul_smul, mul_comm (Real.sin t) (Real.cos t)]; module

private lemma iteratedDeriv_two_add_liftODEPrimitive {q : ℕ} {A : ℝ → EuclideanSpace ℝ (Fin q)}
    (hA : ContDiff ℝ ∞ A) (t : ℝ) :
    iteratedDeriv 2 (liftODEPrimitive A) t + liftODEPrimitive A t = A t := by
  let Ic : ℝ → EuclideanSpace ℝ (Fin q) := fun x ↦ ∫ s in (0 : ℝ)..x, Real.cos s • A s
  let Is : ℝ → EuclideanSpace ℝ (Fin q) := fun x ↦ ∫ s in (0 : ℝ)..x, Real.sin s • A s
  let Y' : ℝ → EuclideanSpace ℝ (Fin q) := fun x ↦ Real.cos x • Ic x + Real.sin x • Is x
  have hY1 : iteratedDeriv 1 (liftODEPrimitive A) = Y' :=
    funext fun x ↦ by rw [iteratedDeriv_one]; exact (hasDerivAt_liftODEPrimitive hA x).deriv
  have hc : Continuous (fun s ↦ Real.cos s • A s) := continuous_cos.smul hA.continuous
  have hs : Continuous (fun s ↦ Real.sin s • A s) := continuous_sin.smul hA.continuous
  have hY2 : HasDerivAt Y' (-liftODEPrimitive A t + A t) t := by
    have hci := intervalIntegral.integral_hasDerivAt_right
      (hc.intervalIntegrable 0 t) (hc.stronglyMeasurableAtFilter _ _) hc.continuousAt
    have hsi := intervalIntegral.integral_hasDerivAt_right
      (hs.intervalIntegrable 0 t) (hs.stronglyMeasurableAtFilter _ _) hs.continuousAt
    convert ((Real.hasDerivAt_cos t).smul hci).add ((Real.hasDerivAt_sin t).smul hsi) using 1
    simp only [liftODEPrimitive]
    have htrig : Real.cos t * Real.cos t + Real.sin t * Real.sin t = 1 := by
      nlinarith [Real.sin_sq_add_cos_sq t]
    rw [smul_smul, smul_smul]
    have hsum : (Real.cos t * Real.cos t) • A t + (-Real.sin t) • Ic t +
        ((Real.sin t * Real.sin t) • A t + Real.cos t • Is t) =
        (Real.cos t * Real.cos t + Real.sin t * Real.sin t) • A t -
          (Real.sin t • Ic t - Real.cos t • Is t) := by module
    rw [hsum, htrig, one_smul]; module
  rw [iteratedDeriv_succ, hY1, hY2.deriv]; module

private lemma iteratedDeriv_add_two_liftODEPrimitive {q : ℕ} {A : ℝ → EuclideanSpace ℝ (Fin q)}
    (hA : ContDiff ℝ ∞ A) (k : ℕ) (t : ℝ) :
    iteratedDeriv (k + 2) (liftODEPrimitive A) t + iteratedDeriv k (liftODEPrimitive A) t =
      iteratedDeriv k A t := by
  have hc2 : ContDiff ℝ ∞ (iteratedDeriv 2 (liftODEPrimitive A)) := by
    rw [iteratedDeriv_eq_iterate]; exact ContDiff.iterate_deriv 2 (contDiff_liftODEPrimitive hA)
  have hadd := iteratedDeriv_add ((hc2.of_le (by simp)).contDiffAt (n := k) (x := t))
    (((contDiff_liftODEPrimitive hA).of_le (by simp)).contDiffAt (n := k) (x := t))
  conv_rhs => rw [← funext (iteratedDeriv_two_add_liftODEPrimitive hA)]
  rw [show (fun x ↦ iteratedDeriv 2 (liftODEPrimitive A) x + liftODEPrimitive A x) =
      iteratedDeriv 2 (liftODEPrimitive A) + liftODEPrimitive A from rfl, hadd,
    iteratedDeriv_eq_iterate (n := k + 2), iteratedDeriv_eq_iterate (n := 2),
    Function.iterate_add_apply, ← iteratedDeriv_eq_iterate (n := 2),
    ← iteratedDeriv_eq_iterate (n := k)]

private lemma periodic_liftODEPrimitive {q : ℕ} {A : ℝ → EuclideanSpace ℝ (Fin q)}
    (hAc : ContDiff ℝ ∞ A) (hAp : IsPeriodicCurve q A) (hAz : ZeroFirstHarmonic q A) :
    IsPeriodicCurve q (liftODEPrimitive A) := by
  have hper_int : ∀ g : ℝ → EuclideanSpace ℝ (Fin q),
      Continuous g → Function.Periodic g (2 * Real.pi) →
      (∫ s in (0 : ℝ)..2 * Real.pi, g s) = 0 →
      ∀ t, (∫ s in (0 : ℝ)..t + 2 * Real.pi, g s) = ∫ s in (0 : ℝ)..t, g s := by
    intro g hg_cont hg_per hg_zero t
    rw [← intervalIntegral.integral_add_adjacent_intervals
      (hg_cont.intervalIntegrable 0 (2 * Real.pi))
      (hg_cont.intervalIntegrable (2 * Real.pi) (t + 2 * Real.pi)), hg_zero, zero_add]
    have hshift := intervalIntegral.integral_comp_add_right g (2 * Real.pi) (a := 0) (b := t)
    rw [zero_add] at hshift
    exact hshift.symm.trans (intervalIntegral.integral_congr fun s _ ↦ hg_per s)
  intro t
  have hzero_int : ∀ (w : ℝ → ℝ) (hw : Continuous w),
      (∀ i : Fin q, (∫ s in (0 : ℝ)..2 * Real.pi, A s i * w s) = 0) →
      (∫ s in (0 : ℝ)..2 * Real.pi, w s • A s) = 0 := fun w hw hAz_w ↦ by
    ext i
    let proj : EuclideanSpace ℝ (Fin q) →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin q ↦ ℝ) i
    have hcomm := proj.intervalIntegral_comp_comm (μ := MeasureTheory.volume)
      ((hw.smul hAc.continuous).intervalIntegrable 0 (2 * Real.pi))
    have h0 : (0 : EuclideanSpace ℝ (Fin q)).ofLp i = 0 := rfl
    dsimp [proj] at hcomm; rw [h0, ← hcomm]; simpa [proj, mul_comm] using hAz_w i
  have hc_int : Continuous (fun s ↦ Real.cos s • A s) := continuous_cos.smul hAc.continuous
  have hs_int : Continuous (fun s ↦ Real.sin s • A s) := continuous_sin.smul hAc.continuous
  have hc_eq := hper_int (fun s ↦ Real.cos s • A s) hc_int
    (fun s ↦ by dsimp; rw [Real.cos_add_two_pi, hAp s])
    (hzero_int Real.cos continuous_cos fun i ↦ (hAz i).1) t
  have hs_eq := hper_int (fun s ↦ Real.sin s • A s) hs_int
    (fun s ↦ by dsimp; rw [Real.sin_add_two_pi, hAp s])
    (hzero_int Real.sin continuous_sin fun i ↦ (hAz i).2) t
  simp only [liftODEPrimitive, Real.sin_add_two_pi, Real.cos_add_two_pi, hc_eq, hs_eq]

/-- The lifted perturbation `γ_σ(t) = (sin t, cos t, σ * Y(t))` in `ℝ^(q + 2)`. -/
noncomputable def liftedCurve {q : ℕ} (A : ℝ → EuclideanSpace ℝ (Fin q)) (σ t : ℝ) :
    EuclideanSpace ℝ (Fin (q + 2)) :=
  (WithLp.equiv 2 (Fin (q + 2) → ℝ)).symm fun j : Fin (q + 2) ↦
    if h0 : j.val = 0 then Real.sin t else if h1 : j.val = 1 then Real.cos t
    else σ * liftODEPrimitive A t ⟨j.val - 2, by omega⟩

theorem liftedCurve_def {q : ℕ} (A : ℝ → EuclideanSpace ℝ (Fin q)) (σ t : ℝ) :
    liftedCurve A σ t =
      (WithLp.equiv 2 (Fin (q + 2) → ℝ)).symm fun j : Fin (q + 2) ↦
        if h0 : j.val = 0 then Real.sin t else if h1 : j.val = 1 then Real.cos t
        else σ * liftODEPrimitive A t ⟨j.val - 2, by omega⟩ := rfl

@[simp, grind =]
theorem liftedCurve_apply {q : ℕ} (A : ℝ → EuclideanSpace ℝ (Fin q)) (σ t : ℝ)
    (j : Fin (q + 2)) :
    liftedCurve A σ t j =
      if h0 : j.val = 0 then Real.sin t else if h1 : j.val = 1 then Real.cos t
      else σ * liftODEPrimitive A t ⟨j.val - 2, by omega⟩ := rfl

private lemma contDiff_euc_two_plus {q : ℕ} {f0 f1 : ℝ → ℝ} {g : ℝ → EuclideanSpace ℝ (Fin q)}
    (h0 : ContDiff ℝ ∞ f0) (h1 : ContDiff ℝ ∞ f1) (hg : ContDiff ℝ ∞ g) :
    ContDiff ℝ ∞ (fun t ↦ (WithLp.equiv 2 (Fin (q + 2) → ℝ)).symm fun j : Fin (q + 2) ↦
      if h0' : j.val = 0 then f0 t else if h1' : j.val = 1 then f1 t
      else g t ⟨j.val - 2, by omega⟩) := by
  rw [euc_contDiff_iff]; intro j; split_ifs with h0' h1'
  · exact h0
  · exact h1
  · exact ((contDiff_pi.mp ((PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin q ↦ ℝ)).contDiff.comp hg))
      ⟨j.val - 2, by omega⟩)

private lemma contDiff_liftedCurve {q : ℕ} {A : ℝ → EuclideanSpace ℝ (Fin q)}
    (hA : ContDiff ℝ ∞ A) (σ : ℝ) : ContDiff ℝ ∞ (liftedCurve A σ) :=
  contDiff_euc_two_plus Real.contDiff_sin Real.contDiff_cos
    ((contDiff_const (c := σ)).smul (contDiff_liftODEPrimitive hA))

private lemma periodic_liftedCurve {q : ℕ} {A : ℝ → EuclideanSpace ℝ (Fin q)}
    (hAc : ContDiff ℝ ∞ A) (hAp : IsPeriodicCurve q A) (hAz : ZeroFirstHarmonic q A) (σ : ℝ) :
    IsPeriodicCurve (q + 2) (liftedCurve A σ) := by
  intro t; ext j; simp only [liftedCurve_apply]; split_ifs <;>
    simp [Real.sin_add_two_pi, Real.cos_add_two_pi, periodic_liftODEPrimitive hAc hAp hAz t]

/-- Wronskian identity for `liftedCurve A σ`:
`wronskian (q + 2) (liftedCurve A σ) t = -(σ ^ q) * wronskian q A t`. -/
theorem wronskian_liftedCurve {q : ℕ} {A : ℝ → EuclideanSpace ℝ (Fin q)}
    (hA : ContDiff ℝ ∞ A) (σ t : ℝ) :
    wronskian (q + 2) (liftedCurve A σ) t = -(σ ^ q) * wronskian q A t := by
  have hcoord : ∀ (k : ℕ) (i : Fin (q + 2)),
      iteratedDeriv k (liftedCurve A σ) t i = iteratedDeriv k (fun x ↦ liftedCurve A σ x i) t :=
    fun k i ↦ euc_iteratedDeriv_apply ((contDiff_liftedCurve hA σ).of_le (by simp)) i t
  let W : Matrix (Fin (q + 2)) (Fin (q + 2)) ℝ :=
    Matrix.of fun i j ↦ iteratedDeriv (j.val + 1) (liftedCurve A σ) t i
  let U : Matrix (Fin (q + 2)) (Fin (q + 2)) ℝ :=
    Matrix.of fun i j ↦ if i = j then 1 else if i.val + 2 = j.val then 1 else 0
  have hU_det : Matrix.det U = 1 := by
    rw [Matrix.det_of_isUpperTriangular fun i j (hij : j < i) ↦ by
      have h1 : i ≠ j := ne_of_gt hij
      have h2 : i.val + 2 ≠ j.val := by have : j.val < i.val := hij; omega
      simp [U, h1, h2]]
    simp [U]
  have hWU : ∀ i j : Fin (q + 2),
      (W * U) i j = if h : 2 ≤ j.val then W i j + W i ⟨j.val - 2, by omega⟩ else W i j := by
    intro i j; rw [Matrix.mul_apply]
    have hU_split : ∀ k : Fin (q + 2), W i k * U k j =
        (if k = j then W i k else 0) + (if k.val + 2 = j.val then W i k else 0) := fun k ↦ by
      simp only [U, Matrix.of_apply]
      split_ifs with h1 h2 h3 <;> [ (subst h1; omega); simp; simp; simp ]
    simp_rw [hU_split, Finset.sum_add_distrib, Finset.sum_ite_eq' Finset.univ j]
    simp only [Finset.mem_univ, ↓reduceIte]; split_ifs with hj
    · let j0 : Fin (q + 2) := ⟨j.val - 2, by omega⟩
      have hiff : ∀ k : Fin (q + 2), (k.val + 2 = j.val) ↔ (k = j0) := fun k ↦ by
        simp only [j0, Fin.ext_iff]; omega
      simp_rw [hiff, Finset.sum_ite_eq' Finset.univ j0]; simp [j0]
    · simp [show ∀ k : Fin (q + 2), ¬ (k.val + 2 = j.val) from fun k ↦ by omega]
  let eSum : Fin 2 ⊕ Fin q ≃ Fin (q + 2) :=
    { toFun := Sum.elim (fun i ↦ ⟨i.val, by omega⟩) (fun i ↦ ⟨i.val + 2, by omega⟩)
      invFun := fun j ↦ if h : j.val < 2 then Sum.inl ⟨j.val, h⟩ else Sum.inr ⟨j.val - 2, by omega⟩
      left_inv := fun x ↦ by
        rcases x with i | i
        · simp [i.isLt]
        · dsimp; exact congrArg Sum.inr (Fin.ext (Nat.add_sub_cancel i.val 2))
      right_inv := fun j ↦ by
        by_cases h : j.val < 2
        · dsimp; rw [dite_eq_left_of_eq_true (eq_true h)]; rfl
        · dsimp; rw [dite_eq_right_of_eq_false (eq_false h)]
          exact Fin.ext (Nat.sub_add_cancel (by omega)) }
  let M₂ : Matrix (Fin 2) (Fin 2) ℝ := !![Real.cos t, -Real.sin t; -Real.sin t, -Real.cos t]
  let C : Matrix (Fin q) (Fin 2) ℝ := Matrix.of fun i j ↦ W ⟨i.val + 2, by omega⟩ ⟨j.val, by omega⟩
  let D : Matrix (Fin q) (Fin q) ℝ :=
    σ • Matrix.of fun i j : Fin q ↦ iteratedDeriv (j.val + 1) A t i
  have h0_deriv : ∀ k, iteratedDeriv k (fun x ↦ liftedCurve A σ x ⟨0, by omega⟩) t =
      iteratedDeriv k Real.sin t :=
    fun k ↦ congrArg (fun f : ℝ → ℝ ↦ iteratedDeriv k f t) (funext fun x ↦ by simp)
  have h1_deriv : ∀ k, iteratedDeriv k (fun x ↦ liftedCurve A σ x ⟨1, by omega⟩) t =
      iteratedDeriv k Real.cos t :=
    fun k ↦ congrArg (fun f : ℝ → ℝ ↦ iteratedDeriv k f t) (funext fun x ↦ by simp)
  have htail_deriv : ∀ (i : Fin q) (k : ℕ),
      iteratedDeriv k (fun x ↦ liftedCurve A σ x ⟨i.val + 2, by omega⟩) t =
        σ * iteratedDeriv k (fun x ↦ liftODEPrimitive A x i) t := fun i k ↦ by
    have hfn : (fun x ↦ liftedCurve A σ x ⟨i.val + 2, by omega⟩) =
        fun x ↦ σ * liftODEPrimitive A x i := funext fun x ↦ by
      simp only [liftedCurve_apply]
      rw [dite_eq_right_of_eq_false (eq_false (by simp)),
        dite_eq_right_of_eq_false (eq_false (by simp))]; rfl
    rw [hfn, iteratedDeriv_const_mul_field]
  have hsin_eq : ∀ k,
      iteratedDeriv (k + 2) Real.sin t + iteratedDeriv k Real.sin t = 0 := fun k ↦ by
    have hs1 := congrFun (iteratedDeriv_succ_sin_mul 1 (k + 1)) t
    have hc1 := congrFun (iteratedDeriv_succ_cos_mul 1 k) t
    simp only [one_mul, neg_mul] at hs1 hc1; rw [hs1, hc1]; ring
  have hcos_eq : ∀ k,
      iteratedDeriv (k + 2) Real.cos t + iteratedDeriv k Real.cos t = 0 := fun k ↦ by
    have hc1 := congrFun (iteratedDeriv_succ_cos_mul 1 (k + 1)) t
    have hs1 := congrFun (iteratedDeriv_succ_sin_mul 1 k) t
    simp only [one_mul, neg_mul] at hc1 hs1; rw [hc1, hs1]; ring
  have hblock : Matrix.reindex eSum.symm eSum.symm (W * U) = Matrix.fromBlocks M₂ 0 C D := by
    ext a b; rcases a with i2 | iq <;> rcases b with j2 | jq <;>
      simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.fromBlocks_apply₁₁,
        Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂,
        Matrix.zero_apply, eSum]
    · change (W * U) ⟨i2.val, by omega⟩ ⟨j2.val, by omega⟩ = M₂ i2 j2
      rw [hWU, dite_eq_right_of_eq_false (eq_false (by simp; omega))]
      fin_cases i2 <;> fin_cases j2 <;> simp only [W, Matrix.of_apply, zero_add, Nat.reduceAdd, M₂]
      · rw [hcoord 1 ⟨0, by omega⟩, h0_deriv 1, iteratedDeriv_one_eq Real.hasDerivAt_sin]; simp
      · rw [hcoord 2 ⟨0, by omega⟩, h0_deriv 2,
          iteratedDeriv_two_eq Real.hasDerivAt_sin Real.hasDerivAt_cos]; simp
      · rw [hcoord 1 ⟨1, by omega⟩, h1_deriv 1, iteratedDeriv_one_eq Real.hasDerivAt_cos]; simp
      · rw [hcoord 2 ⟨1, by omega⟩, h1_deriv 2,
          iteratedDeriv_two_eq Real.hasDerivAt_cos (fun x ↦ (Real.hasDerivAt_sin x).neg)]; simp
    · change (W * U) ⟨i2.val, by omega⟩ ⟨jq.val + 2, by omega⟩ = 0
      rw [hWU, dite_eq_left_of_eq_true (eq_true (by simp))]
      simp only [W, Matrix.of_apply, Nat.add_sub_cancel]; fin_cases i2
      · change (iteratedDeriv (jq.val + 2 + 1) (liftedCurve A σ) t).ofLp ⟨0, by omega⟩ +
            (iteratedDeriv (jq.val + 1) (liftedCurve A σ) t).ofLp ⟨0, by omega⟩ = 0
        rw [hcoord (jq.val + 2 + 1) ⟨0, by omega⟩, hcoord (jq.val + 1) ⟨0, by omega⟩,
          h0_deriv (jq.val + 2 + 1), h0_deriv (jq.val + 1),
          show jq.val + 2 + 1 = (jq.val + 1) + 2 by ring, hsin_eq (jq.val + 1)]
      · change (iteratedDeriv (jq.val + 2 + 1) (liftedCurve A σ) t).ofLp ⟨1, by omega⟩ +
            (iteratedDeriv (jq.val + 1) (liftedCurve A σ) t).ofLp ⟨1, by omega⟩ = 0
        rw [hcoord (jq.val + 2 + 1) ⟨1, by omega⟩, hcoord (jq.val + 1) ⟨1, by omega⟩,
          h1_deriv (jq.val + 2 + 1), h1_deriv (jq.val + 1),
          show jq.val + 2 + 1 = (jq.val + 1) + 2 by ring, hcos_eq (jq.val + 1)]
    · change (W * U) ⟨iq.val + 2, by omega⟩ ⟨j2.val, by omega⟩ = C iq j2
      rw [hWU, dite_eq_right_of_eq_false (eq_false (by simp; omega))]; rfl
    · change (W * U) ⟨iq.val + 2, by omega⟩ ⟨jq.val + 2, by omega⟩ = D iq jq
      rw [hWU, dite_eq_left_of_eq_true (eq_true (by simp))]
      simp only [W, D, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul, Nat.add_sub_cancel]
      rw [hcoord (jq.val + 2 + 1) ⟨iq.val + 2, by omega⟩,
        hcoord (jq.val + 1) ⟨iq.val + 2, by omega⟩,
        htail_deriv iq (jq.val + 2 + 1), htail_deriv iq (jq.val + 1),
        show jq.val + 2 + 1 = (jq.val + 1) + 2 by ring, ← mul_add,
        ← euc_iteratedDeriv_apply ((contDiff_liftODEPrimitive hA).of_le (by simp)) iq t,
        ← euc_iteratedDeriv_apply ((contDiff_liftODEPrimitive hA).of_le (by simp)) iq t]
      exact congrArg (fun v : EuclideanSpace ℝ (Fin q) ↦ σ * v iq)
        (iteratedDeriv_add_two_liftODEPrimitive hA (jq.val + 1) t)
  conv_lhs => rw [wronskian_apply]
  change Matrix.det W = -(σ ^ q) * wronskian q A t
  have hM2 : Matrix.det M₂ = -1 := by
    rw [Matrix.det_fin_two]; simp [M₂]; nlinarith [Real.sin_sq_add_cos_sq t]
  rw [show Matrix.det W = Matrix.det (Matrix.reindex eSum.symm eSum.symm (W * U)) by
    rw [Matrix.det_reindex_self, Matrix.det_mul, hU_det, mul_one],
    hblock, Matrix.det_fromBlocks_zero₁₂, hM2,
    show Matrix.det D = σ ^ q * wronskian q A t by
      rw [Matrix.det_smul, Fintype.card_fin, wronskian_apply]]
  ring

private noncomputable def liftTail {q : ℕ} (A : ℝ → EuclideanSpace ℝ (Fin q)) (t : ℝ) :
    EuclideanSpace ℝ (Fin (q + 2)) :=
  (WithLp.equiv 2 (Fin (q + 2) → ℝ)).symm fun j : Fin (q + 2) ↦
    if h0 : j.val = 0 then 0 else if h1 : j.val = 1 then 0
    else liftODEPrimitive A t ⟨j.val - 2, by omega⟩

private lemma contDiff_liftTail {q : ℕ} {A : ℝ → EuclideanSpace ℝ (Fin q)}
    (hA : ContDiff ℝ ∞ A) : ContDiff ℝ ∞ (liftTail A) :=
  contDiff_euc_two_plus (contDiff_const (c := (0 : ℝ))) (contDiff_const (c := (0 : ℝ)))
    (contDiff_liftODEPrimitive hA)

private lemma periodic_liftTail {q : ℕ} {A : ℝ → EuclideanSpace ℝ (Fin q)}
    (hAc : ContDiff ℝ ∞ A) (hAp : IsPeriodicCurve q A) (hAz : ZeroFirstHarmonic q A) :
    IsPeriodicCurve (q + 2) (liftTail A) := fun t ↦ by
  ext j; simp only [liftTail, withLp_symm_apply]; split_ifs <;>
    simp [periodic_liftODEPrimitive hAc hAp hAz t]

private lemma liftedCurve_sub_coveredCircle {q : ℕ} (A : ℝ → EuclideanSpace ℝ (Fin q)) (σ t : ℝ) :
    liftedCurve A σ t - coveredCircle (q + 2) 1 t = σ • liftTail A t := by
  ext j; simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, liftedCurve_apply,
    coveredCircle_apply, liftTail, withLp_symm_apply, Nat.cast_one, one_mul]; split_ifs <;> ring

private lemma contDiff_coveredCircle (n m : ℕ) : ContDiff ℝ ∞ (coveredCircle n m) := by
  rw [show coveredCircle n m = fun t ↦ (WithLp.equiv 2 (Fin n → ℝ)).symm fun j : Fin n ↦
    if j.val = 0 then Real.sin (m * t) else if j.val = 1 then Real.cos (m * t) else 0 from rfl,
    euc_contDiff_iff]
  intro j; split_ifs <;> fun_prop

/-- For every `n ≥ 4` and `δ > 0`, choosing `σ > 0` sufficiently small yields a closed smooth
nondegenerate curve within `δ` of `coveredCircle n 1` in the `C^n` norm. -/
theorem prop_Cn_lift (n : ℕ) (hn : 4 ≤ n) (δ : ℝ) (hδ : 0 < δ) :
    ∃ γ : ℝ → EuclideanSpace ℝ (Fin n),
      IsNondegenerateCurve n γ ∧
      ∀ k : ℕ, k ≤ n → ∀ t : ℝ,
        ‖iteratedDeriv k γ t - iteratedDeriv k (coveredCircle n 1) t‖ < δ := by
  obtain ⟨q, rfl⟩ : ∃ q, n = q + 2 := ⟨n - 2, by omega⟩
  obtain ⟨A, hAc, hAp, hAn, hAz⟩ := exists_auxiliary_curve q (by omega)
  have htail : ∀ k, ∃ C, 0 ≤ C ∧ ∀ t, ‖iteratedDeriv k (liftTail A) t‖ ≤ C := fun k ↦ by
    obtain ⟨t₀, _, ht₀⟩ := isCompact_Icc.exists_isMaxOn (Set.nonempty_Icc.mpr Real.two_pi_pos.le)
      (continuous_norm.comp ((contDiff_liftTail hAc).continuous_iteratedDeriv k
        (by simp))).continuousOn
    exact ⟨‖iteratedDeriv k (liftTail A) t₀‖, norm_nonneg _, fun t ↦ by
      obtain ⟨s, hs, hts⟩ :=
        (periodic_iteratedDeriv (periodic_liftTail hAc hAp hAz) k).exists_mem_Ico₀ Real.two_pi_pos t
      rw [hts]; exact ht₀ (Set.Ico_subset_Icc_self hs)⟩
  choose C_fn hC_nonneg hC_bound using htail
  let M : ℝ := ∑ k ∈ Finset.range (q + 3), C_fn k; let σ : ℝ := δ / (2 * (M + 1))
  have hM : 0 ≤ M := Finset.sum_nonneg fun k _ ↦ hC_nonneg k
  have hσ : 0 < σ := div_pos hδ (by linarith)
  refine ⟨liftedCurve A σ, ⟨(contDiff_liftedCurve hAc σ).of_le (by simp),
    periodic_liftedCurve hAc hAp hAz σ, fun t ↦ ?_⟩, fun k hk t ↦ ?_⟩
  · rw [wronskian_liftedCurve hAc σ t]
    exact mul_ne_zero (neg_ne_zero.mpr (pow_ne_zero q hσ.ne')) (hAn t)
  · have hsub : iteratedDeriv k (liftedCurve A σ) t -
        iteratedDeriv k (coveredCircle (q + 2) 1) t = σ • iteratedDeriv k (liftTail A) t := by
      rw [← iteratedDeriv_sub ((contDiff_liftedCurve hAc σ).of_le (by simp)).contDiffAt
        ((contDiff_coveredCircle (q + 2) 1).of_le (by simp)).contDiffAt (n := k) (x := t),
        show iteratedDeriv k (liftedCurve A σ - coveredCircle (q + 2) 1) t =
          iteratedDeriv k (fun x ↦ σ • liftTail A x) t from
          congrArg (fun f ↦ iteratedDeriv k f t) (funext (liftedCurve_sub_coveredCircle A σ))]
      exact congrFun (clm_iteratedDeriv
        (σ • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin (q + 2)))) k
        ((contDiff_liftTail hAc).of_le (by simp))) t
    have hnorm : ‖iteratedDeriv k (liftTail A) t‖ ≤ M := (hC_bound k t).trans
      (Finset.single_le_sum (fun j _ ↦ hC_nonneg j) (Finset.mem_range.mpr (by omega)))
    have h1 : σ * ‖iteratedDeriv k (liftTail A) t‖ ≤ σ * M := mul_le_mul_of_nonneg_left hnorm hσ.le
    have h2 : σ * (M + 1) = δ / 2 := by simp only [σ]; field_simp
    rw [hsub, norm_smul, Real.norm_of_nonneg hσ.le]; nlinarith [half_lt_self hδ]

private lemma wronskian_coveredCircle_two (t : ℝ) : wronskian 2 (coveredCircle 2 1) t = -1 := by
  have ed := fun k i ↦
    euc_iteratedDeriv_apply ((contDiff_coveredCircle 2 1).of_le (by simp)) i t (k := k)
  rw [wronskian_apply, Matrix.det_fin_two]
  simp only [Matrix.of_apply, Fin.val_zero, Fin.val_one, zero_add, Nat.reduceAdd]
  change iteratedDeriv 1 (coveredCircle 2 1) t ⟨0, by decide⟩ *
      iteratedDeriv 2 (coveredCircle 2 1) t ⟨1, by decide⟩ -
    iteratedDeriv 2 (coveredCircle 2 1) t ⟨0, by decide⟩ *
      iteratedDeriv 1 (coveredCircle 2 1) t ⟨1, by decide⟩ = -1
  rw [ed 1 ⟨0, by decide⟩, ed 2 ⟨1, by decide⟩, ed 2 ⟨0, by decide⟩, ed 1 ⟨1, by decide⟩,
    show (fun s ↦ coveredCircle 2 1 s ⟨0, by decide⟩) = Real.sin from funext fun _ ↦ by simp,
    show (fun s ↦ coveredCircle 2 1 s ⟨1, by decide⟩) = Real.cos from funext fun _ ↦ by simp,
    iteratedDeriv_one_eq Real.hasDerivAt_sin,
    iteratedDeriv_two_eq Real.hasDerivAt_cos (fun x ↦ (Real.hasDerivAt_sin x).neg),
    iteratedDeriv_two_eq Real.hasDerivAt_sin Real.hasDerivAt_cos,
    iteratedDeriv_one_eq Real.hasDerivAt_cos]
  nlinarith [Real.sin_sq_add_cos_sq t]

/-- In dimension `n = 2`, the once-run plane circle is itself nondegenerate, so `k(2) = 1`. -/
theorem thm_Cn_main_two : AdmitsSmallCnNondegenPerturb 2 1 ∧ minPerturbTurns 2 = 1 := by
  have hadm : AdmitsSmallCnNondegenPerturb 2 1 := fun δ hδ ↦
    ⟨coveredCircle 2 1, ⟨(contDiff_coveredCircle 2 1).of_le (by norm_num),
      fun t ↦ by ext j; simp only [coveredCircle_apply, Nat.cast_one, one_mul]; split_ifs <;>
        simp [Real.sin_add_two_pi, Real.cos_add_two_pi],
      fun t ↦ by rw [wronskian_coveredCircle_two t]; norm_num⟩, fun _ _ _ ↦ by simpa using hδ⟩
  exact ⟨hadm, le_antisymm (Nat.sInf_le ⟨le_rfl, hadm⟩)
    (le_csInf ⟨1, le_rfl, hadm⟩ fun _ h ↦ h.1)⟩

/-- In every dimension `n ≥ 4`, the once-run plane circle admits arbitrarily `C^n`-small
nondegenerate perturbations, so `k(n) = 1`. -/
theorem thm_Cn_main_ge_four (n : ℕ) (hn : 4 ≤ n) :
    AdmitsSmallCnNondegenPerturb n 1 ∧ minPerturbTurns n = 1 :=
  ⟨prop_Cn_lift n hn, le_antisymm (Nat.sInf_le ⟨le_rfl, prop_Cn_lift n hn⟩)
    (le_csInf ⟨1, le_rfl, prop_Cn_lift n hn⟩ fun _ h ↦ h.1)⟩

end Papers.arxiv_2606_10606
