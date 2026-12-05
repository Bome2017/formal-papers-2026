module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sujoy Majumder, Abhijit Banerjee, Shantanu
   Panja, Debabrata Pramanik, "Estimates for a Parameterized Hankel Functional of Starlike
   Mappings of Order $\alpha$ and Quasi-Convex Mappings of Type $B$ in Complex Banach Spaces",
   arXiv:2610.33031, https://arxiv.org/abs/2610.33031. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.BanachHolomorphic.Analyticity
public import PaperLib.Analysis.SeveralComplexVariables.Biholomorphism
public import PaperLib.Analysis.UnivalentFunctions.BiUnivalent
public import PaperLib.Analysis.UnivalentFunctions.LogarithmicCoeff
public import PaperLib.Analysis.UnivalentFunctions.Starlike
public import TauCeti.Topology.Algebra.Module.ContinuousLinearMap.Invertible

import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.Normed.Module.HahnBanach
import TauCeti.Analysis.Complex.Conformal.ImageSimplyConnected
import TauCeti.Analysis.Complex.Conformal.Inverse.Function

/-!
# Definitions, Support Functionals, Mapping Classes, and Radial Calculus

Foundational definitions and analytic infrastructure under standard Lean axioms for
parameterized second Hankel functionals, Hahn–Banach support functionals on complex normed spaces
and the $\ell^\infty$ polydisk, starlike mappings of order $\alpha$, convex and quasi-convex
mappings of type $B$ on the open unit ball $\mathbb{B}$, higher-dimensional Hankel functionals,
radial Fréchet derivative identities, and one-dimensional radial lifts.

## Main declarations

- `Papers.arxiv_2610_33031.paramHankel22`, `Papers.arxiv_2610_33031.hankel22`:
  parameterized second Hankel functional $H_{2,2}^\mu(f) = \mu a_2 a_4 - a_3^2$ and classical
  Hankel determinant $H_{2,2}(f) = a_2 a_4 - a_3^2$.
- `Papers.arxiv_2610_33031.supportFunctionals`, `Papers.arxiv_2610_33031.polydiskCoordSupport`,
  `Papers.arxiv_2610_33031.mem_supportFunctionals_pi_iff`:
  unit-norm support functionals $T(z)$ and convex-combination characterization on
  $(\mathbb{C}^n, \|\cdot\|_\infty)$.
- `Papers.arxiv_2610_33031.IsNormalizedHolomorphicBall`,
  `Papers.arxiv_2610_33031.IsNormalizedLocallyBiholomorphic`,
  `Papers.arxiv_2610_33031.IsNormalizedBiholomorphic`,
  `Papers.arxiv_2610_33031.IsPfaltzgraffClassM`,
  `Papers.arxiv_2610_33031.IsGeometricStarlikeBall`,
  `Papers.arxiv_2610_33031.IsStarlikeOfOrderBall`,
  `Papers.arxiv_2610_33031.IsConvexMappingOn`,
  `Papers.arxiv_2610_33031.IsQuasiConvexTypeBLoc`,
  `Papers.arxiv_2610_33031.IsQuasiConvexTypeB`:
  normalized mapping classes on $\mathbb{B}$ and one-dimensional bridges to `Complex.IsSchlicht`,
  `Complex.IsStarlikeOfOrder`, and `Complex.IsConvexAnalytic`.
- `Papers.arxiv_2610_33031.banachHankel22`, `Papers.arxiv_2610_33031.polydiskHankelVec`,
  `Papers.arxiv_2610_33031.fderiv_smul_id_apply`,
  `Papers.arxiv_2610_33031.fderiv_smul_id_apply_self`,
  `Papers.arxiv_2610_33031.inverse_fderiv_smul_id_apply_self`,
  `Papers.arxiv_2610_33031.inverse_fderiv_smul_id_apply_smul`,
  `Papers.arxiv_2610_33031.iteratedFDeriv_smul_id_zero`,
  `Papers.arxiv_2610_33031.supportFunctional_iteratedFDeriv_smul_id_zero`,
  `Papers.arxiv_2610_33031.banachHankel22_smul_id`,
  `Papers.arxiv_2610_33031.polydiskHankelVec_smul_id`,
  `Papers.arxiv_2610_33031.radialLift`,
  `Papers.arxiv_2610_33031.isNormalizedBiholomorphic_radialLift`,
  `Papers.arxiv_2610_33031.isStarlikeOfOrderBall_radialLift`,
  `Papers.arxiv_2610_33031.isQuasiConvexTypeB_radialLift`:
  higher-dimensional Hankel functionals, radial Fréchet calculus for $F(w) = f(w) w$, and global
  radial lift theorems from the unit disk to arbitrary complex Banach spaces.

## Source correspondence

In `Majumder+Banerjee+Panja+Pramanik_5__1_.tex`:
- Section 1 (`\label{eq1}`–`\label{eq3}`): `paramHankel22`, `hankel22`, `supportFunctionals`,
  `polydiskCoordSupport`, `mem_supportFunctionals_pi_iff`, `IsNormalizedHolomorphicBall`,
  `IsNormalizedLocallyBiholomorphic`, `IsNormalizedBiholomorphic`, `IsPfaltzgraffClassM`,
  `forall_mem_supportFunctionals_re_pos_pi_iff`.
- Section 2:
  `IsGeometricStarlikeBall`, `IsStarlikeOfOrderBall`, `isStarlikeOfOrderBall_complex_iff`,
  `banachHankel22`, `polydiskHankelVec`, `fderiv_smul_id_apply`, `fderiv_smul_id_apply_self`,
  `inverse_fderiv_smul_id_apply_self`, `inverse_fderiv_smul_id_apply_smul`,
  `iteratedFDeriv_smul_id_zero`, `supportFunctional_iteratedFDeriv_smul_id_zero`,
  `banachHankel22_smul_id`, `polydiskHankelVec_smul_id`, `radialLift`,
  `isNormalizedBiholomorphic_radialLift`, `isStarlikeOfOrderBall_radialLift`.
- Section 3:
  `IsConvexMappingOn`, `IsQuasiConvexTypeBLoc`, `IsQuasiConvexTypeB`,
  `isQuasiConvexTypeB_complex_iff`, `iteratedFDeriv_two_smul_id_diag_add_fderiv`,
  `isQuasiConvexTypeB_radialLift`.

## Formalization Notes

None.
-/

public section

open Filter Function Metric Set
open scoped BigOperators ContDiff Topology

namespace Papers.arxiv_2610_33031

/-! ### Part 1: One-dimensional Hankel functionals -/

/-- The parameterized second Hankel functional $H_{2,2}^\mu(f) = \mu a_2 a_4 - a_3^2$ of `f : ℂ → ℂ`
in terms of Maclaurin coefficients `Complex.taylorCoeffZero f n`. -/
noncomputable def paramHankel22 (μ : ℝ) (f : ℂ → ℂ) : ℂ :=
  (μ : ℂ) * Complex.taylorCoeffZero f 2 * Complex.taylorCoeffZero f 4 -
    (Complex.taylorCoeffZero f 3) ^ 2

/-- Definitional formula for `paramHankel22`. -/
theorem paramHankel22_def (μ : ℝ) (f : ℂ → ℂ) :
    paramHankel22 μ f = (μ : ℂ) * Complex.taylorCoeffZero f 2 * Complex.taylorCoeffZero f 4 -
      (Complex.taylorCoeffZero f 3) ^ 2 := by rfl

/-- The classical second Hankel determinant $H_{2,2}(f) = a_2 a_4 - a_3^2$ of `f : ℂ → ℂ`. -/
noncomputable def hankel22 (f : ℂ → ℂ) : ℂ :=
  Complex.taylorCoeffZero f 2 * Complex.taylorCoeffZero f 4 - (Complex.taylorCoeffZero f 3) ^ 2

/-- Definitional formula for `hankel22`. -/
theorem hankel22_def (f : ℂ → ℂ) :
    hankel22 f = Complex.taylorCoeffZero f 2 * Complex.taylorCoeffZero f 4 -
      (Complex.taylorCoeffZero f 3) ^ 2 := by rfl

/-- At `μ = 1`, `paramHankel22` coincides with `hankel22`. -/
@[simp, grind =]
theorem paramHankel22_one (f : ℂ → ℂ) : paramHankel22 1 f = hankel22 f := by
  simp [paramHankel22_def, hankel22_def]

/-- At `μ = 0`, `paramHankel22 0 f` equals `-(Complex.taylorCoeffZero f 3) ^ 2`. -/
@[simp, grind =]
theorem paramHankel22_zero (f : ℂ → ℂ) :
    paramHankel22 0 f = -(Complex.taylorCoeffZero f 3) ^ 2 := by
  simp [paramHankel22_def]

/-- The classical second Hankel determinant vanishes on `id`. -/
@[simp, grind =]
theorem hankel22_id : hankel22 id = 0 := by
  have hd : deriv (id : ℂ → ℂ) = fun _ ↦ 1 := funext deriv_id
  have hk (k : ℕ) : iteratedDeriv (k + 2) (id : ℂ → ℂ) 0 = 0 := by
    rw [show k + 2 = (k + 1) + 1 from rfl, iteratedDeriv_succ', hd, iteratedDeriv_const]; simp
  simp [hankel22_def, Complex.taylorCoeffZero_two, Complex.taylorCoeffZero_three,
    Complex.taylorCoeffZero_four, hk 0, hk 1, hk 2]

/-! ### Part 2: Support functionals on complex normed spaces and the $\ell^\infty$ polydisk -/

section SupportFunctionals

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]

/-- The set $T(z) = \{l \in L(X, \mathbb{C}) : l(z) = \|z\|,\; \|l\| = 1\}$ of unit-norm continuous
complex-linear support functionals at `z : X`. -/
def supportFunctionals (z : X) : Set (X →L[ℂ] ℂ) :=
  {l : X →L[ℂ] ℂ | l z = (‖z‖ : ℂ) ∧ ‖l‖ = 1}

/-- Definitional formula for `supportFunctionals`. -/
theorem supportFunctionals_def (z : X) :
    supportFunctionals z = {l : X →L[ℂ] ℂ | l z = (‖z‖ : ℂ) ∧ ‖l‖ = 1} := by rfl

/-- Membership characterization for `supportFunctionals`. -/
@[simp, grind =]
theorem mem_supportFunctionals_iff {z : X} {l : X →L[ℂ] ℂ} :
    l ∈ supportFunctionals z ↔ l z = (‖z‖ : ℂ) ∧ ‖l‖ = 1 := by rfl

private lemma mem_supportFunctionals_of_bound {z : X} (hz : z ≠ 0) {l : X →L[ℂ] ℂ}
    (hlz : l z = (‖z‖ : ℂ)) (hle : ∀ w : X, ‖l w‖ ≤ ‖w‖) :
    l ∈ supportFunctionals z := by
  refine ⟨hlz, le_antisymm (l.opNorm_le_bound zero_le_one fun w ↦ by simpa using hle w) ?_⟩
  refine (le_mul_iff_one_le_left (norm_pos_iff.mpr hz)).mp ?_
  calc ‖z‖ = ‖l z‖ := by rw [hlz]; simp
    _ ≤ ‖l‖ * ‖z‖ := l.le_opNorm z

/-- Hahn–Banach nonemptiness: for every nonzero `z : X`, `supportFunctionals z` is nonempty. -/
theorem supportFunctionals_nonempty {z : X} (hz : z ≠ 0) : (supportFunctionals z).Nonempty := by
  obtain ⟨l, hlnorm, hlz⟩ := exists_dual_vector ℂ z (norm_ne_zero_iff.mpr hz)
  exact ⟨l, hlz, hlnorm⟩

/-- Phase-rotation covariance of support functionals: if `l ∈ supportFunctionals z` and `ζ ≠ 0`,
then `((‖ζ‖ : ℂ) / ζ) • l ∈ supportFunctionals (ζ • z)`. -/
theorem smul_mem_supportFunctionals {z : X} {l : X →L[ℂ] ℂ} (hl : l ∈ supportFunctionals z)
    {ζ : ℂ} (hζ : ζ ≠ 0) : ((‖ζ‖ : ℂ) / ζ) • l ∈ supportFunctionals (ζ • z) := by
  have hc : ‖(‖ζ‖ : ℂ) / ζ‖ = 1 := by
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg ζ),
      div_self (norm_ne_zero_iff.mpr hζ)]
  refine ⟨?_, by rw [norm_smul, hc, hl.2, mul_one]⟩
  rw [smul_apply, map_smul, hl.1, smul_eq_mul, smul_eq_mul, norm_smul, Complex.ofReal_mul]
  field_simp [hζ]

/-- Positive-ray invariance of support functionals: for `‖u‖ = 1` and `0 < r`, support functionals
at `(r : ℂ) • u` coincide with support functionals at `u`. -/
theorem mem_supportFunctionals_smul_pos {u : X} (hu : ‖u‖ = 1) {r : ℝ} (hr : 0 < r)
    {l : X →L[ℂ] ℂ} : l ∈ supportFunctionals ((r : ℂ) • u) ↔ l ∈ supportFunctionals u := by
  have hr_ne : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr.ne'
  simp only [mem_supportFunctionals_iff, map_smul, smul_eq_mul, norm_smul, Complex.norm_real,
    Real.norm_of_nonneg hr.le, hu, mul_one, Complex.ofReal_one, mul_eq_left₀ hr_ne]

/-- On `ℂ`, the unique support functional at `z ≠ 0` is multiplication by `(‖z‖ : ℂ) / z`. -/
theorem mem_supportFunctionals_complex_iff {z : ℂ} (hz : z ≠ 0) {l : ℂ →L[ℂ] ℂ} :
    l ∈ supportFunctionals z ↔ ∀ w : ℂ, l w = ((‖z‖ : ℂ) / z) * w := by
  constructor
  · intro hl w
    conv_lhs => rw [show w = (w / z) • z by rw [smul_eq_mul, div_mul_cancel₀ _ hz]]
    rw [map_smul, hl.1, smul_eq_mul]; ring
  · intro hl
    refine mem_supportFunctionals_of_bound hz (by rw [hl z, div_mul_cancel₀ _ hz]) fun w ↦ ?_
    rw [hl w, norm_mul, norm_div, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg z),
      div_self (norm_ne_zero_iff.mpr hz), one_mul]

/-- The `k`-th coordinate extreme support functional `w ↦ (conj (z k) / ‖z‖) * w k` on
`(Fin n → ℂ)` equipped with the supremum norm. -/
noncomputable def polydiskCoordSupport {n : ℕ} (z : Fin n → ℂ) (k : Fin n) :
    (Fin n → ℂ) →L[ℂ] ℂ :=
  (starRingEnd ℂ (z k) / (‖z‖ : ℂ)) • ContinuousLinearMap.proj k

/-- Definitional formula for `polydiskCoordSupport`. -/
theorem polydiskCoordSupport_def {n : ℕ} (z : Fin n → ℂ) (k : Fin n) :
    polydiskCoordSupport z k = (starRingEnd ℂ (z k) / (‖z‖ : ℂ)) • ContinuousLinearMap.proj k := by
  rfl

/-- Pointwise evaluation of `polydiskCoordSupport`. -/
@[simp, grind =]
theorem polydiskCoordSupport_apply {n : ℕ} (z : Fin n → ℂ) (k : Fin n) (w : Fin n → ℂ) :
    polydiskCoordSupport z k w = (starRingEnd ℂ (z k) / (‖z‖ : ℂ)) * w k := by
  simp [polydiskCoordSupport_def]

/-- Whenever `z ≠ 0` and `‖z‖ = ‖z k‖`, `polydiskCoordSupport z k` belongs to
`supportFunctionals z`. -/
theorem polydiskCoordSupport_mem_supportFunctionals {n : ℕ} {z : Fin n → ℂ} (hz : z ≠ 0)
    {k : Fin n} (hk : ‖z‖ = ‖z k‖) : polydiskCoordSupport z k ∈ supportFunctionals z := by
  have hz_pos : 0 < ‖z‖ := norm_pos_iff.mpr hz
  have hz_cne : (‖z‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hz_pos.ne'
  refine mem_supportFunctionals_of_bound hz ?_ fun w ↦ ?_
  · rw [polydiskCoordSupport_apply, div_mul_eq_mul_div, mul_comm (starRingEnd ℂ (z k)),
      Complex.mul_conj, Complex.normSq_eq_norm_sq, ← hk]
    push_cast; rw [sq, mul_div_cancel_right₀ _ hz_cne]
  · rw [polydiskCoordSupport_apply, norm_mul, norm_div, RCLike.norm_conj, Complex.norm_real,
      Real.norm_of_nonneg hz_pos.le, ← hk, div_self hz_pos.ne', one_mul]
    exact norm_le_pi_norm w k

private lemma eq_ofReal_norm_of_re_eq_norm {ζ : ℂ} (h : ζ.re = ‖ζ‖) : ζ = (‖ζ‖ : ℂ) := by
  have hsq : ζ.re ^ 2 + ζ.im ^ 2 = ζ.re ^ 2 := by
    calc ζ.re ^ 2 + ζ.im ^ 2 = Complex.normSq ζ := by rw [Complex.normSq_apply]; ring
      _ = ‖ζ‖ ^ 2 := Complex.normSq_eq_norm_sq ζ
      _ = ζ.re ^ 2 := by rw [← h]
  exact Complex.ext (by simp [h]) (by simp [sq_eq_zero_iff.mp (by linarith : ζ.im ^ 2 = 0)])

/-- Convex-combination characterization of support functionals on $(\mathbb{C}^n, \|\cdot\|_\infty)$
for `z ≠ 0`: `l ∈ supportFunctionals z` iff `l` is a convex combination of coordinate support
functionals across indices `j` attaining `‖z‖ = ‖z j‖`. -/
theorem mem_supportFunctionals_pi_iff {n : ℕ} {z : Fin n → ℂ} (hz : z ≠ 0)
    {l : (Fin n → ℂ) →L[ℂ] ℂ} :
    l ∈ supportFunctionals z ↔
      ∃ t : Fin n → ℝ, (∀ j, 0 ≤ t j) ∧
        (∑ j ∈ Finset.univ.filter (fun j ↦ ‖z‖ = ‖z j‖), t j = 1) ∧
        ∀ w : Fin n → ℂ, l w =
          ∑ j ∈ Finset.univ.filter (fun j ↦ ‖z‖ = ‖z j‖),
            (t j : ℂ) * (w j * starRingEnd ℂ (z j) / (‖z‖ : ℂ)) := by
  let S : Finset (Fin n) := Finset.univ.filter fun j ↦ ‖z‖ = ‖z j‖
  have hz_pos : 0 < ‖z‖ := norm_pos_iff.mpr hz
  have hz_cne : (‖z‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hz_pos.ne'
  constructor
  · intro hl
    let c : Fin n → ℂ := fun j ↦ l (Pi.single j 1)
    have hlw : ∀ w : Fin n → ℂ, l w = ∑ j : Fin n, w j * c j := fun w ↦ by
      conv_lhs => rw [show w = ∑ j : Fin n, w j • Pi.single j (1 : ℂ) by
        ext k; simp [Finset.sum_apply, Pi.single_apply]]
      rw [map_sum]; exact Finset.sum_congr rfl fun j _ ↦ by rw [map_smul, smul_eq_mul]
    have hsum_c_le : ∑ j : Fin n, ‖c j‖ ≤ 1 := by
      let u : Fin n → ℂ := fun j ↦ if c j = 0 then 0 else starRingEnd ℂ (c j) / (‖c j‖ : ℂ)
      have hu_norm : ‖u‖ ≤ 1 := (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun j ↦ by
        dsimp only [u]; split_ifs with hcj
        · simp
        · rw [norm_div, RCLike.norm_conj, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _),
            div_self (norm_ne_zero_iff.mpr hcj)]
      have hlu : l u = ((∑ j : Fin n, ‖c j‖ : ℝ) : ℂ) := by
        rw [hlw u, Complex.ofReal_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        dsimp only [u]; split_ifs with hcj
        · simp [hcj]
        · have hc_cne : (‖c j‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hcj)
          rw [div_mul_eq_mul_div, mul_comm (starRingEnd ℂ (c j)), Complex.mul_conj,
            Complex.normSq_eq_norm_sq]
          push_cast; rw [sq, mul_div_cancel_right₀ _ hc_cne]
      calc ∑ j : Fin n, ‖c j‖
          = ‖l u‖ := by
            rw [hlu, Complex.norm_real,
              Real.norm_of_nonneg (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)]
        _ ≤ ‖l‖ * ‖u‖ := l.le_opNorm u
        _ ≤ 1 := by rw [hl.2, one_mul]; exact hu_norm
    have hlz_re : ∑ j : Fin n, (z j * c j).re = ‖z‖ := by
      simpa [Complex.re_sum] using congrArg Complex.re (hl.1.symm.trans (hlw z)).symm
    have hchain1 : ∑ j : Fin n, (z j * c j).re ≤ ∑ j : Fin n, ‖z j * c j‖ :=
      Finset.sum_le_sum fun _ _ ↦ Complex.re_le_norm _
    have hchain2 : ∑ j : Fin n, ‖z j * c j‖ ≤ ∑ j : Fin n, ‖z‖ * ‖c j‖ :=
      Finset.sum_le_sum fun j _ ↦ by
        rw [norm_mul]; exact mul_le_mul_of_nonneg_right (norm_le_pi_norm z j) (norm_nonneg _)
    have hchain3 : ∑ j : Fin n, ‖z‖ * ‖c j‖ ≤ ‖z‖ := by
      rw [← Finset.mul_sum]; exact mul_le_of_le_one_right hz_pos.le hsum_c_le
    have hsum_c_eq : ∑ j : Fin n, ‖c j‖ = 1 := by
      have heq : ‖z‖ * ∑ j : Fin n, ‖c j‖ = ‖z‖ := by rw [Finset.mul_sum]; linarith
      nlinarith
    have hsupp_zero : ∀ j : Fin n, j ∉ S → c j = 0 := fun j hjS ↦ by
      have hdiff0 : ∑ i : Fin n, (‖z‖ * ‖c i‖ - ‖z i * c i‖) = 0 := by
        rw [Finset.sum_sub_distrib]; linarith
      have hnn : ∀ i ∈ (Finset.univ : Finset (Fin n)), 0 ≤ ‖z‖ * ‖c i‖ - ‖z i * c i‖ :=
        fun i _ ↦ by
          rw [norm_mul, sub_nonneg]
          exact mul_le_mul_of_nonneg_right (norm_le_pi_norm z i) (norm_nonneg _)
      have hj0 := (Finset.sum_eq_zero_iff_of_nonneg hnn).mp hdiff0 j (Finset.mem_univ j)
      rw [norm_mul, ← sub_mul, mul_eq_zero] at hj0
      exact hj0.elim
        (fun h ↦ False.elim <| hjS <| Finset.mem_filter.mpr ⟨Finset.mem_univ j, sub_eq_zero.mp h⟩)
        norm_eq_zero.mp
    have hre_eq : ∀ j : Fin n, (z j * c j).re = ‖z j * c j‖ := fun j ↦ by
      have hdiff0 : ∑ i : Fin n, (‖z i * c i‖ - (z i * c i).re) = 0 := by
        rw [Finset.sum_sub_distrib]; linarith
      have hnn : ∀ i ∈ (Finset.univ : Finset (Fin n)), 0 ≤ ‖z i * c i‖ - (z i * c i).re :=
        fun _ _ ↦ sub_nonneg.mpr (Complex.re_le_norm _)
      linarith [(Finset.sum_eq_zero_iff_of_nonneg hnn).mp hdiff0 j (Finset.mem_univ j)]
    refine ⟨fun j ↦ ‖c j‖, fun j ↦ norm_nonneg (c j), ?_, fun w ↦ ?_⟩
    · rw [← hsum_c_eq]
      exact Finset.sum_subset (Finset.subset_univ S) fun j _ hjS ↦
        norm_eq_zero.mpr (hsupp_zero j hjS)
    · rw [hlw w, ← Finset.sum_subset (Finset.subset_univ S) fun j _ hjS ↦ by
        rw [hsupp_zero j hjS, mul_zero]]
      refine Finset.sum_congr rfl fun j hjS ↦ ?_
      have hj_norm : ‖z‖ = ‖z j‖ := (Finset.mem_filter.mp hjS).2
      have hprod : z j * c j = (‖z‖ : ℂ) * (‖c j‖ : ℂ) := by
        have h1 := eq_ofReal_norm_of_re_eq_norm (hre_eq j)
        rwa [norm_mul, ← hj_norm, Complex.ofReal_mul] at h1
      have hzj_conj : z j * starRingEnd ℂ (z j) = (‖z‖ : ℂ) ^ 2 := by
        rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, ← hj_norm]; push_cast; rfl
      have hcj_formula : (‖z‖ : ℂ) * c j = (‖c j‖ : ℂ) * starRingEnd ℂ (z j) := by
        apply mul_left_cancel₀ hz_cne
        calc (‖z‖ : ℂ) * ((‖z‖ : ℂ) * c j) = (‖z‖ : ℂ) ^ 2 * c j := by ring
          _ = (z j * starRingEnd ℂ (z j)) * c j := by rw [← hzj_conj]
          _ = (z j * c j) * starRingEnd ℂ (z j) := by ring
          _ = (‖z‖ : ℂ) * ((‖c j‖ : ℂ) * starRingEnd ℂ (z j)) := by rw [hprod]; ring
      apply mul_left_cancel₀ hz_cne
      calc (‖z‖ : ℂ) * (w j * c j)
          = w j * ((‖c j‖ : ℂ) * starRingEnd ℂ (z j)) := by rw [← hcj_formula]; ring
        _ = (‖z‖ : ℂ) * ((‖c j‖ : ℂ) * (w j * starRingEnd ℂ (z j) / (‖z‖ : ℂ))) := by
            field_simp [hz_cne]
  · rintro ⟨t, ht_nn, ht_sum, hlw⟩
    refine mem_supportFunctionals_of_bound hz ?_ fun w ↦ ?_
    · rw [hlw z]
      have hcongr : ∑ j ∈ S, (t j : ℂ) * (z j * starRingEnd ℂ (z j) / (‖z‖ : ℂ)) =
          ∑ j ∈ S, (t j : ℂ) * (‖z‖ : ℂ) := Finset.sum_congr rfl fun j hjS ↦ by
        rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, ← (Finset.mem_filter.mp hjS).2]
        push_cast; rw [sq, mul_div_cancel_right₀ _ hz_cne]
      rw [hcongr, ← Finset.sum_mul, ← Complex.ofReal_sum, ht_sum, Complex.ofReal_one, one_mul]
    · rw [hlw w]
      calc ‖∑ j ∈ S, (t j : ℂ) * (w j * starRingEnd ℂ (z j) / (‖z‖ : ℂ))‖
          ≤ ∑ j ∈ S, ‖(t j : ℂ) * (w j * starRingEnd ℂ (z j) / (‖z‖ : ℂ))‖ := norm_sum_le _ _
        _ ≤ ∑ j ∈ S, t j * ‖w‖ := Finset.sum_le_sum fun j hjS ↦ by
            rw [norm_mul, norm_div, norm_mul, RCLike.norm_conj, Complex.norm_real,
              Real.norm_of_nonneg (ht_nn j), Complex.norm_real, Real.norm_of_nonneg hz_pos.le,
              ← (Finset.mem_filter.mp hjS).2, mul_div_cancel_right₀ _ hz_pos.ne']
            exact mul_le_mul_of_nonneg_left (norm_le_pi_norm w j) (ht_nn j)
        _ = ‖w‖ := by rw [← Finset.sum_mul, ht_sum, one_mul]

end SupportFunctionals

/-! ### Part 3: Mapping classes on the open unit ball $\mathbb{B}$ and 1D bridges -/

section MappingClasses

section GeneralNormed

variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
  [NormedAddCommGroup Y] [NormedSpace ℂ Y]

/-- A mapping `F : X → X` is normalized holomorphic on `Metric.ball (0 : X) 1` if it is complex
differentiable on `Metric.ball 0 1` with `F 0 = 0` and `fderiv ℂ F 0 = id`. -/
def IsNormalizedHolomorphicBall (F : X → X) : Prop :=
  DifferentiableOn ℂ F (Metric.ball 0 1) ∧ F 0 = 0 ∧ fderiv ℂ F 0 = ContinuousLinearMap.id ℂ X

/-- Definitional formula for `IsNormalizedHolomorphicBall`. -/
theorem isNormalizedHolomorphicBall_def (F : X → X) :
    IsNormalizedHolomorphicBall F = (DifferentiableOn ℂ F (Metric.ball 0 1) ∧ F 0 = 0 ∧
      fderiv ℂ F 0 = ContinuousLinearMap.id ℂ X) := by rfl

/-- Equivalence characterization for `IsNormalizedHolomorphicBall`. -/
@[simp, grind =]
theorem isNormalizedHolomorphicBall_iff {F : X → X} :
    IsNormalizedHolomorphicBall F ↔ DifferentiableOn ℂ F (Metric.ball 0 1) ∧ F 0 = 0 ∧
      fderiv ℂ F 0 = ContinuousLinearMap.id ℂ X := by rfl

/-- The identity map is normalized holomorphic on `Metric.ball (0 : X) 1`. -/
theorem isNormalizedHolomorphicBall_id : IsNormalizedHolomorphicBall (id : X → X) :=
  ⟨differentiableOn_id, rfl, fderiv_id⟩

/-- A mapping `F : X → X` is normalized locally biholomorphic on `Metric.ball (0 : X) 1` if it is
normalized holomorphic and `fderiv ℂ F z` has a bounded two-sided inverse on `Metric.ball 0 1`. -/
def IsNormalizedLocallyBiholomorphic (F : X → X) : Prop :=
  IsNormalizedHolomorphicBall F ∧ ∀ z ∈ Metric.ball (0 : X) 1, (fderiv ℂ F z).IsInvertible

/-- Definitional formula for `IsNormalizedLocallyBiholomorphic`. -/
theorem isNormalizedLocallyBiholomorphic_def (F : X → X) :
    IsNormalizedLocallyBiholomorphic F = (IsNormalizedHolomorphicBall F ∧
      ∀ z ∈ Metric.ball (0 : X) 1, (fderiv ℂ F z).IsInvertible) := by rfl

/-- Equivalence characterization for `IsNormalizedLocallyBiholomorphic`. -/
@[simp, grind =]
theorem isNormalizedLocallyBiholomorphic_iff {F : X → X} :
    IsNormalizedLocallyBiholomorphic F ↔ IsNormalizedHolomorphicBall F ∧
      ∀ z ∈ Metric.ball (0 : X) 1, (fderiv ℂ F z).IsInvertible := by rfl

/-- The identity map is normalized locally biholomorphic on `Metric.ball (0 : X) 1`. -/
theorem isNormalizedLocallyBiholomorphic_id : IsNormalizedLocallyBiholomorphic (id : X → X) :=
  ⟨isNormalizedHolomorphicBall_id, fun _ _ ↦ by
    rw [fderiv_id]; exact ⟨ContinuousLinearEquiv.refl ℂ X, rfl⟩⟩

/-- The class $\mathcal{S}(\mathbb{B})$ of normalized biholomorphic mappings on
`Metric.ball (0 : X) 1`. -/
def IsNormalizedBiholomorphic (F : X → X) : Prop :=
  IsNormalizedHolomorphicBall F ∧ IsOpen (F '' Metric.ball 0 1) ∧
    Complex.IsBiholomorphicOn F (Metric.ball 0 1) (F '' Metric.ball 0 1)

/-- Definitional formula for `IsNormalizedBiholomorphic`. -/
theorem isNormalizedBiholomorphic_def (F : X → X) :
    IsNormalizedBiholomorphic F = (IsNormalizedHolomorphicBall F ∧ IsOpen (F '' Metric.ball 0 1) ∧
      Complex.IsBiholomorphicOn F (Metric.ball 0 1) (F '' Metric.ball 0 1)) := by rfl

/-- Equivalence characterization for `IsNormalizedBiholomorphic`. -/
@[simp, grind =]
theorem isNormalizedBiholomorphic_iff {F : X → X} :
    IsNormalizedBiholomorphic F ↔ IsNormalizedHolomorphicBall F ∧ IsOpen (F '' Metric.ball 0 1) ∧
      Complex.IsBiholomorphicOn F (Metric.ball 0 1) (F '' Metric.ball 0 1) := by rfl

/-- Every normalized biholomorphic mapping on `Metric.ball (0 : X) 1` is normalized locally
biholomorphic. -/
theorem IsNormalizedBiholomorphic.isNormalizedLocallyBiholomorphic {F : X → X}
    (hF : IsNormalizedBiholomorphic F) : IsNormalizedLocallyBiholomorphic F := by
  obtain ⟨hnorm, hopen, hbih⟩ := isNormalizedBiholomorphic_iff.mp hF
  obtain ⟨hFd, hbij, G, hGd, hleft, hright⟩ := Complex.isBiholomorphicOn_iff.mp hbih
  have hG_maps : MapsTo G (F '' Metric.ball 0 1) (Metric.ball 0 1) := by
    rintro _ ⟨x, hx, rfl⟩; simpa only [hleft hx] using hx
  exact ⟨hnorm, fun _ hz ↦ ⟨Complex.fderivEquivOfOpen Metric.isOpen_ball hopen hbij.mapsTo hG_maps
    hleft hright hFd hGd hz, by ext; simp⟩⟩

/-- The identity map belongs to $\mathcal{S}(\mathbb{B})$ (`IsNormalizedBiholomorphic`). -/
theorem isNormalizedBiholomorphic_id : IsNormalizedBiholomorphic (id : X → X) :=
  ⟨isNormalizedHolomorphicBall_id, by simp,
    by simpa using Complex.isBiholomorphicOn_id (Metric.ball (0 : X) 1)⟩

/-- The Pfaltzgraff positivity class $\mathcal{M}$ on `Metric.ball (0 : X) 1`: mappings in
$\mathcal{S}(\mathbb{B})$ satisfying `0 < (l (F z)).re` for every nonzero `z ∈ Metric.ball 0 1` and
`l ∈ supportFunctionals z`. -/
def IsPfaltzgraffClassM (F : X → X) : Prop :=
  IsNormalizedBiholomorphic F ∧
    ∀ z ∈ Metric.ball (0 : X) 1, z ≠ 0 → ∀ l ∈ supportFunctionals z, 0 < (l (F z)).re

/-- Definitional formula for `IsPfaltzgraffClassM`. -/
theorem isPfaltzgraffClassM_def (F : X → X) :
    IsPfaltzgraffClassM F = (IsNormalizedBiholomorphic F ∧
      ∀ z ∈ Metric.ball (0 : X) 1, z ≠ 0 → ∀ l ∈ supportFunctionals z, 0 < (l (F z)).re) := by rfl

/-- Equivalence characterization for `IsPfaltzgraffClassM`. -/
@[simp, grind =]
theorem isPfaltzgraffClassM_iff {F : X → X} :
    IsPfaltzgraffClassM F ↔ IsNormalizedBiholomorphic F ∧
      ∀ z ∈ Metric.ball (0 : X) 1, z ≠ 0 → ∀ l ∈ supportFunctionals z, 0 < (l (F z)).re := by rfl

/-- The identity map belongs to `IsPfaltzgraffClassM`. -/
theorem isPfaltzgraffClassM_id : IsPfaltzgraffClassM (id : X → X) :=
  ⟨isNormalizedBiholomorphic_id, fun _ _ hz _ hl ↦ by
    rw [id_eq, (mem_supportFunctionals_iff.mp hl).1, Complex.ofReal_re]; exact norm_pos_iff.mpr hz⟩

/-- Geometric starlike class $\mathcal{S}^*(\mathbb{B})$: normalized biholomorphic mappings on
`Metric.ball (0 : X) 1` whose image is star-convex with respect to `0`. -/
def IsGeometricStarlikeBall (F : X → X) : Prop :=
  IsNormalizedBiholomorphic F ∧ StarConvex ℝ 0 (F '' Metric.ball 0 1)

/-- Definitional formula for `IsGeometricStarlikeBall`. -/
theorem isGeometricStarlikeBall_def (F : X → X) :
    IsGeometricStarlikeBall F =
      (IsNormalizedBiholomorphic F ∧ StarConvex ℝ 0 (F '' Metric.ball 0 1)) := by rfl

/-- Equivalence characterization for `IsGeometricStarlikeBall`. -/
@[simp, grind =]
theorem isGeometricStarlikeBall_iff {F : X → X} :
    IsGeometricStarlikeBall F ↔
      IsNormalizedBiholomorphic F ∧ StarConvex ℝ 0 (F '' Metric.ball 0 1) := by rfl

/-- The identity map belongs to $\mathcal{S}^*(\mathbb{B})$ (`IsGeometricStarlikeBall`). -/
theorem isGeometricStarlikeBall_id : IsGeometricStarlikeBall (id : X → X) :=
  ⟨isNormalizedBiholomorphic_id,
    by simpa using (convex_ball (0 : X) 1).starConvex (Metric.mem_ball_self zero_lt_one)⟩

/-- Analytic class $\mathcal{S}^*_\alpha(\mathbb{B})$ of starlike mappings of order $\alpha$ on
`Metric.ball (0 : X) 1`. -/
def IsStarlikeOfOrderBall (α : ℝ) (F : X → X) : Prop :=
  IsNormalizedLocallyBiholomorphic F ∧
    ∀ z ∈ Metric.ball (0 : X) 1, z ≠ 0 → ∀ l ∈ supportFunctionals z,
      l ((fderiv ℂ F z).inverse (F z)) ≠ 0 ∧
        α < ((‖z‖ : ℂ) / l ((fderiv ℂ F z).inverse (F z))).re

/-- Definitional formula for `IsStarlikeOfOrderBall`. -/
theorem isStarlikeOfOrderBall_def (α : ℝ) (F : X → X) :
    IsStarlikeOfOrderBall α F = (IsNormalizedLocallyBiholomorphic F ∧
      ∀ z ∈ Metric.ball (0 : X) 1, z ≠ 0 → ∀ l ∈ supportFunctionals z,
        l ((fderiv ℂ F z).inverse (F z)) ≠ 0 ∧
          α < ((‖z‖ : ℂ) / l ((fderiv ℂ F z).inverse (F z))).re) := by rfl

/-- Equivalence characterization for `IsStarlikeOfOrderBall`. -/
@[simp, grind =]
theorem isStarlikeOfOrderBall_iff {α : ℝ} {F : X → X} :
    IsStarlikeOfOrderBall α F ↔ IsNormalizedLocallyBiholomorphic F ∧
      ∀ z ∈ Metric.ball (0 : X) 1, z ≠ 0 → ∀ l ∈ supportFunctionals z,
        l ((fderiv ℂ F z).inverse (F z)) ≠ 0 ∧
          α < ((‖z‖ : ℂ) / l ((fderiv ℂ F z).inverse (F z))).re := by rfl

/-- When `0 ≤ α`, the nonvanishing guard `l ((fderiv ℂ F z).inverse (F z)) ≠ 0` in
`IsStarlikeOfOrderBall α F` follows automatically from the strict real-part inequality. -/
theorem isStarlikeOfOrderBall_of_nonneg_iff {α : ℝ} (hα : 0 ≤ α) {F : X → X} :
    IsStarlikeOfOrderBall α F ↔ IsNormalizedLocallyBiholomorphic F ∧
      ∀ z ∈ Metric.ball (0 : X) 1, z ≠ 0 → ∀ l ∈ supportFunctionals z,
        α < ((‖z‖ : ℂ) / l ((fderiv ℂ F z).inverse (F z))).re := by
  rw [isStarlikeOfOrderBall_iff]
  refine ⟨fun ⟨hloc, hpos⟩ ↦ ⟨hloc, fun z hz hz0 l hl ↦ (hpos z hz hz0 l hl).2⟩,
    fun ⟨hloc, hpos⟩ ↦ ⟨hloc, fun z hz hz0 l hl ↦ ⟨fun hzero ↦ ?_, hpos z hz hz0 l hl⟩⟩⟩
  have hlt := hpos z hz hz0 l hl
  rw [hzero, div_zero, Complex.zero_re] at hlt; linarith

/-- For every `α < 1`, the identity map on `X` belongs to `IsStarlikeOfOrderBall α`. -/
theorem isStarlikeOfOrderBall_id {α : ℝ} (hα : α < 1) : IsStarlikeOfOrderBall α (id : X → X) := by
  rw [isStarlikeOfOrderBall_iff]
  refine ⟨isNormalizedLocallyBiholomorphic_id, fun z _ hz0 l hl ↦ ?_⟩
  have hz_cne : (‖z‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hz0)
  rw [fderiv_id, ContinuousLinearMap.inverse_id, ContinuousLinearMap.id_apply, id_eq,
    (mem_supportFunctionals_iff.mp hl).1]
  exact ⟨hz_cne, by rw [div_self hz_cne, Complex.one_re]; exact hα⟩

/-- Geometric convex mapping on a domain `Ω ⊆ X`: `f : X → Y` maps `Ω` biholomorphically onto an
open convex subset `f '' Ω ⊆ Y`. -/
def IsConvexMappingOn (Ω : Set X) (f : X → Y) : Prop :=
  IsOpen (f '' Ω) ∧ Complex.IsBiholomorphicOn f Ω (f '' Ω) ∧ Convex ℝ (f '' Ω)

/-- Definitional formula for `IsConvexMappingOn`. -/
theorem isConvexMappingOn_def (Ω : Set X) (f : X → Y) :
    IsConvexMappingOn Ω f =
      (IsOpen (f '' Ω) ∧ Complex.IsBiholomorphicOn f Ω (f '' Ω) ∧ Convex ℝ (f '' Ω)) := by rfl

/-- Equivalence characterization for `IsConvexMappingOn`. -/
@[simp, grind =]
theorem isConvexMappingOn_iff {Ω : Set X} {f : X → Y} :
    IsConvexMappingOn Ω f ↔
      IsOpen (f '' Ω) ∧ Complex.IsBiholomorphicOn f Ω (f '' Ω) ∧ Convex ℝ (f '' Ω) := by rfl

/-- On any open convex set `Ω ⊆ X`, the identity map is a convex mapping. -/
theorem isConvexMappingOn_id {Ω : Set X} (hopen : IsOpen Ω) (hconv : Convex ℝ Ω) :
    IsConvexMappingOn Ω (id : X → X) :=
  ⟨by simpa using hopen, by simpa using Complex.isBiholomorphicOn_id Ω, by simpa using hconv⟩

/-- Locally biholomorphic quasi-convex mappings of type $B$ on `Metric.ball (0 : X) 1`. -/
def IsQuasiConvexTypeBLoc (F : X → X) : Prop :=
  IsNormalizedLocallyBiholomorphic F ∧
    ∀ z ∈ Metric.ball (0 : X) 1, z ≠ 0 → ∀ l ∈ supportFunctionals z,
      0 < (l ((fderiv ℂ F z).inverse (iteratedFDeriv ℂ 2 F z (fun _ ↦ z) + fderiv ℂ F z z))).re

/-- Definitional formula for `IsQuasiConvexTypeBLoc`. -/
theorem isQuasiConvexTypeBLoc_def (F : X → X) :
    IsQuasiConvexTypeBLoc F = (IsNormalizedLocallyBiholomorphic F ∧
      ∀ z ∈ Metric.ball (0 : X) 1, z ≠ 0 → ∀ l ∈ supportFunctionals z,
        0 < (l ((fderiv ℂ F z).inverse
          (iteratedFDeriv ℂ 2 F z (fun _ ↦ z) + fderiv ℂ F z z))).re) := by rfl

/-- Equivalence characterization for `IsQuasiConvexTypeBLoc`. -/
@[simp, grind =]
theorem isQuasiConvexTypeBLoc_iff {F : X → X} :
    IsQuasiConvexTypeBLoc F ↔ IsNormalizedLocallyBiholomorphic F ∧
      ∀ z ∈ Metric.ball (0 : X) 1, z ≠ 0 → ∀ l ∈ supportFunctionals z,
        0 < (l ((fderiv ℂ F z).inverse
          (iteratedFDeriv ℂ 2 F z (fun _ ↦ z) + fderiv ℂ F z z))).re := by rfl

/-- The class $\mathcal{K}_B(\mathbb{B})$ of normalized biholomorphic quasi-convex mappings of type
$B$ on `Metric.ball (0 : X) 1`. -/
def IsQuasiConvexTypeB (F : X → X) : Prop :=
  IsNormalizedBiholomorphic F ∧
    ∀ z ∈ Metric.ball (0 : X) 1, z ≠ 0 → ∀ l ∈ supportFunctionals z,
      0 < (l ((fderiv ℂ F z).inverse (iteratedFDeriv ℂ 2 F z (fun _ ↦ z) + fderiv ℂ F z z))).re

/-- Definitional formula for `IsQuasiConvexTypeB`. -/
theorem isQuasiConvexTypeB_def (F : X → X) :
    IsQuasiConvexTypeB F = (IsNormalizedBiholomorphic F ∧
      ∀ z ∈ Metric.ball (0 : X) 1, z ≠ 0 → ∀ l ∈ supportFunctionals z,
        0 < (l ((fderiv ℂ F z).inverse
          (iteratedFDeriv ℂ 2 F z (fun _ ↦ z) + fderiv ℂ F z z))).re) := by rfl

/-- Equivalence characterization for `IsQuasiConvexTypeB`. -/
@[simp, grind =]
theorem isQuasiConvexTypeB_iff {F : X → X} :
    IsQuasiConvexTypeB F ↔ IsNormalizedBiholomorphic F ∧
      ∀ z ∈ Metric.ball (0 : X) 1, z ≠ 0 → ∀ l ∈ supportFunctionals z,
        0 < (l ((fderiv ℂ F z).inverse
          (iteratedFDeriv ℂ 2 F z (fun _ ↦ z) + fderiv ℂ F z z))).re := by rfl

/-- Every mapping in $\mathcal{K}_B(\mathbb{B})$ (`IsQuasiConvexTypeB`) belongs to
`IsQuasiConvexTypeBLoc`. -/
theorem IsQuasiConvexTypeB.isQuasiConvexTypeBLoc {F : X → X} (hF : IsQuasiConvexTypeB F) :
    IsQuasiConvexTypeBLoc F :=
  ⟨hF.1.isNormalizedLocallyBiholomorphic, hF.2⟩

/-- The identity map belongs to $\mathcal{K}_B(\mathbb{B})$ (`IsQuasiConvexTypeB`). -/
theorem isQuasiConvexTypeB_id : IsQuasiConvexTypeB (id : X → X) := by
  refine ⟨isNormalizedBiholomorphic_id, fun z _ hz0 l hl ↦ ?_⟩
  have h2 : iteratedFDeriv ℂ 2 (id : X → X) z = 0 := by
    rw [iteratedFDeriv_succ_eq_comp_right, show fderiv ℂ (id : X → X) = fun _ ↦ .id ℂ X from
      funext fun _ ↦ fderiv_id, iteratedFDeriv_const_of_ne one_ne_zero]
    ext; simp
  rw [h2, zero_apply, zero_add, fderiv_id, ContinuousLinearMap.inverse_id,
    ContinuousLinearMap.id_apply, ContinuousLinearMap.id_apply,
    (mem_supportFunctionals_iff.mp hl).1, Complex.ofReal_re]
  exact norm_pos_iff.mpr hz0

end GeneralNormed

/-! #### Polydisk coordinatewise positivity and one-dimensional equivalences -/

section PolydiskAndOneDim

/-- Polydisk coordinatewise positivity criterion: for any nonzero `z : Fin n → ℂ` and any mapping
`w : (Fin n → ℂ) → (Fin n → ℂ)`, `0 < (l (w z)).re` holds for all `l ∈ supportFunctionals z` if and
only if `0 < (w z j / z j).re` holds for every coordinate `j` with `‖z‖ = ‖z j‖`. -/
theorem forall_mem_supportFunctionals_re_pos_pi_iff {n : ℕ}
    (w : (Fin n → ℂ) → (Fin n → ℂ)) {z : Fin n → ℂ} (hz : z ≠ 0) :
    (∀ l ∈ supportFunctionals z, 0 < (l (w z)).re) ↔
      ∀ j : Fin n, ‖z‖ = ‖z j‖ → 0 < (w z j / z j).re := by
  have hz_pos : 0 < ‖z‖ := norm_pos_iff.mpr hz
  have hz_cne : (‖z‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hz_pos.ne'
  have hterm_eq : ∀ j : Fin n, ‖z‖ = ‖z j‖ →
      w z j * starRingEnd ℂ (z j) / (‖z‖ : ℂ) = (‖z‖ : ℂ) * (w z j / z j) := fun j hj ↦ by
    have hzj_ne : z j ≠ 0 := norm_ne_zero_iff.mp (hj ▸ hz_pos.ne')
    have hconj : z j * starRingEnd ℂ (z j) = (‖z‖ : ℂ) ^ 2 := by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, ← hj]; push_cast; rfl
    apply mul_left_cancel₀ hzj_ne
    calc z j * (w z j * starRingEnd ℂ (z j) / (‖z‖ : ℂ))
        = w z j * (z j * starRingEnd ℂ (z j)) / (‖z‖ : ℂ) := by ring
      _ = w z j * (‖z‖ : ℂ) ^ 2 / (‖z‖ : ℂ) := by rw [hconj]
      _ = z j * ((‖z‖ : ℂ) * (w z j / z j)) := by field_simp [hz_cne, hzj_ne]
  constructor
  · intro h j hj
    have hpos := h _ (polydiskCoordSupport_mem_supportFunctionals hz hj)
    rw [polydiskCoordSupport_apply, div_mul_eq_mul_div, mul_comm (starRingEnd ℂ (z j)),
      hterm_eq j hj, Complex.re_ofReal_mul] at hpos
    exact (mul_pos_iff_of_pos_left hz_pos).mp hpos
  · intro h l hl
    obtain ⟨t, ht_nn, ht_sum, hlw⟩ := (mem_supportFunctionals_pi_iff hz).mp hl
    let S : Finset (Fin n) := Finset.univ.filter fun j ↦ ‖z‖ = ‖z j‖
    rw [hlw (w z), Complex.re_sum]
    have hex_pos : ∃ j ∈ S, 0 < t j := by by_contra! hall; linarith [Finset.sum_nonpos hall]
    obtain ⟨j₀, hj₀S, htj₀⟩ := hex_pos
    refine Finset.sum_pos' (fun j hjS ↦ ?_) ⟨j₀, hj₀S, ?_⟩
    · have hj : ‖z‖ = ‖z j‖ := (Finset.mem_filter.mp hjS).2
      rw [hterm_eq j hj, Complex.re_ofReal_mul, Complex.re_ofReal_mul]
      exact mul_nonneg (ht_nn j) (mul_nonneg hz_pos.le (h j hj).le)
    · have hj₀ : ‖z‖ = ‖z j₀‖ := (Finset.mem_filter.mp hj₀S).2
      rw [hterm_eq j₀ hj₀, Complex.re_ofReal_mul, Complex.re_ofReal_mul]
      exact mul_pos htj₀ (mul_pos hz_pos (h j₀ hj₀))

private lemma clm_complex_eq_smul_id (A : ℂ →L[ℂ] ℂ) : A = A 1 • ContinuousLinearMap.id ℂ ℂ := by
  apply ContinuousLinearMap.ext; intro w
  have hw := A.map_smul w (1 : ℂ)
  rw [smul_eq_mul, mul_one] at hw
  rw [hw, smul_apply, ContinuousLinearMap.id_apply, smul_eq_mul, smul_eq_mul, mul_comm]

private lemma fderiv_complex_eq_deriv_smul_id (f : ℂ → ℂ) (z : ℂ) :
    fderiv ℂ f z = deriv f z • ContinuousLinearMap.id ℂ ℂ := by
  rw [deriv]; exact clm_complex_eq_smul_id (fderiv ℂ f z)

private lemma isInvertible_fderiv_complex_iff {f : ℂ → ℂ} {z : ℂ} :
    (fderiv ℂ f z).IsInvertible ↔ deriv f z ≠ 0 := by
  rw [fderiv_complex_eq_deriv_smul_id]
  by_cases hd : deriv f z = 0
  · have h0 : (deriv f z • ContinuousLinearMap.id ℂ ℂ) = 0 := by ext; simp [hd]
    rw [h0]
    exact ⟨fun h ↦ False.elim <| not_subsingleton ℂ
      (ContinuousLinearMap.isInvertible_zero_iff.mp h).1, fun h ↦ False.elim (h hd)⟩
  · rw [ContinuousLinearMap.isInvertible_smul_iff hd]
    exact ⟨fun _ ↦ hd, fun _ ↦ ⟨ContinuousLinearEquiv.refl ℂ ℂ, rfl⟩⟩

private lemma inverse_fderiv_complex_apply (f : ℂ → ℂ) (z w : ℂ) :
    (fderiv ℂ f z).inverse w = w / deriv f z := by
  rw [fderiv_complex_eq_deriv_smul_id, ContinuousLinearMap.inverse_smul,
    ContinuousLinearMap.inverse_id, smul_apply, ContinuousLinearMap.id_apply, smul_eq_mul,
    div_eq_inv_mul]

/-- One-dimensional bridge: on `ℂ`, `IsNormalizedHolomorphicBall` coincides with
`Complex.IsNormalizedAnalytic`. -/
theorem isNormalizedHolomorphicBall_complex_iff {f : ℂ → ℂ} :
    IsNormalizedHolomorphicBall f ↔ Complex.IsNormalizedAnalytic f := by
  rw [isNormalizedHolomorphicBall_iff, Complex.isNormalizedAnalytic_iff]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ ?_
  rw [fderiv_complex_eq_deriv_smul_id]
  exact ⟨fun h ↦ by simpa using DFunLike.congr_fun h 1, fun h ↦ by rw [h, one_smul]⟩

/-- One-dimensional bridge: on `ℂ`, `IsNormalizedBiholomorphic` ($\mathcal{S}(\mathbb{U})$)
coincides with `Complex.IsSchlicht`. -/
theorem isNormalizedBiholomorphic_complex_iff {f : ℂ → ℂ} :
    IsNormalizedBiholomorphic f ↔ Complex.IsSchlicht f := by
  rw [isNormalizedBiholomorphic_iff, isNormalizedHolomorphicBall_complex_iff,
    Complex.isSchlicht_iff_isNormalizedAnalytic_and_injOn]
  constructor
  · rintro ⟨hnorm, _, hbih⟩
    exact ⟨hnorm, (Complex.isBiholomorphicOn_iff.mp hbih).2.1.injOn⟩
  · rintro ⟨hnorm, hinj⟩
    exact ⟨hnorm, TauCeti.isOpen_image_of_differentiableOn_of_injOn Metric.isOpen_ball
      hnorm.differentiableOn hinj, Complex.IsBiholomorphicOn.of_inv hnorm.differentiableOn
      (DifferentiableOn.invFunOn hnorm.differentiableOn Metric.isOpen_ball hinj) (mapsTo_image f _)
      (fun _ hw ↦ Function.invFunOn_mem hw) hinj.leftInvOn_invFunOn
      (fun _ hw ↦ Function.invFunOn_eq hw)⟩

/-- One-dimensional bridge for starlike mappings of order $\alpha$: for `0 ≤ α` and `α < 1`,
`IsStarlikeOfOrderBall α f` on `ℂ` coincides with `Complex.IsStarlikeOfOrder α f`. -/
theorem isStarlikeOfOrderBall_complex_iff {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1) {f : ℂ → ℂ} :
    IsStarlikeOfOrderBall α f ↔ Complex.IsStarlikeOfOrder α f := by
  constructor
  · intro hf_ball
    obtain ⟨⟨hnorm_ball, hinv⟩, hstar⟩ := isStarlikeOfOrderBall_iff.mp hf_ball
    have hnorm : Complex.IsNormalizedAnalytic f :=
      isNormalizedHolomorphicBall_complex_iff.mp hnorm_ball
    have hd_ne : ∀ z ∈ Metric.ball (0 : ℂ) 1, deriv f z ≠ 0 :=
      fun z hz ↦ isInvertible_fderiv_complex_iff.mp (hinv z hz)
    have hdslope_ne : ∀ z ∈ Metric.ball (0 : ℂ) 1, dslope f 0 z ≠ 0 := fun z hz ↦ by
      by_cases hz0 : z = 0
      · subst hz0; rw [hnorm.dslope_zero]; exact one_ne_zero
      · rw [hnorm.dslope_eq_div hz0]
        have hl : ((‖z‖ : ℂ) / z) • ContinuousLinearMap.id ℂ ℂ ∈ supportFunctionals z :=
          (mem_supportFunctionals_complex_iff hz0).mpr fun _ ↦ by simp
        refine div_ne_zero (fun hfz ↦ (hstar z hz hz0 _ hl).1 ?_) hz0
        rw [hfz, map_zero, map_zero]
    rw [Complex.isStarlikeOfOrder_iff]
    refine ⟨Complex.isNormalizedHolomorphicOn_ball_iff.mpr hnorm, hdslope_ne, fun z hz ↦ ?_⟩
    by_cases hz0 : z = 0
    · subst hz0; simpa [Complex.logDerivNormalized_zero] using hα1
    · have hl : ((‖z‖ : ℂ) / z) • ContinuousLinearMap.id ℂ ℂ ∈ supportFunctionals z :=
        (mem_supportFunctionals_complex_iff hz0).mpr fun _ ↦ by simp
      have hgt := (hstar z hz hz0 _ hl).2
      have hdsl := hdslope_ne z hz; rw [hnorm.dslope_eq_div hz0] at hdsl
      have hfz_ne : f z ≠ 0 := (div_ne_zero_iff.mp hdsl).1
      have hz_cne : (‖z‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hz0)
      have hdf_ne : deriv f z ≠ 0 := hd_ne z hz
      have hquot : (‖z‖ : ℂ) /
          (((‖z‖ : ℂ) / z) • ContinuousLinearMap.id ℂ ℂ) ((fderiv ℂ f z).inverse (f z)) =
          z * deriv f z / f z := by
        rw [smul_apply, ContinuousLinearMap.id_apply, inverse_fderiv_complex_apply, smul_eq_mul]
        field_simp [hz0, hz_cne, hfz_ne, hdf_ne]
      rwa [hquot, ← Complex.logDerivNormalized_eq_mul_deriv_div
        (hnorm.differentiableOn.differentiableAt (Metric.isOpen_ball.mem_nhds hz))
        hnorm.map_zero hz0 hfz_ne] at hgt
  · intro hf
    have hsch : Complex.IsSchlicht f := hf.isSchlicht hα0
    refine (isStarlikeOfOrderBall_of_nonneg_iff hα0).mpr
      ⟨(isNormalizedBiholomorphic_complex_iff.mpr hsch).isNormalizedLocallyBiholomorphic,
        fun z hz hz0 l hl ↦ ?_⟩
    have hlw := (mem_supportFunctionals_complex_iff hz0).mp hl
    have hdf_ne : deriv f z ≠ 0 := hf.deriv_ne_zero hα0 hz
    have hfz_ne : f z ≠ 0 := fun hfz ↦
      hz0 (hsch.injOn hz (Metric.mem_ball_self zero_lt_one) (hfz.trans hsch.map_zero.symm))
    have hz_cne : (‖z‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hz0)
    rw [hlw, inverse_fderiv_complex_apply,
      show (‖z‖ : ℂ) / (((‖z‖ : ℂ) / z) * (f z / deriv f z)) = z * deriv f z / f z by
        field_simp [hz0, hz_cne, hfz_ne, hdf_ne],
      ← hsch.logDerivNormalized_eq_mul_deriv_div hz hz0]
    exact (Complex.isStarlikeOfOrder_iff.mp hf).2.2 z hz

/-- One-dimensional bridge for quasi-convex mappings of type $B$: on `ℂ`, `IsQuasiConvexTypeB`
($\mathcal{K}_B(\mathbb{U})$) coincides with `Complex.IsConvexAnalytic` ($\mathcal{K}(\mathbb{U})$).
-/
theorem isQuasiConvexTypeB_complex_iff {f : ℂ → ℂ} :
    IsQuasiConvexTypeB f ↔ Complex.IsConvexAnalytic f := by
  have hd_ident (z : ℂ) : iteratedFDeriv ℂ 2 f z (fun _ : Fin 2 ↦ z) + fderiv ℂ f z z =
      z ^ 2 * deriv (deriv f) z + z * deriv f z := by
    rw [iteratedFDeriv_apply_eq_iteratedDeriv_mul_prod, iteratedDeriv_succ, iteratedDeriv_one,
      fderiv_complex_eq_deriv_smul_id, smul_apply, ContinuousLinearMap.id_apply]
    simp [sq, smul_eq_mul, mul_comm]
  constructor
  · intro hf
    have hloc := hf.isQuasiConvexTypeBLoc.1
    have hnorm := isNormalizedHolomorphicBall_complex_iff.mp hloc.1
    have hd_ne : ∀ z ∈ Metric.ball (0 : ℂ) 1, deriv f z ≠ 0 :=
      fun z hz ↦ isInvertible_fderiv_complex_iff.mp (hloc.2 z hz)
    rw [Complex.isConvexAnalytic_iff]
    refine ⟨hnorm, hd_ne, fun z hz ↦ ?_⟩
    by_cases hz0 : z = 0
    · subst hz0; simp
    · have hl : ((‖z‖ : ℂ) / z) • ContinuousLinearMap.id ℂ ℂ ∈ supportFunctionals z :=
        (mem_supportFunctionals_complex_iff hz0).mpr fun _ ↦ by simp
      have hpos := (isQuasiConvexTypeB_iff.mp hf).2 z hz hz0 _ hl
      have hdf_ne : deriv f z ≠ 0 := hd_ne z hz
      rw [hd_ident z, inverse_fderiv_complex_apply, smul_apply, ContinuousLinearMap.id_apply,
        smul_eq_mul, show ((‖z‖ : ℂ) / z) * ((z ^ 2 * deriv (deriv f) z + z * deriv f z) /
          deriv f z) = (‖z‖ : ℂ) * (1 + z * deriv (deriv f) z / deriv f z) by
          field_simp [hz0, hdf_ne]; ring, Complex.re_ofReal_mul] at hpos
      exact (mul_pos_iff_of_pos_left (norm_pos_iff.mpr hz0)).mp hpos
  · intro hf
    rw [isQuasiConvexTypeB_iff]
    refine ⟨isNormalizedBiholomorphic_complex_iff.mpr hf.isSchlicht, fun z hz hz0 l hl ↦ ?_⟩
    have hdf_ne : deriv f z ≠ 0 := hf.deriv_ne_zero hz
    rw [(mem_supportFunctionals_complex_iff hz0).mp hl, hd_ident z, inverse_fderiv_complex_apply,
      show ((‖z‖ : ℂ) / z) * ((z ^ 2 * deriv (deriv f) z + z * deriv f z) / deriv f z) =
        (‖z‖ : ℂ) * (1 + z * deriv (deriv f) z / deriv f z) by field_simp [hz0, hdf_ne]; ring,
      Complex.re_ofReal_mul]
    exact mul_pos (norm_pos_iff.mpr hz0) (hf.re_one_add_mul_deriv_div_pos hz)

end PolydiskAndOneDim

end MappingClasses

/-! ### Part 4: Higher-dimensional Hankel functionals, radial calculus, and 1D radial lifts -/

section HigherDimHankelAndRadial

section HankelDefs

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]

/-- Banach-space parameterized second Hankel functional evaluated along `z : X` and `l : X →L[ℂ] ℂ`:
$$\mu \frac{l(D^2 F(0)(z^2))}{2! \|z\|^2} \frac{l(D^4 F(0)(z^4))}{4! \|z\|^4}
  - \left(\frac{l(D^3 F(0)(z^3))}{3! \|z\|^3}\right)^2.$$ -/
noncomputable def banachHankel22 (μ : ℝ) (F : X → X) (z : X) (l : X →L[ℂ] ℂ) : ℂ :=
  (μ : ℂ) * (l (iteratedFDeriv ℂ 2 F 0 (fun _ ↦ z)) / (2 * (‖z‖ : ℂ) ^ 2)) *
      (l (iteratedFDeriv ℂ 4 F 0 (fun _ ↦ z)) / (24 * (‖z‖ : ℂ) ^ 4)) -
    (l (iteratedFDeriv ℂ 3 F 0 (fun _ ↦ z)) / (6 * (‖z‖ : ℂ) ^ 3)) ^ 2

/-- Definitional formula for `banachHankel22`. -/
theorem banachHankel22_def (μ : ℝ) (F : X → X) (z : X) (l : X →L[ℂ] ℂ) :
    banachHankel22 μ F z l =
      (μ : ℂ) * (l (iteratedFDeriv ℂ 2 F 0 (fun _ ↦ z)) / (2 * (‖z‖ : ℂ) ^ 2)) *
          (l (iteratedFDeriv ℂ 4 F 0 (fun _ ↦ z)) / (24 * (‖z‖ : ℂ) ^ 4)) -
        (l (iteratedFDeriv ℂ 3 F 0 (fun _ ↦ z)) / (6 * (‖z‖ : ℂ) ^ 3)) ^ 2 := by rfl

/-- At `z = 0`, `banachHankel22 μ F 0 l` vanishes. -/
@[simp, grind =]
theorem banachHankel22_zero_vec (μ : ℝ) (F : X → X) (l : X →L[ℂ] ℂ) :
    banachHankel22 μ F 0 l = 0 := by simp [banachHankel22_def]

/-- Vector-valued second Hankel expression
$$\frac{1}{3!} D^3 F(0)\!\left(z^2, \frac{D^3 F(0)(z^3)}{3!}\right)
  - \frac{\mu}{4!} D^4 F(0)\!\left(z^3, \frac{D^2 F(0)(z^2)}{2!}\right)$$
used in polydisk norm estimates. -/
noncomputable def polydiskHankelVec (μ : ℝ) (F : X → X) (z : X) : X :=
  (6 : ℂ)⁻¹ • iteratedFDeriv ℂ 3 F 0
      (Fin.snoc (fun _ : Fin 2 ↦ z) ((6 : ℂ)⁻¹ • iteratedFDeriv ℂ 3 F 0 (fun _ ↦ z))) -
    ((μ : ℂ) / 24) • iteratedFDeriv ℂ 4 F 0
      (Fin.snoc (fun _ : Fin 3 ↦ z) ((2 : ℂ)⁻¹ • iteratedFDeriv ℂ 2 F 0 (fun _ ↦ z)))

/-- Definitional formula for `polydiskHankelVec`. -/
theorem polydiskHankelVec_def (μ : ℝ) (F : X → X) (z : X) :
    polydiskHankelVec μ F z =
      (6 : ℂ)⁻¹ • iteratedFDeriv ℂ 3 F 0
          (Fin.snoc (fun _ : Fin 2 ↦ z) ((6 : ℂ)⁻¹ • iteratedFDeriv ℂ 3 F 0 (fun _ ↦ z))) -
        ((μ : ℂ) / 24) • iteratedFDeriv ℂ 4 F 0
          (Fin.snoc (fun _ : Fin 3 ↦ z) ((2 : ℂ)⁻¹ • iteratedFDeriv ℂ 2 F 0 (fun _ ↦ z))) := by rfl

/-- At `z = 0`, `polydiskHankelVec μ F 0` vanishes. -/
@[simp, grind =]
theorem polydiskHankelVec_zero (μ : ℝ) (F : X → X) : polydiskHankelVec μ F 0 = 0 := by
  have hsnoc {k : ℕ} (w : X) :
      Fin.snoc (α := fun _ : Fin (k + 2) ↦ X) (fun _ : Fin (k + 1) ↦ (0 : X)) w 0 = 0 := by
    change Fin.snoc (α := fun _ : Fin (k + 2) ↦ X) (fun _ : Fin (k + 1) ↦ (0 : X)) w
      (Fin.castSucc 0) = 0
    exact Fin.snoc_castSucc _ _ _
  rw [polydiskHankelVec_def, (iteratedFDeriv ℂ 3 F 0).map_coord_zero (0 : Fin 3) (hsnoc _),
    (iteratedFDeriv ℂ 4 F 0).map_coord_zero (0 : Fin 4) (hsnoc _), smul_zero, smul_zero, sub_zero]

/-- On `ℂ`, for `z ≠ 0` and `l ∈ supportFunctionals z`, `banachHankel22 μ F z l` differs from
`paramHankel22 μ F` by the unit-modulus phase factor `(z / (‖z‖ : ℂ)) ^ 4`. -/
theorem banachHankel22_complex (μ : ℝ) (F : ℂ → ℂ) {z : ℂ} (hz : z ≠ 0)
    {l : ℂ →L[ℂ] ℂ} (hl : l ∈ supportFunctionals z) :
    banachHankel22 μ F z l = (z / (‖z‖ : ℂ)) ^ 4 * paramHankel22 μ F := by
  have hlw := (mem_supportFunctionals_complex_iff hz).mp hl
  have hz_cne : (‖z‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hz)
  have hd (k : ℕ) : iteratedFDeriv ℂ k F 0 (fun _ : Fin k ↦ z) = z ^ k * iteratedDeriv k F 0 := by
    rw [iteratedFDeriv_apply_eq_iteratedDeriv_mul_prod]; simp [smul_eq_mul]
  rw [banachHankel22_def, paramHankel22_def, hlw, hlw, hlw, hd 2, hd 3, hd 4,
    Complex.taylorCoeffZero_two, Complex.taylorCoeffZero_three, Complex.taylorCoeffZero_four]
  field_simp [hz, hz_cne]

/-- On `ℂ`, for `z ≠ 0` and `l ∈ supportFunctionals z`, the modulus of `banachHankel22 μ F z l`
coincides with `‖paramHankel22 μ F‖`. -/
theorem norm_banachHankel22_complex (μ : ℝ) (F : ℂ → ℂ) {z : ℂ} (hz : z ≠ 0)
    {l : ℂ →L[ℂ] ℂ} (hl : l ∈ supportFunctionals z) :
    ‖banachHankel22 μ F z l‖ = ‖paramHankel22 μ F‖ := by
  rw [banachHankel22_complex μ F hz hl, norm_mul, norm_pow, norm_div, Complex.norm_real,
    Real.norm_of_nonneg (norm_nonneg z), div_self (norm_ne_zero_iff.mpr hz), one_pow, one_mul]

end HankelDefs

/-! #### Radial Fréchet calculus for `w ↦ f w • w` -/

section RadialCalculus

private lemma iteratedDeriv_differentiableOn {U : Set ℂ} (hU : IsOpen U) {g : ℂ → ℂ}
    (hg : DifferentiableOn ℂ g U) : ∀ k : ℕ, DifferentiableOn ℂ (iteratedDeriv k g) U
  | 0 => by simpa [iteratedDeriv_zero] using hg
  | k + 1 => by rw [iteratedDeriv_succ]; exact (iteratedDeriv_differentiableOn hU hg k).deriv hU

private lemma iteratedDeriv_mul_id_left {U : Set ℂ} (hU : IsOpen U) {g : ℂ → ℂ}
    (hg : DifferentiableOn ℂ g U) :
    ∀ (m : ℕ) {ζ : ℂ}, ζ ∈ U →
      iteratedDeriv (m + 1) (fun w : ℂ ↦ w * g w) ζ =
        ζ * iteratedDeriv (m + 1) g ζ + ((m + 1 : ℕ) : ℂ) * iteratedDeriv m g ζ
  | 0, ζ, hζ => by
    have hg_at := (hg.differentiableAt (hU.mem_nhds hζ)).hasDerivAt
    rw [zero_add, iteratedDeriv_one, iteratedDeriv_one, iteratedDeriv_zero,
      ((hasDerivAt_id' ζ).fun_mul hg_at).deriv]
    push_cast; ring
  | m + 1, ζ, hζ => by
    have hev : iteratedDeriv (m + 1) (fun w : ℂ ↦ w * g w) =ᶠ[𝓝 ζ]
        fun w : ℂ ↦ w * iteratedDeriv (m + 1) g w + ((m + 1 : ℕ) : ℂ) * iteratedDeriv m g w :=
      Filter.eventually_of_mem (hU.mem_nhds hζ) fun w hw ↦ iteratedDeriv_mul_id_left hU hg m hw
    have hd_k (k : ℕ) : HasDerivAt (iteratedDeriv k g) (iteratedDeriv (k + 1) g ζ) ζ := by
      have h := ((iteratedDeriv_differentiableOn hU hg k).differentiableAt
        (hU.mem_nhds hζ)).hasDerivAt
      rwa [← iteratedDeriv_succ] at h
    have hsum := ((hasDerivAt_id' ζ).fun_mul (hd_k (m + 1))).fun_add
      ((hd_k m).const_mul ((m + 1 : ℕ) : ℂ))
    rw [show m + 1 + 1 = (m + 1) + 1 from rfl, iteratedDeriv_succ, hev.deriv_eq, hsum.deriv]
    push_cast; ring

private lemma snoc_const_eq_update {X : Type*} (k : ℕ) (z w : X) :
    Fin.snoc (fun _ : Fin k ↦ z) w = Function.update (fun _ : Fin (k + 1) ↦ z) (Fin.last k) w := by
  ext i; refine Fin.lastCases (by simp) (fun _ ↦ by simp [Fin.castSucc_ne_last]) i

section NoCompleteNeeded

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]

/-- First Fréchet derivative of a radial scalar-times-identity mapping `w ↦ f w • w` at any point
`z ∈ Metric.ball (0 : X) 1` in direction `η : X`. -/
theorem fderiv_smul_id_apply {f : X → ℂ} (hf : DifferentiableOn ℂ f (Metric.ball (0 : X) 1))
    {z : X} (hz : z ∈ Metric.ball (0 : X) 1) (η : X) :
    fderiv ℂ (fun w : X ↦ f w • w) z η = fderiv ℂ f z η • z + f z • η := by
  have hf_at : DifferentiableAt ℂ f z := hf.differentiableAt (Metric.isOpen_ball.mem_nhds hz)
  have hd := DFunLike.congr_fun (hf_at.hasFDerivAt.smul (hasFDerivAt_id z)).fderiv η
  change fderiv ℂ (fun w : X ↦ f w • w) z η =
    (f z • ContinuousLinearMap.id ℂ X + (fderiv ℂ f z).smulRight z) η at hd
  rw [hd, add_apply, smul_apply, ContinuousLinearMap.id_apply,
    ContinuousLinearMap.smulRight_apply, add_comm]

/-- Radial evaluation at `η = z` of the Fréchet derivative of `w ↦ f w • w`. -/
theorem fderiv_smul_id_apply_self {f : X → ℂ} (hf : DifferentiableOn ℂ f (Metric.ball (0 : X) 1))
    {z : X} (hz : z ∈ Metric.ball (0 : X) 1) :
    fderiv ℂ (fun w : X ↦ f w • w) z z = (f z + fderiv ℂ f z z) • z := by
  rw [fderiv_smul_id_apply hf hz z, add_smul, add_comm]

/-- Radial eigenvector inversion formula: if `F(w) = f(w) • w` has invertible Fréchet derivative at
a nonzero point `z ∈ Metric.ball (0 : X) 1`, then `f z + fderiv ℂ f z z ≠ 0` and
`(fderiv ℂ F z).inverse z = (f z + fderiv ℂ f z z)⁻¹ • z`. -/
theorem inverse_fderiv_smul_id_apply_self {f : X → ℂ}
    (hf : DifferentiableOn ℂ f (Metric.ball (0 : X) 1)) {z : X} (hz : z ∈ Metric.ball (0 : X) 1)
    (hinv : (fderiv ℂ (fun w : X ↦ f w • w) z).IsInvertible) (hz0 : z ≠ 0) :
    f z + fderiv ℂ f z z ≠ 0 ∧
      (fderiv ℂ (fun w : X ↦ f w • w) z).inverse z = (f z + fderiv ℂ f z z)⁻¹ • z := by
  have hself := fderiv_smul_id_apply_self hf hz
  have hc : f z + fderiv ℂ f z z ≠ 0 := fun h0 ↦ by
    rw [h0, zero_smul] at hself; exact hz0 (hinv.injective (hself.trans (map_zero _).symm))
  exact ⟨hc, hinv.inverse_apply_eq.mpr
    (by rw [map_smul, hself, smul_smul, inv_mul_cancel₀ hc, one_smul])⟩

/-- Radial scalar-multiple inversion formula: under the hypotheses of
`inverse_fderiv_smul_id_apply_self`, `(fderiv ℂ F z).inverse (s • z) = (s / (f z + Df(z)z)) • z`.
-/
theorem inverse_fderiv_smul_id_apply_smul {f : X → ℂ}
    (hf : DifferentiableOn ℂ f (Metric.ball (0 : X) 1)) {z : X} (hz : z ∈ Metric.ball (0 : X) 1)
    (hinv : (fderiv ℂ (fun w : X ↦ f w • w) z).IsInvertible) (hz0 : z ≠ 0) (s : ℂ) :
    (fderiv ℂ (fun w : X ↦ f w • w) z).inverse (s • z) =
      (s / (f z + fderiv ℂ f z z)) • z := by
  rw [map_smul, (inverse_fderiv_smul_id_apply_self hf hz hinv hz0).2, smul_smul, div_eq_mul_inv]

end NoCompleteNeeded

section CompleteSpaceRadial

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X]

/-- Higher Fréchet derivative formula at `0` for `F(w) = f(w) • w`:
$$D^{m+1} F(0)(z, \dots, z) = (m + 1)\, D^m f(0)(z, \dots, z)\, z.$$ -/
theorem iteratedFDeriv_smul_id_zero {f : X → ℂ}
    (hf : DifferentiableOn ℂ f (Metric.ball (0 : X) 1)) (m : ℕ) (z : X) :
    iteratedFDeriv ℂ (m + 1) (fun w : X ↦ f w • w) 0 (fun _ ↦ z) =
      (((m + 1 : ℕ) : ℂ) * iteratedFDeriv ℂ m f 0 (fun _ ↦ z)) • z := by
  let F : X → X := fun w ↦ f w • w
  have hF : DifferentiableOn ℂ F (Metric.ball (0 : X) 1) := hf.smul differentiableOn_id
  have h0 : (0 : X) ∈ Metric.ball (0 : X) 1 := Metric.mem_ball_self zero_lt_one
  rw [← hF.iteratedDeriv_comp_smul_eq_iteratedFDeriv Metric.isOpen_ball h0 z (m + 1)]
  let U : Set ℂ := (fun ζ : ℂ ↦ ζ • z) ⁻¹' Metric.ball (0 : X) 1
  have hU_open : IsOpen U := Metric.isOpen_ball.preimage (continuous_id.smul continuous_const)
  have h0U : (0 : ℂ) ∈ U := by simp [U]
  let g : ℂ → ℂ := fun ζ ↦ f (0 + ζ • z)
  have hg_diff : DifferentiableOn ℂ g U := fun ζ hζ ↦ by
    have hmem : 0 + ζ • z ∈ Metric.ball (0 : X) 1 := by simpa [U] using hζ
    exact ((hf.differentiableAt (Metric.isOpen_ball.mem_nhds hmem)).comp ζ
      ((differentiableAt_const (0 : X)).add (differentiableAt_id.smul_const z)))
      |>.differentiableWithinAt
  have hmul_cd : ContDiffAt ℂ (m + 1) (fun ζ : ℂ ↦ ζ * g ζ) 0 :=
    (contDiffAt_id.mul ((hg_diff.contDiffOn hU_open).contDiffAt (hU_open.mem_nhds h0U))).of_le
      le_top
  rw [show (fun ζ : ℂ ↦ F (0 + ζ • z)) = fun ζ : ℂ ↦ (ζ * g ζ) • z by
      ext ζ; simp [F, g, mul_comm, smul_smul],
    iteratedDeriv_smul_const hmul_cd z, iteratedDeriv_mul_id_left hU_open hg_diff m h0U,
    zero_mul, zero_add, hf.iteratedDeriv_comp_smul_eq_iteratedFDeriv Metric.isOpen_ball h0 z m]

/-- Support-functional Taylor formula at `0` for `F(w) = f(w) • w`: for `l ∈ supportFunctionals z`,
$$\frac{l(D^{m+1} F(0)(z^{m+1}))}{(m + 1)!} = \frac{D^m f(0)(z^m)}{m!}\, \|z\|.$$ -/
theorem supportFunctional_iteratedFDeriv_smul_id_zero {f : X → ℂ}
    (hf : DifferentiableOn ℂ f (Metric.ball (0 : X) 1)) (m : ℕ) {z : X}
    {l : X →L[ℂ] ℂ} (hl : l ∈ supportFunctionals z) :
    l (iteratedFDeriv ℂ (m + 1) (fun w : X ↦ f w • w) 0 (fun _ ↦ z)) /
        (((m + 1).factorial : ℕ) : ℂ) =
      (iteratedFDeriv ℂ m f 0 (fun _ ↦ z) / (m.factorial : ℂ)) * (‖z‖ : ℂ) := by
  have hm1_ne : ((m + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m)
  have hmfac_ne : (m.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
  rw [iteratedFDeriv_smul_id_zero hf m z, map_smul, (mem_supportFunctionals_iff.mp hl).1,
    smul_eq_mul, Nat.factorial_succ, Nat.cast_mul]
  field_simp [hm1_ne, hmfac_ne]

/-- Radial reduction of `banachHankel22` for `F(w) = f(w) • w` along a nonzero vector `z : X` and
`l ∈ supportFunctionals z`, in terms of the unit vector `z₀ = (‖z‖ : ℂ)⁻¹ • z`. -/
theorem banachHankel22_smul_id (μ : ℝ) {f : X → ℂ}
    (hf : DifferentiableOn ℂ f (Metric.ball (0 : X) 1)) {z : X} (hz : z ≠ 0)
    {l : X →L[ℂ] ℂ} (hl : l ∈ supportFunctionals z) :
    let z₀ : X := (‖z‖ : ℂ)⁻¹ • z
    banachHankel22 μ (fun w : X ↦ f w • w) z l =
      (μ : ℂ) * fderiv ℂ f 0 z₀ * (iteratedFDeriv ℂ 3 f 0 (fun _ ↦ z₀) / 6) -
        (iteratedFDeriv ℂ 2 f 0 (fun _ ↦ z₀) / 2) ^ 2 := by
  intro z₀
  have hz_cne : (‖z‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hz)
  have hz_eq : z = (‖z‖ : ℂ) • z₀ := by
    dsimp only [z₀]; rw [smul_smul, mul_inv_cancel₀ hz_cne, one_smul]
  have hscale (k : ℕ) : iteratedFDeriv ℂ k f 0 (fun _ ↦ z) =
      (‖z‖ : ℂ) ^ k * iteratedFDeriv ℂ k f 0 (fun _ ↦ z₀) := by
    conv_lhs => rw [hz_eq]
    simpa [smul_eq_mul] using
      (iteratedFDeriv ℂ k f 0).map_smul_univ (fun _ : Fin k ↦ (‖z‖ : ℂ)) (fun _ ↦ z₀)
  have h2 := supportFunctional_iteratedFDeriv_smul_id_zero hf 1 hl
  have h3 := supportFunctional_iteratedFDeriv_smul_id_zero hf 2 hl
  have h4 := supportFunctional_iteratedFDeriv_smul_id_zero hf 3 hl
  simp only [Nat.factorial] at h2 h3 h4; push_cast at h2 h3 h4
  have h2' : l (iteratedFDeriv ℂ 2 (fun w : X ↦ f w • w) 0 (fun _ ↦ z)) / (2 * (‖z‖ : ℂ) ^ 2) =
      fderiv ℂ f 0 z₀ := by
    rw [← div_div, h2, hscale 1, iteratedFDeriv_one_apply]; field_simp [hz_cne]
  have h3' : l (iteratedFDeriv ℂ 3 (fun w : X ↦ f w • w) 0 (fun _ ↦ z)) / (6 * (‖z‖ : ℂ) ^ 3) =
      iteratedFDeriv ℂ 2 f 0 (fun _ ↦ z₀) / 2 := by
    rw [← div_div, h3, hscale 2]; field_simp [hz_cne]
  have h4' : l (iteratedFDeriv ℂ 4 (fun w : X ↦ f w • w) 0 (fun _ ↦ z)) / (24 * (‖z‖ : ℂ) ^ 4) =
      iteratedFDeriv ℂ 3 f 0 (fun _ ↦ z₀) / 6 := by
    rw [← div_div, h4, hscale 3]; field_simp [hz_cne]
  rw [banachHankel22_def, h2', h3', h4']

/-- Radial reduction of `polydiskHankelVec` for `F(w) = f(w) • w` at any vector `z : X`. -/
theorem polydiskHankelVec_smul_id (μ : ℝ) {f : X → ℂ}
    (hf : DifferentiableOn ℂ f (Metric.ball (0 : X) 1)) (z : X) :
    polydiskHankelVec μ (fun w : X ↦ f w • w) z =
      ((iteratedFDeriv ℂ 2 f 0 (fun _ ↦ z) / 2) ^ 2 -
        (μ : ℂ) * fderiv ℂ f 0 z * (iteratedFDeriv ℂ 3 f 0 (fun _ ↦ z) / 6)) • z := by
  let F : X → X := fun w ↦ f w • w
  have hd2 := iteratedFDeriv_smul_id_zero hf 1 z
  have hd3 := iteratedFDeriv_smul_id_zero hf 2 z
  have hd4 := iteratedFDeriv_smul_id_zero hf 3 z
  push_cast at hd2 hd3 hd4; rw [iteratedFDeriv_one_apply] at hd2
  have harg2 : (2 : ℂ)⁻¹ • iteratedFDeriv ℂ 2 F 0 (fun _ ↦ z) = fderiv ℂ f 0 z • z := by
    rw [hd2, smul_smul]; congr 1; ring
  have harg3 : (6 : ℂ)⁻¹ • iteratedFDeriv ℂ 3 F 0 (fun _ ↦ z) =
      (iteratedFDeriv ℂ 2 f 0 (fun _ ↦ z) / 2) • z := by rw [hd3, smul_smul]; congr 1; ring
  rw [polydiskHankelVec_def, show (fun w : X ↦ f w • w) = F from rfl, harg2, harg3,
    snoc_const_eq_update 2 z, snoc_const_eq_update 3 z,
    (iteratedFDeriv ℂ 3 F 0).map_update_smul, (iteratedFDeriv ℂ 4 F 0).map_update_smul,
    Function.update_eq_self, Function.update_eq_self, hd3, hd4]
  simp only [smul_smul, ← sub_smul]; congr 1; ring

/-- Second Fréchet derivative diagonal plus first Fréchet derivative of `F(w) = f(w) • w` at any
point `z ∈ Metric.ball (0 : X) 1`:
$$D^2 F(z)(z, z) + DF(z)z = (f(z) + 3\, Df(z)z + D^2 f(z)(z, z))\, z.$$ -/
theorem iteratedFDeriv_two_smul_id_diag_add_fderiv {f : X → ℂ}
    (hf : DifferentiableOn ℂ f (Metric.ball (0 : X) 1)) {z : X} (hz : z ∈ Metric.ball (0 : X) 1) :
    iteratedFDeriv ℂ 2 (fun w : X ↦ f w • w) z (fun _ ↦ z) +
        fderiv ℂ (fun w : X ↦ f w • w) z z =
      (f z + 3 * fderiv ℂ f z z + iteratedFDeriv ℂ 2 f z (fun _ ↦ z)) • z := by
  let F : X → X := fun w ↦ f w • w
  have hF : DifferentiableOn ℂ F (Metric.ball (0 : X) 1) := hf.smul differentiableOn_id
  rw [← hF.iteratedDeriv_comp_smul_eq_iteratedFDeriv Metric.isOpen_ball hz z 2,
    fderiv_smul_id_apply_self hf hz]
  let U : Set ℂ := (fun ζ : ℂ ↦ z + ζ • z) ⁻¹' Metric.ball (0 : X) 1
  have hU_open : IsOpen U :=
    Metric.isOpen_ball.preimage (continuous_const.add (continuous_id.smul continuous_const))
  have h0U : (0 : ℂ) ∈ U := by simpa [U] using hz
  let g : ℂ → ℂ := fun ζ ↦ f (z + ζ • z)
  have hg_diff : DifferentiableOn ℂ g U := fun ζ hζ ↦
    ((hf.differentiableAt (Metric.isOpen_ball.mem_nhds hζ)).comp ζ
      ((differentiableAt_const z).add (differentiableAt_id.smul_const z)))
      |>.differentiableWithinAt
  have hprod_cd : ContDiffAt ℂ 2 (fun ζ : ℂ ↦ (1 + ζ) * g ζ) 0 :=
    ((contDiffAt_const.add contDiffAt_id).mul
      ((hg_diff.contDiffOn hU_open).contDiffAt (hU_open.mem_nhds h0U))).of_le le_top
  have hderiv1 : Filter.EventuallyEq (𝓝 (0 : ℂ))
      (deriv fun w : ℂ ↦ (1 + w) * g w) (fun ζ : ℂ ↦ g ζ + (1 + ζ) * deriv g ζ) := by
    filter_upwards [hU_open.mem_nhds h0U] with ζ hζ
    have h1w : HasDerivAt (fun w : ℂ ↦ 1 + w) 1 ζ :=
      by simpa using (hasDerivAt_id' ζ).const_add (1 : ℂ)
    rw [(h1w.fun_mul (hg_diff.differentiableAt (hU_open.mem_nhds hζ)).hasDerivAt).deriv, one_mul]
  have hg_d1 := (hg_diff.differentiableAt (hU_open.mem_nhds h0U)).hasDerivAt
  have hg_d2 := ((hg_diff.deriv hU_open).differentiableAt (hU_open.mem_nhds h0U)).hasDerivAt
  have h10 : HasDerivAt (fun w : ℂ ↦ 1 + w) 1 0 :=
    by simpa using (hasDerivAt_id' (0 : ℂ)).const_add (1 : ℂ)
  have hd2_scalar : iteratedDeriv 2 (fun ζ : ℂ ↦ (1 + ζ) * g ζ) 0 =
      2 * iteratedDeriv 1 g 0 + iteratedDeriv 2 g 0 := by
    calc iteratedDeriv 2 (fun ζ : ℂ ↦ (1 + ζ) * g ζ) 0
        = deriv (deriv fun w : ℂ ↦ (1 + w) * g w) 0 := by rw [iteratedDeriv_succ, iteratedDeriv_one]
      _ = deriv g 0 + (1 * deriv g 0 + (1 + 0) * deriv (deriv g) 0) := by
          rw [hderiv1.deriv_eq, (hg_d1.fun_add (h10.fun_mul hg_d2)).deriv]
      _ = 2 * iteratedDeriv 1 g 0 + iteratedDeriv 2 g 0 := by
          rw [iteratedDeriv_one, iteratedDeriv_succ, iteratedDeriv_one]; ring
  rw [show (fun ζ : ℂ ↦ F (z + ζ • z)) = fun ζ : ℂ ↦ ((1 + ζ) * g ζ) • z by
      ext ζ; dsimp only [F, g]; rw [show z + ζ • z = (1 + ζ) • z by rw [add_smul, one_smul],
        smul_smul, mul_comm],
    iteratedDeriv_smul_const hprod_cd z, hd2_scalar,
    hf.iteratedDeriv_comp_smul_eq_iteratedFDeriv Metric.isOpen_ball hz z 1,
    hf.iteratedDeriv_comp_smul_eq_iteratedFDeriv Metric.isOpen_ball hz z 2,
    iteratedFDeriv_one_apply, ← add_smul]
  congr 1; ring

end CompleteSpaceRadial

end RadialCalculus

/-! #### 1D radial lifts to complex normed and Banach spaces -/

section RadialLifts

section GeneralRadialLift

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]

/-- One-dimensional radial lift `z ↦ dslope φ 0 (L z) • z` of `φ : ℂ → ℂ` along `L : X →L[ℂ] ℂ`. -/
noncomputable def radialLift (φ : ℂ → ℂ) (L : X →L[ℂ] ℂ) (z : X) : X := dslope φ 0 (L z) • z

/-- Definitional formula for `radialLift`. -/
theorem radialLift_def (φ : ℂ → ℂ) (L : X →L[ℂ] ℂ) :
    radialLift φ L = fun z : X ↦ dslope φ 0 (L z) • z := by rfl

/-- Pointwise evaluation of `radialLift`. -/
@[simp, grind =]
theorem radialLift_apply (φ : ℂ → ℂ) (L : X →L[ℂ] ℂ) (z : X) :
    radialLift φ L z = dslope φ 0 (L z) • z := by rfl

private lemma mapsTo_ball_of_opNorm_le_one {L : X →L[ℂ] ℂ} (hL : ‖L‖ ≤ 1) :
    MapsTo L (Metric.ball (0 : X) 1) (Metric.ball (0 : ℂ) 1) := fun z hz ↦ by
  rw [mem_ball_zero_iff] at hz ⊢
  exact (L.le_opNorm z).trans_lt ((mul_le_of_le_one_left (norm_nonneg z) hL).trans_lt hz)

private lemma fderiv_comp_clm_apply {g : ℂ → ℂ} {L : X →L[ℂ] ℂ} {z : X}
    (hg : DifferentiableAt ℂ g (L z)) (η : X) :
    fderiv ℂ (g ∘ L) z η = L η * deriv g (L z) := by
  have hcomp : HasFDerivAt (g ∘ L) ((ContinuousLinearMap.id ℂ ℂ).smulRight (deriv g (L z)) ∘L L)
      z := hg.hasDerivAt.hasFDerivAt.comp z L.hasFDerivAt
  simpa [smul_eq_mul] using DFunLike.congr_fun hcomp.fderiv η

/-- Global biholomorphic radial lift: for every `L : X →L[ℂ] ℂ` with `‖L‖ ≤ 1` and every schlicht
function `φ : ℂ → ℂ`, `radialLift φ L` belongs to $\mathcal{S}(\mathbb{B})$
(`IsNormalizedBiholomorphic`). -/
theorem isNormalizedBiholomorphic_radialLift {L : X →L[ℂ] ℂ} (hL : ‖L‖ ≤ 1)
    {φ : ℂ → ℂ} (hφ : Complex.IsSchlicht φ) : IsNormalizedBiholomorphic (radialLift φ L) := by
  have hφ_norm := hφ.isNormalizedAnalytic
  have hL_maps := mapsTo_ball_of_opNorm_le_one hL
  let f : X → ℂ := fun z ↦ dslope φ 0 (L z)
  have hf_diff : DifferentiableOn ℂ f (Metric.ball (0 : X) 1) :=
    hφ_norm.differentiableOn_dslope.comp L.differentiable.differentiableOn hL_maps
  have hF_diff : DifferentiableOn ℂ (radialLift φ L) (Metric.ball (0 : X) 1) :=
    hf_diff.smul differentiableOn_id
  have hF_norm : IsNormalizedHolomorphicBall (radialLift φ L) := by
    refine ⟨hF_diff, by simp [radialLift_apply], ?_⟩
    ext η
    rw [show radialLift φ L = fun w ↦ f w • w from rfl,
      fderiv_smul_id_apply hf_diff (Metric.mem_ball_self zero_lt_one) η]
    have hf0 : f 0 = 1 := by change dslope φ 0 (L 0) = 1; rw [map_zero, hφ_norm.dslope_zero]
    rw [smul_zero, zero_add, hf0, one_smul, ContinuousLinearMap.id_apply]
  let U₁ : Set ℂ := Metric.ball 0 1
  let V₁ : Set ℂ := φ '' U₁
  let ψ : ℂ → ℂ := Function.invFunOn φ U₁
  have hV₁_open := TauCeti.isOpen_image_of_differentiableOn_of_injOn Metric.isOpen_ball
    hφ.differentiableOn hφ.injOn
  have h0_U₁ : (0 : ℂ) ∈ U₁ := Metric.mem_ball_self zero_lt_one
  have hψ_diff := DifferentiableOn.invFunOn hφ.differentiableOn Metric.isOpen_ball hφ.injOn
  have hψ_left : LeftInvOn ψ φ U₁ := hφ.injOn.leftInvOn_invFunOn
  have hψ_right : RightInvOn ψ φ V₁ := fun _ hw ↦ Function.invFunOn_eq hw
  have hψ0 : ψ 0 = 0 := by simpa [hφ_norm.map_zero] using hψ_left h0_U₁
  have hderiv_ψ0 : deriv ψ 0 = 1 := by
    have hd := (TauCeti.hasDerivAt_invFunOn hφ.differentiableOn Metric.isOpen_ball hφ.injOn
      h0_U₁).deriv
    rwa [hφ_norm.map_zero, hφ_norm.deriv_zero, inv_one] at hd
  have hdψ_diff : DifferentiableOn ℂ (dslope ψ 0) V₁ :=
    (Complex.differentiableOn_dslope (hV₁_open.mem_nhds ⟨0, h0_U₁, hφ_norm.map_zero⟩)).mpr hψ_diff
  let G : X → X := fun w ↦ dslope ψ 0 (L w) • w
  have hG_diff_pre : DifferentiableOn ℂ G (L ⁻¹' V₁) :=
    (hdψ_diff.comp L.differentiable.differentiableOn (mapsTo_preimage L V₁)).smul
      differentiableOn_id
  have hLF (z : X) : L (radialLift φ L z) = φ (L z) := by
    rw [radialLift_apply, map_smul, smul_eq_mul, mul_comm, ← hφ_norm.eq_mul_dslope]
  have hLG (w : X) : L (G w) = ψ (L w) := by
    have hs := sub_smul_dslope ψ 0 (L w)
    rw [sub_zero, smul_eq_mul, hψ0, sub_zero] at hs; rw [map_smul, smul_eq_mul, mul_comm]; exact hs
  have hGF : LeftInvOn G (radialLift φ L) (Metric.ball (0 : X) 1) := fun z hz ↦ by
    have hLz : L z ∈ U₁ := hL_maps hz
    by_cases hLz0 : L z = 0
    · dsimp only [G]
      rw [hLF z, radialLift_apply, hLz0, hφ_norm.map_zero, dslope_same, dslope_same,
        hderiv_ψ0, hφ_norm.deriv_zero, one_smul, one_smul]
    · have hφLz_ne : φ (L z) ≠ 0 := fun h0 ↦
        hLz0 (hφ.injOn hLz h0_U₁ (h0.trans hφ_norm.map_zero.symm))
      dsimp only [G]
      rw [hLF z, dslope_of_ne _ hφLz_ne, slope_def_field, hψ0, sub_zero, sub_zero, hψ_left hLz,
        radialLift_apply, hφ_norm.dslope_eq_div hLz0, smul_smul,
        show (L z / φ (L z)) * (φ (L z) / L z) = 1 by field_simp [hLz0, hφLz_ne], one_smul]
  have hFG (w : X) (hw : L w ∈ V₁) : radialLift φ L (G w) = w := by
    by_cases hLw0 : L w = 0
    · rw [radialLift_apply, hLG w]; dsimp only [G]
      rw [hLw0, hψ0, dslope_same, dslope_same, hφ_norm.deriv_zero, hderiv_ψ0, one_smul, one_smul]
    · have hψLw_ne : ψ (L w) ≠ 0 := fun h0 ↦
        hLw0 ((hψ_right hw).symm.trans ((congrArg φ h0).trans hφ_norm.map_zero))
      rw [radialLift_apply, hLG w, hφ_norm.dslope_eq_div hψLw_ne, hψ_right hw]
      dsimp only [G]
      rw [dslope_of_ne _ hLw0, slope_def_field, hψ0, sub_zero, sub_zero, smul_smul,
        show (L w / ψ (L w)) * (ψ (L w) / L w) = 1 by field_simp [hLw0, hψLw_ne], one_smul]
  have himg_eq : radialLift φ L '' Metric.ball (0 : X) 1 =
      (L ⁻¹' V₁) ∩ G ⁻¹' Metric.ball (0 : X) 1 := by
    ext w; simp only [Set.mem_image, Set.mem_inter_iff, Set.mem_preimage]
    refine ⟨?_, fun ⟨hwV, hGw⟩ ↦ ⟨G w, hGw, hFG w hwV⟩⟩
    rintro ⟨z, hz, rfl⟩; exact ⟨⟨L z, hL_maps hz, (hLF z).symm⟩, by rw [hGF hz]; exact hz⟩
  have himg_open : IsOpen (radialLift φ L '' Metric.ball (0 : X) 1) := by
    rw [himg_eq]
    exact hG_diff_pre.continuousOn.isOpen_inter_preimage (hV₁_open.preimage L.continuous)
      Metric.isOpen_ball
  exact ⟨hF_norm, himg_open, Complex.IsBiholomorphicOn.of_inv hF_diff
    (hG_diff_pre.mono (by rw [himg_eq]; exact inter_subset_left))
    (mapsTo_image _ _) (by rw [himg_eq]; exact fun _ hw ↦ hw.2)
    hGF (by rw [himg_eq]; exact fun w hw ↦ hFG w hw.1)⟩

/-- Starlike radial lift: if `0 ≤ α`, `‖L‖ ≤ 1`, and `Complex.IsStarlikeOfOrder α φ`, then
`radialLift φ L` is both normalized biholomorphic and starlike of order `α`
(`IsStarlikeOfOrderBall α`). -/
theorem isStarlikeOfOrderBall_radialLift {α : ℝ} (hα : 0 ≤ α) {L : X →L[ℂ] ℂ} (hL : ‖L‖ ≤ 1)
    {φ : ℂ → ℂ} (hφ : Complex.IsStarlikeOfOrder α φ) :
    IsNormalizedBiholomorphic (radialLift φ L) ∧ IsStarlikeOfOrderBall α (radialLift φ L) := by
  have hsch := hφ.isSchlicht hα
  have hbihol := isNormalizedBiholomorphic_radialLift hL hsch
  refine ⟨hbihol, (isStarlikeOfOrderBall_of_nonneg_iff hα).mpr
    ⟨hbihol.isNormalizedLocallyBiholomorphic, fun z hz hz0 l hl ↦ ?_⟩⟩
  have hL_maps := mapsTo_ball_of_opNorm_le_one hL
  have hLz : L z ∈ Metric.ball (0 : ℂ) 1 := hL_maps hz
  let f : X → ℂ := dslope φ 0 ∘ L
  have hf_diff : DifferentiableOn ℂ f (Metric.ball (0 : X) 1) :=
    hsch.isNormalizedAnalytic.differentiableOn_dslope.comp L.differentiable.differentiableOn hL_maps
  have hdf_z := fderiv_comp_clm_apply
    (hsch.isNormalizedAnalytic.differentiableOn_dslope.differentiableAt
      (Metric.isOpen_ball.mem_nhds hLz)) z
  have hinv_z := hbihol.isNormalizedLocallyBiholomorphic.2 z hz
  have hf_ne : dslope φ 0 (L z) ≠ 0 := (Complex.isStarlikeOfOrder_iff.mp hφ).2.1 (L z) hLz
  have hsum_ne' : dslope φ 0 (L z) + L z * deriv (dslope φ 0) (L z) ≠ 0 := by
    simpa [f, hdf_z] using (inverse_fderiv_smul_id_apply_self hf_diff hz hinv_z hz0).1
  have hz_cne : (‖z‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hz0)
  change α < ((‖z‖ : ℂ) / l ((fderiv ℂ (fun w ↦ f w • w) z).inverse (f z • z))).re
  rw [inverse_fderiv_smul_id_apply_smul hf_diff hz hinv_z hz0 (f z), map_smul,
    (mem_supportFunctionals_iff.mp hl).1, smul_eq_mul,
    show (‖z‖ : ℂ) / ((f z / (f z + fderiv ℂ f z z)) * (‖z‖ : ℂ)) =
      Complex.logDerivNormalized φ (L z) by
      rw [Complex.logDerivNormalized_def, hdf_z]; dsimp only [f, Function.comp_apply]
      field_simp [hf_ne, hsum_ne', hz_cne]]
  exact (Complex.isStarlikeOfOrder_iff.mp hφ).2.2 (L z) hLz

end GeneralRadialLift

section CompleteRadialLift

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X]

/-- Quasi-convex type-$B$ radial lift: if `‖L‖ ≤ 1` and `Complex.IsConvexAnalytic φ`, then
`radialLift φ L` belongs to $\mathcal{K}_B(\mathbb{B})$ (`IsQuasiConvexTypeB`). -/
theorem isQuasiConvexTypeB_radialLift {L : X →L[ℂ] ℂ} (hL : ‖L‖ ≤ 1)
    {φ : ℂ → ℂ} (hφ : Complex.IsConvexAnalytic φ) : IsQuasiConvexTypeB (radialLift φ L) := by
  have hbihol := isNormalizedBiholomorphic_radialLift hL hφ.isSchlicht
  rw [isQuasiConvexTypeB_iff]
  refine ⟨hbihol, fun z hz hz0 l hl ↦ ?_⟩
  have hL_maps := mapsTo_ball_of_opNorm_le_one hL
  let ζ : ℂ := L z
  have hζ : ζ ∈ Metric.ball (0 : ℂ) 1 := hL_maps hz
  let g : ℂ → ℂ := dslope φ 0
  have hg_diff := hφ.isNormalizedAnalytic.differentiableOn_dslope
  let f : X → ℂ := g ∘ L
  have hf_diff : DifferentiableOn ℂ f (Metric.ball (0 : X) 1) :=
    hg_diff.comp L.differentiable.differentiableOn hL_maps
  have hdf_z := fderiv_comp_clm_apply (hg_diff.differentiableAt (Metric.isOpen_ball.mem_nhds hζ)) z
  have hd2f_z : iteratedFDeriv ℂ 2 f z (fun _ ↦ z) = ζ ^ 2 * deriv (deriv g) ζ := by
    rw [← hf_diff.iteratedDeriv_comp_smul_eq_iteratedFDeriv Metric.isOpen_ball hz z 2,
      show (fun t : ℂ ↦ f (z + t • z)) = fun t : ℂ ↦ g (ζ + t * ζ) by
        ext t; simp [f, ζ, map_add, map_smul, smul_eq_mul]]
    let V : Set ℂ := (fun t : ℂ ↦ ζ + t * ζ) ⁻¹' Metric.ball (0 : ℂ) 1
    have hV_open : IsOpen V :=
      Metric.isOpen_ball.preimage (continuous_const.add (continuous_id.mul continuous_const))
    have h0V : (0 : ℂ) ∈ V := by simpa [V] using hζ
    have hd1_ev : Filter.EventuallyEq (𝓝 (0 : ℂ))
        (deriv fun s : ℂ ↦ g (ζ + s * ζ)) (fun t : ℂ ↦ deriv g (ζ + t * ζ) * ζ) := by
      filter_upwards [hV_open.mem_nhds h0V] with t ht
      have hlin : HasDerivAt (fun s : ℂ ↦ ζ + s * ζ) ζ t :=
        by simpa using ((hasDerivAt_id' t).mul_const ζ).const_add ζ
      exact ((hg_diff.differentiableAt (Metric.isOpen_ball.mem_nhds ht)).hasDerivAt.comp t
        hlin).deriv
    have hdg_at : HasDerivAt (deriv g) (deriv (deriv g) (ζ + (0 : ℂ) * ζ)) (ζ + (0 : ℂ) * ζ) := by
      simpa using ((hg_diff.deriv Metric.isOpen_ball).differentiableAt
        (Metric.isOpen_ball.mem_nhds hζ)).hasDerivAt
    have hlin0 : HasDerivAt (fun s : ℂ ↦ ζ + s * ζ) ζ 0 :=
      by simpa using ((hasDerivAt_id' (0 : ℂ)).mul_const ζ).const_add ζ
    have hcomp_d2 : HasDerivAt (fun t : ℂ ↦ deriv g (ζ + t * ζ) * ζ)
        ((deriv (deriv g) (ζ + 0 * ζ) * ζ) * ζ) 0 := by
      simpa [Function.comp_def] using (hdg_at.comp (0 : ℂ) hlin0).mul_const ζ
    rw [iteratedDeriv_succ, iteratedDeriv_one, hd1_ev.deriv_eq, hcomp_d2.deriv]; simp; ring
  have hφ_eq : (fun w ↦ w * g w) = φ :=
    funext fun w ↦ (hφ.isNormalizedAnalytic.eq_mul_dslope w).symm
  have hd1φ_ev : Filter.EventuallyEq (𝓝 ζ) (deriv φ) (fun w : ℂ ↦ g w + w * deriv g w) := by
    filter_upwards [Metric.isOpen_ball.mem_nhds hζ] with w hw
    have hprod := ((hasDerivAt_id' w).fun_mul
      (hg_diff.differentiableAt (Metric.isOpen_ball.mem_nhds hw)).hasDerivAt).deriv
    rwa [hφ_eq, one_mul] at hprod
  have hd1φ_ζ : deriv φ ζ = g ζ + ζ * deriv g ζ := hd1φ_ev.self_of_nhds
  have hd2φ_ζ : deriv (deriv φ) ζ = 2 * deriv g ζ + ζ * deriv (deriv g) ζ := by
    have hg_ζ := (hg_diff.differentiableAt (Metric.isOpen_ball.mem_nhds hζ)).hasDerivAt
    have hdg_ζ := ((hg_diff.deriv Metric.isOpen_ball).differentiableAt
      (Metric.isOpen_ball.mem_nhds hζ)).hasDerivAt
    rw [hd1φ_ev.deriv_eq, (hg_ζ.fun_add ((hasDerivAt_id' ζ).fun_mul hdg_ζ)).deriv]; ring
  have hinv_z := hbihol.isNormalizedLocallyBiholomorphic.2 z hz
  have hdφ_ne : deriv φ ζ ≠ 0 := hφ.deriv_ne_zero hζ
  change 0 < (l ((fderiv ℂ (fun w ↦ f w • w) z).inverse
    (iteratedFDeriv ℂ 2 (fun w ↦ f w • w) z (fun _ ↦ z) +
      fderiv ℂ (fun w ↦ f w • w) z z))).re
  rw [iteratedFDeriv_two_smul_id_diag_add_fderiv hf_diff hz,
    inverse_fderiv_smul_id_apply_smul hf_diff hz hinv_z hz0, map_smul,
    (mem_supportFunctionals_iff.mp hl).1, smul_eq_mul]
  have hscalar : ((f z + 3 * fderiv ℂ f z z + iteratedFDeriv ℂ 2 f z (fun _ ↦ z)) /
      (f z + fderiv ℂ f z z)) * (‖z‖ : ℂ) =
      (‖z‖ : ℂ) * (1 + ζ * deriv (deriv φ) ζ / deriv φ ζ) := by
    have hden : f z + fderiv ℂ f z z = deriv φ ζ := by
      dsimp only [f, Function.comp_apply]; rw [hdf_z, hd1φ_ζ]
    have hnum : f z + 3 * fderiv ℂ f z z + iteratedFDeriv ℂ 2 f z (fun _ ↦ z) =
        deriv φ ζ + ζ * deriv (deriv φ) ζ := by
      dsimp only [f, Function.comp_apply]; rw [hdf_z, hd2f_z, hd1φ_ζ, hd2φ_ζ]; ring
    rw [hnum, hden]; field_simp [hdφ_ne]
  rw [hscalar, Complex.re_ofReal_mul]
  exact mul_pos (norm_pos_iff.mpr hz0) (hφ.re_one_add_mul_deriv_div_pos hζ)

end CompleteRadialLift

end RadialLifts

end HigherDimHankelAndRadial

end Papers.arxiv_2610_33031

end
