module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Petr N. Vabishchevich, "Splitting schemes
   for problems with memory", arXiv:2606.28883v1, https://arxiv.org/abs/2606.28883v1. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.InnerProductSpace.EnergyCompletion
public import PaperLib.Analysis.PDE.WaveguideScattering.CayleyImpedance
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.InnerProductSpace.Positive
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import TauCeti.Analysis.InnerProductSpace.Coercive

/-!
# Operator Positivity, Energy Norms, and Baseline Schemes Without Memory

This module establishes the operator-theoretic, energy-norm, and baseline-scheme foundations for
formalizing P. N. Vabishchevich, *Splitting schemes for problems with memory*
(`arXiv:2606.28883v1`):

1. **Operator classes and decompositions** (Section 2): bridges `ContinuousLinearMap.IsAccretive`
   (`0 ≤ ⟪A x, x⟫` on a real Hilbert space) and defines `IsStrictlyPositive B`
   (`B.IsSymmetric ∧ ∀ x ≠ 0, 0 < ⟪B x, x⟫`, written `B = B^* > 0` in the paper, equivalent to
   Mathlib's `_root_.IsStrictlyPositive B` in finite dimensions), together with finite additive
   decompositions (eqs. (2.3) and (2.15)).
2. **Energy-space inequalities and Lemma 1** (Sections 2.1 and 4.1): building on
   `ContinuousLinearMap.energyInner` and `ContinuousLinearMap.energyNorm`, we prove the energy
   triangle inequality and Vabishchevich's weighted two-level identity/inequality:
   for `D = D^* > 0`, `σ ≥ 1/2`, and `w = σ • u + (1 - σ) • v`,
   `(‖u‖_D - ‖v‖_D) * ‖w‖_D ≤ ⟪D (u - v), w⟫` whenever `‖v‖_D ≤ ‖u‖_D`, and unconditionally
   `⟪D (u - v), w⟫ ≤ 0 → ‖u‖_D ≤ ‖v‖_D`.
3. **Baseline schemes without memory and exponential-sum kernels** (Sections 2.1--2.2): a priori
   stability estimates for the inhomogeneous continuous Cauchy problem (eqs. (2.1)--(2.4), (2.8)),
   the two-level weighted scheme (eqs. (2.5)--(2.7)), component-wise splitting (eq. (2.9)),
   regularized additive schemes with `σ ≥ p / 2` (eq. (2.10)), additive-averaged schemes
   (eq. (2.11)), and complete monotonicity / Volterra positivity of `k(t) = ∑_i a_i exp(-b_i t)`
   (eqs. (2.13)--(2.15)).

## Main declarations

* `Papers.arxiv_2606_28883.IsAccretive`, `Papers.arxiv_2606_28883.IsStrictlyPositive`,
  `Papers.arxiv_2606_28883.isStrictlyPositive_iff_root_isStrictlyPositive`: accretive and
  symmetric strictly positive operators and their finite-dimensional equivalence with Mathlib's
  `IsStrictlyPositive`.
* `Papers.arxiv_2606_28883.weighted_energyInner_ge`,
  `Papers.arxiv_2606_28883.energyNorm_le_of_weighted_inner_nonpos`: Lemma 1.
* `Papers.arxiv_2606_28883.cauchy_noMemory_norm_le`,
  `Papers.arxiv_2606_28883.weightedScheme_noMemory_stability`,
  `Papers.arxiv_2606_28883.componentSplitting_noMemory_stability`,
  `Papers.arxiv_2606_28883.regularizedAdditiveNoMemory_stability`,
  `Papers.arxiv_2606_28883.additiveAveraged_noMemory_stability`: Section 2.1 stability results.
* `Papers.arxiv_2606_28883.expSumKernel`, `Papers.arxiv_2606_28883.expSumKernel_nonneg`,
  `Papers.arxiv_2606_28883.expSumKernel_deriv_nonpos`,
  `Papers.arxiv_2606_28883.expSumKernel_secondDeriv_nonneg`,
  `Papers.arxiv_2606_28883.expSumKernel_volterra_nonneg`: Section 2.2 memory kernels
  (eqs. (2.13)--(2.14)).

## Source correspondence

* `split-mem.tex` (`arXiv:2606.28883v1`):
  - Section 2.1, eqs. (2.1)--(2.11): `IsAccretive`, `IsStrictlyPositive`,
    `isCauchyNoMemorySol_of_sum`, `cauchy_noMemory_norm_le`, `weightedScheme_noMemory_stability`,
    `componentSplitting_noMemory_stability`, `regularizedAdditiveNoMemory_stability`,
    `additiveAveraged_noMemory_stability`.
  - Section 2.2, eqs. (2.13)--(2.15): `expSumKernel`, `expSumKernel_nonneg`,
    `expSumKernel_deriv_nonpos`, `expSumKernel_secondDeriv_nonneg`,
    `expSumKernel_volterra_nonneg`, `isPositive_sum`, `isStrictlyPositive_sum`.
  - Section 4.1, Lemma 1: `weighted_energyInner_ge`,
    `energyNorm_le_of_weighted_inner_nonpos`.

## Formalization Notes

* Lemma 1 (`\label{l-1}`, Section 4.1, line 442) states `(D(u - v), w) ≥ (‖u‖_D - ‖v‖_D) ‖w‖_D`
  for arbitrary `u, v ∈ H_D`, which requires `‖v‖_D ≤ ‖u‖_D` (e.g., on `ℝ²` with `D = I`,
  `σ = 1/2`, `u = (1, 0)`, `v = (0, 2)`, we have `⟪D(u - v), w⟫ = -3/2 < -√5 / 2 =
  (‖u‖_D - ‖v‖_D) ‖w‖_D`). Under `‖v‖_D ≤ ‖u‖_D` (`weighted_energyInner_ge`), the inequality holds
  sharply, and its downstream consequence `⟪D(u - v), w⟫ ≤ 0 → ‖u‖_D ≤ ‖v‖_D`
  (`energyNorm_le_of_weighted_inner_nonpos`) holds unconditionally for all `u, v`.
-/

public section

noncomputable section

open scoped RealInnerProductSpace

namespace Papers.arxiv_2606_28883

section Operators

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Over a real inner product space `H`, `IsAccretive A` (`A ≥ 0` in the paper) abbreviates
`ContinuousLinearMap.IsAccretive A`. -/
abbrev IsAccretive (A : H →L[ℝ] H) : Prop :=
  PaperLib.ContinuousLinearMap.IsAccretive A

/-- Over a real inner product space `H`, `IsAccretive A` is equivalent to
`0 ≤ ⟪A x, x⟫` for all `x : H`. -/
theorem isAccretive_iff_inner_left {A : H →L[ℝ] H} :
    IsAccretive A ↔ ∀ x : H, 0 ≤ ⟪A x, x⟫ := by
  change PaperLib.ContinuousLinearMap.IsAccretive A ↔ ∀ x : H, 0 ≤ ⟪A x, x⟫
  rw [PaperLib.ContinuousLinearMap.isAccretive_iff]
  refine forall_congr' fun x ↦ ?_
  rw [RCLike.re_to_real, real_inner_comm]

theorem isAccretive_def {A : H →L[ℝ] H} :
    IsAccretive A ↔ ∀ x : H, 0 ≤ ⟪A x, x⟫ :=
  isAccretive_iff_inner_left

theorem isAccretive_zero : IsAccretive (0 : H →L[ℝ] H) :=
  isAccretive_def.mpr fun x ↦ by simp

theorem isAccretive_id : IsAccretive (ContinuousLinearMap.id ℝ H) :=
  isAccretive_def.mpr fun x ↦ by simp

theorem IsAccretive.smul {c : ℝ} (hc : 0 ≤ c) {A : H →L[ℝ] H}
    (hA : IsAccretive A) : IsAccretive (c • A) := by
  rw [isAccretive_def] at hA ⊢
  intro x
  rw [smul_apply, real_inner_smul_left]
  exact mul_nonneg hc (hA x)

/-- Finite sums of accretive operators are accretive (eq. (2.3)). -/
theorem isAccretive_sum {ι : Type*} (s : Finset ι) {A : ι → H →L[ℝ] H}
    (hA : ∀ i ∈ s, IsAccretive (A i)) : IsAccretive (∑ i ∈ s, A i) := by
  rw [isAccretive_iff_inner_left]
  intro x
  rw [sum_apply, sum_inner]
  exact Finset.sum_nonneg fun i hi ↦ isAccretive_iff_inner_left.mp (hA i hi) x

/-- For any accretive operator `B : H →L[ℝ] H` on a Hilbert space `H` and `c > 0`, the operator
`I + c • B` is a unit in `H →L[ℝ] H` (`TauCeti.Analysis.InnerProductSpace.Coercive`). -/
theorem isUnit_id_add_smul_of_isAccretive [CompleteSpace H] {B : H →L[ℝ] H}
    (hB : IsAccretive B) {c : ℝ} (hc : 0 < c) :
    IsUnit (ContinuousLinearMap.id ℝ H + c • B) := by
  refine ContinuousLinearMap.isUnit_of_coercive
    (ContinuousLinearMap.id ℝ H + c • B) zero_lt_one fun z ↦ ?_
  rw [RCLike.re_to_real, add_apply, ContinuousLinearMap.id_apply, smul_apply,
    inner_add_left, inner_smul_left, RCLike.conj_to_real, real_inner_self_eq_norm_sq, one_mul]
  have hBz : 0 ≤ c * ⟪B z, z⟫ :=
    mul_nonneg (le_of_lt hc) (isAccretive_iff_inner_left.mp hB z)
  linarith

/-- A bounded linear operator `B : H →L[ℝ] H` is *symmetric and strictly positive* (written
`B = B^* > 0` in the paper) if `B.IsSymmetric` and `0 < ⟪B x, x⟫` for all `x ≠ 0`. -/
def IsStrictlyPositive (B : H →L[ℝ] H) : Prop :=
  B.IsSymmetric ∧ ∀ x : H, x ≠ 0 → 0 < ⟪B x, x⟫

theorem isStrictlyPositive_def {B : H →L[ℝ] H} :
    IsStrictlyPositive B ↔ B.IsSymmetric ∧ ∀ x : H, x ≠ 0 → 0 < ⟪B x, x⟫ :=
  Iff.rfl

theorem IsStrictlyPositive.isSymmetric {B : H →L[ℝ] H} (hB : IsStrictlyPositive B) :
    B.IsSymmetric :=
  hB.1

theorem IsStrictlyPositive.inner_pos {B : H →L[ℝ] H} (hB : IsStrictlyPositive B)
    {x : H} (hx : x ≠ 0) : 0 < ⟪B x, x⟫ :=
  hB.2 x hx

theorem IsStrictlyPositive.isPositive {B : H →L[ℝ] H} (hB : IsStrictlyPositive B) :
    B.IsPositive := by
  rw [ContinuousLinearMap.isPositive_iff]
  refine ⟨hB.1, fun x ↦ ?_⟩
  by_cases hx : x = 0
  · simp [hx]
  · exact le_of_lt (hB.2 x hx)

theorem IsStrictlyPositive.nonneg {B : H →L[ℝ] H} (hB : IsStrictlyPositive B) :
    0 ≤ B :=
  ContinuousLinearMap.nonneg_iff_isPositive.mpr hB.isPositive

theorem IsStrictlyPositive.isAccretive {B : H →L[ℝ] H} (hB : IsStrictlyPositive B) :
    IsAccretive B :=
  PaperLib.ContinuousLinearMap.IsPositive.isAccretive hB.isPositive

theorem IsStrictlyPositive.injective {B : H →L[ℝ] H} (hB : IsStrictlyPositive B) :
    Function.Injective B := by
  rw [injective_iff_map_eq_zero]
  intro x hx
  by_contra hne
  have hpos := hB.inner_pos hne
  rw [hx, inner_zero_left] at hpos
  exact lt_irrefl 0 hpos

theorem isStrictlyPositive_id :
    IsStrictlyPositive (ContinuousLinearMap.id ℝ H) := by
  refine ⟨LinearMap.IsSymmetric.id, fun x hx ↦ ?_⟩
  exact real_inner_self_pos.mpr hx

theorem IsStrictlyPositive.add_acc {B A : H →L[ℝ] H} (hB : IsStrictlyPositive B)
    (hASym : A.IsSymmetric) (hA : IsAccretive A) : IsStrictlyPositive (B + A) := by
  refine ⟨hB.1.add hASym, fun x hx ↦ ?_⟩
  simp only [add_apply, inner_add_left]
  exact add_pos_of_pos_of_nonneg (hB.inner_pos hx) (isAccretive_iff_inner_left.mp hA x)

theorem IsStrictlyPositive.smul {c : ℝ} (hc : 0 < c) {B : H →L[ℝ] H}
    (hB : IsStrictlyPositive B) : IsStrictlyPositive (c • B) := by
  refine ⟨fun x y ↦ ?_, fun x hx ↦ ?_⟩
  · change ⟪c • B x, y⟫ = ⟪x, c • B y⟫
    rw [real_inner_smul_left, real_inner_smul_right]
    congr 1
    exact hB.1 x y
  · rw [smul_apply, real_inner_smul_left]
    exact mul_pos hc (hB.inner_pos hx)

/-- A finite sum of symmetric nonnegative operators `B = ∑ β ∈ s, B β` (eq. (2.15)) is symmetric
and nonnegative (`ContinuousLinearMap.IsPositive`). -/
theorem isPositive_sum {ι : Type*} (s : Finset ι) {B : ι → H →L[ℝ] H}
    (hBPos : ∀ β ∈ s, (B β).IsPositive) : (∑ β ∈ s, B β).IsPositive := by
  rw [ContinuousLinearMap.isPositive_iff]
  refine ⟨fun x y ↦ ?_, fun x ↦ ?_⟩
  · change ⟪(∑ β ∈ s, B β) x, y⟫ = ⟪x, (∑ β ∈ s, B β) y⟫
    simp only [sum_apply, sum_inner, inner_sum]
    exact Finset.sum_congr rfl fun β hβ ↦ (hBPos β hβ).isSymmetric x y
  · rw [sum_apply, sum_inner]
    exact Finset.sum_nonneg fun β hβ ↦ (hBPos β hβ).inner_nonneg_left x

/-- A finite sum of symmetric positive operators `B = ∑ β ∈ s, B β` (eq. (2.15)) is
`IsStrictlyPositive` whenever at least one summand `B β₀` (`β₀ ∈ s`) is `IsStrictlyPositive`. -/
theorem isStrictlyPositive_sum {ι : Type*} (s : Finset ι) {B : ι → H →L[ℝ] H}
    (hBPos : ∀ β ∈ s, (B β).IsPositive) {β₀ : ι} (hβ₀ : β₀ ∈ s)
    (hB₀ : IsStrictlyPositive (B β₀)) : IsStrictlyPositive (∑ β ∈ s, B β) := by
  refine ⟨(isPositive_sum s hBPos).isSymmetric, fun x hx ↦ ?_⟩
  rw [sum_apply, sum_inner]
  exact Finset.sum_pos' (fun β hβ ↦ (hBPos β hβ).inner_nonneg_left x)
    ⟨β₀, hβ₀, hB₀.inner_pos hx⟩

/-- On a finite-dimensional real Hilbert space, `IsStrictlyPositive B` coincides with Mathlib's
`_root_.IsStrictlyPositive B` (`0 ≤ B ∧ IsUnit B`). -/
theorem isStrictlyPositive_iff_root_isStrictlyPositive [FiniteDimensional ℝ H] (B : H →L[ℝ] H) :
    IsStrictlyPositive B ↔ _root_.IsStrictlyPositive B := by
  rw [_root_.IsStrictlyPositive.iff_of_unital, ContinuousLinearMap.nonneg_iff_isPositive]
  constructor
  · intro hB
    refine ⟨hB.isPositive, ?_⟩
    rw [ContinuousLinearMap.isUnit_iff_bijective]
    exact ⟨hB.injective, LinearMap.injective_iff_surjective.mp hB.injective⟩
  · rintro ⟨⟨hSym, hReNonneg⟩, hUnit⟩
    refine ⟨hSym, fun x hx ↦ ?_⟩
    have hNonneg : ∀ y : H, 0 ≤ ⟪B y, y⟫ := fun y ↦ by
      have hy : 0 ≤ B.reApplyInnerSelf y := hReNonneg y
      rw [ContinuousLinearMap.reApplyInnerSelf_apply, RCLike.re_to_real] at hy
      have hsy : ⟪B y, y⟫ = ⟪y, B y⟫ := hSym y y
      linarith
    refine lt_of_le_of_ne (hNonneg x) ?_
    intro heq
    have hBx_ne : B x ≠ 0 := by
      intro hBx0
      rcases hUnit with ⟨u, rfl⟩
      have hx0 : x = 0 := by
        have h : ((u⁻¹ * u : (H →L[ℝ] H)ˣ) : H →L[ℝ] H) x = (1 : H →L[ℝ] H) x :=
          congrArg (fun f : H →L[ℝ] H ↦ f x) u.inv_mul
        rw [Units.val_mul, mul_apply_eq_comp, hBx0, map_zero] at h
        exact h.symm
      exact hx hx0
    have hBx_sq_pos : 0 < ⟪B x, B x⟫ := real_inner_self_pos.mpr hBx_ne
    let d : ℝ := ⟪B (B x), B x⟫ + 1
    have hd_pos : 0 < d := by linarith [hNonneg (B x)]
    let t : ℝ := -⟪B x, B x⟫ / d
    have hquad : 0 ≤ ⟪B (x + t • B x), x + t • B x⟫ := hNonneg (x + t • B x)
    have hsym_cross : ⟪B (B x), x⟫ = ⟪B x, B x⟫ := by
      have h1 : ⟪B (B x), x⟫ = ⟪B x, B x⟫ := hSym (B x) x
      exact h1
    have hsym_cross2 : ⟪B x, t • B x⟫ = t * ⟪B x, B x⟫ := by
      rw [real_inner_smul_right]
    have hsym_cross3 : ⟪B (t • B x), x⟫ = t * ⟪B x, B x⟫ := by
      rw [map_smul, real_inner_smul_left, hsym_cross]
    have hquad_exp :
        ⟪B (x + t • B x), x + t • B x⟫ =
          ⟪B x, x⟫ + 2 * t * ⟪B x, B x⟫ + t ^ 2 * ⟪B (B x), B x⟫ := by
      rw [map_add, inner_add_left, inner_add_right, inner_add_right,
        hsym_cross2, hsym_cross3, map_smul, inner_smul_left, inner_smul_right,
        RCLike.conj_to_real]
      ring
    rw [hquad_exp, ← heq] at hquad
    have hle_d : t ^ 2 * ⟪B (B x), B x⟫ ≤ t ^ 2 * d :=
      mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg t)
    have hstrict : 0 + 2 * t * ⟪B x, B x⟫ + t ^ 2 * d < 0 := by
      have ht_mul : t * d = -⟪B x, B x⟫ := div_mul_cancel₀ _ (ne_of_gt hd_pos)
      have hident : 0 + 2 * t * ⟪B x, B x⟫ + t ^ 2 * d = t * ⟪B x, B x⟫ := by
        calc 0 + 2 * t * ⟪B x, B x⟫ + t ^ 2 * d
            = 2 * t * ⟪B x, B x⟫ + t * (t * d) := by ring
          _ = 2 * t * ⟪B x, B x⟫ + t * (-⟪B x, B x⟫) := by rw [ht_mul]
          _ = t * ⟪B x, B x⟫ := by ring
      rw [hident]
      have ht_neg : t < 0 := div_neg_of_neg_of_pos (neg_lt_zero.mpr hBx_sq_pos) hd_pos
      exact mul_neg_of_neg_of_pos ht_neg hBx_sq_pos
    linarith

end Operators

/-! ### Energy-norm calculus and Lemma 1 -/

section EnergyCalculus

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- For symmetric `D : H →L[ℝ] H`, `⟪D u, v⟫` coincides with `D.energyInner u v`. -/
theorem inner_left_eq_energyInner {D : H →L[ℝ] H} (hD : D.IsSymmetric) (u v : H) :
    ⟪D u, v⟫ = D.energyInner u v := by
  rw [ContinuousLinearMap.energyInner_def]
  exact hD u v

/-- Quadratic expansion of the energy norm squared for `0 ≤ D`. -/
theorem energyNorm_add_sq {D : H →L[ℝ] H} (hD : 0 ≤ D) (u v : H) :
    D.energyNorm (u + v) ^ 2 =
      D.energyNorm u ^ 2 + 2 * D.energyInner u v + D.energyNorm v ^ 2 := by
  rw [D.energyNorm_sq hD, D.energyNorm_sq hD, D.energyNorm_sq hD,
    ContinuousLinearMap.energyNormSq_def, ContinuousLinearMap.energyNormSq_def,
    ContinuousLinearMap.energyNormSq_def, ContinuousLinearMap.energyInner_def]
  have hsym := (ContinuousLinearMap.nonneg_iff_isPositive.mp hD).isSymmetric
  simp only [RCLike.re_to_real, map_add, inner_add_left, inner_add_right]
  have hv : ⟪v, D u⟫ = ⟪u, D v⟫ := by
    have h1 : ⟪D v, u⟫ = ⟪v, D u⟫ := hsym v u
    rw [← h1, real_inner_comm]
  rw [hv]
  ring

/-- Quadratic expansion of `‖u - v‖_D^2` for `0 ≤ D`. -/
theorem energyNorm_sub_sq {D : H →L[ℝ] H} (hD : 0 ≤ D) (u v : H) :
    D.energyNorm (u - v) ^ 2 =
      D.energyNorm u ^ 2 - 2 * D.energyInner u v + D.energyNorm v ^ 2 := by
  have h1 := energyNorm_add_sq hD u (-v)
  have hneg : D.energyNorm (-v) = D.energyNorm v := by
    simpa using D.energyNorm_smul (-1 : ℝ) v
  have hinner : D.energyInner u (-v) = -D.energyInner u v := by
    simpa using D.energyInner_smul_right (-1 : ℝ) u v
  rw [sub_eq_add_neg, h1, hneg, hinner]
  ring

/-- Triangle inequality for the energy seminorm `D.energyNorm` when `0 ≤ D`. -/
theorem energyNorm_add_le [CompleteSpace H] {D : H →L[ℝ] H} (hD : 0 ≤ D) (u v : H) :
    D.energyNorm (u + v) ≤ D.energyNorm u + D.energyNorm v := by
  have hnonneg : 0 ≤ D.energyNorm u + D.energyNorm v :=
    add_nonneg (D.energyNorm_nonneg u) (D.energyNorm_nonneg v)
  suffices hsq : D.energyNorm (u + v) ^ 2 ≤ (D.energyNorm u + D.energyNorm v) ^ 2 by
    nlinarith [D.energyNorm_nonneg (u + v), hnonneg]
  rw [energyNorm_add_sq hD u v]
  have hcs : D.energyInner u v ≤ D.energyNorm u * D.energyNorm v := by
    calc D.energyInner u v ≤ |D.energyInner u v| := le_abs_self _
      _ ≤ D.energyNorm u * D.energyNorm v := by
          simpa [Real.norm_eq_abs] using D.norm_energyInner_le hD u v
  nlinarith

/-- Reverse triangle inequality in the energy seminorm: `|‖u‖_D - ‖v‖_D| ≤ ‖u - v‖_D`. -/
theorem abs_energyNorm_sub_le [CompleteSpace H] {D : H →L[ℝ] H} (hD : 0 ≤ D) (u v : H) :
    |D.energyNorm u - D.energyNorm v| ≤ D.energyNorm (u - v) := by
  rw [abs_le]
  have hneg : D.energyNorm (v - u) = D.energyNorm (u - v) := by
    rw [show v - u = -(u - v) by abel]
    simpa using D.energyNorm_smul (-1 : ℝ) (u - v)
  constructor
  · have htri : D.energyNorm v ≤ D.energyNorm (v - u) + D.energyNorm u := by
      simpa [sub_add_cancel] using energyNorm_add_le hD (v - u) u
    linarith
  · have htri : D.energyNorm u ≤ D.energyNorm (u - v) + D.energyNorm v := by
      simpa [sub_add_cancel] using energyNorm_add_le hD (u - v) v
    linarith

/-- Strict positivity of `D.energyNorm u` for nonzero `u` when `IsStrictlyPositive D`. -/
theorem energyNorm_pos {D : H →L[ℝ] H} (hD : IsStrictlyPositive D) {u : H} (hu : u ≠ 0) :
    0 < D.energyNorm u := by
  rw [ContinuousLinearMap.energyNorm_def, ContinuousLinearMap.energyNormSq_def]
  simp only [RCLike.re_to_real]
  have hsym : ⟪D u, u⟫ = ⟪u, D u⟫ := hD.1 u u
  rw [← hsym]
  exact Real.sqrt_pos.mpr (hD.inner_pos hu)

private lemma weighted_inner_decomp {D : H →L[ℝ] H} (hD : 0 ≤ D) (σ : ℝ) (u v : H) :
    D.energyInner (u - v) (σ • u + (1 - σ) • v) =
      (1 / 2 : ℝ) * (D.energyNorm u ^ 2 - D.energyNorm v ^ 2) +
        (σ - 1 / 2) * D.energyNorm (u - v) ^ 2 := by
  have hsym := (ContinuousLinearMap.nonneg_iff_isPositive.mp hD).isSymmetric
  rw [sub_eq_add_neg, ContinuousLinearMap.energyInner_add_left,
    ContinuousLinearMap.energyInner_add_right, ContinuousLinearMap.energyInner_add_right,
    ContinuousLinearMap.energyInner_smul_right, ContinuousLinearMap.energyInner_smul_right]
  have hneg1 : D.energyInner (-v) (σ • u) = -(σ * D.energyInner v u) := by
    rw [ContinuousLinearMap.energyInner_smul_right]
    have h1 : D.energyInner (-v) u = -D.energyInner v u := by
      simpa using D.energyInner_smul_left (-1 : ℝ) v u
    rw [h1]
    ring
  have hneg2 : D.energyInner (-v) ((1 - σ) • v) = -((1 - σ) * D.energyInner v v) := by
    rw [ContinuousLinearMap.energyInner_smul_right]
    have h1 : D.energyInner (-v) v = -D.energyInner v v := by
      simpa using D.energyInner_smul_left (-1 : ℝ) v v
    rw [h1]
    ring
  have hvu : D.energyInner v u = D.energyInner u v := by
    rw [ContinuousLinearMap.energyInner_def, ContinuousLinearMap.energyInner_def]
    have h1 : ⟪D v, u⟫ = ⟪v, D u⟫ := hsym v u
    rw [← h1, real_inner_comm]
  have huu : D.energyInner u u = D.energyNorm u ^ 2 := by
    rw [D.energyNorm_sq hD, ContinuousLinearMap.energyNormSq_def,
      ContinuousLinearMap.energyInner_def, RCLike.re_to_real]
  have hvv : D.energyInner v v = D.energyNorm v ^ 2 := by
    rw [D.energyNorm_sq hD, ContinuousLinearMap.energyNormSq_def,
      ContinuousLinearMap.energyInner_def, RCLike.re_to_real]
  rw [hneg1, hneg2, hvu, huu, hvv, ← sub_eq_add_neg u v, energyNorm_sub_sq hD u v]
  ring

private lemma weighted_norm_sq_decomp {D : H →L[ℝ] H} (hD : 0 ≤ D) (σ : ℝ) (u v : H) :
    D.energyNorm (σ • u + (1 - σ) • v) ^ 2 =
      ((D.energyNorm u + D.energyNorm v) / 2) ^ 2 +
        (σ - 1 / 2) * (D.energyNorm u ^ 2 - D.energyNorm v ^ 2) +
        (σ - 1 / 2) ^ 2 * D.energyNorm (u - v) ^ 2 -
        (1 / 4 : ℝ) * (D.energyNorm (u - v) ^ 2 - (D.energyNorm u - D.energyNorm v) ^ 2) := by
  rw [energyNorm_add_sq hD, D.energyNorm_smul, D.energyNorm_smul,
    ContinuousLinearMap.energyInner_smul_left, ContinuousLinearMap.energyInner_smul_right]
  simp only [Real.norm_eq_abs, RCLike.conj_to_real]
  have habs1 : (|σ| * D.energyNorm u) ^ 2 = σ ^ 2 * D.energyNorm u ^ 2 := by
    rw [mul_pow, sq_abs]
  have habs2 : (|1 - σ| * D.energyNorm v) ^ 2 = (1 - σ) ^ 2 * D.energyNorm v ^ 2 := by
    rw [mul_pow, sq_abs]
  have h2uv : 2 * D.energyInner u v =
      D.energyNorm u ^ 2 + D.energyNorm v ^ 2 - D.energyNorm (u - v) ^ 2 := by
    linarith [energyNorm_sub_sq hD u v]
  calc (|σ| * D.energyNorm u) ^ 2 +
        2 * (σ * ((1 - σ) * D.energyInner u v)) + (|1 - σ| * D.energyNorm v) ^ 2
      = σ ^ 2 * D.energyNorm u ^ 2 +
          σ * (1 - σ) * (2 * D.energyInner u v) + (1 - σ) ^ 2 * D.energyNorm v ^ 2 := by
          rw [habs1, habs2]; ring
    _ = σ ^ 2 * D.energyNorm u ^ 2 +
          σ * (1 - σ) * (D.energyNorm u ^ 2 + D.energyNorm v ^ 2 - D.energyNorm (u - v) ^ 2) +
          (1 - σ) ^ 2 * D.energyNorm v ^ 2 := by rw [h2uv]
    _ = ((D.energyNorm u + D.energyNorm v) / 2) ^ 2 +
          (σ - 1 / 2) * (D.energyNorm u ^ 2 - D.energyNorm v ^ 2) +
          (σ - 1 / 2) ^ 2 * D.energyNorm (u - v) ^ 2 -
          (1 / 4 : ℝ) * (D.energyNorm (u - v) ^ 2 - (D.energyNorm u - D.energyNorm v) ^ 2) := by
        ring

/-- **Lemma 1** (`\label{l-1}`, Section 4.1, sharp form for `‖v‖_D ≤ ‖u‖_D`): for a self-adjoint
positive operator `D = D^* > 0`, weight `σ ≥ 1/2`, `‖v‖_D ≤ ‖u‖_D`, and
`w = σ • u + (1 - σ) • v`, we have `(‖u‖_D - ‖v‖_D) * ‖w‖_D ≤ ⟪D (u - v), w⟫`. -/
theorem weighted_energyInner_ge [CompleteSpace H] {D : H →L[ℝ] H} (hD : IsStrictlyPositive D)
    {σ : ℝ} (hσ : (1 / 2 : ℝ) ≤ σ) {u v : H} (hvu : D.energyNorm v ≤ D.energyNorm u) :
    (D.energyNorm u - D.energyNorm v) * D.energyNorm (σ • u + (1 - σ) • v) ≤
      ⟪D (u - v), σ • u + (1 - σ) • v⟫ := by
  have hD0 : 0 ≤ D := hD.nonneg
  rw [inner_left_eq_energyInner hD.1, weighted_inner_decomp hD0 σ u v]
  set a := D.energyNorm u
  set b := D.energyNorm v
  set d := D.energyNorm (u - v)
  set w := σ • u + (1 - σ) • v
  set s := σ - 1 / 2
  have hs : 0 ≤ s := sub_nonneg.mpr hσ
  have ha : 0 ≤ a := D.energyNorm_nonneg u
  have hb : 0 ≤ b := D.energyNorm_nonneg v
  have hd : 0 ≤ d := D.energyNorm_nonneg (u - v)
  have hw : 0 ≤ D.energyNorm w := D.energyNorm_nonneg w
  have hd_ge : a - b ≤ d := (abs_le.mp (abs_energyNorm_sub_le hD0 u v)).2
  have hd_sq : (a - b) ^ 2 ≤ d ^ 2 := by nlinarith
  have hL_nonneg : 0 ≤ (1 / 2 : ℝ) * (a ^ 2 - b ^ 2) + s * d ^ 2 := by nlinarith
  have hR_nonneg : 0 ≤ (a - b) * D.energyNorm w := mul_nonneg (sub_nonneg.mpr hvu) hw
  suffices hsq : ((a - b) * D.energyNorm w) ^ 2 ≤
      ((1 / 2 : ℝ) * (a ^ 2 - b ^ 2) + s * d ^ 2) ^ 2 by
    nlinarith
  have hw_sq : D.energyNorm w ^ 2 ≤
      ((a + b) / 2) ^ 2 + s * (a ^ 2 - b ^ 2) + s ^ 2 * d ^ 2 := by
    have hdecomp := weighted_norm_sq_decomp hD0 σ u v
    change D.energyNorm w ^ 2 =
      ((a + b) / 2) ^ 2 + s * (a ^ 2 - b ^ 2) + s ^ 2 * d ^ 2 -
        (1 / 4 : ℝ) * (d ^ 2 - (a - b) ^ 2) at hdecomp
    linarith
  have hmul : ((a - b) * D.energyNorm w) ^ 2 ≤
      (a - b) ^ 2 * (((a + b) / 2) ^ 2 + s * (a ^ 2 - b ^ 2) + s ^ 2 * d ^ 2) := by
    calc ((a - b) * D.energyNorm w) ^ 2 = (a - b) ^ 2 * D.energyNorm w ^ 2 := by ring
      _ ≤ (a - b) ^ 2 * (((a + b) / 2) ^ 2 + s * (a ^ 2 - b ^ 2) + s ^ 2 * d ^ 2) :=
          mul_le_mul_of_nonneg_left hw_sq (sq_nonneg _)
  have hid : ((1 / 2 : ℝ) * (a ^ 2 - b ^ 2) + s * d ^ 2) ^ 2 -
      (a - b) ^ 2 * (((a + b) / 2) ^ 2 + s * (a ^ 2 - b ^ 2) + s ^ 2 * d ^ 2) =
        s * (a ^ 2 - b ^ 2 + s * d ^ 2) * (d ^ 2 - (a - b) ^ 2) := by
    ring
  have hrem : 0 ≤ s * (a ^ 2 - b ^ 2 + s * d ^ 2) * (d ^ 2 - (a - b) ^ 2) := by
    have h1 : 0 ≤ a ^ 2 - b ^ 2 + s * d ^ 2 := by nlinarith
    exact mul_nonneg (mul_nonneg hs h1) (sub_nonneg.mpr hd_sq)
  linarith

/-- Unconditional consequence of Lemma 1: for all `u, v ∈ H`, if `D = D^* > 0`,
`σ ≥ 1/2`, and `⟪D (u - v), σ • u + (1 - σ) • v⟫ ≤ 0`, then `‖u‖_D ≤ ‖v‖_D`. -/
theorem energyNorm_le_of_weighted_inner_nonpos [CompleteSpace H] {D : H →L[ℝ] H}
    (hD : IsStrictlyPositive D) {σ : ℝ} (hσ : (1 / 2 : ℝ) ≤ σ) {u v : H}
    (hinner : ⟪D (u - v), σ • u + (1 - σ) • v⟫ ≤ 0) :
    D.energyNorm u ≤ D.energyNorm v := by
  by_cases hvu : D.energyNorm v ≤ D.energyNorm u
  · set w := σ • u + (1 - σ) • v
    by_cases hw : w = 0
    · have hu : σ • u = -(1 - σ) • v := by
        calc σ • u = w - (1 - σ) • v := by simp [w]
          _ = -(1 - σ) • v := by rw [hw, zero_sub, neg_smul]
      have hσ_pos : (0 : ℝ) < σ := by linarith
      have hu_eq : u = (-(1 - σ) / σ) • v := by
        calc u = σ⁻¹ • (σ • u) := by rw [inv_smul_smul₀ (ne_of_gt hσ_pos)]
          _ = σ⁻¹ • (-(1 - σ) • v) := by rw [hu]
          _ = (-(1 - σ) / σ) • v := by rw [smul_smul]; ring_nf
      rw [hu_eq, D.energyNorm_smul, Real.norm_eq_abs]
      have habs : |-(1 - σ) / σ| ≤ 1 := by
        rw [abs_div, abs_neg, abs_of_pos hσ_pos, div_le_one hσ_pos, abs_le]
        constructor <;> linarith
      nlinarith [D.energyNorm_nonneg v]
    · have hw_pos : 0 < D.energyNorm w := energyNorm_pos hD hw
      have hlem := weighted_energyInner_ge hD hσ hvu
      have hprod : (D.energyNorm u - D.energyNorm v) * D.energyNorm w ≤ 0 :=
        le_trans hlem hinner
      have hdiff : D.energyNorm u - D.energyNorm v ≤ 0 :=
        nonpos_of_mul_nonpos_left hprod hw_pos
      linarith
  · push Not at hvu
    exact le_of_lt hvu

end EnergyCalculus

/-! ### Section 2.1: Problem without memory effects and baseline schemes -/

section ProblemWithoutMemory

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Continuous Cauchy problem without memory (eqs. (2.1)--(2.2)):
`du/dt + A u = f(t)` on `0 ≤ t ≤ T` with `u(0) = u₀`. -/
def IsCauchyNoMemorySol (A : H →L[ℝ] H) (f : ℝ → H) (u₀ : H) (T : ℝ) (u : ℝ → H) : Prop :=
  u 0 = u₀ ∧ ∀ t ∈ Set.Icc (0 : ℝ) T, HasDerivAt u (f t - A (u t)) t

theorem isCauchyNoMemorySol_def (A : H →L[ℝ] H) (f : ℝ → H) (u₀ : H) (T : ℝ) (u : ℝ → H) :
    IsCauchyNoMemorySol A f u₀ T u ↔
      u 0 = u₀ ∧ ∀ t ∈ Set.Icc (0 : ℝ) T, HasDerivAt u (f t - A (u t)) t :=
  Iff.rfl

/-- Additive decomposition of the continuous Cauchy problem (eq. (2.8)): if `A = ∑ α ∈ s, A α`
and `f(t) = ∑ α ∈ s, f α t`, then `du/dt + ∑ α A_α u = ∑ α f_α(t)` is equivalent to eq. (2.1). -/
theorem isCauchyNoMemorySol_of_sum {ι : Type*} (s : Finset ι) {A : ι → H →L[ℝ] H}
    {Asum : H →L[ℝ] H} (hAsum : ∑ α ∈ s, A α = Asum) {f : ι → ℝ → H} {fsum : ℝ → H}
    (hfsum : ∀ t, ∑ α ∈ s, f α t = fsum t) {u₀ : H} {T : ℝ} {u : ℝ → H}
    (hu : u 0 = u₀ ∧ ∀ t ∈ Set.Icc (0 : ℝ) T,
      HasDerivAt u ((∑ α ∈ s, f α t) - (∑ α ∈ s, A α) (u t)) t) :
    IsCauchyNoMemorySol Asum fsum u₀ T u := by
  refine ⟨hu.1, fun t ht ↦ ?_⟩
  simpa only [hfsum t, hAsum] using hu.2 t ht

/-- A priori energy stability estimate (eq. (2.4)) for the inhomogeneous Cauchy problem
`du/dt + A u = f(t)` with `A ≥ 0`: `‖u(t)‖ ≤ ‖u₀‖ + ∫_0^t ‖f(s)‖ ds` for `0 ≤ t ≤ T`. -/
theorem cauchy_noMemory_norm_le {A : H →L[ℝ] H} (hA : IsAccretive A) {T : ℝ} {f : ℝ → H}
    (hf : ContinuousOn f (Set.Icc (0 : ℝ) T)) {u₀ : H}
    {u : ℝ → H} (hu : IsCauchyNoMemorySol A f u₀ T u)
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) T) :
    ‖u t‖ ≤ ‖u₀‖ + ∫ s in (0 : ℝ)..t, ‖f s‖ := by
  have hu_cont : ContinuousOn u (Set.Icc (0 : ℝ) t) := by
    intro s hs
    exact (hu.2 s ⟨hs.1, le_trans hs.2 ht.2⟩).continuousAt.continuousWithinAt
  have hf_cont_t : ContinuousOn f (Set.Icc (0 : ℝ) t) :=
    hf.mono (Set.Icc_subset_Icc_right ht.2)
  have hε_bound : ∀ ε : ℝ, 0 < ε →
      ‖u t‖ ≤ Real.sqrt (‖u₀‖ ^ 2 + ε ^ 2) + ∫ s in (0 : ℝ)..t, ‖f s‖ := by
    intro ε hε
    let g : ℝ → ℝ := fun r ↦ Real.sqrt (⟪u r, u r⟫ + ε ^ 2)
    have hpos_val : ∀ r : ℝ, 0 < ⟪u r, u r⟫ + ε ^ 2 := fun r ↦ by
      have h1 : 0 ≤ ⟪u r, u r⟫ := real_inner_self_nonneg
      have h2 : 0 < ε ^ 2 := sq_pos_of_pos hε
      linarith
    have hg_pos : ∀ r : ℝ, 0 < g r := fun r ↦ Real.sqrt_pos.mpr (hpos_val r)
    have hg_deriv : ∀ s ∈ Set.Icc (0 : ℝ) T,
        HasDerivAt g (⟪f s - A (u s), u s⟫ / g s) s := by
      intro s hs
      have hd_inner : HasDerivAt (fun r ↦ ⟪u r, u r⟫ + ε ^ 2) (2 * ⟪f s - A (u s), u s⟫) s := by
        have hd := ((hu.2 s hs).inner ℝ (hu.2 s hs)).add_const (ε ^ 2)
        convert hd using 1
        rw [real_inner_comm]
        ring
      have hsqrt := (Real.hasDerivAt_sqrt (ne_of_gt (hpos_val s))).comp s hd_inner
      convert hsqrt using 1
      · rfl
      · rw [div_eq_iff (ne_of_gt (hg_pos s))]
        dsimp only [g]
        field_simp [ne_of_gt (Real.sqrt_pos.mpr (hpos_val s))]
        exact (mul_div_cancel_right₀ _ (ne_of_gt (Real.sqrt_pos.mpr (hpos_val s)))).symm
    have hg_cont : ContinuousOn g (Set.Icc (0 : ℝ) t) := by
      intro s hs
      exact (hg_deriv s ⟨hs.1, le_trans hs.2 ht.2⟩).continuousAt.continuousWithinAt
    have hderiv_cont : ContinuousOn (fun s ↦ ⟪f s - A (u s), u s⟫ / g s) (Set.Icc (0 : ℝ) t) := by
      refine ContinuousOn.div ?_ hg_cont (fun s _ ↦ ne_of_gt (hg_pos s))
      exact ((hf_cont_t.sub (A.continuous.comp_continuousOn hu_cont)).inner hu_cont)
    have hftc : ∫ s in (0 : ℝ)..t, (⟪f s - A (u s), u s⟫ / g s) = g t - g 0 :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht.1 hg_cont
        (fun s hs ↦ hg_deriv s ⟨le_of_lt hs.1, le_trans (le_of_lt hs.2) ht.2⟩)
        (by rw [← Set.uIcc_of_le ht.1] at hderiv_cont; exact hderiv_cont.intervalIntegrable)
    have hmono : ∫ s in (0 : ℝ)..t, (⟪f s - A (u s), u s⟫ / g s) ≤
        ∫ s in (0 : ℝ)..t, ‖f s‖ := by
      refine intervalIntegral.integral_mono_on ht.1
        (by rw [← Set.uIcc_of_le ht.1] at hderiv_cont; exact hderiv_cont.intervalIntegrable)
        (by rw [← Set.uIcc_of_le ht.1] at hf_cont_t; exact hf_cont_t.norm.intervalIntegrable)
        fun s hs ↦ ?_
      have hAs : 0 ≤ ⟪A (u s), u s⟫ := isAccretive_iff_inner_left.mp hA (u s)
      have hinner_le : ⟪f s - A (u s), u s⟫ ≤ ‖f s‖ * ‖u s‖ := by
        rw [inner_sub_left]
        linarith [real_inner_le_norm (f s) (u s)]
      have hu_le_g : ‖u s‖ ≤ g s := by
        rw [← Real.sqrt_sq (norm_nonneg (u s)), ← real_inner_self_eq_norm_sq]
        exact Real.sqrt_le_sqrt (by linarith [sq_nonneg ε])
      have hprod_le : ‖f s‖ * ‖u s‖ ≤ ‖f s‖ * g s :=
        mul_le_mul_of_nonneg_left hu_le_g (norm_nonneg (f s))
      rw [div_le_iff₀ (hg_pos s)]
      linarith
    have hut_le_gt : ‖u t‖ ≤ g t := by
      rw [← Real.sqrt_sq (norm_nonneg (u t)), ← real_inner_self_eq_norm_sq]
      exact Real.sqrt_le_sqrt (by linarith [sq_nonneg ε])
    have hg0 : g 0 = Real.sqrt (‖u₀‖ ^ 2 + ε ^ 2) := by
      simp [g, hu.1]
    linarith
  have htend : Filter.Tendsto
      (fun ε : ℝ ↦ Real.sqrt (‖u₀‖ ^ 2 + ε ^ 2) + ∫ s in (0 : ℝ)..t, ‖f s‖)
      (nhdsWithin (0 : ℝ) (Set.Ioi 0)) (nhds (‖u₀‖ + ∫ s in (0 : ℝ)..t, ‖f s‖)) := by
    have h1 : Filter.Tendsto (fun ε : ℝ ↦ Real.sqrt (‖u₀‖ ^ 2 + ε ^ 2))
        (nhdsWithin (0 : ℝ) (Set.Ioi 0)) (nhds (Real.sqrt (‖u₀‖ ^ 2 + (0 : ℝ) ^ 2))) :=
      (Real.continuous_sqrt.comp (continuous_const.add (continuous_pow 2))).continuousWithinAt
    have h0sq : Real.sqrt (‖u₀‖ ^ 2 + (0 : ℝ) ^ 2) = ‖u₀‖ := by
      rw [sq (0 : ℝ), mul_zero, add_zero, Real.sqrt_sq (norm_nonneg u₀)]
    rw [h0sq] at h1
    exact h1.add tendsto_const_nhds
  exact ge_of_tendsto htend (eventually_nhdsWithin_of_forall fun ε hε ↦ hε_bound ε hε)

/-- Homogeneous corollary of eq. (2.4): when `f = 0` and `A ≥ 0`, `‖u(t)‖ ≤ ‖u₀‖`. -/
theorem cauchy_noMemory_norm_le_zero {A : H →L[ℝ] H} (hA : IsAccretive A) {u₀ : H} {T : ℝ}
    {u : ℝ → H} (hu : IsCauchyNoMemorySol A (fun _ ↦ 0) u₀ T u)
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) T) :
    ‖u t‖ ≤ ‖u₀‖ := by
  have h := cauchy_noMemory_norm_le hA continuousOn_const hu ht
  simpa using h

/-- Single-step stability bound for the two-level weighted scheme without memory:
if `(1 / τ) • (y₁ - y₀) + A (σ • y₁ + (1 - σ) • y₀) = rhs`, `A ≥ 0`, `τ > 0`, and `σ ≥ 1/2`,
then `‖y₁‖ ≤ ‖y₀‖ + τ * ‖rhs‖`. -/
theorem weightedScheme_noMemory_step [CompleteSpace H] {A : H →L[ℝ] H} (hA : IsAccretive A)
    {τ σ : ℝ} (hτ : 0 < τ) (hσ : (1 / 2 : ℝ) ≤ σ) {y₀ y₁ rhs : H}
    (heq : (1 / τ : ℝ) • (y₁ - y₀) + A (σ • y₁ + (1 - σ) • y₀) = rhs) :
    ‖y₁‖ ≤ ‖y₀‖ + τ * ‖rhs‖ := by
  by_cases hy : ‖y₀‖ ≤ ‖y₁‖
  · set w := σ • y₁ + (1 - σ) • y₀
    have hinner_eq : (1 / τ : ℝ) * ⟪y₁ - y₀, w⟫ + ⟪A w, w⟫ = ⟪rhs, w⟫ := by
      have h := congrArg (fun z : H ↦ ⟪z, w⟫) heq
      simpa [inner_add_left, inner_smul_left, RCLike.conj_to_real] using h
    have hnorm_id (z : H) : (ContinuousLinearMap.id ℝ H).energyNorm z = ‖z‖ := by
      rw [ContinuousLinearMap.energyNorm_def, ContinuousLinearMap.energyNormSq_def]
      simp [RCLike.re_to_real, Real.sqrt_sq (norm_nonneg z)]
    have hy' : (ContinuousLinearMap.id ℝ H).energyNorm y₀ ≤
        (ContinuousLinearMap.id ℝ H).energyNorm y₁ := by
      rwa [hnorm_id, hnorm_id]
    have hlem := weighted_energyInner_ge isStrictlyPositive_id hσ hy'
    rw [hnorm_id, hnorm_id, hnorm_id] at hlem
    simp only [ContinuousLinearMap.id_apply] at hlem
    have hcs : ⟪rhs, w⟫ ≤ ‖rhs‖ * ‖w‖ := real_inner_le_norm rhs w
    have hAw : 0 ≤ ⟪A w, w⟫ := isAccretive_iff_inner_left.mp hA w
    have h1 : (1 / τ : ℝ) * ((‖y₁‖ - ‖y₀‖) * ‖w‖) ≤ ‖rhs‖ * ‖w‖ := by
      have hmul : (1 / τ : ℝ) * ((‖y₁‖ - ‖y₀‖) * ‖w‖) ≤ (1 / τ : ℝ) * ⟪y₁ - y₀, w⟫ :=
        mul_le_mul_of_nonneg_left hlem (by positivity)
      linarith
    by_cases hw0 : w = 0
    · have hy_eq : y₁ = (-(1 - σ) / σ) • y₀ := by
        have hσ_pos : (0 : ℝ) < σ := by linarith
        have : σ • y₁ = -(1 - σ) • y₀ := by
          calc σ • y₁ = w - (1 - σ) • y₀ := by simp [w]
            _ = -(1 - σ) • y₀ := by rw [hw0, zero_sub, neg_smul]
        calc y₁ = σ⁻¹ • (σ • y₁) := by rw [inv_smul_smul₀ (ne_of_gt hσ_pos)]
          _ = σ⁻¹ • (-(1 - σ) • y₀) := by rw [this]
          _ = (-(1 - σ) / σ) • y₀ := by rw [smul_smul]; ring_nf
      rw [hy_eq, norm_smul, Real.norm_eq_abs]
      have hσ_pos : (0 : ℝ) < σ := by linarith
      have habs : |-(1 - σ) / σ| ≤ 1 := by
        rw [abs_div, abs_neg, abs_of_pos hσ_pos, div_le_one hσ_pos, abs_le]
        constructor <;> linarith
      have h1' : |-(1 - σ) / σ| * ‖y₀‖ ≤ 1 * ‖y₀‖ :=
        mul_le_mul_of_nonneg_right habs (norm_nonneg _)
      have h2' : 0 ≤ τ * ‖rhs‖ := mul_nonneg (le_of_lt hτ) (norm_nonneg _)
      linarith
    · have hw_pos : 0 < ‖w‖ := norm_pos_iff.mpr hw0
      have hdiv : (1 / τ : ℝ) * (‖y₁‖ - ‖y₀‖) ≤ ‖rhs‖ := by nlinarith
      have hmulτ : ‖y₁‖ - ‖y₀‖ ≤ τ * ‖rhs‖ := by
        have := mul_le_mul_of_nonneg_left hdiv (le_of_lt hτ)
        have hcancel : τ * ((1 / τ : ℝ) * (‖y₁‖ - ‖y₀‖)) = ‖y₁‖ - ‖y₀‖ := by
          field_simp [ne_of_gt hτ]
        linarith
      linarith
  · push Not at hy
    have h2' : 0 ≤ τ * ‖rhs‖ := mul_nonneg (le_of_lt hτ) (norm_nonneg _)
    linarith

/-- Two-level weighted difference scheme without memory (eqs. (2.5)--(2.6)):
`(y^{n+1} - y^n) / τ + A (σ y^{n+1} + (1 - σ) y^n) = f^{n+σ}` with `y^0 = u₀`. -/
def IsWeightedNoMemoryScheme (A : H →L[ℝ] H) (f : ℕ → H) (u₀ : H) (τ σ : ℝ)
    (y : ℕ → H) : Prop :=
  y 0 = u₀ ∧ ∀ n : ℕ,
    (1 / τ : ℝ) • (y (n + 1) - y n) + A (σ • y (n + 1) + (1 - σ) • y n) = f n

theorem isWeightedNoMemoryScheme_def (A : H →L[ℝ] H) (f : ℕ → H) (u₀ : H) (τ σ : ℝ)
    (y : ℕ → H) :
    IsWeightedNoMemoryScheme A f u₀ τ σ y ↔
      y 0 = u₀ ∧ ∀ n : ℕ,
        (1 / τ : ℝ) • (y (n + 1) - y n) + A (σ • y (n + 1) + (1 - σ) • y n) = f n :=
  Iff.rfl

/-- Unconditional stability (eq. (2.7)) of the two-level weighted scheme without memory
for `A ≥ 0` and `σ ≥ 1/2`: `‖y^{n+1}‖ ≤ ‖u₀‖ + ∑_{k=0}^n τ ‖f^{k+σ}‖`. -/
theorem weightedScheme_noMemory_stability [CompleteSpace H] {A : H →L[ℝ] H} (hA : IsAccretive A)
    {f : ℕ → H} {u₀ : H} {τ σ : ℝ} (hτ : 0 < τ) (hσ : (1 / 2 : ℝ) ≤ σ)
    {y : ℕ → H} (hy : IsWeightedNoMemoryScheme A f u₀ τ σ y) (n : ℕ) :
    ‖y (n + 1)‖ ≤ ‖u₀‖ + ∑ k ∈ Finset.range (n + 1), τ * ‖f k‖ := by
  induction n with
  | zero =>
    rw [Finset.sum_range_one, ← hy.1]
    exact weightedScheme_noMemory_step hA hτ hσ (hy.2 0)
  | succ m ih =>
    rw [Finset.sum_range_succ]
    linarith [weightedScheme_noMemory_step hA hτ hσ (hy.2 (m + 1))]

/-- Component-wise splitting scheme without memory (eq. (2.9)) for `A = ∑_{α=0}^{p-1} A_α`. -/
def IsComponentSplittingNoMemory {p : ℕ} (A : Fin p → H →L[ℝ] H) (f : ℕ → Fin p → H)
    (u₀ : H) (τ σ : ℝ) (y : ℕ → Fin (p + 1) → H) : Prop :=
  y 0 0 = u₀ ∧
  (∀ n : ℕ, y (n + 1) 0 = y n (Fin.last p)) ∧
  ∀ (n : ℕ) (α : Fin p),
    (1 / τ : ℝ) • (y n α.succ - y n α.castSucc) +
      A α (σ • y n α.succ + (1 - σ) • y n α.castSucc) = f n α

theorem isComponentSplittingNoMemory_def {p : ℕ} (A : Fin p → H →L[ℝ] H) (f : ℕ → Fin p → H)
    (u₀ : H) (τ σ : ℝ) (y : ℕ → Fin (p + 1) → H) :
    IsComponentSplittingNoMemory A f u₀ τ σ y ↔
      y 0 0 = u₀ ∧
      (∀ n : ℕ, y (n + 1) 0 = y n (Fin.last p)) ∧
      ∀ (n : ℕ) (α : Fin p),
        (1 / τ : ℝ) • (y n α.succ - y n α.castSucc) +
          A α (σ • y n α.succ + (1 - σ) • y n α.castSucc) = f n α :=
  Iff.rfl

/-- Unconditional stability of the inhomogeneous component-wise splitting scheme (eq. (2.9))
for `A_α ≥ 0` and `σ ≥ 1/2`:
`‖y^{n+1}‖ ≤ ‖u₀‖ + ∑_{k=0}^n ∑_{α=1}^p τ ‖f_α^{k+σ}‖`. -/
theorem componentSplitting_noMemory_stability [CompleteSpace H] {p : ℕ}
    {A : Fin p → H →L[ℝ] H} (hA : ∀ α : Fin p, IsAccretive (A α)) {f : ℕ → Fin p → H}
    {u₀ : H} {τ σ : ℝ} (hτ : 0 < τ) (hσ : (1 / 2 : ℝ) ≤ σ) {y : ℕ → Fin (p + 1) → H}
    (hy : IsComponentSplittingNoMemory A f u₀ τ σ y) (n : ℕ) :
    ‖y (n + 1) 0‖ ≤ ‖u₀‖ + ∑ k ∈ Finset.range (n + 1), ∑ α : Fin p, τ * ‖f k α‖ := by
  have hsub : ∀ (k : ℕ) (α : Fin p), ‖y k α.succ‖ ≤ ‖y k α.castSucc‖ + τ * ‖f k α‖ :=
    fun k α ↦ weightedScheme_noMemory_step (hA α) hτ hσ (hy.2.2 k α)
  have hlevel : ∀ k : ℕ,
      ‖y k (Fin.last p)‖ ≤ ‖y k 0‖ + ∑ α : Fin p, τ * ‖f k α‖ := by
    intro k
    have hchain : ∀ (j : ℕ) (hj : j ≤ p),
        ‖y k ⟨j, Nat.lt_succ_of_le hj⟩‖ ≤
          ‖y k 0‖ + ∑ r ∈ Finset.range j,
            if hr : r < p then τ * ‖f k ⟨r, hr⟩‖ else 0 := by
      intro j
      induction j with
      | zero => intro _; simp
      | succ j ih =>
        intro hj
        have hj' : j < p := Nat.lt_of_succ_le hj
        have hstep : ‖y k ⟨j + 1, Nat.lt_succ_of_le hj⟩‖ ≤
            ‖y k ⟨j, Nat.lt_succ_of_le (Nat.le_of_lt hj')⟩‖ + τ * ‖f k ⟨j, hj'⟩‖ :=
          hsub k ⟨j, hj'⟩
        have hprev := ih (Nat.le_of_lt hj')
        rw [Finset.sum_range_succ, dite_eq_left hj']
        linarith
    have hp_bound := hchain p le_rfl
    have hsum_eq : (∑ r ∈ Finset.range p, if hr : r < p then τ * ‖f k ⟨r, hr⟩‖ else 0) =
        ∑ α : Fin p, τ * ‖f k α‖ := by
      rw [← Fin.sum_univ_eq_sum_range (fun r ↦ if hr : r < p then τ * ‖f k ⟨r, hr⟩‖ else 0)]
      refine Finset.sum_congr rfl fun α _ ↦ ?_
      rw [dite_eq_left α.isLt]
    rw [hsum_eq] at hp_bound
    exact hp_bound
  induction n with
  | zero =>
    rw [hy.2.1 0, Finset.sum_range_one, ← hy.1]
    exact hlevel 0
  | succ m ih =>
    rw [hy.2.1 (m + 1), Finset.sum_range_succ]
    linarith [hlevel (m + 1)]

/-- Homogeneous corollary of eq. (2.9): when `f = 0`, `‖y^{n+1}‖ ≤ ‖u₀‖`. -/
theorem componentSplitting_noMemory_stability_zero [CompleteSpace H] {p : ℕ}
    {A : Fin p → H →L[ℝ] H} (hA : ∀ α : Fin p, IsAccretive (A α)) {u₀ : H} {τ σ : ℝ}
    (hτ : 0 < τ) (hσ : (1 / 2 : ℝ) ≤ σ) {y : ℕ → Fin (p + 1) → H}
    (hy : IsComponentSplittingNoMemory A (fun _ _ ↦ 0) u₀ τ σ y) (n : ℕ) :
    ‖y (n + 1) 0‖ ≤ ‖u₀‖ := by
  have h := componentSplitting_noMemory_stability hA hτ hσ hy n
  simpa using h

/-- Regularized additive scheme without memory (eq. (2.10)) for `A = ∑_{α=0}^{p-1} A_α`:
`(y^{n+1} - y^n) / τ + ∑_{α=1}^p (I + σ τ A_α)^{-1} A_α y^n = f^{n+σ}` with `y^0 = u₀`. -/
def IsRegularizedAdditiveNoMemory {p : ℕ} (A : Fin p → H →L[ℝ] H) (f : ℕ → H)
    (u₀ : H) (τ σ : ℝ) (y : ℕ → H) : Prop :=
  y 0 = u₀ ∧ ∀ n : ℕ,
    (1 / τ : ℝ) • (y (n + 1) - y n) +
      ∑ α : Fin p, (Ring.inverse (ContinuousLinearMap.id ℝ H + (σ * τ) • A α)) (A α (y n)) = f n

theorem isRegularizedAdditiveNoMemory_def {p : ℕ} (A : Fin p → H →L[ℝ] H) (f : ℕ → H)
    (u₀ : H) (τ σ : ℝ) (y : ℕ → H) :
    IsRegularizedAdditiveNoMemory A f u₀ τ σ y ↔
      y 0 = u₀ ∧ ∀ n : ℕ,
        (1 / τ : ℝ) • (y (n + 1) - y n) +
          ∑ α : Fin p, (Ring.inverse (ContinuousLinearMap.id ℝ H + (σ * τ) • A α)) (A α (y n)) =
            f n :=
  Iff.rfl

/-- Characterization of each regularized operator application
`w_α = (I + σ τ A_α)^{-1} (A_α x)` via `(I + σ τ A_α) w_α = A_α x` when `A_α ≥ 0` and `σ τ > 0`. -/
theorem regularizedAdditive_term_spec [CompleteSpace H] {B : H →L[ℝ] H} (hB : IsAccretive B)
    {c : ℝ} (hc : 0 < c) (x : H) :
    (ContinuousLinearMap.id ℝ H + c • B)
      ((Ring.inverse (ContinuousLinearMap.id ℝ H + c • B)) (B x)) = B x := by
  have hUnit := isUnit_id_add_smul_of_isAccretive hB hc
  rcases hUnit with ⟨u, hu⟩
  rw [← hu, Ring.inverse_unit]
  exact congrArg (fun f : H →L[ℝ] H ↦ f (B x)) u.mul_inv

/-- Unconditional stability of the regularized additive scheme (eq. (2.10)) for `0 < p`,
`A_α ≥ 0`, `τ > 0`, and `σ ≥ p / 2`: `‖y^{n+1}‖ ≤ ‖u₀‖ + ∑_{k=0}^n τ ‖f^{k+σ}‖`. -/
theorem regularizedAdditiveNoMemory_stability [CompleteSpace H] {p : ℕ} (hp : 0 < p)
    {A : Fin p → H →L[ℝ] H} (hA : ∀ α : Fin p, IsAccretive (A α)) {f : ℕ → H}
    {u₀ : H} {τ σ : ℝ} (hτ : 0 < τ) (hσ : (p : ℝ) / 2 ≤ σ)
    {y : ℕ → H} (hy : IsRegularizedAdditiveNoMemory A f u₀ τ σ y) (n : ℕ) :
    ‖y (n + 1)‖ ≤ ‖u₀‖ + ∑ k ∈ Finset.range (n + 1), τ * ‖f k‖ := by
  have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr hp
  have hp_ne : (p : ℝ) ≠ 0 := ne_of_gt hp_pos
  have hτ_ne : τ ≠ 0 := ne_of_gt hτ
  have hσ_pos : 0 < σ := by linarith
  have hστ_pos : 0 < σ * τ := mul_pos hσ_pos hτ
  have hstep : ∀ k : ℕ, ‖y (k + 1)‖ ≤ ‖y k‖ + τ * ‖f k‖ := by
    intro k
    let w : Fin p → H := fun α ↦
      (Ring.inverse (ContinuousLinearMap.id ℝ H + (σ * τ) • A α)) (A α (y k))
    let z : Fin p → H := fun α ↦ y k - ((p : ℝ) * τ) • w α
    have hz_le : ∀ α : Fin p, ‖z α‖ ≤ ‖y k‖ := by
      intro α
      have hspec := regularizedAdditive_term_spec (hA α) hστ_pos (y k)
      have hAw : A α (y k - (σ * τ) • w α) = w α := by
        have hlin : w α + (σ * τ) • A α (w α) = A α (y k) := by
          simpa [add_apply, ContinuousLinearMap.id_apply, smul_apply] using hspec
        rw [map_sub, map_smul]
        calc A α (y k) - (σ * τ) • A α (w α)
            = (w α + (σ * τ) • A α (w α)) - (σ * τ) • A α (w α) := by rw [hlin]
          _ = w α := by abel
      have hacc_w : (σ * τ) * ⟪w α, w α⟫ ≤ ⟪w α, y k⟫ := by
        have h0 := isAccretive_iff_inner_left.mp (hA α) (y k - (σ * τ) • w α)
        rw [hAw, inner_sub_right, real_inner_smul_right] at h0
        linarith
      have hnorm_z_sq : ‖z α‖ ^ 2 ≤ ‖y k‖ ^ 2 := by
        rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq]
        simp only [z, inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right,
          RCLike.conj_to_real]
        have hsym : ⟪y k, w α⟫ = ⟪w α, y k⟫ := (real_inner_comm (y k) (w α)).symm
        have hww : 0 ≤ ⟪w α, w α⟫ := real_inner_self_nonneg
        have hquad : 0 ≤ (p : ℝ) * τ ^ 2 * (2 * σ - (p : ℝ)) * ⟪w α, w α⟫ :=
          mul_nonneg (mul_nonneg (mul_nonneg (le_of_lt hp_pos) (sq_nonneg τ)) (by linarith)) hww
        have hmul_acc : 2 * ((p : ℝ) * τ) * ((σ * τ) * ⟪w α, w α⟫) ≤
            2 * ((p : ℝ) * τ) * ⟪w α, y k⟫ :=
          mul_le_mul_of_nonneg_left hacc_w (by positivity)
        have hexpand : ⟪y k, y k⟫ - (p : ℝ) * τ * ⟪w α, y k⟫ -
            (p : ℝ) * τ * (⟪y k, w α⟫ - (p : ℝ) * τ * ⟪w α, w α⟫) =
              ⟪y k, y k⟫ - 2 * ((p : ℝ) * τ) * ⟪w α, y k⟫ +
                (p : ℝ) * τ * ((p : ℝ) * τ * ⟪w α, w α⟫) := by
          rw [hsym]
          ring
        have hid : ⟪y k, y k⟫ - 2 * ((p : ℝ) * τ) * ((σ * τ) * ⟪w α, w α⟫) +
            (p : ℝ) * τ * ((p : ℝ) * τ * ⟪w α, w α⟫) =
              ⟪y k, y k⟫ - (p : ℝ) * τ ^ 2 * (2 * σ - (p : ℝ)) * ⟪w α, w α⟫ := by
          ring
        linarith
      nlinarith [norm_nonneg (z α), norm_nonneg (y k)]
    have hy_repr : y (k + 1) = (1 / (p : ℝ)) • (∑ α : Fin p, z α) + τ • f k := by
      have heq := congrArg (fun v : H ↦ τ • v) (hy.2 k)
      rw [smul_add, smul_smul, mul_one_div_cancel hτ_ne, one_smul] at heq
      have hsum_z : (1 / (p : ℝ)) • ∑ α : Fin p, z α = y k - τ • ∑ α : Fin p, w α := by
        simp only [z, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
          Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℝ, ← Finset.smul_sum, smul_sub, smul_smul]
        have hp_cancel : (1 / (p : ℝ)) * (p : ℝ) = 1 := one_div_mul_cancel hp_ne
        have hpτ_cancel : (1 / (p : ℝ)) * ((p : ℝ) * τ) = τ := by
          rw [← mul_assoc, hp_cancel, one_mul]
        rw [hp_cancel, one_smul, hpτ_cancel]
      rw [hsum_z]
      calc y (k + 1)
          = (y (k + 1) - y k + τ • ∑ α : Fin p, w α) + (y k - τ • ∑ α : Fin p, w α) := by abel
        _ = (y k - τ • ∑ α : Fin p, w α) + τ • f k := by rw [heq, add_comm]
    rw [hy_repr]
    calc ‖(1 / (p : ℝ)) • (∑ α : Fin p, z α) + τ • f k‖
        ≤ ‖(1 / (p : ℝ)) • ∑ α : Fin p, z α‖ + ‖τ • f k‖ := norm_add_le _ _
      _ = (1 / (p : ℝ)) * ‖∑ α : Fin p, z α‖ + τ * ‖f k‖ := by
          rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
            abs_of_pos (by positivity), abs_of_pos hτ]
      _ ≤ (1 / (p : ℝ)) * (∑ α : Fin p, ‖z α‖) + τ * ‖f k‖ := by
          gcongr
          exact norm_sum_le _ _
      _ ≤ (1 / (p : ℝ)) * (∑ _α : Fin p, ‖y k‖) + τ * ‖f k‖ := by
          gcongr with α _
          exact hz_le α
      _ = ‖y k‖ + τ * ‖f k‖ := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          congr 1
          field_simp [hp_ne]
  induction n with
  | zero =>
    rw [Finset.sum_range_one, ← hy.1]
    exact hstep 0
  | succ m ih =>
    rw [Finset.sum_range_succ]
    linarith [hstep (m + 1)]

/-- Homogeneous corollary of eq. (2.10): when `f = 0` and `σ ≥ p / 2`, `‖y^{n+1}‖ ≤ ‖u₀‖`. -/
theorem regularizedAdditiveNoMemory_stability_zero [CompleteSpace H] {p : ℕ} (hp : 0 < p)
    {A : Fin p → H →L[ℝ] H} (hA : ∀ α : Fin p, IsAccretive (A α)) {u₀ : H} {τ σ : ℝ}
    (hτ : 0 < τ) (hσ : (p : ℝ) / 2 ≤ σ)
    {y : ℕ → H} (hy : IsRegularizedAdditiveNoMemory A (fun _ ↦ 0) u₀ τ σ y) (n : ℕ) :
    ‖y (n + 1)‖ ≤ ‖u₀‖ := by
  have h := regularizedAdditiveNoMemory_stability hp hA hτ hσ hy n
  simpa using h

/-- Additive-averaged scheme (eq. (2.11)) without memory for `A = ∑_{α=0}^{p-1} A_α`:
`(y^{n+1}_α - y^n) / (p τ) + A_α (σ y^{n+1}_α + (1 - σ) y^n) = f^{n+σ}_α`,
`y^{n+1} = (1 / p) ∑_{α=1}^p y^{n+1}_α`. -/
def IsAdditiveAveragedNoMemory {p : ℕ} (A : Fin p → H →L[ℝ] H)
    (f : ℕ → Fin p → H) (u₀ : H) (τ σ : ℝ) (y : ℕ → H) (ySub : ℕ → Fin p → H) : Prop :=
  y 0 = u₀ ∧
  (∀ (n : ℕ) (α : Fin p),
    (1 / ((p : ℝ) * τ)) • (ySub n α - y n) + A α (σ • ySub n α + (1 - σ) • y n) = f n α) ∧
  ∀ n : ℕ, y (n + 1) = (1 / (p : ℝ)) • ∑ α : Fin p, ySub n α

theorem isAdditiveAveragedNoMemory_def {p : ℕ} (A : Fin p → H →L[ℝ] H)
    (f : ℕ → Fin p → H) (u₀ : H) (τ σ : ℝ) (y : ℕ → H) (ySub : ℕ → Fin p → H) :
    IsAdditiveAveragedNoMemory A f u₀ τ σ y ySub ↔
      y 0 = u₀ ∧
      (∀ (n : ℕ) (α : Fin p),
        (1 / ((p : ℝ) * τ)) • (ySub n α - y n) + A α (σ • ySub n α + (1 - σ) • y n) = f n α) ∧
      ∀ n : ℕ, y (n + 1) = (1 / (p : ℝ)) • ∑ α : Fin p, ySub n α :=
  Iff.rfl

/-- Unconditional stability of the inhomogeneous additive-averaged scheme (eq. (2.11)) for
`0 < p`, `A_α ≥ 0`, and `σ ≥ 1/2`: `‖y^{n+1}‖ ≤ ‖u₀‖ + ∑_{k=0}^n ∑_{α=1}^p τ ‖f_α^{k+σ}‖`. -/
theorem additiveAveraged_noMemory_stability [CompleteSpace H] {p : ℕ} (hp : 0 < p)
    {A : Fin p → H →L[ℝ] H} (hA : ∀ α : Fin p, IsAccretive (A α)) {f : ℕ → Fin p → H}
    {u₀ : H} {τ σ : ℝ} (hτ : 0 < τ) (hσ : (1 / 2 : ℝ) ≤ σ) {y : ℕ → H} {ySub : ℕ → Fin p → H}
    (hy : IsAdditiveAveragedNoMemory A f u₀ τ σ y ySub) (n : ℕ) :
    ‖y (n + 1)‖ ≤ ‖u₀‖ + ∑ k ∈ Finset.range (n + 1), ∑ α : Fin p, τ * ‖f k α‖ := by
  have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr hp
  have hp_ne : (p : ℝ) ≠ 0 := ne_of_gt hp_pos
  have hsub : ∀ (k : ℕ) (α : Fin p), ‖ySub k α‖ ≤ ‖y k‖ + ((p : ℝ) * τ) * ‖f k α‖ :=
    fun k α ↦ weightedScheme_noMemory_step (hA α) (mul_pos hp_pos hτ) hσ (hy.2.1 k α)
  have hstep : ∀ k : ℕ, ‖y (k + 1)‖ ≤ ‖y k‖ + ∑ α : Fin p, τ * ‖f k α‖ := by
    intro k
    rw [hy.2.2 k, norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity)]
    calc (1 / (p : ℝ)) * ‖∑ α : Fin p, ySub k α‖
        ≤ (1 / (p : ℝ)) * ∑ α : Fin p, ‖ySub k α‖ :=
          mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity)
      _ ≤ (1 / (p : ℝ)) * ∑ α : Fin p, (‖y k‖ + ((p : ℝ) * τ) * ‖f k α‖) :=
          mul_le_mul_of_nonneg_left
            (Finset.sum_le_sum fun α _ ↦ hsub k α) (by positivity)
      _ = ‖y k‖ + ∑ α : Fin p, τ * ‖f k α‖ := by
          rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
            nsmul_eq_mul, mul_add, Finset.mul_sum]
          congr 1
          · field_simp [hp_ne]
          · refine Finset.sum_congr rfl fun α _ ↦ ?_
            field_simp [hp_ne]
  induction n with
  | zero =>
    rw [Finset.sum_range_one, ← hy.1]
    exact hstep 0
  | succ m ih =>
    rw [Finset.sum_range_succ]
    linarith [hstep (m + 1)]

/-- Homogeneous corollary of eq. (2.11): when `f = 0`, `‖y^{n+1}‖ ≤ ‖u₀‖`. -/
theorem additiveAveraged_noMemory_stability_zero [CompleteSpace H] {p : ℕ} (hp : 0 < p)
    {A : Fin p → H →L[ℝ] H} (hA : ∀ α : Fin p, IsAccretive (A α)) {u₀ : H} {τ σ : ℝ}
    (hτ : 0 < τ) (hσ : (1 / 2 : ℝ) ≤ σ) {y : ℕ → H} {ySub : ℕ → Fin p → H}
    (hy : IsAdditiveAveragedNoMemory A (fun _ _ ↦ 0) u₀ τ σ y ySub) (n : ℕ) :
    ‖y (n + 1)‖ ≤ ‖u₀‖ := by
  have h := additiveAveraged_noMemory_stability hp hA hτ hσ hy n
  simpa using h

end ProblemWithoutMemory

/-! ### Section 2.2: Exponential-sum memory kernels and Volterra positivity (eqs. (2.13)--(2.14)) -/

section ExponentialKernel

/-- Exponential-sum memory kernel `k(t) = ∑_{i=1}^m a_i exp(-b_i t)` (eq. (3.1)). -/
@[expose]
def expSumKernel {m : ℕ} (a b : Fin m → ℝ) (t : ℝ) : ℝ :=
  ∑ i : Fin m, a i * Real.exp (-b i * t)

theorem expSumKernel_def {m : ℕ} (a b : Fin m → ℝ) (t : ℝ) :
    expSumKernel a b t = ∑ i : Fin m, a i * Real.exp (-b i * t) :=
  rfl

/-- Nonnegativity `k(t) ≥ 0` (first condition of eq. (2.14)) when `a_i ≥ 0`. -/
theorem expSumKernel_nonneg {m : ℕ} {a : Fin m → ℝ} (ha : ∀ i, 0 ≤ a i)
    (b : Fin m → ℝ) (t : ℝ) :
    0 ≤ expSumKernel a b t :=
  Finset.sum_nonneg fun i _ ↦ mul_nonneg (ha i) (Real.exp_nonneg _)

/-- Exact first derivative `k'(t) = -∑_i a_i b_i exp(-b_i t)` of `expSumKernel a b`. -/
theorem hasDerivAt_expSumKernel {m : ℕ} (a b : Fin m → ℝ) (t : ℝ) :
    HasDerivAt (expSumKernel a b) (-(∑ i : Fin m, a i * b i * Real.exp (-b i * t))) t := by
  have hterm : ∀ i ∈ (Finset.univ : Finset (Fin m)),
      HasDerivAt (fun r ↦ a i * Real.exp (-b i * r)) (-(a i * b i * Real.exp (-b i * t))) t := by
    intro i _
    have hlin : HasDerivAt (fun r ↦ -b i * r) (-b i) t := by
      simpa using (hasDerivAt_id t).const_mul (-b i)
    have hexp := ((Real.hasDerivAt_exp _).comp t hlin).const_mul (a i)
    convert hexp using 1
    · ext r
      simp
    · ring
  have hsum := HasDerivAt.fun_sum hterm
  simp only [Finset.sum_neg_distrib] at hsum
  exact hsum

/-- Nonpositivity of the first derivative `dk/dt ≤ 0` (second condition of eq. (2.14))
when `a_i ≥ 0` and `b_i ≥ 0`. -/
theorem expSumKernel_deriv_nonpos {m : ℕ} {a b : Fin m → ℝ}
    (ha : ∀ i, 0 ≤ a i) (hb : ∀ i, 0 ≤ b i) (t : ℝ) :
    deriv (expSumKernel a b) t ≤ 0 := by
  rw [(hasDerivAt_expSumKernel a b t).deriv]
  refine neg_nonpos.mpr (Finset.sum_nonneg fun i _ ↦ ?_)
  exact mul_nonneg (mul_nonneg (ha i) (hb i)) (Real.exp_nonneg _)

/-- Exact second derivative `k''(t) = ∑_i a_i b_i^2 exp(-b_i t)` of `expSumKernel a b`. -/
theorem hasDerivAt_deriv_expSumKernel {m : ℕ} (a b : Fin m → ℝ) (t : ℝ) :
    HasDerivAt (deriv (expSumKernel a b))
      (∑ i : Fin m, a i * b i ^ 2 * Real.exp (-b i * t)) t := by
  have hderiv_fn : deriv (expSumKernel a b) =
      fun r ↦ -(∑ i : Fin m, a i * b i * Real.exp (-b i * r)) := by
    ext r
    exact (hasDerivAt_expSumKernel a b r).deriv
  rw [hderiv_fn]
  have hterm : ∀ i ∈ (Finset.univ : Finset (Fin m)),
      HasDerivAt (fun r ↦ a i * b i * Real.exp (-b i * r))
        (-(a i * b i ^ 2 * Real.exp (-b i * t))) t := by
    intro i _
    have hlin : HasDerivAt (fun r ↦ -b i * r) (-b i) t := by
      simpa using (hasDerivAt_id t).const_mul (-b i)
    have hexp := ((Real.hasDerivAt_exp _).comp t hlin).const_mul (a i * b i)
    convert hexp using 1
    · ext r
      simp
    · ring
  have hsum := (HasDerivAt.fun_sum hterm).neg
  simp only [Finset.sum_neg_distrib, neg_neg] at hsum
  exact hsum

/-- Nonnegativity of the second derivative `d²k/dt² ≥ 0` (third condition of eq. (2.14))
when `a_i ≥ 0`. -/
theorem expSumKernel_secondDeriv_nonneg {m : ℕ} {a : Fin m → ℝ}
    (ha : ∀ i, 0 ≤ a i) (b : Fin m → ℝ) (t : ℝ) :
    0 ≤ deriv (deriv (expSumKernel a b)) t := by
  rw [(hasDerivAt_deriv_expSumKernel a b t).deriv]
  refine Finset.sum_nonneg fun i _ ↦ ?_
  exact mul_nonneg (mul_nonneg (ha i) (sq_nonneg _)) (Real.exp_nonneg _)

private lemma intervalIntegral_finset_sum_real {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℝ)
    (a b : ℝ) (hf : ∀ i ∈ s, IntervalIntegrable (f i) MeasureTheory.volume a b) :
    (∫ x in a..b, ∑ i ∈ s, f i x) = ∑ i ∈ s, ∫ x in a..b, f i x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    have hsum_int : IntervalIntegrable (fun x ↦ ∑ j ∈ s, f j x) MeasureTheory.volume a b := by
      rw [← Finset.sum_fn]
      exact IntervalIntegrable.sum s fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)
    rw [intervalIntegral.integral_add (hf i (Finset.mem_insert_self i s)) hsum_int]
    rw [ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)]

/-- Volterra positive definiteness (eq. (2.13)) of the exponential-sum kernel
`k(t) = ∑_i a_i exp(-b_i t)` for `a_i ≥ 0`, `b_i ≥ 0`, `T ≥ 0`, and `ψ ∈ C[0, T]`:
`0 ≤ ∫_{t=0}^T ψ(t) (∫_{s=0}^t k(t - s) ψ(s) ds) dt`. -/
theorem expSumKernel_volterra_nonneg {m : ℕ} {a b : Fin m → ℝ}
    (ha : ∀ i, 0 ≤ a i) (hb : ∀ i, 0 ≤ b i) {T : ℝ} (hT : 0 ≤ T)
    {ψ : ℝ → ℝ} (hψ : ContinuousOn ψ (Set.Icc (0 : ℝ) T)) :
    0 ≤ ∫ t in (0 : ℝ)..T, ψ t * ∫ s in (0 : ℝ)..t, expSumKernel a b (t - s) * ψ s := by
  let ψExt : ℝ → ℝ := fun s ↦ ψ (Set.projIcc (0 : ℝ) T hT s).1
  have hψExt_cont : Continuous ψExt :=
    hψ.comp_continuous continuous_projIcc.subtype_val fun s ↦ (Set.projIcc (0 : ℝ) T hT s).2
  have hψExt_eq : ∀ s ∈ Set.Icc (0 : ℝ) T, ψExt s = ψ s :=
    fun s hs ↦ congrArg (fun x : Set.Icc (0 : ℝ) T ↦ ψ x.1) (Set.projIcc_of_mem hT hs)
  let w : Fin m → ℝ → ℝ := fun i t ↦
    Real.exp (-b i * t) * ∫ s in (0 : ℝ)..t, Real.exp (b i * s) * ψExt s
  have hw_eq : ∀ (i : Fin m) (t : ℝ),
      w i t = ∫ s in (0 : ℝ)..t, Real.exp (-b i * (t - s)) * ψExt s := by
    intro i t
    dsimp only [w]
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun s _ ↦ ?_
    rw [← mul_assoc, ← Real.exp_add]
    congr 2
    ring
  have hw_cont : ∀ i : Fin m, Continuous (w i) := by
    intro i
    have hint_cont : Continuous (fun s ↦ Real.exp (b i * s) * ψExt s) :=
      (Real.continuous_exp.comp (continuous_const.mul continuous_id')).mul hψExt_cont
    exact (Real.continuous_exp.comp (continuous_const.mul continuous_id')).mul
      (intervalIntegral.continuous_primitive (fun a c ↦ hint_cont.intervalIntegrable a c) 0)
  have hw_deriv : ∀ (i : Fin m) (t : ℝ),
      HasDerivAt (w i) (ψExt t - b i * w i t) t := by
    intro i t
    have hlin : HasDerivAt (fun r ↦ -b i * r) (-b i) t := by
      simpa using (hasDerivAt_id t).const_mul (-b i)
    have hexp : HasDerivAt (fun r ↦ Real.exp (-b i * r)) (Real.exp (-b i * t) * (-b i)) t :=
      (Real.hasDerivAt_exp _).comp t hlin
    have hint_cont : Continuous (fun s ↦ Real.exp (b i * s) * ψExt s) :=
      (Real.continuous_exp.comp (continuous_const.mul continuous_id')).mul hψExt_cont
    have hint : HasDerivAt (fun r ↦ ∫ s in (0 : ℝ)..r, Real.exp (b i * s) * ψExt s)
        (Real.exp (b i * t) * ψExt t) t :=
      intervalIntegral.integral_hasDerivAt_right (hint_cont.intervalIntegrable _ _)
        (hint_cont.stronglyMeasurableAtFilter _ _) hint_cont.continuousAt
    convert hexp.mul hint using 1
    dsimp only [w]
    have hexp_cancel : Real.exp (-b i * t) * Real.exp (b i * t) = 1 := by
      rw [← Real.exp_add]
      simp
    symm
    calc (Real.exp (-b i * t) * -b i) * (∫ s in (0 : ℝ)..t, Real.exp (b i * s) * ψExt s) +
          Real.exp (-b i * t) * (Real.exp (b i * t) * ψExt t)
        = (Real.exp (-b i * t) * Real.exp (b i * t)) * ψExt t -
            b i * (Real.exp (-b i * t) * ∫ s in (0 : ℝ)..t, Real.exp (b i * s) * ψExt s) := by
            ring
      _ = ψExt t - b i * (Real.exp (-b i * t) *
            ∫ s in (0 : ℝ)..t, Real.exp (b i * s) * ψExt s) := by
            rw [hexp_cancel, one_mul]
  have hterm_nonneg : ∀ i : Fin m, 0 ≤ ∫ t in (0 : ℝ)..T, ψExt t * w i t := by
    intro i
    have hsq_deriv : ∀ t ∈ Set.uIcc (0 : ℝ) T,
        HasDerivAt (fun r ↦ (1 / 2 : ℝ) * w i r ^ 2) (ψExt t * w i t - b i * w i t ^ 2) t := by
      intro t _
      have hd := ((hw_deriv i t).pow 2).const_mul (1 / 2 : ℝ)
      convert hd using 1
      ring
    have hd_cont : Continuous (fun t ↦ ψExt t * w i t - b i * w i t ^ 2) :=
      (hψExt_cont.mul (hw_cont i)).sub (continuous_const.mul ((hw_cont i).pow 2))
    have hftc : ∫ t in (0 : ℝ)..T, (ψExt t * w i t - b i * w i t ^ 2) =
        (1 / 2 : ℝ) * w i T ^ 2 - (1 / 2 : ℝ) * w i 0 ^ 2 :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt hsq_deriv (hd_cont.intervalIntegrable _ _)
    have hw0 : w i 0 = 0 := by simp [w]
    rw [hw0] at hftc
    have hsub_int : (∫ t in (0 : ℝ)..T, (ψExt t * w i t - b i * w i t ^ 2)) =
        (∫ t in (0 : ℝ)..T, ψExt t * w i t) -
          ∫ t in (0 : ℝ)..T, b i * w i t ^ 2 :=
      intervalIntegral.integral_sub
        ((hψExt_cont.mul (hw_cont i)).intervalIntegrable _ _)
        ((continuous_const.mul ((hw_cont i).pow 2)).intervalIntegrable _ _)
    have hquad_nonneg : 0 ≤ ∫ t in (0 : ℝ)..T, b i * w i t ^ 2 :=
      intervalIntegral.integral_nonneg hT fun t _ ↦ mul_nonneg (hb i) (sq_nonneg _)
    linarith [sq_nonneg (w i T)]
  have hcongr_outer :
      (∫ t in (0 : ℝ)..T, ψ t * ∫ s in (0 : ℝ)..t, expSumKernel a b (t - s) * ψ s) =
        ∑ i : Fin m, a i * ∫ t in (0 : ℝ)..T, ψExt t * w i t := by
    have h_inner_eq : ∀ t ∈ Set.uIcc (0 : ℝ) T,
        ψ t * (∫ s in (0 : ℝ)..t, expSumKernel a b (t - s) * ψ s) =
          ∑ i : Fin m, a i * (ψExt t * w i t) := by
      intro t ht
      rw [Set.uIcc_of_le hT] at ht
      have h_s_eq : (∫ s in (0 : ℝ)..t, expSumKernel a b (t - s) * ψ s) =
          ∑ i : Fin m, a i * w i t := by
        have h1 : (∫ s in (0 : ℝ)..t, expSumKernel a b (t - s) * ψ s) =
            ∫ s in (0 : ℝ)..t, ∑ i : Fin m, a i * (Real.exp (-b i * (t - s)) * ψExt s) := by
          refine intervalIntegral.integral_congr fun s hs ↦ ?_
          rw [Set.uIcc_of_le ht.1] at hs
          rw [hψExt_eq s ⟨hs.1, le_trans hs.2 ht.2⟩, expSumKernel_def, Finset.sum_mul]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          ring
        rw [h1, intervalIntegral_finset_sum_real]
        · refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [intervalIntegral.integral_const_mul, hw_eq i t]
        · intro i _
          have hc : Continuous (fun s ↦ a i * (Real.exp (-b i * (t - s)) * ψExt s)) :=
            continuous_const.mul
              ((Real.continuous_exp.comp
                (continuous_const.mul (continuous_const.sub continuous_id'))).mul hψExt_cont)
          exact hc.intervalIntegrable _ _
      rw [hψExt_eq t ht, h_s_eq, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      ring
    rw [intervalIntegral.integral_congr h_inner_eq, intervalIntegral_finset_sum_real]
    · refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [intervalIntegral.integral_const_mul]
    · intro i _
      exact (continuous_const.mul (hψExt_cont.mul (hw_cont i))).intervalIntegrable _ _
  rw [hcongr_outer]
  exact Finset.sum_nonneg fun i _ ↦ mul_nonneg (ha i) (hterm_nonneg i)

end ExponentialKernel

end Papers.arxiv_2606_28883
