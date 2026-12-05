module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Xiao Tang, "Holder regularity of Hartman-Grobman theorem on vector bundle", arXiv:2607.26603,
https://arxiv.org/abs/2607.26603. Original paper copyright (c) 2026 Xiao Tang, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original author is implied.
See README.md. -/

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Papers.arxiv_2607_26603.FiberSpace

import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-!
# Fiberwise Hölder Regularity and Linearization of Hyperbolic Bundle Automorphisms

This module proves Lemma 3.1 (`lm-analog-push`) and Theorem 1 (`thm1`) of `arXiv:2607.26603`
under standard Lean axioms (inside `namespace Papers.arxiv_2607_26603`):

- `IsAdmissibleFiberExponent`: degeneracy-safe fiberwise Hölder exponent condition
  `0 < α < 1`, `τ + δ < (ℓ - δ) ^ α`, and `τ * (L + δ) ^ α < 1 - δ`, together with unconditional
  existence for small `α > 0` (`exists_admissibleFiberExponent`) and automatic deduction of
  `α < 1` from Eq. `(1.6)` on any nontrivial bundle (`lt_one_of_lt_log_min_of_ne_zero`).
- Uniform-equivalence transfer of `IsFiberBounded` and `IsFiberHolder` between continuous bundle
  norms (`IsUniformlyEquivBundleNorms.isFiberBounded`, `IsUniformlyEquivBundleNorms.isFiberHolder`).
- Closedness (`isClosed_setOf_isFiberHolder`) and `pushforwardOp`-invariance
  (`mapsTo_pushforwardOp_fiberHolder`) of the fiberwise `(M, α)`-Hölder subset in
  `BoundedBundleSection F E nrm` above the explicit constant `fiberHolderThreshold`.
- Switched-perturbation inverse conjugacy (`left_inv_pushforwardFixedPoint`,
  `right_inv_pushforwardFixedPoint`), global and fiberwise bundle homeomorphisms
  (`conjugacyBundleHomeo`, `conjugacyFiberHomeo`, `linearizationBundleHomeo`), Lemma 3.1
  (`lemma_3_1_perturbed_conjugacy`, `lemma_3_1_perturbed_conjugacy_admissibleExp`), and Theorem 1
  (`theorem_1_fiber_holder_linearization`, `theorem_1_fiber_holder_linearization_admissibleExp`,
  `IsHyperbolicBundleAuto.exists_fiber_holder_linearization`, and `theorem_1_zero_section`).

## Main declarations

- `IsAdmissibleFiberExponent`, `eventually_isAdmissibleFiberExponent`,
  `exists_admissibleFiberExponent`, `lt_one_of_lt_log_min_of_ne_zero`,
  `isAdmissibleFiberExponent_of_lt_log_min_of_ne_zero`
- `IsUniformlyEquivBundleNorms.isFiberBounded_iff`,
  `IsUniformlyEquivBundleNorms.exists_pos_isFiberHolder`,
  `IsUniformlyEquivBundleNorms.exists_isFiberHolder_iff`
- `isClosed_setOf_isFiberHolder`, `fiberHolderThreshold`, `mapsTo_pushforwardOp_fiberHolder`,
  `exists_isFiberHolder_pushforwardFixedPoint_admissibleExp`,
  `exists_isFiberHolder_pushforwardFixedPoint`
- `compBoundedBundleSection`, `comp_pushforwardFixedPoint_eq_zero`,
  `left_inv_pushforwardFixedPoint`, `right_inv_pushforwardFixedPoint`,
  `conjugacyBundleHomeo`, `conjugacyFiberHomeo`
- `lemma_3_1_perturbed_conjugacy`, `lemma_3_1_perturbed_conjugacy_admissibleExp`,
  `linearizationDisp`, `linearizationInvDisp`, `linearizationBundleHomeo`,
  `theorem_1_fiber_holder_linearization`, `theorem_1_fiber_holder_linearization_admissibleExp`,
  `theorem_1_zero_section`, `IsHyperbolicBundleAuto.exists_fiber_holder_linearization`

## Source correspondence

- Section 1, Theorem 1 (`arXiv:2607.26603`, lines 227–238) and Eq. `(1.6)`:
  `theorem_1_fiber_holder_linearization`,
  `IsHyperbolicBundleAuto.exists_fiber_holder_linearization`.
- Section 3, Lemma 3.1 (`arXiv:2607.26603`, lines 438–628):
  `isClosed_setOf_isFiberHolder`, `mapsTo_pushforwardOp_fiberHolder`,
  `left_inv_pushforwardFixedPoint`, `right_inv_pushforwardFixedPoint`,
  `lemma_3_1_perturbed_conjugacy`.

## Formalization Notes

- As documented in `README.md#formalization-notes` and `ErrataFiber.lean`, when the stable or
  unstable subbundle is trivial (`P = 0` or `P = id`), one of the logarithm ratios in Eq. `(1.6)`
  can be nonpositive even though the algebraic contraction denominators in lines 589–591 hold for
  all `α ∈ (0, 1)`. Here we prove all results both for the literal Eq. `(1.6)` bound (automatically
  deducing `α < 1` whenever the bundle has a nonzero fiber vector) and for the degeneracy-safe
  predicate `IsAdmissibleFiberExponent`.
-/

public section

open Bundle Filter Function Metric Set Topology
open scoped NNReal Topology

namespace Papers.arxiv_2607_26603

section AdmissibleExponents

/-- Degeneracy-safe fiberwise Hölder exponent condition ensuring `0 < α < 1` together with
positivity of all contraction denominators for the fiberwise Hölder invariance argument. -/
def IsAdmissibleFiberExponent (τ ℓ L δ α : ℝ) : Prop :=
  0 < α ∧ α < 1 ∧ τ + δ < (ℓ - δ) ^ α ∧ τ * (L + δ) ^ α < 1 - δ

lemma isAdmissibleFiberExponent_def (τ ℓ L δ α : ℝ) :
    IsAdmissibleFiberExponent τ ℓ L δ α =
      (0 < α ∧ α < 1 ∧ τ + δ < (ℓ - δ) ^ α ∧ τ * (L + δ) ^ α < 1 - δ) := by rfl

@[simp, grind =]
lemma isAdmissibleFiberExponent_iff {τ ℓ L δ α : ℝ} :
    IsAdmissibleFiberExponent τ ℓ L δ α ↔
      0 < α ∧ α < 1 ∧ τ + δ < (ℓ - δ) ^ α ∧ τ * (L + δ) ^ α < 1 - δ := Iff.rfl

/-- All sufficiently small positive exponents `α > 0` satisfy `IsAdmissibleFiberExponent`. -/
theorem eventually_isAdmissibleFiberExponent {τ ℓ L δ : ℝ}
    (hℓ0 : 0 < ℓ) (hℓL : ℓ ≤ L) (hδ0 : 0 ≤ δ) (hδ : δ < min (1 - τ) ℓ) :
    ∀ᶠ α : ℝ in 𝓝[>] 0, IsAdmissibleFiberExponent τ ℓ L δ α := by
  have hδ1 : δ < 1 - τ := (lt_min_iff.mp hδ).1
  have hℓδ_pos : 0 < ℓ - δ := sub_pos.mpr (lt_min_iff.mp hδ).2
  have hLδ_pos : 0 < L + δ := by linarith
  have hc1 : ContinuousAt (fun α : ℝ ↦ (ℓ - δ) ^ α) 0 :=
    Real.continuousAt_const_rpow hℓδ_pos.ne'
  have hc2 : ContinuousAt (fun α : ℝ ↦ τ * (L + δ) ^ α) 0 :=
    continuousAt_const.mul (Real.continuousAt_const_rpow hLδ_pos.ne')
  have hev1 : ∀ᶠ α : ℝ in 𝓝 0, τ + δ < (ℓ - δ) ^ α :=
    hc1.eventually (lt_mem_nhds (show τ + δ < (ℓ - δ) ^ (0 : ℝ) by rw [Real.rpow_zero]; linarith))
  have hev2 : ∀ᶠ α : ℝ in 𝓝 0, τ * (L + δ) ^ α < 1 - δ :=
    hc2.eventually (gt_mem_nhds (show τ * (L + δ) ^ (0 : ℝ) < 1 - δ by
      rw [Real.rpow_zero, mul_one]; linarith))
  filter_upwards [self_mem_nhdsWithin,
    nhdsWithin_le_nhds ((eventually_lt_nhds zero_lt_one).and (hev1.and hev2))] with
    α hα0 ⟨hα1, h1, h2⟩
  exact isAdmissibleFiberExponent_iff.mpr ⟨hα0, hα1, h1, h2⟩

/-- Unconditional existence of an admissible fiberwise Hölder exponent `α` whenever
`0 < ℓ ≤ L` and `0 ≤ δ < min (1 - τ) ℓ`. -/
theorem exists_admissibleFiberExponent {τ ℓ L δ : ℝ}
    (hℓ0 : 0 < ℓ) (hℓL : ℓ ≤ L) (hδ0 : 0 ≤ δ) (hδ : δ < min (1 - τ) ℓ) :
    ∃ α : ℝ, IsAdmissibleFiberExponent τ ℓ L δ α :=
  (eventually_isAdmissibleFiberExponent hℓ0 hℓL hδ0 hδ).exists

/-- Logarithm-ratio upper bounds imply the power-law inequalities `τ + δ < (ℓ - δ) ^ α` and
`τ * (L + δ) ^ α < 1 - δ`. -/
theorem rpow_bounds_of_lt_log_min {τ ℓ L δ α : ℝ} (hτ0 : 0 < τ)
    (hℓ0 : 0 < ℓ) (hℓL : ℓ ≤ L) (hδ0 : 0 ≤ δ) (hδ : δ < min (1 - τ) ℓ) (hα0 : 0 < α)
    (hα : α < min (Real.log (τ + δ) / Real.log (ℓ - δ))
      (Real.log ((1 - δ) / τ) / Real.log (L + δ))) :
    τ + δ < (ℓ - δ) ^ α ∧ τ * (L + δ) ^ α < 1 - δ := by
  have hδ1 : δ < 1 - τ := (lt_min_iff.mp hδ).1
  have hδℓ : δ < ℓ := (lt_min_iff.mp hδ).2
  have hτδ_pos : 0 < τ + δ := by linarith
  have hℓδ_pos : 0 < ℓ - δ := sub_pos.mpr hδℓ
  have hLδ_pos : 0 < L + δ := by linarith
  have hα_left : α < Real.log (τ + δ) / Real.log (ℓ - δ) := (lt_min_iff.mp hα).1
  have hα_right : α < Real.log ((1 - δ) / τ) / Real.log (L + δ) := (lt_min_iff.mp hα).2
  constructor
  · have hlog_num_neg : Real.log (τ + δ) < 0 := Real.log_neg hτδ_pos (by linarith)
    have hlog_den_neg : Real.log (ℓ - δ) < 0 := by
      rcases div_pos_iff.mp (hα0.trans hα_left) with ⟨h1, _⟩ | ⟨_, h2⟩
      · linarith
      · exact h2
    have hmul : Real.log (τ + δ) < α * Real.log (ℓ - δ) :=
      (lt_div_iff_of_neg hlog_den_neg).mp hα_left
    rw [← Real.exp_log hτδ_pos, Real.rpow_def_of_pos hℓδ_pos, mul_comm]
    exact Real.exp_lt_exp.mpr hmul
  · have h1δ_pos : 0 < 1 - δ := by linarith
    have hlog_num_pos : 0 < Real.log ((1 - δ) / τ) :=
      Real.log_pos ((one_lt_div hτ0).mpr (by linarith))
    have hlog_den_pos : 0 < Real.log (L + δ) :=
      (div_pos_iff_of_pos_left hlog_num_pos).mp (hα0.trans hα_right)
    have hmul : α * Real.log (L + δ) < Real.log ((1 - δ) / τ) :=
      (lt_div_iff₀ hlog_den_pos).mp hα_right
    have hrpow : (L + δ) ^ α < (1 - δ) / τ := by
      rw [← Real.exp_log (div_pos h1δ_pos hτ0), Real.rpow_def_of_pos hLδ_pos, mul_comm]
      exact Real.exp_lt_exp.mpr hmul
    exact (lt_div_iff₀' hτ0).mp hrpow

/-- Any exponent `α ∈ (0, 1)` below the two logarithm ratios satisfies
`IsAdmissibleFiberExponent`. -/
theorem isAdmissibleFiberExponent_of_lt_one_of_lt_log_min {τ ℓ L δ α : ℝ} (hτ0 : 0 < τ)
    (hℓ0 : 0 < ℓ) (hℓL : ℓ ≤ L) (hδ0 : 0 ≤ δ) (hδ : δ < min (1 - τ) ℓ)
    (hα0 : 0 < α) (hα1 : α < 1)
    (hα : α < min (Real.log (τ + δ) / Real.log (ℓ - δ))
      (Real.log ((1 - δ) / τ) / Real.log (L + δ))) :
    IsAdmissibleFiberExponent τ ℓ L δ α := by
  have hb := rpow_bounds_of_lt_log_min hτ0 hℓ0 hℓL hδ0 hδ hα0 hα
  exact isAdmissibleFiberExponent_iff.mpr ⟨hα0, hα1, hb.1, hb.2⟩

/-- On any vector bundle admitting at least one nonzero fiber vector, the logarithm-ratio bound
automatically implies `α < 1`. -/
theorem lt_one_of_lt_log_min_of_ne_zero {X : Type*} {E : X → Type*} [TopologicalSpace X]
    [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)] [∀ x, TopologicalSpace (E x)]
    {f : X ≃ₜ X} {A : ∀ x : X, E x ≃L[ℝ] E (f x)} {P : ∀ x : X, E x →L[ℝ] E x}
    {nrm : ∀ x : X, E x → ℝ} {τ ℓ L δ α : ℝ}
    (hnrm : IsBundleNorm nrm) (hP_idem : ∀ x : X, IsIdempotentElem (P x))
    (hadapt : IsAdaptedBundleNorm f A P nrm τ) (hbounds : HasTwoSidedBundleBounds f A nrm ℓ L)
    (hδ0 : 0 ≤ δ) (hδ : δ < min (1 - τ) ℓ) (hne : ∃ (x : X) (v : E x), v ≠ 0)
    (hα : α < min (Real.log (τ + δ) / Real.log (ℓ - δ))
      (Real.log ((1 - δ) / τ) / Real.log (L + δ))) :
    α < 1 := by
  rcases hne with ⟨x, v, hv⟩
  rcases isAdaptedBundleNorm_iff.mp hadapt with ⟨hτ0, _, hadapt_s, hadapt_u⟩
  rcases hasTwoSidedBundleBounds_iff.mp hbounds with ⟨hℓ0, hℓL, hbd⟩
  have hδ1 : δ < 1 - τ := (lt_min_iff.mp hδ).1
  have hδℓ : δ < ℓ := (lt_min_iff.mp hδ).2
  by_cases hPv : P x v = 0
  · have hw_ne : v - P x v ≠ 0 := by rw [hPv, sub_zero]; exact hv
    let w := v - P x v
    have hw_pos : 0 < nrm x w := hnrm.pos_of_ne_zero hw_ne
    have hw_ker : w ∈ LinearMap.ker (P x : E x →ₗ[ℝ] E x) := by
      have hPP : P x (P x v) = P x v := DFunLike.congr_fun (hP_idem x).eq v
      rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe, map_sub, hPP, sub_self]
    have hinv_le : nrm (f.symm x) (bundleInvStep f A x w) ≤ τ * nrm x w := hadapt_u x w hw_ker
    have hupper := (hbd (f.symm x) (bundleInvStep f A x w)).2
    rw [A_apply_bundleInvStep, bundleNorm_bundleFiberTransport nrm] at hupper
    have hL_pos : 0 < L := hℓ0.trans_le hℓL
    have h1_le_Lτ : 1 ≤ L * τ := by
      have hmul : 1 * nrm x w ≤ (L * τ) * nrm x w := by
        calc
          1 * nrm x w = nrm x w := one_mul _
          _ ≤ L * nrm (f.symm x) (bundleInvStep f A x w) := hupper
          _ ≤ L * (τ * nrm x w) := mul_le_mul_of_nonneg_left hinv_le hL_pos.le
          _ = (L * τ) * nrm x w := (mul_assoc _ _ _).symm
      exact le_of_mul_le_mul_right hmul hw_pos
    have hquot_le : (1 - δ) / τ ≤ L + δ := by rw [div_le_iff₀ hτ0]; nlinarith
    have hquot_gt1 : 1 < (1 - δ) / τ := (one_lt_div hτ0).mpr (by linarith)
    have hlog_pos : 0 < Real.log (L + δ) := Real.log_pos (hquot_gt1.trans_le hquot_le)
    have hlog_le : Real.log ((1 - δ) / τ) ≤ Real.log (L + δ) :=
      Real.log_le_log (zero_lt_one.trans hquot_gt1) hquot_le
    exact (lt_min_iff.mp hα).2.trans_le ((div_le_one hlog_pos).mpr hlog_le)
  · let u := P x v
    have hu_pos : 0 < nrm x u := hnrm.pos_of_ne_zero hPv
    have hℓ_le_τ : ℓ ≤ τ :=
      le_of_mul_le_mul_right ((hbd x u).1.trans (hadapt_s x u ⟨v, rfl⟩)) hu_pos
    have hℓδ_pos : 0 < ℓ - δ := sub_pos.mpr hδℓ
    have hℓδ_le : ℓ - δ ≤ τ + δ := by linarith
    have hlog_le : Real.log (ℓ - δ) ≤ Real.log (τ + δ) := Real.log_le_log hℓδ_pos hℓδ_le
    have hlog_neg : Real.log (ℓ - δ) < 0 := Real.log_neg hℓδ_pos (by linarith)
    exact (lt_min_iff.mp hα).1.trans_le ((div_le_iff_of_neg hlog_neg).mpr (by linarith))

/-- On any nontrivial bundle (`∃ x v, v ≠ 0`), the logarithm-ratio bound implies
`IsAdmissibleFiberExponent τ ℓ L δ α`. -/
theorem isAdmissibleFiberExponent_of_lt_log_min_of_ne_zero {X : Type*} {E : X → Type*}
    [TopologicalSpace X] [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)]
    [∀ x, TopologicalSpace (E x)] {f : X ≃ₜ X} {A : ∀ x : X, E x ≃L[ℝ] E (f x)}
    {P : ∀ x : X, E x →L[ℝ] E x} {nrm : ∀ x : X, E x → ℝ} {τ ℓ L δ α : ℝ}
    (hnrm : IsBundleNorm nrm) (hP_idem : ∀ x : X, IsIdempotentElem (P x))
    (hadapt : IsAdaptedBundleNorm f A P nrm τ) (hbounds : HasTwoSidedBundleBounds f A nrm ℓ L)
    (hδ0 : 0 ≤ δ) (hδ : δ < min (1 - τ) ℓ) (hne : ∃ (x : X) (v : E x), v ≠ 0)
    (hα0 : 0 < α)
    (hα : α < min (Real.log (τ + δ) / Real.log (ℓ - δ))
      (Real.log ((1 - δ) / τ) / Real.log (L + δ))) :
    IsAdmissibleFiberExponent τ ℓ L δ α :=
  isAdmissibleFiberExponent_of_lt_one_of_lt_log_min (isAdaptedBundleNorm_iff.mp hadapt).1
    (hasTwoSidedBundleBounds_iff.mp hbounds).1 (hasTwoSidedBundleBounds_iff.mp hbounds).2.1
    hδ0 hδ hα0 (lt_one_of_lt_log_min_of_ne_zero hnrm hP_idem hadapt hbounds hδ0 hδ hne hα) hα

end AdmissibleExponents

section UniformEquivTransfer

variable {X : Type*} {E : X → Type*}

/-- Uniformly equivalent bundle norms induce the same notion of uniform fiberwise boundedness. -/
theorem IsUniformlyEquivBundleNorms.isFiberBounded {nrm₁ nrm₂ : ∀ x : X, E x → ℝ}
    (hequiv : IsUniformlyEquivBundleNorms E nrm₁ nrm₂) {h : ∀ x : X, E x → E x}
    (hbd : IsFiberBounded E nrm₁ h) :
    IsFiberBounded E nrm₂ h := by
  rcases isUniformlyEquivBundleNorms_iff.mp hequiv with ⟨_, r₂, _, hr₂, hle⟩
  rcases isFiberBounded_iff.mp hbd with ⟨B, hB⟩
  exact isFiberBounded_iff.mpr ⟨r₂ * B, fun x v ↦
    (hle x (h x v)).2.trans (mul_le_mul_of_nonneg_left (hB x v) hr₂.le)⟩

/-- Equivalence of `IsFiberBounded` across uniformly equivalent bundle norms. -/
theorem IsUniformlyEquivBundleNorms.isFiberBounded_iff {nrm₁ nrm₂ : ∀ x : X, E x → ℝ}
    (hequiv : IsUniformlyEquivBundleNorms E nrm₁ nrm₂) {h : ∀ x : X, E x → E x} :
    IsFiberBounded E nrm₁ h ↔ IsFiberBounded E nrm₂ h :=
  ⟨hequiv.isFiberBounded, hequiv.symm.isFiberBounded⟩

private lemma isFiberHolder_of_equiv_bounds [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)]
    {nrm₁ nrm₂ : ∀ x : X, E x → ℝ} (hnrm₁ : IsBundleNorm nrm₁) (hnrm₂ : IsBundleNorm nrm₂)
    {r₁ r₂ : ℝ} (hr₁ : 0 < r₁) (hr₂ : 0 < r₂)
    (hle : ∀ (x : X) (v : E x), r₁ * nrm₁ x v ≤ nrm₂ x v ∧ nrm₂ x v ≤ r₂ * nrm₁ x v)
    {M α : ℝ} {h : ∀ x : X, E x → E x} (hhold : IsFiberHolder E nrm₁ M α h) :
    IsFiberHolder E nrm₂ (r₂ * M * r₁⁻¹ ^ α) α h := by
  rcases isFiberHolder_iff.mp hhold with ⟨hM0, hα0, hh⟩
  have hr₁_inv_pos : 0 < r₁⁻¹ := inv_pos.mpr hr₁
  refine isFiberHolder_iff.mpr ⟨by positivity, hα0, fun x v₁ v₂ ↦ ?_⟩
  have hd₁_le : nrm₁ x (v₁ - v₂) ≤ r₁⁻¹ * nrm₂ x (v₁ - v₂) :=
    (le_inv_mul_iff₀ hr₁).mpr (hle x (v₁ - v₂)).1
  have hrpow_le : nrm₁ x (v₁ - v₂) ^ α ≤ r₁⁻¹ ^ α * nrm₂ x (v₁ - v₂) ^ α :=
    (Real.rpow_le_rpow (hnrm₁.nonneg x _) hd₁_le hα0.le).trans_eq
      (Real.mul_rpow hr₁_inv_pos.le (hnrm₂.nonneg x _))
  calc
    nrm₂ x (h x v₁ - h x v₂) ≤ r₂ * nrm₁ x (h x v₁ - h x v₂) := (hle x _).2
    _ ≤ r₂ * (M * nrm₁ x (v₁ - v₂) ^ α) := mul_le_mul_of_nonneg_left (hh x v₁ v₂) hr₂.le
    _ ≤ r₂ * (M * (r₁⁻¹ ^ α * nrm₂ x (v₁ - v₂) ^ α)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hrpow_le hM0) hr₂.le
    _ = (r₂ * M * r₁⁻¹ ^ α) * nrm₂ x (v₁ - v₂) ^ α := by ring

/-- Transfer of `IsFiberHolder` with an explicit scaled constant across uniformly equivalent
bundle norms. -/
theorem IsUniformlyEquivBundleNorms.isFiberHolder [∀ x, AddCommGroup (E x)]
    [∀ x, Module ℝ (E x)] {nrm₁ nrm₂ : ∀ x : X, E x → ℝ} (hnrm₁ : IsBundleNorm nrm₁)
    (hnrm₂ : IsBundleNorm nrm₂) (hequiv : IsUniformlyEquivBundleNorms E nrm₁ nrm₂)
    {M α : ℝ} {h : ∀ x : X, E x → E x} (hhold : IsFiberHolder E nrm₁ M α h) :
    ∃ r₁ r₂ : ℝ, 0 < r₁ ∧ 0 < r₂ ∧
      IsFiberHolder E nrm₂ (r₂ * M * r₁⁻¹ ^ α) α h := by
  rcases isUniformlyEquivBundleNorms_iff.mp hequiv with ⟨r₁, r₂, hr₁, hr₂, hle⟩
  exact ⟨r₁, r₂, hr₁, hr₂, isFiberHolder_of_equiv_bounds hnrm₁ hnrm₂ hr₁ hr₂ hle hhold⟩

/-- Positive-constant simultaneous transfer of `IsFiberHolder` across uniformly equivalent
bundle norms. -/
theorem IsUniformlyEquivBundleNorms.exists_pos_isFiberHolder [∀ x, AddCommGroup (E x)]
    [∀ x, Module ℝ (E x)] {nrm₁ nrm₂ : ∀ x : X, E x → ℝ} (hnrm₁ : IsBundleNorm nrm₁)
    (hnrm₂ : IsBundleNorm nrm₂) (hequiv : IsUniformlyEquivBundleNorms E nrm₁ nrm₂)
    {M α : ℝ} {h₁ h₂ : ∀ x : X, E x → E x} (hM : 0 < M)
    (hh₁ : IsFiberHolder E nrm₁ M α h₁) (hh₂ : IsFiberHolder E nrm₁ M α h₂) :
    ∃ M' > 0, IsFiberHolder E nrm₂ M' α h₁ ∧ IsFiberHolder E nrm₂ M' α h₂ := by
  rcases isUniformlyEquivBundleNorms_iff.mp hequiv with ⟨r₁, r₂, hr₁, hr₂, hle⟩
  exact ⟨r₂ * M * r₁⁻¹ ^ α, mul_pos (mul_pos hr₂ hM) (Real.rpow_pos_of_pos (inv_pos.mpr hr₁) α),
    isFiberHolder_of_equiv_bounds hnrm₁ hnrm₂ hr₁ hr₂ hle hh₁,
    isFiberHolder_of_equiv_bounds hnrm₁ hnrm₂ hr₁ hr₂ hle hh₂⟩

/-- Equivalence of existential `α`-Hölder regularity across uniformly equivalent bundle norms. -/
theorem IsUniformlyEquivBundleNorms.exists_isFiberHolder_iff [∀ x, AddCommGroup (E x)]
    [∀ x, Module ℝ (E x)] {nrm₁ nrm₂ : ∀ x : X, E x → ℝ} (hnrm₁ : IsBundleNorm nrm₁)
    (hnrm₂ : IsBundleNorm nrm₂) (hequiv : IsUniformlyEquivBundleNorms E nrm₁ nrm₂)
    {α : ℝ} {h : ∀ x : X, E x → E x} :
    (∃ M : ℝ, IsFiberHolder E nrm₁ M α h) ↔ (∃ M : ℝ, IsFiberHolder E nrm₂ M α h) := by
  constructor
  · rintro ⟨M, hM⟩
    obtain ⟨r₁, r₂, _, _, h2⟩ := hequiv.isFiberHolder hnrm₁ hnrm₂ hM
    exact ⟨r₂ * M * r₁⁻¹ ^ α, h2⟩
  · rintro ⟨M, hM⟩
    obtain ⟨r₁, r₂, _, _, h1⟩ := hequiv.symm.isFiberHolder hnrm₂ hnrm₁ hM
    exact ⟨r₂ * M * r₁⁻¹ ^ α, h1⟩

end UniformEquivTransfer

section FiberHolderClosedAndInvariant

/-- The subset of fiberwise `(M, α)`-Hölder sections is closed in `BoundedBundleSection F E nrm`. -/
theorem isClosed_setOf_isFiberHolder {X F : Type*} {E : X → Type*}
    [TopologicalSpace X] [NormedAddCommGroup F] [NormedSpace ℝ F]
    [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)] [∀ x, TopologicalSpace (E x)]
    [TopologicalSpace (TotalSpace F E)] [FiberBundle F E] [VectorBundle ℝ F E]
    {nrm : ∀ x : X, E x → ℝ} [Fact (IsContinuousBundleNorm F E nrm)] (M α : ℝ) :
    IsClosed {σ : BoundedBundleSection F E nrm | IsFiberHolder E nrm M α σ.val} := by
  have hnrm : IsBundleNorm nrm :=
    (isContinuousBundleNorm_iff.mp (Fact.out : IsContinuousBundleNorm F E nrm)).1
  by_cases hMα : 0 ≤ M ∧ 0 < α
  · have hEq : {σ : BoundedBundleSection F E nrm | IsFiberHolder E nrm M α σ.val} =
        ⋂ (x : X) (v₁ : E x) (v₂ : E x),
          {σ : BoundedBundleSection F E nrm |
            nrm x (σ.val x v₁ - σ.val x v₂) ≤ M * nrm x (v₁ - v₂) ^ α} := by
      ext σ
      simp only [Set.mem_ofPred_eq, Set.mem_iInter, isFiberHolder_iff]
      exact ⟨fun h x v₁ v₂ ↦ h.2.2 x v₁ v₂, fun h ↦ ⟨hMα.1, hMα.2, h⟩⟩
    rw [hEq]
    refine isClosed_iInter fun x ↦ isClosed_iInter fun v₁ ↦ isClosed_iInter fun v₂ ↦ ?_
    have hlip : LipschitzWith 2
        (fun σ : BoundedBundleSection F E nrm ↦ nrm x (σ.val x v₁ - σ.val x v₂)) :=
      LipschitzWith.of_dist_le_mul fun σ₁ σ₂ ↦ by
        rw [NNReal.coe_ofNat, Real.dist_eq]
        calc
          |nrm x (σ₁.val x v₁ - σ₁.val x v₂) - nrm x (σ₂.val x v₁ - σ₂.val x v₂)|
            ≤ nrm x ((σ₁.val x v₁ - σ₁.val x v₂) - (σ₂.val x v₁ - σ₂.val x v₂)) :=
              hnrm.abs_sub_le x _ _
          _ = nrm x ((σ₁.val x v₁ - σ₂.val x v₁) - (σ₁.val x v₂ - σ₂.val x v₂)) := by
              congr 1; abel
          _ ≤ nrm x (σ₁.val x v₁ - σ₂.val x v₁) + nrm x (σ₁.val x v₂ - σ₂.val x v₂) :=
              hnrm.sub_le x _ _
          _ ≤ dist σ₁ σ₂ + dist σ₁ σ₂ :=
              add_le_add (BoundedBundleSection.apply_sub_le_dist σ₁ σ₂ x v₁)
                (BoundedBundleSection.apply_sub_le_dist σ₁ σ₂ x v₂)
          _ = 2 * dist σ₁ σ₂ := (two_mul _).symm
    exact isClosed_le hlip.continuous continuous_const
  · have hEmpty : {σ : BoundedBundleSection F E nrm | IsFiberHolder E nrm M α σ.val} = ∅ :=
      Set.eq_empty_iff_forall_notMem.mpr fun σ hσ ↦
        hMα ⟨(isFiberHolder_iff.mp hσ).1, (isFiberHolder_iff.mp hσ).2.1⟩
    rw [hEmpty]
    exact isClosed_empty

/-- Explicit Hölder constant threshold above which the pushforward operator preserves fiberwise
`(M, α)`-Hölder continuity. -/
noncomputable def fiberHolderThreshold {X : Type*} (F : Type*) (E : X → Type*) (f : X → X)
    (nrm : ∀ x : X, E x → ℝ) (τ ℓ L δ α : ℝ) (φ ψ : ∀ x : X, E x → E (f x)) : ℝ :=
  let Bsum := bundlePerturbationBound F E f nrm φ + bundlePerturbationBound F E f nrm ψ
  max (max (2 * Bsum / (1 - τ / (ℓ - δ) ^ α)) (2 * τ * Bsum / (1 - τ * (L + δ) ^ α)))
    (max (2 * δ / ((ℓ - δ) * (1 - (τ + δ) / (ℓ - δ) ^ α)))
      ((τ + 1) * δ / (1 - τ * (L + δ) ^ α - δ)))

lemma fiberHolderThreshold_def {X : Type*} (F : Type*) (E : X → Type*) (f : X → X)
    (nrm : ∀ x : X, E x → ℝ) (τ ℓ L δ α : ℝ) (φ ψ : ∀ x : X, E x → E (f x)) :
    fiberHolderThreshold F E f nrm τ ℓ L δ α φ ψ =
      max (max (2 * (bundlePerturbationBound F E f nrm φ + bundlePerturbationBound F E f nrm ψ) /
            (1 - τ / (ℓ - δ) ^ α))
          (2 * τ * (bundlePerturbationBound F E f nrm φ + bundlePerturbationBound F E f nrm ψ) /
            (1 - τ * (L + δ) ^ α)))
        (max (2 * δ / ((ℓ - δ) * (1 - (τ + δ) / (ℓ - δ) ^ α)))
          ((τ + 1) * δ / (1 - τ * (L + δ) ^ α - δ))) := by rfl

lemma fiberHolderThreshold_symm {X : Type*} (F : Type*) (E : X → Type*) (f : X → X)
    (nrm : ∀ x : X, E x → ℝ) (τ ℓ L δ α : ℝ) (φ ψ : ∀ x : X, E x → E (f x)) :
    fiberHolderThreshold F E f nrm τ ℓ L δ α ψ φ =
      fiberHolderThreshold F E f nrm τ ℓ L δ α φ ψ := by
  rw [fiberHolderThreshold_def, fiberHolderThreshold_def,
    add_comm (bundlePerturbationBound F E f nrm ψ)]

lemma fiberHolderThreshold_nonneg {X F : Type*} {E : X → Type*} [∀ x, AddCommGroup (E x)]
    [∀ x, Module ℝ (E x)] [∀ x, TopologicalSpace (E x)] [TopologicalSpace (TotalSpace F E)]
    {f : X → X} {A : ∀ x : X, E x ≃L[ℝ] E (f x)} {nrm : ∀ x : X, E x → ℝ}
    {τ ℓ L δ α : ℝ} {φ ψ : ∀ x : X, E x → E (f x)}
    (hnrm : IsBundleNorm nrm) (hφ : IsAdmissiblePerturbation F E f A nrm τ ℓ δ φ)
    (hψ : IsAdmissiblePerturbation F E f A nrm τ ℓ δ ψ)
    (hα : IsAdmissibleFiberExponent τ ℓ L δ α) :
    0 ≤ fiberHolderThreshold F E f nrm τ ℓ L δ α φ ψ := by
  rcases isAdmissibleFiberExponent_iff.mp hα with ⟨_, _, h1, _⟩
  have hrpow_pos : 0 < (ℓ - δ) ^ α := Real.rpow_pos_of_pos (sub_pos.mpr hφ.lt_lower) α
  have hden1 : 0 < 1 - τ / (ℓ - δ) ^ α :=
    sub_pos.mpr ((div_lt_one hrpow_pos).mpr (by linarith [hφ.nonneg]))
  have hBφ : 0 ≤ bundlePerturbationBound F E f nrm φ :=
    bundlePerturbationBound_nonneg hnrm hφ.bounded
  have hBψ : 0 ≤ bundlePerturbationBound F E f nrm ψ :=
    bundlePerturbationBound_nonneg hnrm hψ.bounded
  rw [fiberHolderThreshold_def]
  exact (div_nonneg (by linarith) hden1.le).trans ((le_max_left _ _).trans (le_max_left _ _))

private lemma holder_const_bound_stable_large {τ ℓ L δ α Bsum M : ℝ}
    (hδ0 : 0 ≤ δ) (hδℓ : δ < ℓ) (hα : IsAdmissibleFiberExponent τ ℓ L δ α)
    (hM : 2 * Bsum / (1 - τ / (ℓ - δ) ^ α) ≤ M) :
    τ * M / (ℓ - δ) ^ α + 2 * Bsum ≤ M := by
  rcases isAdmissibleFiberExponent_iff.mp hα with ⟨_, _, h1, _⟩
  have hrpow_pos : 0 < (ℓ - δ) ^ α := Real.rpow_pos_of_pos (sub_pos.mpr hδℓ) α
  have hden : 0 < 1 - τ / (ℓ - δ) ^ α :=
    sub_pos.mpr ((div_lt_one hrpow_pos).mpr (by linarith))
  have hmul : 2 * Bsum ≤ M * (1 - τ / (ℓ - δ) ^ α) := (div_le_iff₀ hden).mp hM
  have heq : M * (1 - τ / (ℓ - δ) ^ α) = M - τ * M / (ℓ - δ) ^ α := by ring
  linarith

private lemma holder_const_bound_unstable_large {τ ℓ L δ α Bsum M : ℝ}
    (hδ0 : 0 ≤ δ) (hα : IsAdmissibleFiberExponent τ ℓ L δ α)
    (hM : 2 * τ * Bsum / (1 - τ * (L + δ) ^ α) ≤ M) :
    2 * τ * Bsum + τ * M * (L + δ) ^ α ≤ M := by
  rcases isAdmissibleFiberExponent_iff.mp hα with ⟨_, _, _, h2⟩
  have hden : 0 < 1 - τ * (L + δ) ^ α := by linarith
  have hmul : 2 * τ * Bsum ≤ M * (1 - τ * (L + δ) ^ α) := (div_le_iff₀ hden).mp hM
  have heq : M * (1 - τ * (L + δ) ^ α) = M - τ * M * (L + δ) ^ α := by ring
  linarith

private lemma holder_const_bound_stable_small {τ ℓ L δ α M : ℝ}
    (hδℓ : δ < ℓ) (hα : IsAdmissibleFiberExponent τ ℓ L δ α)
    (hM : 2 * δ / ((ℓ - δ) * (1 - (τ + δ) / (ℓ - δ) ^ α)) ≤ M) :
    τ * M / (ℓ - δ) ^ α + 2 * δ / (ℓ - δ) + δ * M / (ℓ - δ) ^ α ≤ M := by
  rcases isAdmissibleFiberExponent_iff.mp hα with ⟨_, _, h1, _⟩
  have hrpow_pos : 0 < (ℓ - δ) ^ α := Real.rpow_pos_of_pos (sub_pos.mpr hδℓ) α
  have hden1 : 0 < 1 - (τ + δ) / (ℓ - δ) ^ α :=
    sub_pos.mpr ((div_lt_one hrpow_pos).mpr h1)
  have hrew : 2 * δ / ((ℓ - δ) * (1 - (τ + δ) / (ℓ - δ) ^ α)) =
      (2 * δ / (ℓ - δ)) / (1 - (τ + δ) / (ℓ - δ) ^ α) := by rw [div_div]
  rw [hrew] at hM
  have hmul : 2 * δ / (ℓ - δ) ≤ M * (1 - (τ + δ) / (ℓ - δ) ^ α) := (div_le_iff₀ hden1).mp hM
  have heq : M * (1 - (τ + δ) / (ℓ - δ) ^ α) =
      M - τ * M / (ℓ - δ) ^ α - δ * M / (ℓ - δ) ^ α := by ring
  linarith

private lemma holder_const_bound_unstable_small {τ ℓ L δ α M : ℝ}
    (hα : IsAdmissibleFiberExponent τ ℓ L δ α)
    (hM : (τ + 1) * δ / (1 - τ * (L + δ) ^ α - δ) ≤ M) :
    τ * δ + τ * M * (L + δ) ^ α + δ + δ * M ≤ M := by
  rcases isAdmissibleFiberExponent_iff.mp hα with ⟨_, _, _, h2⟩
  have hden : 0 < 1 - τ * (L + δ) ^ α - δ := by linarith
  have hmul : (τ + 1) * δ ≤ M * (1 - τ * (L + δ) ^ α - δ) := (div_le_iff₀ hden).mp hM
  have heq : M * (1 - τ * (L + δ) ^ α - δ) = M - τ * M * (L + δ) ^ α - δ * M := by ring
  have hnum : (τ + 1) * δ = τ * δ + δ := by ring
  linarith

/-- Pointwise preservation of `IsFiberHolder E nrm M α` under `pushforwardVal` for any
`M ≥ fiberHolderThreshold`. -/
theorem isFiberHolder_pushforwardVal {X F : Type*} {E : X → Type*} [TopologicalSpace X]
    [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)] [∀ x, TopologicalSpace (E x)]
    [TopologicalSpace (TotalSpace F E)] {f : X ≃ₜ X} {A : ∀ x : X, E x ≃L[ℝ] E (f x)}
    {P : ∀ x : X, E x →L[ℝ] E x} {nrm : ∀ x : X, E x → ℝ} {τ ℓ L δ M α : ℝ}
    {φ ψ : ∀ x : X, E x → E (f x)} {σ : ∀ x : X, E x → E x}
    (hnrm : IsBundleNorm nrm) (hP_idem : ∀ x : X, IsIdempotentElem (P x))
    (hcomm : ∀ x : X, (A x).toContinuousLinearMap.comp (P x) =
      (P (f x)).comp (A x).toContinuousLinearMap)
    (hadapt : IsAdaptedBundleNorm f A P nrm τ) (hmax : IsMaxSplittingNorm P nrm)
    (hbounds : HasTwoSidedBundleBounds f A nrm ℓ L)
    (hφ : IsAdmissiblePerturbation F E f A nrm τ ℓ δ φ)
    (hψ : IsAdmissiblePerturbation F E f A nrm τ ℓ δ ψ)
    (hα : IsAdmissibleFiberExponent τ ℓ L δ α)
    (hM : fiberHolderThreshold F E f nrm τ ℓ L δ α φ ψ ≤ M)
    (hσ : IsFiberHolder E nrm M α σ) :
    IsFiberHolder E nrm M α (pushforwardVal P ψ hφ σ) := by
  rcases isFiberHolder_iff.mp hσ with ⟨hM0, hα0, hσ_hold⟩
  rcases isAdmissibleFiberExponent_iff.mp hα with ⟨_, hα1, _, _⟩
  rcases isAdaptedBundleNorm_iff.mp hadapt with ⟨hτ0, hτ1, hadapt_s, _⟩
  rcases hasTwoSidedBundleBounds_iff.mp hbounds with ⟨hℓ0, hℓL, hbd⟩
  have hδ0 : 0 ≤ δ := hφ.nonneg
  have hδℓ : δ < ℓ := hφ.lt_lower
  have hℓδ_pos : 0 < ℓ - δ := sub_pos.mpr hδℓ
  have hLδ_pos : 0 < L + δ := by linarith
  let B_φ := bundlePerturbationBound F E f nrm φ
  let B_ψ := bundlePerturbationBound F E f nrm ψ
  have hBφ0 : 0 ≤ B_φ := bundlePerturbationBound_nonneg hnrm hφ.bounded
  have hBψ0 : 0 ≤ B_ψ := bundlePerturbationBound_nonneg hnrm hψ.bounded
  rw [fiberHolderThreshold_def] at hM
  have hM1 : 2 * (B_φ + B_ψ) / (1 - τ / (ℓ - δ) ^ α) ≤ M :=
    ((le_max_left _ _).trans (le_max_left _ _)).trans hM
  have hM2 : 2 * τ * (B_φ + B_ψ) / (1 - τ * (L + δ) ^ α) ≤ M :=
    ((le_max_right _ _).trans (le_max_left _ _)).trans hM
  have hM3 : 2 * δ / ((ℓ - δ) * (1 - (τ + δ) / (ℓ - δ) ^ α)) ≤ M :=
    ((le_max_left _ _).trans (le_max_right _ _)).trans hM
  have hM4 : (τ + 1) * δ / (1 - τ * (L + δ) ^ α - δ) ≤ M :=
    ((le_max_right _ _).trans (le_max_right _ _)).trans hM
  refine isFiberHolder_iff.mpr ⟨hM0, hα0, fun x v₁ v₂ ↦ ?_⟩
  let d := nrm x (v₁ - v₂)
  have hd0 : 0 ≤ d := hnrm.nonneg x (v₁ - v₂)
  have hd_rpow0 : 0 ≤ d ^ α := Real.rpow_nonneg hd0 α
  rw [isMaxSplittingNorm_iff.mp hmax x, map_sub, proj_pushforwardVal hP_idem hcomm,
    proj_pushforwardVal hP_idem hcomm,
    show (pushforwardVal P ψ hφ σ x v₁ - pushforwardVal P ψ hφ σ x v₂) -
        (pushforwardStableVal P ψ hφ σ x v₁ - pushforwardStableVal P ψ hφ σ x v₂) =
        pushforwardUnstableVal A P φ ψ σ x v₁ - pushforwardUnstableVal A P φ ψ σ x v₂ by
      rw [pushforwardVal_apply, pushforwardVal_apply]; abel]
  let z := f.symm x
  let u₁ := perturbedFiberInv hφ x v₁
  let u₂ := perturbedFiberInv hφ x v₂
  have hu_diff : nrm z (u₁ - u₂) ≤ d / (ℓ - δ) := by
    dsimp only [u₁, u₂]
    rw [perturbedFiberInv_apply, perturbedFiberInv_apply]
    have hsymm := hφ.norm_fiberHomeo_symm_sub_le hnrm hbounds z
      (bundleFiberTransport E (f.apply_symm_apply x).symm v₁)
      (bundleFiberTransport E (f.apply_symm_apply x).symm v₂)
    rwa [← map_sub (bundleFiberTransport E (f.apply_symm_apply x).symm),
      bundleNorm_bundleFiberTransport nrm] at hsymm
  have hu_rpow : nrm z (u₁ - u₂) ^ α ≤ d ^ α / (ℓ - δ) ^ α :=
    (Real.rpow_le_rpow (hnrm.nonneg z _) hu_diff hα0.le).trans_eq (Real.div_rpow hd0 hℓδ_pos.le α)
  have hAφ_diff : nrm (f x) ((A x v₁ + φ x v₁) - (A x v₂ + φ x v₂)) ≤ (L + δ) * d := by
    rw [show (A x v₁ + φ x v₁) - (A x v₂ + φ x v₂) = A x (v₁ - v₂) + (φ x v₁ - φ x v₂) by
      rw [map_sub]; abel]
    linarith [hnrm.add_le (f x) (A x (v₁ - v₂)) (φ x v₁ - φ x v₂), (hbd x (v₁ - v₂)).2,
      hφ.lipschitz x v₁ v₂]
  have hAφ_rpow : nrm (f x) ((A x v₁ + φ x v₁) - (A x v₂ + φ x v₂)) ^ α ≤
      (L + δ) ^ α * d ^ α :=
    (Real.rpow_le_rpow (hnrm.nonneg (f x) _) hAφ_diff hα0.le).trans_eq
      (Real.mul_rpow hLδ_pos.le hd0)
  have hstab_raw : nrm x (pushforwardStableVal P ψ hφ σ x v₁ -
      pushforwardStableVal P ψ hφ σ x v₂) ≤
      (τ * M / (ℓ - δ) ^ α) * d ^ α +
        nrm (f z) (ψ z (u₁ + σ z u₁) - ψ z (u₂ + σ z u₂)) +
        nrm (f z) (φ z u₁ - φ z u₂) := by
    rw [pushforwardStableVal_apply, pushforwardStableVal_apply, ← map_sub,
      ← map_sub (bundleFiberTransport E (f.apply_symm_apply x)),
      ← bundleFiberTransport_commute_clm P (f.apply_symm_apply x),
      bundleNorm_bundleFiberTransport nrm]
    rw [show (A z (σ z u₁) + ψ z (u₁ + σ z u₁) - φ z u₁) -
        (A z (σ z u₂) + ψ z (u₂ + σ z u₂) - φ z u₂) =
        (A z (σ z u₁ - σ z u₂) + (ψ z (u₁ + σ z u₁) - ψ z (u₂ + σ z u₂))) -
          (φ z u₁ - φ z u₂) by rw [map_sub]; abel, map_sub, map_add]
    have hPA : P (f z) (A z (σ z u₁ - σ z u₂)) = A z (P z (σ z u₁ - σ z u₂)) := by
      simpa only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe] using
        (DFunLike.congr_fun (hcomm z) (σ z u₁ - σ z u₂)).symm
    rw [hPA]
    have h1 : nrm (f z) (A z (P z (σ z u₁ - σ z u₂))) ≤ (τ * M / (ℓ - δ) ^ α) * d ^ α := by
      calc
        nrm (f z) (A z (P z (σ z u₁ - σ z u₂))) ≤ τ * nrm z (P z (σ z u₁ - σ z u₂)) :=
          hadapt_s z _ ⟨_, rfl⟩
        _ ≤ τ * nrm z (σ z u₁ - σ z u₂) := mul_le_mul_of_nonneg_left (hmax.proj_le z _) hτ0.le
        _ ≤ τ * (M * nrm z (u₁ - u₂) ^ α) := mul_le_mul_of_nonneg_left (hσ_hold z u₁ u₂) hτ0.le
        _ ≤ τ * (M * (d ^ α / (ℓ - δ) ^ α)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hu_rpow hM0) hτ0.le
        _ = (τ * M / (ℓ - δ) ^ α) * d ^ α := by ring
    exact (hnrm.sub_le (f z) _ _).trans (add_le_add
      ((hnrm.add_le (f z) _ _).trans (add_le_add h1 (hmax.proj_le (f z) _)))
      (hmax.proj_le (f z) _))
  have hunstab_raw : nrm x (pushforwardUnstableVal A P φ ψ σ x v₁ -
      pushforwardUnstableVal A P φ ψ σ x v₂) ≤
      τ * (nrm (f x) (φ x v₁ - φ x v₂) + M * (L + δ) ^ α * d ^ α +
        nrm (f x) (ψ x (v₁ + σ x v₁) - ψ x (v₂ + σ x v₂))) := by
    rw [pushforwardUnstableVal_apply, pushforwardUnstableVal_apply]
    let w₁ := φ x v₁ + σ (f x) (A x v₁ + φ x v₁) - ψ x (v₁ + σ x v₁)
    let w₂ := φ x v₂ + σ (f x) (A x v₂ + φ x v₂) - ψ x (v₂ + σ x v₂)
    let diff_w := ((φ x v₁ - φ x v₂) +
      (σ (f x) (A x v₁ + φ x v₁) - σ (f x) (A x v₂ + φ x v₂))) -
      (ψ x (v₁ + σ x v₁) - ψ x (v₂ + σ x v₂))
    have hw_eq : w₁ - w₂ = diff_w := by dsimp only [w₁, w₂, diff_w]; abel
    change nrm x ((A x).symm (w₁ - P (f x) w₁) - (A x).symm (w₂ - P (f x) w₂)) ≤ _
    rw [← map_sub, sub_sub_sub_comm, ← map_sub (P (f x)), hw_eq]
    have hPP : P (f x) (P (f x) diff_w) = P (f x) diff_w :=
      DFunLike.congr_fun (hP_idem (f x)).eq diff_w
    have hker : diff_w - P (f x) diff_w ∈ LinearMap.ker (P (f x) : E (f x) →ₗ[ℝ] E (f x)) := by
      rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe, map_sub, hPP, sub_self]
    refine (adaptedNorm_symm_le hadapt hker).trans (mul_le_mul_of_nonneg_left ?_ hτ0.le)
    have hmid : nrm (f x) (σ (f x) (A x v₁ + φ x v₁) - σ (f x) (A x v₂ + φ x v₂)) ≤
        M * (L + δ) ^ α * d ^ α :=
      (hσ_hold (f x) _ _).trans ((mul_le_mul_of_nonneg_left hAφ_rpow hM0).trans_eq (by ring))
    exact (hmax.sub_proj_le (f x) diff_w).trans ((hnrm.sub_le (f x) _ _).trans
      (add_le_add ((hnrm.add_le (f x) _ _).trans (add_le_add le_rfl hmid)) le_rfl))
  by_cases hd1 : 1 ≤ d
  · have h1_rpow : 1 ≤ d ^ α := Real.one_le_rpow hd1 hα0.le
    have h2B : 2 * (B_φ + B_ψ) * 1 ≤ 2 * (B_φ + B_ψ) * d ^ α :=
      mul_le_mul_of_nonneg_left h1_rpow (by linarith)
    refine max_le ?_ ?_
    · have hψ_bd : nrm (f z) (ψ z (u₁ + σ z u₁) - ψ z (u₂ + σ z u₂)) ≤ 2 * B_ψ := by
        linarith [hnrm.sub_le (f z) (ψ z (u₁ + σ z u₁)) (ψ z (u₂ + σ z u₂)),
          hψ.apply_le_bound z (u₁ + σ z u₁), hψ.apply_le_bound z (u₂ + σ z u₂)]
      have hφ_bd : nrm (f z) (φ z u₁ - φ z u₂) ≤ 2 * B_φ := by
        linarith [hnrm.sub_le (f z) (φ z u₁) (φ z u₂),
          hφ.apply_le_bound z u₁, hφ.apply_le_bound z u₂]
      have hcomb := mul_le_mul_of_nonneg_right
        (holder_const_bound_stable_large hδ0 hδℓ hα hM1) hd_rpow0
      have hlin : (τ * M / (ℓ - δ) ^ α + 2 * (B_φ + B_ψ)) * d ^ α =
          (τ * M / (ℓ - δ) ^ α) * d ^ α + 2 * (B_φ + B_ψ) * d ^ α := by ring
      linarith
    · have hφ_bd : nrm (f x) (φ x v₁ - φ x v₂) ≤ 2 * B_φ := by
        linarith [hnrm.sub_le (f x) (φ x v₁) (φ x v₂),
          hφ.apply_le_bound x v₁, hφ.apply_le_bound x v₂]
      have hψ_bd : nrm (f x) (ψ x (v₁ + σ x v₁) - ψ x (v₂ + σ x v₂)) ≤ 2 * B_ψ := by
        linarith [hnrm.sub_le (f x) (ψ x (v₁ + σ x v₁)) (ψ x (v₂ + σ x v₂)),
          hψ.apply_le_bound x (v₁ + σ x v₁), hψ.apply_le_bound x (v₂ + σ x v₂)]
      have hinner : nrm (f x) (φ x v₁ - φ x v₂) + M * (L + δ) ^ α * d ^ α +
          nrm (f x) (ψ x (v₁ + σ x v₁) - ψ x (v₂ + σ x v₂)) ≤
          (2 * (B_φ + B_ψ) + M * (L + δ) ^ α) * d ^ α := by
        have hlin : (2 * (B_φ + B_ψ) + M * (L + δ) ^ α) * d ^ α =
            2 * (B_φ + B_ψ) * d ^ α + M * (L + δ) ^ α * d ^ α := by ring
        linarith
      have hmul := mul_le_mul_of_nonneg_left hinner hτ0.le
      have hcomb := mul_le_mul_of_nonneg_right (holder_const_bound_unstable_large hδ0 hα hM2)
        hd_rpow0
      have hrew : τ * ((2 * (B_φ + B_ψ) + M * (L + δ) ^ α) * d ^ α) =
          (2 * τ * (B_φ + B_ψ) + τ * M * (L + δ) ^ α) * d ^ α := by ring
      linarith
  · push Not at hd1
    have hd_le_rpow : d ≤ d ^ α := by
      simpa only [Real.rpow_one] using
        Real.rpow_le_rpow_of_exponent_ge' hd0 hd1.le hα0.le hα1.le
    refine max_le ?_ ?_
    · have hψ_lip : nrm (f z) (ψ z (u₁ + σ z u₁) - ψ z (u₂ + σ z u₂)) ≤
          (δ / (ℓ - δ)) * d ^ α + (δ * M / (ℓ - δ) ^ α) * d ^ α := by
        have hstep1 := hψ.lipschitz z (u₁ + σ z u₁) (u₂ + σ z u₂)
        rw [show (u₁ + σ z u₁) - (u₂ + σ z u₂) = (u₁ - u₂) + (σ z u₁ - σ z u₂) by abel] at hstep1
        have hstep2 : nrm z ((u₁ - u₂) + (σ z u₁ - σ z u₂)) ≤
            d / (ℓ - δ) + M * (d ^ α / (ℓ - δ) ^ α) :=
          (hnrm.add_le z _ _).trans (add_le_add hu_diff
            ((hσ_hold z u₁ u₂).trans (mul_le_mul_of_nonneg_left hu_rpow hM0)))
        have hd_div : (δ / (ℓ - δ)) * d ≤ (δ / (ℓ - δ)) * d ^ α :=
          mul_le_mul_of_nonneg_left hd_le_rpow (div_nonneg hδ0 hℓδ_pos.le)
        have hstep3 := hstep1.trans (mul_le_mul_of_nonneg_left hstep2 hδ0)
        linarith [show δ * (d / (ℓ - δ) + M * (d ^ α / (ℓ - δ) ^ α)) =
          (δ / (ℓ - δ)) * d + (δ * M / (ℓ - δ) ^ α) * d ^ α by ring]
      have hφ_lip : nrm (f z) (φ z u₁ - φ z u₂) ≤ (δ / (ℓ - δ)) * d ^ α := by
        calc
          nrm (f z) (φ z u₁ - φ z u₂) ≤ δ * nrm z (u₁ - u₂) := hφ.lipschitz z u₁ u₂
          _ ≤ δ * (d / (ℓ - δ)) := mul_le_mul_of_nonneg_left hu_diff hδ0
          _ = (δ / (ℓ - δ)) * d := by ring
          _ ≤ (δ / (ℓ - δ)) * d ^ α :=
            mul_le_mul_of_nonneg_left hd_le_rpow (div_nonneg hδ0 hℓδ_pos.le)
      have hcomb := mul_le_mul_of_nonneg_right (holder_const_bound_stable_small hδℓ hα hM3)
        hd_rpow0
      linarith [show (τ * M / (ℓ - δ) ^ α) * d ^ α +
          ((δ / (ℓ - δ)) * d ^ α + (δ * M / (ℓ - δ) ^ α) * d ^ α) + (δ / (ℓ - δ)) * d ^ α =
          (τ * M / (ℓ - δ) ^ α + 2 * δ / (ℓ - δ) + δ * M / (ℓ - δ) ^ α) * d ^ α by ring]
    · have hφ_lip : nrm (f x) (φ x v₁ - φ x v₂) ≤ δ * d ^ α :=
        (hφ.lipschitz x v₁ v₂).trans (mul_le_mul_of_nonneg_left hd_le_rpow hδ0)
      have hψ_lip : nrm (f x) (ψ x (v₁ + σ x v₁) - ψ x (v₂ + σ x v₂)) ≤
          (δ + δ * M) * d ^ α := by
        have hstep1 := hψ.lipschitz x (v₁ + σ x v₁) (v₂ + σ x v₂)
        rw [show (v₁ + σ x v₁) - (v₂ + σ x v₂) = (v₁ - v₂) + (σ x v₁ - σ x v₂) by abel] at hstep1
        have hstep2 : nrm x ((v₁ - v₂) + (σ x v₁ - σ x v₂)) ≤ d ^ α + M * d ^ α :=
          (hnrm.add_le x _ _).trans (add_le_add hd_le_rpow (hσ_hold x v₁ v₂))
        calc
          nrm (f x) (ψ x (v₁ + σ x v₁) - ψ x (v₂ + σ x v₂))
            ≤ δ * (d ^ α + M * d ^ α) := hstep1.trans (mul_le_mul_of_nonneg_left hstep2 hδ0)
          _ = (δ + δ * M) * d ^ α := by ring
      have hinner : nrm (f x) (φ x v₁ - φ x v₂) + M * (L + δ) ^ α * d ^ α +
          nrm (f x) (ψ x (v₁ + σ x v₁) - ψ x (v₂ + σ x v₂)) ≤
          (δ + M * (L + δ) ^ α + (δ + δ * M)) * d ^ α := by
        have hlin : (δ + M * (L + δ) ^ α + (δ + δ * M)) * d ^ α =
            δ * d ^ α + M * (L + δ) ^ α * d ^ α + (δ + δ * M) * d ^ α := by ring
        linarith
      have hmul := mul_le_mul_of_nonneg_left hinner hτ0.le
      have hτ_drop : τ * (δ + δ * M) * d ^ α ≤ 1 * (δ + δ * M) * d ^ α :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right hτ1.le (add_nonneg hδ0 (mul_nonneg hδ0 hM0))) hd_rpow0
      have hcomb := mul_le_mul_of_nonneg_right (holder_const_bound_unstable_small hα hM4) hd_rpow0
      have hrew1 : τ * ((δ + M * (L + δ) ^ α + (δ + δ * M)) * d ^ α) =
          (τ * δ + τ * M * (L + δ) ^ α) * d ^ α + τ * (δ + δ * M) * d ^ α := by ring
      have hrew2 : (τ * δ + τ * M * (L + δ) ^ α + δ + δ * M) * d ^ α =
          (τ * δ + τ * M * (L + δ) ^ α) * d ^ α + 1 * (δ + δ * M) * d ^ α := by ring
      linarith

section ContractionInvariance

variable {X F : Type*} {E : X → Type*} [MetricSpace X] [CompactSpace X]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [∀ x, NormedAddCommGroup (E x)] [∀ x, InnerProductSpace ℝ (E x)]
  [TopologicalSpace (TotalSpace F E)] [FiberBundle F E] [VectorBundle ℝ F E]
  [IsContinuousRiemannianBundle F E]
  {f : X ≃ₜ X} {A : ∀ x : X, E x ≃L[ℝ] E (f x)} {P : ∀ x : X, E x →L[ℝ] E x}
  {nrm : ∀ x : X, E x → ℝ} {τ ℓ L δ : ℝ} {φ ψ : ∀ x : X, E x → E (f x)}
  (hA : IsContinuousBundleMap F E f (fun x v ↦ A x v)) (hP_idem : ∀ x : X, IsIdempotentElem (P x))
  (hcomm : ∀ x : X, (A x).toContinuousLinearMap.comp (P x) =
    (P (f x)).comp (A x).toContinuousLinearMap)
  (hP_cont : IsContinuousBundleMap F E id (fun x v ↦ P x v))
  (hnrm : IsContinuousBundleNorm F E nrm)
  (hequiv : IsUniformlyEquivBundleNorms E (riemannianBundleNorm E) nrm)
  (hadapt : IsAdaptedBundleNorm f A P nrm τ) (hmax : IsMaxSplittingNorm P nrm)
  (hbounds : HasTwoSidedBundleBounds f A nrm ℓ L)

include hA hP_idem hcomm hP_cont hnrm hequiv hadapt hmax hbounds

/-- The pushforward contraction `pushforwardOp` maps the fiberwise `(M, α)`-Hölder subset into
itself whenever `IsAdmissibleFiberExponent τ ℓ L δ α` and `M ≥ fiberHolderThreshold`. -/
theorem mapsTo_pushforwardOp_fiberHolder
    (hφ : IsAdmissiblePerturbation F E f A nrm τ ℓ δ φ)
    (hψ : IsAdmissiblePerturbation F E f A nrm τ ℓ δ ψ)
    {M α : ℝ} (hα : IsAdmissibleFiberExponent τ ℓ L δ α)
    (hM : fiberHolderThreshold F E f nrm τ ℓ L δ α φ ψ ≤ M) :
    MapsTo (pushforwardOp hA hP_idem hcomm hP_cont hnrm hequiv hadapt hmax hbounds hφ hψ)
      {σ : BoundedBundleSection F E nrm | IsFiberHolder E nrm M α σ.val}
      {σ : BoundedBundleSection F E nrm | IsFiberHolder E nrm M α σ.val} := fun _ hσ ↦ by
  rw [Set.mem_ofPred_eq, pushforwardOp_val]
  exact isFiberHolder_pushforwardVal (isContinuousBundleNorm_iff.mp hnrm).1 hP_idem hcomm hadapt
    hmax hbounds hφ hψ hα hM hσ

/-- The Banach fixed point `pushforwardFixedPoint` satisfies `IsFiberHolder E nrm M α` for every
`M ≥ fiberHolderThreshold` under `IsAdmissibleFiberExponent τ ℓ L δ α`. -/
theorem isFiberHolder_pushforwardFixedPoint_of_le
    (hφ : IsAdmissiblePerturbation F E f A nrm τ ℓ δ φ)
    (hψ : IsAdmissiblePerturbation F E f A nrm τ ℓ δ ψ)
    {M α : ℝ} (hα : IsAdmissibleFiberExponent τ ℓ L δ α)
    (hM : fiberHolderThreshold F E f nrm τ ℓ L δ α φ ψ ≤ M) :
    IsFiberHolder E nrm M α
      (pushforwardFixedPoint hA hP_idem hcomm hP_cont hnrm hequiv hadapt hmax hbounds
        hφ hψ).val := by
  let _ : Fact (IsContinuousBundleNorm F E nrm) := ⟨hnrm⟩
  have hnrm_ax : IsBundleNorm nrm := (isContinuousBundleNorm_iff.mp hnrm).1
  have hM0 : 0 ≤ M := (fiberHolderThreshold_nonneg hnrm_ax hφ hψ hα).trans hM
  have hα0 : 0 < α := (isAdmissibleFiberExponent_iff.mp hα).1
  let T := pushforwardOp hA hP_idem hcomm hP_cont Fact.out hequiv hadapt hmax hbounds hφ hψ
  let S := {σ : BoundedBundleSection F E nrm | IsFiberHolder E nrm M α σ.val}
  have h0S : (0 : BoundedBundleSection F E nrm) ∈ S :=
    isFiberHolder_iff.mpr ⟨hM0, hα0, fun x v₁ v₂ ↦ by
      rw [BoundedBundleSection.zero_val, BoundedBundleSection.zero_val, sub_self, hnrm_ax.zero]
      exact mul_nonneg hM0 (Real.rpow_nonneg (hnrm_ax.nonneg x _) α)⟩
  have hmaps := mapsTo_pushforwardOp_fiberHolder hA hP_idem hcomm hP_cont Fact.out hequiv hadapt
    hmax hbounds hφ hψ hα hM
  have hiter : ∀ n : ℕ, (T^[n]) 0 ∈ S := fun n ↦ by
    induction n with
    | zero => exact h0S
    | succ n ih => rw [Function.iterate_succ_apply']; exact hmaps ih
  change pushforwardFixedPoint hA hP_idem hcomm hP_cont Fact.out hequiv hadapt hmax hbounds
    hφ hψ ∈ S
  rw [pushforwardFixedPoint_def]
  exact (isClosed_setOf_isFiberHolder M α).mem_of_tendsto
    ((contractingWith_pushforwardOp hA hP_idem hcomm hP_cont hequiv hadapt hmax hbounds
      hφ hψ).tendsto_iterate_fixedPoint 0)
    (Filter.Eventually.of_forall hiter)

/-- Simultaneous fiberwise `α`-Hölder regularity of both `pushforwardFixedPoint ... hφ hψ` and
its switched-perturbation counterpart `pushforwardFixedPoint ... hψ hφ` under
`IsAdmissibleFiberExponent`. -/
theorem exists_isFiberHolder_pushforwardFixedPoint_admissibleExp
    (hφ : IsAdmissiblePerturbation F E f A nrm τ ℓ δ φ)
    (hψ : IsAdmissiblePerturbation F E f A nrm τ ℓ δ ψ)
    {α : ℝ} (hα : IsAdmissibleFiberExponent τ ℓ L δ α) :
    ∃ M > 0,
      IsFiberHolder E nrm M α
        (pushforwardFixedPoint hA hP_idem hcomm hP_cont hnrm hequiv hadapt hmax hbounds
          hφ hψ).val ∧
      IsFiberHolder E nrm M α
        (pushforwardFixedPoint hA hP_idem hcomm hP_cont hnrm hequiv hadapt hmax hbounds
          hψ hφ).val := by
  let M := max 1 (fiberHolderThreshold F E f nrm τ ℓ L δ α φ ψ)
  refine ⟨M, zero_lt_one.trans_le (le_max_left _ _),
    isFiberHolder_pushforwardFixedPoint_of_le hA hP_idem hcomm hP_cont hnrm hequiv hadapt hmax
      hbounds hφ hψ hα (le_max_right _ _),
    isFiberHolder_pushforwardFixedPoint_of_le hA hP_idem hcomm hP_cont hnrm hequiv hadapt hmax
      hbounds hψ hφ hα ((fiberHolderThreshold_symm F E f nrm τ ℓ L δ α φ ψ).le.trans
        (le_max_right _ _))⟩

/-- Simultaneous fiberwise `α`-Hölder regularity of both `pushforwardFixedPoint ... hφ hψ` and
`pushforwardFixedPoint ... hψ hφ` for every exponent `α` in the logarithm-ratio interval. -/
theorem exists_isFiberHolder_pushforwardFixedPoint
    (hφ : IsAdmissiblePerturbation F E f A nrm τ ℓ δ φ)
    (hψ : IsAdmissiblePerturbation F E f A nrm τ ℓ δ ψ)
    {α : ℝ} (hα0 : 0 < α)
    (hα : α < min (Real.log (τ + δ) / Real.log (ℓ - δ))
      (Real.log ((1 - δ) / τ) / Real.log (L + δ))) :
    ∃ M > 0,
      IsFiberHolder E nrm M α
        (pushforwardFixedPoint hA hP_idem hcomm hP_cont hnrm hequiv hadapt hmax hbounds
          hφ hψ).val ∧
      IsFiberHolder E nrm M α
        (pushforwardFixedPoint hA hP_idem hcomm hP_cont hnrm hequiv hadapt hmax hbounds
          hψ hφ).val := by
  have hnrm_ax : IsBundleNorm nrm := (isContinuousBundleNorm_iff.mp hnrm).1
  by_cases hne : ∃ (x : X) (v : E x), v ≠ 0
  · exact exists_isFiberHolder_pushforwardFixedPoint_admissibleExp hA hP_idem hcomm hP_cont hnrm
      hequiv hadapt hmax hbounds hφ hψ
      (isAdmissibleFiberExponent_of_lt_log_min_of_ne_zero hnrm_ax hP_idem hadapt hbounds
        hφ.nonneg hφ.lt_min hne hα0 hα)
  · push Not at hne
    have htriv : ∀ g : ∀ x : X, E x → E x, IsFiberHolder E nrm 1 α g := fun g ↦
      isFiberHolder_iff.mpr ⟨zero_le_one, hα0, fun x v₁ v₂ ↦ by
        rw [hne x (g x v₁ - g x v₂), hnrm_ax.zero]
        exact mul_nonneg zero_le_one (Real.rpow_nonneg (hnrm_ax.nonneg x _) α)⟩
    exact ⟨1, zero_lt_one, htriv _, htriv _⟩

end ContractionInvariance

end FiberHolderClosedAndInvariant

section InverseConjugacyAndHomeomorph

/-- Any continuous bundle map covering `id` restricts to a continuous map on each individual
fiber `E x`. -/
lemma IsContinuousBundleMap.continuous_fiber {X F : Type*} {E : X → Type*}
    [TopologicalSpace X] [TopologicalSpace F] [∀ x, TopologicalSpace (E x)]
    [TopologicalSpace (TotalSpace F E)] [FiberBundle F E]
    {Φ : ∀ x : X, E x → E x} (hΦ : IsContinuousBundleMap F E id Φ) (x : X) :
    Continuous (Φ x) :=
  (FiberBundle.totalSpaceMk_isInducing (F := F) (E := E) (b := x)).continuous_iff.mpr
    ((isContinuousBundleMap_iff.mp hΦ).comp (FiberBundle.continuous_totalSpaceMk F E x))

/-- Fiberwise composition of two semiconjugacies over `f` is a semiconjugacy over `f`. -/
lemma IsConjugacyOverId.comp {X : Type*} {E : X → Type*} {f : X → X}
    {G₁ G₂ G₃ : ∀ x : X, E x → E (f x)} {H₁ H₂ : ∀ x : X, E x → E x}
    (h₁ : IsConjugacyOverId f G₁ G₂ H₁) (h₂ : IsConjugacyOverId f G₂ G₃ H₂) :
    IsConjugacyOverId f G₁ G₃ (fun x v ↦ H₂ x (H₁ x v)) := by
  rw [isConjugacyOverId_iff] at h₁ h₂ ⊢
  intro x v; rw [h₁ x v, h₂ x (H₁ x v)]

section CompSection

variable {X F : Type*} {E : X → Type*} [TopologicalSpace X] [NormedAddCommGroup F]
  [NormedSpace ℝ F] [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)] [∀ x, TopologicalSpace (E x)]
  [TopologicalSpace (TotalSpace F E)] [FiberBundle F E] [VectorBundle ℝ F E]
  {nrm : ∀ x : X, E x → ℝ} (hnrm : IsContinuousBundleNorm F E nrm)
  (σ₁ σ₂ : BoundedBundleSection F E nrm)

/-- Composition displacement `x v ↦ σ₁.val x v + σ₂.val x (v + σ₁.val x v)` in
`BoundedBundleSection F E nrm`, satisfying `(Id + σ₂) ∘ (Id + σ₁) = Id + comp`. -/
noncomputable def compBoundedBundleSection : BoundedBundleSection F E nrm where
  val x v := σ₁.val x v + σ₂.val x (v + σ₁.val x v)
  continuous_bundle := by
    have hid : IsContinuousBundleMap F E id (fun _ v ↦ v) :=
      isContinuousBundleMap_iff.mpr continuous_id
    exact isContinuousBundleMap_add continuous_id σ₁.continuous_bundle
      (isContinuousBundleMap_comp_id σ₂.continuous_bundle
        (isContinuousBundleMap_add continuous_id hid σ₁.continuous_bundle))
  bounded := by
    have hnrm_ax : IsBundleNorm nrm := (isContinuousBundleNorm_iff.mp hnrm).1
    rcases isFiberBounded_iff.mp σ₁.bounded with ⟨B₁, hB₁⟩
    rcases isFiberBounded_iff.mp σ₂.bounded with ⟨B₂, hB₂⟩
    exact isFiberBounded_iff.mpr ⟨B₁ + B₂, fun x v ↦
      (hnrm_ax.add_le x _ _).trans (add_le_add (hB₁ x v) (hB₂ x _))⟩

lemma compBoundedBundleSection_def :
    (compBoundedBundleSection hnrm σ₁ σ₂).val =
      fun x v ↦ σ₁.val x v + σ₂.val x (v + σ₁.val x v) := by rfl

@[simp, grind =]
lemma compBoundedBundleSection_val (x : X) (v : E x) :
    (compBoundedBundleSection hnrm σ₁ σ₂).val x v =
      σ₁.val x v + σ₂.val x (v + σ₁.val x v) := by rfl

end CompSection

section PerturbedConjugacy

variable {X F : Type*} {E : X → Type*} [MetricSpace X] [CompactSpace X]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [∀ x, NormedAddCommGroup (E x)] [∀ x, InnerProductSpace ℝ (E x)]
  [TopologicalSpace (TotalSpace F E)] [FiberBundle F E] [VectorBundle ℝ F E]
  [IsContinuousRiemannianBundle F E]
  {f : X ≃ₜ X} {A : ∀ x : X, E x ≃L[ℝ] E (f x)} {P : ∀ x : X, E x →L[ℝ] E x}
  {nrm : ∀ x : X, E x → ℝ} {τ ℓ L δ : ℝ} {φ ψ : ∀ x : X, E x → E (f x)}
  (hA : IsContinuousBundleMap F E f (fun x v ↦ A x v)) (hP_idem : ∀ x : X, IsIdempotentElem (P x))
  (hcomm : ∀ x : X, (A x).toContinuousLinearMap.comp (P x) =
    (P (f x)).comp (A x).toContinuousLinearMap)
  (hP_cont : IsContinuousBundleMap F E id (fun x v ↦ P x v))
  (hnrm : IsContinuousBundleNorm F E nrm)
  (hequiv : IsUniformlyEquivBundleNorms E (riemannianBundleNorm E) nrm)
  (hadapt : IsAdaptedBundleNorm f A P nrm τ) (hmax : IsMaxSplittingNorm P nrm)
  (hbounds : HasTwoSidedBundleBounds f A nrm ℓ L)

include hA hP_idem hcomm hP_cont hnrm hequiv hadapt hmax hbounds

/-- Uniqueness of the Banach fixed point forces the composition displacement of
`pushforwardFixedPoint ... hφ hψ` and `pushforwardFixedPoint ... hψ hφ` to vanish identically. -/
theorem comp_pushforwardFixedPoint_eq_zero
    (hφ : IsAdmissiblePerturbation F E f A nrm τ ℓ δ φ)
    (hψ : IsAdmissiblePerturbation F E f A nrm τ ℓ δ ψ) :
    let _ : Fact (IsContinuousBundleNorm F E nrm) := ⟨hnrm⟩
    compBoundedBundleSection hnrm
      (pushforwardFixedPoint hA hP_idem hcomm hP_cont hnrm hequiv hadapt hmax hbounds hφ hψ)
      (pushforwardFixedPoint hA hP_idem hcomm hP_cont hnrm hequiv hadapt hmax hbounds hψ hφ) =
      0 := by
  let _ : Fact (IsContinuousBundleNorm F E nrm) := ⟨hnrm⟩
  let hSec := pushforwardFixedPoint hA hP_idem hcomm hP_cont hnrm hequiv hadapt hmax hbounds hφ hψ
  let htildeSec :=
    pushforwardFixedPoint hA hP_idem hcomm hP_cont hnrm hequiv hadapt hmax hbounds hψ hφ
  have hconj1 := isConjugacyOverId_pushforwardFixedPoint hA hP_idem hcomm hP_cont hnrm hequiv
    hadapt hmax hbounds hφ hψ
  have hconj2 := isConjugacyOverId_pushforwardFixedPoint hA hP_idem hcomm hP_cont hnrm hequiv
    hadapt hmax hbounds hψ hφ
  have hcomp_conj : IsConjugacyOverId f (fun x v ↦ A x v + φ x v) (fun x v ↦ A x v + φ x v)
      (fun x v ↦ v + (compBoundedBundleSection hnrm hSec htildeSec).val x v) := by
    have hc := hconj1.comp hconj2
    rw [isConjugacyOverId_iff] at hc ⊢
    intro x v; simpa only [compBoundedBundleSection_val, add_assoc] using hc x v
  have hzero_conj : IsConjugacyOverId f (fun x v ↦ A x v + φ x v) (fun x v ↦ A x v + φ x v)
      (fun x v ↦ v + (0 : BoundedBundleSection F E nrm).val x v) := by
    rw [isConjugacyOverId_iff]; intro x v; simp
  exact (eq_pushforwardFixedPoint_of_isConjugacyOverId hA hP_idem hcomm hP_cont hnrm hequiv hadapt
    hmax hbounds hφ hφ hcomp_conj).trans
    (eq_pushforwardFixedPoint_of_isConjugacyOverId hA hP_idem hcomm hP_cont hnrm hequiv hadapt
      hmax hbounds hφ hφ hzero_conj).symm

/-- Left inverse identity `(Id + htilde) ∘ (Id + h) = Id` for the forward and switched-perturbation
Banach fixed points. -/
theorem left_inv_pushforwardFixedPoint
    (hφ : IsAdmissiblePerturbation F E f A nrm τ ℓ δ φ)
    (hψ : IsAdmissiblePerturbation F E f A nrm τ ℓ δ ψ) (x : X) (v : E x) :
    (v + (pushforwardFixedPoint hA hP_idem hcomm hP_cont hnrm hequiv hadapt hmax hbounds
        hφ hψ).val x v) +
      (pushforwardFixedPoint hA hP_idem hcomm hP_cont hnrm hequiv hadapt hmax hbounds
        hψ hφ).val x (v + (pushforwardFixedPoint hA hP_idem hcomm hP_cont hnrm hequiv hadapt hmax
          hbounds hφ hψ).val x v) = v := by
  let _ : Fact (IsContinuousBundleNorm F E nrm) := ⟨hnrm⟩
  have h0 := comp_pushforwardFixedPoint_eq_zero hA hP_idem hcomm hP_cont hnrm hequiv hadapt hmax
    hbounds hφ hψ
  have hval : (compBoundedBundleSection hnrm
      (pushforwardFixedPoint hA hP_idem hcomm hP_cont hnrm hequiv hadapt hmax hbounds hφ hψ)
      (pushforwardFixedPoint hA hP_idem hcomm hP_cont hnrm hequiv hadapt hmax hbounds
        hψ hφ)).val x v = 0 := by rw [h0, BoundedBundleSection.zero_val]
  rw [compBoundedBundleSection_val] at hval
  rw [add_assoc, hval, add_zero]

/-- Right inverse identity `(Id + h) ∘ (Id + htilde) = Id` for the forward and
switched-perturbation Banach fixed points. -/
theorem right_inv_pushforwardFixedPoint
    (hφ : IsAdmissiblePerturbation F E f A nrm τ ℓ δ φ)
    (hψ : IsAdmissiblePerturbation F E f A nrm τ ℓ δ ψ) (x : X) (v : E x) :
    (v + (pushforwardFixedPoint hA hP_idem hcomm hP_cont hnrm hequiv hadapt hmax hbounds
        hψ hφ).val x v) +
      (pushforwardFixedPoint hA hP_idem hcomm hP_cont hnrm hequiv hadapt hmax hbounds
        hφ hψ).val x (v + (pushforwardFixedPoint hA hP_idem hcomm hP_cont hnrm hequiv hadapt hmax
          hbounds hψ hφ).val x v) = v :=
  left_inv_pushforwardFixedPoint hA hP_idem hcomm hP_cont hnrm hequiv hadapt hmax hbounds hψ hφ x v

/-- Global bundle homeomorphism `TotalSpace F E ≃ₜ TotalSpace F E` covering `id` given by
`⟨x, v⟩ ↦ ⟨x, v + h x v⟩` with inverse `⟨x, v⟩ ↦ ⟨x, v + htilde x v⟩`. -/
noncomputable def conjugacyBundleHomeo
    (hφ : IsAdmissiblePerturbation F E f A nrm τ ℓ δ φ)
    (hψ : IsAdmissiblePerturbation F E f A nrm τ ℓ δ ψ) :
    TotalSpace F E ≃ₜ TotalSpace F E where
  toFun p := ⟨p.proj, p.2 + (pushforwardFixedPoint hA hP_idem hcomm hP_cont hnrm hequiv hadapt
    hmax hbounds hφ hψ).val p.proj p.2⟩
  invFun p := ⟨p.proj, p.2 + (pushforwardFixedPoint hA hP_idem hcomm hP_cont hnrm hequiv hadapt
    hmax hbounds hψ hφ).val p.proj p.2⟩
  left_inv p := by
    ext : 1
    · rfl
    · simpa using left_inv_pushforwardFixedPoint hA hP_idem hcomm hP_cont hnrm hequiv hadapt hmax
        hbounds hφ hψ p.proj p.2
  right_inv p := by
    ext : 1
    · rfl
    · simpa using right_inv_pushforwardFixedPoint hA hP_idem hcomm hP_cont hnrm hequiv hadapt hmax
        hbounds hφ hψ p.proj p.2
  continuous_toFun := by
    have hid : IsContinuousBundleMap F E id (fun _ v ↦ v) :=
      isContinuousBundleMap_iff.mpr continuous_id
    exact isContinuousBundleMap_iff.mp (isContinuousBundleMap_add continuous_id hid
      (pushforwardFixedPoint hA hP_idem hcomm hP_cont hnrm hequiv hadapt hmax hbounds
        hφ hψ).continuous_bundle)
  continuous_invFun := by
    have hid : IsContinuousBundleMap F E id (fun _ v ↦ v) :=
      isContinuousBundleMap_iff.mpr continuous_id
    exact isContinuousBundleMap_iff.mp (isContinuousBundleMap_add continuous_id hid
      (pushforwardFixedPoint hA hP_idem hcomm hP_cont hnrm hequiv hadapt hmax hbounds
        hψ hφ).continuous_bundle)

@[simp, grind =]
lemma conjugacyBundleHomeo_apply
    (hφ : IsAdmissiblePerturbation F E f A nrm τ ℓ δ φ)
    (hψ : IsAdmissiblePerturbation F E f A nrm τ ℓ δ ψ) (p : TotalSpace F E) :
    conjugacyBundleHomeo hA hP_idem hcomm hP_cont hnrm hequiv hadapt hmax hbounds hφ hψ p =
      ⟨p.proj, p.2 + (pushforwardFixedPoint hA hP_idem hcomm hP_cont hnrm hequiv hadapt hmax
        hbounds hφ hψ).val p.proj p.2⟩ := by rfl

@[simp, grind =]
lemma conjugacyBundleHomeo_symm_apply
    (hφ : IsAdmissiblePerturbation F E f A nrm τ ℓ δ φ)
    (hψ : IsAdmissiblePerturbation F E f A nrm τ ℓ δ ψ) (p : TotalSpace F E) :
    (conjugacyBundleHomeo hA hP_idem hcomm hP_cont hnrm hequiv hadapt hmax hbounds hφ hψ).symm p =
      ⟨p.proj, p.2 + (pushforwardFixedPoint hA hP_idem hcomm hP_cont hnrm hequiv hadapt hmax
        hbounds hψ hφ).val p.proj p.2⟩ := by rfl

/-- Fiberwise homeomorphism `E x ≃ₜ E x` given by `v ↦ v + h x v` with inverse
`v ↦ v + htilde x v`. -/
noncomputable def conjugacyFiberHomeo
    (hφ : IsAdmissiblePerturbation F E f A nrm τ ℓ δ φ)
    (hψ : IsAdmissiblePerturbation F E f A nrm τ ℓ δ ψ) (x : X) :
    E x ≃ₜ E x where
  toFun v := v + (pushforwardFixedPoint hA hP_idem hcomm hP_cont hnrm hequiv hadapt hmax hbounds
    hφ hψ).val x v
  invFun v := v + (pushforwardFixedPoint hA hP_idem hcomm hP_cont hnrm hequiv hadapt hmax hbounds
    hψ hφ).val x v
  left_inv v := left_inv_pushforwardFixedPoint hA hP_idem hcomm hP_cont hnrm hequiv hadapt hmax
    hbounds hφ hψ x v
  right_inv v := right_inv_pushforwardFixedPoint hA hP_idem hcomm hP_cont hnrm hequiv hadapt hmax
    hbounds hφ hψ x v
  continuous_toFun := continuous_id.add
    ((pushforwardFixedPoint hA hP_idem hcomm hP_cont hnrm hequiv hadapt hmax hbounds
      hφ hψ).continuous_bundle.continuous_fiber x)
  continuous_invFun := continuous_id.add
    ((pushforwardFixedPoint hA hP_idem hcomm hP_cont hnrm hequiv hadapt hmax hbounds
      hψ hφ).continuous_bundle.continuous_fiber x)

@[simp, grind =]
lemma conjugacyFiberHomeo_apply
    (hφ : IsAdmissiblePerturbation F E f A nrm τ ℓ δ φ)
    (hψ : IsAdmissiblePerturbation F E f A nrm τ ℓ δ ψ) (x : X) (v : E x) :
    conjugacyFiberHomeo hA hP_idem hcomm hP_cont hnrm hequiv hadapt hmax hbounds hφ hψ x v =
      v + (pushforwardFixedPoint hA hP_idem hcomm hP_cont hnrm hequiv hadapt hmax hbounds
        hφ hψ).val x v := by rfl

@[simp, grind =]
lemma conjugacyFiberHomeo_symm_apply
    (hφ : IsAdmissiblePerturbation F E f A nrm τ ℓ δ φ)
    (hψ : IsAdmissiblePerturbation F E f A nrm τ ℓ δ ψ) (x : X) (v : E x) :
    (conjugacyFiberHomeo hA hP_idem hcomm hP_cont hnrm hequiv hadapt hmax hbounds
      hφ hψ x).symm v =
      v + (pushforwardFixedPoint hA hP_idem hcomm hP_cont hnrm hequiv hadapt hmax hbounds
        hψ hφ).val x v := by rfl

private lemma lemma_3_1_core
    (hφ : IsAdmissiblePerturbation F E f A nrm τ ℓ δ φ)
    (hψ : IsAdmissiblePerturbation F E f A nrm τ ℓ δ ψ) :
    ∃ (H : TotalSpace F E ≃ₜ TotalSpace F E) (h htilde : ∀ x : X, E x → E x),
      (∀ p : TotalSpace F E, H p = ⟨p.proj, p.2 + h p.proj p.2⟩) ∧
      (∀ p : TotalSpace F E, H.symm p = ⟨p.proj, p.2 + htilde p.proj p.2⟩) ∧
      IsConjugacyOverId f (fun x v ↦ A x v + φ x v) (fun x v ↦ A x v + ψ x v)
        (fun x v ↦ v + h x v) ∧
      IsConjugacyOverId f (fun x v ↦ A x v + ψ x v) (fun x v ↦ A x v + φ x v)
        (fun x v ↦ v + htilde x v) ∧
      IsFiberBounded E nrm h ∧ IsFiberBounded E (riemannianBundleNorm E) h ∧
      IsFiberBounded E nrm htilde ∧ IsFiberBounded E (riemannianBundleNorm E) htilde ∧
      (∀ α : ℝ, IsAdmissibleFiberExponent τ ℓ L δ α →
        (∃ M > 0, IsFiberHolder E nrm M α h ∧ IsFiberHolder E nrm M α htilde) ∧
        (∃ M > 0, IsFiberHolder E (riemannianBundleNorm E) M α h ∧
          IsFiberHolder E (riemannianBundleNorm E) M α htilde)) ∧
      (∀ α : ℝ, 0 < α →
        α < min (Real.log (τ + δ) / Real.log (ℓ - δ))
          (Real.log ((1 - δ) / τ) / Real.log (L + δ)) →
        (∃ M > 0, IsFiberHolder E nrm M α h ∧ IsFiberHolder E nrm M α htilde) ∧
        (∃ M > 0, IsFiberHolder E (riemannianBundleNorm E) M α h ∧
          IsFiberHolder E (riemannianBundleNorm E) M α htilde)) := by
  let hSec := pushforwardFixedPoint hA hP_idem hcomm hP_cont hnrm hequiv hadapt hmax hbounds hφ hψ
  let htildeSec :=
    pushforwardFixedPoint hA hP_idem hcomm hP_cont hnrm hequiv hadapt hmax hbounds hψ hφ
  have hnrm_ax : IsBundleNorm nrm := (isContinuousBundleNorm_iff.mp hnrm).1
  have hriem_ax : IsBundleNorm (riemannianBundleNorm E) :=
    (isContinuousBundleNorm_iff.mp (isContinuousBundleNorm_riemannian (F := F) (E := E))).1
  refine ⟨conjugacyBundleHomeo hA hP_idem hcomm hP_cont hnrm hequiv hadapt hmax hbounds hφ hψ,
    hSec.val, htildeSec.val,
    fun p ↦ conjugacyBundleHomeo_apply hA hP_idem hcomm hP_cont hnrm hequiv hadapt hmax hbounds
      hφ hψ p,
    fun p ↦ conjugacyBundleHomeo_symm_apply hA hP_idem hcomm hP_cont hnrm hequiv hadapt hmax
      hbounds hφ hψ p,
    isConjugacyOverId_pushforwardFixedPoint hA hP_idem hcomm hP_cont hnrm hequiv hadapt hmax
      hbounds hφ hψ,
    isConjugacyOverId_pushforwardFixedPoint hA hP_idem hcomm hP_cont hnrm hequiv hadapt hmax
      hbounds hψ hφ,
    hSec.bounded, hequiv.symm.isFiberBounded hSec.bounded,
    htildeSec.bounded, hequiv.symm.isFiberBounded htildeSec.bounded,
    fun α hα ↦ ?_, fun α hα0 hα ↦ ?_⟩
  · obtain ⟨M, hM, hh, hht⟩ := exists_isFiberHolder_pushforwardFixedPoint_admissibleExp hA hP_idem
      hcomm hP_cont hnrm hequiv hadapt hmax hbounds hφ hψ hα
    exact ⟨⟨M, hM, hh, hht⟩, hequiv.symm.exists_pos_isFiberHolder hnrm_ax hriem_ax hM hh hht⟩
  · obtain ⟨M, hM, hh, hht⟩ := exists_isFiberHolder_pushforwardFixedPoint hA hP_idem hcomm hP_cont
      hnrm hequiv hadapt hmax hbounds hφ hψ hα0 hα
    exact ⟨⟨M, hM, hh, hht⟩, hequiv.symm.exists_pos_isFiberHolder hnrm_ax hriem_ax hM hh hht⟩

/-- Perturbed-to-perturbed fiberwise Hölder bundle conjugacy under `IsAdmissibleFiberExponent`. -/
theorem lemma_3_1_perturbed_conjugacy_admissibleExp
    (hφ : IsAdmissiblePerturbation F E f A nrm τ ℓ δ φ)
    (hψ : IsAdmissiblePerturbation F E f A nrm τ ℓ δ ψ) :
    ∃ (H : TotalSpace F E ≃ₜ TotalSpace F E) (h htilde : ∀ x : X, E x → E x),
      (∀ p : TotalSpace F E, H p = ⟨p.proj, p.2 + h p.proj p.2⟩) ∧
      (∀ p : TotalSpace F E, H.symm p = ⟨p.proj, p.2 + htilde p.proj p.2⟩) ∧
      IsConjugacyOverId f (fun x v ↦ A x v + φ x v) (fun x v ↦ A x v + ψ x v)
        (fun x v ↦ v + h x v) ∧
      IsConjugacyOverId f (fun x v ↦ A x v + ψ x v) (fun x v ↦ A x v + φ x v)
        (fun x v ↦ v + htilde x v) ∧
      IsFiberBounded E nrm h ∧ IsFiberBounded E (riemannianBundleNorm E) h ∧
      IsFiberBounded E nrm htilde ∧ IsFiberBounded E (riemannianBundleNorm E) htilde ∧
      ∀ α : ℝ, IsAdmissibleFiberExponent τ ℓ L δ α →
        (∃ M > 0, IsFiberHolder E nrm M α h ∧ IsFiberHolder E nrm M α htilde) ∧
        (∃ M > 0, IsFiberHolder E (riemannianBundleNorm E) M α h ∧
          IsFiberHolder E (riemannianBundleNorm E) M α htilde) := by
  obtain ⟨H, h, htilde, hH, hHsymm, hc1, hc2, hb1, hb2, hb3, hb4, hadm, _⟩ :=
    lemma_3_1_core hA hP_idem hcomm hP_cont hnrm hequiv hadapt hmax hbounds hφ hψ
  exact ⟨H, h, htilde, hH, hHsymm, hc1, hc2, hb1, hb2, hb3, hb4, hadm⟩

/-- Perturbed-to-perturbed fiberwise Hölder bundle conjugacy with exponents in the logarithm-ratio
interval. -/
theorem lemma_3_1_perturbed_conjugacy
    (hφ : IsAdmissiblePerturbation F E f A nrm τ ℓ δ φ)
    (hψ : IsAdmissiblePerturbation F E f A nrm τ ℓ δ ψ) :
    ∃ (H : TotalSpace F E ≃ₜ TotalSpace F E) (h htilde : ∀ x : X, E x → E x),
      (∀ p : TotalSpace F E, H p = ⟨p.proj, p.2 + h p.proj p.2⟩) ∧
      (∀ p : TotalSpace F E, H.symm p = ⟨p.proj, p.2 + htilde p.proj p.2⟩) ∧
      IsConjugacyOverId f (fun x v ↦ A x v + φ x v) (fun x v ↦ A x v + ψ x v)
        (fun x v ↦ v + h x v) ∧
      IsConjugacyOverId f (fun x v ↦ A x v + ψ x v) (fun x v ↦ A x v + φ x v)
        (fun x v ↦ v + htilde x v) ∧
      IsFiberBounded E nrm h ∧ IsFiberBounded E (riemannianBundleNorm E) h ∧
      IsFiberBounded E nrm htilde ∧ IsFiberBounded E (riemannianBundleNorm E) htilde ∧
      ∀ α : ℝ, 0 < α →
        α < min (Real.log (τ + δ) / Real.log (ℓ - δ))
          (Real.log ((1 - δ) / τ) / Real.log (L + δ)) →
        (∃ M > 0, IsFiberHolder E nrm M α h ∧ IsFiberHolder E nrm M α htilde) ∧
        (∃ M > 0, IsFiberHolder E (riemannianBundleNorm E) M α h ∧
          IsFiberHolder E (riemannianBundleNorm E) M α htilde) := by
  obtain ⟨H, h, htilde, hH, hHsymm, hc1, hc2, hb1, hb2, hb3, hb4, _, hlog⟩ :=
    lemma_3_1_core hA hP_idem hcomm hP_cont hnrm hequiv hadapt hmax hbounds hφ hψ
  exact ⟨H, h, htilde, hH, hHsymm, hc1, hc2, hb1, hb2, hb3, hb4, hlog⟩

end PerturbedConjugacy

end InverseConjugacyAndHomeomorph

section Theorem1Linearization

variable {X F : Type*} {E : X → Type*} [MetricSpace X] [CompactSpace X]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [∀ x, NormedAddCommGroup (E x)] [∀ x, InnerProductSpace ℝ (E x)]
  [TopologicalSpace (TotalSpace F E)] [FiberBundle F E] [VectorBundle ℝ F E]
  [IsContinuousRiemannianBundle F E]
  {f : X ≃ₜ X} {A : ∀ x : X, E x ≃L[ℝ] E (f x)}

section AdaptedNormLinearization

variable {P : ∀ x : X, E x →L[ℝ] E x} {nrm : ∀ x : X, E x → ℝ} {τ ℓ L δ : ℝ}
  {φ : ∀ x : X, E x → E (f x)}
  (hA : IsContinuousBundleMap F E f (fun x v ↦ A x v)) (hP_idem : ∀ x : X, IsIdempotentElem (P x))
  (hcomm : ∀ x : X, (A x).toContinuousLinearMap.comp (P x) =
    (P (f x)).comp (A x).toContinuousLinearMap)
  (hP_cont : IsContinuousBundleMap F E id (fun x v ↦ P x v))
  (hnrm : IsContinuousBundleNorm F E nrm)
  (hequiv : IsUniformlyEquivBundleNorms E (riemannianBundleNorm E) nrm)
  (hadapt : IsAdaptedBundleNorm f A P nrm τ) (hmax : IsMaxSplittingNorm P nrm)
  (hbounds : HasTwoSidedBundleBounds f A nrm ℓ L)
  (hφ : IsAdmissiblePerturbation F E f A nrm τ ℓ δ φ)

include hA hP_idem hcomm hP_cont hnrm hequiv hadapt hmax hbounds hφ

/-- Forward linearization displacement `h` conjugating `A + φ` to `A`. -/
noncomputable def linearizationDisp : BoundedBundleSection F E nrm :=
  pushforwardFixedPoint hA hP_idem hcomm hP_cont hnrm hequiv hadapt hmax hbounds hφ
    (isAdmissiblePerturbation_zero (F := F) f.continuous A (isContinuousBundleNorm_iff.mp hnrm).1
      hφ.nonneg hφ.lt_min)

lemma linearizationDisp_def :
    linearizationDisp hA hP_idem hcomm hP_cont hnrm hequiv hadapt hmax hbounds hφ =
      pushforwardFixedPoint hA hP_idem hcomm hP_cont hnrm hequiv hadapt hmax hbounds hφ
        (isAdmissiblePerturbation_zero (F := F) f.continuous A
          (isContinuousBundleNorm_iff.mp hnrm).1 hφ.nonneg hφ.lt_min) := by rfl

@[simp, grind =]
lemma linearizationDisp_val :
    (linearizationDisp hA hP_idem hcomm hP_cont hnrm hequiv hadapt hmax hbounds hφ).val =
      (pushforwardFixedPoint hA hP_idem hcomm hP_cont hnrm hequiv hadapt hmax hbounds hφ
        (isAdmissiblePerturbation_zero (F := F) f.continuous A
          (isContinuousBundleNorm_iff.mp hnrm).1 hφ.nonneg hφ.lt_min)).val := by rfl

/-- Inverse linearization displacement `htilde` conjugating `A` back to `A + φ`. -/
noncomputable def linearizationInvDisp : BoundedBundleSection F E nrm :=
  pushforwardFixedPoint hA hP_idem hcomm hP_cont hnrm hequiv hadapt hmax hbounds
    (isAdmissiblePerturbation_zero (F := F) f.continuous A (isContinuousBundleNorm_iff.mp hnrm).1
      hφ.nonneg hφ.lt_min) hφ

lemma linearizationInvDisp_def :
    linearizationInvDisp hA hP_idem hcomm hP_cont hnrm hequiv hadapt hmax hbounds hφ =
      pushforwardFixedPoint hA hP_idem hcomm hP_cont hnrm hequiv hadapt hmax hbounds
        (isAdmissiblePerturbation_zero (F := F) f.continuous A
          (isContinuousBundleNorm_iff.mp hnrm).1 hφ.nonneg hφ.lt_min) hφ := by rfl

@[simp, grind =]
lemma linearizationInvDisp_val :
    (linearizationInvDisp hA hP_idem hcomm hP_cont hnrm hequiv hadapt hmax hbounds hφ).val =
      (pushforwardFixedPoint hA hP_idem hcomm hP_cont hnrm hequiv hadapt hmax hbounds
        (isAdmissiblePerturbation_zero (F := F) f.continuous A
          (isContinuousBundleNorm_iff.mp hnrm).1 hφ.nonneg hφ.lt_min) hφ).val := by rfl

/-- Global bundle linearization homeomorphism `TotalSpace F E ≃ₜ TotalSpace F E` conjugating
`A + φ` to `A`. -/
noncomputable def linearizationBundleHomeo : TotalSpace F E ≃ₜ TotalSpace F E :=
  conjugacyBundleHomeo hA hP_idem hcomm hP_cont hnrm hequiv hadapt hmax hbounds hφ
    (isAdmissiblePerturbation_zero (F := F) f.continuous A (isContinuousBundleNorm_iff.mp hnrm).1
      hφ.nonneg hφ.lt_min)

lemma linearizationBundleHomeo_def :
    linearizationBundleHomeo hA hP_idem hcomm hP_cont hnrm hequiv hadapt hmax hbounds hφ =
      conjugacyBundleHomeo hA hP_idem hcomm hP_cont hnrm hequiv hadapt hmax hbounds hφ
        (isAdmissiblePerturbation_zero (F := F) f.continuous A
          (isContinuousBundleNorm_iff.mp hnrm).1 hφ.nonneg hφ.lt_min) := by rfl

@[simp, grind =]
lemma linearizationBundleHomeo_apply (p : TotalSpace F E) :
    linearizationBundleHomeo hA hP_idem hcomm hP_cont hnrm hequiv hadapt hmax hbounds hφ p =
      ⟨p.proj, p.2 + (linearizationDisp hA hP_idem hcomm hP_cont hnrm hequiv hadapt hmax hbounds
        hφ).val p.proj p.2⟩ := by rfl

@[simp, grind =]
lemma linearizationBundleHomeo_symm_apply (p : TotalSpace F E) :
    (linearizationBundleHomeo hA hP_idem hcomm hP_cont hnrm hequiv hadapt hmax hbounds
      hφ).symm p =
      ⟨p.proj, p.2 + (linearizationInvDisp hA hP_idem hcomm hP_cont hnrm hequiv hadapt hmax
        hbounds hφ).val p.proj p.2⟩ := by rfl

/-- Zero-section preservation for the linearization displacements: if `φ` vanishes along the zero
section, then both `linearizationDisp` and `linearizationInvDisp` vanish along the zero section. -/
theorem theorem_1_zero_section (hφ0 : ∀ x : X, φ x 0 = 0) (x : X) :
    (linearizationDisp hA hP_idem hcomm hP_cont hnrm hequiv hadapt hmax hbounds hφ).val x 0 = 0 ∧
      (linearizationInvDisp hA hP_idem hcomm hP_cont hnrm hequiv hadapt hmax hbounds
        hφ).val x 0 = 0 := by
  have hψ := isAdmissiblePerturbation_zero (F := F) f.continuous A
    (isContinuousBundleNorm_iff.mp hnrm).1 hφ.nonneg hφ.lt_min
  exact ⟨pushforwardFixedPoint_zero hA hP_idem hcomm hP_cont hnrm hequiv hadapt hmax hbounds hφ hψ
      hφ0 (fun _ ↦ rfl) x,
    pushforwardFixedPoint_zero hA hP_idem hcomm hP_cont hnrm hequiv hadapt hmax hbounds hψ hφ
      (fun _ ↦ rfl) hφ0 x⟩

private lemma theorem_1_linearization_core :
    ∃ (H : TotalSpace F E ≃ₜ TotalSpace F E) (h htilde : ∀ x : X, E x → E x),
      (∀ p : TotalSpace F E, H p = ⟨p.proj, p.2 + h p.proj p.2⟩) ∧
      (∀ p : TotalSpace F E, H.symm p = ⟨p.proj, p.2 + htilde p.proj p.2⟩) ∧
      IsConjugacyOverId f (fun x v ↦ A x v + φ x v) (fun x v ↦ A x v)
        (fun x v ↦ v + h x v) ∧
      IsConjugacyOverId f (fun x v ↦ A x v) (fun x v ↦ A x v + φ x v)
        (fun x v ↦ v + htilde x v) ∧
      IsFiberBounded E nrm h ∧ IsFiberBounded E (riemannianBundleNorm E) h ∧
      IsFiberBounded E nrm htilde ∧ IsFiberBounded E (riemannianBundleNorm E) htilde ∧
      ((∀ x : X, φ x 0 = 0) → (∀ x : X, h x 0 = 0) ∧ (∀ x : X, htilde x 0 = 0)) ∧
      (∀ α : ℝ, IsAdmissibleFiberExponent τ ℓ L δ α →
        (∃ M > 0, IsFiberHolder E nrm M α h ∧ IsFiberHolder E nrm M α htilde) ∧
        (∃ M > 0, IsFiberHolder E (riemannianBundleNorm E) M α h ∧
          IsFiberHolder E (riemannianBundleNorm E) M α htilde)) ∧
      (∀ α : ℝ, 0 < α →
        α < min (Real.log (τ + δ) / Real.log (ℓ - δ))
          (Real.log ((1 - δ) / τ) / Real.log (L + δ)) →
        (∃ M > 0, IsFiberHolder E nrm M α h ∧ IsFiberHolder E nrm M α htilde) ∧
        (∃ M > 0, IsFiberHolder E (riemannianBundleNorm E) M α h ∧
          IsFiberHolder E (riemannianBundleNorm E) M α htilde)) := by
  have hnrm_ax : IsBundleNorm nrm := (isContinuousBundleNorm_iff.mp hnrm).1
  have hriem_ax : IsBundleNorm (riemannianBundleNorm E) :=
    (isContinuousBundleNorm_iff.mp (isContinuousBundleNorm_riemannian (F := F) (E := E))).1
  have hψ := isAdmissiblePerturbation_zero (F := F) f.continuous A hnrm_ax hφ.nonneg hφ.lt_min
  have hconj1 : IsConjugacyOverId f (fun x v ↦ A x v + φ x v) (fun x v ↦ A x v)
      (fun x v ↦ v + (linearizationDisp hA hP_idem hcomm hP_cont hnrm hequiv hadapt hmax hbounds
        hφ).val x v) := by
    have hc := isConjugacyOverId_pushforwardFixedPoint hA hP_idem hcomm hP_cont hnrm hequiv
      hadapt hmax hbounds hφ hψ
    rw [isConjugacyOverId_iff] at hc ⊢
    intro x v; rw [linearizationDisp_val]; simpa only [add_zero] using hc x v
  have hconj2 : IsConjugacyOverId f (fun x v ↦ A x v) (fun x v ↦ A x v + φ x v)
      (fun x v ↦ v + (linearizationInvDisp hA hP_idem hcomm hP_cont hnrm hequiv hadapt hmax
        hbounds hφ).val x v) := by
    have hc := isConjugacyOverId_pushforwardFixedPoint hA hP_idem hcomm hP_cont hnrm hequiv
      hadapt hmax hbounds hψ hφ
    rw [isConjugacyOverId_iff] at hc ⊢
    intro x v; rw [linearizationInvDisp_val]; simpa only [add_zero] using hc x v
  refine ⟨linearizationBundleHomeo hA hP_idem hcomm hP_cont hnrm hequiv hadapt hmax hbounds hφ,
    (linearizationDisp hA hP_idem hcomm hP_cont hnrm hequiv hadapt hmax hbounds hφ).val,
    (linearizationInvDisp hA hP_idem hcomm hP_cont hnrm hequiv hadapt hmax hbounds hφ).val,
    fun p ↦ linearizationBundleHomeo_apply hA hP_idem hcomm hP_cont hnrm hequiv hadapt hmax
      hbounds hφ p,
    fun p ↦ linearizationBundleHomeo_symm_apply hA hP_idem hcomm hP_cont hnrm hequiv hadapt hmax
      hbounds hφ p,
    hconj1, hconj2,
    (linearizationDisp hA hP_idem hcomm hP_cont hnrm hequiv hadapt hmax hbounds hφ).bounded,
    hequiv.symm.isFiberBounded
      (linearizationDisp hA hP_idem hcomm hP_cont hnrm hequiv hadapt hmax hbounds hφ).bounded,
    (linearizationInvDisp hA hP_idem hcomm hP_cont hnrm hequiv hadapt hmax hbounds hφ).bounded,
    hequiv.symm.isFiberBounded
      (linearizationInvDisp hA hP_idem hcomm hP_cont hnrm hequiv hadapt hmax hbounds hφ).bounded,
    fun hφ0 ↦ ⟨fun x ↦ (theorem_1_zero_section hA hP_idem hcomm hP_cont hnrm hequiv hadapt hmax
        hbounds hφ hφ0 x).1,
      fun x ↦ (theorem_1_zero_section hA hP_idem hcomm hP_cont hnrm hequiv hadapt hmax hbounds
        hφ hφ0 x).2⟩,
    fun α hα ↦ ?_, fun α hα0 hα ↦ ?_⟩
  · rw [linearizationDisp_val, linearizationInvDisp_val]
    obtain ⟨M, hM, hh, hht⟩ := exists_isFiberHolder_pushforwardFixedPoint_admissibleExp hA hP_idem
      hcomm hP_cont hnrm hequiv hadapt hmax hbounds hφ hψ hα
    exact ⟨⟨M, hM, hh, hht⟩, hequiv.symm.exists_pos_isFiberHolder hnrm_ax hriem_ax hM hh hht⟩
  · rw [linearizationDisp_val, linearizationInvDisp_val]
    obtain ⟨M, hM, hh, hht⟩ := exists_isFiberHolder_pushforwardFixedPoint hA hP_idem hcomm hP_cont
      hnrm hequiv hadapt hmax hbounds hφ hψ hα0 hα
    exact ⟨⟨M, hM, hh, hht⟩, hequiv.symm.exists_pos_isFiberHolder hnrm_ax hriem_ax hM hh hht⟩

/-- Global fiberwise Hölder Hartman–Grobman linearization on a continuous adapted splitting norm
for admissible exponents `IsAdmissibleFiberExponent τ ℓ L δ α`, including transfer of boundedness
and `α`-Hölder regularity to the Riemannian bundle norm and zero-section preservation. -/
theorem theorem_1_fiber_holder_linearization_admissibleExp :
    ∃ (H : TotalSpace F E ≃ₜ TotalSpace F E) (h htilde : ∀ x : X, E x → E x),
      (∀ p : TotalSpace F E, H p = ⟨p.proj, p.2 + h p.proj p.2⟩) ∧
      (∀ p : TotalSpace F E, H.symm p = ⟨p.proj, p.2 + htilde p.proj p.2⟩) ∧
      IsConjugacyOverId f (fun x v ↦ A x v + φ x v) (fun x v ↦ A x v)
        (fun x v ↦ v + h x v) ∧
      IsConjugacyOverId f (fun x v ↦ A x v) (fun x v ↦ A x v + φ x v)
        (fun x v ↦ v + htilde x v) ∧
      IsFiberBounded E nrm h ∧ IsFiberBounded E (riemannianBundleNorm E) h ∧
      IsFiberBounded E nrm htilde ∧ IsFiberBounded E (riemannianBundleNorm E) htilde ∧
      ((∀ x : X, φ x 0 = 0) → (∀ x : X, h x 0 = 0) ∧ (∀ x : X, htilde x 0 = 0)) ∧
      ∀ α : ℝ, IsAdmissibleFiberExponent τ ℓ L δ α →
        (∃ M > 0, IsFiberHolder E nrm M α h ∧ IsFiberHolder E nrm M α htilde) ∧
        (∃ M > 0, IsFiberHolder E (riemannianBundleNorm E) M α h ∧
          IsFiberHolder E (riemannianBundleNorm E) M α htilde) := by
  obtain ⟨H, h, htilde, hH, hHsymm, hc1, hc2, hb1, hb2, hb3, hb4, hz, hadm, _⟩ :=
    theorem_1_linearization_core hA hP_idem hcomm hP_cont hnrm hequiv hadapt hmax hbounds hφ
  exact ⟨H, h, htilde, hH, hHsymm, hc1, hc2, hb1, hb2, hb3, hb4, hz, hadm⟩

/-- Global fiberwise Hölder Hartman–Grobman linearization on a continuous adapted splitting norm
for exponents in the logarithm-ratio interval, including transfer of boundedness and `α`-Hölder
regularity to the Riemannian bundle norm and zero-section preservation. -/
theorem theorem_1_fiber_holder_linearization :
    ∃ (H : TotalSpace F E ≃ₜ TotalSpace F E) (h htilde : ∀ x : X, E x → E x),
      (∀ p : TotalSpace F E, H p = ⟨p.proj, p.2 + h p.proj p.2⟩) ∧
      (∀ p : TotalSpace F E, H.symm p = ⟨p.proj, p.2 + htilde p.proj p.2⟩) ∧
      IsConjugacyOverId f (fun x v ↦ A x v + φ x v) (fun x v ↦ A x v)
        (fun x v ↦ v + h x v) ∧
      IsConjugacyOverId f (fun x v ↦ A x v) (fun x v ↦ A x v + φ x v)
        (fun x v ↦ v + htilde x v) ∧
      IsFiberBounded E nrm h ∧ IsFiberBounded E (riemannianBundleNorm E) h ∧
      IsFiberBounded E nrm htilde ∧ IsFiberBounded E (riemannianBundleNorm E) htilde ∧
      ((∀ x : X, φ x 0 = 0) → (∀ x : X, h x 0 = 0) ∧ (∀ x : X, htilde x 0 = 0)) ∧
      ∀ α : ℝ, 0 < α →
        α < min (Real.log (τ + δ) / Real.log (ℓ - δ))
          (Real.log ((1 - δ) / τ) / Real.log (L + δ)) →
        (∃ M > 0, IsFiberHolder E nrm M α h ∧ IsFiberHolder E nrm M α htilde) ∧
        (∃ M > 0, IsFiberHolder E (riemannianBundleNorm E) M α h ∧
          IsFiberHolder E (riemannianBundleNorm E) M α htilde) := by
  obtain ⟨H, h, htilde, hH, hHsymm, hc1, hc2, hb1, hb2, hb3, hb4, hz, _, hlog⟩ :=
    theorem_1_linearization_core hA hP_idem hcomm hP_cont hnrm hequiv hadapt hmax hbounds hφ
  exact ⟨H, h, htilde, hH, hHsymm, hc1, hc2, hb1, hb2, hb3, hb4, hz, hlog⟩

end AdaptedNormLinearization

/-- Intrinsic hyperbolic vector bundle automorphism formulation: any hyperbolic bundle
automorphism over a compact metric base admits a continuous adapted splitting norm uniformly
equivalent to the Riemannian norm with two-sided bounds `(ℓ, L)` on which every admissible
perturbation `φ` linearizes via a global bundle homeomorphism `Id + h` with fiberwise bounded and
`α`-Hölder displacements `h` and `htilde`. -/
theorem IsHyperbolicBundleAuto.exists_fiber_holder_linearization
    (hA_hyp : IsHyperbolicBundleAuto F E f A) :
    ∃ (P : ∀ x : X, E x →L[ℝ] E x) (nrm : ∀ x : X, E x → ℝ) (τ ℓ L : ℝ),
      IsContinuousBundleNorm F E nrm ∧
      IsUniformlyEquivBundleNorms E (riemannianBundleNorm E) nrm ∧
      IsAdaptedBundleNorm f A P nrm τ ∧
      IsMaxSplittingNorm P nrm ∧
      HasTwoSidedBundleBounds f A nrm ℓ L ∧
      ∀ (δ : ℝ) (φ : ∀ x : X, E x → E (f x)),
        IsAdmissiblePerturbation F E f A nrm τ ℓ δ φ →
        ∃ (H : TotalSpace F E ≃ₜ TotalSpace F E) (h htilde : ∀ x : X, E x → E x),
          (∀ p : TotalSpace F E, H p = ⟨p.proj, p.2 + h p.proj p.2⟩) ∧
          (∀ p : TotalSpace F E, H.symm p = ⟨p.proj, p.2 + htilde p.proj p.2⟩) ∧
          IsConjugacyOverId f (fun x v ↦ A x v + φ x v) (fun x v ↦ A x v)
            (fun x v ↦ v + h x v) ∧
          IsConjugacyOverId f (fun x v ↦ A x v) (fun x v ↦ A x v + φ x v)
            (fun x v ↦ v + htilde x v) ∧
          IsFiberBounded E nrm h ∧ IsFiberBounded E (riemannianBundleNorm E) h ∧
          IsFiberBounded E nrm htilde ∧ IsFiberBounded E (riemannianBundleNorm E) htilde ∧
          ((∀ x : X, φ x 0 = 0) → (∀ x : X, h x 0 = 0) ∧ (∀ x : X, htilde x 0 = 0)) ∧
          (∀ α : ℝ, IsAdmissibleFiberExponent τ ℓ L δ α →
            (∃ M > 0, IsFiberHolder E nrm M α h ∧ IsFiberHolder E nrm M α htilde) ∧
            (∃ M > 0, IsFiberHolder E (riemannianBundleNorm E) M α h ∧
              IsFiberHolder E (riemannianBundleNorm E) M α htilde)) ∧
          (∀ α : ℝ, 0 < α →
            α < min (Real.log (τ + δ) / Real.log (ℓ - δ))
              (Real.log ((1 - δ) / τ) / Real.log (L + δ)) →
            (∃ M > 0, IsFiberHolder E nrm M α h ∧ IsFiberHolder E nrm M α htilde) ∧
            (∃ M > 0, IsFiberHolder E (riemannianBundleNorm E) M α h ∧
              IsFiberHolder E (riemannianBundleNorm E) M α htilde)) := by
  rcases isHyperbolicBundleAuto_iff.mp hA_hyp with ⟨P, _, _, hwith⟩
  obtain ⟨nrm, τ, hnrm, hequiv, hadapt, hmax⟩ := hwith.exists_adaptedBundleNorm
  rcases isHyperbolicBundleAutoWith_iff.mp hwith with
    ⟨_, _, _, hA_cont, hP_idem, hcomm, hP_cont, _, _⟩
  obtain ⟨ℓ, L, hbounds⟩ := exists_hasTwoSidedBundleBounds f A hA_cont hnrm
  exact ⟨P, nrm, τ, ℓ, L, hnrm, hequiv, hadapt, hmax, hbounds, fun _ _ hφ ↦
    theorem_1_linearization_core hA_cont hP_idem hcomm hP_cont hnrm hequiv hadapt hmax hbounds hφ⟩

end Theorem1Linearization

end Papers.arxiv_2607_26603
