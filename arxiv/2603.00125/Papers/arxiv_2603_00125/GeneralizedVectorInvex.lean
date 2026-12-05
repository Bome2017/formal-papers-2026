module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ville Rinne, Yury Nikulin, Marko M. Mäkelä,
   "KKT conditions for optimization with generalized invex fuzzy functions", arXiv:2603.00125v1,
   https://arxiv.org/abs/2603.00125v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2603_00125.VectorOptimality

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Generalized Vector Invexity Hierarchy and Closure (`arXiv:2603.00125v1`, §4.4)

Structural theory of `V`-pseudoinvex, `V`-quasiinvex, componentwise pseudoinvex, and componentwise
quasiinvex vector-valued functions from Subsection 4.4 of `arXiv:2603.00125v1` (*KKT conditions for
optimization with generalized invex fuzzy functions*, Ville Rinne, Yury Nikulin, Marko M. Mäkelä):

1. **`V`-invex implies `V`-pseudoinvex and `V`-quasiinvex**: reciprocal positive scalings
   `β' x u i = (β x u i)⁻¹` establish both `IsVInvexAtWRT.isVPseudoinvexAtWRT` /
   `IsVInvexOn.isVPseudoinvexOn` and `IsVInvexAtWRT.isVQuasiinvexAtWRT` /
   `IsVInvexOn.isVQuasiinvexOn`.
2. **Repaired pseudoinvex-to-`V`-invex criteria**: equivalence between `IsVInvexOn` and
   componentwise invexity under positively rescaled kernels `β x u i • η x u`, together with
   sufficiency of componentwise strict pseudoinvexity (`IsStrictlyPseudoinvexOnWRT`) for
   `IsVInvexOn`.
3. **Componentwise implications and conical closure of invexity**: `V`-invexity implies
   componentwise pseudoinvexity and componentwise quasiinvexity with respect to the shared kernel
   `η`, and scalar invexity with respect to a fixed kernel `η` is closed under addition and
   nonnegative scalar multiplication.

Separating counterexamples and piecewise polynomial examples from Subsection 4.4 are formalized in
`Papers.arxiv_2603_00125.GeneralizedVectorInvexExamples`.

## Main declarations

- **`V`-invex to `V`-pseudo / `V`-quasi**: `IsVInvexAtWRT.isVPseudoinvexAtWRT`,
  `IsVInvexOn.isVPseudoinvexOn`, `IsVInvexAtWRT.isVQuasiinvexAtWRT`, `IsVInvexOn.isVQuasiinvexOn`.
- **Repaired pseudoinvex-to-`V`-invex**: `isVInvexOn_of_forall_isInvex_scaled`,
  `isVInvexOn_iff_exists_isInvex_scaled`, `isVInvexOn_of_forall_isStrictlyPseudoinvexOnWRT`.
- **Componentwise pseudoinvex / quasiinvex**: `IsVInvexAtWRT.isVectorPseudoinvexAtWRT`,
  `IsVInvexOn.isVectorPseudoinvexOn`, `IsVectorPseudoinvexOn.isPseudoinvexOn_component`,
  `IsVInvexAtWRT.isVectorQuasiinvexAtWRT`, `IsVInvexOn.isVectorQuasiinvexOn`,
  `IsVectorQuasiinvexOn.isQuasiinvexOn_component`.
- **Conical closure of scalar invexity**: `IsInvexAtWRT.add`,
  `isInvexOn_add_of_forall_isInvexAtWRT`, `IsInvexAtWRT.const_mul_of_nonneg`.

## Source correspondence

Anchored to `paper1__1___1_.tex` (`arXiv:2603.00125v1`, L584–636):
- `\label{q}`, `\label{qq}` implications (L597–600): `IsVInvexAtWRT.isVPseudoinvexAtWRT`,
  `IsVInvexOn.isVPseudoinvexOn`, `IsVInvexAtWRT.isVQuasiinvexAtWRT`, `IsVInvexOn.isVQuasiinvexOn`.
- `\label{pseudoisV}` (L602–608): `isVInvexOn_of_forall_isInvex_scaled`,
  `isVInvexOn_iff_exists_isInvex_scaled`, `isVInvexOn_of_forall_isStrictlyPseudoinvexOnWRT`.
- `\label{Vispseudo}` (L609–624): `IsVInvexAtWRT.isVectorPseudoinvexAtWRT`,
  `IsVInvexOn.isVectorPseudoinvexOn`, `IsVectorPseudoinvexOn.isPseudoinvexOn_component`.
- `\label{Visquasi}` (L625–627): `IsVInvexAtWRT.isVectorQuasiinvexAtWRT`,
  `IsVInvexOn.isVectorQuasiinvexOn`, `IsVectorQuasiinvexOn.isQuasiinvexOn_component`.
- Sum of invex functions (L635): `IsInvexAtWRT.add`, `isInvexOn_add_of_forall_isInvexAtWRT`,
  `IsInvexAtWRT.const_mul_of_nonneg`.

## Formalization Notes

- `\label{pseudoisV}` (L602–608): in the nonsmooth LLC setting, non-strict componentwise
  pseudoinvexity w.r.t. a common `η` does not imply `IsVInvexOn` in general (counterexample proved
  in `ErrataCounterexamples.lean`), because proof line L607 assumes each `f_i` is invex w.r.t.
  `β_i(x; u) η(x; u)`. Both the exact L607 scaled-invexity criterion
  (`isVInvexOn_of_forall_isInvex_scaled`) and the strict-pseudoinvexity sufficiency theorem
  (`isVInvexOn_of_forall_isStrictlyPseudoinvexOnWRT`) are proved here.
-/

public section

namespace Papers.arxiv_2603_00125

open Filter Set VariationalAnalysis Multiobjective
open scoped Topology Pointwise InnerProductSpace BigOperators

section GeneralizedVectorInvexTheory

variable {n p : ℕ} {ι : Type*}

/-! ### 1. `V`-Invexity Implies `V`-Pseudoinvexity and `V`-Quasiinvexity -/

/-- Pointwise `V`-invexity implies `V`-pseudoinvexity via reciprocal positive weights
`β' x u i = (β x u i)⁻¹`. -/
theorem IsVInvexAtWRT.isVPseudoinvexAtWRT [Fintype ι]
    {X : Set (EuclideanSpace ℝ (Fin n))} {F : EuclideanSpace ℝ (Fin n) → ι → ℝ}
    {u : EuclideanSpace ℝ (Fin n)}
    {η : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hV : IsVInvexAtWRT X F u η) : IsVPseudoinvexAtWRT X F u η := by
  obtain ⟨hLLC, β, hβ_pos, hineq⟩ := isVInvexAtWRT_iff.mp hV
  refine isVPseudoinvexAtWRT_iff.mpr ⟨hLLC, fun x v i ↦ (β x v i)⁻¹,
    fun x hx i ↦ inv_pos.mpr (hβ_pos x hx i), fun x hx ξ hξ hsum ↦ hsum.trans ?_⟩
  refine Finset.sum_le_sum fun i _ ↦ ?_
  have hb := hβ_pos x hx i
  have hi := hineq x hx i (ξ i) (hξ i)
  calc ⟪ξ i, η x u⟫_ℝ = (β x u i)⁻¹ * (β x u i * ⟪ξ i, η x u⟫_ℝ) := by
        rw [inv_mul_cancel_left₀ hb.ne']
    _ ≤ (β x u i)⁻¹ * (F x i - F u i) := mul_le_mul_of_nonneg_left hi (inv_pos.mpr hb).le

/-- Every `V`-invex vector function `F` on `X₀` is `V`-pseudoinvex on `X₀`. -/
theorem IsVInvexOn.isVPseudoinvexOn {X₀ : Set (EuclideanSpace ℝ (Fin n))}
    {F : EuclideanSpace ℝ (Fin n) → Fin p → ℝ} (hV : IsVInvexOn X₀ F) :
    IsVPseudoinvexOn X₀ F := by
  obtain ⟨hLLC, η, β, hβ_pos, hineq⟩ := isVInvexOn_iff.mp hV
  refine isVPseudoinvexOn_iff.mpr ⟨hLLC, η, fun x u i ↦ (β x u i)⁻¹,
    fun x hx u hu i ↦ inv_pos.mpr (hβ_pos x hx u hu i), fun x hx u hu ξ hξ hsum ↦ hsum.trans ?_⟩
  refine Finset.sum_le_sum fun i _ ↦ ?_
  have hb := hβ_pos x hx u hu i
  calc ⟪ξ i, η x u⟫_ℝ = (β x u i)⁻¹ * (β x u i * ⟪ξ i, η x u⟫_ℝ) := by
        rw [inv_mul_cancel_left₀ hb.ne']
    _ ≤ (β x u i)⁻¹ * (F x i - F u i) :=
        mul_le_mul_of_nonneg_left (hineq x hx u hu i (ξ i) (hξ i)) (inv_pos.mpr hb).le

/-- Pointwise `V`-invexity implies `V`-quasiinvexity via reciprocal positive weights
`β' x u i = (β x u i)⁻¹`. -/
theorem IsVInvexAtWRT.isVQuasiinvexAtWRT [Fintype ι]
    {X : Set (EuclideanSpace ℝ (Fin n))} {F : EuclideanSpace ℝ (Fin n) → ι → ℝ}
    {u : EuclideanSpace ℝ (Fin n)}
    {η : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hV : IsVInvexAtWRT X F u η) : IsVQuasiinvexAtWRT X F u η := by
  obtain ⟨hLLC, β, hβ_pos, hineq⟩ := isVInvexAtWRT_iff.mp hV
  refine isVQuasiinvexAtWRT_iff.mpr ⟨hLLC, fun x v i ↦ (β x v i)⁻¹,
    fun x hx i ↦ inv_pos.mpr (hβ_pos x hx i), fun x hx ξ hξ hle ↦ (?_ : _ ≤ _).trans hle⟩
  refine Finset.sum_le_sum fun i _ ↦ ?_
  have hb := hβ_pos x hx i
  calc ⟪ξ i, η x u⟫_ℝ = (β x u i)⁻¹ * (β x u i * ⟪ξ i, η x u⟫_ℝ) := by
        rw [inv_mul_cancel_left₀ hb.ne']
    _ ≤ (β x u i)⁻¹ * (F x i - F u i) :=
        mul_le_mul_of_nonneg_left (hineq x hx i (ξ i) (hξ i)) (inv_pos.mpr hb).le

/-- Every `V`-invex vector function `F` on `X₀` is `V`-quasiinvex on `X₀`. -/
theorem IsVInvexOn.isVQuasiinvexOn {X₀ : Set (EuclideanSpace ℝ (Fin n))}
    {F : EuclideanSpace ℝ (Fin n) → Fin p → ℝ} (hV : IsVInvexOn X₀ F) :
    IsVQuasiinvexOn X₀ F := by
  obtain ⟨hLLC, η, β, hβ_pos, hineq⟩ := isVInvexOn_iff.mp hV
  refine isVQuasiinvexOn_iff.mpr ⟨hLLC, η, fun x u i ↦ (β x u i)⁻¹,
    fun x hx u hu i ↦ inv_pos.mpr (hβ_pos x hx u hu i),
    fun x hx u hu ξ hξ hle ↦ (?_ : _ ≤ _).trans hle⟩
  refine Finset.sum_le_sum fun i _ ↦ ?_
  have hb := hβ_pos x hx u hu i
  calc ⟪ξ i, η x u⟫_ℝ = (β x u i)⁻¹ * (β x u i * ⟪ξ i, η x u⟫_ℝ) := by
        rw [inv_mul_cancel_left₀ hb.ne']
    _ ≤ (β x u i)⁻¹ * (F x i - F u i) :=
        mul_le_mul_of_nonneg_left (hineq x hx u hu i (ξ i) (hξ i)) (inv_pos.mpr hb).le

/-! ### 2. Repaired Pseudoinvex-to-`V`-Invex Criteria -/

/-- Scaled-kernel invexity sufficiency: if `IsVectorLLCOn X₀ F` and each component `F · i` is invex
on `X₀` with respect to `fun x u ↦ β x u i • η x u` for positive scalings `β x u i > 0`, then `F`
is `V`-invex on `X₀`. -/
theorem isVInvexOn_of_forall_isInvex_scaled {X₀ : Set (EuclideanSpace ℝ (Fin n))}
    {F : EuclideanSpace ℝ (Fin n) → Fin p → ℝ} (hLLC : IsVectorLLCOn X₀ F)
    (hscaled :
      ∃ (η : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
        (β : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → Fin p → ℝ),
        (∀ x ∈ X₀, ∀ u ∈ X₀, ∀ i : Fin p, 0 < β x u i) ∧
          ∀ u ∈ X₀, ∀ i : Fin p,
            IsInvexAtWRT X₀ (fun y ↦ F y i) u (fun x u ↦ β x u i • η x u)) :
    IsVInvexOn X₀ F := by
  obtain ⟨η, β, hβ_pos, hInvex⟩ := hscaled
  refine isVInvexOn_iff.mpr ⟨hLLC, η, β, hβ_pos, fun x hx u hu i ξ hξ ↦ ?_⟩
  have h := (isInvexAtWRT_iff.mp (hInvex u hu i)).2 x hx ξ hξ
  rwa [inner_smul_right] at h

/-- Equivalence between `IsVInvexOn X₀ F` and componentwise invexity under positively rescaled
kernels `fun x u ↦ β x u i • η x u`. -/
theorem isVInvexOn_iff_exists_isInvex_scaled {X₀ : Set (EuclideanSpace ℝ (Fin n))}
    {F : EuclideanSpace ℝ (Fin n) → Fin p → ℝ} :
    IsVInvexOn X₀ F ↔ IsVectorLLCOn X₀ F ∧
      ∃ (η : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
        (β : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → Fin p → ℝ),
        (∀ x ∈ X₀, ∀ u ∈ X₀, ∀ i : Fin p, 0 < β x u i) ∧
          ∀ u ∈ X₀, ∀ i : Fin p,
            IsInvexAtWRT X₀ (fun y ↦ F y i) u (fun x u ↦ β x u i • η x u) := by
  refine ⟨fun hV ↦ ?_, fun ⟨hLLC, hscaled⟩ ↦ isVInvexOn_of_forall_isInvex_scaled hLLC hscaled⟩
  obtain ⟨hLLC, η, β, hβ_pos, hineq⟩ := isVInvexOn_iff.mp hV
  refine ⟨hLLC, η, β, hβ_pos, fun u hu i ↦ isInvexAtWRT_iff.mpr
    ⟨(isLLCOn_iff.mp ((isVectorLLCOn_iff.mp hLLC) i)) u hu, fun x hx ξ hξ ↦ ?_⟩⟩
  rw [inner_smul_right]; exact hineq x hx u hu i ξ hξ

/-- Repaired strict-pseudoinvexity sufficiency: if every component `F · i` is strictly pseudoinvex
on `X₀` with respect to a common kernel `η`, then `F` is `V`-invex on `X₀`. -/
theorem isVInvexOn_of_forall_isStrictlyPseudoinvexOnWRT {X₀ : Set (EuclideanSpace ℝ (Fin n))}
    {F : EuclideanSpace ℝ (Fin n) → Fin p → ℝ}
    {η : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hSP : ∀ i : Fin p, IsStrictlyPseudoinvexOnWRT X₀ (fun y ↦ F y i) η) :
    IsVInvexOn X₀ F := by
  classical
  have hLLC : IsVectorLLCOn X₀ F :=
    isVectorLLCOn_iff.mpr fun i ↦ (isStrictlyPseudoinvexOnWRT_iff.mp (hSP i)).1
  let η' : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) :=
    fun x u ↦ if x = u then 0 else η x u
  let r : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → Fin p → ℝ :=
    fun x u i ↦ (clarkeDirDeriv (fun y ↦ F y i) u (η x u)).toReal
  let β : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → Fin p → ℝ :=
    fun x u i ↦
      if x = u then 1
      else if F x i ≤ F u i then (F u i - F x i) / (-r x u i) + 1
      else (F x i - F u i) / (|r x u i| + 1)
  have hr_neg : ∀ x ∈ X₀, ∀ u ∈ X₀, x ≠ u → ∀ i : Fin p, F x i ≤ F u i → r x u i < 0 := by
    intro x hx u hu hne i hle
    obtain ⟨hLLCi, himp⟩ := isStrictlyPseudoinvexOnWRT_iff.mp (hSP i)
    obtain ⟨K, hK⟩ := isLocallyLipschitzAt_iff.mp ((isLLCOn_iff.mp hLLCi) u hu)
    obtain ⟨ξ₀, hξ₀, heq⟩ := hK.exists_mem_clarkeGradSubdiff_inner_eq (η x u)
    have hr_eq : r x u i = ⟪ξ₀, η x u⟫_ℝ := by dsimp [r]; rw [← heq, EReal.toReal_coe]
    by_contra hnot; push Not at hnot
    rw [hr_eq] at hnot
    exact not_lt_of_ge hle (himp u hu x hx hne ξ₀ hξ₀ hnot)
  refine isVInvexOn_iff.mpr ⟨hLLC, η', β, fun x hx u hu i ↦ ?_, fun x hx u hu i ξ hξ ↦ ?_⟩
  · dsimp only [β]
    split_ifs with hxu hle
    · exact zero_lt_one
    · have hneg := hr_neg x hx u hu hxu i hle
      exact add_pos_of_nonneg_of_pos (div_nonneg (sub_nonneg.mpr hle) (neg_pos.mpr hneg).le)
        zero_lt_one
    · exact div_pos (sub_pos.mpr (not_le.mp hle)) (by positivity)
  · obtain ⟨K, hK⟩ := isLocallyLipschitzAt_iff.mp
      ((isLLCOn_iff.mp ((isVectorLLCOn_iff.mp hLLC) i)) u hu)
    have hξ_le : ⟪ξ, η x u⟫_ℝ ≤ r x u i := by
      have h1 : (⟪ξ, η x u⟫_ℝ : EReal) ≤ ((r x u i : ℝ) : EReal) :=
        (hξ (η x u)).trans_eq (hK.coe_toReal_clarkeDirDeriv (η x u)).symm
      exact EReal.coe_le_coe_iff.mp h1
    dsimp only [β, η']
    split_ifs with hxu hle
    · subst hxu; simp
    · have hneg := hr_neg x hx u hu hxu i hle
      have hβ_pos : 0 < (F u i - F x i) / (-r x u i) + 1 :=
        add_pos_of_nonneg_of_pos (div_nonneg (sub_nonneg.mpr hle) (neg_pos.mpr hneg).le) zero_lt_one
      calc ((F u i - F x i) / (-r x u i) + 1) * ⟪ξ, η x u⟫_ℝ
          ≤ ((F u i - F x i) / (-r x u i) + 1) * r x u i :=
            mul_le_mul_of_nonneg_left hξ_le hβ_pos.le
        _ = (F x i - F u i) + r x u i := by
            have hne0 : r x u i ≠ 0 := hneg.ne
            field_simp [hne0]; ring
        _ ≤ F x i - F u i := by linarith
    · have hgt : 0 < F x i - F u i := sub_pos.mpr (not_le.mp hle)
      have hM_pos : 0 < |r x u i| + 1 := by positivity
      have hξ_bound : ⟪ξ, η x u⟫_ℝ ≤ |r x u i| + 1 := by linarith [le_abs_self (r x u i)]
      calc (F x i - F u i) / (|r x u i| + 1) * ⟪ξ, η x u⟫_ℝ
          ≤ (F x i - F u i) / (|r x u i| + 1) * (|r x u i| + 1) :=
            mul_le_mul_of_nonneg_left hξ_bound (div_pos hgt hM_pos).le
        _ = F x i - F u i := div_mul_cancel₀ _ hM_pos.ne'

/-! ### 3. Componentwise Pseudoinvexity, Componentwise Quasiinvexity, and Invex Closure -/

/-- Pointwise `V`-invexity implies componentwise pseudoinvexity with respect to the same `η`. -/
theorem IsVInvexAtWRT.isVectorPseudoinvexAtWRT {X : Set (EuclideanSpace ℝ (Fin n))}
    {F : EuclideanSpace ℝ (Fin n) → ι → ℝ} {u : EuclideanSpace ℝ (Fin n)}
    {η : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hV : IsVInvexAtWRT X F u η) : IsVectorPseudoinvexAtWRT X F u η := by
  obtain ⟨hLLC, β, hβ_pos, hineq⟩ := isVInvexAtWRT_iff.mp hV
  refine isVectorPseudoinvexAtWRT_iff.mpr fun i ↦ isPseudoinvexAtWRT_iff.mpr ⟨hLLC i, ?_⟩
  intro x hx ξ hξ hnn
  have hprod : 0 ≤ β x u i * ⟪ξ, η x u⟫_ℝ := mul_nonneg (hβ_pos x hx i).le hnn
  linarith [hineq x hx i ξ hξ]

/-- Every `V`-invex vector function `F` on `X₀` is componentwise pseudoinvex on `X₀` with respect to
a common kernel `η`. -/
theorem IsVInvexOn.isVectorPseudoinvexOn {X₀ : Set (EuclideanSpace ℝ (Fin n))}
    {F : EuclideanSpace ℝ (Fin n) → Fin p → ℝ} (hV : IsVInvexOn X₀ F) :
    IsVectorPseudoinvexOn X₀ F := by
  obtain ⟨hLLC, η, β, hβ_pos, hineq⟩ := isVInvexOn_iff.mp hV
  refine isVectorPseudoinvexOn_iff.mpr ⟨hLLC, η, fun i ↦ isPseudoinvexOnWRT_iff.mpr fun u hu ↦ ?_⟩
  refine isPseudoinvexAtWRT_iff.mpr ⟨(isLLCOn_iff.mp ((isVectorLLCOn_iff.mp hLLC) i)) u hu, ?_⟩
  intro x hx ξ hξ hnn
  linarith [mul_nonneg (hβ_pos x hx u hu i).le hnn, hineq x hx u hu i ξ hξ]

/-- Each component `F · i` of a componentwise pseudoinvex vector function satisfies
`IsPseudoinvexOn` on `X₀`. -/
theorem IsVectorPseudoinvexOn.isPseudoinvexOn_component {X₀ : Set (EuclideanSpace ℝ (Fin n))}
    {F : EuclideanSpace ℝ (Fin n) → Fin p → ℝ} (hP : IsVectorPseudoinvexOn X₀ F) (i : Fin p) :
    IsPseudoinvexOn X₀ (fun y ↦ F y i) := by
  obtain ⟨hLLC, η, hWRT⟩ := isVectorPseudoinvexOn_iff.mp hP
  exact isPseudoinvexOn_iff.mpr ⟨(isVectorLLCOn_iff.mp hLLC) i, η, hWRT i⟩

/-- Pointwise `V`-invexity implies componentwise quasiinvexity with respect to the same `η`. -/
theorem IsVInvexAtWRT.isVectorQuasiinvexAtWRT {X : Set (EuclideanSpace ℝ (Fin n))}
    {F : EuclideanSpace ℝ (Fin n) → ι → ℝ} {u : EuclideanSpace ℝ (Fin n)}
    {η : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hV : IsVInvexAtWRT X F u η) : IsVectorQuasiinvexAtWRT X F u η := by
  obtain ⟨hLLC, β, hβ_pos, hineq⟩ := isVInvexAtWRT_iff.mp hV
  refine isVectorQuasiinvexAtWRT_iff.mpr fun i ↦ isQuasiinvexAtWRT_iff.mpr ⟨hLLC i, ?_⟩
  intro x hx ξ hξ hle
  have hprod : β x u i * ⟪ξ, η x u⟫_ℝ ≤ 0 := (hineq x hx i ξ hξ).trans (sub_nonpos.mpr hle)
  exact nonpos_of_mul_nonpos_right hprod (hβ_pos x hx i)

/-- Every `V`-invex vector function `F` on `X₀` is componentwise quasiinvex on `X₀` with respect to
a common kernel `η`. -/
theorem IsVInvexOn.isVectorQuasiinvexOn {X₀ : Set (EuclideanSpace ℝ (Fin n))}
    {F : EuclideanSpace ℝ (Fin n) → Fin p → ℝ} (hV : IsVInvexOn X₀ F) :
    IsVectorQuasiinvexOn X₀ F := by
  obtain ⟨hLLC, η, β, hβ_pos, hineq⟩ := isVInvexOn_iff.mp hV
  refine isVectorQuasiinvexOn_iff.mpr ⟨hLLC, η, fun i ↦ isQuasiinvexOnWRT_iff.mpr fun u hu ↦ ?_⟩
  refine isQuasiinvexAtWRT_iff.mpr ⟨(isLLCOn_iff.mp ((isVectorLLCOn_iff.mp hLLC) i)) u hu, ?_⟩
  intro x hx ξ hξ hle
  exact nonpos_of_mul_nonpos_right
    ((hineq x hx u hu i ξ hξ).trans (sub_nonpos.mpr hle)) (hβ_pos x hx u hu i)

/-- Each component `F · i` of a componentwise quasiinvex vector function satisfies `IsQuasiinvexOn`
on `X₀`. -/
theorem IsVectorQuasiinvexOn.isQuasiinvexOn_component {X₀ : Set (EuclideanSpace ℝ (Fin n))}
    {F : EuclideanSpace ℝ (Fin n) → Fin p → ℝ} (hQ : IsVectorQuasiinvexOn X₀ F) (i : Fin p) :
    IsQuasiinvexOn X₀ (fun y ↦ F y i) := by
  obtain ⟨hLLC, η, hWRT⟩ := isVectorQuasiinvexOn_iff.mp hQ
  exact isQuasiinvexOn_iff.mpr ⟨(isVectorLLCOn_iff.mp hLLC) i, η, hWRT i⟩

/-- Pointwise sum of two scalar invex functions with respect to a common kernel `η` is invex at `u`
with respect to `η`. -/
theorem IsInvexAtWRT.add {X : Set (EuclideanSpace ℝ (Fin n))}
    {f₁ f₂ : EuclideanSpace ℝ (Fin n) → ℝ} {u : EuclideanSpace ℝ (Fin n)}
    {η : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hf₁ : IsInvexAtWRT X f₁ u η) (hf₂ : IsInvexAtWRT X f₂ u η) :
    IsInvexAtWRT X (f₁ + f₂) u η := by
  obtain ⟨hlip₁, hin₁⟩ := isInvexAtWRT_iff.mp hf₁
  obtain ⟨hlip₂, hin₂⟩ := isInvexAtWRT_iff.mp hf₂
  refine isInvexAtWRT_iff.mpr ⟨hlip₁.add hlip₂, fun x hx ξ hξ ↦ ?_⟩
  obtain ⟨ξ₁, hξ₁, ξ₂, hξ₂, rfl⟩ := Set.mem_add.mp (clarkeGradSubdiff_add_subset hlip₁ hlip₂ hξ)
  rw [inner_add_left]
  change ⟪ξ₁, η x u⟫_ℝ + ⟪ξ₂, η x u⟫_ℝ ≤ (f₁ x + f₂ x) - (f₁ u + f₂ u)
  linarith [hin₁ x hx ξ₁ hξ₁, hin₂ x hx ξ₂ hξ₂]

/-- The sum of two scalar functions invex on `X₀` with respect to a common kernel `η` is invex on
`X₀`. -/
theorem isInvexOn_add_of_forall_isInvexAtWRT {X₀ : Set (EuclideanSpace ℝ (Fin n))}
    {f₁ f₂ : EuclideanSpace ℝ (Fin n) → ℝ}
    {η : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hf₁ : ∀ u ∈ X₀, IsInvexAtWRT X₀ f₁ u η) (hf₂ : ∀ u ∈ X₀, IsInvexAtWRT X₀ f₂ u η) :
    IsInvexOn X₀ (f₁ + f₂) := by
  have hadd : ∀ u ∈ X₀, IsInvexAtWRT X₀ (f₁ + f₂) u η :=
    fun u hu ↦ (hf₁ u hu).add (hf₂ u hu)
  exact isInvexOn_iff.mpr ⟨isLLCOn_iff.mpr fun u hu ↦ (isInvexAtWRT_iff.mp (hadd u hu)).1,
    η, hadd⟩

/-- Nonnegative scalar multiplication preserves `IsInvexAtWRT X · u η`. -/
theorem IsInvexAtWRT.const_mul_of_nonneg {X : Set (EuclideanSpace ℝ (Fin n))}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {u : EuclideanSpace ℝ (Fin n)}
    {η : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {c : ℝ} (hc : 0 ≤ c) (hf : IsInvexAtWRT X f u η) :
    IsInvexAtWRT X (fun y ↦ c * f y) u η := by
  obtain ⟨hlip, hin⟩ := isInvexAtWRT_iff.mp hf
  have hsmul_lip : IsLocallyLipschitzAt (c • f) u := by
    obtain ⟨K, hK, U, hU, hbound⟩ := hlip
    refine ⟨|c| * K, by positivity, U, hU, fun y hy z hz ↦ ?_⟩
    change |c * f y - c * f z| ≤ (|c| * K) * ‖y - z‖
    rw [← mul_sub, abs_mul, mul_assoc]
    exact mul_le_mul_of_nonneg_left (hbound y hy z hz) (abs_nonneg c)
  refine isInvexAtWRT_iff.mpr ⟨hsmul_lip, fun x hx ξ hξ ↦ ?_⟩
  change ξ ∈ clarkeGradSubdiff (c • f) u at hξ
  rw [clarkeGradSubdiff_smul hlip c] at hξ
  obtain ⟨g, hg, rfl⟩ := hξ
  rw [real_inner_smul_left, ← mul_sub]
  exact mul_le_mul_of_nonneg_left (hin x hx g hg) hc

end GeneralizedVectorInvexTheory

end Papers.arxiv_2603_00125
