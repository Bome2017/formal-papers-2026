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

public import Papers.arxiv_2603_00125.ScalarInvex

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.LocallyConvex.Separation

/-!
# Smooth Nonconvex Invexity and Generalized Invexity Hierarchy (`arXiv:2603.00125v1`, Section 3)

Explicit nonconvex smooth invex witness `f(x) = x₀³ + x₀` on `EuclideanSpace ℝ (Fin 1)`, general
smooth nonvanishing-gradient invexity constructions on `EuclideanSpace ℝ (Fin n)`, and the full
inclusion and separation hierarchy among nonsmooth strictly invex, invex, pseudoinvex, and
quasiinvex functions.

## Main declarations

- **Smooth nonconvex invexity**: `cubicPlusLinear1D`, `cubicPlusLinear1D_def`, `cubicPlusLinearEta`,
  `cubicPlusLinearEta_def`, `not_convexOn_cubicPlusLinear1D`, `hasStrictFDerivAt_cubicPlusLinear1D`,
  `clarkeGradSubdiff_cubicPlusLinear1D`, `zero_notMem_clarkeGradSubdiff_cubicPlusLinear1D`,
  `cubicPlusLinear1D_sub_eq_inner_eta`, `isInvexAtWRT_cubicPlusLinear1D`,
  `isInvexOn_cubicPlusLinear1D`, `isInvexOn_of_hasStrictFDerivAt_ne_zero`,
  `isInvexOn_of_isOpen_hasFDerivAt_continuousOn_ne_zero`.
- **Scalar generalized invexity hierarchy**: `IsStrictlyInvexOn.isInvexOn`,
  `IsInvexAtWRT.isPseudoinvexAtWRT`, `IsInvexAtWRT.isQuasiinvexAtWRT`, `IsInvexOn.isPseudoinvexOn`,
  `IsInvexOn.isQuasiinvexOn`, `IsPseudoinvexOn.isInvexOn`, `IsLLCOn.isQuasiinvexOn`,
  `exists_isQuasiinvexOn_not_isInvexOn`, `exists_isPseudoinvexOnWRT_not_forall_isInvexAtWRT`.

## Source correspondence

Anchored to `paper1__1___1_.tex` (`arXiv:2603.00125v1`):

- Smooth nonconvex invex example & nonvanishing-gradient construction (L170–205):
  `cubicPlusLinear1D`, `cubicPlusLinearEta`, `not_convexOn_cubicPlusLinear1D`,
  `hasStrictFDerivAt_cubicPlusLinear1D`, `clarkeGradSubdiff_cubicPlusLinear1D`,
  `zero_notMem_clarkeGradSubdiff_cubicPlusLinear1D`, `cubicPlusLinear1D_sub_eq_inner_eta`,
  `isInvexAtWRT_cubicPlusLinear1D`, `isInvexOn_cubicPlusLinear1D`,
  `isInvexOn_of_hasStrictFDerivAt_ne_zero`, `isInvexOn_of_isOpen_hasFDerivAt_continuousOn_ne_zero`.
- `\label{def:PInvex}`, `\label{def:QInvex}` & L346 hierarchy (L325–347):
  `IsStrictlyInvexOn.isInvexOn`, `IsInvexAtWRT.isPseudoinvexAtWRT`,
  `IsInvexAtWRT.isQuasiinvexAtWRT`, `IsInvexOn.isPseudoinvexOn`, `IsInvexOn.isQuasiinvexOn`,
  `IsPseudoinvexOn.isInvexOn`, `IsLLCOn.isQuasiinvexOn`, `exists_isQuasiinvexOn_not_isInvexOn`,
  `exists_isPseudoinvexOnWRT_not_forall_isInvexAtWRT`.

## Formalization Notes

None (pseudoinvexity quantifier fix documented in `Papers.arxiv_2603_00125.Defs`).
-/

public section

namespace Papers.arxiv_2603_00125

open Filter Set VariationalAnalysis
open scoped Topology Pointwise InnerProductSpace

/-! ### 1. Smooth Nonconvex Invex Witness and Nonvanishing-Gradient Construction -/

section SmoothNonconvexExamples

variable {n : ℕ} {X₀ : Set (EuclideanSpace ℝ (Fin n))} {f : EuclideanSpace ℝ (Fin n) → ℝ}

/-- One-dimensional smooth nonconvex invex function `f(x) = x₀³ + x₀` on `EuclideanSpace ℝ (Fin 1)`.
-/
def cubicPlusLinear1D (x : EuclideanSpace ℝ (Fin 1)) : ℝ := (x 0) ^ 3 + x 0

/-- Definitional evaluation of `cubicPlusLinear1D`. -/
@[simp]
theorem cubicPlusLinear1D_def (x : EuclideanSpace ℝ (Fin 1)) :
    cubicPlusLinear1D x = (x 0) ^ 3 + x 0 := by rfl

/-- Invexity kernel `η(x; u) = ((x₀³ + x₀ - (u₀³ + u₀)) / (3 u₀² + 1)) e₀` for `cubicPlusLinear1D`.
-/
noncomputable def cubicPlusLinearEta
    (x u : EuclideanSpace ℝ (Fin 1)) : EuclideanSpace ℝ (Fin 1) :=
  EuclideanSpace.single 0 (((x 0) ^ 3 + x 0 - ((u 0) ^ 3 + u 0)) / (3 * (u 0) ^ 2 + 1))

/-- Definitional evaluation of `cubicPlusLinearEta`. -/
theorem cubicPlusLinearEta_def (x u : EuclideanSpace ℝ (Fin 1)) :
    cubicPlusLinearEta x u =
      EuclideanSpace.single 0
        (((x 0) ^ 3 + x 0 - ((u 0) ^ 3 + u 0)) / (3 * (u 0) ^ 2 + 1)) := by rfl

/-- `cubicPlusLinear1D` (`x₀³ + x₀`) is not convex on `ℝ¹`, witnessed on `x < 0` at `-2` and `0`. -/
theorem not_convexOn_cubicPlusLinear1D : ¬ ConvexOn ℝ Set.univ cubicPlusLinear1D := by
  intro hconv
  let x : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 (-2 : ℝ)
  let y : EuclideanSpace ℝ (Fin 1) := 0
  have hineq := hconv.2 (mem_univ x) (mem_univ y)
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  have hx0 : x 0 = -2 := by simp [x]
  have hy0 : y 0 = 0 := by simp [y]
  dsimp [cubicPlusLinear1D] at hineq; rw [hx0, hy0] at hineq; norm_num at hineq

/-- Strict Fréchet derivative of `cubicPlusLinear1D` at `u`, with gradient `(3 u₀² + 1) e₀`. -/
theorem hasStrictFDerivAt_cubicPlusLinear1D (u : EuclideanSpace ℝ (Fin 1)) :
    HasStrictFDerivAt cubicPlusLinear1D
      (innerSL ℝ (EuclideanSpace.single 0 (3 * (u 0) ^ 2 + 1))) u := by
  let p₀ : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ := EuclideanSpace.proj 0
  have h1d := (hasStrictDerivAt_pow 3 (u 0)).add (hasStrictDerivAt_id (u 0))
  have hcomp := HasStrictDerivAt.comp_hasStrictFDerivAt u h1d p₀.hasStrictFDerivAt
  change HasStrictFDerivAt cubicPlusLinear1D _ u at hcomp
  have heq : (((3 : ℕ) * (u 0) ^ (3 - 1) + 1 : ℝ) • p₀) =
      innerSL ℝ (EuclideanSpace.single 0 (3 * (u 0) ^ 2 + 1)) := by
    ext v
    rw [smul_apply, innerSL_apply_apply, EuclideanSpace.inner_single_left]
    simp [p₀]
  rwa [heq] at hcomp

/-- Clarke subdifferential `∂_C cubicPlusLinear1D(u) = {(3 u₀² + 1) e₀}`. -/
theorem clarkeGradSubdiff_cubicPlusLinear1D (u : EuclideanSpace ℝ (Fin 1)) :
    clarkeGradSubdiff cubicPlusLinear1D u = {EuclideanSpace.single 0 (3 * (u 0) ^ 2 + 1)} :=
  (hasStrictFDerivAt_cubicPlusLinear1D u).clarkeGradSubdiff_eq_singleton

/-- `cubicPlusLinear1D` has no Clarke stationary points: `0 ∉ ∂_C cubicPlusLinear1D(u)`. -/
theorem zero_notMem_clarkeGradSubdiff_cubicPlusLinear1D (u : EuclideanSpace ℝ (Fin 1)) :
    (0 : EuclideanSpace ℝ (Fin 1)) ∉ clarkeGradSubdiff cubicPlusLinear1D u := by
  rw [clarkeGradSubdiff_cubicPlusLinear1D, Set.mem_singleton_iff]; intro h0
  have hcoord := congrArg (fun v : EuclideanSpace ℝ (Fin 1) ↦ v 0) h0
  simp only [PiLp.zero_apply, PiLp.single_apply, ↓reduceIte] at hcoord
  nlinarith [sq_nonneg (u 0)]

/-- Exact identity `f(x) - f(u) = ⟪(3 u₀² + 1) e₀, η(x; u)⟫_ℝ` for `cubicPlusLinear1D`. -/
theorem cubicPlusLinear1D_sub_eq_inner_eta (x u : EuclideanSpace ℝ (Fin 1)) :
    cubicPlusLinear1D x - cubicPlusLinear1D u =
      ⟪EuclideanSpace.single 0 (3 * (u 0) ^ 2 + 1), cubicPlusLinearEta x u⟫_ℝ := by
  have hpos : 3 * (u 0) ^ 2 + 1 ≠ 0 := by nlinarith [sq_nonneg (u 0)]
  rw [cubicPlusLinearEta, EuclideanSpace.inner_single_left]
  simp only [RCLike.conj_to_real, PiLp.single_apply, ↓reduceIte]
  dsimp [cubicPlusLinear1D]; exact (mul_div_cancel₀ _ hpos).symm

/-- Pointwise invexity of `cubicPlusLinear1D` on `Set.univ` with respect to `cubicPlusLinearEta`. -/
theorem isInvexAtWRT_cubicPlusLinear1D (u : EuclideanSpace ℝ (Fin 1)) :
    IsInvexAtWRT Set.univ cubicPlusLinear1D u cubicPlusLinearEta := by
  refine isInvexAtWRT_iff.2
    ⟨isLocallyLipschitzAt_of_hasStrictFDerivAt (hasStrictFDerivAt_cubicPlusLinear1D u),
      fun x _ ξ hξ ↦ ?_⟩
  rw [clarkeGradSubdiff_cubicPlusLinear1D, Set.mem_singleton_iff] at hξ; subst hξ
  exact (cubicPlusLinear1D_sub_eq_inner_eta x u).symm.le

/-- Global invexity of the nonconvex smooth function `cubicPlusLinear1D` on `ℝ¹`. -/
theorem isInvexOn_cubicPlusLinear1D : IsInvexOn Set.univ cubicPlusLinear1D :=
  isInvexOn_iff.2 ⟨isLLCOn_iff.2 fun u _ ↦
      (isInvexAtWRT_iff.1 (isInvexAtWRT_cubicPlusLinear1D u)).1,
    cubicPlusLinearEta, fun u _ ↦ isInvexAtWRT_cubicPlusLinear1D u⟩

/-- General smooth nonvanishing-gradient invexity construction via
`η x u = ((f x - f u) / ‖grad u‖ ^ 2) • grad u`. -/
theorem isInvexOn_of_hasStrictFDerivAt_ne_zero
    {grad : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hstrict : ∀ u ∈ X₀, HasStrictFDerivAt f (innerSL ℝ (grad u)) u)
    (hne : ∀ u ∈ X₀, grad u ≠ 0) :
    IsInvexOn X₀ f := by
  have hllc : ∀ u ∈ X₀, IsLocallyLipschitzAt f u := fun u hu ↦
    isLocallyLipschitzAt_of_hasStrictFDerivAt (hstrict u hu)
  refine isInvexOn_iff.2 ⟨isLLCOn_iff.2 hllc, fun x u ↦ ((f x - f u) / ‖grad u‖ ^ 2) • grad u,
    fun u hu ↦ isInvexAtWRT_iff.2 ⟨hllc u hu, fun x _ ξ hξ ↦ ?_⟩⟩
  rw [(hstrict u hu).clarkeGradSubdiff_eq_singleton, Set.mem_singleton_iff] at hξ; subst hξ
  have hnorm_ne : ‖grad u‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.2 (hne u hu))
  rw [real_inner_smul_right, real_inner_self_eq_norm_sq, div_mul_cancel₀ _ hnorm_ne]

/-- Smooth `C¹` nonvanishing-gradient invexity on an open set `X₀`. -/
theorem isInvexOn_of_isOpen_hasFDerivAt_continuousOn_ne_zero
    {grad : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hopen : IsOpen X₀) (hderiv : ∀ u ∈ X₀, HasFDerivAt f (innerSL ℝ (grad u)) u)
    (hcont : ContinuousOn grad X₀) (hne : ∀ u ∈ X₀, grad u ≠ 0) :
    IsInvexOn X₀ f := by
  refine isInvexOn_of_hasStrictFDerivAt_ne_zero (fun u hu ↦ ?_) hne
  have hev : ∀ᶠ y in 𝓝 u, HasFDerivAt f (innerSL ℝ (grad y)) y :=
    Filter.Eventually.mono (hopen.mem_nhds hu) hderiv
  have hcont_at : ContinuousAt (fun y ↦ innerSL ℝ (grad y)) u :=
    (innerSL ℝ).continuous.continuousAt.comp ((hcont u hu).continuousAt (hopen.mem_nhds hu))
  exact hasStrictFDerivAt_of_hasFDerivAt_of_continuousAt hev hcont_at

end SmoothNonconvexExamples

/-! ### 2. Scalar Generalized Invexity Hierarchy and Non-Coincidence -/

section ScalarInvexHierarchy

variable {n : ℕ} {X X₀ : Set (EuclideanSpace ℝ (Fin n))}
  {f : EuclideanSpace ℝ (Fin n) → ℝ} {u : EuclideanSpace ℝ (Fin n)}
  {η : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}

/-- Every strictly invex function on `X₀` is invex on `X₀`. -/
theorem IsStrictlyInvexOn.isInvexOn (h : IsStrictlyInvexOn X₀ f) : IsInvexOn X₀ f := by
  classical
  rcases isStrictlyInvexOn_iff.1 h with ⟨hllc, η, hη⟩
  have hllc' := isLLCOn_iff.1 hllc
  refine isInvexOn_iff.2 ⟨hllc, fun x u ↦ if x = u then 0 else η x u,
    fun u hu ↦ isInvexAtWRT_iff.2 ⟨hllc' u hu, fun x hx ξ hξ ↦ ?_⟩⟩
  split_ifs with hxu
  · subst hxu; simp
  · exact ((isStrictlyInvexAtWRT_iff.1 (hη u hu)).2 x hx hxu ξ hξ).le

/-- Pointwise invexity implies pointwise pseudoinvexity with respect to the same kernel `η`. -/
theorem IsInvexAtWRT.isPseudoinvexAtWRT (h : IsInvexAtWRT X f u η) :
    IsPseudoinvexAtWRT X f u η := by
  rcases isInvexAtWRT_iff.1 h with ⟨hf, hle⟩
  exact isPseudoinvexAtWRT_iff.2 ⟨hf, fun x hx ξ hξ hnonneg ↦ by linarith [hle x hx ξ hξ]⟩

/-- Pointwise invexity implies pointwise quasiinvexity with respect to the same kernel `η`. -/
theorem IsInvexAtWRT.isQuasiinvexAtWRT (h : IsInvexAtWRT X f u η) :
    IsQuasiinvexAtWRT X f u η := by
  rcases isInvexAtWRT_iff.1 h with ⟨hf, hle⟩
  exact isQuasiinvexAtWRT_iff.2 ⟨hf, fun x hx ξ hξ hfx ↦ by linarith [hle x hx ξ hξ]⟩

/-- Every invex function on `X₀` is pseudoinvex on `X₀` (with the same kernel `η`). -/
theorem IsInvexOn.isPseudoinvexOn (h : IsInvexOn X₀ f) : IsPseudoinvexOn X₀ f := by
  rcases isInvexOn_iff.1 h with ⟨hllc, η, hη⟩
  exact isPseudoinvexOn_iff.2
    ⟨hllc, η, isPseudoinvexOnWRT_iff.2 fun u hu ↦ (hη u hu).isPseudoinvexAtWRT⟩

/-- Every invex function on `X₀` is quasiinvex on `X₀` (with the same kernel `η`). -/
theorem IsInvexOn.isQuasiinvexOn (h : IsInvexOn X₀ f) : IsQuasiinvexOn X₀ f := by
  rcases isInvexOn_iff.1 h with ⟨hllc, η, hη⟩
  exact isQuasiinvexOn_iff.2
    ⟨hllc, η, isQuasiinvexOnWRT_iff.2 fun u hu ↦ (hη u hu).isQuasiinvexAtWRT⟩

/-- Every pseudoinvex function on `X₀` in `EuclideanSpace ℝ (Fin n)` is invex on `X₀`. -/
theorem IsPseudoinvexOn.isInvexOn (h : IsPseudoinvexOn X₀ f) : IsInvexOn X₀ f := by
  rcases isPseudoinvexOn_iff.1 h with ⟨hllc, η₀, hη₀⟩
  have hllc' := isLLCOn_iff.1 hllc
  have hη₀' := isPseudoinvexOnWRT_iff.1 hη₀
  have hex : ∀ x u : EuclideanSpace ℝ (Fin n), ∃ v : EuclideanSpace ℝ (Fin n),
      x ∈ X₀ → u ∈ X₀ → ∀ ξ ∈ clarkeGradSubdiff f u, ⟪ξ, v⟫_ℝ ≤ f x - f u := by
    intro x u
    by_cases hmem : x ∈ X₀ ∧ u ∈ X₀
    · rcases hmem with ⟨hx, hu⟩
      by_cases h0 : (0 : EuclideanSpace ℝ (Fin n)) ∈ clarkeGradSubdiff f u
      · refine ⟨0, fun _ _ _ _ ↦ ?_⟩
        have hmin : f u ≤ f x := (isPseudoinvexAtWRT_iff.1 (hη₀' u hu)).2 x hx 0 h0 (by simp)
        rw [inner_zero_right]; linarith
      · obtain ⟨L, α, hL0, hL_sub⟩ :=
          geometric_hahn_banach_point_closed (convex_clarkeGradSubdiff f u)
            (isClosed_clarkeGradSubdiff f u) h0
        have hα_pos : 0 < α := by simpa using hL0
        let w : EuclideanSpace ℝ (Fin n) :=
          (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm L
        have hw : ∀ ξ : EuclideanSpace ℝ (Fin n), L ξ = ⟪ξ, w⟫_ℝ := fun ξ ↦ by
          rw [real_inner_comm]
          exact (DFunLike.congr_fun
            ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).apply_symm_apply L) ξ).symm
        by_cases hdiff : 0 ≤ f x - f u
        · exact ⟨0, fun _ _ _ _ ↦ by rw [inner_zero_right]; exact hdiff⟩
        · have hdiff' : f x - f u < 0 := lt_of_not_ge hdiff
          let t : ℝ := (f u - f x) / α
          have ht_pos : 0 < t := div_pos (by linarith) hα_pos
          refine ⟨(-t) • w, fun _ _ ξ hξ ↦ ?_⟩
          have hlt : α < ⟪ξ, w⟫_ℝ := hw ξ ▸ hL_sub ξ hξ
          have hmul : t * α < t * ⟪ξ, w⟫_ℝ := mul_lt_mul_of_pos_left hlt ht_pos
          have htα : t * α = f u - f x := div_mul_cancel₀ _ hα_pos.ne'
          rw [real_inner_smul_right]; linarith
    · exact ⟨0, fun hx hu ↦ False.elim (hmem ⟨hx, hu⟩)⟩
  choose η hη using hex
  exact isInvexOn_iff.2 ⟨hllc, η, fun u hu ↦ isInvexAtWRT_iff.2
    ⟨hllc' u hu, fun x hx ξ hξ ↦ hη x u hx hu ξ hξ⟩⟩

/-- Every LLC function on `X₀` is quasiinvex on `X₀` via the zero kernel `η ≡ 0`. -/
theorem IsLLCOn.isQuasiinvexOn (hf : IsLLCOn X₀ f) : IsQuasiinvexOn X₀ f :=
  isQuasiinvexOn_iff.2 ⟨hf, fun _ _ ↦ 0, isQuasiinvexOnWRT_iff.2 fun u hu ↦
    isQuasiinvexAtWRT_iff.2 ⟨isLLCOn_iff.1 hf u hu, fun _ _ _ _ _ ↦ by simp⟩⟩

/-- Strict separation in the scalar generalized invexity hierarchy (`x ↦ -x₀²` on `ℝ¹`). -/
theorem exists_isQuasiinvexOn_not_isInvexOn :
    ∃ f : EuclideanSpace ℝ (Fin 1) → ℝ,
      IsQuasiinvexOn Set.univ f ∧ ¬ IsInvexOn Set.univ f ∧ ¬ IsPseudoinvexOn Set.univ f := by
  let f : EuclideanSpace ℝ (Fin 1) → ℝ := fun x ↦ -(x 0) ^ 2
  have hstrict : ∀ u : EuclideanSpace ℝ (Fin 1),
      HasStrictFDerivAt f (innerSL ℝ (EuclideanSpace.single 0 (-2 * u 0))) u := by
    intro u
    let p₀ : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ := EuclideanSpace.proj 0
    have h1d := (hasStrictDerivAt_pow 2 (u 0)).neg
    have hcomp := HasStrictDerivAt.comp_hasStrictFDerivAt u h1d p₀.hasStrictFDerivAt
    change HasStrictFDerivAt f _ u at hcomp
    have heq : (-((2 : ℕ) * (u 0) ^ (2 - 1) : ℝ)) • p₀ =
        innerSL ℝ (EuclideanSpace.single 0 (-2 * u 0)) := by
      ext v
      rw [smul_apply, innerSL_apply_apply, EuclideanSpace.inner_single_left]
      simp [p₀]
    rwa [heq] at hcomp
  have hllc : IsLLCOn Set.univ f := isLLCOn_iff.2 fun u _ ↦
    isLocallyLipschitzAt_of_hasStrictFDerivAt (hstrict u)
  have hnot_invex : ¬ IsInvexOn Set.univ f := by
    intro hinv
    have hstat := (isInvexOn_iff_stationary_isMinOn_of_hasStrictFDerivAt
      (fun u _ ↦ hstrict u)).1 hinv 0 trivial (by simp)
    have hle : f 0 ≤ f (EuclideanSpace.single 0 (1 : ℝ)) := hstat trivial
    dsimp [f] at hle; simp at hle; linarith
  exact ⟨f, hllc.isQuasiinvexOn, hnot_invex, fun hp ↦ hnot_invex hp.isInvexOn⟩

/-- Every pseudoinvex function is invex, but need not be invex with respect to the *same* kernel
`η` (`paper1__1___1_.tex`, L346): `cubicPlusLinear1D` (`x₀³ + x₀`) satisfies
`IsPseudoinvexOnWRT Set.univ cubicPlusLinear1D (fun x u ↦ x - u)`, yet fails
`IsInvexAtWRT Set.univ cubicPlusLinear1D u (fun x u ↦ x - u)` at `u = -e₀`. -/
theorem exists_isPseudoinvexOnWRT_not_forall_isInvexAtWRT :
    ∃ (f : EuclideanSpace ℝ (Fin 1) → ℝ)
      (η : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1)),
      IsPseudoinvexOnWRT Set.univ f η ∧
        ¬ ∀ u ∈ Set.univ, IsInvexAtWRT Set.univ f u η := by
  refine ⟨cubicPlusLinear1D, fun x u ↦ x - u, isPseudoinvexOnWRT_iff.2 fun u _ ↦ ?_, ?_⟩
  · refine isPseudoinvexAtWRT_iff.2
      ⟨isLocallyLipschitzAt_of_hasStrictFDerivAt (hasStrictFDerivAt_cubicPlusLinear1D u),
        fun x _ ξ hξ hinner ↦ ?_⟩
    rw [clarkeGradSubdiff_cubicPlusLinear1D, Set.mem_singleton_iff] at hξ; subst hξ
    rw [EuclideanSpace.inner_single_left] at hinner
    simp only [RCLike.conj_to_real, PiLp.sub_apply] at hinner
    have hpos : 0 < 3 * (u 0) ^ 2 + 1 := by nlinarith [sq_nonneg (u 0)]
    have hux : 0 ≤ x 0 - u 0 := by nlinarith
    have hfac : cubicPlusLinear1D x - cubicPlusLinear1D u =
        (x 0 - u 0) * ((x 0 + u 0 / 2) ^ 2 + 3 / 4 * (u 0) ^ 2 + 1) := by
      simp only [cubicPlusLinear1D_def]; ring
    linarith [mul_nonneg hux (by positivity : 0 ≤ (x 0 + u 0 / 2) ^ 2 + 3 / 4 * (u 0) ^ 2 + 1)]
  · intro hall
    let u : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 (-1 : ℝ)
    have hinv := (isInvexAtWRT_iff.1 (hall u trivial)).2 0 trivial
      (EuclideanSpace.single 0 (3 * (u 0) ^ 2 + 1))
      (by rw [clarkeGradSubdiff_cubicPlusLinear1D]; rfl)
    rw [EuclideanSpace.inner_single_left] at hinv
    simp only [RCLike.conj_to_real, PiLp.sub_apply, PiLp.zero_apply,
      cubicPlusLinear1D_def, u, PiLp.single_apply, ↓reduceIte] at hinv
    norm_num at hinv

end ScalarInvexHierarchy

end Papers.arxiv_2603_00125
