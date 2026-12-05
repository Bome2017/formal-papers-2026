module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Krzysztof Urbanowski, "Notes on some
   inequalities, resulting uncertainty relations and correlations", arXiv:2604.12410 (v3),
   https://arxiv.org/abs/2604.12410. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.InnerProductSpace.BuzanoInequality
public import Mathlib.Analysis.Convex.Jensen
public import Mathlib.LinearAlgebra.AffineSpace.Midpoint
public import Mathlib.Topology.Algebra.Module.Basic

import Mathlib.Analysis.Normed.Module.Convex
import TauCeti.Analysis.Convex.Midpoint
import TauCeti.Analysis.Convex.StrictConvexSpace

/-!
# Hilbert-Space and Convexity Inequalities (Section 2 of `arXiv:2604.12410v3`)

This module formalizes all inner-product and convexity inequalities from Section 2 of Krzysztof
Urbanowski, *Notes on some inequalities, resulting uncertainty relations and correlations*
(`arXiv:2604.12410v3`), under standard Lean axioms:

1. **Cauchy--Schwarz and multi-vector products**: two-, three-, four-, and $N$-vector pairwise
   inner-product norm bounds via `InnerProductSpace.prod_norm_inner_le_pow`.
2. **Buzano and Lupu--Schwarz inequalities**: strong and weakened three-vector refinements via
   `PaperLib.Analysis.InnerProductSpace.BuzanoInequality`, together with the direct derivation
   of the weakened Buzano inequality from two Cauchy--Schwarz inequalities.
3. **Convexity, midpoint convexity, and Jensen's inequality**: open-interval convexity criterion,
   continuity + midpoint characterization via `TauCeti.Analysis.Convex.Midpoint`,
   convexity of `x ↦ ‖x‖` and `x ↦ ‖x‖ ^ 2` on arbitrary real seminormed spaces, weighted Jensen
   bounds for `‖·‖` and `‖·‖ ^ 2`, generalized triangle inequality, and the squared-norm sum and
   two-vector bounds.

## Main declarations

- `Papers.«arxiv-2604.12410».cauchySchwarz_norm_inner`,
  `Papers.«arxiv-2604.12410».cauchySchwarz_three_system`,
  `Papers.«arxiv-2604.12410».cauchySchwarz_prod_three`,
  `Papers.«arxiv-2604.12410».cauchySchwarz_prod_four`,
  `Papers.«arxiv-2604.12410».cauchySchwarz_prod_fin`
- `Papers.«arxiv-2604.12410».buzano`, `Papers.«arxiv-2604.12410».lupuSchwarz`,
  `Papers.«arxiv-2604.12410».weakBuzano`,
  `Papers.«arxiv-2604.12410».weakBuzano_of_three_system`,
  `Papers.«arxiv-2604.12410».weakLupuSchwarz`
- `Papers.«arxiv-2604.12410».convexOn_iff_forall_Ioo`,
  `Papers.«arxiv-2604.12410».continuousOn_convexOn_iff_midpoint_paper`,
  `Papers.«arxiv-2604.12410».continuous_convexOn_iff_midpoint_paper`,
  `Papers.«arxiv-2604.12410».convexOn_univ_norm_paper`,
  `Papers.«arxiv-2604.12410».convexOn_univ_norm_sq`
- `Papers.«arxiv-2604.12410».jensen_finset_Ioo`, `Papers.«arxiv-2604.12410».jensen_fin_Ioo`,
  `Papers.«arxiv-2604.12410».jensen_norm_weights`,
  `Papers.«arxiv-2604.12410».jensen_norm_weights_fin`,
  `Papers.«arxiv-2604.12410».jensen_norm_sq_weights`,
  `Papers.«arxiv-2604.12410».jensen_norm_sq_weights_fin`
- `Papers.«arxiv-2604.12410».gen_triangle_ineq`,
  `Papers.«arxiv-2604.12410».jensen_norm_sq_sum`,
  `Papers.«arxiv-2604.12410».jensen_norm_sq_two`

## Source correspondence

- `urba-16-06-2025-1c4.tex` (`arXiv:2604.12410v3`), Section 2:
  - `\label{S}`: `cauchySchwarz_norm_inner`
  - `\label{3S}`: `cauchySchwarz_three_system`
  - `\label{S3}`: `cauchySchwarz_prod_three`
  - `\label{S4}` (`N ≥ 5`): `cauchySchwarz_prod_four`, `cauchySchwarz_prod_fin`
  - `\label{B1}`: `buzano`
  - `\label{Lu1}`: `lupuSchwarz`
  - `\label{B2}`: `weakBuzano`, `weakBuzano_of_three_system`
  - `\label{Lu2}`: `weakLupuSchwarz`
  - `\label{conv}`: `convexOn_iff_forall_Ioo` (with `(1 - α) y` for printed `(1 - α y)`)
  - `\label{mid-con}`: `continuousOn_convexOn_iff_midpoint_paper`,
    `continuous_convexOn_iff_midpoint_paper`, `continuous_convexOn_univ_iff_midpoint`
  - Norm and squared-norm convexity: `convexOn_univ_norm_paper`, `convexOn_univ_norm_sq`
  - `\label{J1}`: `jensen_finset_Ioo`, `jensen_fin_Ioo`
  - `\label{J2}`: `jensen_norm_weights`, `jensen_norm_weights_fin`
  - `\label{J3}`: `jensen_norm_sq_weights`, `jensen_norm_sq_weights_fin`
  - `\label{J2a}`: `gen_triangle_ineq`
  - `\label{J3a}`: `jensen_norm_sq_sum`
  - `\label{J3b}` (line 251): `jensen_norm_sq_two` (see `README.md#formalization-notes` and
    `Papers/arxiv_2604_12410/Errata.lean`).
-/

public section

namespace Papers.arxiv_2604_12410

open scoped InnerProductSpace

section InnerProductInequalities

variable {𝕜 E : Type*} [RCLike 𝕜] [SeminormedAddCommGroup E] [InnerProductSpace 𝕜 E]

/-- **Cauchy--Schwarz inequality** for two vectors in an inner product space over `𝕜`. -/
theorem cauchySchwarz_norm_inner (ψ₁ ψ₂ : E) :
    ‖⟪ψ₁, ψ₂⟫_𝕜‖ ≤ ‖ψ₁‖ * ‖ψ₂‖ :=
  norm_inner_le_norm (𝕜 := 𝕜) ψ₁ ψ₂

/-- System of three pairwise **Cauchy--Schwarz inequalities** for three vectors `ψ₁, ψ₂, ψ₃`. -/
theorem cauchySchwarz_three_system (ψ₁ ψ₂ ψ₃ : E) :
    ‖⟪ψ₁, ψ₂⟫_𝕜‖ ≤ ‖ψ₁‖ * ‖ψ₂‖ ∧
      ‖⟪ψ₂, ψ₃⟫_𝕜‖ ≤ ‖ψ₂‖ * ‖ψ₃‖ ∧
      ‖⟪ψ₁, ψ₃⟫_𝕜‖ ≤ ‖ψ₁‖ * ‖ψ₃‖ :=
  ⟨norm_inner_le_norm (𝕜 := 𝕜) ψ₁ ψ₂,
    norm_inner_le_norm (𝕜 := 𝕜) ψ₂ ψ₃,
    norm_inner_le_norm (𝕜 := 𝕜) ψ₁ ψ₃⟩

/-- Three-vector pairwise Cauchy--Schwarz product bound. -/
theorem cauchySchwarz_prod_three (ψ₁ ψ₂ ψ₃ : E) :
    ‖⟪ψ₁, ψ₂⟫_𝕜‖ * ‖⟪ψ₂, ψ₃⟫_𝕜‖ * ‖⟪ψ₁, ψ₃⟫_𝕜‖ ≤
      ‖ψ₁‖ ^ 2 * ‖ψ₂‖ ^ 2 * ‖ψ₃‖ ^ 2 :=
  InnerProductSpace.prod_norm_inner_three_le (𝕜 := 𝕜) ψ₁ ψ₂ ψ₃

/-- Four-vector pairwise Cauchy--Schwarz product bound. -/
theorem cauchySchwarz_prod_four (ψ₁ ψ₂ ψ₃ ψ₄ : E) :
    ‖⟪ψ₁, ψ₂⟫_𝕜‖ * ‖⟪ψ₁, ψ₃⟫_𝕜‖ * ‖⟪ψ₁, ψ₄⟫_𝕜‖ *
        ‖⟪ψ₂, ψ₃⟫_𝕜‖ * ‖⟪ψ₂, ψ₄⟫_𝕜‖ * ‖⟪ψ₃, ψ₄⟫_𝕜‖ ≤
      ‖ψ₁‖ ^ 3 * ‖ψ₂‖ ^ 3 * ‖ψ₃‖ ^ 3 * ‖ψ₄‖ ^ 3 :=
  InnerProductSpace.prod_norm_inner_four_le (𝕜 := 𝕜) ψ₁ ψ₂ ψ₃ ψ₄

/-- General `n`-vector pairwise Cauchy--Schwarz product bound over all `i < j`. -/
theorem cauchySchwarz_prod_fin {n : ℕ} (ψ : Fin n → E) :
    (∏ i : Fin n, ∏ j ∈ Finset.Ioi i, ‖⟪ψ i, ψ j⟫_𝕜‖) ≤
      ∏ i : Fin n, ‖ψ i‖ ^ (n - 1) :=
  InnerProductSpace.prod_norm_inner_le_pow (𝕜 := 𝕜) ψ

/-- **Buzano's inequality** for three vectors `ψ₁, ψ₂, ψ₃`. -/
theorem buzano (ψ₁ ψ₂ ψ₃ : E) :
    ‖⟪ψ₁, ψ₃⟫_𝕜 * ⟪ψ₃, ψ₂⟫_𝕜‖ ≤
      (1 / 2 : ℝ) * (‖ψ₁‖ * ‖ψ₂‖ + ‖⟪ψ₁, ψ₂⟫_𝕜‖) * ‖ψ₃‖ ^ 2 :=
  InnerProductSpace.buzano_inequality (𝕜 := 𝕜) ψ₁ ψ₂ ψ₃

/-- **Lupu--Schwarz inequality** for three vectors `ψ₁, ψ₂, ψ₃`. -/
theorem lupuSchwarz (ψ₁ ψ₂ ψ₃ : E) :
    ‖ψ₁‖ ^ 2 * ‖⟪ψ₂, ψ₃⟫_𝕜‖ ^ 2 + ‖ψ₂‖ ^ 2 * ‖⟪ψ₃, ψ₁⟫_𝕜‖ ^ 2 +
        ‖ψ₃‖ ^ 2 * ‖⟪ψ₁, ψ₂⟫_𝕜‖ ^ 2 ≤
      ‖ψ₁‖ ^ 2 * ‖ψ₂‖ ^ 2 * ‖ψ₃‖ ^ 2 +
        2 * ‖⟪ψ₁, ψ₂⟫_𝕜 * ⟪ψ₂, ψ₃⟫_𝕜 * ⟪ψ₃, ψ₁⟫_𝕜‖ :=
  InnerProductSpace.lupu_schwarz_inequality (𝕜 := 𝕜) ψ₁ ψ₂ ψ₃

/-- Weakened form of **Buzano's inequality**. -/
theorem weakBuzano (ψ₁ ψ₂ ψ₃ : E) :
    ‖⟪ψ₁, ψ₃⟫_𝕜 * ⟪ψ₃, ψ₂⟫_𝕜‖ ≤ ‖ψ₁‖ * ‖ψ₂‖ * ‖ψ₃‖ ^ 2 :=
  InnerProductSpace.weak_buzano_inequality (𝕜 := 𝕜) ψ₁ ψ₂ ψ₃

/-- Derivation of the weakened Buzano inequality directly by multiplying the second and third
bounds in the three-vector Cauchy--Schwarz system. -/
theorem weakBuzano_of_three_system (ψ₁ ψ₂ ψ₃ : E) :
    ‖⟪ψ₁, ψ₃⟫_𝕜 * ⟪ψ₃, ψ₂⟫_𝕜‖ ≤ ‖ψ₁‖ * ‖ψ₂‖ * ‖ψ₃‖ ^ 2 := by
  obtain ⟨_, h23, h13⟩ := cauchySchwarz_three_system (𝕜 := 𝕜) ψ₁ ψ₂ ψ₃
  have h32 : ‖⟪ψ₃, ψ₂⟫_𝕜‖ ≤ ‖ψ₂‖ * ‖ψ₃‖ := by
    simpa only [norm_inner_symm] using h23
  calc
    ‖⟪ψ₁, ψ₃⟫_𝕜 * ⟪ψ₃, ψ₂⟫_𝕜‖
        = ‖⟪ψ₁, ψ₃⟫_𝕜‖ * ‖⟪ψ₃, ψ₂⟫_𝕜‖ := norm_mul _ _
    _ ≤ (‖ψ₁‖ * ‖ψ₃‖) * (‖ψ₂‖ * ‖ψ₃‖) :=
        mul_le_mul h13 h32 (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))
    _ = ‖ψ₁‖ * ‖ψ₂‖ * ‖ψ₃‖ ^ 2 := by ring

/-- Weakened form of the **Lupu--Schwarz inequality**. -/
theorem weakLupuSchwarz (ψ₁ ψ₂ ψ₃ : E) :
    ‖ψ₁‖ ^ 2 * ‖⟪ψ₂, ψ₃⟫_𝕜‖ ^ 2 + ‖ψ₂‖ ^ 2 * ‖⟪ψ₃, ψ₁⟫_𝕜‖ ^ 2 +
        ‖ψ₃‖ ^ 2 * ‖⟪ψ₁, ψ₂⟫_𝕜‖ ^ 2 ≤
      3 * ‖ψ₁‖ ^ 2 * ‖ψ₂‖ ^ 2 * ‖ψ₃‖ ^ 2 :=
  InnerProductSpace.weak_lupu_schwarz_inequality (𝕜 := 𝕜) ψ₁ ψ₂ ψ₃

end InnerProductInequalities

section ConvexityAndJensen

variable {X : Type*} [AddCommGroup X] [Module ℝ X]

/-- Open-interval characterization of real convexity on a set `s`. -/
theorem convexOn_iff_forall_Ioo {s : Set X} {f : X → ℝ} :
    ConvexOn ℝ s f ↔
      Convex ℝ s ∧
        ∀ x ∈ s, ∀ y ∈ s, ∀ α ∈ Set.Ioo (0 : ℝ) 1,
          f (α • x + (1 - α) • y) ≤ α * f x + (1 - α) * f y := by
  constructor
  · intro hf
    refine ⟨hf.1, fun x hx y hy α hα ↦ ?_⟩
    have hle := hf.2 hx hy hα.1.le (sub_nonneg.mpr hα.2.le) (add_sub_cancel α 1)
    simpa only [smul_eq_mul] using hle
  · rintro ⟨hs, h⟩
    refine ⟨hs, fun x hx y hy a b ha hb hab ↦ ?_⟩
    have hb_eq : b = 1 - a := by linarith
    rcases eq_or_ne a 0 with rfl | ha0
    · simp only [zero_smul, zero_add]
      have hb1 : b = 1 := by linarith
      simp [hb1]
    · rcases eq_or_ne a 1 with rfl | ha1
      · simp only [one_smul, smul_eq_mul, one_mul]
        have hb0 : b = 0 := by linarith
        simp [hb0]
      · have ha_pos : 0 < a := lt_of_le_of_ne ha (Ne.symm ha0)
        have ha_lt : a < 1 := lt_of_le_of_ne (by linarith) ha1
        have hle := h x hx y hy a ⟨ha_pos, ha_lt⟩
        rw [hb_eq]
        simpa only [smul_eq_mul] using hle

/-- On a convex subset `s` of a real topological vector space, a continuous-on function is convex
on `s` if and only if it is midpoint convex on `s`. -/
theorem continuousOn_convexOn_iff_midpoint_paper [TopologicalSpace X] [ContinuousAdd X]
    [ContinuousSMul ℝ X] {s : Set X} {f : X → ℝ} (hs : Convex ℝ s) (hf_cont : ContinuousOn f s) :
    ConvexOn ℝ s f ↔ ∀ x ∈ s, ∀ y ∈ s, f (midpoint ℝ x y) ≤ (f x + f y) / 2 := by
  constructor
  · intro hf x hx y hy
    have hmid := hf.2 hx hy (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num)
    have hpt : (1 / 2 : ℝ) • x + (1 / 2 : ℝ) • y = midpoint ℝ x y := by
      rw [midpoint_eq_smul_add, invOf_eq_inv, smul_add, one_div]
    rw [hpt] at hmid
    simp only [smul_eq_mul] at hmid
    linarith
  · intro hf_mid
    have : ContinuousNeg X :=
      ⟨(continuous_const_smul (-1 : ℝ)).congr (fun x ↦ neg_one_smul ℝ x)⟩
    have : IsTopologicalAddGroup X := IsTopologicalAddGroup.mk
    exact TauCeti.convexOn_of_midpoint hs hf_cont.upperSemicontinuousOn hf_mid

/-- On a convex subset `s` of a real topological vector space, a continuous function is convex on
`s` if and only if it is midpoint convex on `s`. -/
theorem continuous_convexOn_iff_midpoint_paper [TopologicalSpace X] [ContinuousAdd X]
    [ContinuousSMul ℝ X] {s : Set X} {f : X → ℝ} (hs : Convex ℝ s) (hf_cont : Continuous f) :
    ConvexOn ℝ s f ↔ ∀ x ∈ s, ∀ y ∈ s, f (midpoint ℝ x y) ≤ (f x + f y) / 2 :=
  continuousOn_convexOn_iff_midpoint_paper hs hf_cont.continuousOn

/-- Global midpoint characterization of convexity for a continuous function on `X`, with midpoint
written explicitly as `(1 / 2 : ℝ) • (x + y)`. -/
theorem continuous_convexOn_univ_iff_midpoint [TopologicalSpace X] [ContinuousAdd X]
    [ContinuousSMul ℝ X] {f : X → ℝ} (hf_cont : Continuous f) :
    ConvexOn ℝ Set.univ f ↔ ∀ x y : X, f ((1 / 2 : ℝ) • (x + y)) ≤ (f x + f y) / 2 := by
  rw [continuous_convexOn_iff_midpoint_paper convex_univ hf_cont]
  have hmid : ∀ x y : X, midpoint ℝ x y = (1 / 2 : ℝ) • (x + y) := fun x y ↦ by
    rw [midpoint_eq_smul_add, invOf_eq_inv, one_div]
  simp only [Set.mem_univ, forall_const, hmid]

/-- **Jensen's inequality** over a finite index set with strictly unit-interval weights. -/
theorem jensen_finset_Ioo {ι : Type*} {s : Set X} {f : X → ℝ} (hf : ConvexOn ℝ s f)
    {t : Finset ι} {p : ι → ℝ} {φ : ι → X}
    (hp : ∀ i ∈ t, p i ∈ Set.Ioo (0 : ℝ) 1) (hsum : ∑ i ∈ t, p i = 1)
    (hmem : ∀ i ∈ t, φ i ∈ s) :
    f (∑ i ∈ t, p i • φ i) ≤ ∑ i ∈ t, p i * f (φ i) := by
  simpa only [smul_eq_mul] using hf.map_sum_le (fun i hi ↦ (hp i hi).1.le) hsum hmem

/-- **Jensen's inequality** indexed by `Fin n` with strictly unit-interval weights. -/
theorem jensen_fin_Ioo {s : Set X} {f : X → ℝ} (hf : ConvexOn ℝ s f)
    {n : ℕ} {p : Fin n → ℝ} {φ : Fin n → X}
    (hp : ∀ i : Fin n, p i ∈ Set.Ioo (0 : ℝ) 1) (hsum : ∑ i : Fin n, p i = 1)
    (hmem : ∀ i : Fin n, φ i ∈ s) :
    f (∑ i : Fin n, p i • φ i) ≤ ∑ i : Fin n, p i * f (φ i) :=
  jensen_finset_Ioo hf (fun i _ ↦ hp i) hsum (fun i _ ↦ hmem i)

end ConvexityAndJensen

section NormedConvexityAndJensen

variable {X : Type*} [SeminormedAddCommGroup X] [NormedSpace ℝ X]

/-- Convexity of the norm `x ↦ ‖x‖` on the whole space `X`. -/
theorem convexOn_univ_norm_paper : ConvexOn ℝ Set.univ (fun x : X ↦ ‖x‖) :=
  convexOn_univ_norm

/-- Convexity of the squared norm `x ↦ ‖x‖ ^ 2` on the whole space `X`. -/
theorem convexOn_univ_norm_sq : ConvexOn ℝ Set.univ (fun x : X ↦ ‖x‖ ^ 2) := by
  have h : (fun x : X ↦ ‖x‖ ^ (2 : ℝ)) = fun x : X ↦ ‖x‖ ^ (2 : ℕ) :=
    funext fun x ↦ by
      rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  simpa only [h] using TauCeti.convexOn_norm_rpow (E := X) (by norm_num : (1 : ℝ) ≤ 2)

/-- Weighted Jensen inequality for the norm over a `Finset`. -/
theorem jensen_norm_weights {ι : Type*} {t : Finset ι} {p : ι → ℝ} (ψ : ι → X)
    (hp : ∀ i ∈ t, p i ∈ Set.Ioo (0 : ℝ) 1) (hsum : ∑ i ∈ t, p i = 1) :
    ‖∑ i ∈ t, p i • ψ i‖ ≤ ∑ i ∈ t, p i * ‖ψ i‖ :=
  jensen_finset_Ioo (convexOn_univ_norm_paper (X := X)) hp hsum (fun _ _ ↦ Set.mem_univ _)

/-- Weighted Jensen inequality for the norm indexed by `Fin n`. -/
theorem jensen_norm_weights_fin {n : ℕ} {p : Fin n → ℝ} (ψ : Fin n → X)
    (hp : ∀ i : Fin n, p i ∈ Set.Ioo (0 : ℝ) 1) (hsum : ∑ i : Fin n, p i = 1) :
    ‖∑ i : Fin n, p i • ψ i‖ ≤ ∑ i : Fin n, p i * ‖ψ i‖ :=
  jensen_norm_weights ψ (fun i _ ↦ hp i) hsum

/-- Weighted Jensen inequality for the squared norm over a `Finset`. -/
theorem jensen_norm_sq_weights {ι : Type*} {t : Finset ι} {p : ι → ℝ} (ψ : ι → X)
    (hp : ∀ i ∈ t, p i ∈ Set.Ioo (0 : ℝ) 1) (hsum : ∑ i ∈ t, p i = 1) :
    ‖∑ i ∈ t, p i • ψ i‖ ^ 2 ≤ ∑ i ∈ t, p i * ‖ψ i‖ ^ 2 :=
  jensen_finset_Ioo (convexOn_univ_norm_sq (X := X)) hp hsum (fun _ _ ↦ Set.mem_univ _)

/-- Weighted Jensen inequality for the squared norm indexed by `Fin n`. -/
theorem jensen_norm_sq_weights_fin {n : ℕ} {p : Fin n → ℝ} (ψ : Fin n → X)
    (hp : ∀ i : Fin n, p i ∈ Set.Ioo (0 : ℝ) 1) (hsum : ∑ i : Fin n, p i = 1) :
    ‖∑ i : Fin n, p i • ψ i‖ ^ 2 ≤ ∑ i : Fin n, p i * ‖ψ i‖ ^ 2 :=
  jensen_norm_sq_weights ψ (fun i _ ↦ hp i) hsum

/-- **Generalized triangle inequality** for `n ≥ 2` vectors in a real seminormed space,
derived from `jensen_norm_weights` with equal weights `p i = (n : ℝ)⁻¹`. -/
theorem gen_triangle_ineq {n : ℕ} (hn : 2 ≤ n) (ψ : Fin n → X) :
    ‖∑ i : Fin n, ψ i‖ ≤ ∑ i : Fin n, ‖ψ i‖ := by
  have hn_pos : (0 : ℝ) < n := by positivity
  have hn_one : (1 : ℝ) < n := by exact_mod_cast lt_of_lt_of_le (by norm_num : 1 < 2) hn
  have hp : ∀ i ∈ (Finset.univ : Finset (Fin n)), (n : ℝ)⁻¹ ∈ Set.Ioo (0 : ℝ) 1 := by
    intro _ _
    exact ⟨inv_pos.mpr hn_pos, inv_lt_one_of_one_lt₀ hn_one⟩
  have hsum : ∑ _i ∈ (Finset.univ : Finset (Fin n)), (n : ℝ)⁻¹ = 1 := by
    simp [hn_pos.ne']
  have hj := jensen_norm_weights (X := X) (p := fun _ : Fin n ↦ (n : ℝ)⁻¹) ψ hp hsum
  have hlhs : ‖∑ i : Fin n, (n : ℝ)⁻¹ • ψ i‖ = (n : ℝ)⁻¹ * ‖∑ i : Fin n, ψ i‖ := by
    rw [← Finset.smul_sum, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hn_pos.le)]
  have hrhs : ∑ i : Fin n, (n : ℝ)⁻¹ * ‖ψ i‖ = (n : ℝ)⁻¹ * ∑ i : Fin n, ‖ψ i‖ := by
    rw [← Finset.mul_sum]
  rw [hlhs, hrhs] at hj
  exact le_of_mul_le_mul_left hj (inv_pos.mpr hn_pos)

/-- Squared-norm sum inequality `(1 / n) * ‖∑ ψᵢ‖² ≤ ∑ ‖ψᵢ‖²` for `n ≥ 2` vectors, derived
from `jensen_norm_sq_weights` with equal weights `p i = (n : ℝ)⁻¹`. -/
theorem jensen_norm_sq_sum {n : ℕ} (hn : 2 ≤ n) (ψ : Fin n → X) :
    (1 / (n : ℝ)) * ‖∑ i : Fin n, ψ i‖ ^ 2 ≤ ∑ i : Fin n, ‖ψ i‖ ^ 2 := by
  have hn_pos : (0 : ℝ) < n := by positivity
  have hn_one : (1 : ℝ) < n := by exact_mod_cast lt_of_lt_of_le (by norm_num : 1 < 2) hn
  have hp : ∀ i ∈ (Finset.univ : Finset (Fin n)), (n : ℝ)⁻¹ ∈ Set.Ioo (0 : ℝ) 1 := by
    intro _ _
    exact ⟨inv_pos.mpr hn_pos, inv_lt_one_of_one_lt₀ hn_one⟩
  have hsum : ∑ _i ∈ (Finset.univ : Finset (Fin n)), (n : ℝ)⁻¹ = 1 := by
    simp [hn_pos.ne']
  have hj := jensen_norm_sq_weights (X := X) (p := fun _ : Fin n ↦ (n : ℝ)⁻¹) ψ hp hsum
  have hlhs : ‖∑ i : Fin n, (n : ℝ)⁻¹ • ψ i‖ ^ 2 =
      (n : ℝ)⁻¹ * ((1 / (n : ℝ)) * ‖∑ i : Fin n, ψ i‖ ^ 2) := by
    rw [← Finset.smul_sum, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hn_pos.le), mul_pow,
      one_div]
    ring
  have hrhs : ∑ i : Fin n, (n : ℝ)⁻¹ * ‖ψ i‖ ^ 2 = (n : ℝ)⁻¹ * ∑ i : Fin n, ‖ψ i‖ ^ 2 := by
    rw [← Finset.mul_sum]
  rw [hlhs, hrhs] at hj
  exact le_of_mul_le_mul_left hj (inv_pos.mpr hn_pos)

/-- Jensen's inequality for the squared norm of two vectors (the triangle inequality of the
second kind), obtained from `jensen_norm_sq_sum` at `n = 2`. -/
theorem jensen_norm_sq_two (ψ₁ ψ₂ : X) :
    (1 / 2 : ℝ) * ‖ψ₁ + ψ₂‖ ^ 2 ≤ ‖ψ₁‖ ^ 2 + ‖ψ₂‖ ^ 2 := by
  have h := jensen_norm_sq_sum (n := 2) (by norm_num) ![ψ₁, ψ₂]
  simpa [Fin.sum_univ_two] using h

end NormedConvexityAndJensen

end Papers.arxiv_2604_12410
