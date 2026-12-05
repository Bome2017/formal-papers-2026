/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Isabeau Birindelli, Ariela Briani, Hitoshi
   Ishii, "Fully nonlinear elliptic PDEs in thin domains with oblique-Dirichlet mixed boundary
   conditions", arXiv:2604.05578v1, https://arxiv.org/abs/2604.05578v1, DOI:
   https://doi.org/10.3934/dcds.2026137. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2604_05578.CoordinateDiffeomorphism

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.ImplicitContDiff
import Mathlib.Analysis.Calculus.TangentCone.Real
import Mathlib.Topology.Order.IntermediateValue
import TauCeti.Analysis.Calculus.BumpFunction.Cutoff

/-!
# Implicit Boundary Graphs in Straightened Coordinates

Formalizes the implicit boundary graph construction `g_ε^±` for the straightened top and bottom
boundaries `Σ_ε^± = P⁻¹(Γ_ε^±)` from Section 6, Step 2 (`Lemmas s2.lem2` and `s2.lem3`) of
`arXiv:2604.05578`, together with the joint strict-separator estimate required in Step 3.

## Main declarations

* `Papers.«arxiv-2604.05578».exists_norm_le_and_fderiv_le_of_hasCompactSupport_one`,
  `Papers.«arxiv-2604.05578».exists_contDiff_one_extension_with_bounds`: global `C^1` compactly
  supported cutoff extension agreeing with a `C^1` function on an open neighborhood of `closure Ω`
  with uniform bounds up to first order.
* `Papers.«arxiv-2604.05578».implicitGraphObjective`, `Papers.«arxiv-2604.05578».implicitGraph`,
  `Papers.«arxiv-2604.05578».existsUnique_implicitGraphObjective_eq_zero`,
  `Papers.«arxiv-2604.05578».abs_implicitGraph_sub_le`,
  `Papers.«arxiv-2604.05578».implicitGraph_lt_iff`,
  `Papers.«arxiv-2604.05578».implicitGraph_gt_iff`,
  `Papers.«arxiv-2604.05578».contDiff_implicitGraph`,
  `Papers.«arxiv-2604.05578».exists_implicitGraph_contDiff_one`: unique `C^1` implicit solution
  `g_ε(z)` to `y = ε g(z + y • γ(z))`, quadratic approximation `|g_ε(z) - ε g(z)| ≤ C ε²`,
  sign/inequality equivalences across `P(z, y) = (x, y)`, and `C^m` regularity (`1 ≤ m`).
* `Papers.«arxiv-2604.05578».exists_implicitBoundaryGraphs_pair`: joint construction of
  `g_ε^-, g_ε^+ ∈ C^1(ℝ^N)` from `IsHeightRegularity` and propagation of a strict separator `h`
  (`g^- < h < g^+` on `closure Ω`) to `g_ε^- + δ_g ε ≤ ε h ≤ g_ε^+ - δ_g ε`.
* `Papers.«arxiv-2604.05578».not_contDiff_two_implicitGraph_witness`: counterexample showing that
  under `\eqref{h.8}` (`g^± ∈ C^1`), `g_ε^±` is `C^1` rather than `C^2`.

## Source correspondence

Corresponds to `Ver20bliqueDirchletJanuary2026DCDS.tex`:
* Section 6, Step 2 (`Lemmas \ref{s2.lem2}` and `\ref{s2.lem3}`): implicit graph representation
  `y = g_ε^±(z)` of `Σ_ε^± = P⁻¹(Γ_ε^±)`, `O(ε²)` error bound, and order equivalence across `P`.
* Section 6, Step 3 (`\eqref{s3.1}`–`\eqref{s3.7}`): strict separation
  `min { g_ε^+ - ε h, ε h - g_ε^- } ≥ δ_g ε` on `closure Ω`.
-/

public section

noncomputable section

namespace Papers.arxiv_2604_05578

open Filter InnerProductSpace Metric Set Topology

/-! ### Section 1: Global `C^1` Cutoff Extensions with Uniform First-Order Bounds -/

section GlobalC1Extension

/-- A compactly supported `C^1` function on `SpatialVec N` admits a uniform nonnegative bound on
its value and first Fréchet derivative. -/
theorem exists_norm_le_and_fderiv_le_of_hasCompactSupport_one {N : ℕ} {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] {f : SpatialVec N → F}
    (hf : ContDiff ℝ 1 f) (hcpt : HasCompactSupport f) :
    ∃ M : ℝ, 0 ≤ M ∧ (∀ x, ‖f x‖ ≤ M) ∧ (∀ x, ‖fderiv ℝ f x‖ ≤ M) := by
  obtain ⟨C₀, hC₀⟩ := hf.continuous.norm.bddAbove_range_of_hasCompactSupport hcpt.norm
  obtain ⟨C₁, hC₁⟩ := (hf.continuous_fderiv (by norm_num)).norm.bddAbove_range_of_hasCompactSupport
    (hcpt.fderiv ℝ).norm
  refine ⟨max 0 (max C₀ C₁), le_max_left _ _, fun x ↦ ?_, fun x ↦ ?_⟩
  · exact (hC₀ ⟨x, rfl⟩).trans ((le_max_left _ _).trans (le_max_right _ _))
  · exact (hC₁ ⟨x, rfl⟩).trans ((le_max_right _ _).trans (le_max_right _ _))

/-- Global `C^1` compactly supported extension of a function `f ∈ C^1(closure Ω, F)` over a
bounded set `Ω ⊆ ℝ^N`, agreeing with `f` on an open neighborhood of `closure Ω` and bounded
uniformly up to first order on all of `ℝ^N`. -/
theorem exists_contDiff_one_extension_with_bounds {N : ℕ} {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] {Ω : Set (SpatialVec N)}
    (hΩ : Bornology.IsBounded Ω) {f : SpatialVec N → F}
    (hf : IsContDiffOnClosure 1 f (closure Ω)) :
    ∃ fExt : SpatialVec N → F, ContDiff ℝ 1 fExt ∧
      (∃ V : Set (SpatialVec N), IsOpen V ∧ closure Ω ⊆ V ∧ ∀ x ∈ V, fExt x = f x) ∧
      ∃ M : ℝ, 0 ≤ M ∧ (∀ x, ‖fExt x‖ ≤ M) ∧ (∀ x, ‖fderiv ℝ fExt x‖ ≤ M) := by
  obtain ⟨U, hU, hKU, hfU⟩ := isContDiffOnClosure_iff.mp hf
  obtain ⟨ψ, hψ, -, hψV, hψcpt, hψU⟩ :=
    IsCompact.exists_contDiff_cutoff hΩ.isCompact_closure hU hKU
  let fExt : SpatialVec N → F := fun x ↦ ψ x • f x
  have hfExt_cd : ContDiff ℝ 1 fExt :=
    hfU.contDiff_smul_of_tsupport_subset hU ((hψ.of_le (by simp)).contDiffOn) hψU
  have hfExt_cpt : HasCompactSupport fExt :=
    hψcpt.mono fun x hx ↦ by
      simp only [fExt, Function.mem_support, ne_eq] at hx ⊢
      exact fun h0 ↦ hx (by simp [h0])
  obtain ⟨M, hM0, hM₀, hM₁⟩ :=
    exists_norm_le_and_fderiv_le_of_hasCompactSupport_one hfExt_cd hfExt_cpt
  refine ⟨fExt, hfExt_cd, ⟨interior (ψ ⁻¹' {1}), isOpen_interior, hψV, fun x hx ↦ ?_⟩,
    M, hM0, hM₀, hM₁⟩
  have hψ1 : ψ x = 1 := interior_subset hx
  simp [fExt, hψ1]

end GlobalC1Extension

/-! ### Section 2: Implicit Boundary Graph `g_ε(z)` and `C^1` / `C^2` Regularity -/

section ImplicitBoundaryGraph

/-- Scalar objective `f(y; z, ε) = y - ε g(z + y • γ(z))` whose unique root `y = g_ε(z)` defines
the straightened boundary graph `Σ_ε = P⁻¹(Γ_ε)`. -/
def implicitGraphObjective {N : ℕ} (g : SpatialVec N → ℝ) (γ : SpatialVec N → SpatialVec N)
    (ε : ℝ) (z : SpatialVec N) (y : ℝ) : ℝ :=
  y - ε * g (z + y • γ z)

/-- Unfolding equality for `implicitGraphObjective`. -/
theorem implicitGraphObjective_def {N : ℕ} (g : SpatialVec N → ℝ)
    (γ : SpatialVec N → SpatialVec N) (ε : ℝ) (z : SpatialVec N) (y : ℝ) :
    implicitGraphObjective g γ ε z y = y - ε * g (z + y • γ z) := by
  rw [implicitGraphObjective]

@[simp, grind =]
theorem implicitGraphObjective_apply {N : ℕ} (g : SpatialVec N → ℝ)
    (γ : SpatialVec N → SpatialVec N) (ε : ℝ) (z : SpatialVec N) (y : ℝ) :
    implicitGraphObjective g γ ε z y = y - ε * g (z + y • γ z) := by
  rw [implicitGraphObjective]

/-- Implicit boundary graph function `g_ε(z)` solving `y = ε g(z + y • γ(z))` (and `0` if no
solution exists). -/
def implicitGraph {N : ℕ} (g : SpatialVec N → ℝ) (γ : SpatialVec N → SpatialVec N)
    (ε : ℝ) (z : SpatialVec N) : ℝ := by
  classical
  exact if h : ∃ y : ℝ, y = ε * g (z + y • γ z) then Classical.choose h else 0

/-- Unfolding equality for `implicitGraph`. -/
theorem implicitGraph_def {N : ℕ} (g : SpatialVec N → ℝ) (γ : SpatialVec N → SpatialVec N)
    (ε : ℝ) : implicitGraph g γ ε = fun z : SpatialVec N ↦ by
      classical
      exact if h : ∃ y : ℝ, y = ε * g (z + y • γ z) then Classical.choose h else 0 := by
  ext z; rw [implicitGraph]

private theorem hasDerivAt_implicitGraphObjective {N : ℕ} {g : SpatialVec N → ℝ}
    (hg : Differentiable ℝ g) (γ : SpatialVec N → SpatialVec N) (ε : ℝ) (z : SpatialVec N)
    (y : ℝ) :
    HasDerivAt (implicitGraphObjective g γ ε z)
      (1 - ε * (fderiv ℝ g (z + y • γ z)) (γ z)) y := by
  have h1 : HasDerivAt (fun t : ℝ ↦ z + t • γ z) (γ z) y := by
    simpa using ((hasDerivAt_id y).smul_const (γ z)).const_add z
  have h2 : HasDerivAt (fun t : ℝ ↦ g (z + t • γ z))
      ((fderiv ℝ g (z + y • γ z)) (γ z)) y :=
    (hg (z + y • γ z)).hasFDerivAt.comp_hasDerivAt y h1
  have h3 := (hasDerivAt_id y).sub (h2.const_mul ε)
  convert h3 using 1
  ext t; simp [implicitGraphObjective_apply]

private theorem half_le_deriv_implicitGraphObjective {N : ℕ} {g : SpatialVec N → ℝ}
    {γ : SpatialVec N → SpatialVec N} {M_g M_γ ε : ℝ}
    (hM_g₁ : ∀ x, ‖fderiv ℝ g x‖ ≤ M_g) (hM_γ₀ : ∀ x, ‖γ x‖ ≤ M_γ)
    (hsmall : |ε| * M_g * M_γ ≤ 1 / 2) (z : SpatialVec N) (y : ℝ) :
    1 / 2 ≤ 1 - ε * (fderiv ℝ g (z + y • γ z)) (γ z) := by
  have hMg0 : 0 ≤ M_g := (norm_nonneg _).trans (hM_g₁ 0)
  have hMγ0 : 0 ≤ M_γ := (norm_nonneg _).trans (hM_γ₀ 0)
  have habs : |ε * (fderiv ℝ g (z + y • γ z)) (γ z)| ≤ 1 / 2 := by
    rw [abs_mul, ← Real.norm_eq_abs]
    calc |ε| * ‖(fderiv ℝ g (z + y • γ z)) (γ z)‖
      _ ≤ |ε| * (‖fderiv ℝ g (z + y • γ z)‖ * ‖γ z‖) :=
          mul_le_mul_of_nonneg_left ((fderiv ℝ g _).le_opNorm _) (abs_nonneg ε)
      _ ≤ |ε| * (M_g * M_γ) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul (hM_g₁ _) (hM_γ₀ z) (norm_nonneg _) hMg0) (abs_nonneg ε)
      _ = |ε| * M_g * M_γ := by ring
      _ ≤ 1 / 2 := hsmall
  linarith [(abs_le.mp habs).2]

private theorem strictMono_implicitGraphObjective {N : ℕ} {g : SpatialVec N → ℝ}
    (hg : Differentiable ℝ g) {γ : SpatialVec N → SpatialVec N} {M_g M_γ ε : ℝ}
    (hM_g₁ : ∀ x, ‖fderiv ℝ g x‖ ≤ M_g) (hM_γ₀ : ∀ x, ‖γ x‖ ≤ M_γ)
    (hsmall : |ε| * M_g * M_γ ≤ 1 / 2) (z : SpatialVec N) :
    StrictMono (implicitGraphObjective g γ ε z) :=
  strictMono_of_hasDerivAt_pos (hasDerivAt_implicitGraphObjective hg γ ε z) fun y ↦
    lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1 / 2)
      (half_le_deriv_implicitGraphObjective hM_g₁ hM_γ₀ hsmall z y)

/-- Existence and global uniqueness in `ℝ` (with localization in `[-r, r]`) of the implicit
boundary height `y = ε g(z + y • γ(z))`. -/
theorem existsUnique_implicitGraphObjective_eq_zero {N : ℕ} {g : SpatialVec N → ℝ}
    (hg : Differentiable ℝ g) {γ : SpatialVec N → SpatialVec N} {M_g M_γ r ε : ℝ}
    (hr : 0 < r) (hM_g₀ : ∀ x, |g x| ≤ M_g) (hM_g₁ : ∀ x, ‖fderiv ℝ g x‖ ≤ M_g)
    (hM_γ₀ : ∀ x, ‖γ x‖ ≤ M_γ) (hε_r : |ε| * M_g ≤ r) (hsmall : |ε| * M_g * M_γ ≤ 1 / 2)
    (z : SpatialVec N) :
    ∃! y : ℝ, y = ε * g (z + y • γ z) := by
  have hmono := strictMono_implicitGraphObjective hg hM_g₁ hM_γ₀ hsmall z
  have hcont : Continuous (implicitGraphObjective g γ ε z) :=
    continuous_iff_continuousAt.mpr fun y ↦
      (hasDerivAt_implicitGraphObjective hg γ ε z y).continuousAt
  have hleft : implicitGraphObjective g γ ε z (-r) ≤ 0 := by
    rw [implicitGraphObjective_apply]
    have hb : |ε * g (z + (-r) • γ z)| ≤ |ε| * M_g := by
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left (hM_g₀ _) (abs_nonneg ε)
    linarith [(abs_le.mp hb).1]
  have hright : 0 ≤ implicitGraphObjective g γ ε z r := by
    rw [implicitGraphObjective_apply]
    have hb : |ε * g (z + r • γ z)| ≤ |ε| * M_g := by
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left (hM_g₀ _) (abs_nonneg ε)
    linarith [(abs_le.mp hb).2]
  have hmem : (0 : ℝ) ∈ Icc (implicitGraphObjective g γ ε z (-r))
      (implicitGraphObjective g γ ε z r) := ⟨hleft, hright⟩
  obtain ⟨y₀, -, hy₀⟩ := intermediate_value_Icc (by linarith : -r ≤ r) hcont.continuousOn hmem
  refine ⟨y₀, sub_eq_zero.mp hy₀, fun y hy ↦ hmono.injective ?_⟩
  rw [hy₀, implicitGraphObjective_apply, sub_eq_zero.mpr hy]

/-- Fixed-point equation `g_ε(z) = ε g(z + g_ε(z) • γ(z))`. -/
theorem implicitGraph_eq_self {N : ℕ} {g : SpatialVec N → ℝ}
    (hg : Differentiable ℝ g) {γ : SpatialVec N → SpatialVec N} {M_g M_γ r ε : ℝ}
    (hr : 0 < r) (hM_g₀ : ∀ x, |g x| ≤ M_g) (hM_g₁ : ∀ x, ‖fderiv ℝ g x‖ ≤ M_g)
    (hM_γ₀ : ∀ x, ‖γ x‖ ≤ M_γ) (hε_r : |ε| * M_g ≤ r) (hsmall : |ε| * M_g * M_γ ≤ 1 / 2)
    (z : SpatialVec N) :
    implicitGraph g γ ε z = ε * g (z + implicitGraph g γ ε z • γ z) := by
  classical
  obtain ⟨y₀, hy₀, -⟩ := existsUnique_implicitGraphObjective_eq_zero hg hr hM_g₀ hM_g₁ hM_γ₀
    hε_r hsmall z
  have hex : ∃ y : ℝ, y = ε * g (z + y • γ z) := ⟨y₀, hy₀⟩
  rw [implicitGraph, dite_eq_left hex]
  exact Classical.choose_spec hex

/-- Global uniqueness: any `y : ℝ` solving `y = ε g(z + y • γ(z))` equals
`implicitGraph g γ ε z`. -/
theorem implicitGraph_unique {N : ℕ} {g : SpatialVec N → ℝ}
    (hg : Differentiable ℝ g) {γ : SpatialVec N → SpatialVec N} {M_g M_γ r ε : ℝ}
    (hr : 0 < r) (hM_g₀ : ∀ x, |g x| ≤ M_g) (hM_g₁ : ∀ x, ‖fderiv ℝ g x‖ ≤ M_g)
    (hM_γ₀ : ∀ x, ‖γ x‖ ≤ M_γ) (hε_r : |ε| * M_g ≤ r) (hsmall : |ε| * M_g * M_γ ≤ 1 / 2)
    {z : SpatialVec N} {y : ℝ} (hy : y = ε * g (z + y • γ z)) :
    y = implicitGraph g γ ε z := by
  obtain ⟨_, _, huniq⟩ := existsUnique_implicitGraphObjective_eq_zero hg hr hM_g₀ hM_g₁ hM_γ₀
    hε_r hsmall z
  exact (huniq y hy).trans
    (huniq _ (implicitGraph_eq_self hg hr hM_g₀ hM_g₁ hM_γ₀ hε_r hsmall z)).symm

/-- Linear bound `|g_ε(z)| ≤ |ε| * M_g`. -/
theorem abs_implicitGraph_le {N : ℕ} {g : SpatialVec N → ℝ}
    (hg : Differentiable ℝ g) {γ : SpatialVec N → SpatialVec N} {M_g M_γ r ε : ℝ}
    (hr : 0 < r) (hM_g₀ : ∀ x, |g x| ≤ M_g) (hM_g₁ : ∀ x, ‖fderiv ℝ g x‖ ≤ M_g)
    (hM_γ₀ : ∀ x, ‖γ x‖ ≤ M_γ) (hε_r : |ε| * M_g ≤ r) (hsmall : |ε| * M_g * M_γ ≤ 1 / 2)
    (z : SpatialVec N) : |implicitGraph g γ ε z| ≤ |ε| * M_g := by
  rw [implicitGraph_eq_self hg hr hM_g₀ hM_g₁ hM_γ₀ hε_r hsmall z, abs_mul]
  exact mul_le_mul_of_nonneg_left (hM_g₀ _) (abs_nonneg ε)

/-- Localization `g_ε(z) ∈ [-r, r]`. -/
theorem implicitGraph_mem_Icc {N : ℕ} {g : SpatialVec N → ℝ}
    (hg : Differentiable ℝ g) {γ : SpatialVec N → SpatialVec N} {M_g M_γ r ε : ℝ}
    (hr : 0 < r) (hM_g₀ : ∀ x, |g x| ≤ M_g) (hM_g₁ : ∀ x, ‖fderiv ℝ g x‖ ≤ M_g)
    (hM_γ₀ : ∀ x, ‖γ x‖ ≤ M_γ) (hε_r : |ε| * M_g ≤ r) (hsmall : |ε| * M_g * M_γ ≤ 1 / 2)
    (z : SpatialVec N) : implicitGraph g γ ε z ∈ Icc (-r) r :=
  abs_le.mp ((abs_implicitGraph_le hg hr hM_g₀ hM_g₁ hM_γ₀ hε_r hsmall z).trans hε_r)

/-- Quadratic approximation bound `|g_ε(z) - ε g(z)| ≤ M_g * M_γ * M_g * ε ^ 2` from
`Lemmas s2.lem2` and `s2.lem3`. -/
theorem abs_implicitGraph_sub_le {N : ℕ} {g : SpatialVec N → ℝ}
    (hg : Differentiable ℝ g) {γ : SpatialVec N → SpatialVec N} {M_g M_γ r ε : ℝ}
    (hr : 0 < r) (hM_g₀ : ∀ x, |g x| ≤ M_g) (hM_g₁ : ∀ x, ‖fderiv ℝ g x‖ ≤ M_g)
    (hM_γ₀ : ∀ x, ‖γ x‖ ≤ M_γ) (hε_r : |ε| * M_g ≤ r) (hsmall : |ε| * M_g * M_γ ≤ 1 / 2)
    (z : SpatialVec N) : |implicitGraph g γ ε z - ε * g z| ≤ M_g * M_γ * M_g * ε ^ 2 := by
  have hMg0 : 0 ≤ M_g := (norm_nonneg _).trans (hM_g₁ 0)
  set y := implicitGraph g γ ε z
  have hy_eq : y = ε * g (z + y • γ z) :=
    implicitGraph_eq_self hg hr hM_g₀ hM_g₁ hM_γ₀ hε_r hsmall z
  have hy_abs : |y| ≤ |ε| * M_g := abs_implicitGraph_le hg hr hM_g₀ hM_g₁ hM_γ₀ hε_r hsmall z
  have hdiff : y - ε * g z = ε * (g (z + y • γ z) - g z) := by
    conv_lhs => rw [hy_eq]
    ring
  have hlip : |g (z + y • γ z) - g z| ≤ M_g * ‖y • γ z‖ := by
    rw [← Real.norm_eq_abs]
    simpa [add_sub_cancel_left] using convex_univ.norm_image_sub_le_of_norm_fderiv_le
      (fun w _ ↦ hg w) (fun w _ ↦ hM_g₁ w) (mem_univ z) (mem_univ (z + y • γ z))
  have hstep : ‖y • γ z‖ ≤ |ε| * M_g * M_γ := by
    rw [norm_smul, Real.norm_eq_abs]
    exact mul_le_mul hy_abs (hM_γ₀ z) (norm_nonneg _) (mul_nonneg (abs_nonneg ε) hMg0)
  rw [hdiff, abs_mul]
  calc |ε| * |g (z + y • γ z) - g z|
    _ ≤ |ε| * (M_g * ‖y • γ z‖) := mul_le_mul_of_nonneg_left hlip (abs_nonneg ε)
    _ ≤ |ε| * (M_g * (|ε| * M_g * M_γ)) := by gcongr
    _ = M_g * M_γ * M_g * (|ε| * |ε|) := by ring
    _ = M_g * M_γ * M_g * ε ^ 2 := by rw [← sq, sq_abs]

private theorem implicitGraphObjective_at_graph {N : ℕ} {g : SpatialVec N → ℝ}
    (hg : Differentiable ℝ g) {γ : SpatialVec N → SpatialVec N} {M_g M_γ r ε : ℝ}
    (hr : 0 < r) (hM_g₀ : ∀ x, |g x| ≤ M_g) (hM_g₁ : ∀ x, ‖fderiv ℝ g x‖ ≤ M_g)
    (hM_γ₀ : ∀ x, ‖γ x‖ ≤ M_γ) (hε_r : |ε| * M_g ≤ r) (hsmall : |ε| * M_g * M_γ ≤ 1 / 2)
    (z : SpatialVec N) : implicitGraphObjective g γ ε z (implicitGraph g γ ε z) = 0 := by
  rw [implicitGraphObjective_apply]
  exact sub_eq_zero.mpr (implicitGraph_eq_self hg hr hM_g₀ hM_g₁ hM_γ₀ hε_r hsmall z)

/-- Strict upper-inequality equivalence `y < ε g(x) ↔ y < g_ε(z)` whenever `x = z + y • γ(z)`. -/
theorem implicitGraph_lt_iff {N : ℕ} {g : SpatialVec N → ℝ}
    (hg : Differentiable ℝ g) {γ : SpatialVec N → SpatialVec N} {M_g M_γ r ε : ℝ}
    (hr : 0 < r) (hM_g₀ : ∀ x, |g x| ≤ M_g) (hM_g₁ : ∀ x, ‖fderiv ℝ g x‖ ≤ M_g)
    (hM_γ₀ : ∀ x, ‖γ x‖ ≤ M_γ) (hε_r : |ε| * M_g ≤ r) (hsmall : |ε| * M_g * M_γ ≤ 1 / 2)
    {z x : SpatialVec N} {y : ℝ} (hx : x = z + y • γ z) :
    y < ε * g x ↔ y < implicitGraph g γ ε z := by
  have hmono := strictMono_implicitGraphObjective hg hM_g₁ hM_γ₀ hsmall z
  have h0 := implicitGraphObjective_at_graph hg hr hM_g₀ hM_g₁ hM_γ₀ hε_r hsmall z
  rw [hx, ← sub_lt_zero, ← implicitGraphObjective_apply, ← h0, hmono.lt_iff_lt]

/-- Strict lower-inequality equivalence `y > ε g(x) ↔ y > g_ε(z)` whenever `x = z + y • γ(z)`. -/
theorem implicitGraph_gt_iff {N : ℕ} {g : SpatialVec N → ℝ}
    (hg : Differentiable ℝ g) {γ : SpatialVec N → SpatialVec N} {M_g M_γ r ε : ℝ}
    (hr : 0 < r) (hM_g₀ : ∀ x, |g x| ≤ M_g) (hM_g₁ : ∀ x, ‖fderiv ℝ g x‖ ≤ M_g)
    (hM_γ₀ : ∀ x, ‖γ x‖ ≤ M_γ) (hε_r : |ε| * M_g ≤ r) (hsmall : |ε| * M_g * M_γ ≤ 1 / 2)
    {z x : SpatialVec N} {y : ℝ} (hx : x = z + y • γ z) :
    ε * g x < y ↔ implicitGraph g γ ε z < y := by
  have hmono := strictMono_implicitGraphObjective hg hM_g₁ hM_γ₀ hsmall z
  have h0 := implicitGraphObjective_at_graph hg hr hM_g₀ hM_g₁ hM_γ₀ hε_r hsmall z
  rw [hx, ← sub_pos, ← implicitGraphObjective_apply, ← h0, hmono.lt_iff_lt]

/-- Graph equality equivalence `y = ε g(x) ↔ y = g_ε(z)` whenever `x = z + y • γ(z)`. -/
theorem implicitGraph_eq_iff {N : ℕ} {g : SpatialVec N → ℝ}
    (hg : Differentiable ℝ g) {γ : SpatialVec N → SpatialVec N} {M_g M_γ r ε : ℝ}
    (hr : 0 < r) (hM_g₀ : ∀ x, |g x| ≤ M_g) (hM_g₁ : ∀ x, ‖fderiv ℝ g x‖ ≤ M_g)
    (hM_γ₀ : ∀ x, ‖γ x‖ ≤ M_γ) (hε_r : |ε| * M_g ≤ r) (hsmall : |ε| * M_g * M_γ ≤ 1 / 2)
    {z x : SpatialVec N} {y : ℝ} (hx : x = z + y • γ z) :
    y = ε * g x ↔ y = implicitGraph g γ ε z := by
  refine ⟨fun h ↦ implicitGraph_unique hg hr hM_g₀ hM_g₁ hM_γ₀ hε_r hsmall (hx ▸ h), fun h ↦ ?_⟩
  rw [hx, h]
  exact implicitGraph_eq_self hg hr hM_g₀ hM_g₁ hM_γ₀ hε_r hsmall z

/-- Non-strict upper-inequality equivalence `y ≤ ε g(x) ↔ y ≤ g_ε(z)` when `x = z + y • γ(z)`. -/
theorem implicitGraph_le_iff {N : ℕ} {g : SpatialVec N → ℝ}
    (hg : Differentiable ℝ g) {γ : SpatialVec N → SpatialVec N} {M_g M_γ r ε : ℝ}
    (hr : 0 < r) (hM_g₀ : ∀ x, |g x| ≤ M_g) (hM_g₁ : ∀ x, ‖fderiv ℝ g x‖ ≤ M_g)
    (hM_γ₀ : ∀ x, ‖γ x‖ ≤ M_γ) (hε_r : |ε| * M_g ≤ r) (hsmall : |ε| * M_g * M_γ ≤ 1 / 2)
    {z x : SpatialVec N} {y : ℝ} (hx : x = z + y • γ z) :
    y ≤ ε * g x ↔ y ≤ implicitGraph g γ ε z := by
  rw [← not_lt, implicitGraph_gt_iff hg hr hM_g₀ hM_g₁ hM_γ₀ hε_r hsmall hx, not_lt]

/-- Non-strict lower-inequality equivalence `ε g(x) ≤ y ↔ g_ε(z) ≤ y` when `x = z + y • γ(z)`. -/
theorem implicitGraph_ge_iff {N : ℕ} {g : SpatialVec N → ℝ}
    (hg : Differentiable ℝ g) {γ : SpatialVec N → SpatialVec N} {M_g M_γ r ε : ℝ}
    (hr : 0 < r) (hM_g₀ : ∀ x, |g x| ≤ M_g) (hM_g₁ : ∀ x, ‖fderiv ℝ g x‖ ≤ M_g)
    (hM_γ₀ : ∀ x, ‖γ x‖ ≤ M_γ) (hε_r : |ε| * M_g ≤ r) (hsmall : |ε| * M_g * M_γ ≤ 1 / 2)
    {z x : SpatialVec N} {y : ℝ} (hx : x = z + y • γ z) :
    ε * g x ≤ y ↔ implicitGraph g γ ε z ≤ y := by
  rw [← not_lt, implicitGraph_lt_iff hg hr hM_g₀ hM_g₁ hM_γ₀ hε_r hsmall hx, not_lt]

/-- Sign/inequality equivalences expressed directly in terms of `Q = coordUntwistMap γ r₀` on
`|y| ≤ r₀` (`Lemmas s2.lem2` and `s2.lem3`). -/
theorem implicitGraph_iff_of_coordUntwistMap {N : ℕ} {g : SpatialVec N → ℝ}
    (hg : Differentiable ℝ g) {γ : SpatialVec N → SpatialVec N} (hγ : Differentiable ℝ γ)
    {M_g M_γ r₀ r ε : ℝ} (hr : 0 < r) (hM_g₀ : ∀ x, |g x| ≤ M_g)
    (hM_g₁ : ∀ x, ‖fderiv ℝ g x‖ ≤ M_g) (hM_γ₀ : ∀ x, ‖γ x‖ ≤ M_γ)
    (hM_γ₁ : ∀ x, ‖fderiv ℝ γ x‖ ≤ M_γ) (hr₀ : r₀ * M_γ ≤ 1 / 2)
    (hε_r : |ε| * M_g ≤ r) (hsmall : |ε| * M_g * M_γ ≤ 1 / 2)
    {x : SpatialVec N} {y : ℝ} (hy : |y| ≤ r₀) :
    let z := (coordUntwistMap γ r₀ (rowVecToThin x y)).fst
    (y < ε * g x ↔ y < implicitGraph g γ ε z) ∧
    (ε * g x < y ↔ implicitGraph g γ ε z < y) ∧
    (y = ε * g x ↔ y = implicitGraph g γ ε z) := by
  intro z
  have hy_snd : |(rowVecToThin x y).snd| ≤ r₀ := by rw [rowVecToThin_apply]; simpa using hy
  have hPQ := coordTwistMap_coordUntwistMap hγ hM_γ₁ hr₀ hy_snd
  have hx_eq : x = z + y • γ z := by
    have hfst := congrArg (fun p : ThinVec N ↦ p.fst) hPQ
    have hsnd := coordUntwistMap_snd γ r₀ (rowVecToThin x y)
    rw [coordTwistMap_fst] at hfst
    have hy_eq : (coordUntwistMap γ r₀ (rowVecToThin x y)).snd = y := by
      rw [hsnd, rowVecToThin_apply]; rfl
    have hxfst : (rowVecToThin x y).fst = x := by rw [rowVecToThin_apply]; rfl
    rw [hxfst, hy_eq] at hfst
    exact hfst.symm
  exact ⟨implicitGraph_lt_iff hg hr hM_g₀ hM_g₁ hM_γ₀ hε_r hsmall hx_eq,
    implicitGraph_gt_iff hg hr hM_g₀ hM_g₁ hM_γ₀ hε_r hsmall hx_eq,
    implicitGraph_eq_iff hg hr hM_g₀ hM_g₁ hM_γ₀ hε_r hsmall hx_eq⟩

private theorem contDiff_implicitGraphObjective_prod {N : ℕ} {m : WithTop ℕ∞}
    {g : SpatialVec N → ℝ} (hg : ContDiff ℝ m g) {γ : SpatialVec N → SpatialVec N}
    (hγ : ContDiff ℝ m γ) (ε : ℝ) :
    ContDiff ℝ m (fun p : SpatialVec N × ℝ ↦ implicitGraphObjective g γ ε p.1 p.2) := by
  have h1 : ContDiff ℝ m (fun p : SpatialVec N × ℝ ↦ p.1) :=
    (ContinuousLinearMap.fst ℝ (SpatialVec N) ℝ).contDiff
  have h2 : ContDiff ℝ m (fun p : SpatialVec N × ℝ ↦ p.2) :=
    (ContinuousLinearMap.snd ℝ (SpatialVec N) ℝ).contDiff
  simpa [implicitGraphObjective_apply] using h2.sub
    (contDiff_const.mul (hg.comp (h1.add (h2.smul (hγ.comp h1)))))

private theorem isInvertible_real_clm_of_apply_one_ne_zero (L : ℝ →L[ℝ] ℝ) (hL : L 1 ≠ 0) :
    L.IsInvertible := by
  refine ContinuousLinearMap.IsInvertible.of_inverse
    (g := (L 1)⁻¹ • ContinuousLinearMap.id ℝ ℝ) ?_ ?_
  · apply ContinuousLinearMap.ext_ring
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply]
    have hLhom : L ((L 1)⁻¹ • (1 : ℝ)) = (L 1)⁻¹ • L 1 := map_smul L _ _
    change L ((L 1)⁻¹ • (1 : ℝ)) = 1
    rw [hLhom, smul_eq_mul]
    exact inv_mul_cancel₀ hL
  · apply ContinuousLinearMap.ext_ring
    simp only [ContinuousLinearMap.comp_apply, smul_apply, ContinuousLinearMap.id_apply,
      smul_eq_mul]
    exact inv_mul_cancel₀ hL

/-- Global `ContDiff ℝ m` regularity of `implicitGraph g γ ε` for any `1 ≤ m` (in particular
`m = 1` and `m = 2`) via `ContDiffAt.implicitFunction`. -/
theorem contDiff_implicitGraph {N : ℕ} {m : WithTop ℕ∞} (hm : 1 ≤ m)
    {g : SpatialVec N → ℝ} (hg : ContDiff ℝ m g)
    {γ : SpatialVec N → SpatialVec N} (hγ : ContDiff ℝ m γ)
    {M_g M_γ r ε : ℝ} (hr : 0 < r) (hM_g₀ : ∀ x, |g x| ≤ M_g)
    (hM_g₁ : ∀ x, ‖fderiv ℝ g x‖ ≤ M_g) (hM_γ₀ : ∀ x, ‖γ x‖ ≤ M_γ)
    (hε_r : |ε| * M_g ≤ r) (hsmall : |ε| * M_g * M_γ ≤ 1 / 2) :
    ContDiff ℝ m (implicitGraph g γ ε) := by
  have hm0 : m ≠ 0 := by
    intro h0; rw [h0] at hm; exact not_le_of_gt (by simp : (0 : WithTop ℕ∞) < 1) hm
  have hdg : Differentiable ℝ g := (hg.of_le hm).differentiable (by norm_num)
  let F : SpatialVec N × ℝ → ℝ := fun p ↦ implicitGraphObjective g γ ε p.1 p.2
  have hF_cd : ContDiff ℝ m F := contDiff_implicitGraphObjective_prod hg hγ ε
  rw [contDiff_iff_contDiffAt]
  intro z₀
  let y₀ := implicitGraph g γ ε z₀
  let u : SpatialVec N × ℝ := (z₀, y₀)
  have hu0 : F u = 0 := by
    dsimp [F, u, y₀]; rw [implicitGraphObjective_apply]
    exact sub_eq_zero.mpr (implicitGraph_eq_self hdg hr hM_g₀ hM_g₁ hM_γ₀ hε_r hsmall z₀)
  have cdf : ContDiffAt ℝ m F u := hF_cd.contDiffAt
  have if₂ : (fderiv ℝ F u ∘L ContinuousLinearMap.inr ℝ (SpatialVec N) ℝ).IsInvertible := by
    refine isInvertible_real_clm_of_apply_one_ne_zero _ ?_
    have hid : HasDerivAt (fun t : ℝ ↦ y₀ + t) 1 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).const_add y₀
    have hslice : HasDerivAt (fun t : ℝ ↦ F (z₀, y₀ + t))
        ((fderiv ℝ F u ∘L ContinuousLinearMap.inr ℝ (SpatialVec N) ℝ) 1) 0 :=
      (cdf.differentiableAt hm0).hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ)
        ((hasDerivAt_const (0 : ℝ) z₀).prodMk hid) (by simp [u])
    have hobj : HasDerivAt (fun t : ℝ ↦ F (z₀, y₀ + t))
        (1 - ε * (fderiv ℝ g (z₀ + y₀ • γ z₀)) (γ z₀)) 0 := by
      have hbase := (hasDerivAt_implicitGraphObjective hdg γ ε z₀ y₀).comp_of_eq (0 : ℝ) hid
        (by simp)
      simpa only [Function.comp_def, mul_one] using hbase
    have heq := hslice.unique hobj
    have hge := half_le_deriv_implicitGraphObjective hM_g₁ hM_γ₀ hsmall z₀ y₀
    linarith
  let φ : SpatialVec N → ℝ := cdf.implicitFunction hm0 if₂
  have hev : implicitGraph g γ ε =ᶠ[𝓝 z₀] φ := by
    filter_upwards [cdf.eventually_apply_implicitFunction hm0 if₂] with z hz
    rw [hu0] at hz
    exact (implicitGraph_unique hdg hr hM_g₀ hM_g₁ hM_γ₀ hε_r hsmall (sub_eq_zero.mp hz)).symm
  exact (cdf.contDiffAt_implicitFunction hm0 if₂).congr_of_eventuallyEq hev

/-- `C^1` regularity of `implicitGraph g γ ε` under `g, γ ∈ C^1`. -/
theorem contDiff_one_implicitGraph {N : ℕ}
    {g : SpatialVec N → ℝ} (hg : ContDiff ℝ 1 g)
    {γ : SpatialVec N → SpatialVec N} (hγ : ContDiff ℝ 1 γ)
    {M_g M_γ r ε : ℝ} (hr : 0 < r) (hM_g₀ : ∀ x, |g x| ≤ M_g)
    (hM_g₁ : ∀ x, ‖fderiv ℝ g x‖ ≤ M_g) (hM_γ₀ : ∀ x, ‖γ x‖ ≤ M_γ)
    (hε_r : |ε| * M_g ≤ r) (hsmall : |ε| * M_g * M_γ ≤ 1 / 2) :
    ContDiff ℝ 1 (implicitGraph g γ ε) :=
  contDiff_implicitGraph le_rfl hg hγ hr hM_g₀ hM_g₁ hM_γ₀ hε_r hsmall

/-- `C^2` regularity of `implicitGraph g γ ε` when `g, γ ∈ C^2`. -/
theorem contDiff_two_implicitGraph {N : ℕ}
    {g : SpatialVec N → ℝ} (hg : ContDiff ℝ 2 g)
    {γ : SpatialVec N → SpatialVec N} (hγ : ContDiff ℝ 2 γ)
    {M_g M_γ r ε : ℝ} (hr : 0 < r) (hM_g₀ : ∀ x, |g x| ≤ M_g)
    (hM_g₁ : ∀ x, ‖fderiv ℝ g x‖ ≤ M_g) (hM_γ₀ : ∀ x, ‖γ x‖ ≤ M_γ)
    (hε_r : |ε| * M_g ≤ r) (hsmall : |ε| * M_g * M_γ ≤ 1 / 2) :
    ContDiff ℝ 2 (implicitGraph g γ ε) :=
  contDiff_implicitGraph (by norm_num) hg hγ hr hM_g₀ hM_g₁ hM_γ₀ hε_r hsmall

/-- Packaged single-surface implicit graph theorem (`Lemmas s2.lem2` and `s2.lem3` in `C^1`):
for bounded `C^1` functions `g : SpatialVec N → ℝ` and `γ : SpatialVec N → SpatialVec N`,
produces `ε₀ > 0` and `C ≥ 0` such that for every `ε ∈ Ioo 0 ε₀`, `g_ε := implicitGraph g γ ε`
is `C^1`, satisfies `|g_ε(z)| ≤ r` and `|g_ε(z) - ε g(z)| ≤ C ε²`, and preserves strict and
non-strict graph inequalities under `x = z + y • γ(z)`. -/
theorem exists_implicitGraph_contDiff_one {N : ℕ}
    {g : SpatialVec N → ℝ} (hg : ContDiff ℝ 1 g)
    {γ : SpatialVec N → SpatialVec N} (hγ : ContDiff ℝ 1 γ)
    {M_g M_γ r : ℝ} (hr : 0 < r) (hM_g₀ : ∀ x, |g x| ≤ M_g)
    (hM_g₁ : ∀ x, ‖fderiv ℝ g x‖ ≤ M_g) (hM_γ₀ : ∀ x, ‖γ x‖ ≤ M_γ) :
    ∃ ε₀ > 0, ∃ C ≥ 0, ∀ ε ∈ Ioo 0 ε₀,
      let gEps := implicitGraph g γ ε
      ContDiff ℝ 1 gEps ∧ (∀ z, gEps z ∈ Icc (-r) r) ∧
      (∀ z, |gEps z - ε * g z| ≤ C * ε ^ 2) ∧
      (∀ z x y, x = z + y • γ z →
        (y < ε * g x ↔ y < gEps z) ∧ (ε * g x < y ↔ gEps z < y) ∧
        (y = ε * g x ↔ y = gEps z)) := by
  have hMg0 : 0 ≤ M_g := (norm_nonneg _).trans (hM_g₁ 0)
  have hMγ0 : 0 ≤ M_γ := (norm_nonneg _).trans (hM_γ₀ 0)
  have hdg : Differentiable ℝ g := hg.differentiable (by norm_num)
  let ε₀ : ℝ := min (r / (M_g + 1)) (1 / (2 * (M_g * M_γ + 1)))
  refine ⟨ε₀, lt_min (by positivity) (by positivity), M_g * M_γ * M_g, by positivity,
    fun ε hε ↦ ?_⟩
  have habs_ε : |ε| = ε := abs_of_pos hε.1
  have hε_r : |ε| * M_g ≤ r := by
    rw [habs_ε]
    have h1 : ε ≤ r / (M_g + 1) := hε.2.le.trans (min_le_left _ _)
    have h2 : ε * (M_g + 1) ≤ r := (le_div_iff₀ (by positivity)).mp h1
    nlinarith [hε.1]
  have hsmall : |ε| * M_g * M_γ ≤ 1 / 2 := by
    rw [habs_ε]
    have h1 : ε ≤ 1 / (2 * (M_g * M_γ + 1)) := hε.2.le.trans (min_le_right _ _)
    have h2 : ε * (2 * (M_g * M_γ + 1)) ≤ 1 := (le_div_iff₀ (by positivity)).mp h1
    nlinarith [hε.1]
  refine ⟨contDiff_one_implicitGraph hg hγ hr hM_g₀ hM_g₁ hM_γ₀ hε_r hsmall,
    implicitGraph_mem_Icc hdg hr hM_g₀ hM_g₁ hM_γ₀ hε_r hsmall,
    abs_implicitGraph_sub_le hdg hr hM_g₀ hM_g₁ hM_γ₀ hε_r hsmall,
    fun z x y hx ↦ ⟨implicitGraph_lt_iff hdg hr hM_g₀ hM_g₁ hM_γ₀ hε_r hsmall hx,
      implicitGraph_gt_iff hdg hr hM_g₀ hM_g₁ hM_γ₀ hε_r hsmall hx,
      implicitGraph_eq_iff hdg hr hM_g₀ hM_g₁ hM_γ₀ hε_r hsmall hx⟩⟩

end ImplicitBoundaryGraph

/-! ### Section 3: Joint Implicit Boundary Graph Pair and Step 3 Separator -/

section JointBoundaryGraphPair

private theorem exists_pos_separation_on_compact {N : ℕ} {K : Set (SpatialVec N)}
    (hK : IsCompact K) {gMinus gPlus h : SpatialVec N → ℝ}
    (hgMinus : ContinuousOn gMinus K) (hgPlus : ContinuousOn gPlus K)
    (hh : ContinuousOn h K) (hsep : ∀ z ∈ K, gMinus z < h z ∧ h z < gPlus z) :
    ∃ m₀ > 0, ∀ z ∈ K, m₀ ≤ h z - gMinus z ∧ m₀ ≤ gPlus z - h z := by
  by_cases hKne : K.Nonempty
  · have hcont : ContinuousOn (fun z ↦ min (h z - gMinus z) (gPlus z - h z)) K :=
      (hh.sub hgMinus).inf (hgPlus.sub hh)
    obtain ⟨z₀, hz₀, hmin⟩ := hK.exists_isMinOn hKne hcont
    have hm₀ : 0 < min (h z₀ - gMinus z₀) (gPlus z₀ - h z₀) :=
      lt_min (sub_pos.mpr (hsep z₀ hz₀).1) (sub_pos.mpr (hsep z₀ hz₀).2)
    refine ⟨min (h z₀ - gMinus z₀) (gPlus z₀ - h z₀), hm₀, fun z hz ↦ ?_⟩
    exact ⟨(hmin hz).trans (min_le_left _ _), (hmin hz).trans (min_le_right _ _)⟩
  · refine ⟨1, zero_lt_one, fun z hz ↦ False.elim (hKne ⟨z, hz⟩)⟩

/-- Joint construction of the upper and lower straightened boundary graphs
`g_ε^-, g_ε^+ ∈ C^1(ℝ^N)` from `IsHeightRegularity Ω gMinus gPlus`, together with Step 3's
strict separation `g_ε^-(z) + δ_g ε ≤ ε h(z) ≤ g_ε^+(z) - δ_g ε` on `closure Ω` and
order equivalences across `Q = coordUntwistMap γ r₀` (`Section 6, Step 3, L1448–1454`). -/
theorem exists_implicitBoundaryGraphs_pair {N : ℕ} {Ω : Set (SpatialVec N)}
    (hΩ : Bornology.IsBounded Ω) {gMinus gPlus : SpatialVec N → ℝ}
    (hheight : IsHeightRegularity Ω gMinus gPlus)
    {γ : SpatialVec N → SpatialVec N} (hγ : ContDiff ℝ 1 γ)
    {M_γ r₀ r : ℝ} (hr : 0 < r) (hrr₀ : r < r₀)
    (hM_γ₀ : ∀ x, ‖γ x‖ ≤ M_γ) (hM_γ₁ : ∀ x, ‖fderiv ℝ γ x‖ ≤ M_γ) (hr₀ : r₀ * M_γ ≤ 1 / 2)
    {h : SpatialVec N → ℝ} (hh_cont : ContinuousOn h (closure Ω))
    (hh_sep : ∀ z ∈ closure Ω, gMinus z < h z ∧ h z < gPlus z) :
    ∃ gEpsMinus gEpsPlus : ℝ → SpatialVec N → ℝ,
      ∃ ε₀ ∈ Ioc (0 : ℝ) r, ∃ δ_g > 0, ∃ C_g > 0, ∃ C_quad ≥ 0,
        ∀ ε ∈ Ioo 0 ε₀,
          ContDiff ℝ 1 (gEpsMinus ε) ∧ ContDiff ℝ 1 (gEpsPlus ε) ∧
          (∀ z, gEpsMinus ε z ∈ Icc (-r) r ∧ gEpsPlus ε z ∈ Icc (-r) r) ∧
          (∀ z, |gEpsMinus ε z| ≤ C_g * ε ∧ |gEpsPlus ε z| ≤ C_g * ε) ∧
          (∀ z ∈ closure Ω,
            |gEpsMinus ε z - ε * gMinus z| ≤ C_quad * ε ^ 2 ∧
            |gEpsPlus ε z - ε * gPlus z| ≤ C_quad * ε ^ 2) ∧
          (∀ z ∈ closure Ω,
            gEpsMinus ε z + δ_g * ε ≤ ε * h z ∧ ε * h z ≤ gEpsPlus ε z - δ_g * ε) ∧
          (∀ z ∈ closure Ω, gEpsMinus ε z < gEpsPlus ε z) ∧
          (∀ x ∈ closure Ω, ∀ y ∈ Icc (-r) r,
            let z := (coordUntwistMap γ r₀ (rowVecToThin x y)).fst
            (y < ε * gPlus x ↔ y < gEpsPlus ε z) ∧
            (ε * gPlus x < y ↔ gEpsPlus ε z < y) ∧
            (y = ε * gPlus x ↔ y = gEpsPlus ε z) ∧
            (y < ε * gMinus x ↔ y < gEpsMinus ε z) ∧
            (ε * gMinus x < y ↔ gEpsMinus ε z < y) ∧
            (y = ε * gMinus x ↔ y = gEpsMinus ε z)) := by
  obtain ⟨hgM_cd, hgP_cd, _⟩ := isHeightRegularity_iff.mp hheight
  obtain ⟨gMExt, hgMExt, ⟨_, _, hKVM, hgMExt_eq⟩, MM, hMM0, hMM₀, hMM₁⟩ :=
    exists_contDiff_one_extension_with_bounds hΩ hgM_cd
  obtain ⟨gPExt, hgPExt, ⟨_, _, hKVP, hgPExt_eq⟩, MP, hMP0, hMP₀, hMP₁⟩ :=
    exists_contDiff_one_extension_with_bounds hΩ hgP_cd
  let M_g : ℝ := max MM MP
  have hMg0 : 0 ≤ M_g := hMM0.trans (le_max_left _ _)
  have hMγ0 : 0 ≤ M_γ := (norm_nonneg _).trans (hM_γ₀ 0)
  have hMM₀' : ∀ x, |gMExt x| ≤ M_g := fun x ↦ by
    have h1 : ‖gMExt x‖ ≤ MM := hMM₀ x
    rw [Real.norm_eq_abs] at h1
    exact h1.trans (le_max_left MM MP)
  have hMM₁' : ∀ x, ‖fderiv ℝ gMExt x‖ ≤ M_g := fun x ↦ (hMM₁ x).trans (le_max_left MM MP)
  have hMP₀' : ∀ x, |gPExt x| ≤ M_g := fun x ↦ by
    have h1 : ‖gPExt x‖ ≤ MP := hMP₀ x
    rw [Real.norm_eq_abs] at h1
    exact h1.trans (le_max_right MM MP)
  have hMP₁' : ∀ x, ‖fderiv ℝ gPExt x‖ ≤ M_g := fun x ↦ (hMP₁ x).trans (le_max_right MM MP)
  obtain ⟨m₀, hm₀, hsep_m₀⟩ := exists_pos_separation_on_compact hΩ.isCompact_closure
    hgM_cd.continuousOn hgP_cd.continuousOn hh_cont hh_sep
  let δ_g : ℝ := m₀ / 2
  have hδ_g : 0 < δ_g := by positivity
  let C_g : ℝ := M_g + 1
  have hC_g : 0 < C_g := by positivity
  let C_quad : ℝ := M_g * M_γ * M_g
  have hC_quad : 0 ≤ C_quad := by positivity
  let ε₀ : ℝ := min r (min (r / (M_g + 1))
    (min (1 / (2 * (M_g * M_γ + 1))) (δ_g / (C_quad + 1))))
  have hε₀_pos : 0 < ε₀ :=
    lt_min hr (lt_min (by positivity) (lt_min (by positivity) (by positivity)))
  have hdγ : Differentiable ℝ γ := hγ.differentiable (by norm_num)
  have hdgM : Differentiable ℝ gMExt := hgMExt.differentiable (by norm_num)
  have hdgP : Differentiable ℝ gPExt := hgPExt.differentiable (by norm_num)
  refine ⟨fun ε ↦ implicitGraph gMExt γ ε, fun ε ↦ implicitGraph gPExt γ ε,
    ε₀, ⟨hε₀_pos, min_le_left _ _⟩, δ_g, hδ_g, C_g, hC_g, C_quad, hC_quad, fun ε hε ↦ ?_⟩
  have habs_ε : |ε| = ε := abs_of_pos hε.1
  have hε_r : |ε| * M_g ≤ r := by
    rw [habs_ε]
    have h1 : ε * (M_g + 1) ≤ r := (le_div_iff₀ (by positivity)).mp
      (hε.2.le.trans ((min_le_right _ _).trans (min_le_left _ _)))
    nlinarith [hε.1]
  have hsmall : |ε| * M_g * M_γ ≤ 1 / 2 := by
    rw [habs_ε]
    have h1 : ε * (2 * (M_g * M_γ + 1)) ≤ 1 := (le_div_iff₀ (by positivity)).mp
      (hε.2.le.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))))
    nlinarith [hε.1]
  have hquad_le_δ : C_quad * ε ≤ δ_g := by
    have h1 : ε * (C_quad + 1) ≤ δ_g := (le_div_iff₀ (by positivity)).mp
      (hε.2.le.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))))
    nlinarith [hε.1]
  have hquad_ε2 : C_quad * ε ^ 2 ≤ δ_g * ε := by
    calc C_quad * ε ^ 2 = (C_quad * ε) * ε := by ring
      _ ≤ δ_g * ε := mul_le_mul_of_nonneg_right hquad_le_δ hε.1.le
  have hsep_pair : ∀ z ∈ closure Ω,
      implicitGraph gMExt γ ε z + δ_g * ε ≤ ε * h z ∧
      ε * h z ≤ implicitGraph gPExt γ ε z - δ_g * ε := by
    intro z hz
    have hM_err : |implicitGraph gMExt γ ε z - ε * gMinus z| ≤ δ_g * ε := by
      rw [← hgMExt_eq z (hKVM hz)]
      exact (abs_implicitGraph_sub_le hdgM hr hMM₀' hMM₁' hM_γ₀ hε_r hsmall z).trans hquad_ε2
    have hP_err : |implicitGraph gPExt γ ε z - ε * gPlus z| ≤ δ_g * ε := by
      rw [← hgPExt_eq z (hKVP hz)]
      exact (abs_implicitGraph_sub_le hdgP hr hMP₀' hMP₁' hM_γ₀ hε_r hsmall z).trans hquad_ε2
    obtain ⟨hm_lo, hm_hi⟩ := hsep_m₀ z hz
    have hgap1 : ε * m₀ ≤ ε * (h z - gMinus z) := mul_le_mul_of_nonneg_left hm_lo hε.1.le
    have hgap2 : ε * m₀ ≤ ε * (gPlus z - h z) := mul_le_mul_of_nonneg_left hm_hi hε.1.le
    dsimp [δ_g] at hM_err hP_err ⊢
    exact ⟨by linarith [(abs_le.mp hM_err).2], by linarith [(abs_le.mp hP_err).1]⟩
  refine ⟨contDiff_one_implicitGraph hgMExt hγ hr hMM₀' hMM₁' hM_γ₀ hε_r hsmall,
    contDiff_one_implicitGraph hgPExt hγ hr hMP₀' hMP₁' hM_γ₀ hε_r hsmall,
    fun z ↦ ⟨implicitGraph_mem_Icc hdgM hr hMM₀' hMM₁' hM_γ₀ hε_r hsmall z,
      implicitGraph_mem_Icc hdgP hr hMP₀' hMP₁' hM_γ₀ hε_r hsmall z⟩,
    fun z ↦ ?_, fun z hz ↦ ?_, hsep_pair, fun z hz ↦ ?_, fun x hx y hy ↦ ?_⟩
  · have h1 := abs_implicitGraph_le hdgM hr hMM₀' hMM₁' hM_γ₀ hε_r hsmall z
    have h2 := abs_implicitGraph_le hdgP hr hMP₀' hMP₁' hM_γ₀ hε_r hsmall z
    rw [habs_ε] at h1 h2; dsimp [C_g]
    exact ⟨by nlinarith [hε.1], by nlinarith [hε.1]⟩
  · have hM_bound := abs_implicitGraph_sub_le hdgM hr hMM₀' hMM₁' hM_γ₀ hε_r hsmall z
    have hP_bound := abs_implicitGraph_sub_le hdgP hr hMP₀' hMP₁' hM_γ₀ hε_r hsmall z
    rw [hgMExt_eq z (hKVM hz)] at hM_bound
    rw [hgPExt_eq z (hKVP hz)] at hP_bound
    exact ⟨hM_bound, hP_bound⟩
  · obtain ⟨h1, h2⟩ := hsep_pair z hz
    have hpos_δ : 0 < δ_g * ε := mul_pos hδ_g hε.1
    linarith
  · have hy_r₀ : |y| ≤ r₀ := (abs_le.mpr hy).trans hrr₀.le
    obtain ⟨hP1, hP2, hP3⟩ := implicitGraph_iff_of_coordUntwistMap hdgP hdγ hr hMP₀' hMP₁'
      hM_γ₀ hM_γ₁ hr₀ hε_r hsmall hy_r₀
    obtain ⟨hM1, hM2, hM3⟩ := implicitGraph_iff_of_coordUntwistMap hdgM hdγ hr hMM₀' hMM₁'
      hM_γ₀ hM_γ₁ hr₀ hε_r hsmall hy_r₀
    rw [hgPExt_eq x (hKVP hx)] at hP1 hP2 hP3
    rw [hgMExt_eq x (hKVM hx)] at hM1 hM2 hM3
    exact ⟨hP1, hP2, hP3, hM1, hM2, hM3⟩

end JointBoundaryGraphPair

/-! ### Section 4: Erratum Counterexample for `C^2` Regularity in `Lemmas s2.lem2` and `s2.lem3` -/

section C2RegularityErratum

/-- When `γ = 0`, `implicitGraph g 0 ε z` simplifies identically to `ε * g z`. -/
theorem implicitGraph_zero_field {N : ℕ} (g : SpatialVec N → ℝ) (ε : ℝ) (z : SpatialVec N) :
    implicitGraph g 0 ε z = ε * g z := by
  classical
  have hex : ∃ y : ℝ, y = ε * g (z + y • (0 : SpatialVec N → SpatialVec N) z) :=
    ⟨ε * g z, by simp⟩
  rw [implicitGraph, dite_eq_left hex]
  simpa only [Pi.zero_apply, smul_zero, add_zero] using Classical.choose_spec hex

/-- Signed square function `t ↦ t |t|`, which belongs to `C¹(ℝ) \ C²(ℝ)`. -/
def signedSquare (t : ℝ) : ℝ := t * |t|

private theorem hasDerivAt_signedSquare (t : ℝ) : HasDerivAt signedSquare (2 * |t|) t := by
  rcases lt_trichotomy t 0 with ht | rfl | ht
  · have hev : signedSquare =ᶠ[𝓝 t] fun s : ℝ ↦ -(s ^ 2) := by
      filter_upwards [Iio_mem_nhds ht] with s hs
      simp [signedSquare, abs_of_neg hs, sq]
    have hd : HasDerivAt (fun s : ℝ ↦ -(s ^ 2)) (-(2 * t)) t := by
      convert (hasDerivAt_pow 2 t).neg using 1; norm_num
    rw [show -(2 * t) = 2 * |t| by rw [abs_of_neg ht]; ring] at hd
    exact hd.congr_of_eventuallyEq hev
  · rw [hasDerivAt_iff_tendsto_slope_zero]
    simp only [signedSquare, sub_zero, abs_zero, mul_zero]
    have hfun : (fun t : ℝ ↦ t⁻¹ • ((0 + t) * |0 + t|)) =ᶠ[𝓝[≠] 0] fun s : ℝ ↦ |s| := by
      filter_upwards [self_mem_nhdsWithin] with (s : ℝ) (hs : s ≠ 0)
      simp only [zero_add, smul_eq_mul]; field_simp [hs]
    rw [tendsto_congr' hfun]
    simpa using (continuous_abs.continuousAt (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds
  · have hev : signedSquare =ᶠ[𝓝 t] fun s : ℝ ↦ s ^ 2 := by
      filter_upwards [Ioi_mem_nhds ht] with s hs
      simp [signedSquare, abs_of_pos hs, sq]
    have hd : HasDerivAt (fun s : ℝ ↦ s ^ 2) (2 * |t|) t := by
      rw [abs_of_pos ht]; simpa using hasDerivAt_pow 2 t
    exact hd.congr_of_eventuallyEq hev

private theorem contDiff_one_signedSquare : ContDiff ℝ 1 signedSquare := by
  rw [contDiff_one_iff_deriv]
  refine ⟨fun t ↦ (hasDerivAt_signedSquare t).differentiableAt, ?_⟩
  have hderiv : deriv signedSquare = fun t : ℝ ↦ 2 * |t| := by
    ext t; exact (hasDerivAt_signedSquare t).deriv
  rw [hderiv]
  exact continuous_const.mul continuous_abs

private theorem not_differentiableAt_abs_mul_zero {c : ℝ} (hc : c ≠ 0) :
    ¬ DifferentiableAt ℝ (fun t : ℝ ↦ c * |t|) 0 := by
  intro hdiff
  have hpos : HasDerivWithinAt (fun t : ℝ ↦ c * |t|) c (Ici 0) 0 :=
    ((by simpa using ((hasDerivAt_id (0 : ℝ)).const_mul c).hasDerivWithinAt :
      HasDerivWithinAt (fun t : ℝ ↦ c * t) c (Ici 0) 0)).congr
      (fun t ht ↦ by simp [abs_of_nonneg ht]) (by simp)
  have hneg : HasDerivWithinAt (fun t : ℝ ↦ c * |t|) (-c) (Iic 0) 0 :=
    ((by simpa using ((hasDerivAt_id (0 : ℝ)).const_mul c).hasDerivWithinAt :
      HasDerivWithinAt (fun t : ℝ ↦ c * t) c (Iic 0) 0).neg).congr
      (fun t ht ↦ by simp [abs_of_nonpos ht]) (by simp)
  have hu1 : deriv (fun t : ℝ ↦ c * |t|) 0 = c :=
    (uniqueDiffWithinAt_Ici 0).eq_deriv (Ici 0) hdiff.hasDerivAt.hasDerivWithinAt hpos
  have hu2 : deriv (fun t : ℝ ↦ c * |t|) 0 = -c :=
    (uniqueDiffWithinAt_Iic 0).eq_deriv (Iic 0) hdiff.hasDerivAt.hasDerivWithinAt hneg
  exact hc (by linarith [hu1.symm.trans hu2])

/-- **Erratum counterexample (`Lemmas s2.lem2` and `s2.lem3`)**: on `Ω = B(0, 1) ⊂ ℝ¹` with
`γ ≡ 0`, `g⁻(z) = -2`, and `g⁺(z) = z₀ |z₀| ∈ C¹(ℝ) \ C²(ℝ)`, all standing assumptions
`\eqref{h.8}` (`IsHeightRegularity Ω gMinus gPlus`) hold, yet for every `ε > 0`,
`g_ε⁺ = implicitGraph gPlus 0 ε` fails to be `C²(ℝ)`. -/
theorem not_contDiff_two_implicitGraph_witness :
    let Ω : Set (SpatialVec 1) := Metric.ball 0 1
    let gMinus : SpatialVec 1 → ℝ := fun _ ↦ -2
    let gPlus : SpatialVec 1 → ℝ := fun z ↦ signedSquare (z 0)
    Bornology.IsBounded Ω ∧
    IsHeightRegularity Ω gMinus gPlus ∧
    ContDiff ℝ 1 gPlus ∧
    ContDiff ℝ 2 (0 : SpatialVec 1 → SpatialVec 1) ∧
    ∀ ε : ℝ, 0 < ε → ¬ ContDiff ℝ 2 (implicitGraph gPlus 0 ε) := by
  intro Ω gMinus gPlus
  let proj₀ : SpatialVec 1 →L[ℝ] ℝ := EuclideanSpace.proj 0
  have hgPlus_cd1 : ContDiff ℝ 1 gPlus := contDiff_one_signedSquare.comp proj₀.contDiff
  refine ⟨Metric.isBounded_ball, ?_, hgPlus_cd1, contDiff_const, fun ε hε hcd2 ↦ ?_⟩
  · rw [isHeightRegularity_iff]
    refine ⟨isContDiffOnClosure_of_contDiff contDiff_const _,
      isContDiffOnClosure_of_contDiff hgPlus_cd1 _, fun z hz ↦ ?_⟩
    rw [closure_ball (0 : SpatialVec 1) one_ne_zero] at hz
    have hz0 : |z 0| ≤ 1 := by
      calc |z 0| = ‖z 0‖ := (Real.norm_eq_abs _).symm
        _ ≤ ‖z‖ := PiLp.norm_apply_le z 0
        _ ≤ 1 := by simpa [dist_zero_right] using hz
    have hsq_ge : -1 ≤ signedSquare (z 0) := by
      dsimp [signedSquare]
      nlinarith [abs_nonneg (z 0), (abs_le.mp hz0).1, (abs_le.mp hz0).2]
    dsimp [gMinus, gPlus]; linarith
  · let e₀ : SpatialVec 1 := EuclideanSpace.single 0 1
    have he₀_0 : e₀ 0 = 1 := by simp [e₀]
    have hderiv_g : ∀ z : SpatialVec 1,
        (fderiv ℝ (implicitGraph gPlus 0 ε) z) e₀ = (2 * ε) * |z 0| := by
      intro z
      have heq : implicitGraph gPlus 0 ε = fun w : SpatialVec 1 ↦ ε * (signedSquare ∘ proj₀) w := by
        ext w; rw [implicitGraph_zero_field]; rfl
      have hcomp := (hasDerivAt_signedSquare (proj₀ z)).hasFDerivAt.comp z proj₀.hasFDerivAt
      rw [heq, (hcomp.const_mul ε).fderiv]
      simp [proj₀, he₀_0]; ring
    have hdiff_fderiv : Differentiable ℝ (fderiv ℝ (implicitGraph gPlus 0 ε)) :=
      (hcd2.fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num)
    have hline : Differentiable ℝ
        (fun t : ℝ ↦ (fderiv ℝ (implicitGraph gPlus 0 ε) (t • e₀)) e₀) :=
      (ContinuousLinearMap.apply ℝ ℝ e₀).differentiable.comp
        (hdiff_fderiv.comp (differentiable_id.smul_const e₀))
    have hline_eq : (fun t : ℝ ↦ (fderiv ℝ (implicitGraph gPlus 0 ε) (t • e₀)) e₀) =
        fun t : ℝ ↦ (2 * ε) * |t| := by
      ext t; rw [hderiv_g]; simp [he₀_0]
    rw [hline_eq] at hline
    exact not_differentiableAt_abs_mul_zero (by positivity : 2 * ε ≠ 0) (hline 0)

end C2RegularityErratum

end Papers.arxiv_2604_05578
