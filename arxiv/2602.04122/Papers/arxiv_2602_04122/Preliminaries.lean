/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhou Wei, He-Yi Liu, Bo Zeng, "New Outer
   Approximation Algorithms for Nonsmooth Convex MINLP Problems", arXiv:2602.04122,
   https://arxiv.org/abs/2602.04122. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2602_04122/README.md.
-/

public import PaperLib.Optimization.VariationalAnalysis.ConvexSubdiffCalculus

/-!
# Preliminaries for Nonsmooth Convex MINLP Outer Approximation (`arXiv:2602.04122v1`)

This module specializes the convex subdifferential calculus, contingent/normal cone polarity,
partial subgradient lifting, Moreau–Rockafellar sum rule, positive-part subdifferential rule, and
nonsmooth Slater KKT theorem from `ConvexSubdiffCalculus` (`PaperLib.Optimization`)
to the finite-dimensional Euclidean spaces `EuclideanSpace ℝ (Fin n)` and product Hilbert spaces
`JointSpace n p := WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin p))`.

## Main declarations

- `Papers.arxiv_2602_04122.JointSpace`: Hilbert product `WithLp 2 (ℝ^n × ℝ^p)`.
- `Papers.arxiv_2602_04122.contingent_normal_polarity`,
  `Papers.arxiv_2602_04122.sub_mem_contingentCone`,
  `Papers.arxiv_2602_04122.mem_contingentCone_iff_exists_seq`: contingent and normal cones.
- `Papers.arxiv_2602_04122.lem_partial_subgradient_lifting`: partial subgradient extension.
- `Papers.arxiv_2602_04122.lem_moreau_rockafellar_sum`,
  `Papers.arxiv_2602_04122.lem_moreau_rockafellar_finset_sum`: Moreau–Rockafellar sum rules.
- `Papers.arxiv_2602_04122.lem_posPart_convex_continuous`,
  `Papers.arxiv_2602_04122.lem_posPart_subdiff_of_lt_zero`,
  `Papers.arxiv_2602_04122.lem_posPart_subdiff_of_eq_zero`,
  `Papers.arxiv_2602_04122.lem_posPart_subdiff_of_pos`: positive-part subdifferential rules.
- `Papers.arxiv_2602_04122.lem_nonsmooth_slater_kkt`,
  `Papers.arxiv_2602_04122.lem_nonsmooth_convex_min_normalCone`: nonsmooth KKT optimality rules.

## Source correspondence

Formalizes Section 2 (`Preliminaries`, lines 331–389 of
`New_OA_for_convex_MINLP-WLZ-v1.tex`, `arXiv:2602.04122v1`):

- Contingent and normal cones (lines 335–348):
  `contingent_normal_polarity`, `sub_mem_contingentCone`, `mem_contingentCone_iff_exists_seq`.
- Lemma 2.1 (`\label{lem2.1}`, lines 368–370): `lem_partial_subgradient_lifting`.
- Lemma 2.2 (`\label{lem2.2}`, lines 373–378): `lem_moreau_rockafellar_sum` (omits the redundant
  lower semicontinuity hypothesis and `IsProper` nonemptiness witness since `xBar ∈ dom(φ₁)` and
  `∀ z, φ₁ z ≠ ⊥` suffice in finite dimensions).
- Lemma 2.3 (`\label{lem2.3}`, lines 381–389): `lem_posPart_convex_continuous` and
  `lem_posPart_subdiff_of_eq_zero` (together with `lem_posPart_subdiff_of_lt_zero` and
  `lem_posPart_subdiff_of_pos`).

## Formalization Notes

None for Section 2.
-/

public section

open Filter Set TauCeti Optimization VariationalAnalysis
open scoped Topology InnerProductSpace Pointwise NNReal

namespace Papers.arxiv_2602_04122

/-- Euclidean product Hilbert space `ℝ^n × ℝ^p` endowed with the `ℓ²` Hilbert inner product. -/
abbrev JointSpace (n p : ℕ) : Type :=
  WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin p))

/-- Characterization of the normal cone as the polar of the Bouligand contingent cone for a convex
subset `A ⊆ ℝ^n` at `x ∈ A`. -/
theorem contingent_normal_polarity {n : ℕ} {A : Set (EuclideanSpace ℝ (Fin n))}
    (hA : Convex ℝ A) {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ A)
    {γ : EuclideanSpace ℝ (Fin n)} :
    γ ∈ normalCone A x ↔ ∀ v ∈ bouligandTangentCone A x, ⟪γ, v⟫_ℝ ≤ 0 :=
  mem_normalCone_iff_forall_mem_bouligandTangentCone hA hx

/-- For a convex set `A ⊆ ℝ^n` and `x, y ∈ A`, the difference `y - x` belongs to the contingent
cone `bouligandTangentCone A x`. -/
theorem sub_mem_contingentCone {n : ℕ} {A : Set (EuclideanSpace ℝ (Fin n))}
    (hA : Convex ℝ A) {x y : EuclideanSpace ℝ (Fin n)} (hx : x ∈ A) (hy : y ∈ A) :
    y - x ∈ bouligandTangentCone A x :=
  radialCone_subset_bouligandTangentCone hA hx (sub_mem_radialCone hx hy)

/-- Sequential characterization of the Bouligand contingent cone `T(A, x)` in `ℝ^n`. -/
theorem mem_contingentCone_iff_exists_seq {n : ℕ} {A : Set (EuclideanSpace ℝ (Fin n))}
    {x v : EuclideanSpace ℝ (Fin n)} :
    v ∈ bouligandTangentCone A x ↔
      ∃ (c : ℕ → ℝ≥0) (u : ℕ → EuclideanSpace ℝ (Fin n)),
        Tendsto u atTop (𝓝 0) ∧ (∀ᶠ k in atTop, x + u k ∈ A) ∧
        Tendsto (fun k ↦ c k • u k) atTop (𝓝 v) :=
  mem_bouligandTangentCone_iff_exists_seq

/-- **Partial subgradient lifting** (Section 2): any partial subgradient
`α ∈ ∂(φ(·, yBar))(xBar)` of a continuous convex function `φ : ℝ^n × ℝ^p → ℝ` lifts to a joint
subgradient `(α, β) ∈ ∂φ(xBar, yBar)`. -/
theorem lem_partial_subgradient_lifting {n p : ℕ} {φ : JointSpace n p → ℝ}
    (hφ_conv : ConvexOn ℝ Set.univ φ) (hφ_cont : Continuous φ)
    {xBar : EuclideanSpace ℝ (Fin n)} {yBar : EuclideanSpace ℝ (Fin p)}
    {α : EuclideanSpace ℝ (Fin n)}
    (hα : α ∈ subdifferential (innerₗ (EuclideanSpace ℝ (Fin n)))
      (fun x ↦ (φ (WithLp.toLp 2 (x, yBar)) : EReal)) xBar) :
    ∃ β : EuclideanSpace ℝ (Fin p),
      WithLp.toLp 2 (α, β) ∈ subdifferential (innerₗ (JointSpace n p))
        (fun z ↦ (φ z : EReal)) (WithLp.toLp 2 (xBar, yBar)) :=
  exists_mem_subdifferential_withLp_of_mem_subdifferential_fst hφ_conv hφ_cont hα

/-- **Moreau–Rockafellar sum rule** (Section 2): for extended-real convex
functions `φ₁, φ₂ : ℝ^n → EReal` avoiding `⊥`, if `xBar ∈ dom(φ₁) ∩ int(dom(φ₂))`, then
`∂(φ₁ + φ₂)(xBar) = ∂φ₁(xBar) + ∂φ₂(xBar)`. -/
theorem lem_moreau_rockafellar_sum {n : ℕ} {φ₁ φ₂ : EuclideanSpace ℝ (Fin n) → EReal}
    (hφ₁ : Convex ℝ {p : EuclideanSpace ℝ (Fin n) × ℝ | φ₁ p.1 ≤ p.2})
    (hφ₂ : Convex ℝ {q : EuclideanSpace ℝ (Fin n) × ℝ | φ₂ q.1 ≤ q.2})
    (hφ₁_bot : ∀ z, φ₁ z ≠ ⊥) (hφ₂_bot : ∀ w, φ₂ w ≠ ⊥)
    {xBar : EuclideanSpace ℝ (Fin n)}
    (hx₁ : φ₁ xBar ≠ ⊤) (hx₂ : xBar ∈ interior {z | φ₂ z ≠ ⊤}) :
    subdifferential (innerₗ (EuclideanSpace ℝ (Fin n))) (φ₁ + φ₂) xBar =
      subdifferential (innerₗ (EuclideanSpace ℝ (Fin n))) φ₁ xBar +
        subdifferential (innerₗ (EuclideanSpace ℝ (Fin n))) φ₂ xBar :=
  subdifferential_innerₗ_add_eq_of_mem_inter_interior_dom hφ₁ hφ₂ hφ₁_bot hφ₂_bot hx₁ hx₂ xBar

/-- Finite-sum Moreau–Rockafellar rule on `ℝ^n` for continuous convex real-valued functions. -/
theorem lem_moreau_rockafellar_finset_sum {n : ℕ} {ι : Type*} (s : Finset ι)
    {φ : ι → EuclideanSpace ℝ (Fin n) → ℝ}
    (hφ_conv : ∀ i ∈ s, ConvexOn ℝ Set.univ (φ i))
    (hφ_cont : ∀ i ∈ s, Continuous (φ i))
    {x v : EuclideanSpace ℝ (Fin n)} :
    v ∈ subdifferential (innerₗ (EuclideanSpace ℝ (Fin n)))
        (fun z ↦ ((∑ i ∈ s, φ i z : ℝ) : EReal)) x ↔
      ∃ ξ : ι → EuclideanSpace ℝ (Fin n),
        (∀ i ∈ s, ξ i ∈ subdifferential (innerₗ (EuclideanSpace ℝ (Fin n)))
          (fun z ↦ (φ i z : EReal)) x) ∧
        v = ∑ i ∈ s, ξ i :=
  subdifferential_innerₗ_finset_sum_coe s hφ_conv hφ_cont

/-- Convexity and continuity of the positive part `x ↦ max (φ x) 0` (first conclusion of
Section 2). -/
theorem lem_posPart_convex_continuous {n : ℕ} {φ : EuclideanSpace ℝ (Fin n) → ℝ}
    (hφ_conv : ConvexOn ℝ Set.univ φ) (hφ_cont : Continuous φ) :
    ConvexOn ℝ Set.univ (fun x ↦ max (φ x) 0) ∧ Continuous (fun x ↦ max (φ x) 0) :=
  ⟨hφ_conv.sup (convexOn_const (0 : ℝ) convex_univ), hφ_cont.max continuous_const⟩

/-- Positive-part subdifferential on `φ x < 0`: `∂(max(φ, 0))(x) = {0}`. -/
theorem lem_posPart_subdiff_of_lt_zero {n : ℕ} {φ : EuclideanSpace ℝ (Fin n) → ℝ}
    (hφ_conv : ConvexOn ℝ Set.univ φ) (hφ_cont : Continuous φ)
    {x : EuclideanSpace ℝ (Fin n)} (hx : φ x < 0) :
    subdifferential (innerₗ (EuclideanSpace ℝ (Fin n)))
        (fun z ↦ ((max (φ z) 0 : ℝ) : EReal)) x = {0} :=
  subdifferential_innerₗ_posPart_of_lt_zero hφ_conv hφ_cont hx

/-- **Positive-part subdifferential at a root** (Section 2): for a continuous
convex function `φ : ℝ^n → ℝ` with `φ x = 0`,
`∂(max(φ, 0))(x) = {t • γ | t ∈ [0, 1] ∧ γ ∈ ∂φ(x)}`. -/
theorem lem_posPart_subdiff_of_eq_zero {n : ℕ} {φ : EuclideanSpace ℝ (Fin n) → ℝ}
    (hφ_conv : ConvexOn ℝ Set.univ φ) (hφ_cont : Continuous φ)
    {x : EuclideanSpace ℝ (Fin n)} (hx : φ x = 0) :
    subdifferential (innerₗ (EuclideanSpace ℝ (Fin n)))
        (fun z ↦ ((max (φ z) 0 : ℝ) : EReal)) x =
      {w : EuclideanSpace ℝ (Fin n) | ∃ t ∈ Set.Icc (0 : ℝ) 1,
        ∃ γ ∈ subdifferential (innerₗ (EuclideanSpace ℝ (Fin n))) (fun z ↦ (φ z : EReal)) x,
          w = t • γ} :=
  subdifferential_innerₗ_posPart_of_eq_zero hφ_conv hφ_cont hx

/-- Positive-part subdifferential on `0 < φ x`: `∂(max(φ, 0))(x) = ∂φ(x)`. -/
theorem lem_posPart_subdiff_of_pos {n : ℕ} {φ : EuclideanSpace ℝ (Fin n) → ℝ}
    (hφ_conv : ConvexOn ℝ Set.univ φ) (hφ_cont : Continuous φ)
    {x : EuclideanSpace ℝ (Fin n)} (hx : 0 < φ x) :
    subdifferential (innerₗ (EuclideanSpace ℝ (Fin n)))
        (fun z ↦ ((max (φ z) 0 : ℝ) : EReal)) x =
      subdifferential (innerₗ (EuclideanSpace ℝ (Fin n))) (fun z ↦ (φ z : EReal)) x :=
  subdifferential_innerₗ_posPart_of_pos hφ_conv hφ_cont hx

/-- Nonsmooth Slater KKT optimality conditions for inequality-constrained convex programs on
`X ⊆ ℝ^n`. -/
theorem lem_nonsmooth_slater_kkt {n m : ℕ} {X : Set (EuclideanSpace ℝ (Fin n))}
    (hX_conv : Convex ℝ X) {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf_conv : ConvexOn ℝ Set.univ f) (hf_cont : Continuous f)
    {g : Fin m → EuclideanSpace ℝ (Fin n) → ℝ}
    (hg_conv : ∀ i, ConvexOn ℝ Set.univ (g i)) (hg_cont : ∀ i, Continuous (g i))
    (hsl : HasSlaterCondition X g) {xBar : EuclideanSpace ℝ (Fin n)}
    (hfeas : xBar ∈ ineqFeasibleSet X g)
    (hmin : IsMinOn f (ineqFeasibleSet X g) xBar) :
    ∃ (lam : Fin m → ℝ) (α : EuclideanSpace ℝ (Fin n)) (ξ : Fin m → EuclideanSpace ℝ (Fin n)),
      (∀ i, 0 ≤ lam i) ∧
      (∀ i, lam i * g i xBar = 0) ∧
      α ∈ subdifferential (innerₗ (EuclideanSpace ℝ (Fin n))) (fun z ↦ (f z : EReal)) xBar ∧
      (∀ i, ξ i ∈ subdifferential (innerₗ (EuclideanSpace ℝ (Fin n)))
        (fun z ↦ (g i z : EReal)) xBar) ∧
      -(α + ∑ i, lam i • ξ i) ∈ normalCone X xBar :=
  exists_nonsmooth_slater_kkt hX_conv hf_conv hf_cont hg_conv hg_cont hsl hfeas hmin

/-- First-order normal-cone optimality condition for minimizing a globally finite continuous
convex function over a convex set `X ⊆ ℝ^n`. -/
theorem lem_nonsmooth_convex_min_normalCone {n : ℕ} {X : Set (EuclideanSpace ℝ (Fin n))}
    (hX_conv : Convex ℝ X) {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf_conv : ConvexOn ℝ Set.univ f) (hf_cont : Continuous f)
    {xBar : EuclideanSpace ℝ (Fin n)} (hxBar : xBar ∈ X) (hmin : IsMinOn f X xBar) :
    ∃ α ∈ subdifferential (innerₗ (EuclideanSpace ℝ (Fin n))) (fun z ↦ (f z : EReal)) xBar,
      -α ∈ normalCone X xBar := by
  have hsl : HasSlaterCondition X (Fin.elim0 : Fin 0 → EuclideanSpace ℝ (Fin n) → ℝ) :=
    hasSlaterCondition_iff.2 ⟨xBar, hxBar, fun i ↦ Fin.elim0 i⟩
  have hfeas : xBar ∈ ineqFeasibleSet X (Fin.elim0 : Fin 0 → EuclideanSpace ℝ (Fin n) → ℝ) :=
    mem_ineqFeasibleSet_iff.2 ⟨hxBar, fun i ↦ Fin.elim0 i⟩
  have hmin' : IsMinOn f (ineqFeasibleSet X (Fin.elim0 : Fin 0 → EuclideanSpace ℝ (Fin n) → ℝ))
      xBar := by
    simpa [ineqFeasibleSet_of_isEmpty] using hmin
  obtain ⟨_, α, _, _, _, hα, _, hnorm⟩ := exists_nonsmooth_slater_kkt hX_conv hf_conv hf_cont
    (g := Fin.elim0) (fun i ↦ Fin.elim0 i) (fun i ↦ Fin.elim0 i) hsl hfeas hmin'
  simp only [Finset.univ_eq_empty, Finset.sum_empty, add_zero] at hnorm
  exact ⟨α, hα, hnorm⟩

end Papers.arxiv_2602_04122
