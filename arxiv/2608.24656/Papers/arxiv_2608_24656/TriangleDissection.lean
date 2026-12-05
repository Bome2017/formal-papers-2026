module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jonathan Lenchner, Rik Sengupta, "In Search
   of Melchior's Ordinary Points", arXiv:2608.24656v1, https://arxiv.org/abs/2608.24656v1, DOI:
   https://doi.org/10.1080/00029890.2026.2686073. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2608_24656.Defs

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Triangle Dissection and Finding an Ordinary Point Inside a Bisected Triangle

Formalizes the triangle dissection construction (Figure 2), Proposition 5.1
(`prop_special_ord_point`), and Corollary 5.2 (`cor_adj_triangles`) from Section 5 of *In Search
of Melchior's Ordinary Points* by Jonathan Lenchner and Rik Sengupta (`arXiv:2608.24656v1`):

* Cyclic rotation aliases `TriangularRegion.rot₁` and `TriangularRegion.rot₂` and invariance of
  `Bisects` under cyclic rotation of a triangular region's three bounding functionals.
* The two sub-triangles `TriangularRegion.subLeft` ($T_{21}$) and `TriangularRegion.subRight`
  ($T_{22}$) formed when a line $\ell_4 = \mathbb{P}(\ker(c_2 \alpha_2 - c_3 \alpha_3))$ with
  $c_2, c_3 > 0$ bisects a triangular region $T$ from its apex `vertex₁` to the opposite edge
  `line₁` at $v = [T.\mathrm{fromCoords}(0, c_3, c_2)]$ (Figure 2).
* Proper inclusion of the sub-triangle regions (`subLeft_region_ssubset`,
  `subRight_region_ssubset`), containment of original defining vertices inside sub-triangle defining
  vertices (`definingVertices_inter_subLeft_region_subset`,
  `definingVertices_inter_subRight_region_subset`), and disjointness of the bisecting line from the
  open interiors of both sub-triangles.
* The induction step lemma `exists_subTriangle_bisects_of_mem_bisectionPoint`: any projective line
  $M \notin \{\ell_1, \ell_4\}$ passing through the bisection vertex $v$ enters the interior of
  either `subLeft` or `subRight` and bisects it from $v$.
* Decreasing cardinality of the interior-entering line finset `TriangularRegion.interiorLines`,
  strong induction proof of **Proposition 5.1** (`prop_special_ord_point`), and **Corollary 5.2**
  (`cor_adj_triangles`).
-/

public section
noncomputable section

namespace Papers.arxiv_2608_24656

open Projectivization
open scoped LinearAlgebra.Projectivization Finset

namespace TriangularRegion

variable (T : TriangularRegion)

/-! ### Part 1: Cyclic rotation aliases `rot₁` and `rot₂` and rotation invariance of `Bisects` -/

/-- Single cyclic rotation `(α₁, α₂, α₃) ↦ (α₂, α₃, α₁)`, synonymous with `T.rotate`. -/
def rot₁ : TriangularRegion := T.rotate

/-- Double cyclic rotation `(α₁, α₂, α₃) ↦ (α₃, α₁, α₂)`, synonymous with `T.rotate.rotate`. -/
def rot₂ : TriangularRegion := T.rotate.rotate

@[simp] theorem rot₁_eq_rotate : T.rot₁ = T.rotate := by rfl
@[simp] theorem rot₂_eq_rotate_rotate : T.rot₂ = T.rotate.rotate := by rfl

@[ext] theorem ext {T₁ T₂ : TriangularRegion}
    (h₁ : T₁.α₁ = T₂.α₁) (h₂ : T₁.α₂ = T₂.α₂) (h₃ : T₁.α₃ = T₂.α₃) : T₁ = T₂ := by
  cases T₁; cases T₂; congr

@[simp] theorem rotate_rotate_rotate : T.rotate.rotate.rotate = T := by
  ext <;> simp

@[simp] theorem line₁_rotate : T.rotate.line₁ = T.line₂ := by
  rw [line₁_def, line₂_def, rotate_α₁]

@[simp] theorem line₂_rotate : T.rotate.line₂ = T.line₃ := by
  rw [line₂_def, line₃_def, rotate_α₂]

@[simp] theorem line₃_rotate : T.rotate.line₃ = T.line₁ := by
  rw [line₃_def, line₁_def, rotate_α₃]

theorem BisectsFromApex.bisects {T : TriangularRegion}
    {L : Projectivization.Subspace ℝ (Fin 3 → ℝ)}
    {v : ℙ ℝ (Fin 3 → ℝ)} (h : T.BisectsFromApex L v) : T.Bisects L v :=
  T.bisects_def.mpr (Or.inl h)

theorem BisectsFromApex.bisects_of_rotate {T : TriangularRegion}
    {L : Projectivization.Subspace ℝ (Fin 3 → ℝ)}
    {v : ℙ ℝ (Fin 3 → ℝ)} (h : T.rotate.BisectsFromApex L v) : T.Bisects L v :=
  T.bisects_def.mpr (Or.inr (Or.inl h))

theorem BisectsFromApex.bisects_of_rotate_rotate {T : TriangularRegion}
    {L : Projectivization.Subspace ℝ (Fin 3 → ℝ)}
    {v : ℙ ℝ (Fin 3 → ℝ)} (h : T.rotate.rotate.BisectsFromApex L v) : T.Bisects L v :=
  T.bisects_def.mpr (Or.inr (Or.inr h))

@[simp] theorem bisects_rotate_iff {L : Projectivization.Subspace ℝ (Fin 3 → ℝ)}
    {v : ℙ ℝ (Fin 3 → ℝ)} :
    T.rotate.Bisects L v ↔ T.Bisects L v := by
  rw [T.rotate.bisects_def, T.bisects_def, T.rotate_rotate_rotate]
  tauto

/-- If `T.Bisects L v`, then some cyclic rotation `T₀ ∈ {T, T.rot₁, T.rot₂}` with the same region,
interior, defining vertices, and arrangement membership satisfies `T₀.BisectsFromApex L v`. -/
theorem exists_rotate_bisectsFromApex_of_bisects
    {L : Projectivization.Subspace ℝ (Fin 3 → ℝ)} {v : ℙ ℝ (Fin 3 → ℝ)}
    (h : T.Bisects L v) :
    ∃ T₀ : TriangularRegion,
      (T₀ = T ∨ T₀ = T.rot₁ ∨ T₀ = T.rot₂) ∧
      T₀.region = T.region ∧
      T₀.interior = T.interior ∧
      T₀.definingVertices = T.definingVertices ∧
      (∀ 𝒜, T₀.InArrangement 𝒜 ↔ T.InArrangement 𝒜) ∧
      T₀.BisectsFromApex L v := by
  rcases T.bisects_def.mp h with h1 | h2 | h3
  · exact ⟨T, Or.inl rfl, rfl, rfl, rfl, fun _ ↦ Iff.rfl, h1⟩
  · exact ⟨T.rotate, Or.inr (Or.inl rfl), T.region_rotate, T.interior_rotate,
      T.definingVertices_rotate, fun _ ↦ T.inArrangement_rotate_iff, h2⟩
  · refine ⟨T.rotate.rotate, Or.inr (Or.inr rfl), ?_, ?_, ?_, ?_, h3⟩
    · simp
    · simp
    · simp
    · intro 𝒜; rw [inArrangement_rotate_iff, inArrangement_rotate_iff]

theorem BisectsFromApex.ne_line₁ {T : TriangularRegion}
    {L : Projectivization.Subspace ℝ (Fin 3 → ℝ)}
    {v : ℙ ℝ (Fin 3 → ℝ)} (h : T.BisectsFromApex L v) : L ≠ T.line₁ := by
  intro heq
  exact T.vertex₁_notMem_line₁ (heq ▸ (T.bisectsFromApex_def.mp h).2.1)

theorem BisectsFromApex.ne_line₂ {T : TriangularRegion}
    {L : Projectivization.Subspace ℝ (Fin 3 → ℝ)}
    {v : ℙ ℝ (Fin 3 → ℝ)} (h : T.BisectsFromApex L v) : L ≠ T.line₂ := by
  intro heq
  rcases (T.bisectsFromApex_def.mp h).2.2.1 with ⟨q, hq_int, hqL⟩
  exact T.notMem_interior_of_mem_line₂ (heq ▸ hqL) hq_int

theorem BisectsFromApex.ne_line₃ {T : TriangularRegion}
    {L : Projectivization.Subspace ℝ (Fin 3 → ℝ)}
    {v : ℙ ℝ (Fin 3 → ℝ)} (h : T.BisectsFromApex L v) : L ≠ T.line₃ := by
  intro heq
  rcases (T.bisectsFromApex_def.mp h).2.2.1 with ⟨q, hq_int, hqL⟩
  exact T.notMem_interior_of_mem_line₃ (heq ▸ hqL) hq_int

/-! ### Part 2: Figure 2 sub-triangles `subLeft` and `subRight` -/

/-- The left sub-triangle $T_{21}$ of Figure 2 formed when the line
$\mathbb{P}(\ker(c_2 \alpha_2 - c_3 \alpha_3))$ ($c_2, c_3 > 0$) bisects `T` from `vertex₁`,
bounded by `T.α₁`, `T.α₂`, and `-(c₂ • T.α₂ - c₃ • T.α₃)`. -/
def subLeft {c₂ c₃ : ℝ} (_hc₂ : 0 < c₂) (hc₃ : 0 < c₃) : TriangularRegion where
  α₁ := T.α₁
  α₂ := T.α₂
  α₃ := -(c₂ • T.α₂ - c₃ • T.α₃)
  ker_inf_eq_bot := by
    rw [eq_bot_iff]
    intro v hv
    simp only [Submodule.mem_inf, LinearMap.mem_ker] at hv
    rcases hv with ⟨⟨h1, h2⟩, h3⟩
    simp only [LinearMap.neg_apply, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul,
      h2, mul_zero, zero_sub, neg_neg, mul_eq_zero] at h3
    have h3' : T.α₃ v = 0 := h3.resolve_left hc₃.ne'
    rw [← T.ker_inf_eq_bot]
    exact ⟨⟨LinearMap.mem_ker.mpr h1, LinearMap.mem_ker.mpr h2⟩, LinearMap.mem_ker.mpr h3'⟩

/-- The right sub-triangle $T_{22}$ of Figure 2 formed when the line
$\mathbb{P}(\ker(c_2 \alpha_2 - c_3 \alpha_3))$ ($c_2, c_3 > 0$) bisects `T` from `vertex₁`,
bounded by `T.α₁`, `c₂ • T.α₂ - c₃ • T.α₃`, and `T.α₃`. -/
def subRight {c₂ c₃ : ℝ} (hc₂ : 0 < c₂) (_hc₃ : 0 < c₃) : TriangularRegion where
  α₁ := T.α₁
  α₂ := c₂ • T.α₂ - c₃ • T.α₃
  α₃ := T.α₃
  ker_inf_eq_bot := by
    rw [eq_bot_iff]
    intro v hv
    simp only [Submodule.mem_inf, LinearMap.mem_ker] at hv
    rcases hv with ⟨⟨h1, h2⟩, h3⟩
    simp only [LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul,
      h3, mul_zero, sub_zero, mul_eq_zero] at h2
    have h2' : T.α₂ v = 0 := h2.resolve_left hc₂.ne'
    rw [← T.ker_inf_eq_bot]
    exact ⟨⟨LinearMap.mem_ker.mpr h1, LinearMap.mem_ker.mpr h2'⟩, LinearMap.mem_ker.mpr h3⟩

@[simp] theorem subLeft_α₁ {c₂ c₃ : ℝ} (hc₂ : 0 < c₂) (hc₃ : 0 < c₃) :
    (T.subLeft hc₂ hc₃).α₁ = T.α₁ := by rfl

@[simp] theorem subLeft_α₂ {c₂ c₃ : ℝ} (hc₂ : 0 < c₂) (hc₃ : 0 < c₃) :
    (T.subLeft hc₂ hc₃).α₂ = T.α₂ := by rfl

@[simp] theorem subLeft_α₃ {c₂ c₃ : ℝ} (hc₂ : 0 < c₂) (hc₃ : 0 < c₃) :
    (T.subLeft hc₂ hc₃).α₃ = -(c₂ • T.α₂ - c₃ • T.α₃) := by rfl

@[simp] theorem subRight_α₁ {c₂ c₃ : ℝ} (hc₂ : 0 < c₂) (hc₃ : 0 < c₃) :
    (T.subRight hc₂ hc₃).α₁ = T.α₁ := by rfl

@[simp] theorem subRight_α₂ {c₂ c₃ : ℝ} (hc₂ : 0 < c₂) (hc₃ : 0 < c₃) :
    (T.subRight hc₂ hc₃).α₂ = c₂ • T.α₂ - c₃ • T.α₃ := by rfl

@[simp] theorem subRight_α₃ {c₂ c₃ : ℝ} (hc₂ : 0 < c₂) (hc₃ : 0 < c₃) :
    (T.subRight hc₂ hc₃).α₃ = T.α₃ := by rfl

@[simp] theorem subLeft_line₁ {c₂ c₃ : ℝ} (hc₂ : 0 < c₂) (hc₃ : 0 < c₃) :
    (T.subLeft hc₂ hc₃).line₁ = T.line₁ := by
  rw [line₁_def, line₁_def, subLeft_α₁]

@[simp] theorem subLeft_line₂ {c₂ c₃ : ℝ} (hc₂ : 0 < c₂) (hc₃ : 0 < c₃) :
    (T.subLeft hc₂ hc₃).line₂ = T.line₂ := by
  rw [line₂_def, line₂_def, subLeft_α₂]

@[simp] theorem subLeft_line₃ {c₂ c₃ : ℝ} (hc₂ : 0 < c₂) (hc₃ : 0 < c₃) :
    (T.subLeft hc₂ hc₃).line₃ = projLineOfDual (c₂ • T.α₂ - c₃ • T.α₃) := by
  rw [line₃_def, subLeft_α₃, projLineOfDual_neg]

@[simp] theorem subRight_line₁ {c₂ c₃ : ℝ} (hc₂ : 0 < c₂) (hc₃ : 0 < c₃) :
    (T.subRight hc₂ hc₃).line₁ = T.line₁ := by
  rw [line₁_def, line₁_def, subRight_α₁]

@[simp] theorem subRight_line₂ {c₂ c₃ : ℝ} (hc₂ : 0 < c₂) (hc₃ : 0 < c₃) :
    (T.subRight hc₂ hc₃).line₂ = projLineOfDual (c₂ • T.α₂ - c₃ • T.α₃) := by
  rw [line₂_def, subRight_α₂]

@[simp] theorem subRight_line₃ {c₂ c₃ : ℝ} (hc₂ : 0 < c₂) (hc₃ : 0 < c₃) :
    (T.subRight hc₂ hc₃).line₃ = T.line₃ := by
  rw [line₃_def, line₃_def, subRight_α₃]

theorem subLeft_inArrangement {𝒜 : Finset (Projectivization.Subspace ℝ (Fin 3 → ℝ))}
    {c₂ c₃ : ℝ} (hc₂ : 0 < c₂) (hc₃ : 0 < c₃)
    (hT : T.InArrangement 𝒜) (hL : projLineOfDual (c₂ • T.α₂ - c₃ • T.α₃) ∈ 𝒜) :
    (T.subLeft hc₂ hc₃).InArrangement 𝒜 := by
  rw [inArrangement_iff] at hT ⊢
  exact ⟨by simpa using hT.1, by simpa using hT.2.1, by simpa using hL⟩

theorem subRight_inArrangement {𝒜 : Finset (Projectivization.Subspace ℝ (Fin 3 → ℝ))}
    {c₂ c₃ : ℝ} (hc₂ : 0 < c₂) (hc₃ : 0 < c₃)
    (hT : T.InArrangement 𝒜) (hL : projLineOfDual (c₂ • T.α₂ - c₃ • T.α₃) ∈ 𝒜) :
    (T.subRight hc₂ hc₃).InArrangement 𝒜 := by
  rw [inArrangement_iff] at hT ⊢
  exact ⟨by simpa using hT.1, by simpa using hL, by simpa using hT.2.2⟩

theorem subLeft_region_subset {c₂ c₃ : ℝ} (hc₂ : 0 < c₂) (hc₃ : 0 < c₃) :
    (T.subLeft hc₂ hc₃).region ⊆ T.region := by
  intro p hp
  rw [mem_region_iff] at hp ⊢
  simp only [subLeft_α₁, subLeft_α₂, subLeft_α₃, LinearMap.neg_apply, LinearMap.sub_apply,
    LinearMap.smul_apply, smul_eq_mul] at hp
  rcases hp with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
  · left; refine ⟨h1, h2, by nlinarith⟩
  · right; refine ⟨h1, h2, by nlinarith⟩

theorem subRight_region_subset {c₂ c₃ : ℝ} (hc₂ : 0 < c₂) (hc₃ : 0 < c₃) :
    (T.subRight hc₂ hc₃).region ⊆ T.region := by
  intro p hp
  rw [mem_region_iff] at hp ⊢
  simp only [subRight_α₁, subRight_α₂, subRight_α₃, LinearMap.sub_apply,
    LinearMap.smul_apply, smul_eq_mul] at hp
  rcases hp with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
  · left; refine ⟨h1, by nlinarith, h3⟩
  · right; refine ⟨h1, by nlinarith, h3⟩

theorem subLeft_interior_subset {c₂ c₃ : ℝ} (hc₂ : 0 < c₂) (hc₃ : 0 < c₃) :
    (T.subLeft hc₂ hc₃).interior ⊆ T.interior := by
  intro p hp
  rw [mem_interior_iff] at hp ⊢
  simp only [subLeft_α₁, subLeft_α₂, subLeft_α₃, LinearMap.neg_apply, LinearMap.sub_apply,
    LinearMap.smul_apply, smul_eq_mul] at hp
  rcases hp with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
  · left; refine ⟨h1, h2, by nlinarith⟩
  · right; refine ⟨h1, h2, by nlinarith⟩

theorem subRight_interior_subset {c₂ c₃ : ℝ} (hc₂ : 0 < c₂) (hc₃ : 0 < c₃) :
    (T.subRight hc₂ hc₃).interior ⊆ T.interior := by
  intro p hp
  rw [mem_interior_iff] at hp ⊢
  simp only [subRight_α₁, subRight_α₂, subRight_α₃, LinearMap.sub_apply,
    LinearMap.smul_apply, smul_eq_mul] at hp
  rcases hp with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
  · left; refine ⟨h1, by nlinarith, h3⟩
  · right; refine ⟨h1, by nlinarith, h3⟩

theorem vertex₂_notMem_subLeft_region {c₂ c₃ : ℝ} (hc₂ : 0 < c₂) (hc₃ : 0 < c₃) :
    T.vertex₂ ∉ (T.subLeft hc₂ hc₃).region := by
  rw [T.vertex₂_def, (T.subLeft hc₂ hc₃).mk_mem_region_iff]
  simp only [subLeft_α₁, subLeft_α₂, subLeft_α₃, LinearMap.neg_apply, LinearMap.sub_apply,
    LinearMap.smul_apply, smul_eq_mul, α₁_fromCoords, α₂_fromCoords, α₃_fromCoords]
  rintro (⟨-, -, h3⟩ | ⟨-, h2, -⟩) <;> linarith

theorem vertex₃_notMem_subRight_region {c₂ c₃ : ℝ} (hc₂ : 0 < c₂) (hc₃ : 0 < c₃) :
    T.vertex₃ ∉ (T.subRight hc₂ hc₃).region := by
  rw [T.vertex₃_def, (T.subRight hc₂ hc₃).mk_mem_region_iff]
  simp only [subRight_α₁, subRight_α₂, subRight_α₃, LinearMap.sub_apply,
    LinearMap.smul_apply, smul_eq_mul, α₁_fromCoords, α₂_fromCoords, α₃_fromCoords]
  rintro (⟨-, h2, -⟩ | ⟨-, -, h3⟩) <;> linarith

theorem subLeft_region_ssubset {c₂ c₃ : ℝ} (hc₂ : 0 < c₂) (hc₃ : 0 < c₃) :
    (T.subLeft hc₂ hc₃).region ⊂ T.region :=
  ⟨T.subLeft_region_subset hc₂ hc₃,
    fun h ↦ T.vertex₂_notMem_subLeft_region hc₂ hc₃ (h T.vertex₂_mem_region)⟩

theorem subRight_region_ssubset {c₂ c₃ : ℝ} (hc₂ : 0 < c₂) (hc₃ : 0 < c₃) :
    (T.subRight hc₂ hc₃).region ⊂ T.region :=
  ⟨T.subRight_region_subset hc₂ hc₃,
    fun h ↦ T.vertex₃_notMem_subRight_region hc₂ hc₃ (h T.vertex₃_mem_region)⟩

theorem bisector_disjoint_subLeft_interior {c₂ c₃ : ℝ} (hc₂ : 0 < c₂) (hc₃ : 0 < c₃) :
    ¬ ((T.subLeft hc₂ hc₃).interior ∩
        (projLineOfDual (c₂ • T.α₂ - c₃ • T.α₃) : Set (ℙ ℝ (Fin 3 → ℝ)))).Nonempty := by
  rintro ⟨p, hp_int, hp_line⟩
  have hp_line₃ : p ∈ (T.subLeft hc₂ hc₃).line₃ := by simpa using hp_line
  exact (T.subLeft hc₂ hc₃).notMem_interior_of_mem_line₃ hp_line₃ hp_int

theorem bisector_disjoint_subRight_interior {c₂ c₃ : ℝ} (hc₂ : 0 < c₂) (hc₃ : 0 < c₃) :
    ¬ ((T.subRight hc₂ hc₃).interior ∩
        (projLineOfDual (c₂ • T.α₂ - c₃ • T.α₃) : Set (ℙ ℝ (Fin 3 → ℝ)))).Nonempty := by
  rintro ⟨p, hp_int, hp_line⟩
  have hp_line₂ : p ∈ (T.subRight hc₂ hc₃).line₂ := by simpa using hp_line
  exact (T.subRight hc₂ hc₃).notMem_interior_of_mem_line₂ hp_line₂ hp_int

@[simp] theorem subLeft_vertex₁_eq {c₂ c₃ : ℝ} (hc₂ : 0 < c₂) (hc₃ : 0 < c₃) :
    (T.subLeft hc₂ hc₃).vertex₁ = T.vertex₁ := by
  symm
  rw [← (T.subLeft hc₂ hc₃).mem_line₂_and_line₃_iff, subLeft_line₂, subLeft_line₃]
  refine ⟨T.vertex₁_mem_line₂, ?_⟩
  rw [T.vertex₁_def, mk_mem_projLineOfDual_iff]; simp

@[simp] theorem subLeft_vertex₂_eq {c₂ c₃ : ℝ} (hc₂ : 0 < c₂) (hc₃ : 0 < c₃) :
    (T.subLeft hc₂ hc₃).vertex₂ =
      Projectivization.mk ℝ (T.fromCoords 0 c₃ c₂) (by simp [hc₃.ne']) := by
  symm
  rw [← (T.subLeft hc₂ hc₃).mem_line₁_and_line₃_iff, subLeft_line₁, subLeft_line₃]
  refine ⟨?_, ?_⟩
  · rw [T.line₁_def, mk_mem_projLineOfDual_iff]; simp
  · rw [mk_mem_projLineOfDual_iff]; simp; ring

@[simp] theorem subLeft_vertex₃_eq {c₂ c₃ : ℝ} (hc₂ : 0 < c₂) (hc₃ : 0 < c₃) :
    (T.subLeft hc₂ hc₃).vertex₃ = T.vertex₃ := by
  symm
  rw [← (T.subLeft hc₂ hc₃).mem_line₁_and_line₂_iff, subLeft_line₁, subLeft_line₂]
  exact ⟨T.vertex₃_mem_line₁, T.vertex₃_mem_line₂⟩

@[simp] theorem subRight_vertex₁_eq {c₂ c₃ : ℝ} (hc₂ : 0 < c₂) (hc₃ : 0 < c₃) :
    (T.subRight hc₂ hc₃).vertex₁ = T.vertex₁ := by
  symm
  rw [← (T.subRight hc₂ hc₃).mem_line₂_and_line₃_iff, subRight_line₂, subRight_line₃]
  refine ⟨?_, T.vertex₁_mem_line₃⟩
  rw [T.vertex₁_def, mk_mem_projLineOfDual_iff]; simp

@[simp] theorem subRight_vertex₂_eq {c₂ c₃ : ℝ} (hc₂ : 0 < c₂) (hc₃ : 0 < c₃) :
    (T.subRight hc₂ hc₃).vertex₂ = T.vertex₂ := by
  symm
  rw [← (T.subRight hc₂ hc₃).mem_line₁_and_line₃_iff, subRight_line₁, subRight_line₃]
  exact ⟨T.vertex₂_mem_line₁, T.vertex₂_mem_line₃⟩

@[simp] theorem subRight_vertex₃_eq {c₂ c₃ : ℝ} (hc₂ : 0 < c₂) (hc₃ : 0 < c₃) :
    (T.subRight hc₂ hc₃).vertex₃ =
      Projectivization.mk ℝ (T.fromCoords 0 c₃ c₂) (by simp [hc₃.ne']) := by
  symm
  rw [← (T.subRight hc₂ hc₃).mem_line₁_and_line₂_iff, subRight_line₁, subRight_line₂]
  refine ⟨?_, ?_⟩
  · rw [T.line₁_def, mk_mem_projLineOfDual_iff]; simp
  · rw [mk_mem_projLineOfDual_iff]; simp; ring

/-- Any defining vertex of `T` that lies in `(T.subLeft hc₂ hc₃).region` is also a defining vertex
of `T.subLeft hc₂ hc₃`. -/
theorem definingVertices_inter_subLeft_region_subset {c₂ c₃ : ℝ} (hc₂ : 0 < c₂) (hc₃ : 0 < c₃) :
    (T.definingVertices : Set (ℙ ℝ (Fin 3 → ℝ))) ∩ (T.subLeft hc₂ hc₃).region ⊆
      ((T.subLeft hc₂ hc₃).definingVertices : Set (ℙ ℝ (Fin 3 → ℝ))) := by
  rintro p ⟨hp_def, hp_reg⟩
  rw [Finset.mem_coe, T.mem_definingVertices_iff] at hp_def
  rw [Finset.mem_coe, (T.subLeft hc₂ hc₃).mem_definingVertices_iff,
    T.subLeft_vertex₁_eq hc₂ hc₃, T.subLeft_vertex₃_eq hc₂ hc₃]
  rcases hp_def with rfl | rfl | rfl
  · exact Or.inl rfl
  · exact False.elim (T.vertex₂_notMem_subLeft_region hc₂ hc₃ hp_reg)
  · exact Or.inr (Or.inr rfl)

/-- Any defining vertex of `T` that lies in `(T.subRight hc₂ hc₃).region` is also a defining vertex
of `T.subRight hc₂ hc₃`. -/
theorem definingVertices_inter_subRight_region_subset {c₂ c₃ : ℝ} (hc₂ : 0 < c₂) (hc₃ : 0 < c₃) :
    (T.definingVertices : Set (ℙ ℝ (Fin 3 → ℝ))) ∩ (T.subRight hc₂ hc₃).region ⊆
      ((T.subRight hc₂ hc₃).definingVertices : Set (ℙ ℝ (Fin 3 → ℝ))) := by
  rintro p ⟨hp_def, hp_reg⟩
  rw [Finset.mem_coe, T.mem_definingVertices_iff] at hp_def
  rw [Finset.mem_coe, (T.subRight hc₂ hc₃).mem_definingVertices_iff,
    T.subRight_vertex₁_eq hc₂ hc₃, T.subRight_vertex₂_eq hc₂ hc₃]
  rcases hp_def with rfl | rfl | rfl
  · exact Or.inl rfl
  · exact Or.inr (Or.inl rfl)
  · exact False.elim (T.vertex₃_notMem_subRight_region hc₂ hc₃ hp_reg)

/-! ### Part 3: Induction step — bisection of `subLeft` or `subRight` from the bisection point -/

/-- **Induction step for Proposition 5.1 (Figure 2)**: If
`L = projLineOfDual (c₂ • T.α₂ - c₃ • T.α₃)` ($c_2, c_3 > 0$) bisects `T` from `vertex₁` and meets
`T.line₁` at `v = [T.fromCoords 0 c₃ c₂]`, then any projective line `M` passing through `v` with
`M ≠ T.line₁` and `M ≠ L` bisects either `(T.subLeft hc₂ hc₃).rot₁` or `(T.subRight hc₂ hc₃).rot₂`
from its apex `v`. -/
theorem exists_subTriangle_bisects_of_mem_bisectionPoint
    {c₂ c₃ : ℝ} (hc₂ : 0 < c₂) (hc₃ : 0 < c₃)
    {M : Projectivization.Subspace ℝ (Fin 3 → ℝ)}
    (hM : Module.finrank ℝ M.submodule = 2)
    (hvM : Projectivization.mk ℝ (T.fromCoords 0 c₃ c₂) (by simp [hc₃.ne']) ∈ M)
    (hne₁ : M ≠ T.line₁)
    (hneL : M ≠ projLineOfDual (c₂ • T.α₂ - c₃ • T.α₃)) :
    (∃ v', (T.subLeft hc₂ hc₃).rot₁.BisectsFromApex M v') ∨
      (∃ v', (T.subRight hc₂ hc₃).rot₂.BisectsFromApex M v') := by
  obtain ⟨γ, hγ0, rfl⟩ := exists_dual_of_finrank_two hM
  rw [mk_mem_projLineOfDual_iff] at hvM
  set d₁ := γ (T.fromCoords 1 0 0)
  set d₂ := γ (T.fromCoords 0 1 0)
  set d₃ := γ (T.fromCoords 0 0 1)
  have hγ_comb : γ = d₁ • T.α₁ + d₂ • T.α₂ + d₃ • T.α₃ := T.dual_eq_comb γ
  have hv_rel : d₂ * c₃ + d₃ * c₂ = 0 := by
    have h0 := hvM
    rw [hγ_comb] at h0
    simp only [LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
      α₁_fromCoords, α₂_fromCoords, α₃_fromCoords] at h0
    linarith
  set b := d₂ / c₂
  have hd₂ : d₂ = b * c₂ := (div_mul_cancel₀ d₂ hc₂.ne').symm
  have hd₃ : d₃ = -(b * c₃) := by
    apply mul_right_cancel₀ hc₂.ne'
    calc d₃ * c₂ = -(d₂ * c₃) := by linarith
      _ = -(b * c₃) * c₂ := by rw [hd₂]; ring
  have hγ_eq : γ = d₁ • T.α₁ + b • (c₂ • T.α₂ - c₃ • T.α₃) := by
    rw [hγ_comb, hd₂, hd₃]
    ext x; simp; ring
  have hd₁_ne : d₁ ≠ 0 := by
    intro hd₁0
    have hγ_b : γ = b • (c₂ • T.α₂ - c₃ • T.α₃) := by
      rw [hγ_eq, hd₁0, zero_smul, zero_add]
    have hb0 : b ≠ 0 := fun hb ↦ hγ0 (by rw [hγ_b, hb, zero_smul])
    exact hneL ((projLineOfDual_eq_iff hγ0 (T.sub_comb_ne_zero hc₂)).mpr ⟨b, hb0, hγ_b⟩)
  have hb_ne : b ≠ 0 := by
    intro hb0
    have hγ_d₁ : γ = d₁ • T.α₁ := by
      rw [hγ_eq, hb0, zero_smul, add_zero]
    rw [T.line₁_def] at hne₁
    exact hne₁ ((projLineOfDual_eq_iff hγ0 T.α₁_ne_zero).mpr ⟨d₁, hd₁_ne, hγ_d₁⟩)
  rcases lt_or_gt_of_ne hd₁_ne with hd₁_neg | hd₁_pos <;>
    rcases lt_or_gt_of_ne hb_ne with hb_neg | hb_pos
  · left
    have heq : projLineOfDual γ =
        projLineOfDual ((-b) • (T.subLeft hc₂ hc₃).rot₁.α₂ -
          (-d₁) • (T.subLeft hc₂ hc₃).rot₁.α₃) := by
      congr 1; rw [hγ_eq]; ext x; simp; ring
    rw [heq]
    exact ⟨_, (T.subLeft hc₂ hc₃).rot₁.bisectsFromApex_of_pos_comb
      (neg_pos.mpr hb_neg) (neg_pos.mpr hd₁_neg)⟩
  · right
    have heq : projLineOfDual γ =
        projLineOfDual ((-d₁) • (T.subRight hc₂ hc₃).rot₂.α₂ -
          b • (T.subRight hc₂ hc₃).rot₂.α₃) := by
      rw [← projLineOfDual_neg γ]
      congr 1; rw [hγ_eq]; ext x; simp; ring
    rw [heq]
    exact ⟨_, (T.subRight hc₂ hc₃).rot₂.bisectsFromApex_of_pos_comb
      (neg_pos.mpr hd₁_neg) hb_pos⟩
  · right
    have heq : projLineOfDual γ =
        projLineOfDual (d₁ • (T.subRight hc₂ hc₃).rot₂.α₂ -
          (-b) • (T.subRight hc₂ hc₃).rot₂.α₃) := by
      congr 1; rw [hγ_eq]; ext x; simp
    rw [heq]
    exact ⟨_, (T.subRight hc₂ hc₃).rot₂.bisectsFromApex_of_pos_comb
      hd₁_pos (neg_pos.mpr hb_neg)⟩
  · left
    have heq : projLineOfDual γ =
        projLineOfDual (b • (T.subLeft hc₂ hc₃).rot₁.α₂ -
          d₁ • (T.subLeft hc₂ hc₃).rot₁.α₃) := by
      rw [← projLineOfDual_neg γ]
      congr 1; rw [hγ_eq]; ext x; simp; ring
    rw [heq]
    exact ⟨_, (T.subLeft hc₂ hc₃).rot₁.bisectsFromApex_of_pos_comb hb_pos hd₁_pos⟩

/-! ### Part 4: Finset `interiorLines` of lines entering the interior of a triangular region -/

/-- The finite set of lines in `𝒜` that pass into the open interior `T.interior` of `T`. -/
def interiorLines (𝒜 : Finset (Projectivization.Subspace ℝ (Fin 3 → ℝ))) :
    Finset (Projectivization.Subspace ℝ (Fin 3 → ℝ)) := by
  classical
  exact 𝒜.filter fun M ↦ (T.interior ∩ (M : Set (ℙ ℝ (Fin 3 → ℝ)))).Nonempty

@[simp] theorem mem_interiorLines_iff {𝒜 : Finset (Projectivization.Subspace ℝ (Fin 3 → ℝ))}
    {M : Projectivization.Subspace ℝ (Fin 3 → ℝ)} :
    M ∈ T.interiorLines 𝒜 ↔
      M ∈ 𝒜 ∧ (T.interior ∩ (M : Set (ℙ ℝ (Fin 3 → ℝ)))).Nonempty := by
  classical
  simp [interiorLines]

@[simp] theorem interiorLines_rotate (𝒜 : Finset (Projectivization.Subspace ℝ (Fin 3 → ℝ))) :
    T.rotate.interiorLines 𝒜 = T.interiorLines 𝒜 := by
  ext M; simp

theorem BisectsFromApex.mem_interiorLines {T : TriangularRegion}
    {𝒜 : Finset (Projectivization.Subspace ℝ (Fin 3 → ℝ))}
    {L : Projectivization.Subspace ℝ (Fin 3 → ℝ)} {v : ℙ ℝ (Fin 3 → ℝ)}
    (hL : L ∈ 𝒜) (hbis : T.BisectsFromApex L v) :
    L ∈ T.interiorLines 𝒜 :=
  T.mem_interiorLines_iff.mpr ⟨hL, (T.bisectsFromApex_def.mp hbis).2.2.1⟩

theorem Bisects.mem_interiorLines {T : TriangularRegion}
    {𝒜 : Finset (Projectivization.Subspace ℝ (Fin 3 → ℝ))}
    {L : Projectivization.Subspace ℝ (Fin 3 → ℝ)} {v : ℙ ℝ (Fin 3 → ℝ)}
    (hL : L ∈ 𝒜) (hbis : T.Bisects L v) :
    L ∈ T.interiorLines 𝒜 := by
  rcases T.bisects_def.mp hbis with h1 | h2 | h3
  · exact h1.mem_interiorLines hL
  · simpa using h2.mem_interiorLines hL
  · simpa using h3.mem_interiorLines hL

theorem subLeft_interiorLines_subset
    {𝒜 : Finset (Projectivization.Subspace ℝ (Fin 3 → ℝ))}
    {c₂ c₃ : ℝ} (hc₂ : 0 < c₂) (hc₃ : 0 < c₃) :
    (T.subLeft hc₂ hc₃).interiorLines 𝒜 ⊆ T.interiorLines 𝒜 := by
  intro M hM
  rw [mem_interiorLines_iff] at hM ⊢
  exact ⟨hM.1, hM.2.mono (Set.inter_subset_inter_left _ (T.subLeft_interior_subset hc₂ hc₃))⟩

theorem subRight_interiorLines_subset
    {𝒜 : Finset (Projectivization.Subspace ℝ (Fin 3 → ℝ))}
    {c₂ c₃ : ℝ} (hc₂ : 0 < c₂) (hc₃ : 0 < c₃) :
    (T.subRight hc₂ hc₃).interiorLines 𝒜 ⊆ T.interiorLines 𝒜 := by
  intro M hM
  rw [mem_interiorLines_iff] at hM ⊢
  exact ⟨hM.1, hM.2.mono (Set.inter_subset_inter_left _ (T.subRight_interior_subset hc₂ hc₃))⟩

theorem bisector_notMem_subLeft_interiorLines
    {𝒜 : Finset (Projectivization.Subspace ℝ (Fin 3 → ℝ))}
    {c₂ c₃ : ℝ} (hc₂ : 0 < c₂) (hc₃ : 0 < c₃) :
    projLineOfDual (c₂ • T.α₂ - c₃ • T.α₃) ∉ (T.subLeft hc₂ hc₃).interiorLines 𝒜 := by
  rw [mem_interiorLines_iff]
  rintro ⟨-, hne⟩
  exact T.bisector_disjoint_subLeft_interior hc₂ hc₃ hne

theorem bisector_notMem_subRight_interiorLines
    {𝒜 : Finset (Projectivization.Subspace ℝ (Fin 3 → ℝ))}
    {c₂ c₃ : ℝ} (hc₂ : 0 < c₂) (hc₃ : 0 < c₃) :
    projLineOfDual (c₂ • T.α₂ - c₃ • T.α₃) ∉ (T.subRight hc₂ hc₃).interiorLines 𝒜 := by
  rw [mem_interiorLines_iff]
  rintro ⟨-, hne⟩
  exact T.bisector_disjoint_subRight_interior hc₂ hc₃ hne

theorem card_subLeft_interiorLines_lt
    {𝒜 : Finset (Projectivization.Subspace ℝ (Fin 3 → ℝ))}
    {c₂ c₃ : ℝ} (hc₂ : 0 < c₂) (hc₃ : 0 < c₃)
    (hL : projLineOfDual (c₂ • T.α₂ - c₃ • T.α₃) ∈ 𝒜) :
    ((T.subLeft hc₂ hc₃).interiorLines 𝒜).card < (T.interiorLines 𝒜).card := by
  classical
  have hmem : projLineOfDual (c₂ • T.α₂ - c₃ • T.α₃) ∈ T.interiorLines 𝒜 :=
    (T.bisectsFromApex_of_pos_comb hc₂ hc₃).mem_interiorLines hL
  have hsub : (T.subLeft hc₂ hc₃).interiorLines 𝒜 ⊆
      (T.interiorLines 𝒜).erase (projLineOfDual (c₂ • T.α₂ - c₃ • T.α₃)) := by
    intro M hM
    rw [Finset.mem_erase]
    refine ⟨?_, T.subLeft_interiorLines_subset hc₂ hc₃ hM⟩
    rintro rfl
    exact T.bisector_notMem_subLeft_interiorLines hc₂ hc₃ hM
  exact lt_of_le_of_lt (Finset.card_le_card hsub) (Finset.card_erase_lt_of_mem hmem)

theorem card_subRight_interiorLines_lt
    {𝒜 : Finset (Projectivization.Subspace ℝ (Fin 3 → ℝ))}
    {c₂ c₃ : ℝ} (hc₂ : 0 < c₂) (hc₃ : 0 < c₃)
    (hL : projLineOfDual (c₂ • T.α₂ - c₃ • T.α₃) ∈ 𝒜) :
    ((T.subRight hc₂ hc₃).interiorLines 𝒜).card < (T.interiorLines 𝒜).card := by
  classical
  have hmem : projLineOfDual (c₂ • T.α₂ - c₃ • T.α₃) ∈ T.interiorLines 𝒜 :=
    (T.bisectsFromApex_of_pos_comb hc₂ hc₃).mem_interiorLines hL
  have hsub : (T.subRight hc₂ hc₃).interiorLines 𝒜 ⊆
      (T.interiorLines 𝒜).erase (projLineOfDual (c₂ • T.α₂ - c₃ • T.α₃)) := by
    intro M hM
    rw [Finset.mem_erase]
    refine ⟨?_, T.subRight_interiorLines_subset hc₂ hc₃ hM⟩
    rintro rfl
    exact T.bisector_notMem_subRight_interiorLines hc₂ hc₃ hM
  exact lt_of_le_of_lt (Finset.card_le_card hsub) (Finset.card_erase_lt_of_mem hmem)

end TriangularRegion

/-! ### Part 5: Proposition 5.1 (`prop_special_ord_point`) & Corollary 5.2 (`cor_adj_triangles`) -/

/-- Strong form of **Proposition 5.1** (`prop_special_ord_point`) additionally tracking the
invariant `(T.definingVertices : Set _) ∩ T'.region ⊆ (T'.definingVertices : Set _)` across
recursive triangle dissections. -/
theorem prop_special_ord_point_strong
    {𝒜 : Finset (Projectivization.Subspace ℝ (Fin 3 → ℝ))}
    (h𝒜 : IsProjectiveLineArrangement 𝒜)
    {T : TriangularRegion} (hT : T.InArrangement 𝒜)
    {L : Projectivization.Subspace ℝ (Fin 3 → ℝ)} (hL : L ∈ 𝒜)
    {v : ℙ ℝ (Fin 3 → ℝ)} (hbis : T.Bisects L v) :
    IsOrdinaryPoint 𝒜 v ∨
      ∃ (T' : TriangularRegion) (L' : Projectivization.Subspace ℝ (Fin 3 → ℝ))
        (v' : ℙ ℝ (Fin 3 → ℝ)),
        T'.InArrangement 𝒜 ∧ T'.region ⊂ T.region ∧
          (T.definingVertices : Set (ℙ ℝ (Fin 3 → ℝ))) ∩ T'.region ⊆
            (T'.definingVertices : Set (ℙ ℝ (Fin 3 → ℝ))) ∧
          L' ∈ 𝒜 ∧ T'.Bisects L' v' ∧ IsOrdinaryPoint 𝒜 v' := by
  have hmain : ∀ n : ℕ, ∀ {T : TriangularRegion} (hT : T.InArrangement 𝒜)
      {L : Projectivization.Subspace ℝ (Fin 3 → ℝ)} (hL : L ∈ 𝒜)
      {v : ℙ ℝ (Fin 3 → ℝ)} (hbis : T.Bisects L v),
      (T.interiorLines 𝒜).card = n →
      IsOrdinaryPoint 𝒜 v ∨
        ∃ (T' : TriangularRegion) (L' : Projectivization.Subspace ℝ (Fin 3 → ℝ))
          (v' : ℙ ℝ (Fin 3 → ℝ)),
          T'.InArrangement 𝒜 ∧ T'.region ⊂ T.region ∧
            (T.definingVertices : Set (ℙ ℝ (Fin 3 → ℝ))) ∩ T'.region ⊆
              (T'.definingVertices : Set (ℙ ℝ (Fin 3 → ℝ))) ∧
            L' ∈ 𝒜 ∧ T'.Bisects L' v' ∧ IsOrdinaryPoint 𝒜 v' := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro T hT L hL v hbis hcard
      by_cases hord : IsOrdinaryPoint 𝒜 v
      · exact Or.inl hord
      · right
        obtain ⟨T₀, -, hreg₀, hint₀, hdef₀, hArr₀, hbis₀⟩ :=
          T.exists_rotate_bisectsFromApex_of_bisects hbis
        have hT₀ : T₀.InArrangement 𝒜 := (hArr₀ 𝒜).mpr hT
        have hT₀_line₁ : T₀.line₁ ∈ 𝒜 := ((T₀.inArrangement_iff 𝒜).mp hT₀).1
        have hbis₀_parts := T₀.bisectsFromApex_def.mp hbis₀
        have hv_line₁ : v ∈ T₀.line₁ :=
          (T₀.mem_oppositeEdge_iff.mp hbis₀_parts.2.2.2.1).2
        have hv_L : v ∈ L := hbis₀_parts.2.2.2.2
        have hcard₀ : (T₀.interiorLines 𝒜).card = n := by
          have hintLines : T₀.interiorLines 𝒜 = T.interiorLines 𝒜 := by
            ext M; simp [hint₀]
          rw [hintLines, hcard]
        obtain ⟨M, hM𝒜, hvM, hM_ne₁, hM_neL⟩ :=
          exists_third_line_of_not_isOrdinaryPoint hT₀_line₁ hL hbis₀.ne_line₁.symm
            hv_line₁ hv_L hord
        have hM_finrank : Module.finrank ℝ M.submodule = 2 :=
          (isProjectiveLineArrangement_iff 𝒜).mp h𝒜 M hM𝒜
        obtain ⟨c₂, c₃, hc₂, hc₃, hL_eq, hv_eq⟩ := T₀.bisectsFromApex_iff.mp hbis₀
        have hL_comb_mem : projLineOfDual (c₂ • T₀.α₂ - c₃ • T₀.α₃) ∈ 𝒜 := hL_eq ▸ hL
        have hstep :
            ∃ (T₁ : TriangularRegion) (v₁ : ℙ ℝ (Fin 3 → ℝ)),
              T₁.InArrangement 𝒜 ∧
              T₁.region ⊂ T.region ∧
              (T.definingVertices : Set (ℙ ℝ (Fin 3 → ℝ))) ∩ T₁.region ⊆
                (T₁.definingVertices : Set (ℙ ℝ (Fin 3 → ℝ))) ∧
              (T₁.interiorLines 𝒜).card < n ∧
              T₁.Bisects M v₁ := by
          rcases T₀.exists_subTriangle_bisects_of_mem_bisectionPoint hc₂ hc₃ hM_finrank
              (hv_eq ▸ hvM) hM_ne₁ (hL_eq ▸ hM_neL) with
            ⟨v₁, hbis₁⟩ | ⟨v₁, hbis₁⟩
          · refine ⟨(T₀.subLeft hc₂ hc₃).rot₁, v₁, ?_, ?_, ?_, ?_, hbis₁.bisects⟩
            · rw [TriangularRegion.rot₁_eq_rotate, TriangularRegion.inArrangement_rotate_iff]
              exact T₀.subLeft_inArrangement hc₂ hc₃ hT₀ hL_comb_mem
            · rw [TriangularRegion.rot₁_eq_rotate, TriangularRegion.region_rotate, ← hreg₀]
              exact T₀.subLeft_region_ssubset hc₂ hc₃
            · rw [TriangularRegion.rot₁_eq_rotate, TriangularRegion.region_rotate,
                TriangularRegion.definingVertices_rotate, ← hdef₀]
              exact T₀.definingVertices_inter_subLeft_region_subset hc₂ hc₃
            · rw [TriangularRegion.rot₁_eq_rotate, TriangularRegion.interiorLines_rotate, ← hcard₀]
              exact T₀.card_subLeft_interiorLines_lt hc₂ hc₃ hL_comb_mem
          · refine ⟨(T₀.subRight hc₂ hc₃).rot₂, v₁, ?_, ?_, ?_, ?_, hbis₁.bisects⟩
            · rw [TriangularRegion.rot₂_eq_rotate_rotate,
                TriangularRegion.inArrangement_rotate_iff,
                TriangularRegion.inArrangement_rotate_iff]
              exact T₀.subRight_inArrangement hc₂ hc₃ hT₀ hL_comb_mem
            · rw [TriangularRegion.rot₂_eq_rotate_rotate,
                TriangularRegion.region_rotate, TriangularRegion.region_rotate, ← hreg₀]
              exact T₀.subRight_region_ssubset hc₂ hc₃
            · rw [TriangularRegion.rot₂_eq_rotate_rotate,
                TriangularRegion.region_rotate, TriangularRegion.region_rotate,
                TriangularRegion.definingVertices_rotate,
                TriangularRegion.definingVertices_rotate, ← hdef₀]
              exact T₀.definingVertices_inter_subRight_region_subset hc₂ hc₃
            · rw [TriangularRegion.rot₂_eq_rotate_rotate,
                TriangularRegion.interiorLines_rotate, TriangularRegion.interiorLines_rotate,
                ← hcard₀]
              exact T₀.card_subRight_interiorLines_lt hc₂ hc₃ hL_comb_mem
        obtain ⟨T₁, v₁, hT₁, hssub₁, hdef₁, hlt₁, hbis₁⟩ := hstep
        rcases ih (T₁.interiorLines 𝒜).card hlt₁ hT₁ hM𝒜 hbis₁ rfl with
          hord₁ | ⟨T', L', v', hT', hssub', hdef', hL', hbis', hord'⟩
        · exact ⟨T₁, M, v₁, hT₁, hssub₁, hdef₁, hM𝒜, hbis₁, hord₁⟩
        · refine ⟨T', L', v', hT', hssub'.trans hssub₁, ?_, hL', hbis', hord'⟩
          rintro p ⟨hp_def, hp_reg⟩
          exact hdef' ⟨hdef₁ ⟨hp_def, hssub'.subset hp_reg⟩, hp_reg⟩
  exact hmain (T.interiorLines 𝒜).card hT hL hbis rfl

/-- **Proposition 5.1** (`prop_special_ord_point`, Lenchner–Sengupta 2026): Let `T` be a triangular
region in a finite projective line arrangement `𝒜`, and suppose a line `L ∈ 𝒜` passes through a
defining vertex of `T` into the interior of `T` and intersects the opposite edge of `T` at a vertex
`v` (`T.Bisects L v`). Then either `v` is an ordinary point of `𝒜`, or `T` properly contains
another triangular region `T'` in `𝒜` with a line `L' ∈ 𝒜` bisecting `T'` at an ordinary point
`v'` of `𝒜`. -/
theorem prop_special_ord_point
    {𝒜 : Finset (Projectivization.Subspace ℝ (Fin 3 → ℝ))}
    (h𝒜 : IsProjectiveLineArrangement 𝒜)
    {T : TriangularRegion} (hT : T.InArrangement 𝒜)
    {L : Projectivization.Subspace ℝ (Fin 3 → ℝ)} (hL : L ∈ 𝒜)
    {v : ℙ ℝ (Fin 3 → ℝ)} (hbis : T.Bisects L v) :
    IsOrdinaryPoint 𝒜 v ∨
      ∃ (T' : TriangularRegion) (L' : Projectivization.Subspace ℝ (Fin 3 → ℝ))
        (v' : ℙ ℝ (Fin 3 → ℝ)),
        T'.InArrangement 𝒜 ∧ T'.region ⊂ T.region ∧ L' ∈ 𝒜 ∧
          T'.Bisects L' v' ∧ IsOrdinaryPoint 𝒜 v' := by
  rcases prop_special_ord_point_strong h𝒜 hT hL hbis with
    hord | ⟨T', L', v', hT', hssub', -, hL', hbis', hord'⟩
  · exact Or.inl hord
  · exact Or.inr ⟨T', L', v', hT', hssub', hL', hbis', hord'⟩

/-- **Corollary 5.2** (`cor_adj_triangles`, Lenchner–Sengupta 2026):
Let `T` be a triangular region in a finite projective line arrangement `𝒜` and suppose a line
`L ∈ 𝒜` passes through a defining vertex of `T` into its interior (`T.Bisects L v`). Then `T.region`
contains an ordinary point of `𝒜` that is not one of the three defining vertices of `T`. -/
theorem cor_adj_triangles
    {𝒜 : Finset (Projectivization.Subspace ℝ (Fin 3 → ℝ))}
    (h𝒜 : IsProjectiveLineArrangement 𝒜)
    {T : TriangularRegion} (hT : T.InArrangement 𝒜)
    {L : Projectivization.Subspace ℝ (Fin 3 → ℝ)} (hL : L ∈ 𝒜)
    {v : ℙ ℝ (Fin 3 → ℝ)} (hbis : T.Bisects L v) :
    ∃ p : ℙ ℝ (Fin 3 → ℝ),
      IsOrdinaryPoint 𝒜 p ∧ p ∈ T.region ∧ p ∉ T.definingVertices := by
  rcases prop_special_ord_point_strong h𝒜 hT hL hbis with
    hord | ⟨T', L', v', -, hssub', hdef', -, hbis', hord'⟩
  · exact ⟨v, hord, TriangularRegion.Bisects.mem_region T hbis,
      TriangularRegion.Bisects.notMem_definingVertices T hbis⟩
  · refine ⟨v', hord', hssub'.subset (TriangularRegion.Bisects.mem_region T' hbis'), ?_⟩
    intro hv'_def
    have hv'_def' : v' ∈ (T'.definingVertices : Set (ℙ ℝ (Fin 3 → ℝ))) :=
      hdef' ⟨hv'_def, TriangularRegion.Bisects.mem_region T' hbis'⟩
    exact TriangularRegion.Bisects.notMem_definingVertices T' hbis' hv'_def'

end Papers.arxiv_2608_24656
