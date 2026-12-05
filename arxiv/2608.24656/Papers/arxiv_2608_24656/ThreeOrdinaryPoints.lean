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

public import Papers.arxiv_2608_24656.TriangleDissection

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Three Ordinary Points via Triangle Dissection

Formalizes the six-triangle configuration (Figure 3), Proposition 5.3 (`prop_final`), and
Theorem 5.4 (`main_thm`) from Section 5 of *In Search of Melchior's Ordinary Points* by Jonathan
Lenchner and Rik Sengupta (`arXiv:2608.24656v1`), together with explicit non-vacuity and
sharpness witnesses in `ℙ ℝ (Fin 3 → ℝ)`:

* **Figure 3 six-triangle geometry**: When a fourth projective line
  `L = projLineOfDual (c₂ • T.α₂ - c₃ • T.α₃)` ($c_2, c_3 > 0$) bisects `T` from `T.vertex₁` and
  meets `T.line₁` at `v₂ = [T.fromCoords 0 c₃ c₂]`, the four lines `T.line₁, T.line₂, T.line₃, L`
  partition `ℙ ℝ (Fin 3 → ℝ)` into six triangular regions:
  $T_1 = T.\mathrm{subLeft}$, $T_2 = T.\mathrm{subRight}$,
  $T_3 = T.\mathrm{flip}_1.\mathrm{subLeft}$, $T_4 = T.\mathrm{flip}_1.\mathrm{subRight}$,
  $T_5 = T.\mathrm{flip}_2$, and $T_6 = T.\mathrm{flip}_3$.
* Pairwise region intersection bounds across the $(v_0, v_1)$ edge `T.line₂` and $(v_0, v_3)$ edge
  `T.line₃`, vertex incidence of the bisection point `v₂`, and simultaneous bisection of adjacent
  triangle pairs by any line passing through `T.vertex₃` ($v_1$) or `T.vertex₂` ($v_3$).
* **Proposition 5.3** (`prop_final`): If a line `L ∈ 𝒜` bisects a triangular region `T` of a finite
  projective line arrangement `𝒜` at an ordinary point `v₂` of `𝒜`, then `𝒜` has at least `3`
  ordinary points (`3 ≤ (ordinaryPoints 𝒜).card`).
* **Theorem 5.4** (`main_thm`): Every finite non-pencil projective line arrangement `𝒜` in
  `ℙ ℝ (Fin 3 → ℝ)` has at least `3` ordinary points (`3 ≤ (ordinaryPoints 𝒜).card`).
* **Sharpness and non-vacuity**: `three_coord_lines_ordinaryPoints_card_eq_three` witnesses
  sharpness on 3 lines, and `bisectedCoordLines_nonvacuity` witnesses the joint hypotheses of
  Propositions 5.1 & 5.3 and Corollary 5.2 on a concrete 4-line arrangement.
-/

public section
noncomputable section

namespace Papers.arxiv_2608_24656

open Projectivization
open scoped LinearAlgebra.Projectivization Finset

namespace TriangularRegion

variable (T : TriangularRegion)

/-! ### Part 1: Bounding lines, vertices, and sub-triangles of `flip₁`, `flip₂`, `flip₃` -/

@[simp] theorem flip₁_line₁ : T.flip₁.line₁ = T.line₁ := by
  rw [line₁_def, line₁_def, flip₁_α₁, projLineOfDual_neg]

@[simp] theorem flip₁_line₂ : T.flip₁.line₂ = T.line₂ := by
  rw [line₂_def, line₂_def, flip₁_α₂]

@[simp] theorem flip₁_line₃ : T.flip₁.line₃ = T.line₃ := by
  rw [line₃_def, line₃_def, flip₁_α₃]

@[simp] theorem flip₂_line₁ : T.flip₂.line₁ = T.line₁ := by
  rw [line₁_def, line₁_def, flip₂_α₁]

@[simp] theorem flip₂_line₂ : T.flip₂.line₂ = T.line₂ := by
  rw [line₂_def, line₂_def, flip₂_α₂, projLineOfDual_neg]

@[simp] theorem flip₂_line₃ : T.flip₂.line₃ = T.line₃ := by
  rw [line₃_def, line₃_def, flip₂_α₃]

@[simp] theorem flip₃_line₁ : T.flip₃.line₁ = T.line₁ := by
  rw [line₁_def, line₁_def, flip₃_α₁]

@[simp] theorem flip₃_line₂ : T.flip₃.line₂ = T.line₂ := by
  rw [line₂_def, line₂_def, flip₃_α₂]

@[simp] theorem flip₃_line₃ : T.flip₃.line₃ = T.line₃ := by
  rw [line₃_def, line₃_def, flip₃_α₃, projLineOfDual_neg]

theorem BisectsFromApex.bisects_of_rot₁ {T : TriangularRegion}
    {L : Projectivization.Subspace ℝ (Fin 3 → ℝ)}
    {v : ℙ ℝ (Fin 3 → ℝ)} (h : T.rot₁.BisectsFromApex L v) : T.Bisects L v := by
  rw [rot₁_eq_rotate] at h
  exact h.bisects_of_rotate

theorem BisectsFromApex.bisects_of_rot₂ {T : TriangularRegion}
    {L : Projectivization.Subspace ℝ (Fin 3 → ℝ)}
    {v : ℙ ℝ (Fin 3 → ℝ)} (h : T.rot₂.BisectsFromApex L v) : T.Bisects L v := by
  rw [rot₂_eq_rotate_rotate] at h
  exact h.bisects_of_rotate_rotate

@[simp] theorem flip₁_vertex₁ : T.flip₁.vertex₁ = T.vertex₁ := by
  symm
  rw [← T.flip₁.mem_line₂_and_line₃_iff, flip₁_line₂, flip₁_line₃]
  exact ⟨T.vertex₁_mem_line₂, T.vertex₁_mem_line₃⟩

@[simp] theorem flip₁_vertex₂ : T.flip₁.vertex₂ = T.vertex₂ := by
  symm
  rw [← T.flip₁.mem_line₁_and_line₃_iff, flip₁_line₁, flip₁_line₃]
  exact ⟨T.vertex₂_mem_line₁, T.vertex₂_mem_line₃⟩

@[simp] theorem flip₁_vertex₃ : T.flip₁.vertex₃ = T.vertex₃ := by
  symm
  rw [← T.flip₁.mem_line₁_and_line₂_iff, flip₁_line₁, flip₁_line₂]
  exact ⟨T.vertex₃_mem_line₁, T.vertex₃_mem_line₂⟩

@[simp] theorem flip₁_definingVertices : T.flip₁.definingVertices = T.definingVertices := by
  ext p
  simp only [mem_definingVertices_iff, flip₁_vertex₁, flip₁_vertex₂, flip₁_vertex₃]

@[simp] theorem flip₁_subLeft_definingVertices {c₂ c₃ : ℝ} (hc₂ : 0 < c₂) (hc₃ : 0 < c₃) :
    (T.flip₁.subLeft hc₂ hc₃).definingVertices = (T.subLeft hc₂ hc₃).definingVertices := by
  ext p
  simp only [mem_definingVertices_iff, ← mem_line₂_and_line₃_iff, ← mem_line₁_and_line₃_iff,
    ← mem_line₁_and_line₂_iff, subLeft_line₁, subLeft_line₂, subLeft_line₃,
    flip₁_line₁, flip₁_line₂, flip₁_α₂, flip₁_α₃]

@[simp] theorem flip₁_subRight_definingVertices {c₂ c₃ : ℝ} (hc₂ : 0 < c₂) (hc₃ : 0 < c₃) :
    (T.flip₁.subRight hc₂ hc₃).definingVertices = (T.subRight hc₂ hc₃).definingVertices := by
  ext p
  simp only [mem_definingVertices_iff, ← mem_line₂_and_line₃_iff, ← mem_line₁_and_line₃_iff,
    ← mem_line₁_and_line₂_iff, subRight_line₁, subRight_line₂, subRight_line₃,
    flip₁_line₁, flip₁_line₃, flip₁_α₂, flip₁_α₃]

/-! ### Part 2: Figure 3 region intersections and position of the bisection vertex `v₂` -/

/-- In Figure 3, the closed regions of $T_1 = T.\mathrm{subLeft}$ and $T_6 = T.\mathrm{flip}_3$
intersect only within `{T.vertex₁, T.vertex₃}`. -/
theorem subLeft_region_inter_flip₃_region_subset {c₂ c₃ : ℝ} (hc₂ : 0 < c₂) (hc₃ : 0 < c₃) :
    (T.subLeft hc₂ hc₃).region ∩ T.flip₃.region ⊆
      ({T.vertex₁, T.vertex₃} : Set (ℙ ℝ (Fin 3 → ℝ))) := by
  rintro p ⟨hp₁, hp₂⟩
  rw [Set.mem_insert_iff, Set.mem_singleton_iff,
    ← T.mem_line₂_and_line₃_iff, ← T.mem_line₁_and_line₂_iff]
  simp only [line₁_def, line₂_def, line₃_def, mem_projLineOfDual_iff]
  rw [mem_region_iff] at hp₁ hp₂
  simp only [subLeft_α₁, subLeft_α₂, subLeft_α₃, flip₃_α₁, flip₃_α₂, flip₃_α₃,
    LinearMap.neg_apply, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul] at hp₁ hp₂
  rcases hp₁ with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ <;>
    rcases hp₂ with ⟨g1, g2, g3⟩ | ⟨g1, g2, g3⟩
  · left; exact ⟨by nlinarith, by nlinarith⟩
  · right; exact ⟨by linarith, by linarith⟩
  · right; exact ⟨by linarith, by linarith⟩
  · left; exact ⟨by nlinarith, by nlinarith⟩

/-- In Figure 3, the closed regions of $T_3 = T.\mathrm{flip}_1.\mathrm{subLeft}$ and
$T_5 = T.\mathrm{flip}_2$ intersect only within `{T.vertex₁, T.vertex₃}`. -/
theorem flip₁_subLeft_region_inter_flip₂_region_subset
    {c₂ c₃ : ℝ} (hc₂ : 0 < c₂) (hc₃ : 0 < c₃) :
    (T.flip₁.subLeft hc₂ hc₃).region ∩ T.flip₂.region ⊆
      ({T.vertex₁, T.vertex₃} : Set (ℙ ℝ (Fin 3 → ℝ))) := by
  rintro p ⟨hp₁, hp₂⟩
  rw [Set.mem_insert_iff, Set.mem_singleton_iff,
    ← T.mem_line₂_and_line₃_iff, ← T.mem_line₁_and_line₂_iff]
  simp only [line₁_def, line₂_def, line₃_def, mem_projLineOfDual_iff]
  rw [mem_region_iff] at hp₁ hp₂
  simp only [subLeft_α₁, subLeft_α₂, subLeft_α₃, flip₁_α₁, flip₁_α₂, flip₁_α₃,
    flip₂_α₁, flip₂_α₂, flip₂_α₃, LinearMap.neg_apply, LinearMap.sub_apply,
    LinearMap.smul_apply, smul_eq_mul] at hp₁ hp₂
  rcases hp₁ with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ <;>
    rcases hp₂ with ⟨g1, g2, g3⟩ | ⟨g1, g2, g3⟩
  · right; exact ⟨by linarith, by linarith⟩
  · left; exact ⟨by nlinarith, by nlinarith⟩
  · left; exact ⟨by nlinarith, by nlinarith⟩
  · right; exact ⟨by linarith, by linarith⟩

/-- In Figure 3, the closed regions of $T_2 = T.\mathrm{subRight}$ and $T_5 = T.\mathrm{flip}_2$
intersect only within `{T.vertex₁, T.vertex₂}`. -/
theorem subRight_region_inter_flip₂_region_subset {c₂ c₃ : ℝ} (hc₂ : 0 < c₂) (hc₃ : 0 < c₃) :
    (T.subRight hc₂ hc₃).region ∩ T.flip₂.region ⊆
      ({T.vertex₁, T.vertex₂} : Set (ℙ ℝ (Fin 3 → ℝ))) := by
  rintro p ⟨hp₁, hp₂⟩
  rw [Set.mem_insert_iff, Set.mem_singleton_iff,
    ← T.mem_line₂_and_line₃_iff, ← T.mem_line₁_and_line₃_iff]
  simp only [line₁_def, line₂_def, line₃_def, mem_projLineOfDual_iff]
  rw [mem_region_iff] at hp₁ hp₂
  simp only [subRight_α₁, subRight_α₂, subRight_α₃, flip₂_α₁, flip₂_α₂, flip₂_α₃,
    LinearMap.neg_apply, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul] at hp₁ hp₂
  rcases hp₁ with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ <;>
    rcases hp₂ with ⟨g1, g2, g3⟩ | ⟨g1, g2, g3⟩
  · left; exact ⟨by nlinarith, by nlinarith⟩
  · right; exact ⟨by linarith, by linarith⟩
  · right; exact ⟨by linarith, by linarith⟩
  · left; exact ⟨by nlinarith, by nlinarith⟩

/-- In Figure 3, the closed regions of $T_4 = T.\mathrm{flip}_1.\mathrm{subRight}$ and
$T_6 = T.\mathrm{flip}_3$ intersect only within `{T.vertex₁, T.vertex₂}`. -/
theorem flip₁_subRight_region_inter_flip₃_region_subset
    {c₂ c₃ : ℝ} (hc₂ : 0 < c₂) (hc₃ : 0 < c₃) :
    (T.flip₁.subRight hc₂ hc₃).region ∩ T.flip₃.region ⊆
      ({T.vertex₁, T.vertex₂} : Set (ℙ ℝ (Fin 3 → ℝ))) := by
  rintro p ⟨hp₁, hp₂⟩
  rw [Set.mem_insert_iff, Set.mem_singleton_iff,
    ← T.mem_line₂_and_line₃_iff, ← T.mem_line₁_and_line₃_iff]
  simp only [line₁_def, line₂_def, line₃_def, mem_projLineOfDual_iff]
  rw [mem_region_iff] at hp₁ hp₂
  simp only [subRight_α₁, subRight_α₂, subRight_α₃, flip₁_α₁, flip₁_α₂, flip₁_α₃,
    flip₃_α₁, flip₃_α₂, flip₃_α₃, LinearMap.neg_apply, LinearMap.sub_apply,
    LinearMap.smul_apply, smul_eq_mul] at hp₁ hp₂
  rcases hp₁ with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ <;>
    rcases hp₂ with ⟨g1, g2, g3⟩ | ⟨g1, g2, g3⟩
  · right; exact ⟨by linarith, by linarith⟩
  · left; exact ⟨by nlinarith, by nlinarith⟩
  · left; exact ⟨by nlinarith, by nlinarith⟩
  · right; exact ⟨by linarith, by linarith⟩

theorem bisectionPoint_mem_subLeft_definingVertices {c₂ c₃ : ℝ} (hc₂ : 0 < c₂) (hc₃ : 0 < c₃) :
    Projectivization.mk ℝ (T.fromCoords 0 c₃ c₂) (by simp [hc₃.ne']) ∈
      (T.subLeft hc₂ hc₃).definingVertices := by
  rw [mem_definingVertices_iff, subLeft_vertex₂_eq]
  exact Or.inr (Or.inl rfl)

theorem bisectionPoint_mem_flip₁_subLeft_definingVertices
    {c₂ c₃ : ℝ} (hc₂ : 0 < c₂) (hc₃ : 0 < c₃) :
    Projectivization.mk ℝ (T.fromCoords 0 c₃ c₂) (by simp [hc₃.ne']) ∈
      (T.flip₁.subLeft hc₂ hc₃).definingVertices := by
  rw [flip₁_subLeft_definingVertices]
  exact T.bisectionPoint_mem_subLeft_definingVertices hc₂ hc₃

theorem bisectionPoint_mem_subRight_definingVertices {c₂ c₃ : ℝ} (hc₂ : 0 < c₂) (hc₃ : 0 < c₃) :
    Projectivization.mk ℝ (T.fromCoords 0 c₃ c₂) (by simp [hc₃.ne']) ∈
      (T.subRight hc₂ hc₃).definingVertices := by
  rw [mem_definingVertices_iff, subRight_vertex₃_eq]
  exact Or.inr (Or.inr rfl)

theorem bisectionPoint_mem_flip₁_subRight_definingVertices
    {c₂ c₃ : ℝ} (hc₂ : 0 < c₂) (hc₃ : 0 < c₃) :
    Projectivization.mk ℝ (T.fromCoords 0 c₃ c₂) (by simp [hc₃.ne']) ∈
      (T.flip₁.subRight hc₂ hc₃).definingVertices := by
  rw [flip₁_subRight_definingVertices]
  exact T.bisectionPoint_mem_subRight_definingVertices hc₂ hc₃

theorem bisectionPoint_notMem_flip₂_region {c₂ c₃ : ℝ} (hc₂ : 0 < c₂) (hc₃ : 0 < c₃) :
    Projectivization.mk ℝ (T.fromCoords 0 c₃ c₂) (by simp [hc₃.ne']) ∉ T.flip₂.region := by
  rw [T.flip₂.mk_mem_region_iff]
  simp only [flip₂_α₁, flip₂_α₂, flip₂_α₃, LinearMap.neg_apply,
    α₁_fromCoords, α₂_fromCoords, α₃_fromCoords]
  rintro (⟨-, h2, -⟩ | ⟨-, -, h3⟩) <;> linarith

theorem bisectionPoint_notMem_flip₃_region {c₂ c₃ : ℝ} (hc₂ : 0 < c₂) (hc₃ : 0 < c₃) :
    Projectivization.mk ℝ (T.fromCoords 0 c₃ c₂) (by simp [hc₃.ne']) ∉ T.flip₃.region := by
  rw [T.flip₃.mk_mem_region_iff]
  simp only [flip₃_α₁, flip₃_α₂, flip₃_α₃, LinearMap.neg_apply,
    α₁_fromCoords, α₂_fromCoords, α₃_fromCoords]
  rintro (⟨-, -, h3⟩ | ⟨-, h2, -⟩) <;> linarith

/-! ### Part 3: Figure 3 simultaneous bisection of adjacent triangles from `vertex₃` / `vertex₂` -/

/-- **Figure 3 simultaneous bisection from $v_1 = T.\mathrm{vertex}_3$**: Any projective line `M`
passing through `T.vertex₃` distinct from `T.line₁` and `T.line₂` either bisects both
$T_1 = T.\mathrm{subLeft}$ and $T_6 = T.\mathrm{flip}_3$, or bisects both
$T_3 = T.\mathrm{flip}_1.\mathrm{subLeft}$ and $T_5 = T.\mathrm{flip}_2$. -/
theorem exists_simultaneous_bisects_of_mem_vertex₃
    {c₂ c₃ : ℝ} (hc₂ : 0 < c₂) (hc₃ : 0 < c₃)
    {M : Projectivization.Subspace ℝ (Fin 3 → ℝ)}
    (hM : Module.finrank ℝ M.submodule = 2)
    (hv₃ : T.vertex₃ ∈ M) (hne₁ : M ≠ T.line₁) (hne₂ : M ≠ T.line₂) :
    ((∃ w₁, (T.subLeft hc₂ hc₃).Bisects M w₁) ∧ (∃ w₂, T.flip₃.Bisects M w₂)) ∨
      ((∃ w₁, (T.flip₁.subLeft hc₂ hc₃).Bisects M w₁) ∧ (∃ w₂, T.flip₂.Bisects M w₂)) := by
  obtain ⟨γ, hγ0, rfl⟩ := exists_dual_of_finrank_two hM
  have hγ₃ : γ (T.fromCoords 0 0 1) = 0 := by
    rwa [vertex₃_def, mk_mem_projLineOfDual_iff] at hv₃
  set d₁ := γ (T.fromCoords 1 0 0)
  set d₂ := γ (T.fromCoords 0 1 0)
  have hγ_eq : γ = d₁ • T.α₁ + d₂ • T.α₂ := by
    have h := T.dual_eq_comb γ
    rw [hγ₃, zero_smul, add_zero] at h
    exact h
  have hd₂_ne : d₂ ≠ 0 := by
    intro hd₂0
    have hγ₁ : γ = d₁ • T.α₁ := by rw [hγ_eq, hd₂0, zero_smul, add_zero]
    have hd₁0 : d₁ ≠ 0 := fun h0 ↦ hγ0 (by rw [hγ₁, h0, zero_smul])
    rw [T.line₁_def] at hne₁
    exact hne₁ ((projLineOfDual_eq_iff hγ0 T.α₁_ne_zero).mpr ⟨d₁, hd₁0, hγ₁⟩)
  have hd₁_ne : d₁ ≠ 0 := by
    intro hd₁0
    have hγ₂ : γ = d₂ • T.α₂ := by rw [hγ_eq, hd₁0, zero_smul, zero_add]
    rw [T.line₂_def] at hne₂
    exact hne₂ ((projLineOfDual_eq_iff hγ0 T.α₂_ne_zero).mpr ⟨d₂, hd₂_ne, hγ₂⟩)
  rcases lt_or_gt_of_ne hd₁_ne with hd₁_neg | hd₁_pos <;>
    rcases lt_or_gt_of_ne hd₂_ne with hd₂_neg | hd₂_pos
  · right
    refine ⟨?_, ?_⟩
    · have heq : projLineOfDual γ =
          projLineOfDual ((-d₁) • (T.flip₁.subLeft hc₂ hc₃).rot₂.α₂ -
            (-d₂) • (T.flip₁.subLeft hc₂ hc₃).rot₂.α₃) := by
        congr 1; rw [hγ_eq]; ext x; simp
      rw [heq]
      exact ⟨_, ((T.flip₁.subLeft hc₂ hc₃).rot₂.bisectsFromApex_of_pos_comb
        (neg_pos.mpr hd₁_neg) (neg_pos.mpr hd₂_neg)).bisects_of_rot₂⟩
    · have heq : projLineOfDual γ =
          projLineOfDual ((-d₁) • T.flip₂.rot₂.α₂ - (-d₂) • T.flip₂.rot₂.α₃) := by
        rw [← projLineOfDual_neg γ]; congr 1; rw [hγ_eq]; ext x; simp; ring
      rw [heq]
      exact ⟨_, (T.flip₂.rot₂.bisectsFromApex_of_pos_comb
        (neg_pos.mpr hd₁_neg) (neg_pos.mpr hd₂_neg)).bisects_of_rot₂⟩
  · left
    refine ⟨?_, ?_⟩
    · have heq : projLineOfDual γ =
          projLineOfDual ((-d₁) • (T.subLeft hc₂ hc₃).rot₂.α₂ -
            d₂ • (T.subLeft hc₂ hc₃).rot₂.α₃) := by
        rw [← projLineOfDual_neg γ]; congr 1; rw [hγ_eq]; ext x; simp; ring
      rw [heq]
      exact ⟨_, ((T.subLeft hc₂ hc₃).rot₂.bisectsFromApex_of_pos_comb
        (neg_pos.mpr hd₁_neg) hd₂_pos).bisects_of_rot₂⟩
    · have heq : projLineOfDual γ =
          projLineOfDual ((-d₁) • T.flip₃.rot₂.α₂ - d₂ • T.flip₃.rot₂.α₃) := by
        rw [← projLineOfDual_neg γ]; congr 1; rw [hγ_eq]; ext x; simp; ring
      rw [heq]
      exact ⟨_, (T.flip₃.rot₂.bisectsFromApex_of_pos_comb
        (neg_pos.mpr hd₁_neg) hd₂_pos).bisects_of_rot₂⟩
  · left
    refine ⟨?_, ?_⟩
    · have heq : projLineOfDual γ =
          projLineOfDual (d₁ • (T.subLeft hc₂ hc₃).rot₂.α₂ -
            (-d₂) • (T.subLeft hc₂ hc₃).rot₂.α₃) := by
        congr 1; rw [hγ_eq]; ext x; simp [sub_eq_add_neg]
      rw [heq]
      exact ⟨_, ((T.subLeft hc₂ hc₃).rot₂.bisectsFromApex_of_pos_comb
        hd₁_pos (neg_pos.mpr hd₂_neg)).bisects_of_rot₂⟩
    · have heq : projLineOfDual γ =
          projLineOfDual (d₁ • T.flip₃.rot₂.α₂ - (-d₂) • T.flip₃.rot₂.α₃) := by
        congr 1; rw [hγ_eq]; ext x; simp [sub_eq_add_neg]
      rw [heq]
      exact ⟨_, (T.flip₃.rot₂.bisectsFromApex_of_pos_comb
        hd₁_pos (neg_pos.mpr hd₂_neg)).bisects_of_rot₂⟩
  · right
    refine ⟨?_, ?_⟩
    · have heq : projLineOfDual γ =
          projLineOfDual (d₁ • (T.flip₁.subLeft hc₂ hc₃).rot₂.α₂ -
            d₂ • (T.flip₁.subLeft hc₂ hc₃).rot₂.α₃) := by
        rw [← projLineOfDual_neg γ]; congr 1; rw [hγ_eq]; ext x; simp; ring
      rw [heq]
      exact ⟨_, ((T.flip₁.subLeft hc₂ hc₃).rot₂.bisectsFromApex_of_pos_comb
        hd₁_pos hd₂_pos).bisects_of_rot₂⟩
    · have heq : projLineOfDual γ =
          projLineOfDual (d₁ • T.flip₂.rot₂.α₂ - d₂ • T.flip₂.rot₂.α₃) := by
        congr 1; rw [hγ_eq]; ext x; simp [sub_eq_add_neg]
      rw [heq]
      exact ⟨_, (T.flip₂.rot₂.bisectsFromApex_of_pos_comb
        hd₁_pos hd₂_pos).bisects_of_rot₂⟩

/-- **Figure 3 simultaneous bisection from $v_3 = T.\mathrm{vertex}_2$**: Any projective line `M`
passing through `T.vertex₂` distinct from `T.line₁` and `T.line₃` either bisects both
$T_2 = T.\mathrm{subRight}$ and $T_5 = T.\mathrm{flip}_2$, or bisects both
$T_4 = T.\mathrm{flip}_1.\mathrm{subRight}$ and $T_6 = T.\mathrm{flip}_3$. -/
theorem exists_simultaneous_bisects_of_mem_vertex₂
    {c₂ c₃ : ℝ} (hc₂ : 0 < c₂) (hc₃ : 0 < c₃)
    {M : Projectivization.Subspace ℝ (Fin 3 → ℝ)}
    (hM : Module.finrank ℝ M.submodule = 2)
    (hv₂ : T.vertex₂ ∈ M) (hne₁ : M ≠ T.line₁) (hne₃ : M ≠ T.line₃) :
    ((∃ w₁, (T.subRight hc₂ hc₃).Bisects M w₁) ∧ (∃ w₂, T.flip₂.Bisects M w₂)) ∨
      ((∃ w₁, (T.flip₁.subRight hc₂ hc₃).Bisects M w₁) ∧ (∃ w₂, T.flip₃.Bisects M w₂)) := by
  obtain ⟨γ, hγ0, rfl⟩ := exists_dual_of_finrank_two hM
  have hγ₂ : γ (T.fromCoords 0 1 0) = 0 := by
    rwa [vertex₂_def, mk_mem_projLineOfDual_iff] at hv₂
  set d₁ := γ (T.fromCoords 1 0 0)
  set d₃ := γ (T.fromCoords 0 0 1)
  have hγ_eq : γ = d₁ • T.α₁ + d₃ • T.α₃ := by
    have h := T.dual_eq_comb γ
    rw [hγ₂, zero_smul, add_zero] at h
    exact h
  have hd₃_ne : d₃ ≠ 0 := by
    intro hd₃0
    have hγ₁ : γ = d₁ • T.α₁ := by rw [hγ_eq, hd₃0, zero_smul, add_zero]
    have hd₁0 : d₁ ≠ 0 := fun h0 ↦ hγ0 (by rw [hγ₁, h0, zero_smul])
    rw [T.line₁_def] at hne₁
    exact hne₁ ((projLineOfDual_eq_iff hγ0 T.α₁_ne_zero).mpr ⟨d₁, hd₁0, hγ₁⟩)
  have hd₁_ne : d₁ ≠ 0 := by
    intro hd₁0
    have hγ₃ : γ = d₃ • T.α₃ := by rw [hγ_eq, hd₁0, zero_smul, zero_add]
    rw [T.line₃_def] at hne₃
    exact hne₃ ((projLineOfDual_eq_iff hγ0 T.α₃_ne_zero).mpr ⟨d₃, hd₃_ne, hγ₃⟩)
  rcases lt_or_gt_of_ne hd₁_ne with hd₁_neg | hd₁_pos <;>
    rcases lt_or_gt_of_ne hd₃_ne with hd₃_neg | hd₃_pos
  · right
    refine ⟨?_, ?_⟩
    · have heq : projLineOfDual γ =
          projLineOfDual ((-d₃) • (T.flip₁.subRight hc₂ hc₃).rot₁.α₂ -
            (-d₁) • (T.flip₁.subRight hc₂ hc₃).rot₁.α₃) := by
        rw [← projLineOfDual_neg γ]; congr 1; rw [hγ_eq]; ext x; simp; ring
      rw [heq]
      exact ⟨_, ((T.flip₁.subRight hc₂ hc₃).rot₁.bisectsFromApex_of_pos_comb
        (neg_pos.mpr hd₃_neg) (neg_pos.mpr hd₁_neg)).bisects_of_rot₁⟩
    · have heq : projLineOfDual γ =
          projLineOfDual ((-d₃) • T.flip₃.rot₁.α₂ - (-d₁) • T.flip₃.rot₁.α₃) := by
        congr 1; rw [hγ_eq]; ext x; simp; ring
      rw [heq]
      exact ⟨_, (T.flip₃.rot₁.bisectsFromApex_of_pos_comb
        (neg_pos.mpr hd₃_neg) (neg_pos.mpr hd₁_neg)).bisects_of_rot₁⟩
  · left
    refine ⟨?_, ?_⟩
    · have heq : projLineOfDual γ =
          projLineOfDual (d₃ • (T.subRight hc₂ hc₃).rot₁.α₂ -
            (-d₁) • (T.subRight hc₂ hc₃).rot₁.α₃) := by
        congr 1; rw [hγ_eq]; ext x; simp; ring
      rw [heq]
      exact ⟨_, ((T.subRight hc₂ hc₃).rot₁.bisectsFromApex_of_pos_comb
        hd₃_pos (neg_pos.mpr hd₁_neg)).bisects_of_rot₁⟩
    · have heq : projLineOfDual γ =
          projLineOfDual (d₃ • T.flip₂.rot₁.α₂ - (-d₁) • T.flip₂.rot₁.α₃) := by
        congr 1; rw [hγ_eq]; ext x; simp; ring
      rw [heq]
      exact ⟨_, (T.flip₂.rot₁.bisectsFromApex_of_pos_comb
        hd₃_pos (neg_pos.mpr hd₁_neg)).bisects_of_rot₁⟩
  · left
    refine ⟨?_, ?_⟩
    · have heq : projLineOfDual γ =
          projLineOfDual ((-d₃) • (T.subRight hc₂ hc₃).rot₁.α₂ -
            d₁ • (T.subRight hc₂ hc₃).rot₁.α₃) := by
        rw [← projLineOfDual_neg γ]; congr 1; rw [hγ_eq]; ext x; simp; ring
      rw [heq]
      exact ⟨_, ((T.subRight hc₂ hc₃).rot₁.bisectsFromApex_of_pos_comb
        (neg_pos.mpr hd₃_neg) hd₁_pos).bisects_of_rot₁⟩
    · have heq : projLineOfDual γ =
          projLineOfDual ((-d₃) • T.flip₂.rot₁.α₂ - d₁ • T.flip₂.rot₁.α₃) := by
        rw [← projLineOfDual_neg γ]; congr 1; rw [hγ_eq]; ext x; simp; ring
      rw [heq]
      exact ⟨_, (T.flip₂.rot₁.bisectsFromApex_of_pos_comb
        (neg_pos.mpr hd₃_neg) hd₁_pos).bisects_of_rot₁⟩
  · right
    refine ⟨?_, ?_⟩
    · have heq : projLineOfDual γ =
          projLineOfDual (d₃ • (T.flip₁.subRight hc₂ hc₃).rot₁.α₂ -
            d₁ • (T.flip₁.subRight hc₂ hc₃).rot₁.α₃) := by
        congr 1; rw [hγ_eq]; ext x; simp; ring
      rw [heq]
      exact ⟨_, ((T.flip₁.subRight hc₂ hc₃).rot₁.bisectsFromApex_of_pos_comb
        hd₃_pos hd₁_pos).bisects_of_rot₁⟩
    · have heq : projLineOfDual γ =
          projLineOfDual (d₃ • T.flip₃.rot₁.α₂ - d₁ • T.flip₃.rot₁.α₃) := by
        rw [← projLineOfDual_neg γ]; congr 1; rw [hγ_eq]; ext x; simp; ring
      rw [heq]
      exact ⟨_, (T.flip₃.rot₁.bisectsFromApex_of_pos_comb
        hd₃_pos hd₁_pos).bisects_of_rot₁⟩

end TriangularRegion

/-! ### Part 4: Proposition 5.3 (`prop_final`) and Theorem 5.4 (`main_thm`) -/

/-- Any three pairwise distinct ordinary points `p₁, p₂, p₃` of a projective line arrangement `𝒜`
witness `3 ≤ (ordinaryPoints 𝒜).card`. -/
theorem three_le_card_ordinaryPoints_of_three
    {𝒜 : Finset (Projectivization.Subspace ℝ (Fin 3 → ℝ))}
    (h𝒜 : IsProjectiveLineArrangement 𝒜)
    {p₁ p₂ p₃ : ℙ ℝ (Fin 3 → ℝ)}
    (h₁ : IsOrdinaryPoint 𝒜 p₁) (h₂ : IsOrdinaryPoint 𝒜 p₂) (h₃ : IsOrdinaryPoint 𝒜 p₃)
    (h₁₂ : p₁ ≠ p₂) (h₁₃ : p₁ ≠ p₃) (h₂₃ : p₂ ≠ p₃) :
    3 ≤ (ordinaryPoints 𝒜).card := by
  classical
  have hsub : ({p₁, p₂, p₃} : Finset (ℙ ℝ (Fin 3 → ℝ))) ⊆ ordinaryPoints 𝒜 := by
    intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rw [mem_ordinaryPoints_iff h𝒜]
    rcases hp with rfl | rfl | rfl <;> assumption
  have hcard : ({p₁, p₂, p₃} : Finset (ℙ ℝ (Fin 3 → ℝ))).card = 3 := by
    rw [Finset.card_insert_of_notMem (by simp [h₁₂, h₁₃]), Finset.card_pair h₂₃]
  have hle := Finset.card_le_card hsub
  omega

/-- Helper combining Corollary 5.2 on two simultaneously bisected triangles `T₁, T₂` whose closed
regions intersect only inside `T₁.definingVertices` to produce two distinct ordinary points outside
`{v₂}`. -/
private theorem three_le_card_ordinaryPoints_of_simultaneous_bisects
    {𝒜 : Finset (Projectivization.Subspace ℝ (Fin 3 → ℝ))}
    (h𝒜 : IsProjectiveLineArrangement 𝒜)
    {T₁ T₂ : TriangularRegion}
    (hT₁ : T₁.InArrangement 𝒜) (hT₂ : T₂.InArrangement 𝒜)
    {M : Projectivization.Subspace ℝ (Fin 3 → ℝ)} (hM : M ∈ 𝒜)
    (hbis₁ : ∃ w₁, T₁.Bisects M w₁) (hbis₂ : ∃ w₂, T₂.Bisects M w₂)
    {v₂ : ℙ ℝ (Fin 3 → ℝ)} (hord : IsOrdinaryPoint 𝒜 v₂)
    (hv₂_def₁ : v₂ ∈ T₁.definingVertices)
    (hv₂_not_reg₂ : v₂ ∉ T₂.region)
    (hinter : T₁.region ∩ T₂.region ⊆ (T₁.definingVertices : Set (ℙ ℝ (Fin 3 → ℝ)))) :
    3 ≤ (ordinaryPoints 𝒜).card := by
  rcases hbis₁ with ⟨w₁, hw₁⟩
  rcases hbis₂ with ⟨w₂, hw₂⟩
  obtain ⟨p₁, hp₁_ord, hp₁_reg, hp₁_not_def⟩ := cor_adj_triangles h𝒜 hT₁ hM hw₁
  obtain ⟨p₂, hp₂_ord, hp₂_reg, -⟩ := cor_adj_triangles h𝒜 hT₂ hM hw₂
  have hv₂_ne_p₁ : v₂ ≠ p₁ := fun h ↦ hp₁_not_def (h ▸ hv₂_def₁)
  have hv₂_ne_p₂ : v₂ ≠ p₂ := fun h ↦ hv₂_not_reg₂ (h ▸ hp₂_reg)
  have hp₁_ne_p₂ : p₁ ≠ p₂ := fun h ↦ hp₁_not_def (hinter ⟨hp₁_reg, h ▸ hp₂_reg⟩)
  exact three_le_card_ordinaryPoints_of_three h𝒜 hord hp₁_ord hp₂_ord
    hv₂_ne_p₁ hv₂_ne_p₂ hp₁_ne_p₂

/-- **Proposition 5.3** (`prop_final`, Lenchner–Sengupta 2026): Let `T` be a
triangular region in a finite projective line arrangement `𝒜`, and suppose a line `L ∈ 𝒜` passes
through a defining vertex of `T` into its interior and intersects the opposite edge of `T` at an
ordinary point `v₂` of `𝒜`. Then `𝒜` contains at least `3` ordinary points. -/
theorem prop_final
    {𝒜 : Finset (Projectivization.Subspace ℝ (Fin 3 → ℝ))}
    (h𝒜 : IsProjectiveLineArrangement 𝒜)
    {T : TriangularRegion} (hT : T.InArrangement 𝒜)
    {L : Projectivization.Subspace ℝ (Fin 3 → ℝ)} (hL : L ∈ 𝒜)
    {v₂ : ℙ ℝ (Fin 3 → ℝ)} (hbis : T.Bisects L v₂)
    (hord : IsOrdinaryPoint 𝒜 v₂) :
    3 ≤ (ordinaryPoints 𝒜).card := by
  obtain ⟨T₀, -, -, -, -, hArr₀, hbis₀⟩ := T.exists_rotate_bisectsFromApex_of_bisects hbis
  have hT₀ : T₀.InArrangement 𝒜 := (hArr₀ 𝒜).mpr hT
  rcases (T₀.inArrangement_iff 𝒜).mp hT₀ with ⟨hL₁, hL₂, hL₃⟩
  obtain ⟨c₂, c₃, hc₂, hc₃, hL_eq, hv₂_eq⟩ := T₀.bisectsFromApex_iff.mp hbis₀
  have hL_comb : projLineOfDual (c₂ • T₀.α₂ - c₃ • T₀.α₃) ∈ 𝒜 := hL_eq ▸ hL
  by_cases hord₃ : IsOrdinaryPoint 𝒜 T₀.vertex₃
  · by_cases hord₂ : IsOrdinaryPoint 𝒜 T₀.vertex₂
    · have hv₂_not_def : v₂ ∉ T₀.definingVertices := hbis₀.notMem_definingVertices
      have hv₂_ne₂ : v₂ ≠ T₀.vertex₂ := fun h ↦
        hv₂_not_def (T₀.mem_definingVertices_iff.mpr (Or.inr (Or.inl h)))
      have hv₂_ne₃ : v₂ ≠ T₀.vertex₃ := fun h ↦
        hv₂_not_def (T₀.mem_definingVertices_iff.mpr (Or.inr (Or.inr h)))
      exact three_le_card_ordinaryPoints_of_three h𝒜 hord hord₂ hord₃
        hv₂_ne₂ hv₂_ne₃ T₀.vertex₂_ne_vertex₃
    · obtain ⟨M, hM𝒜, hv₂M, hne₁, hne₃⟩ :=
        exists_third_line_of_not_isOrdinaryPoint hL₁ hL₃ T₀.line₁_ne_line₃
          T₀.vertex₂_mem_line₁ T₀.vertex₂_mem_line₃ hord₂
      have hM_finrank : Module.finrank ℝ M.submodule = 2 :=
        (isProjectiveLineArrangement_iff 𝒜).mp h𝒜 M hM𝒜
      have hsub_def :
          ({T₀.vertex₁, T₀.vertex₂} : Set (ℙ ℝ (Fin 3 → ℝ))) ⊆
            ((T₀.subRight hc₂ hc₃).definingVertices : Set (ℙ ℝ (Fin 3 → ℝ))) := by
        intro p hp
        rw [Set.mem_insert_iff, Set.mem_singleton_iff] at hp
        rw [Finset.mem_coe, (T₀.subRight hc₂ hc₃).mem_definingVertices_iff,
          T₀.subRight_vertex₁_eq hc₂ hc₃, T₀.subRight_vertex₂_eq hc₂ hc₃]
        rcases hp with rfl | rfl
        · exact Or.inl rfl
        · exact Or.inr (Or.inl rfl)
      rcases T₀.exists_simultaneous_bisects_of_mem_vertex₂ hc₂ hc₃ hM_finrank hv₂M hne₁ hne₃ with
        ⟨hbis₁, hbis₂⟩ | ⟨hbis₁, hbis₂⟩
      · exact three_le_card_ordinaryPoints_of_simultaneous_bisects h𝒜
          (T₀.subRight_inArrangement hc₂ hc₃ hT₀ hL_comb) (T₀.inArrangement_flip₂ hT₀)
          hM𝒜 hbis₁ hbis₂ hord
          (hv₂_eq ▸ T₀.bisectionPoint_mem_subRight_definingVertices hc₂ hc₃)
          (hv₂_eq ▸ T₀.bisectionPoint_notMem_flip₂_region hc₂ hc₃)
          ((T₀.subRight_region_inter_flip₂_region_subset hc₂ hc₃).trans hsub_def)
      · refine three_le_card_ordinaryPoints_of_simultaneous_bisects h𝒜
          (T₀.flip₁.subRight_inArrangement hc₂ hc₃ (T₀.inArrangement_flip₁ hT₀)
            (by simpa using hL_comb))
          (T₀.inArrangement_flip₃ hT₀) hM𝒜 hbis₁ hbis₂ hord
          (hv₂_eq ▸ T₀.bisectionPoint_mem_flip₁_subRight_definingVertices hc₂ hc₃)
          (hv₂_eq ▸ T₀.bisectionPoint_notMem_flip₃_region hc₂ hc₃) ?_
        rw [T₀.flip₁_subRight_definingVertices hc₂ hc₃]
        exact (T₀.flip₁_subRight_region_inter_flip₃_region_subset hc₂ hc₃).trans hsub_def
  · obtain ⟨M, hM𝒜, hv₃M, hne₁, hne₂⟩ :=
      exists_third_line_of_not_isOrdinaryPoint hL₁ hL₂ T₀.line₁_ne_line₂
        T₀.vertex₃_mem_line₁ T₀.vertex₃_mem_line₂ hord₃
    have hM_finrank : Module.finrank ℝ M.submodule = 2 :=
      (isProjectiveLineArrangement_iff 𝒜).mp h𝒜 M hM𝒜
    have hsub_def :
        ({T₀.vertex₁, T₀.vertex₃} : Set (ℙ ℝ (Fin 3 → ℝ))) ⊆
          ((T₀.subLeft hc₂ hc₃).definingVertices : Set (ℙ ℝ (Fin 3 → ℝ))) := by
      intro p hp
      rw [Set.mem_insert_iff, Set.mem_singleton_iff] at hp
      rw [Finset.mem_coe, (T₀.subLeft hc₂ hc₃).mem_definingVertices_iff,
        T₀.subLeft_vertex₁_eq hc₂ hc₃, T₀.subLeft_vertex₃_eq hc₂ hc₃]
      rcases hp with rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr (Or.inr rfl)
    rcases T₀.exists_simultaneous_bisects_of_mem_vertex₃ hc₂ hc₃ hM_finrank hv₃M hne₁ hne₂ with
      ⟨hbis₁, hbis₂⟩ | ⟨hbis₁, hbis₂⟩
    · exact three_le_card_ordinaryPoints_of_simultaneous_bisects h𝒜
        (T₀.subLeft_inArrangement hc₂ hc₃ hT₀ hL_comb) (T₀.inArrangement_flip₃ hT₀)
        hM𝒜 hbis₁ hbis₂ hord
        (hv₂_eq ▸ T₀.bisectionPoint_mem_subLeft_definingVertices hc₂ hc₃)
        (hv₂_eq ▸ T₀.bisectionPoint_notMem_flip₃_region hc₂ hc₃)
        ((T₀.subLeft_region_inter_flip₃_region_subset hc₂ hc₃).trans hsub_def)
    · refine three_le_card_ordinaryPoints_of_simultaneous_bisects h𝒜
        (T₀.flip₁.subLeft_inArrangement hc₂ hc₃ (T₀.inArrangement_flip₁ hT₀)
          (by simpa using hL_comb))
        (T₀.inArrangement_flip₂ hT₀) hM𝒜 hbis₁ hbis₂ hord
        (hv₂_eq ▸ T₀.bisectionPoint_mem_flip₁_subLeft_definingVertices hc₂ hc₃)
        (hv₂_eq ▸ T₀.bisectionPoint_notMem_flip₂_region hc₂ hc₃) ?_
      rw [T₀.flip₁_subLeft_definingVertices hc₂ hc₃]
      exact (T₀.flip₁_subLeft_region_inter_flip₂_region_subset hc₂ hc₃).trans hsub_def

/-- **Theorem 5.4** (`main_thm`, Lenchner–Sengupta 2026): Every finite
projective line arrangement `𝒜` in `ℙ ℝ (Fin 3 → ℝ)` that is not a pencil (`IsNonPencil 𝒜`) has at
least `3` ordinary points (`3 ≤ (ordinaryPoints 𝒜).card`). -/
theorem main_thm
    {𝒜 : Finset (Projectivization.Subspace ℝ (Fin 3 → ℝ))}
    (h𝒜 : IsProjectiveLineArrangement 𝒜) (hnp : IsNonPencil 𝒜) :
    3 ≤ (ordinaryPoints 𝒜).card := by
  have h𝒜_finrank := (isProjectiveLineArrangement_iff 𝒜).mp h𝒜
  obtain ⟨L₁, hL₁, L₂, hL₂, L₃, hL₃, -, -, -, hnc⟩ := exists_three_nonconcurrent_lines h𝒜 hnp
  obtain ⟨T, hT₁, hT₂, hT₃⟩ :=
    exists_triangularRegion_of_three_nonconcurrent
      (h𝒜_finrank L₁ hL₁) (h𝒜_finrank L₂ hL₂) (h𝒜_finrank L₃ hL₃) hnc
  have hT : T.InArrangement 𝒜 := (T.inArrangement_iff 𝒜).mpr
    ⟨by rwa [T.line₁_def, hT₁], by rwa [T.line₂_def, hT₂], by rwa [T.line₃_def, hT₃]⟩
  by_cases h1 : IsOrdinaryPoint 𝒜 T.vertex₁
  · by_cases h2 : IsOrdinaryPoint 𝒜 T.vertex₂
    · by_cases h3 : IsOrdinaryPoint 𝒜 T.vertex₃
      · exact three_le_card_ordinaryPoints_of_three h𝒜 h1 h2 h3
          T.vertex₁_ne_vertex₂ T.vertex₁_ne_vertex₃ T.vertex₂_ne_vertex₃
      · have hnot : ¬ IsOrdinaryPoint 𝒜 T.rotate.rotate.vertex₁ := by simpa using h3
        have hT' : T.rotate.rotate.InArrangement 𝒜 := by
          rwa [TriangularRegion.inArrangement_rotate_iff,
            TriangularRegion.inArrangement_rotate_iff]
        rcases (T.rotate.rotate.inArrangement_iff 𝒜).mp hT' with ⟨_, h₂, h₃⟩
        obtain ⟨L₄, hL₄, hvL₄, hne₂, hne₃⟩ :=
          exists_third_line_of_not_isOrdinaryPoint h₂ h₃ T.rotate.rotate.line₂_ne_line₃
            T.rotate.rotate.vertex₁_mem_line₂ T.rotate.rotate.vertex₁_mem_line₃ hnot
        rcases T.rotate.rotate.exists_bisectsFromApex_or_flip₂_of_mem_vertex₁
            (h𝒜_finrank L₄ hL₄) hvL₄ hne₂ hne₃ with ⟨v, hbis⟩ | ⟨v, hbis⟩
        · rcases prop_special_ord_point h𝒜 hT' hL₄ hbis.bisects with
            hord | ⟨T'', L', v', hT'', -, hL', hbis', hord'⟩
          · exact prop_final h𝒜 hT' hL₄ hbis.bisects hord
          · exact prop_final h𝒜 hT'' hL' hbis' hord'
        · have hTf : T.rotate.rotate.flip₂.InArrangement 𝒜 :=
            T.rotate.rotate.inArrangement_flip₂ hT'
          rcases prop_special_ord_point h𝒜 hTf hL₄ hbis.bisects with
            hord | ⟨T'', L', v', hT'', -, hL', hbis', hord'⟩
          · exact prop_final h𝒜 hTf hL₄ hbis.bisects hord
          · exact prop_final h𝒜 hT'' hL' hbis' hord'
    · have hnot : ¬ IsOrdinaryPoint 𝒜 T.rotate.vertex₁ := by simpa using h2
      have hT' : T.rotate.InArrangement 𝒜 := T.inArrangement_rotate_iff.mpr hT
      rcases (T.rotate.inArrangement_iff 𝒜).mp hT' with ⟨_, h₂, h₃⟩
      obtain ⟨L₄, hL₄, hvL₄, hne₂, hne₃⟩ :=
        exists_third_line_of_not_isOrdinaryPoint h₂ h₃ T.rotate.line₂_ne_line₃
          T.rotate.vertex₁_mem_line₂ T.rotate.vertex₁_mem_line₃ hnot
      rcases T.rotate.exists_bisectsFromApex_or_flip₂_of_mem_vertex₁
          (h𝒜_finrank L₄ hL₄) hvL₄ hne₂ hne₃ with ⟨v, hbis⟩ | ⟨v, hbis⟩
      · rcases prop_special_ord_point h𝒜 hT' hL₄ hbis.bisects with
          hord | ⟨T'', L', v', hT'', -, hL', hbis', hord'⟩
        · exact prop_final h𝒜 hT' hL₄ hbis.bisects hord
        · exact prop_final h𝒜 hT'' hL' hbis' hord'
      · have hTf : T.rotate.flip₂.InArrangement 𝒜 := T.rotate.inArrangement_flip₂ hT'
        rcases prop_special_ord_point h𝒜 hTf hL₄ hbis.bisects with
          hord | ⟨T'', L', v', hT'', -, hL', hbis', hord'⟩
        · exact prop_final h𝒜 hTf hL₄ hbis.bisects hord
        · exact prop_final h𝒜 hT'' hL' hbis' hord'
  · rcases (T.inArrangement_iff 𝒜).mp hT with ⟨_, h₂, h₃⟩
    obtain ⟨L₄, hL₄, hvL₄, hne₂, hne₃⟩ :=
      exists_third_line_of_not_isOrdinaryPoint h₂ h₃ T.line₂_ne_line₃
        T.vertex₁_mem_line₂ T.vertex₁_mem_line₃ h1
    rcases T.exists_bisectsFromApex_or_flip₂_of_mem_vertex₁
        (h𝒜_finrank L₄ hL₄) hvL₄ hne₂ hne₃ with ⟨v, hbis⟩ | ⟨v, hbis⟩
    · rcases prop_special_ord_point h𝒜 hT hL₄ hbis.bisects with
        hord | ⟨T'', L', v', hT'', -, hL', hbis', hord'⟩
      · exact prop_final h𝒜 hT hL₄ hbis.bisects hord
      · exact prop_final h𝒜 hT'' hL' hbis' hord'
    · have hTf : T.flip₂.InArrangement 𝒜 := T.inArrangement_flip₂ hT
      rcases prop_special_ord_point h𝒜 hTf hL₄ hbis.bisects with
        hord | ⟨T'', L', v', hT'', -, hL', hbis', hord'⟩
      · exact prop_final h𝒜 hTf hL₄ hbis.bisects hord
      · exact prop_final h𝒜 hT'' hL' hbis' hord'

/-! ### Part 5: Concrete Non-Vacuity & Sharpness Witness on the Three Coordinate Lines -/

/-- The standard coordinate triangular region in `ℙ ℝ (Fin 3 → ℝ)` cut out by the three coordinate
projections `LinearMap.proj 0`, `LinearMap.proj 1`, and `LinearMap.proj 2`. -/
def coordTriangle : TriangularRegion where
  α₁ := LinearMap.proj 0
  α₂ := LinearMap.proj 1
  α₃ := LinearMap.proj 2
  ker_inf_eq_bot := by
    rw [eq_bot_iff]
    intro v hv
    simp only [Submodule.mem_inf, LinearMap.mem_ker, LinearMap.proj_apply] at hv
    rw [Submodule.mem_bot]
    ext i
    fin_cases i
    · exact hv.1.1
    · exact hv.1.2
    · exact hv.2

/-- The explicit projective line arrangement `𝒜₃` of the three coordinate lines
`projLineOfDual (LinearMap.proj 0)`, `projLineOfDual (LinearMap.proj 1)`, and
`projLineOfDual (LinearMap.proj 2)` in `ℙ ℝ (Fin 3 → ℝ)`. -/
def coordLines : Finset (Projectivization.Subspace ℝ (Fin 3 → ℝ)) := by
  classical
  exact {coordTriangle.line₁, coordTriangle.line₂, coordTriangle.line₃}

theorem mem_coordLines_iff {L : Projectivization.Subspace ℝ (Fin 3 → ℝ)} :
    L ∈ coordLines ↔
      L = coordTriangle.line₁ ∨ L = coordTriangle.line₂ ∨ L = coordTriangle.line₃ := by
  classical
  simp [coordLines]

/-- The three coordinate lines `coordLines` form a projective line arrangement in
`ℙ ℝ (Fin 3 → ℝ)`. -/
theorem isProjectiveLineArrangement_coordLines : IsProjectiveLineArrangement coordLines := by
  rw [isProjectiveLineArrangement_iff]
  intro L hL
  rw [mem_coordLines_iff] at hL
  rcases hL with rfl | rfl | rfl
  · exact coordTriangle.finrank_line₁
  · exact coordTriangle.finrank_line₂
  · exact coordTriangle.finrank_line₃

/-- The three coordinate lines `coordLines` form a non-pencil arrangement in
`ℙ ℝ (Fin 3 → ℝ)`. -/
theorem isNonPencil_coordLines : IsNonPencil coordLines := by
  rw [isNonPencil_iff]
  rintro ⟨p, hp⟩
  have hp₁ : p ∈ coordTriangle.line₁ := hp _ (mem_coordLines_iff.mpr (Or.inl rfl))
  have hp₂ : p ∈ coordTriangle.line₂ := hp _ (mem_coordLines_iff.mpr (Or.inr (Or.inl rfl)))
  have hp₃ : p ∈ coordTriangle.line₃ := hp _ (mem_coordLines_iff.mpr (Or.inr (Or.inr rfl)))
  have hp_eq : p = coordTriangle.vertex₁ :=
    coordTriangle.mem_line₂_and_line₃_iff.mp ⟨hp₂, hp₃⟩
  exact coordTriangle.vertex₁_notMem_line₁ (hp_eq ▸ hp₁)

/-- **Non-vacuity and sharpness of Theorem 5.4 (`main_thm`)**: The arrangement `coordLines` of the
three coordinate lines in `ℙ ℝ (Fin 3 → ℝ)` satisfies the hypotheses of `main_thm` and has
exact ordinary-point count `(ordinaryPoints coordLines).card = 3`. -/
theorem three_coord_lines_ordinaryPoints_card_eq_three :
    (ordinaryPoints coordLines).card = 3 := by
  classical
  have hge3 : 3 ≤ (ordinaryPoints coordLines).card :=
    main_thm isProjectiveLineArrangement_coordLines isNonPencil_coordLines
  have hsub : ordinaryPoints coordLines ⊆ coordTriangle.definingVertices := by
    intro p hp
    rw [mem_ordinaryPoints_iff isProjectiveLineArrangement_coordLines,
      isOrdinaryPoint_iff] at hp
    have h2 : 2 ≤ pointMultiplicity coordLines p := by omega
    obtain ⟨L₁, hL₁, L₂, hL₂, hne, hp₁, hp₂⟩ :=
      (two_le_pointMultiplicity_iff coordLines p).mp h2
    rw [mem_coordLines_iff] at hL₁ hL₂
    rw [coordTriangle.mem_definingVertices_iff,
      ← coordTriangle.mem_line₂_and_line₃_iff,
      ← coordTriangle.mem_line₁_and_line₃_iff,
      ← coordTriangle.mem_line₁_and_line₂_iff]
    rcases hL₁ with rfl | rfl | rfl <;> rcases hL₂ with rfl | rfl | rfl
    · exact False.elim (hne rfl)
    · exact Or.inr (Or.inr ⟨hp₁, hp₂⟩)
    · exact Or.inr (Or.inl ⟨hp₁, hp₂⟩)
    · exact Or.inr (Or.inr ⟨hp₂, hp₁⟩)
    · exact False.elim (hne rfl)
    · exact Or.inl ⟨hp₁, hp₂⟩
    · exact Or.inr (Or.inl ⟨hp₂, hp₁⟩)
    · exact Or.inl ⟨hp₂, hp₁⟩
    · exact False.elim (hne rfl)
  have hdef_eq : coordTriangle.definingVertices =
      {coordTriangle.vertex₁, coordTriangle.vertex₂, coordTriangle.vertex₃} := by
    ext p
    simp
  have hcard_def : coordTriangle.definingVertices.card ≤ 3 := by
    rw [hdef_eq]
    exact le_trans (Finset.card_insert_le _ _) (Nat.succ_le_succ (Finset.card_le_two))
  have hle3 : (ordinaryPoints coordLines).card ≤ 3 :=
    le_trans (Finset.card_le_card hsub) hcard_def
  omega

/-- The fourth line `x₁ = x₂` bisecting `coordTriangle` from its apex `vertex₁ = [1 : 0 : 0]`. -/
def bisectorLine : Projectivization.Subspace ℝ (Fin 3 → ℝ) :=
  projLineOfDual ((1 : ℝ) • coordTriangle.α₂ - (1 : ℝ) • coordTriangle.α₃)

/-- The 4-line projective arrangement obtained by adjoining `bisectorLine` to `coordLines`. -/
def bisectedCoordLines : Finset (Projectivization.Subspace ℝ (Fin 3 → ℝ)) := by
  classical
  exact insert bisectorLine coordLines

/-- The bisection point `[0 : 1 : 1]` where `bisectorLine` meets `coordTriangle.line₁`. -/
def bisectionPointCoord : ℙ ℝ (Fin 3 → ℝ) :=
  Projectivization.mk ℝ (coordTriangle.fromCoords 0 1 1) (by simp)

/-- **Joint non-vacuity witness for Proposition 5.1 (`prop_special_ord_point`), Corollary 5.2
(`cor_adj_triangles`), and Proposition 5.3 (`prop_final`)**: The 4-line arrangement
`bisectedCoordLines` contains `coordTriangle` and `bisectorLine`, `bisectorLine` bisects
`coordTriangle` at `bisectionPointCoord`, and `bisectionPointCoord` is an ordinary point of
`bisectedCoordLines`. -/
theorem bisectedCoordLines_nonvacuity :
    IsProjectiveLineArrangement bisectedCoordLines ∧
      coordTriangle.InArrangement bisectedCoordLines ∧
      bisectorLine ∈ bisectedCoordLines ∧
      coordTriangle.Bisects bisectorLine bisectionPointCoord ∧
      IsOrdinaryPoint bisectedCoordLines bisectionPointCoord := by
  classical
  have hbisApex : coordTriangle.BisectsFromApex bisectorLine bisectionPointCoord :=
    coordTriangle.bisectsFromApex_iff.mpr
      ⟨1, 1, zero_lt_one, zero_lt_one, rfl, rfl⟩
  have hbis : coordTriangle.Bisects bisectorLine bisectionPointCoord := hbisApex.bisects
  obtain ⟨hL4_finrank, -, -, hopp, hmem4⟩ := coordTriangle.bisectsFromApex_def.mp hbisApex
  have hmem1 : bisectionPointCoord ∈ coordTriangle.line₁ :=
    (coordTriangle.mem_oppositeEdge_iff.mp hopp).2
  have hmem_L4 : bisectorLine ∈ bisectedCoordLines := by
    simp [bisectedCoordLines]
  have hmem_sub : ∀ L ∈ coordLines, L ∈ bisectedCoordLines := fun L hL ↦ by
    simp [bisectedCoordLines, hL]
  have hArr : IsProjectiveLineArrangement bisectedCoordLines := by
    rw [isProjectiveLineArrangement_iff]
    intro L hL
    have hL' : L = bisectorLine ∨ L ∈ coordLines := by
      simpa [bisectedCoordLines] using hL
    rcases hL' with rfl | hLc
    · exact hL4_finrank
    · have hcl := isProjectiveLineArrangement_coordLines
      rw [isProjectiveLineArrangement_iff] at hcl
      exact hcl L hLc
  have hIn : coordTriangle.InArrangement bisectedCoordLines := by
    rw [coordTriangle.inArrangement_iff]
    exact ⟨hmem_sub _ (mem_coordLines_iff.mpr (Or.inl rfl)),
      hmem_sub _ (mem_coordLines_iff.mpr (Or.inr (Or.inl rfl))),
      hmem_sub _ (mem_coordLines_iff.mpr (Or.inr (Or.inr rfl)))⟩
  have hnot2 : bisectionPointCoord ∉ coordTriangle.line₂ := by
    rw [bisectionPointCoord, coordTriangle.line₂_def, mk_mem_projLineOfDual_iff]
    simp
  have hnot3 : bisectionPointCoord ∉ coordTriangle.line₃ := by
    rw [bisectionPointCoord, coordTriangle.line₃_def, mk_mem_projLineOfDual_iff]
    simp
  have hne14 : bisectorLine ≠ coordTriangle.line₁ := hbisApex.ne_line₁
  have hfilter :
      (bisectedCoordLines.filter fun L ↦ bisectionPointCoord ∈ L) =
        ({bisectorLine, coordTriangle.line₁} :
          Finset (Projectivization.Subspace ℝ (Fin 3 → ℝ))) := by
    ext L
    simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
    have hmem_iff :
        L ∈ bisectedCoordLines ↔
          L = bisectorLine ∨ L = coordTriangle.line₁ ∨
            L = coordTriangle.line₂ ∨ L = coordTriangle.line₃ := by
      simp [bisectedCoordLines, mem_coordLines_iff]
    rw [hmem_iff]
    constructor
    · rintro ⟨rfl | rfl | rfl | rfl, hL⟩
      · exact Or.inl rfl
      · exact Or.inr rfl
      · exact False.elim (hnot2 hL)
      · exact False.elim (hnot3 hL)
    · rintro (rfl | rfl)
      · exact ⟨Or.inl rfl, hmem4⟩
      · exact ⟨Or.inr (Or.inl rfl), hmem1⟩
  have hord : IsOrdinaryPoint bisectedCoordLines bisectionPointCoord := by
    rw [isOrdinaryPoint_iff, pointMultiplicity_def, hfilter, Finset.card_pair hne14]
  exact ⟨hArr, hIn, hmem_L4, hbis, hord⟩

end Papers.arxiv_2608_24656
