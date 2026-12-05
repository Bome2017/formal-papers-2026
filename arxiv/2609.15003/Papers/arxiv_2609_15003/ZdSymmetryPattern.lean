module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Junhao Chen, Jie Zou, "The Borel
   Distinguishing Number of Schreier Graphs", arXiv:2609.15003,
   https://arxiv.org/abs/2609.15003. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_15003.ZdCubeGeometry

import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.EquivFin

/-!
# Cayley Automorphisms on Cubes, Symmetry-Breaking Patterns, and Cube Side Selection

Action of origin-fixing Cayley automorphisms of $\mathbb{Z}^d$ on cubes, universal
symmetry-breaking middle-layer patterns, and existence of large even cube side lengths and core
encodings inside `Papers.«arxiv-2609.15003»` for `arXiv:2609.15003v1`.

## Main declarations

* `Papers.«arxiv-2609.15003».exists_perm_sign_cayleyAutOrigin_zd`: coordinatewise permutation and
  sign formula for `CayleyAutOrigin (Zd d) (stdGenSet d)`.
* `Papers.«arxiv-2609.15003».cayleyAut_cube` (together with `cayleyAut_stdCube`,
  `cayleyAut_cubeAt`, `cayleyAut_cubeBoundary`, `cayleyAut_cubeMiddleLayer`, `cayleyAut_cubeCore`,
  and `Finset.map` counterparts): preservation of cubes, boundaries, middle layers, and cores under
  `CayleyAutOrigin (Zd d) (stdGenSet d)`.
* `Papers.«arxiv-2609.15003».symmBreakPoint`, `Papers.«arxiv-2609.15003».HasMiddlePattern`,
  `Papers.«arxiv-2609.15003».symmBreakPattern`,
  `Papers.«arxiv-2609.15003».not_hasMiddlePattern_cayleyAut_smul`: symmetry-breaking middle-layer
  pattern on `stdCubeMiddleLayer d k`.
* `Papers.«arxiv-2609.15003».exists_even_cubeSide`,
  `Papers.«arxiv-2609.15003».exists_core_encoding`: existence of an even cube side length
  `k > max 6 (3 * d + 2)` satisfying `n ^ ((k + 1) ^ d) ≤ (n + 1) ^ ((k - 3) ^ d)` and an injective
  core encoding `(stdCube d k → Fin n) → (stdCubeCore d k → Fin (n + 1))`.

## Source correspondence

* Section 5 (`main.tex:327, 349–399, 420`) of `arXiv:2609.15003v1`:
  * Middle-layer pattern predicate (`main.tex:327`): `HasMiddlePattern`.
  * Corollary 5.2 (`\label{cube}`, `main.tex:349–356`): `exists_perm_sign_cayleyAutOrigin_zd`,
    `cayleyAut_stdCube`, `cayleyAut_cubeAt`, `cayleyAut_cubeBoundary`,
    `cayleyAut_cubeMiddleLayer`, `cayleyAut_cubeCore`, `cayleyAut_mul_of_mem_stdCube`,
    `cayleyAut_cube`, `cayleyAut_smul_eq_on_stdCubeBoundary`.
  * Cube side-length selection, symmetry-breaking pattern $p$, and core injection $\psi$ in the
    proof of Theorem 5.3 (`\label{upperbound}`, `main.tex:364–399`): `symmBreakPoint`,
    `symmBreakPoint_mem_stdCubeMiddleLayer`, `cayleyAutOrigin_symmBreakPoint_ne`,
    `symmBreakPattern`, `symmBreakPattern_ne_last`, `not_hasMiddlePattern_cayleyAut_smul`,
    `exists_even_cubeSide`, `exists_core_encoding`.
-/

@[expose] public section

open Finset Function Set
open scoped Pointwise

namespace Papers.arxiv_2609_15003

section CayleyAutCube

/-- Coordinate evaluation form of `cayleyAutOrigin_zd_char`: for every
`γ : CayleyAutOrigin (Zd d) (stdGenSet d)`, there exist a permutation `σ : Equiv.Perm (Fin d)` and
signs `ε : Fin d → ℤ` in `{1, -1}` such that `toAdd (γ.1 u) (σ i) = ε i * toAdd u i`. -/
theorem exists_perm_sign_cayleyAutOrigin_zd {d : ℕ}
    (γ : CayleyAutOrigin (Zd d) (stdGenSet d)) :
    ∃ (σ : Equiv.Perm (Fin d)) (ε : Fin d → ℤ), (∀ i, ε i = 1 ∨ ε i = -1) ∧
      ∀ (u : Zd d) (i : Fin d),
        Multiplicative.toAdd (γ.1 u) (σ i) = ε i * Multiplicative.toAdd u i := by
  obtain ⟨σ, ε, hε, hγ⟩ := cayleyAutOrigin_zd_char γ
  refine ⟨σ, ε, hε, fun u i ↦ ?_⟩
  have hu := congrFun (hγ (Multiplicative.toAdd u)) (σ i)
  rw [ofAdd_toAdd] at hu
  rw [hu, Finset.sum_apply, Finset.sum_eq_single i]
  · simp [stdBasis_apply_self]
  · intro j _ hji
    simp [stdBasis_apply_of_ne (σ.injective.ne hji.symm)]
  · intro hi; exact absurd (Finset.mem_univ i) hi

private lemma cayleyAut_forall_abs_le {d : ℕ} (γ : CayleyAutOrigin (Zd d) (stdGenSet d))
    (M : ℤ) (u : Zd d) :
    (∀ i : Fin d, |Multiplicative.toAdd (γ.1 u) i| ≤ M) ↔
      (∀ i : Fin d, |Multiplicative.toAdd u i| ≤ M) := by
  obtain ⟨σ, ε, hε, hcoord⟩ := exists_perm_sign_cayleyAutOrigin_zd γ
  have habs : ∀ i : Fin d,
      |Multiplicative.toAdd (γ.1 u) (σ i)| = |Multiplicative.toAdd u i| := fun i ↦ by
    rw [hcoord u i, abs_mul]; rcases hε i with h1 | h1 <;> simp [h1]
  exact ⟨fun h i ↦ habs i ▸ h (σ i), fun h j ↦ by
    obtain ⟨i, rfl⟩ := σ.surjective j; exact (habs i).symm ▸ h i⟩

private lemma cayleyAut_mul_inv {d : ℕ} (γ : CayleyAutOrigin (Zd d) (stdGenSet d))
    (x g : Zd d) : γ.1 (x * g⁻¹) = γ.1 x * (γ.1 g)⁻¹ := by
  apply mul_right_cancel (b := γ.1 g)
  rw [inv_mul_cancel_right, ← cayleyAutOrigin_zd_mul, inv_mul_cancel_right]

@[simp] theorem cayleyAut_mem_stdCube {d k : ℕ}
    (γ : CayleyAutOrigin (Zd d) (stdGenSet d)) (u : Zd d) :
    γ.1 u ∈ stdCube d k ↔ u ∈ stdCube d k := by
  rw [mem_stdCube_iff, mem_stdCube_iff]
  exact cayleyAut_forall_abs_le γ _ u

@[simp] theorem cayleyAut_mem_stdCubeInterior {d k : ℕ}
    (γ : CayleyAutOrigin (Zd d) (stdGenSet d)) (u : Zd d) :
    γ.1 u ∈ stdCubeInterior d k ↔ u ∈ stdCubeInterior d k := by
  rw [mem_stdCubeInterior_iff, mem_stdCubeInterior_iff]
  exact cayleyAut_forall_abs_le γ _ u

@[simp] theorem cayleyAut_mem_stdCubeCore {d k : ℕ}
    (γ : CayleyAutOrigin (Zd d) (stdGenSet d)) (u : Zd d) :
    γ.1 u ∈ stdCubeCore d k ↔ u ∈ stdCubeCore d k := by
  rw [mem_stdCubeCore_iff, mem_stdCubeCore_iff]
  exact cayleyAut_forall_abs_le γ _ u

@[simp] theorem cayleyAut_mem_stdCubeBoundary {d k : ℕ}
    (γ : CayleyAutOrigin (Zd d) (stdGenSet d)) (u : Zd d) :
    γ.1 u ∈ stdCubeBoundary d k ↔ u ∈ stdCubeBoundary d k := by
  simp [mem_stdCubeBoundary_sdiff]

@[simp] theorem cayleyAut_mem_stdCubeMiddleLayer {d k : ℕ}
    (γ : CayleyAutOrigin (Zd d) (stdGenSet d)) (u : Zd d) :
    γ.1 u ∈ stdCubeMiddleLayer d k ↔ u ∈ stdCubeMiddleLayer d k := by
  simp [mem_stdCubeMiddleLayer_sdiff]

@[simp] theorem cayleyAut_mem_cubeAt {d k : ℕ}
    (γ : CayleyAutOrigin (Zd d) (stdGenSet d)) (g x : Zd d) :
    γ.1 x ∈ cubeAt d k (γ.1 g) ↔ x ∈ cubeAt d k g := by
  rw [mem_cubeAt_iff, mem_cubeAt_iff, ← cayleyAut_mul_inv, cayleyAut_mem_stdCube]

@[simp] theorem cayleyAut_mem_cubeInterior {d k : ℕ}
    (γ : CayleyAutOrigin (Zd d) (stdGenSet d)) (g x : Zd d) :
    γ.1 x ∈ cubeInterior d k (γ.1 g) ↔ x ∈ cubeInterior d k g := by
  rw [mem_cubeInterior_iff, mem_cubeInterior_iff, ← cayleyAut_mul_inv,
    cayleyAut_mem_stdCubeInterior]

@[simp] theorem cayleyAut_mem_cubeBoundary {d k : ℕ}
    (γ : CayleyAutOrigin (Zd d) (stdGenSet d)) (g x : Zd d) :
    γ.1 x ∈ cubeBoundary d k (γ.1 g) ↔ x ∈ cubeBoundary d k g := by
  rw [mem_cubeBoundary_iff, mem_cubeBoundary_iff, ← cayleyAut_mul_inv,
    cayleyAut_mem_stdCubeBoundary]

@[simp] theorem cayleyAut_mem_cubeMiddleLayer {d k : ℕ}
    (γ : CayleyAutOrigin (Zd d) (stdGenSet d)) (g x : Zd d) :
    γ.1 x ∈ cubeMiddleLayer d k (γ.1 g) ↔ x ∈ cubeMiddleLayer d k g := by
  rw [mem_cubeMiddleLayer_iff, mem_cubeMiddleLayer_iff, ← cayleyAut_mul_inv,
    cayleyAut_mem_stdCubeMiddleLayer]

@[simp] theorem cayleyAut_mem_cubeCore {d k : ℕ}
    (γ : CayleyAutOrigin (Zd d) (stdGenSet d)) (g x : Zd d) :
    γ.1 x ∈ cubeCore d k (γ.1 g) ↔ x ∈ cubeCore d k g := by
  rw [mem_cubeCore_iff, mem_cubeCore_iff, ← cayleyAut_mul_inv, cayleyAut_mem_stdCubeCore]

private lemma finset_map_eq_of_equiv_mem {α : Type*} (e : α ≃ α) {s t : Finset α}
    (h : ∀ x : α, e x ∈ t ↔ x ∈ s) : s.map e.toEmbedding = t := by
  ext y; obtain ⟨x, rfl⟩ := e.surjective y; simp [h]

private lemma set_image_eq_of_equiv_mem {α : Type*} (e : α ≃ α) {s t : Finset α}
    (h : ∀ x : α, e x ∈ t ↔ x ∈ s) : e '' (s : Set α) = (t : Set α) := by
  ext y; obtain ⟨x, rfl⟩ := e.surjective y; simp [h]

/-- Every `γ : CayleyAutOrigin (Zd d) (stdGenSet d)` maps `stdCube d k` onto itself as a `Finset`.
-/
theorem cayleyAut_map_stdCube {d k : ℕ} (γ : CayleyAutOrigin (Zd d) (stdGenSet d)) :
    (stdCube d k).map γ.1.toEquiv.toEmbedding = stdCube d k :=
  finset_map_eq_of_equiv_mem γ.1.toEquiv (cayleyAut_mem_stdCube γ)

/-- Every `γ : CayleyAutOrigin (Zd d) (stdGenSet d)` maps `stdCube d k` onto itself as a set. -/
theorem cayleyAut_stdCube {d k : ℕ} (γ : CayleyAutOrigin (Zd d) (stdGenSet d)) :
    γ.1 '' (stdCube d k : Set (Zd d)) = (stdCube d k : Set (Zd d)) :=
  set_image_eq_of_equiv_mem γ.1.toEquiv (cayleyAut_mem_stdCube γ)

/-- Every `γ : CayleyAutOrigin (Zd d) (stdGenSet d)` maps `cubeAt d k g` onto
`cubeAt d k (γ.1 g)` as a `Finset`. -/
theorem cayleyAut_map_cubeAt {d k : ℕ} (γ : CayleyAutOrigin (Zd d) (stdGenSet d)) (g : Zd d) :
    (cubeAt d k g).map γ.1.toEquiv.toEmbedding = cubeAt d k (γ.1 g) :=
  finset_map_eq_of_equiv_mem γ.1.toEquiv (cayleyAut_mem_cubeAt γ g)

/-- Every `γ : CayleyAutOrigin (Zd d) (stdGenSet d)` maps `cubeAt d k g` onto
`cubeAt d k (γ.1 g)` as a set. -/
theorem cayleyAut_cubeAt {d k : ℕ} (γ : CayleyAutOrigin (Zd d) (stdGenSet d)) (g : Zd d) :
    γ.1 '' (cubeAt d k g : Set (Zd d)) = (cubeAt d k (γ.1 g) : Set (Zd d)) :=
  set_image_eq_of_equiv_mem γ.1.toEquiv (cayleyAut_mem_cubeAt γ g)

/-- Every `γ : CayleyAutOrigin (Zd d) (stdGenSet d)` maps `cubeBoundary d k g` onto
`cubeBoundary d k (γ.1 g)` as a `Finset`. -/
theorem cayleyAut_map_cubeBoundary {d k : ℕ}
    (γ : CayleyAutOrigin (Zd d) (stdGenSet d)) (g : Zd d) :
    (cubeBoundary d k g).map γ.1.toEquiv.toEmbedding = cubeBoundary d k (γ.1 g) :=
  finset_map_eq_of_equiv_mem γ.1.toEquiv (cayleyAut_mem_cubeBoundary γ g)

/-- Every `γ : CayleyAutOrigin (Zd d) (stdGenSet d)` maps `cubeBoundary d k g` onto
`cubeBoundary d k (γ.1 g)` as a set. -/
theorem cayleyAut_cubeBoundary {d k : ℕ}
    (γ : CayleyAutOrigin (Zd d) (stdGenSet d)) (g : Zd d) :
    γ.1 '' (cubeBoundary d k g : Set (Zd d)) = (cubeBoundary d k (γ.1 g) : Set (Zd d)) :=
  set_image_eq_of_equiv_mem γ.1.toEquiv (cayleyAut_mem_cubeBoundary γ g)

/-- Every `γ : CayleyAutOrigin (Zd d) (stdGenSet d)` maps `cubeMiddleLayer d k g` onto
`cubeMiddleLayer d k (γ.1 g)` as a `Finset`. -/
theorem cayleyAut_map_cubeMiddleLayer {d k : ℕ}
    (γ : CayleyAutOrigin (Zd d) (stdGenSet d)) (g : Zd d) :
    (cubeMiddleLayer d k g).map γ.1.toEquiv.toEmbedding = cubeMiddleLayer d k (γ.1 g) :=
  finset_map_eq_of_equiv_mem γ.1.toEquiv (cayleyAut_mem_cubeMiddleLayer γ g)

/-- Every `γ : CayleyAutOrigin (Zd d) (stdGenSet d)` maps `cubeMiddleLayer d k g` onto
`cubeMiddleLayer d k (γ.1 g)` as a set. -/
theorem cayleyAut_cubeMiddleLayer {d k : ℕ}
    (γ : CayleyAutOrigin (Zd d) (stdGenSet d)) (g : Zd d) :
    γ.1 '' (cubeMiddleLayer d k g : Set (Zd d)) = (cubeMiddleLayer d k (γ.1 g) : Set (Zd d)) :=
  set_image_eq_of_equiv_mem γ.1.toEquiv (cayleyAut_mem_cubeMiddleLayer γ g)

/-- Every `γ : CayleyAutOrigin (Zd d) (stdGenSet d)` maps `cubeCore d k g` onto
`cubeCore d k (γ.1 g)` as a `Finset`. -/
theorem cayleyAut_map_cubeCore {d k : ℕ}
    (γ : CayleyAutOrigin (Zd d) (stdGenSet d)) (g : Zd d) :
    (cubeCore d k g).map γ.1.toEquiv.toEmbedding = cubeCore d k (γ.1 g) :=
  finset_map_eq_of_equiv_mem γ.1.toEquiv (cayleyAut_mem_cubeCore γ g)

/-- Every `γ : CayleyAutOrigin (Zd d) (stdGenSet d)` maps `cubeCore d k g` onto
`cubeCore d k (γ.1 g)` as a set. -/
theorem cayleyAut_cubeCore {d k : ℕ}
    (γ : CayleyAutOrigin (Zd d) (stdGenSet d)) (g : Zd d) :
    γ.1 '' (cubeCore d k g : Set (Zd d)) = (cubeCore d k (γ.1 g) : Set (Zd d)) :=
  set_image_eq_of_equiv_mem γ.1.toEquiv (cayleyAut_mem_cubeCore γ g)

/-- Restricting `cayleyAutOrigin_zd_mul` to `u ∈ stdCube d k` gives `γ.1 (u * g) = γ.1 u * γ.1 g`.
-/
theorem cayleyAut_mul_of_mem_stdCube {d k : ℕ}
    (γ : CayleyAutOrigin (Zd d) (stdGenSet d)) (g : Zd d) :
    ∀ u ∈ stdCube d k, γ.1 (u * g) = γ.1 u * γ.1 g :=
  fun u _ ↦ cayleyAutOrigin_zd_mul γ u g

/-- Every `γ : CayleyAutOrigin (Zd d) (stdGenSet d)` sends `cubeAt d k g` to `cubeAt d k (γ.1 g)`
while preserving boundaries, middle layers, cores, and translations `u * g` for `u ∈ stdCube d k`.
-/
theorem cayleyAut_cube {d k : ℕ} (γ : CayleyAutOrigin (Zd d) (stdGenSet d)) (g : Zd d) :
    γ.1 '' (cubeAt d k g : Set (Zd d)) = (cubeAt d k (γ.1 g) : Set (Zd d)) ∧
      γ.1 '' (cubeBoundary d k g : Set (Zd d)) = (cubeBoundary d k (γ.1 g) : Set (Zd d)) ∧
      γ.1 '' (cubeMiddleLayer d k g : Set (Zd d)) = (cubeMiddleLayer d k (γ.1 g) : Set (Zd d)) ∧
      γ.1 '' (cubeCore d k g : Set (Zd d)) = (cubeCore d k (γ.1 g) : Set (Zd d)) ∧
      ∀ u ∈ stdCube d k, γ.1 (u * g) = γ.1 u * γ.1 g :=
  ⟨cayleyAut_cubeAt γ g, cayleyAut_cubeBoundary γ g, cayleyAut_cubeMiddleLayer γ g,
    cayleyAut_cubeCore γ g, cayleyAut_mul_of_mem_stdCube γ g⟩

/-- Applying `γ : CayleyAutOrigin (Zd d) (stdGenSet d)` to a configuration `β` transfers a
constant boundary coloring `c₀` on `cubeBoundary d k g` to `cubeBoundary d k (γ.1 g)`. -/
theorem cayleyAut_smul_eq_on_stdCubeBoundary {d k : ℕ} {K : Type*}
    (γ : CayleyAutOrigin (Zd d) (stdGenSet d)) (β : ShiftSpace (Zd d) K) (g : Zd d) (c₀ : K)
    (hbdy : ∀ x ∈ cubeBoundary d k g, β x = c₀) :
    ∀ u ∈ stdCubeBoundary d k, (γ • β) (u * γ.1 g) = c₀ := by
  intro u hu
  rw [CayleyAutOrigin.smul_apply]
  have hmul : γ.1.symm (u * γ.1 g) = (γ⁻¹ : CayleyAutOrigin (Zd d) (stdGenSet d)).1 u * g := by
    rw [← CayleyAutOrigin.coe_inv_apply, cayleyAutOrigin_zd_mul,
      CayleyAutOrigin.coe_inv_apply γ (γ.1 g), γ.1.symm_apply_apply]
  rw [hmul]
  exact hbdy _ (mul_mem_cubeBoundary_iff.mpr ((cayleyAut_mem_stdCubeBoundary γ⁻¹ u).mpr hu))

end CayleyAutCube

section SymmetryBreakingAndCubeSide

/-- Asymmetry witness in `Zd d` with additive coordinate `(k / 2 : ℤ) - 1` on the last index
`i + 1 = d` and `(i : ℤ) + 1` on all preceding indices. -/
def symmBreakPoint (d k : ℕ) : Zd d :=
  Multiplicative.ofAdd fun i : Fin d ↦
    if (i : ℕ) + 1 = d then ((k / 2 : ℕ) : ℤ) - 1 else ((i : ℕ) : ℤ) + 1

private lemma symmBreakPoint_coord_pos {d k : ℕ} (hk : max 6 (3 * d + 2) < k) (i : Fin d) :
    1 ≤ Multiplicative.toAdd (symmBreakPoint d k) i := by
  have hk6 : 6 < k := (le_max_left 6 (3 * d + 2)).trans_lt hk
  simp only [symmBreakPoint, toAdd_ofAdd]; split_ifs <;> omega

private lemma symmBreakPoint_strictMono {d k : ℕ} (hk : max 6 (3 * d + 2) < k) :
    StrictMono (fun i : Fin d ↦ Multiplicative.toAdd (symmBreakPoint d k) i) := by
  have hk3 : 3 * d + 2 < k := (le_max_right 6 (3 * d + 2)).trans_lt hk
  intro i j hij
  have hij_nat : (i : ℕ) < (j : ℕ) := hij
  have hj_lt := j.isLt
  simp only [symmBreakPoint, toAdd_ofAdd]
  split_ifs <;> omega

/-- For `1 ≤ d` and `max 6 (3 * d + 2) < k`, `symmBreakPoint d k` belongs to
`stdCubeMiddleLayer d k`. -/
theorem symmBreakPoint_mem_stdCubeMiddleLayer {d k : ℕ} (hd : 1 ≤ d)
    (hk : max 6 (3 * d + 2) < k) :
    symmBreakPoint d k ∈ stdCubeMiddleLayer d k := by
  have hk6 : 6 < k := (le_max_left 6 (3 * d + 2)).trans_lt hk
  have hk3 : 3 * d + 2 < k := (le_max_right 6 (3 * d + 2)).trans_lt hk
  rw [mem_stdCubeMiddleLayer_iff]
  refine ⟨fun i ↦ ?_, ⟨d - 1, by omega⟩, ?_⟩
  · have hpos := symmBreakPoint_coord_pos hk i
    rw [abs_of_nonneg (by omega)]
    have hi_lt := i.isLt
    simp only [symmBreakPoint, toAdd_ofAdd]; split_ifs <;> omega
  · simp only [symmBreakPoint, toAdd_ofAdd]
    split_ifs with hlast
    · rw [abs_of_nonneg (by omega)]
    · exact absurd (by omega) hlast

/-- For `max 6 (3 * d + 2) < k`, every nontrivial `γ ≠ 1` in `CayleyAutOrigin (Zd d) (stdGenSet d)`
moves `symmBreakPoint d k`. -/
theorem cayleyAutOrigin_symmBreakPoint_ne {d k : ℕ} (hk : max 6 (3 * d + 2) < k)
    {γ : CayleyAutOrigin (Zd d) (stdGenSet d)} (hγ : γ ≠ 1) :
    γ.1 (symmBreakPoint d k) ≠ symmBreakPoint d k := by
  intro hfix
  apply hγ
  obtain ⟨σ, ε, hε, hcoord⟩ := exists_perm_sign_cayleyAutOrigin_zd γ
  have hv : ∀ i : Fin d, Multiplicative.toAdd (symmBreakPoint d k) (σ i) =
      ε i * Multiplicative.toAdd (symmBreakPoint d k) i := fun i ↦ by
    simpa [hfix] using hcoord (symmBreakPoint d k) i
  have hε1 : ∀ i : Fin d, ε i = 1 := fun i ↦ by
    have h1 := symmBreakPoint_coord_pos hk i
    have h2 := symmBreakPoint_coord_pos hk (σ i)
    have hvi := hv i
    rcases hε i with hpos | hneg
    · exact hpos
    · rw [hneg] at hvi; omega
  have hσ1 : ∀ i : Fin d, σ i = i := fun i ↦
    (symmBreakPoint_strictMono hk).injective (by simpa [hε1 i] using hv i)
  apply CayleyAutOrigin.ext
  intro z
  apply Multiplicative.toAdd.injective
  funext i
  have hz := hcoord z i
  rw [hσ1 i, hε1 i, one_mul] at hz
  exact hz

/-- Predicate asserting that `α : ShiftSpace (Zd d) K` matches `p` on the middle layer of
`cubeAt d k g`: `α (h * g) = p h` for all `h ∈ stdCubeMiddleLayer d k`. -/
def HasMiddlePattern (d k : ℕ) {K : Type*} (p : Zd d → K)
    (α : ShiftSpace (Zd d) K) (g : Zd d) : Prop :=
  ∀ h ∈ stdCubeMiddleLayer d k, α (h * g) = p h

/-- Symmetry-breaking pattern assigning `1 : Fin (n + 1)` to `symmBreakPoint d k` and `0` to all
other points of `Zd d`. -/
def symmBreakPattern (d k n : ℕ) (h : Zd d) : Fin (n + 1) :=
  if h = symmBreakPoint d k then 1 else 0

/-- For `2 ≤ n`, `symmBreakPattern d k n` never takes the value `Fin.last n`. -/
theorem symmBreakPattern_ne_last {d k n : ℕ} (hn : 2 ≤ n) (h : Zd d) :
    symmBreakPattern d k n h ≠ Fin.last n := by
  simp only [symmBreakPattern]
  split_ifs <;> intro heq <;> have hval := congrArg Fin.val heq
  · rw [Fin.val_one', Fin.val_last, Nat.mod_eq_of_lt (by omega)] at hval; omega
  · simp [Fin.val_last] at hval; omega

/-- If `1 ≤ d`, `1 ≤ n`, `max 6 (3 * d + 2) < k`, and `α` has middle-layer pattern
`symmBreakPattern d k n` on `cubeAt d k g`, then for every `γ ≠ 1` in
`CayleyAutOrigin (Zd d) (stdGenSet d)`, `γ • α` does not have `symmBreakPattern d k n` on
`cubeAt d k (γ.1 g)`. -/
theorem not_hasMiddlePattern_cayleyAut_smul {d k n : ℕ} (hd : 1 ≤ d) (hn : 1 ≤ n)
    (hk : max 6 (3 * d + 2) < k) {γ : CayleyAutOrigin (Zd d) (stdGenSet d)} (hγ : γ ≠ 1)
    {α : ShiftSpace (Zd d) (Fin (n + 1))} {g : Zd d}
    (hp : HasMiddlePattern d k (symmBreakPattern d k n) α g) :
    ¬ HasMiddlePattern d k (symmBreakPattern d k n) (γ • α) (γ.1 g) := by
  intro hp'
  let v := symmBreakPoint d k
  have hv_mem : v ∈ stdCubeMiddleLayer d k := symmBreakPoint_mem_stdCubeMiddleLayer hd hk
  have heval := hp' (γ.1 v) ((cayleyAut_mem_stdCubeMiddleLayer γ v).mpr hv_mem)
  have hlhs : (γ • α) (γ.1 v * γ.1 g) = 1 := by
    rw [← cayleyAutOrigin_zd_mul γ v g, CayleyAutOrigin.smul_apply, γ.1.symm_apply_apply,
      hp v hv_mem]
    simp [symmBreakPattern, v]
  have hrhs : symmBreakPattern d k n (γ.1 v) = 0 := by
    have hne := cayleyAutOrigin_symmBreakPoint_ne hk hγ
    simp [symmBreakPattern, v, hne]
  rw [hlhs, hrhs] at heval
  have hval := congrArg Fin.val heval
  rw [Fin.val_one', Fin.val_zero, Nat.mod_eq_of_lt (by omega)] at hval
  omega

private lemma pow_succ_add_mul_le (a : ℕ) :
    ∀ m : ℕ, a ^ (m + 1) + (m + 1) * a ^ m ≤ (a + 1) ^ (m + 1)
  | 0 => by simp
  | m + 1 => by
    have ih := Nat.mul_le_mul_right (a + 1) (pow_succ_add_mul_le a m)
    have hexp : (a ^ (m + 1) + (m + 1) * a ^ m) * (a + 1) =
        (a ^ (m + 2) + (m + 2) * a ^ (m + 1)) + (m + 1) * a ^ m := by ring
    rw [hexp] at ih
    exact le_trans (Nat.le_add_right _ _) ih

private lemma two_mul_pow_self_le {n : ℕ} (hn : 1 ≤ n) : 2 * n ^ n ≤ (n + 1) ^ n := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  have h := pow_succ_add_mul_le (m + 1) m
  have heq : (m + 1) ^ (m + 1) + (m + 1) * (m + 1) ^ m = 2 * (m + 1) ^ (m + 1) := by ring
  rwa [heq] at h

private lemma add_pow_succ_le (a c : ℕ) :
    ∀ m : ℕ, (a + c) ^ (m + 1) ≤ a ^ (m + 1) + (m + 1) * c * (a + c) ^ m
  | 0 => by simp
  | m + 1 => by
    have ih := Nat.mul_le_mul_left (a + c) (add_pow_succ_le a c m)
    have hmon : a ^ (m + 1) ≤ (a + c) ^ (m + 1) := Nat.pow_le_pow_left (Nat.le_add_right a c) _
    calc (a + c) ^ (m + 2) = (a + c) * (a + c) ^ (m + 1) := by ring
      _ ≤ (a + c) * (a ^ (m + 1) + (m + 1) * c * (a + c) ^ m) := ih
      _ = a ^ (m + 2) + c * a ^ (m + 1) + (m + 1) * c * (a + c) ^ (m + 1) := by ring
      _ ≤ a ^ (m + 2) + c * (a + c) ^ (m + 1) + (m + 1) * c * (a + c) ^ (m + 1) := by gcongr
      _ = a ^ (m + 2) + (m + 2) * c * (a + c) ^ (m + 1) := by ring

/-- For all `1 ≤ d` and `2 ≤ n`, there exists an even `k > max 6 (3 * d + 2)` such that
`n ^ ((k + 1) ^ d) ≤ (n + 1) ^ ((k - 3) ^ d)`. -/
theorem exists_even_cubeSide {d n : ℕ} (hd : 1 ≤ d) (hn : 2 ≤ n) :
    ∃ k : ℕ, Even k ∧ max 6 (3 * d + 2) < k ∧
      n ^ ((k + 1) ^ d) ≤ (n + 1) ^ ((k - 3) ^ d) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : d ≠ 0)
  let C : ℕ := n ^ 2 * (4 * (m + 1) * 2 ^ m + n)
  let B : ℕ := max 6 (3 * (m + 1) + 2) + C + 4
  let k : ℕ := 2 * B
  refine ⟨k, ⟨B, by ring⟩, by dsimp [k, B]; omega, ?_⟩
  let a : ℕ := k - 3
  have ha_ge : 4 ≤ a ∧ C ≤ a := by dsimp [a, k, B]; omega
  have hk1 : k + 1 = a + 4 := by dsimp [a, k, B]; omega
  let D : ℕ := (m + 1) * 4 * (a + 4) ^ m
  let t : ℕ := a ^ (m + 1) / n
  have hpow_diff : (k + 1) ^ (m + 1) ≤ a ^ (m + 1) + D := hk1 ▸ add_pow_succ_le a 4 m
  have hdiv_rem : a ^ (m + 1) ≤ n * t + n := by
    have hmod : a ^ (m + 1) % n < n := Nat.mod_lt _ (by omega)
    have hdiv := Nat.div_add_mod (a ^ (m + 1)) n
    dsimp [t]; omega
  have hk_exp : (k + 1) ^ (m + 1) ≤ (D + n) + n * t := by omega
  have ha4_pow : (a + 4) ^ m ≤ 2 ^ m * a ^ m :=
    (Nat.pow_le_pow_left (by omega) m).trans_eq (Nat.mul_pow 2 a m)
  have ham_pos : 1 ≤ a ^ m := Nat.one_le_pow m a (by omega)
  have ht_ge : n * (D + n) ≤ t := by
    rw [Nat.le_div_iff_mul_le (by omega : 0 < n)]
    calc n * (D + n) * n = n ^ 2 * ((m + 1) * 4 * (a + 4) ^ m + n) := by dsimp [D]; ring
      _ ≤ n ^ 2 * ((m + 1) * 4 * (2 ^ m * a ^ m) + n * a ^ m) := by
          gcongr; exact le_mul_of_one_le_right (Nat.zero_le n) ham_pos
      _ = C * a ^ m := by dsimp [C]; ring
      _ ≤ a * a ^ m := Nat.mul_le_mul_right _ ha_ge.2
      _ = a ^ (m + 1) := by ring
  have h2pow : n ^ (D + n) ≤ 2 ^ t :=
    calc n ^ (D + n) ≤ (2 ^ n) ^ (D + n) := Nat.pow_le_pow_left n.lt_two_pow_self.le _
      _ = 2 ^ (n * (D + n)) := (pow_mul 2 n (D + n)).symm
      _ ≤ 2 ^ t := Nat.pow_le_pow_right (by omega) ht_ge
  calc n ^ ((k + 1) ^ (m + 1))
      ≤ n ^ ((D + n) + n * t) := Nat.pow_le_pow_right (by omega) hk_exp
    _ = n ^ (D + n) * (n ^ n) ^ t := by rw [pow_add, pow_mul]
    _ ≤ 2 ^ t * (n ^ n) ^ t := Nat.mul_le_mul_right _ h2pow
    _ = (2 * n ^ n) ^ t := (Nat.mul_pow 2 (n ^ n) t).symm
    _ ≤ ((n + 1) ^ n) ^ t := Nat.pow_le_pow_left (two_mul_pow_self_le (by omega)) t
    _ = (n + 1) ^ (n * t) := (pow_mul (n + 1) n t).symm
    _ ≤ (n + 1) ^ ((k - 3) ^ (m + 1)) :=
          Nat.pow_le_pow_right (by omega) (Nat.mul_div_le (a ^ (m + 1)) n)

/-- When `k ≥ 4` is even and `n ^ ((k + 1) ^ d) ≤ (n + 1) ^ ((k - 3) ^ d)`, there exists an
injective map `(stdCube d k → Fin n) → (stdCubeCore d k → Fin (n + 1))`. -/
theorem exists_core_encoding {d k n : ℕ} (hk_even : Even k) (hk : 4 ≤ k)
    (hpow : n ^ ((k + 1) ^ d) ≤ (n + 1) ^ ((k - 3) ^ d)) :
    ∃ ψ : (stdCube d k → Fin n) → (stdCubeCore d k → Fin (n + 1)), Function.Injective ψ := by
  have hcard : Fintype.card (stdCube d k → Fin n) ≤
      Fintype.card (stdCubeCore d k → Fin (n + 1)) := by
    simpa [Fintype.card_fun, Fintype.card_coe, stdCube_card hk_even,
      stdCubeCore_card hk_even hk] using hpow
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le hcard
  exact ⟨e, e.injective⟩

end SymmetryBreakingAndCubeSide

end Papers.arxiv_2609_15003
