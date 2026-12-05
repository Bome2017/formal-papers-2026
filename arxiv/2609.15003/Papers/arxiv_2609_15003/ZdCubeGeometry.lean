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

public import Papers.arxiv_2609_15003.CayleyAutomorphisms
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Int.Interval

/-!
# Cube Geometry, $\ell^1$ Word Metric, and Cube Separation on $\mathbb{Z}^d$

Cube decompositions (interiors, boundaries, cores, and middle layers), shortest-path $\ell^1$ word
distance on $\mathrm{Cay}(\mathbb{Z}^d, S)$, power-graph orbit separation, and boundary
identification of separated cubes inside `Papers.«arxiv-2609.15003»` for `arXiv:2609.15003v1`.

## Main declarations

* `Papers.«arxiv-2609.15003».stdCube`, `Papers.«arxiv-2609.15003».cubeAt`,
  `Papers.«arxiv-2609.15003».stdCubeInterior`, `Papers.«arxiv-2609.15003».cubeInterior`,
  `Papers.«arxiv-2609.15003».stdCubeBoundary`, `Papers.«arxiv-2609.15003».cubeBoundary`,
  `Papers.«arxiv-2609.15003».stdCubeCore`, `Papers.«arxiv-2609.15003».cubeCore`,
  `Papers.«arxiv-2609.15003».stdCubeMiddleLayer`, `Papers.«arxiv-2609.15003».cubeMiddleLayer`:
  standard and translated cubes in `Zd d` together with their interiors, boundaries, cores, middle
  layers, cardinalities (`stdCube_card`, `cubeAt_card`, `stdCubeInterior_card`, `stdCubeCore_card`,
  `cubeCore_card`), and disjoint decomposition
  (`cubeBoundary_union_cubeMiddleLayer_union_cubeCore`).
* `Papers.«arxiv-2609.15003».cubeInt`: Cayley-neighbor interior operator on `Finset (Zd d)`
  realizing `cubeInterior` and `cubeCore` (`cubeInt_cubeAt`, `cubeInt_cubeInterior`).
* `Papers.«arxiv-2609.15003».dist_rightCayley_zd`: identity between shortest-path distance in
  `SimpleGraph.rightCayley (stdGenSet d)` and the $\ell^1$ metric.
* `Papers.«arxiv-2609.15003».freePartOrbitHom`,
  `Papers.«arxiv-2609.15003».dist_gt_of_not_powerGraph_adj_freePart`,
  `Papers.«arxiv-2609.15003».dist_gt_of_mem_cubeAt`,
  `Papers.«arxiv-2609.15003».disjoint_cubeAt_of_dist_gt`: Cayley-distance separation of cubes along
  free Schreier orbits.
* `Papers.«arxiv-2609.15003».mem_centers_iff_forall_stdCubeBoundary`,
  `Papers.«arxiv-2609.15003».mem_centers_iff_forall_stdCubeBoundary_of_boundary_core`: recovery of
  $(4 d k)$-separated cube centers from constant boundary marker colorings.

## Source correspondence

* Section 5 (`main.tex:323–330, 340–343, 400–403, 418`) of `arXiv:2609.15003v1`:
  * Cubes $Q_k$, $B_g = Q_k + g$, interiors $\mathrm{int}(B_g)$, boundaries $\partial B_g$, cores
    $C(B_g)$, and middle layers $M(B_g)$ (`main.tex:323–328`): `stdCube`, `cubeAt`,
    `stdCubeInterior`, `cubeInterior`, `stdCubeBoundary`, `cubeBoundary`, `stdCubeCore`,
    `cubeCore`, `stdCubeMiddleLayer`, `cubeMiddleLayer`, `cubeInt`, `cubeInt_cubeAt`,
    `cubeInt_cubeInterior`, `stdCube_card`, `stdCubeCore_card`,
    `cubeBoundary_union_cubeMiddleLayer_union_cubeCore`.
  * Standard Cayley $\ell^1$ word metric on $\mathbb{Z}^d$ (`main.tex:330, 340–343`):
    `dist_rightCayley_zd`.
  * Power-graph center separation and boundary identification of changed cubes in the proof of
    Theorem 5.3 (`\label{upperbound}`, `main.tex:400, 418`): `freePartOrbitHom`,
    `dist_gt_of_not_powerGraph_adj_freePart`, `dist_le_of_mem_cubeAt`,
    `dist_le_mul_of_mem_cubeAt`, `dist_gt_of_mem_cubeAt`, `disjoint_cubeAt_of_dist_gt`,
    `mem_centers_iff_forall_stdCubeBoundary`,
    `mem_centers_iff_forall_stdCubeBoundary_of_boundary_core`.
-/

@[expose] public section

open Finset Function Set
open scoped Pointwise

namespace Papers.arxiv_2609_15003

section ZdCubes

private def stdBox (d : ℕ) (r : ℤ) : Finset (Zd d) :=
  (Fintype.piFinset fun _ : Fin d ↦ Finset.Icc (-r) r).map Multiplicative.ofAdd.toEmbedding

private lemma mem_stdBox_iff_Icc {d : ℕ} {r : ℤ} {u : Zd d} :
    u ∈ stdBox d r ↔
      ∀ i : Fin d, -r ≤ Multiplicative.toAdd u i ∧ Multiplicative.toAdd u i ≤ r := by
  rw [stdBox, Finset.mem_map]
  refine ⟨fun ⟨f, hf, hfu⟩ i ↦ ?_, fun h ↦ ⟨Multiplicative.toAdd u, ?_, by simp⟩⟩
  · subst hfu; simpa [Fintype.mem_piFinset] using Fintype.mem_piFinset.mp hf i
  · exact Fintype.mem_piFinset.mpr fun i ↦ Finset.mem_Icc.mpr (h i)

private lemma mem_stdBox_iff {d : ℕ} {r : ℤ} {u : Zd d} :
    u ∈ stdBox d r ↔ ∀ i : Fin d, |Multiplicative.toAdd u i| ≤ r := by
  simp_rw [mem_stdBox_iff_Icc, abs_le]

private lemma stdBox_card {d : ℕ} {r : ℤ} (hr : 0 ≤ r) :
    (stdBox d r).card = (2 * r.toNat + 1) ^ d := by
  rw [stdBox, Finset.card_map, Fintype.card_piFinset_const, Int.card_Icc]; congr 1; omega

private lemma mem_map_mulRight_iff {d : ℕ} {s : Finset (Zd d)} {g x : Zd d} :
    x ∈ s.map ⟨(· * g), mul_left_injective g⟩ ↔ x * g⁻¹ ∈ s := by
  rw [Finset.mem_map]
  exact ⟨fun ⟨u, hu, hux⟩ ↦ by simpa [← hux] using hu,
    fun hx ↦ ⟨x * g⁻¹, hx, inv_mul_cancel_right x g⟩⟩

/-- Standard cube $[-\lfloor k/2 \rfloor, \lfloor k/2 \rfloor]_{\mathbb{Z}}^d$ centered at `1` in
`Zd d`. -/
def stdCube (d k : ℕ) : Finset (Zd d) :=
  (Fintype.piFinset fun _ : Fin d ↦
    Finset.Icc (-((k / 2 : ℕ) : ℤ)) ((k / 2 : ℕ) : ℤ)).map Multiplicative.ofAdd.toEmbedding

/-- Translated cube `stdCube d k * {g}` centered at `g : Zd d`. -/
def cubeAt (d k : ℕ) (g : Zd d) : Finset (Zd d) :=
  (stdCube d k).map ⟨(· * g), mul_left_injective g⟩

/-- Interior $[-\lfloor k/2 \rfloor + 1, \lfloor k/2 \rfloor - 1]_{\mathbb{Z}}^d$ of `stdCube d k`.
-/
def stdCubeInterior (d k : ℕ) : Finset (Zd d) :=
  (Fintype.piFinset fun _ : Fin d ↦
    Finset.Icc (-((k / 2 : ℕ) : ℤ) + 1) (((k / 2 : ℕ) : ℤ) - 1)).map
    Multiplicative.ofAdd.toEmbedding

/-- Interior of `cubeAt d k g` obtained by right-translating `stdCubeInterior d k` by `g`. -/
def cubeInterior (d k : ℕ) (g : Zd d) : Finset (Zd d) :=
  (stdCubeInterior d k).map ⟨(· * g), mul_left_injective g⟩

/-- Boundary `stdCube d k \ stdCubeInterior d k` of the standard cube. -/
def stdCubeBoundary (d k : ℕ) : Finset (Zd d) := stdCube d k \ stdCubeInterior d k

/-- Boundary `cubeAt d k g \ cubeInterior d k g` of the cube centered at `g`. -/
def cubeBoundary (d k : ℕ) (g : Zd d) : Finset (Zd d) := cubeAt d k g \ cubeInterior d k g

/-- Core $[-\lfloor k/2 \rfloor + 2, \lfloor k/2 \rfloor - 2]_{\mathbb{Z}}^d$ of `stdCube d k`. -/
def stdCubeCore (d k : ℕ) : Finset (Zd d) :=
  (Fintype.piFinset fun _ : Fin d ↦
    Finset.Icc (-((k / 2 : ℕ) : ℤ) + 2) (((k / 2 : ℕ) : ℤ) - 2)).map
    Multiplicative.ofAdd.toEmbedding

/-- Core of `cubeAt d k g` obtained by right-translating `stdCubeCore d k` by `g`. -/
def cubeCore (d k : ℕ) (g : Zd d) : Finset (Zd d) :=
  (stdCubeCore d k).map ⟨(· * g), mul_left_injective g⟩

/-- Middle layer `stdCubeInterior d k \ stdCubeCore d k` of the standard cube. -/
def stdCubeMiddleLayer (d k : ℕ) : Finset (Zd d) := stdCubeInterior d k \ stdCubeCore d k

/-- Middle layer `cubeInterior d k g \ cubeCore d k g` of the cube centered at `g`. -/
def cubeMiddleLayer (d k : ℕ) (g : Zd d) : Finset (Zd d) := cubeInterior d k g \ cubeCore d k g

private lemma stdCube_eq_stdBox (d k : ℕ) : stdCube d k = stdBox d ((k / 2 : ℕ) : ℤ) := rfl

private lemma stdCubeInterior_eq_stdBox (d k : ℕ) :
    stdCubeInterior d k = stdBox d (((k / 2 : ℕ) : ℤ) - 1) := by
  simp only [stdCubeInterior, stdBox]
  have hneg : -((k / 2 : ℕ) : ℤ) + 1 = -(((k / 2 : ℕ) : ℤ) - 1) := by ring
  rw [hneg]

private lemma stdCubeCore_eq_stdBox (d k : ℕ) :
    stdCubeCore d k = stdBox d (((k / 2 : ℕ) : ℤ) - 2) := by
  simp only [stdCubeCore, stdBox]
  have hneg : -((k / 2 : ℕ) : ℤ) + 2 = -(((k / 2 : ℕ) : ℤ) - 2) := by ring
  rw [hneg]

theorem mem_stdCube_iff {d k : ℕ} {u : Zd d} :
    u ∈ stdCube d k ↔ ∀ i : Fin d, |Multiplicative.toAdd u i| ≤ ((k / 2 : ℕ) : ℤ) := mem_stdBox_iff

/-- Coordinatewise interval-bound characterization of membership in `stdCube d k`. -/
theorem mem_stdCube_iff_Icc {d k : ℕ} {u : Zd d} :
    u ∈ stdCube d k ↔ ∀ i : Fin d,
      -((k / 2 : ℕ) : ℤ) ≤ Multiplicative.toAdd u i ∧
        Multiplicative.toAdd u i ≤ ((k / 2 : ℕ) : ℤ) := mem_stdBox_iff_Icc

theorem mem_stdCubeInterior_iff {d k : ℕ} {u : Zd d} :
    u ∈ stdCubeInterior d k ↔
      ∀ i : Fin d, |Multiplicative.toAdd u i| ≤ ((k / 2 : ℕ) : ℤ) - 1 := by
  rw [stdCubeInterior_eq_stdBox, mem_stdBox_iff]

theorem mem_stdCubeCore_iff {d k : ℕ} {u : Zd d} :
    u ∈ stdCubeCore d k ↔
      ∀ i : Fin d, |Multiplicative.toAdd u i| ≤ ((k / 2 : ℕ) : ℤ) - 2 := by
  rw [stdCubeCore_eq_stdBox, mem_stdBox_iff]

/-- Set-difference characterization of membership in `stdCubeBoundary d k`. -/
theorem mem_stdCubeBoundary_sdiff {d k : ℕ} {u : Zd d} :
    u ∈ stdCubeBoundary d k ↔ u ∈ stdCube d k ∧ u ∉ stdCubeInterior d k := Finset.mem_sdiff

/-- Set-difference characterization of membership in `stdCubeMiddleLayer d k`. -/
theorem mem_stdCubeMiddleLayer_sdiff {d k : ℕ} {u : Zd d} :
    u ∈ stdCubeMiddleLayer d k ↔ u ∈ stdCubeInterior d k ∧ u ∉ stdCubeCore d k := Finset.mem_sdiff

theorem mem_stdCubeBoundary_iff {d k : ℕ} {u : Zd d} :
    u ∈ stdCubeBoundary d k ↔
      (∀ i : Fin d, |Multiplicative.toAdd u i| ≤ ((k / 2 : ℕ) : ℤ)) ∧
        ∃ i : Fin d, |Multiplicative.toAdd u i| = ((k / 2 : ℕ) : ℤ) := by
  rw [mem_stdCubeBoundary_sdiff, mem_stdCube_iff, mem_stdCubeInterior_iff, not_forall]
  exact and_congr_right fun hle ↦ exists_congr fun i ↦ by have := hle i; omega

theorem mem_stdCubeMiddleLayer_iff {d k : ℕ} {u : Zd d} :
    u ∈ stdCubeMiddleLayer d k ↔
      (∀ i : Fin d, |Multiplicative.toAdd u i| ≤ ((k / 2 : ℕ) : ℤ) - 1) ∧
        ∃ i : Fin d, |Multiplicative.toAdd u i| = ((k / 2 : ℕ) : ℤ) - 1 := by
  rw [mem_stdCubeMiddleLayer_sdiff, mem_stdCubeInterior_iff, mem_stdCubeCore_iff, not_forall]
  exact and_congr_right fun hle ↦ exists_congr fun i ↦ by have := hle i; omega

/-- For `2 ≤ k`, `stdCubeInterior d k` coincides with `stdCube d (k - 2)`. -/
theorem stdCubeInterior_eq_stdCube {d k : ℕ} (hk : 2 ≤ k) :
    stdCubeInterior d k = stdCube d (k - 2) := by
  rw [stdCubeInterior_eq_stdBox, stdCube_eq_stdBox]; congr 1; omega

/-- For `2 ≤ k`, `stdCubeCore d k` coincides with `stdCubeInterior d (k - 2)`. -/
theorem stdCubeCore_eq_stdCubeInterior {d k : ℕ} (hk : 2 ≤ k) :
    stdCubeCore d k = stdCubeInterior d (k - 2) := by
  rw [stdCubeCore_eq_stdBox, stdCubeInterior_eq_stdBox]; congr 1; omega

/-- For `4 ≤ k`, `stdCubeCore d k` coincides with `stdCube d (k - 4)`. -/
theorem stdCubeCore_eq_stdCube {d k : ℕ} (hk : 4 ≤ k) :
    stdCubeCore d k = stdCube d (k - 4) := by
  rw [stdCubeCore_eq_stdBox, stdCube_eq_stdBox]; congr 1; omega

/-- For even `k`, `stdCube d k` has cardinality `(k + 1) ^ d`. -/
theorem stdCube_card {d k : ℕ} (hk : Even k) : (stdCube d k).card = (k + 1) ^ d := by
  rw [stdCube_eq_stdBox, stdBox_card (Nat.cast_nonneg _)]
  obtain ⟨m, rfl⟩ := hk; congr 1; omega

/-- For even `k`, `cubeAt d k g` has cardinality `(k + 1) ^ d`. -/
theorem cubeAt_card {d k : ℕ} (hk : Even k) (g : Zd d) : (cubeAt d k g).card = (k + 1) ^ d := by
  rw [cubeAt, Finset.card_map, stdCube_card hk]

/-- For even `k ≥ 2`, `stdCubeInterior d k` has cardinality `(k - 1) ^ d`. -/
theorem stdCubeInterior_card {d k : ℕ} (hk_even : Even k) (hk : 2 ≤ k) :
    (stdCubeInterior d k).card = (k - 1) ^ d := by
  obtain ⟨m, rfl⟩ := hk_even
  rw [stdCubeInterior_eq_stdCube hk, stdCube_card ⟨m - 1, by omega⟩]; congr 1; omega

/-- For even `k ≥ 4`, `stdCubeCore d k` has cardinality `(k - 3) ^ d`. -/
theorem stdCubeCore_card {d k : ℕ} (hk_even : Even k) (hk : 4 ≤ k) :
    (stdCubeCore d k).card = (k - 3) ^ d := by
  obtain ⟨m, rfl⟩ := hk_even
  rw [stdCubeCore_eq_stdCube hk, stdCube_card ⟨m - 2, by omega⟩]; congr 1; omega

/-- For even `k ≥ 4`, `cubeCore d k g` has cardinality `(k - 3) ^ d`. -/
theorem cubeCore_card {d k : ℕ} (hk_even : Even k) (hk : 4 ≤ k) (g : Zd d) :
    (cubeCore d k g).card = (k - 3) ^ d := by
  rw [cubeCore, Finset.card_map, stdCubeCore_card hk_even hk]

/-- `cubeBoundary d k g` is the right translate of `stdCubeBoundary d k` by `g`. -/
theorem cubeBoundary_eq_map (d k : ℕ) (g : Zd d) :
    cubeBoundary d k g = (stdCubeBoundary d k).map ⟨(· * g), mul_left_injective g⟩ :=
  (Finset.map_sdiff _ _).symm

/-- `cubeMiddleLayer d k g` is the right translate of `stdCubeMiddleLayer d k` by `g`. -/
theorem cubeMiddleLayer_eq_map (d k : ℕ) (g : Zd d) :
    cubeMiddleLayer d k g = (stdCubeMiddleLayer d k).map ⟨(· * g), mul_left_injective g⟩ :=
  (Finset.map_sdiff _ _).symm

theorem mem_cubeAt_iff {d k : ℕ} {g x : Zd d} : x ∈ cubeAt d k g ↔ x * g⁻¹ ∈ stdCube d k :=
  mem_map_mulRight_iff

theorem mem_cubeInterior_iff {d k : ℕ} {g x : Zd d} :
    x ∈ cubeInterior d k g ↔ x * g⁻¹ ∈ stdCubeInterior d k := mem_map_mulRight_iff

theorem mem_cubeBoundary_iff {d k : ℕ} {g x : Zd d} :
    x ∈ cubeBoundary d k g ↔ x * g⁻¹ ∈ stdCubeBoundary d k := by
  rw [cubeBoundary_eq_map, mem_map_mulRight_iff]

theorem mem_cubeCore_iff {d k : ℕ} {g x : Zd d} : x ∈ cubeCore d k g ↔ x * g⁻¹ ∈ stdCubeCore d k :=
  mem_map_mulRight_iff

theorem mem_cubeMiddleLayer_iff {d k : ℕ} {g x : Zd d} :
    x ∈ cubeMiddleLayer d k g ↔ x * g⁻¹ ∈ stdCubeMiddleLayer d k := by
  rw [cubeMiddleLayer_eq_map, mem_map_mulRight_iff]

@[simp] theorem mul_mem_cubeAt_iff {d k : ℕ} {u g : Zd d} :
    u * g ∈ cubeAt d k g ↔ u ∈ stdCube d k := by rw [mem_cubeAt_iff, mul_inv_cancel_right]

@[simp] theorem mul_mem_cubeInterior_iff {d k : ℕ} {u g : Zd d} :
    u * g ∈ cubeInterior d k g ↔ u ∈ stdCubeInterior d k := by
  rw [mem_cubeInterior_iff, mul_inv_cancel_right]

@[simp] theorem mul_mem_cubeBoundary_iff {d k : ℕ} {u g : Zd d} :
    u * g ∈ cubeBoundary d k g ↔ u ∈ stdCubeBoundary d k := by
  rw [mem_cubeBoundary_iff, mul_inv_cancel_right]

@[simp] theorem mul_mem_cubeCore_iff {d k : ℕ} {u g : Zd d} :
    u * g ∈ cubeCore d k g ↔ u ∈ stdCubeCore d k := by rw [mem_cubeCore_iff, mul_inv_cancel_right]

@[simp] theorem mul_mem_cubeMiddleLayer_iff {d k : ℕ} {u g : Zd d} :
    u * g ∈ cubeMiddleLayer d k g ↔ u ∈ stdCubeMiddleLayer d k := by
  rw [mem_cubeMiddleLayer_iff, mul_inv_cancel_right]

@[simp] theorem mul_mem_cubeAt_mul_iff {d k : ℕ} {x g h : Zd d} :
    x * h ∈ cubeAt d k (g * h) ↔ x ∈ cubeAt d k g := by
  rw [mem_cubeAt_iff, mem_cubeAt_iff, mul_inv_rev, mul_assoc, mul_inv_cancel_left]

@[simp] theorem mul_mem_cubeBoundary_mul_iff {d k : ℕ} {x g h : Zd d} :
    x * h ∈ cubeBoundary d k (g * h) ↔ x ∈ cubeBoundary d k g := by
  rw [mem_cubeBoundary_iff, mem_cubeBoundary_iff, mul_inv_rev, mul_assoc, mul_inv_cancel_left]

@[simp] theorem mul_mem_cubeMiddleLayer_mul_iff {d k : ℕ} {x g h : Zd d} :
    x * h ∈ cubeMiddleLayer d k (g * h) ↔ x ∈ cubeMiddleLayer d k g := by
  rw [mem_cubeMiddleLayer_iff, mem_cubeMiddleLayer_iff, mul_inv_rev, mul_assoc,
    mul_inv_cancel_left]

@[simp] theorem mul_mem_cubeCore_mul_iff {d k : ℕ} {x g h : Zd d} :
    x * h ∈ cubeCore d k (g * h) ↔ x ∈ cubeCore d k g := by
  rw [mem_cubeCore_iff, mem_cubeCore_iff, mul_inv_rev, mul_assoc, mul_inv_cancel_left]

/-- Coordinate interval characterization of `cubeAt d k g`. -/
theorem mem_cubeAt_iff_Icc {d k : ℕ} {g x : Zd d} :
    x ∈ cubeAt d k g ↔ ∀ i : Fin d,
      Multiplicative.toAdd g i - ((k / 2 : ℕ) : ℤ) ≤ Multiplicative.toAdd x i ∧
        Multiplicative.toAdd x i ≤ Multiplicative.toAdd g i + ((k / 2 : ℕ) : ℤ) := by
  rw [mem_cubeAt_iff, mem_stdCube_iff_Icc]
  exact forall_congr' fun i ↦ by simp only [toAdd_mul, toAdd_inv, Pi.add_apply, Pi.neg_apply]; omega

/-- Coordinate interval characterization of `cubeInterior d k g`. -/
theorem mem_cubeInterior_iff_Icc {d k : ℕ} {g x : Zd d} :
    x ∈ cubeInterior d k g ↔ ∀ i : Fin d,
      (Multiplicative.toAdd g i - ((k / 2 : ℕ) : ℤ)) + 1 ≤ Multiplicative.toAdd x i ∧
        Multiplicative.toAdd x i ≤ (Multiplicative.toAdd g i + ((k / 2 : ℕ) : ℤ)) - 1 := by
  rw [mem_cubeInterior_iff, stdCubeInterior_eq_stdBox, mem_stdBox_iff_Icc]
  exact forall_congr' fun i ↦ by simp only [toAdd_mul, toAdd_inv, Pi.add_apply, Pi.neg_apply]; omega

/-- Intrinsic Cayley-neighbor interior operator on finite subsets `B : Finset (Zd d)`, retaining
elements whose standard-generator translates `s * x` all lie in `B`. -/
noncomputable def cubeInt (d : ℕ) (B : Finset (Zd d)) : Finset (Zd d) :=
  B.filter fun x ↦ ∀ s ∈ stdGenFinset d, s * x ∈ B

private lemma cubeInt_map_stdBox (d : ℕ) (r : ℤ) (g : Zd d) :
    cubeInt d ((stdBox d r).map ⟨(· * g), mul_left_injective g⟩) =
      (stdBox d (r - 1)).map ⟨(· * g), mul_left_injective g⟩ := by
  have hmem : ∀ (q : ℤ) (y : Zd d), y ∈ (stdBox d q).map ⟨(· * g), mul_left_injective g⟩ ↔
      ∀ i : Fin d, Multiplicative.toAdd g i - q ≤ Multiplicative.toAdd y i ∧
        Multiplicative.toAdd y i ≤ Multiplicative.toAdd g i + q := fun q y ↦ by
    rw [mem_map_mulRight_iff, mem_stdBox_iff_Icc]
    exact forall_congr' fun i ↦ by
      simp only [toAdd_mul, toAdd_inv, Pi.add_apply, Pi.neg_apply]; omega
  ext x
  rw [cubeInt, Finset.mem_filter, hmem r x, hmem (r - 1) x]
  constructor
  · rintro ⟨_, hstep⟩ i
    have hpos : Multiplicative.ofAdd (stdBasis d i) ∈ stdGenFinset d :=
      Finset.mem_coe.mp (mem_stdGenSet_iff.mpr ⟨i, 1, Or.inl rfl, (one_smul ℤ _).symm⟩)
    have hneg : Multiplicative.ofAdd (-stdBasis d i) ∈ stdGenFinset d :=
      Finset.mem_coe.mp (mem_stdGenSet_iff.mpr ⟨i, -1, Or.inr rfl, (neg_one_smul ℤ _).symm⟩)
    have h1 := (hmem r _).mp (hstep _ hpos) i
    have h2 := (hmem r _).mp (hstep _ hneg) i
    simp only [toAdd_mul, toAdd_ofAdd, Pi.add_apply, Pi.neg_apply, stdBasis_apply_self] at h1 h2
    omega
  · intro hx
    refine ⟨fun i ↦ by have := hx i; omega, fun s hs ↦ (hmem r _).mpr fun j ↦ ?_⟩
    obtain ⟨i, ε, hε, hs_eq⟩ := mem_stdGenSet_iff.mp (Finset.mem_coe.mpr hs)
    have hxj := hx j
    simp only [toAdd_mul, Pi.add_apply, congrFun hs_eq j]
    by_cases hji : j = i
    · subst hji
      simp only [Pi.smul_apply, stdBasis_apply_self, smul_eq_mul, mul_one]
      rcases hε with rfl | rfl <;> omega
    · simp only [Pi.smul_apply, stdBasis_apply_of_ne hji, smul_eq_mul, mul_zero, zero_add]
      omega

/-- Applying `cubeInt d` to `cubeAt d k g` yields `cubeInterior d k g`. -/
theorem cubeInt_cubeAt (d k : ℕ) (g : Zd d) :
    cubeInt d (cubeAt d k g) = cubeInterior d k g := by
  rw [cubeAt, cubeInterior, stdCube_eq_stdBox, stdCubeInterior_eq_stdBox, cubeInt_map_stdBox]

/-- Applying `cubeInt d` to `cubeInterior d k g` yields `cubeCore d k g`. -/
theorem cubeInt_cubeInterior (d k : ℕ) (g : Zd d) :
    cubeInt d (cubeInterior d k g) = cubeCore d k g := by
  rw [cubeInterior, cubeCore, stdCubeInterior_eq_stdBox, stdCubeCore_eq_stdBox, cubeInt_map_stdBox]
  congr 2; ring

/-- `stdCubeCore d k` is contained in `stdCubeInterior d k`. -/
theorem stdCubeCore_subset_stdCubeInterior (d k : ℕ) :
    stdCubeCore d k ⊆ stdCubeInterior d k := fun _ hu ↦
  mem_stdCubeInterior_iff.mpr fun i ↦ (mem_stdCubeCore_iff.mp hu i).trans (by omega)

/-- `stdCubeInterior d k` is contained in `stdCube d k`. -/
theorem stdCubeInterior_subset_stdCube (d k : ℕ) :
    stdCubeInterior d k ⊆ stdCube d k := fun _ hu ↦
  mem_stdCube_iff.mpr fun i ↦ (mem_stdCubeInterior_iff.mp hu i).trans (by omega)

/-- `cubeCore d k g` is contained in `cubeInterior d k g`. -/
theorem cubeCore_subset_cubeInterior (d k : ℕ) (g : Zd d) :
    cubeCore d k g ⊆ cubeInterior d k g :=
  Finset.map_subset_map.mpr (stdCubeCore_subset_stdCubeInterior d k)

/-- `cubeInterior d k g` is contained in `cubeAt d k g`. -/
theorem cubeInterior_subset_cubeAt (d k : ℕ) (g : Zd d) :
    cubeInterior d k g ⊆ cubeAt d k g :=
  Finset.map_subset_map.mpr (stdCubeInterior_subset_stdCube d k)

/-- `cubeCore d k g` is contained in `cubeAt d k g`. -/
theorem cubeCore_subset_cubeAt (d k : ℕ) (g : Zd d) : cubeCore d k g ⊆ cubeAt d k g :=
  (cubeCore_subset_cubeInterior d k g).trans (cubeInterior_subset_cubeAt d k g)

/-- `cubeBoundary d k g` is contained in `cubeAt d k g`. -/
theorem cubeBoundary_subset_cubeAt (d k : ℕ) (g : Zd d) : cubeBoundary d k g ⊆ cubeAt d k g :=
  Finset.sdiff_subset

/-- `cubeMiddleLayer d k g` is contained in `cubeInterior d k g`. -/
theorem cubeMiddleLayer_subset_cubeInterior (d k : ℕ) (g : Zd d) :
    cubeMiddleLayer d k g ⊆ cubeInterior d k g := Finset.sdiff_subset

/-- `cubeMiddleLayer d k g` is contained in `cubeAt d k g`. -/
theorem cubeMiddleLayer_subset_cubeAt (d k : ℕ) (g : Zd d) :
    cubeMiddleLayer d k g ⊆ cubeAt d k g :=
  (cubeMiddleLayer_subset_cubeInterior d k g).trans (cubeInterior_subset_cubeAt d k g)

/-- `cubeBoundary d k g` and `cubeInterior d k g` are disjoint. -/
theorem disjoint_cubeBoundary_cubeInterior (d k : ℕ) (g : Zd d) :
    Disjoint (cubeBoundary d k g) (cubeInterior d k g) := Finset.sdiff_disjoint

/-- `cubeBoundary d k g` and `cubeMiddleLayer d k g` are disjoint. -/
theorem disjoint_cubeBoundary_cubeMiddleLayer (d k : ℕ) (g : Zd d) :
    Disjoint (cubeBoundary d k g) (cubeMiddleLayer d k g) :=
  (disjoint_cubeBoundary_cubeInterior d k g).mono_right (cubeMiddleLayer_subset_cubeInterior d k g)

/-- `cubeBoundary d k g` and `cubeCore d k g` are disjoint. -/
theorem disjoint_cubeBoundary_cubeCore (d k : ℕ) (g : Zd d) :
    Disjoint (cubeBoundary d k g) (cubeCore d k g) :=
  (disjoint_cubeBoundary_cubeInterior d k g).mono_right (cubeCore_subset_cubeInterior d k g)

/-- `cubeMiddleLayer d k g` and `cubeCore d k g` are disjoint. -/
theorem disjoint_cubeMiddleLayer_cubeCore (d k : ℕ) (g : Zd d) :
    Disjoint (cubeMiddleLayer d k g) (cubeCore d k g) := Finset.sdiff_disjoint

/-- Every cube `cubeAt d k g` decomposes as the union of its boundary, middle layer, and core. -/
theorem cubeBoundary_union_cubeMiddleLayer_union_cubeCore (d k : ℕ) (g : Zd d) :
    cubeBoundary d k g ∪ cubeMiddleLayer d k g ∪ cubeCore d k g = cubeAt d k g := by
  rw [Finset.union_assoc, cubeMiddleLayer,
    Finset.sdiff_union_of_subset (cubeCore_subset_cubeInterior d k g), cubeBoundary,
    Finset.sdiff_union_of_subset (cubeInterior_subset_cubeAt d k g)]

/-- The identity element `1 : Zd d` belongs to `stdCube d k`. -/
theorem one_mem_stdCube (d k : ℕ) : (1 : Zd d) ∈ stdCube d k :=
  mem_stdCube_iff.mpr fun _ ↦ by
    simp only [toAdd_one, Pi.zero_apply, abs_zero]; exact Nat.cast_nonneg _

/-- Every center `g : Zd d` belongs to `cubeAt d k g`. -/
theorem self_mem_cubeAt (d k : ℕ) (g : Zd d) : g ∈ cubeAt d k g := by
  simpa using mul_mem_cubeAt_iff.mpr (one_mem_stdCube d k)

/-- For `4 ≤ k`, `1 : Zd d` belongs to `stdCubeCore d k`. -/
theorem one_mem_stdCubeCore {d k : ℕ} (hk : 4 ≤ k) : (1 : Zd d) ∈ stdCubeCore d k :=
  mem_stdCubeCore_iff.mpr fun _ ↦ by simp only [toAdd_one, Pi.zero_apply, abs_zero]; omega

/-- For `4 ≤ k`, every center `g : Zd d` belongs to `cubeCore d k g`. -/
theorem self_mem_cubeCore {d k : ℕ} (hk : 4 ≤ k) (g : Zd d) : g ∈ cubeCore d k g := by
  simpa using mul_mem_cubeCore_iff.mpr (one_mem_stdCubeCore hk)

end ZdCubes

section ZdMetricAndSeparation

private lemma l1_le_walk_length {d : ℕ} :
    ∀ {u v : Zd d} (p : (SimpleGraph.rightCayley (stdGenSet d)).Walk u v),
      ∑ i : Fin d, (Multiplicative.toAdd v i - Multiplicative.toAdd u i).natAbs ≤ p.length
  | _, _, .nil => by simp
  | u, v, .cons (v := w) hadj q => by
    obtain ⟨i₀, ε, hε, hwu⟩ := mem_stdGenSet_iff.mp
      ((SimpleGraph.rightCayley_adj_of_symm (stdGenSet_symm d)).mp hadj).2
    have hstep : ∑ i : Fin d,
        (Multiplicative.toAdd w i - Multiplicative.toAdd u i).natAbs = 1 := by
      have hcoord : ∀ i : Fin d,
          (Multiplicative.toAdd w i - Multiplicative.toAdd u i).natAbs =
            if i = i₀ then 1 else 0 := fun i ↦ by
        have hi := congrFun hwu i
        simp only [toAdd_mul, toAdd_inv, Pi.add_apply, Pi.neg_apply, ← sub_eq_add_neg,
          Pi.smul_apply, smul_eq_mul] at hi
        rw [hi]
        by_cases hii : i = i₀
        · subst hii
          simp only [stdBasis_apply_self, mul_one, ↓reduceIte]
          rcases hε with rfl | rfl <;> rfl
        · simp [hii]
      simp [hcoord]
    have htri : ∑ i : Fin d, (Multiplicative.toAdd v i - Multiplicative.toAdd u i).natAbs ≤
        (∑ i : Fin d, (Multiplicative.toAdd v i - Multiplicative.toAdd w i).natAbs) +
          ∑ i : Fin d, (Multiplicative.toAdd w i - Multiplicative.toAdd u i).natAbs := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun i _ ↦ ?_
      have heq : Multiplicative.toAdd v i - Multiplicative.toAdd u i =
          (Multiplicative.toAdd v i - Multiplicative.toAdd w i) +
            (Multiplicative.toAdd w i - Multiplicative.toAdd u i) := by ring
      rw [heq]; exact Int.natAbs_add_le _ _
    exact htri.trans (by rw [hstep]; exact Nat.add_le_add_right (l1_le_walk_length q) 1)

private lemma dist_rightCayley_single_le {d : ℕ} (i : Fin d) (c : ℤ) :
    (SimpleGraph.rightCayley (stdGenSet d)).dist 1
        (Multiplicative.ofAdd (c • stdBasis d i)) ≤ c.natAbs := by
  have hconn := SimpleGraph.connected_rightCayley (isSymmetricGeneratingSet_stdGenSet d)
  suffices h : ∀ (n : ℕ) (ε : ℤ), (ε = 1 ∨ ε = -1) →
      (SimpleGraph.rightCayley (stdGenSet d)).dist 1
        (Multiplicative.ofAdd (((n : ℤ) * ε) • stdBasis d i)) ≤ n by
    by_cases hc : 0 ≤ c
    · have h0 := h c.natAbs 1 (Or.inl rfl)
      rwa [mul_one, Int.natAbs_of_nonneg hc] at h0
    · have h0 := h c.natAbs (-1) (Or.inr rfl)
      have hce : (c.natAbs : ℤ) * (-1) = c := by omega
      rwa [hce] at h0
  intro n ε hε
  induction n with
  | zero => simp
  | succ n ih =>
    let s : Zd d := Multiplicative.ofAdd (ε • stdBasis d i)
    let y : Zd d := Multiplicative.ofAdd (((n : ℤ) * ε) • stdBasis d i)
    have hsy : Multiplicative.ofAdd ((((n + 1 : ℕ) : ℤ) * ε) • stdBasis d i) = s * y := by
      apply Multiplicative.toAdd.injective; ext j
      simp only [s, y, toAdd_mul, toAdd_ofAdd, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
        Nat.cast_add, Nat.cast_one]; ring
    have hadj : (SimpleGraph.rightCayley (stdGenSet d)).Adj 1 s := by
      rw [SimpleGraph.rightCayley_adj_of_symm (stdGenSet_symm d), inv_one, mul_one]
      refine ⟨fun h1 ↦ ?_, mem_stdGenSet_iff.mpr ⟨i, ε, hε, rfl⟩⟩
      have hi := congrArg (fun z : Zd d ↦ Multiplicative.toAdd z i) h1
      simp only [toAdd_one, Pi.zero_apply, s, toAdd_ofAdd, Pi.smul_apply, stdBasis_apply_self,
        smul_eq_mul, mul_one] at hi
      rcases hε with rfl | rfl <;> omega
    have hstep : (SimpleGraph.rightCayley (stdGenSet d)).dist y (s * y) = 1 := by
      simpa using (SimpleGraph.dist_rightCayley_mul_right (stdGenSet d) y 1 s).trans
        (SimpleGraph.dist_eq_one_iff_adj.mpr hadj)
    rw [hsy]
    calc (SimpleGraph.rightCayley (stdGenSet d)).dist 1 (s * y)
        ≤ (SimpleGraph.rightCayley (stdGenSet d)).dist 1 y +
            (SimpleGraph.rightCayley (stdGenSet d)).dist y (s * y) := hconn.dist_triangle
      _ ≤ n + 1 := by rw [hstep]; exact Nat.add_le_add_right ih 1

/-- Shortest-path distance in `SimpleGraph.rightCayley (stdGenSet d)` equals the $\ell^1$ metric
$\sum_{i=1}^d |v_i - u_i|$. -/
theorem dist_rightCayley_zd {d : ℕ} (u v : Zd d) :
    (SimpleGraph.rightCayley (stdGenSet d)).dist u v =
      ∑ i : Fin d, (Multiplicative.toAdd v i - Multiplicative.toAdd u i).natAbs := by
  have hconn := SimpleGraph.connected_rightCayley (isSymmetricGeneratingSet_stdGenSet d)
  apply le_antisymm
  · have hshift : (SimpleGraph.rightCayley (stdGenSet d)).dist u v =
        (SimpleGraph.rightCayley (stdGenSet d)).dist 1 (v * u⁻¹) := by
      simpa using (SimpleGraph.dist_rightCayley_mul_right (stdGenSet d) u⁻¹ u v).symm
    rw [hshift]
    let x : Fin d → ℤ := fun i ↦ Multiplicative.toAdd v i - Multiplicative.toAdd u i
    have hvu : v * u⁻¹ = ∏ i : Fin d, Multiplicative.ofAdd (x i • stdBasis d i) := by
      apply Multiplicative.toAdd.injective
      rw [toAdd_prod]; ext j
      rw [Finset.sum_apply, Finset.sum_eq_single j]
      · simp [x, toAdd_mul, toAdd_inv, sub_eq_add_neg, stdBasis_apply_self]
      · intro i _ hij; simp [stdBasis_apply_of_ne hij.symm]
      · intro hj; exact absurd (Finset.mem_univ j) hj
    rw [hvu]
    suffices hprod : ∀ s : Finset (Fin d),
        (SimpleGraph.rightCayley (stdGenSet d)).dist 1
          (∏ i ∈ s, Multiplicative.ofAdd (x i • stdBasis d i)) ≤
          ∑ i ∈ s, (x i).natAbs from hprod Finset.univ
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | @insert i s hi ih =>
      rw [Finset.prod_insert hi, Finset.sum_insert hi]
      let a := Multiplicative.ofAdd (x i • stdBasis d i)
      let b := ∏ j ∈ s, Multiplicative.ofAdd (x j • stdBasis d j)
      have hba : (SimpleGraph.rightCayley (stdGenSet d)).dist b (a * b) =
          (SimpleGraph.rightCayley (stdGenSet d)).dist 1 a := by
        simpa using SimpleGraph.dist_rightCayley_mul_right (stdGenSet d) b 1 a
      calc (SimpleGraph.rightCayley (stdGenSet d)).dist 1 (a * b)
          ≤ (SimpleGraph.rightCayley (stdGenSet d)).dist 1 b +
              (SimpleGraph.rightCayley (stdGenSet d)).dist b (a * b) := hconn.dist_triangle
        _ = (SimpleGraph.rightCayley (stdGenSet d)).dist 1 b +
              (SimpleGraph.rightCayley (stdGenSet d)).dist 1 a := by rw [hba]
        _ ≤ (∑ j ∈ s, (x j).natAbs) + (x i).natAbs :=
              Nat.add_le_add ih (dist_rightCayley_single_le i (x i))
        _ = (x i).natAbs + ∑ j ∈ s, (x j).natAbs := Nat.add_comm _ _
  · obtain ⟨p, hp⟩ := hconn.exists_walk_length_eq_dist u v
    exact hp ▸ l1_le_walk_length p

/-- Orbit map $g \mapsto g \cdot \alpha$ as a graph homomorphism from `SimpleGraph.rightCayley S`
into `MulAction.freePartSchreierGraph Γ S X`. -/
def freePartOrbitHom {Γ X : Type*} [Group Γ] [MulAction Γ X] (S : Set Γ)
    (α : MulAction.freePart Γ X) :
    SimpleGraph.rightCayley S →g MulAction.freePartSchreierGraph Γ S X where
  toFun g := ⟨g • α.1, MulAction.freePart_smul_mem g α.2⟩
  map_rel' {g₁ g₂} hadj := by
    obtain ⟨hne, s, hs, rfl | rfl⟩ := SimpleGraph.rightCayley_adj.mp hadj
    · refine MulAction.freePartSchreierGraph_adj.mpr ⟨?_, s, hs, Or.inl (mul_smul s g₁ α.1).symm⟩
      intro heq
      have hfix : (s * g₁) • α.1 = g₁ • α.1 := (congrArg Subtype.val heq).symm
      exact hne (by
        have hs1 : s = 1 := by
          by_contra hs_ne; exact MulAction.freePart_smul_mem g₁ α.2 s hs_ne (by rwa [← mul_smul])
        simp [hs1])
    · refine MulAction.freePartSchreierGraph_adj.mpr ⟨?_, s, hs, Or.inr (mul_smul s g₂ α.1).symm⟩
      intro heq
      have hfix : (s * g₂) • α.1 = g₂ • α.1 := congrArg Subtype.val heq
      exact hne (by
        have hs1 : s = 1 := by
          by_contra hs_ne; exact MulAction.freePart_smul_mem g₂ α.2 s hs_ne (by rwa [← mul_smul])
        simp [hs1])

/-- Along any free orbit `α`, if `g₁ ≠ g₂` map to non-adjacent vertices in the `R`-power graph of
`MulAction.freePartSchreierGraph Γ S X`, then their distance in `SimpleGraph.rightCayley S` is
strictly greater than `R`. -/
theorem dist_gt_of_not_powerGraph_adj_freePart {Γ X : Type*} [Group Γ] [MulAction Γ X]
    {S : Set Γ} (hS : Group.IsSymmetricGeneratingSet S) (R : ℕ)
    (α : MulAction.freePart Γ X) {g₁ g₂ : Γ} (hne : g₁ ≠ g₂)
    (hnadj : ¬ ((MulAction.freePartSchreierGraph Γ S X).powerGraph R).Adj
      (freePartOrbitHom S α g₁) (freePartOrbitHom S α g₂)) :
    R < (SimpleGraph.rightCayley S).dist g₁ g₂ := by
  have horb_ne : freePartOrbitHom S α g₁ ≠ freePartOrbitHom S α g₂ := fun heq ↦ by
    have hsub : g₁ • α.1 = g₂ • α.1 := congrArg Subtype.val heq
    have hfix : (g₁⁻¹ * g₂) • α.1 = α.1 := by rw [mul_smul, ← hsub, inv_smul_smul]
    exact hne (inv_mul_eq_one.mp (by by_contra hne1; exact α.2 (g₁⁻¹ * g₂) hne1 hfix))
  rcases not_and_or.mp (hnadj ∘ SimpleGraph.powerGraph_adj.mpr) with hfalse | hedist
  · exact absurd horb_ne hfalse
  · rw [not_le] at hedist
    have hle := (freePartOrbitHom S α).edist_le g₁ g₂
    have hcoe := ((SimpleGraph.connected_rightCayley hS) g₁ g₂).coe_dist_eq_edist
    have hlt : (R : ℕ∞) < ((SimpleGraph.rightCayley S).dist g₁ g₂ : ℕ∞) := by
      rw [hcoe]; exact hedist.trans_le hle
    exact_mod_cast hlt

/-- Every element `x ∈ cubeAt d k g` has distance at most `d * (k / 2)` from the center `g` in
`SimpleGraph.rightCayley (stdGenSet d)`. -/
theorem dist_le_of_mem_cubeAt {d k : ℕ} {g x : Zd d} (hx : x ∈ cubeAt d k g) :
    (SimpleGraph.rightCayley (stdGenSet d)).dist x g ≤ d * (k / 2) := by
  rw [dist_rightCayley_zd]
  have hmem := mem_stdCube_iff.mp (mem_cubeAt_iff.mp hx)
  calc ∑ i : Fin d, (Multiplicative.toAdd g i - Multiplicative.toAdd x i).natAbs
      ≤ ∑ _i : Fin d, (k / 2) := Finset.sum_le_sum fun i _ ↦ by
        have hi := abs_le.mp (hmem i)
        simp only [toAdd_mul, toAdd_inv, Pi.add_apply, Pi.neg_apply] at hi; omega
    _ = d * (k / 2) := by simp

/-- Any two points `x, y ∈ cubeAt d k g` have distance at most `d * k` in
`SimpleGraph.rightCayley (stdGenSet d)`. -/
theorem dist_le_mul_of_mem_cubeAt {d k : ℕ} {g x y : Zd d}
    (hx : x ∈ cubeAt d k g) (hy : y ∈ cubeAt d k g) :
    (SimpleGraph.rightCayley (stdGenSet d)).dist x y ≤ d * k := by
  have hconn := SimpleGraph.connected_rightCayley (isSymmetricGeneratingSet_stdGenSet d)
  have hx' := dist_le_of_mem_cubeAt hx
  have hy' : (SimpleGraph.rightCayley (stdGenSet d)).dist g y ≤ d * (k / 2) := by
    rw [SimpleGraph.dist_comm]; exact dist_le_of_mem_cubeAt hy
  calc (SimpleGraph.rightCayley (stdGenSet d)).dist x y
      ≤ d * (k / 2) + d * (k / 2) := hconn.dist_triangle.trans (Nat.add_le_add hx' hy')
    _ = d * (2 * (k / 2)) := by ring
    _ ≤ d * k := Nat.mul_le_mul_left d (Nat.mul_div_le k 2)

/-- Points in cubes `cubeAt d k g₁` and `cubeAt d k g₂` whose centers satisfy
`4 * d * k < (SimpleGraph.rightCayley (stdGenSet d)).dist g₁ g₂` have Cayley distance strictly
greater than `3 * d * k`. -/
theorem dist_gt_of_mem_cubeAt {d k : ℕ} {g₁ g₂ x₁ x₂ : Zd d}
    (hdist : 4 * d * k < (SimpleGraph.rightCayley (stdGenSet d)).dist g₁ g₂)
    (hx₁ : x₁ ∈ cubeAt d k g₁) (hx₂ : x₂ ∈ cubeAt d k g₂) :
    3 * d * k < (SimpleGraph.rightCayley (stdGenSet d)).dist x₁ x₂ := by
  have hconn := SimpleGraph.connected_rightCayley (isSymmetricGeneratingSet_stdGenSet d)
  have h1 : (SimpleGraph.rightCayley (stdGenSet d)).dist g₁ x₁ ≤ d * (k / 2) := by
    rw [SimpleGraph.dist_comm]; exact dist_le_of_mem_cubeAt hx₁
  have h2 : (SimpleGraph.rightCayley (stdGenSet d)).dist x₂ g₂ ≤ d * (k / 2) :=
    dist_le_of_mem_cubeAt hx₂
  have htri : (SimpleGraph.rightCayley (stdGenSet d)).dist g₁ g₂ ≤
      (SimpleGraph.rightCayley (stdGenSet d)).dist g₁ x₁ +
        (SimpleGraph.rightCayley (stdGenSet d)).dist x₁ x₂ +
        (SimpleGraph.rightCayley (stdGenSet d)).dist x₂ g₂ :=
    hconn.dist_triangle.trans (Nat.add_le_add_right hconn.dist_triangle _)
  have hk2 : d * (k / 2) + d * (k / 2) ≤ d * k := by
    calc d * (k / 2) + d * (k / 2) = d * (2 * (k / 2)) := by ring
      _ ≤ d * k := Nat.mul_le_mul_left d (Nat.mul_div_le k 2)
  have h4 : 4 * d * k = 3 * d * k + d * k := by ring
  omega

/-- Cubes `cubeAt d k g₁` and `cubeAt d k g₂` whose centers have distance strictly greater than
`4 * d * k` in `SimpleGraph.rightCayley (stdGenSet d)` are disjoint. -/
theorem disjoint_cubeAt_of_dist_gt {d k : ℕ} {g₁ g₂ : Zd d}
    (hdist : 4 * d * k < (SimpleGraph.rightCayley (stdGenSet d)).dist g₁ g₂) :
    Disjoint (cubeAt d k g₁) (cubeAt d k g₂) :=
  Finset.disjoint_left.mpr fun _ hx₁ hx₂ ↦ by
    have hlt := dist_gt_of_mem_cubeAt hdist hx₁ hx₂; simp at hlt

/-- For `1 ≤ d`, `2 ≤ k`, and a `(4 * d * k)`-separated set of centers `C`, if a color `c₀` occurs
in `β` only inside cubes centered in `C` and is constant on `cubeBoundary d k g` for every `g ∈ C`,
then `β (u * g') = c₀` for all `u ∈ stdCubeBoundary d k` if and only if `g' ∈ C`. -/
theorem mem_centers_iff_forall_stdCubeBoundary {d k : ℕ} {K : Type*}
    (hd : 1 ≤ d) (hk : 2 ≤ k) {C : Set (Zd d)}
    (hsep : ∀ g₁ ∈ C, ∀ g₂ ∈ C, g₁ ≠ g₂ →
      4 * d * k < (SimpleGraph.rightCayley (stdGenSet d)).dist g₁ g₂)
    (c₀ : K) (β : ShiftSpace (Zd d) K)
    (honly : ∀ x : Zd d, β x = c₀ → ∃ g ∈ C, x ∈ cubeAt d k g)
    (hbdy : ∀ g ∈ C, ∀ x ∈ cubeBoundary d k g, β x = c₀) (g' : Zd d) :
    (∀ u ∈ stdCubeBoundary d k, β (u * g') = c₀) ↔ g' ∈ C := by
  constructor
  · intro hall
    let r : ℤ := ((k / 2 : ℕ) : ℤ)
    have hr : 1 ≤ r := by dsimp [r]; omega
    let uAxis : ℤ → Fin d → Zd d := fun s i ↦ Multiplicative.ofAdd (s • stdBasis d i)
    have hu_bdy : ∀ (s : ℤ), |s| = r → ∀ i : Fin d, uAxis s i ∈ stdCubeBoundary d k := by
      intro s hs i
      rw [mem_stdCubeBoundary_iff]
      refine ⟨fun j ↦ ?_, i, ?_⟩
      · by_cases hji : j = i
        · subst hji
          simp only [uAxis, toAdd_ofAdd, Pi.smul_apply, smul_eq_mul, stdBasis_apply_self, mul_one]
          exact hs.le
        · simp only [uAxis, toAdd_ofAdd, Pi.smul_apply, smul_eq_mul, stdBasis_apply_of_ne hji,
            mul_zero, abs_zero]
          exact Nat.cast_nonneg _
      · simp only [uAxis, toAdd_ofAdd, Pi.smul_apply, smul_eq_mul, stdBasis_apply_self, mul_one]
        exact hs
    have huPos : ∀ i : Fin d, uAxis r i ∈ stdCubeBoundary d k :=
      hu_bdy r (abs_of_nonneg (by omega))
    have huNeg : ∀ i : Fin d, uAxis (-r) i ∈ stdCubeBoundary d k :=
      hu_bdy (-r) (by rw [abs_neg, abs_of_nonneg (by omega)])
    let i₀ : Fin d := ⟨0, hd⟩
    obtain ⟨g₁, hg₁C, hg₁_mem⟩ := honly (uAxis r i₀ * g') (hall _ (huPos i₀))
    have hsame : ∀ z ∈ cubeAt d k g', ∀ g₂ ∈ C, z ∈ cubeAt d k g₂ → g₂ = g₁ := by
      intro z hz g₂ hg₂C hz₂
      by_contra hne
      have hgt := dist_gt_of_mem_cubeAt (hsep g₂ hg₂C g₁ hg₁C hne) hz₂ hg₁_mem
      have hz₀ : uAxis r i₀ * g' ∈ cubeAt d k g' :=
        cubeBoundary_subset_cubeAt d k g' (mul_mem_cubeBoundary_iff.mpr (huPos i₀))
      have hle := dist_le_mul_of_mem_cubeAt hz hz₀
      have h3 : d * k ≤ 3 * d * k := Nat.mul_le_mul_right k (by omega)
      omega
    have heq : g' = g₁ := by
      apply Multiplicative.toAdd.injective; ext i
      obtain ⟨gPos, hgPosC, hgPos⟩ := honly (uAxis r i * g') (hall _ (huPos i))
      obtain ⟨gNeg, hgNegC, hgNeg⟩ := honly (uAxis (-r) i * g') (hall _ (huNeg i))
      have hmPos : uAxis r i * g' ∈ cubeAt d k g' :=
        cubeBoundary_subset_cubeAt d k g' (mul_mem_cubeBoundary_iff.mpr (huPos i))
      have hmNeg : uAxis (-r) i * g' ∈ cubeAt d k g' :=
        cubeBoundary_subset_cubeAt d k g' (mul_mem_cubeBoundary_iff.mpr (huNeg i))
      have hpos1 : uAxis r i * g' ∈ cubeAt d k g₁ := hsame _ hmPos gPos hgPosC hgPos ▸ hgPos
      have hneg1 : uAxis (-r) i * g' ∈ cubeAt d k g₁ := hsame _ hmNeg gNeg hgNegC hgNeg ▸ hgNeg
      have hi1 := (mem_cubeAt_iff_Icc.mp hpos1) i
      have hi2 := (mem_cubeAt_iff_Icc.mp hneg1) i
      simp only [uAxis, toAdd_mul, toAdd_ofAdd, Pi.add_apply, Pi.smul_apply,
        stdBasis_apply_self, smul_eq_mul, mul_one] at hi1 hi2
      dsimp only [r] at hi1 hi2; omega
    exact heq ▸ hg₁C
  · intro hg' u hu
    exact hbdy g' hg' (u * g') (mul_mem_cubeBoundary_iff.mpr hu)

/-- Specialization of `mem_centers_iff_forall_stdCubeBoundary` to the marker color `Fin.last n`
when `Fin.last n` occurs in `β` only on boundaries and cores of cubes centered in `C`. -/
theorem mem_centers_iff_forall_stdCubeBoundary_of_boundary_core {d k n : ℕ}
    (hd : 1 ≤ d) (hk : 2 ≤ k) {C : Set (Zd d)}
    (hsep : ∀ g₁ ∈ C, ∀ g₂ ∈ C, g₁ ≠ g₂ →
      4 * d * k < (SimpleGraph.rightCayley (stdGenSet d)).dist g₁ g₂)
    (β : ShiftSpace (Zd d) (Fin (n + 1)))
    (honly : ∀ x : Zd d, β x = Fin.last n →
      ∃ g ∈ C, x ∈ cubeBoundary d k g ∪ cubeCore d k g)
    (hbdy : ∀ g ∈ C, ∀ x ∈ cubeBoundary d k g, β x = Fin.last n) (g' : Zd d) :
    (∀ u ∈ stdCubeBoundary d k, β (u * g') = Fin.last n) ↔ g' ∈ C := by
  refine mem_centers_iff_forall_stdCubeBoundary hd hk hsep (Fin.last n) β (fun x hx ↦ ?_) hbdy g'
  obtain ⟨g, hgC, hxg⟩ := honly x hx
  exact ⟨g, hgC, (Finset.mem_union.mp hxg).elim (fun h ↦ cubeBoundary_subset_cubeAt d k g h)
    (fun h ↦ cubeCore_subset_cubeAt d k g h)⟩

end ZdMetricAndSeparation

end Papers.arxiv_2609_15003
