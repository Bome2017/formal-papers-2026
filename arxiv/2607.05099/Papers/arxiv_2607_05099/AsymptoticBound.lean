module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hong-Jun Ge and Zixiang Xu,
   "The sharp asymptotic density of zero-sum-free spherical sets", arXiv:2607.05099 (v2),
   https://arxiv.org/abs/2607.05099v2. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md. -/

public import PaperLib.Combinatorics.Digraph.DirectedMantel
public import PaperLib.Geometry.Sphere.RotationAveraging
public import Papers.arxiv_2607_05099.RootConfigA

/-!
# Asymptotic Zero-Sum-Free Spherical Density Bound and $1 / 2 + O(1 / d)$ Convergence

Formalizes the Brown–Harary rotation-digraph upper bound, the sharp asymptotic density
$1 / 2 + O(1 / d)$ as $d \to \infty$, and concrete low-dimensional evaluations for Hong-Jun Ge and
Zixiang Xu, *The sharp asymptotic density of zero-sum-free spherical sets* (`arXiv:2607.05099v2`):

1. **Brown–Harary directed Mantel bound on `Fin n`**:
   concrete `Fin n` specializations of the Brown–Harary bound $e(D) \le \lfloor n^2 / 2 \rfloor$
   for loopless directed-triangle-free digraphs.
2. **Rotation digraph $D_R$ and zero-sum-free subset bound on $\mathcal{V}_{d+1}$**:
   `rotationArcDigraph A R` (together with the matrix $\mathrm{SO}(d)$ variant
   `matrixRotationArcDigraph A M`), directed-triangle-freeness of $D_R$ when $A$ is
   zero-sum-free, the arc-count / configuration-hit identity
   `e(D_R) = |{v ∈ sphereRootConfigA d | R(v) ∈ A}|`, its Haar expectation
   $\mathbb{E}_R[e(D_R)] = d(d + 1)\sigma_{d-1}(A)$, and the finite zero-sum-free subset bound
   $|S| \le \lfloor (d + 1)^2 / 2 \rfloor$ for $S \subseteq \mathcal{V}_{d+1}$.
3. **Asymptotic upper bound and $O(1 / d)$ convergence to $1 / 2$**:
   $\sigma_{d-1}(A) \le \lfloor (d + 1)^2 / 2 \rfloor / (d(d + 1))$ for every $d \ge 2$ and every
   measurable zero-sum-free $A \subseteq \mathbb{S}^{d-1}$, the induced bound on $m_d$ with
   low-dimensional specializations ($m_2 \le 2 / 3$, $m_3 \le 2 / 3$, $m_4 \le 3 / 5$,
   $m_5 \le 3 / 5$), the quantitative sandwich $1 / 2 \le m_d \le 1 / 2 + 1 / (2d)$, the
   $O(1 / d)$ rate, $\lim_{d \to \infty} m_d = 1 / 2$, and a joint intended-domain witness on
   $\mathbb{S}^2 \subseteq \mathbb{R}^3$.

## Main declarations

* `Papers.arxiv_2607_05099.arcCount_fin_le_sq_div_two_of_isDirectedTriangleFree`,
  `Papers.arxiv_2607_05099.arcCount_fin_le_floor_sq_div_two_of_isDirectedTriangleFree`,
  `Papers.arxiv_2607_05099.arcCount_fin_real_le_floor_sq_div_two_of_isDirectedTriangleFree`:
  `Fin n` specializations of the Brown–Harary directed Mantel bound.
* `Papers.arxiv_2607_05099.rotationArcDigraph`,
  `Papers.arxiv_2607_05099.matrixRotationArcDigraph`,
  `Papers.arxiv_2607_05099.isLoopless_rotationArcDigraph`,
  `Papers.arxiv_2607_05099.isDirectedTriangleFree_rotationArcDigraph`,
  `Papers.arxiv_2607_05099.arcCount_rotationArcDigraph_le_of_isZeroSumFreeSphere`,
  `Papers.arxiv_2607_05099.arcCount_rotationArcDigraph_le_floor_of_isZeroSumFreeSphere`,
  `Papers.arxiv_2607_05099.arcCount_rotationArcDigraph`,
  `Papers.arxiv_2607_05099.integral_specialOrthogonalHaarMeasure_arcCount_rotationArcDigraph`,
  `Papers.arxiv_2607_05099.ncard_le_of_subset_sphereRootConfigA_of_isZeroSumFreeSphere`:
  the rotation digraph $D_R$, directed-triangle-freeness, configuration-hit arc count, Haar
  expectation, and finite zero-sum-free bound on $\mathcal{V}_{d+1}$.
* `Papers.arxiv_2607_05099.uniformSphereMeasure_real_le_of_isZeroSumFreeSphere`,
  `Papers.arxiv_2607_05099.uniformSphereMeasure_real_le_floor_of_isZeroSumFreeSphere`,
  `Papers.arxiv_2607_05099.uniformSphereMeasure_le_ofReal_floor_of_isZeroSumFreeSphere`,
  `Papers.arxiv_2607_05099.uniformSphereMeasure_le_of_isZeroSumFreeSphere`,
  `Papers.arxiv_2607_05099.maxZeroSumFreeSphereDensity_le`,
  `Papers.arxiv_2607_05099.maxZeroSumFreeSphereDensity_le_natDiv`,
  `Papers.arxiv_2607_05099.maxZeroSumFreeSphereDensity_two_le`,
  `Papers.arxiv_2607_05099.maxZeroSumFreeSphereDensity_three_le`,
  `Papers.arxiv_2607_05099.maxZeroSumFreeSphereDensity_four_le`,
  `Papers.arxiv_2607_05099.maxZeroSumFreeSphereDensity_five_le`,
  `Papers.arxiv_2607_05099.maxZeroSumFreeSphereDensity_le_one_half_add`,
  `Papers.arxiv_2607_05099.maxZeroSumFreeSphereDensity_sandwich`,
  `Papers.arxiv_2607_05099.isBigO_floor_sq_div_two_sub_one_half`,
  `Papers.arxiv_2607_05099.isBigO_maxZeroSumFreeSphereDensity_sub_one_half`,
  `Papers.arxiv_2607_05099.tendsto_maxZeroSumFreeSphereDensity`,
  `Papers.arxiv_2607_05099.openHemisphere_finThree_zeroSumFree_witness`:
  main upper bound on $\sigma_{d-1}(A)$ and $m_d$ for $d \ge 2$, asymptotic rate $O(1/d)$,
  $\lim_{d \to \infty} m_d = 1 / 2$, and intended-domain non-vacuity witness on $\mathbb{S}^2$.

## Source correspondence

* `v2v2.tex` (`arXiv:2607.05099v2`):
  - Abstract and Section 1 (`\label{thm:main}`, asymptotic limit $\lim_{d \to \infty} m_d = 1 / 2$,
    rate $1 / 2 + O(1 / d)$, and $d \in \{2, 3, 4, 5\}$ bounds):
    `uniformSphereMeasure_real_le_of_isZeroSumFreeSphere`,
    `uniformSphereMeasure_real_le_floor_of_isZeroSumFreeSphere`,
    `uniformSphereMeasure_le_of_isZeroSumFreeSphere`,
    `uniformSphereMeasure_le_ofReal_floor_of_isZeroSumFreeSphere`,
    `maxZeroSumFreeSphereDensity_le`, `maxZeroSumFreeSphereDensity_le_natDiv`,
    `maxZeroSumFreeSphereDensity_two_le`, `maxZeroSumFreeSphereDensity_three_le`,
    `maxZeroSumFreeSphereDensity_four_le`, `maxZeroSumFreeSphereDensity_five_le`,
    `maxZeroSumFreeSphereDensity_le_one_half_add`, `maxZeroSumFreeSphereDensity_sandwich`,
    `isBigO_floor_sq_div_two_sub_one_half`, `isBigO_maxZeroSumFreeSphereDensity_sub_one_half`,
    `tendsto_maxZeroSumFreeSphereDensity`, `openHemisphere_finThree_zeroSumFree_witness`.
  - Section 2 (`\label{lem:directed-mantel}` and `\label{claim:trianglefree}`):
    `arcCount_fin_le_sq_div_two_of_isDirectedTriangleFree`,
    `arcCount_fin_le_floor_sq_div_two_of_isDirectedTriangleFree`,
    `arcCount_fin_real_le_floor_sq_div_two_of_isDirectedTriangleFree`,
    `rotationArcDigraph`, `matrixRotationArcDigraph`, `isLoopless_rotationArcDigraph`,
    `isDirectedTriangleFree_rotationArcDigraph`,
    `arcCount_rotationArcDigraph_le_of_isZeroSumFreeSphere`,
    `arcCount_rotationArcDigraph_le_floor_of_isZeroSumFreeSphere`,
    `arcCount_rotationArcDigraph`,
    `integral_specialOrthogonalHaarMeasure_arcCount_rotationArcDigraph`,
    `ncard_le_of_subset_sphereRootConfigA_of_isZeroSumFreeSphere`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2607_05099

open Filter MeasureTheory Metric Set Topology
open scoped ENNReal InnerProductSpace

private lemma int_floor_natCast_sq_div_two (m : ℕ) :
    ⌊(m : ℝ) ^ 2 / 2⌋ = ((m ^ 2 / 2 : ℕ) : ℤ) := by
  set q : ℕ := m ^ 2 / 2
  refine Int.floor_eq_iff.mpr ⟨?_, ?_⟩
  · have hle : 2 * q ≤ m ^ 2 := Nat.mul_div_le (m ^ 2) 2
    have hleR : (2 : ℝ) * (q : ℝ) ≤ (m : ℝ) ^ 2 := by exact_mod_cast hle
    rw [Int.cast_natCast]
    linarith
  · have hlt : m ^ 2 < 2 * (q + 1) := by omega
    have hltR : (m : ℝ) ^ 2 < (2 : ℝ) * ((q : ℝ) + 1) := by exact_mod_cast hlt
    rw [Int.cast_natCast]
    linarith

private lemma real_floor_natCast_sq_div_two (m : ℕ) :
    (⌊(m : ℝ) ^ 2 / 2⌋ : ℝ) = ((m ^ 2 / 2 : ℕ) : ℝ) := by
  rw [int_floor_natCast_sq_div_two, Int.cast_natCast]

/-! ### 1. Directed Mantel Bound on `Fin n` -/

section DirectedMantelFin

/-- Concrete `Fin n` (`ℕ`-division) specialization of the Brown–Harary directed Mantel theorem:
every loopless directed-triangle-free digraph `D` on `Fin n` has at most `n ^ 2 / 2` arcs. -/
theorem arcCount_fin_le_sq_div_two_of_isDirectedTriangleFree {n : ℕ}
    {D : Digraph (Fin n)} (hloop : D.IsLoopless) (htri : D.IsDirectedTriangleFree) :
    D.arcCount ≤ n ^ 2 / 2 := by
  simpa [Fintype.card_fin] using hloop.arcCount_le_sq_div_two_of_isDirectedTriangleFree htri

/-- Concrete `Fin n` (`ℤ`-floor) specialization of the Brown–Harary directed Mantel theorem:
every loopless directed-triangle-free digraph `D` on `Fin n` satisfies
`(D.arcCount : ℤ) ≤ ⌊(n : ℝ) ^ 2 / 2⌋`. -/
theorem arcCount_fin_le_floor_sq_div_two_of_isDirectedTriangleFree {n : ℕ}
    {D : Digraph (Fin n)} (hloop : D.IsLoopless) (htri : D.IsDirectedTriangleFree) :
    (D.arcCount : ℤ) ≤ ⌊(n : ℝ) ^ 2 / 2⌋ := by
  simpa [Fintype.card_fin] using hloop.arcCount_le_floor_sq_div_two_of_isDirectedTriangleFree htri

/-- Concrete `Fin n` (`ℝ`-floor) specialization of the Brown–Harary directed Mantel theorem:
every loopless directed-triangle-free digraph `D` on `Fin n` satisfies
`(D.arcCount : ℝ) ≤ (⌊(n : ℝ) ^ 2 / 2⌋ : ℝ)`. -/
theorem arcCount_fin_real_le_floor_sq_div_two_of_isDirectedTriangleFree {n : ℕ}
    {D : Digraph (Fin n)} (hloop : D.IsLoopless) (htri : D.IsDirectedTriangleFree) :
    (D.arcCount : ℝ) ≤ (⌊(n : ℝ) ^ 2 / 2⌋ : ℝ) := by
  exact_mod_cast arcCount_fin_le_floor_sq_div_two_of_isDirectedTriangleFree hloop htri

end DirectedMantelFin

/-! ### 2. Rotation Digraph $D_R$ and Zero-Sum-Free Subsets of $\mathcal{V}_{d+1}$ -/

section RotationDigraph

/-- For a spherical set `A ⊆ Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1` and a special
orthogonal transformation `R : Convex.specialOrthogonalSubgroup (EuclideanSpace ℝ (Fin d))`, the
loopless spanning subdigraph $D_R$ on `Fin (d + 1)` with an arc `i → j` (`i ≠ j`) whenever the
rotated normalized $A_d$ root `Convex.toHomeomorphSphere R.1 (sphereRootVecA i j hij)` belongs to
`A`. -/
def rotationArcDigraph {d : ℕ}
    (A : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1))
    (R : Convex.specialOrthogonalSubgroup (EuclideanSpace ℝ (Fin d))) :
    Digraph (Fin (d + 1)) :=
  arcDigraph (fun i j ↦
    ∀ hij : i ≠ j, Convex.toHomeomorphSphere R.1 (sphereRootVecA i j hij) ∈ A)

/-- Definitional unfolding of `rotationArcDigraph`. -/
theorem rotationArcDigraph_def {d : ℕ}
    (A : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1))
    (R : Convex.specialOrthogonalSubgroup (EuclideanSpace ℝ (Fin d))) :
    rotationArcDigraph A R =
      arcDigraph (fun i j ↦
        ∀ hij : i ≠ j, Convex.toHomeomorphSphere R.1 (sphereRootVecA i j hij) ∈ A) := by
  rfl

/-- Adjacency characterization for `rotationArcDigraph`: `i → j` is an arc of $D_R$
if and only if `i ≠ j` and the rotated root vector `R(v_{ij})` lies in `A`. -/
@[simp, grind =]
theorem rotationArcDigraph_adj {d : ℕ}
    (A : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1))
    (R : Convex.specialOrthogonalSubgroup (EuclideanSpace ℝ (Fin d)))
    (i j : Fin (d + 1)) :
    (rotationArcDigraph A R).Adj i j ↔
      ∃ hij : i ≠ j, Convex.toHomeomorphSphere R.1 (sphereRootVecA i j hij) ∈ A := by
  rw [rotationArcDigraph_def, arcDigraph_adj]
  exact ⟨fun ⟨hij, h⟩ ↦ ⟨hij, h hij⟩, fun ⟨hij, h⟩ ↦ ⟨hij, fun _ ↦ h⟩⟩

/-- For distinct vertices `i ≠ j`, `i → j` is an arc of `rotationArcDigraph A R` if
and only if `Convex.toHomeomorphSphere R.1 (sphereRootVecA i j hij) ∈ A`. -/
theorem rotationArcDigraph_adj_of_ne {d : ℕ}
    (A : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1))
    (R : Convex.specialOrthogonalSubgroup (EuclideanSpace ℝ (Fin d)))
    {i j : Fin (d + 1)} (hij : i ≠ j) :
    (rotationArcDigraph A R).Adj i j ↔
      Convex.toHomeomorphSphere R.1 (sphereRootVecA i j hij) ∈ A := by
  simp [hij]

/-- `rotationArcDigraph A R` is loopless for every `A` and `R`. -/
@[simp]
theorem isLoopless_rotationArcDigraph {d : ℕ}
    (A : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1))
    (R : Convex.specialOrthogonalSubgroup (EuclideanSpace ℝ (Fin d))) :
    (rotationArcDigraph A R).IsLoopless := by
  rw [rotationArcDigraph_def]
  exact isLoopless_arcDigraph _

/-- **Directed-triangle-freeness of the rotation digraph**: if `A` is a zero-sum-free subset of the
unit sphere `Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1`, then for every rotation
`R : Convex.specialOrthogonalSubgroup (EuclideanSpace ℝ (Fin d))`, the digraph
`rotationArcDigraph A R` contains no directed triangle. -/
theorem isDirectedTriangleFree_rotationArcDigraph {d : ℕ}
    {A : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1)}
    (hA : IsZeroSumFreeSphere A)
    (R : Convex.specialOrthogonalSubgroup (EuclideanSpace ℝ (Fin d))) :
    (rotationArcDigraph A R).IsDirectedTriangleFree := by
  rw [(isLoopless_rotationArcDigraph A R).isDirectedTriangleFree_iff]
  rintro i j k ⟨h1, h2, h3⟩
  obtain ⟨hij, hijA⟩ := (rotationArcDigraph_adj A R i j).mp h1
  obtain ⟨hjk, hjkA⟩ := (rotationArcDigraph_adj A R j k).mp h2
  obtain ⟨hki, hkiA⟩ := (rotationArcDigraph_adj A R k i).mp h3
  apply (isZeroSumFreeSphere_iff.mp hA) hijA hjkA hkiA
  rw [Convex.toHomeomorphSphere_apply, Convex.toHomeomorphSphere_apply,
    Convex.toHomeomorphSphere_apply, ← map_add, ← map_add,
    sphereRootVecA_add_cyclic hij hjk hki, map_zero]

/-- For every zero-sum-free spherical set `A` and every rotation `R`, the arc count of
`rotationArcDigraph A R` is at most `(d + 1) ^ 2 / 2`. -/
theorem arcCount_rotationArcDigraph_le_of_isZeroSumFreeSphere {d : ℕ}
    {A : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1)}
    (hA : IsZeroSumFreeSphere A)
    (R : Convex.specialOrthogonalSubgroup (EuclideanSpace ℝ (Fin d))) :
    (rotationArcDigraph A R).arcCount ≤ (d + 1) ^ 2 / 2 :=
  arcCount_fin_le_sq_div_two_of_isDirectedTriangleFree
    (isLoopless_rotationArcDigraph A R) (isDirectedTriangleFree_rotationArcDigraph hA R)

/-- `ℤ`-floor form of the Brown–Harary bound on `rotationArcDigraph A R` when `A` is
zero-sum-free: `((rotationArcDigraph A R).arcCount : ℤ) ≤ ⌊((d + 1 : ℝ) ^ 2) / 2⌋`. -/
theorem arcCount_rotationArcDigraph_le_floor_of_isZeroSumFreeSphere {d : ℕ}
    {A : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1)}
    (hA : IsZeroSumFreeSphere A)
    (R : Convex.specialOrthogonalSubgroup (EuclideanSpace ℝ (Fin d))) :
    ((rotationArcDigraph A R).arcCount : ℤ) ≤ ⌊((d + 1 : ℝ) ^ 2) / 2⌋ := by
  simpa [Nat.cast_add, Nat.cast_one] using
    arcCount_fin_le_floor_sq_div_two_of_isDirectedTriangleFree
      (isLoopless_rotationArcDigraph A R) (isDirectedTriangleFree_rotationArcDigraph hA R)

private lemma ncard_offDiag_sphereRootVecA_mem {d : ℕ}
    (A : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1))
    (R : Convex.specialOrthogonalSubgroup (EuclideanSpace ℝ (Fin d))) :
    {p : {p : Fin (d + 1) × Fin (d + 1) // p.1 ≠ p.2} |
        Convex.toHomeomorphSphere R.1 (sphereRootVecA p.1.1 p.1.2 p.2) ∈ A}.ncard =
      {v ∈ sphereRootConfigA d | Convex.toHomeomorphSphere R.1 v ∈ A}.ncard := by
  let T := {p : Fin (d + 1) × Fin (d + 1) // p.1 ≠ p.2}
  let ψ : T → Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 :=
    fun p ↦ sphereRootVecA p.1.1 p.1.2 p.2
  have hψ_inj : Function.Injective ψ := by
    rintro ⟨⟨i, j⟩, hij⟩ ⟨⟨k, l⟩, hkl⟩ h
    obtain ⟨rfl, rfl⟩ := (sphereRootVecA_eq_sphereRootVecA_iff hij hkl).mp h
    rfl
  let U : Set T := {p : T | Convex.toHomeomorphSphere R.1 (ψ p) ∈ A}
  have himg : ψ '' U = {v ∈ sphereRootConfigA d | Convex.toHomeomorphSphere R.1 v ∈ A} := by
    ext v
    constructor
    · rintro ⟨⟨⟨i, j⟩, hij⟩, hpU, rfl⟩
      exact ⟨mem_sphereRootConfigA.mpr ⟨i, j, hij, rfl⟩, hpU⟩
    · rintro ⟨hv_cfg, hvA⟩
      obtain ⟨i, j, hij, rfl⟩ := mem_sphereRootConfigA.mp hv_cfg
      exact ⟨⟨⟨i, j⟩, hij⟩, hvA, rfl⟩
  rw [← himg, Set.ncard_image_of_injective U hψ_inj]

/-- **Arc-count / configuration-hit identity**: for every spherical set `A` and rotation `R`, the
number of directed arcs of `rotationArcDigraph A R` equals the cardinality of
`{v ∈ sphereRootConfigA d | Convex.toHomeomorphSphere R.1 v ∈ A}`. -/
theorem arcCount_rotationArcDigraph {d : ℕ}
    (A : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1))
    (R : Convex.specialOrthogonalSubgroup (EuclideanSpace ℝ (Fin d))) :
    (rotationArcDigraph A R).arcCount =
      {v ∈ sphereRootConfigA d | Convex.toHomeomorphSphere R.1 v ∈ A}.ncard := by
  let T := {p : Fin (d + 1) × Fin (d + 1) // p.1 ≠ p.2}
  let U : Set T :=
    {p : T | Convex.toHomeomorphSphere R.1 (sphereRootVecA p.1.1 p.1.2 p.2) ∈ A}
  have harc : Subtype.val '' U = (rotationArcDigraph A R).arcSet := by
    ext ⟨i, j⟩
    simp only [mem_image, Subtype.exists, Prod.exists, Digraph.mem_arcSet_iff,
      rotationArcDigraph_adj]
    constructor
    · rintro ⟨a, b, hab, hmem, hpair⟩
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj hpair
      exact ⟨hab, hmem⟩
    · rintro ⟨hij, hmem⟩
      exact ⟨i, j, hij, hmem, rfl⟩
  rw [Digraph.arcCount_eq_ncard, ← harc, Set.ncard_image_of_injective U Subtype.val_injective,
    ncard_offDiag_sphereRootVecA_mem]

/-- Haar expectation of `((rotationArcDigraph A R).arcCount : ℝ)` over
`Convex.specialOrthogonalSubgroup (EuclideanSpace ℝ (Fin d))` for `2 ≤ d` and Borel measurable `A`:
$\mathbb{E}_R[e(D_R)] = d(d + 1)\sigma_{d-1}(A)$. -/
theorem integral_specialOrthogonalHaarMeasure_arcCount_rotationArcDigraph {d : ℕ} (hd : 2 ≤ d)
    {A : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1)} (hA_meas : MeasurableSet A) :
    ∫ R : Convex.specialOrthogonalSubgroup (EuclideanSpace ℝ (Fin d)),
        ((rotationArcDigraph A R).arcCount : ℝ)
        ∂Convex.specialOrthogonalHaarMeasure (EuclideanSpace ℝ (Fin d)) =
      ((d : ℝ) * (d + 1)) *
        (TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin d))).real A := by
  let T := {p : Fin (d + 1) × Fin (d + 1) // p.1 ≠ p.2}
  let ψ : T → Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 :=
    fun p ↦ sphereRootVecA p.1.1 p.1.2 p.2
  have hfinrank : 2 ≤ Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) := by
    simpa [finrank_euclideanSpace_fin] using hd
  have hfun :
      (fun R : Convex.specialOrthogonalSubgroup (EuclideanSpace ℝ (Fin d)) ↦
        ((rotationArcDigraph A R).arcCount : ℝ)) =
      fun R ↦ ({p : T | Convex.toHomeomorphSphere R.1 (ψ p) ∈ A}.ncard : ℝ) := by
    ext R
    exact_mod_cast (arcCount_rotationArcDigraph A R).trans
      (ncard_offDiag_sphereRootVecA_mem A R).symm
  have hcardT : Fintype.card T = d * (d + 1) := by
    have hψ_inj : Function.Injective ψ := by
      rintro ⟨⟨i, j⟩, hij⟩ ⟨⟨k, l⟩, hkl⟩ h
      obtain ⟨rfl, rfl⟩ := (sphereRootVecA_eq_sphereRootVecA_iff hij hkl).mp h
      rfl
    have himg : ψ '' Set.univ = sphereRootConfigA d := by
      ext v
      simp [ψ, T, mem_sphereRootConfigA, Subtype.exists, Prod.exists]
    calc Fintype.card T
        = (Set.univ : Set T).ncard := by rw [Set.ncard_univ, Nat.card_eq_fintype_card]
      _ = (ψ '' Set.univ).ncard := (Set.ncard_image_of_injective Set.univ hψ_inj).symm
      _ = d * (d + 1) := by rw [himg, ncard_sphereRootConfigA]
  rw [hfun, Convex.integral_specialOrthogonalHaarMeasure_ncard_toHomeomorphSphere_mem hfinrank ψ
    hA_meas, hcardT]
  push_cast
  rfl

/-- Matrix $\mathrm{SO}(d)$ variant of `rotationArcDigraph`, sending a rotation
matrix `M : Matrix.specialOrthogonalGroup (Fin d) ℝ` to the rotation digraph along
`EuclideanSpace.specialOrthogonalMulEquiv d M`. -/
noncomputable def matrixRotationArcDigraph {d : ℕ}
    (A : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1))
    (M : Matrix.specialOrthogonalGroup (Fin d) ℝ) :
    Digraph (Fin (d + 1)) :=
  rotationArcDigraph A (EuclideanSpace.specialOrthogonalMulEquiv d M)

/-- Definitional unfolding of `matrixRotationArcDigraph`. -/
theorem matrixRotationArcDigraph_def {d : ℕ}
    (A : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1))
    (M : Matrix.specialOrthogonalGroup (Fin d) ℝ) :
    matrixRotationArcDigraph A M =
      rotationArcDigraph A (EuclideanSpace.specialOrthogonalMulEquiv d M) := by
  rfl

/-- Adjacency characterization for `matrixRotationArcDigraph`. -/
@[simp, grind =]
theorem matrixRotationArcDigraph_adj {d : ℕ}
    (A : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1))
    (M : Matrix.specialOrthogonalGroup (Fin d) ℝ) (i j : Fin (d + 1)) :
    (matrixRotationArcDigraph A M).Adj i j ↔
      ∃ hij : i ≠ j,
        Convex.toHomeomorphSphere (EuclideanSpace.specialOrthogonalMulEquiv d M).1
          (sphereRootVecA i j hij) ∈ A := by
  rw [matrixRotationArcDigraph_def, rotationArcDigraph_adj]

/-- `matrixRotationArcDigraph A M` is loopless for every `A` and `M`. -/
@[simp]
theorem isLoopless_matrixRotationArcDigraph {d : ℕ}
    (A : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1))
    (M : Matrix.specialOrthogonalGroup (Fin d) ℝ) :
    (matrixRotationArcDigraph A M).IsLoopless := by
  rw [matrixRotationArcDigraph_def]
  exact isLoopless_rotationArcDigraph A (EuclideanSpace.specialOrthogonalMulEquiv d M)

/-- If `A` is zero-sum-free on the unit sphere, then `matrixRotationArcDigraph A M`
is directed-triangle-free for every `M : Matrix.specialOrthogonalGroup (Fin d) ℝ`. -/
theorem isDirectedTriangleFree_matrixRotationArcDigraph {d : ℕ}
    {A : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1)}
    (hA : IsZeroSumFreeSphere A) (M : Matrix.specialOrthogonalGroup (Fin d) ℝ) :
    (matrixRotationArcDigraph A M).IsDirectedTriangleFree := by
  rw [matrixRotationArcDigraph_def]
  exact isDirectedTriangleFree_rotationArcDigraph hA (EuclideanSpace.specialOrthogonalMulEquiv d M)

/-- Arc-count / configuration-hit identity for `matrixRotationArcDigraph A M`. -/
theorem arcCount_matrixRotationArcDigraph {d : ℕ}
    (A : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1))
    (M : Matrix.specialOrthogonalGroup (Fin d) ℝ) :
    (matrixRotationArcDigraph A M).arcCount =
      {v ∈ sphereRootConfigA d |
        Convex.toHomeomorphSphere
          (EuclideanSpace.specialOrthogonalMulEquiv d M).1 v ∈ A}.ncard := by
  rw [matrixRotationArcDigraph_def]
  exact arcCount_rotationArcDigraph A (EuclideanSpace.specialOrthogonalMulEquiv d M)

/-- Brown–Harary arc-count upper bound for `matrixRotationArcDigraph A M` when `A`
is zero-sum-free. -/
theorem arcCount_matrixRotationArcDigraph_le_of_isZeroSumFreeSphere {d : ℕ}
    {A : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1)}
    (hA : IsZeroSumFreeSphere A) (M : Matrix.specialOrthogonalGroup (Fin d) ℝ) :
    (matrixRotationArcDigraph A M).arcCount ≤ (d + 1) ^ 2 / 2 := by
  rw [matrixRotationArcDigraph_def]
  exact arcCount_rotationArcDigraph_le_of_isZeroSumFreeSphere hA
    (EuclideanSpace.specialOrthogonalMulEquiv d M)

/-- **Finite zero-sum-free subset bound on $\mathcal{V}_{d+1}$**: every zero-sum-free subset
`S ⊆ sphereRootConfigA d` has cardinality at most `(d + 1) ^ 2 / 2`. -/
theorem ncard_le_of_subset_sphereRootConfigA_of_isZeroSumFreeSphere {d : ℕ}
    {S : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1)}
    (hS_sub : S ⊆ sphereRootConfigA d) (hS_zsf : IsZeroSumFreeSphere S) :
    S.ncard ≤ (d + 1) ^ 2 / 2 := by
  have hset :
      {v ∈ sphereRootConfigA d |
        Convex.toHomeomorphSphere
          (1 : Convex.specialOrthogonalSubgroup (EuclideanSpace ℝ (Fin d))).1 v ∈ S} = S := by
    ext v
    simp only [mem_ofPred_eq, Subgroup.coe_one, Convex.toHomeomorphSphere_one,
      Homeomorph.refl_apply]
    exact ⟨fun h ↦ h.2, fun hv ↦ ⟨hS_sub hv, hv⟩⟩
  rw [← hset, ← arcCount_rotationArcDigraph]
  exact arcCount_rotationArcDigraph_le_of_isZeroSumFreeSphere hS_zsf 1

/-- `ℤ`-floor form of the finite zero-sum-free subset bound on `sphereRootConfigA d`:
every zero-sum-free subset `S ⊆ sphereRootConfigA d` satisfies
`(S.ncard : ℤ) ≤ ⌊((d + 1 : ℝ) ^ 2) / 2⌋`. -/
theorem ncard_le_floor_of_subset_sphereRootConfigA_of_isZeroSumFreeSphere {d : ℕ}
    {S : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1)}
    (hS_sub : S ⊆ sphereRootConfigA d) (hS_zsf : IsZeroSumFreeSphere S) :
    (S.ncard : ℤ) ≤ ⌊((d + 1 : ℝ) ^ 2) / 2⌋ := by
  have hfloor : ⌊((d + 1 : ℝ) ^ 2) / 2⌋ = (((d + 1) ^ 2 / 2 : ℕ) : ℤ) := by
    simpa [Nat.cast_add, Nat.cast_one] using int_floor_natCast_sq_div_two (d + 1)
  rw [hfloor]
  exact_mod_cast ncard_le_of_subset_sphereRootConfigA_of_isZeroSumFreeSphere hS_sub hS_zsf

end RotationDigraph

/-! ### 3. Main Upper Bound on $\sigma_{d-1}(A)$ and $m_d$ -/

section MainBound

/-- **Main zero-sum-free spherical density bound (`ℕ`-division form)**: for every integer `d ≥ 2`
and every Borel measurable zero-sum-free set `A ⊆ Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1`,
`(uniformSphereMeasure (EuclideanSpace ℝ (Fin d))).real A ≤ ((d + 1) ^ 2 / 2 : ℕ) / (d * (d + 1))`.
-/
theorem uniformSphereMeasure_real_le_of_isZeroSumFreeSphere {d : ℕ} (hd : 2 ≤ d)
    {A : Set (sphere (0 : EuclideanSpace ℝ (Fin d)) 1)}
    (hA_meas : MeasurableSet A) (hA_zsf : IsZeroSumFreeSphere A) :
    (TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin d))).real A ≤
      (((d + 1) ^ 2 / 2 : ℕ) : ℝ) / (d * (d + 1) : ℝ) := by
  have hfinrank : 2 ≤ Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) := by
    simpa [finrank_euclideanSpace_fin] using hd
  have hne : (sphereRootConfigA d).Nonempty := by
    let i₀ : Fin (d + 1) := ⟨0, by omega⟩
    let i₁ : Fin (d + 1) := ⟨1, by omega⟩
    have h01 : i₀ ≠ i₁ := fun h ↦ by simpa [i₀, i₁] using congrArg Fin.val h
    exact ⟨sphereRootVecA i₀ i₁ h01, mem_sphereRootConfigA.mpr ⟨i₀, i₁, h01, rfl⟩⟩
  have hbound := Convex.uniformSphereMeasure_real_le_of_forall_specialOrthogonal_ncard_le
    hfinrank (finite_sphereRootConfigA d) hne hA_meas fun g hg ↦ by
      rw [← arcCount_rotationArcDigraph A ⟨g, hg⟩]
      exact arcCount_rotationArcDigraph_le_of_isZeroSumFreeSphere hA_zsf ⟨g, hg⟩
  rw [ncard_sphereRootConfigA] at hbound
  simpa [Nat.cast_mul, Nat.cast_add, Nat.cast_one] using hbound

/-- **Main zero-sum-free spherical density bound (real-floor form)**: for every integer `d ≥ 2` and
every Borel measurable zero-sum-free set `A ⊆ Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1`,
`(uniformSphereMeasure (EuclideanSpace ℝ (Fin d))).real A ≤ ⌊(d + 1)^2 / 2⌋ / (d * (d + 1))`. -/
theorem uniformSphereMeasure_real_le_floor_of_isZeroSumFreeSphere {d : ℕ} (hd : 2 ≤ d)
    {A : Set (sphere (0 : EuclideanSpace ℝ (Fin d)) 1)}
    (hA_meas : MeasurableSet A) (hA_zsf : IsZeroSumFreeSphere A) :
    (TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin d))).real A ≤
      (⌊((d + 1 : ℝ) ^ 2) / 2⌋ : ℝ) / ((d : ℝ) * (d + 1)) := by
  have h := uniformSphereMeasure_real_le_of_isZeroSumFreeSphere hd hA_meas hA_zsf
  have hfloor : (⌊((d + 1 : ℝ) ^ 2) / 2⌋ : ℝ) = (((d + 1) ^ 2 / 2 : ℕ) : ℝ) := by
    simpa [Nat.cast_add, Nat.cast_one] using real_floor_natCast_sq_div_two (d + 1)
  rwa [hfloor]

/-- `ℝ≥0∞`-valued measure form of the main zero-sum-free spherical density bound (`ENNReal.ofReal`
floor formulation). -/
theorem uniformSphereMeasure_le_ofReal_floor_of_isZeroSumFreeSphere {d : ℕ} (hd : 2 ≤ d)
    {A : Set (sphere (0 : EuclideanSpace ℝ (Fin d)) 1)}
    (hA_meas : MeasurableSet A) (hA_zsf : IsZeroSumFreeSphere A) :
    TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin d)) A ≤
      ENNReal.ofReal ((⌊((d + 1 : ℝ) ^ 2) / 2⌋ : ℝ) / ((d : ℝ) * (d + 1))) := by
  have : Nontrivial (EuclideanSpace ℝ (Fin d)) := by
    let i₀ : Fin d := ⟨0, by omega⟩
    refine ⟨⟨EuclideanSpace.single i₀ (1 : ℝ), 0, fun h ↦ ?_⟩⟩
    have h0 : (EuclideanSpace.single i₀ (1 : ℝ) : EuclideanSpace ℝ (Fin d)) i₀ = 0 := by simp [h]
    simp at h0
  rw [← ENNReal.ofReal_toReal (measure_ne_top _ A)]
  exact ENNReal.ofReal_le_ofReal
    (uniformSphereMeasure_real_le_floor_of_isZeroSumFreeSphere hd hA_meas hA_zsf)

/-- `ℝ≥0∞`-valued measure form of the main zero-sum-free spherical density bound: for `d ≥ 2` and
every Borel measurable zero-sum-free `A ⊆ Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1`,
`uniformSphereMeasure (EuclideanSpace ℝ (Fin d)) A ≤ ((d + 1) ^ 2 / 2 : ℕ) / (d * (d + 1))`. -/
theorem uniformSphereMeasure_le_of_isZeroSumFreeSphere {d : ℕ} (hd : 2 ≤ d)
    {A : Set (sphere (0 : EuclideanSpace ℝ (Fin d)) 1)}
    (hA_meas : MeasurableSet A) (hA_zsf : IsZeroSumFreeSphere A) :
    TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin d)) A ≤
      (((d + 1) ^ 2 / 2 : ℕ) : ℝ≥0∞) / ((d : ℝ≥0∞) * (d + 1)) := by
  have h := uniformSphereMeasure_le_ofReal_floor_of_isZeroSumFreeSphere hd hA_meas hA_zsf
  have hfloor : (⌊((d + 1 : ℝ) ^ 2) / 2⌋ : ℝ) = (((d + 1) ^ 2 / 2 : ℕ) : ℝ) := by
    simpa [Nat.cast_add, Nat.cast_one] using real_floor_natCast_sq_div_two (d + 1)
  have hden_pos : (0 : ℝ) < (d : ℝ) * (d + 1) := by positivity
  rw [hfloor, ENNReal.ofReal_div_of_pos hden_pos, ENNReal.ofReal_natCast] at h
  have hden_eq : ENNReal.ofReal ((d : ℝ) * (d + 1)) = (d : ℝ≥0∞) * (d + 1) := by
    have hcast : ((d : ℝ) * (d + 1)) = ((d * (d + 1) : ℕ) : ℝ) := by push_cast; rfl
    rw [hcast, ENNReal.ofReal_natCast]
    push_cast
    rfl
  rwa [hden_eq] at h

/-- **Extremal zero-sum-free spherical density upper bound (floor form)**: for every `d ≥ 2`,
`maxZeroSumFreeSphereDensity d ≤ ⌊(d + 1)^2 / 2⌋ / (d * (d + 1))`. -/
theorem maxZeroSumFreeSphereDensity_le {d : ℕ} (hd : 2 ≤ d) :
    maxZeroSumFreeSphereDensity d ≤
      (⌊((d + 1 : ℝ) ^ 2) / 2⌋ : ℝ) / ((d : ℝ) * (d + 1)) :=
  maxZeroSumFreeSphereDensity_le_iff.mpr fun _ hA_meas hA_zsf ↦
    uniformSphereMeasure_real_le_floor_of_isZeroSumFreeSphere hd hA_meas hA_zsf

/-- **Extremal zero-sum-free spherical density upper bound (`ℕ`-division form)**: for every
`d ≥ 2`, `maxZeroSumFreeSphereDensity d ≤ ((d + 1) ^ 2 / 2 : ℕ) / (d * (d + 1))`. -/
theorem maxZeroSumFreeSphereDensity_le_natDiv {d : ℕ} (hd : 2 ≤ d) :
    maxZeroSumFreeSphereDensity d ≤
      (((d + 1) ^ 2 / 2 : ℕ) : ℝ) / ((d : ℝ) * (d + 1)) :=
  maxZeroSumFreeSphereDensity_le_iff.mpr fun _ hA_meas hA_zsf ↦
    uniformSphereMeasure_real_le_of_isZeroSumFreeSphere hd hA_meas hA_zsf

/-- On the unit circle (`d = 2`), `maxZeroSumFreeSphereDensity 2 ≤ 2 / 3`. -/
theorem maxZeroSumFreeSphereDensity_two_le :
    maxZeroSumFreeSphereDensity 2 ≤ 2 / 3 := by
  have h := maxZeroSumFreeSphereDensity_le_natDiv (d := 2) (by decide)
  norm_num at h
  exact h

/-- On the `2`-sphere (`d = 3`), the normalized $A_3$ root bound gives
`maxZeroSumFreeSphereDensity 3 ≤ 2 / 3`. -/
theorem maxZeroSumFreeSphereDensity_three_le :
    maxZeroSumFreeSphereDensity 3 ≤ 2 / 3 := by
  have h := maxZeroSumFreeSphereDensity_le_natDiv (d := 3) (by decide)
  norm_num at h
  exact h

/-- On the `3`-sphere (`d = 4`), the normalized $A_4$ root bound gives
`maxZeroSumFreeSphereDensity 4 ≤ 3 / 5`. -/
theorem maxZeroSumFreeSphereDensity_four_le :
    maxZeroSumFreeSphereDensity 4 ≤ 3 / 5 := by
  have h := maxZeroSumFreeSphereDensity_le_natDiv (d := 4) (by decide)
  norm_num at h
  exact h

/-- On the `4`-sphere (`d = 5`), the normalized $A_5$ root bound gives
`maxZeroSumFreeSphereDensity 5 ≤ 3 / 5`. -/
theorem maxZeroSumFreeSphereDensity_five_le :
    maxZeroSumFreeSphereDensity 5 ≤ 3 / 5 := by
  have h := maxZeroSumFreeSphereDensity_le_natDiv (d := 5) (by decide)
  norm_num at h
  exact h

end MainBound

/-! ### 4. Quantitative $1 / 2 + O(1 / d)$ Sandwich and Asymptotic Limit -/

section Asymptotics

private lemma floor_bound_sandwich {d : ℕ} (hd : 1 ≤ d) :
    (1 / 2 : ℝ) ≤ (⌊((d + 1 : ℝ) ^ 2) / 2⌋ : ℝ) / ((d : ℝ) * (d + 1)) ∧
      (⌊((d + 1 : ℝ) ^ 2) / 2⌋ : ℝ) / ((d : ℝ) * (d + 1)) ≤ 1 / 2 + 1 / (2 * (d : ℝ)) := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := by positivity
  have hd1_pos : (0 : ℝ) < (d : ℝ) + 1 := by positivity
  have hden_pos : (0 : ℝ) < (d : ℝ) * (d + 1) := mul_pos hd_pos hd1_pos
  constructor
  · rw [le_div_iff₀ hden_pos]
    have hfloor : (⌊((d + 1 : ℝ) ^ 2) / 2⌋ : ℝ) = (((d + 1) ^ 2 / 2 : ℕ) : ℝ) := by
      simpa [Nat.cast_add, Nat.cast_one] using real_floor_natCast_sq_div_two (d + 1)
    rw [hfloor]
    have hnat : d * (d + 1) ≤ 2 * ((d + 1) ^ 2 / 2) := by
      have hmod := Nat.div_add_mod ((d + 1) ^ 2) 2
      have hrem : (d + 1) ^ 2 % 2 ≤ 1 := Nat.le_of_lt_succ (Nat.mod_lt _ zero_lt_two)
      have hsq : d * (d + 1) + 1 ≤ (d + 1) ^ 2 := by nlinarith
      omega
    have hreal : ((d : ℝ) * (d + 1)) ≤ 2 * (((d + 1) ^ 2 / 2 : ℕ) : ℝ) := by exact_mod_cast hnat
    linarith
  · have hle : (⌊((d + 1 : ℝ) ^ 2) / 2⌋ : ℝ) ≤ ((d + 1 : ℝ) ^ 2) / 2 := Int.floor_le _
    calc (⌊((d + 1 : ℝ) ^ 2) / 2⌋ : ℝ) / ((d : ℝ) * (d + 1))
        ≤ (((d + 1 : ℝ) ^ 2) / 2) / ((d : ℝ) * (d + 1)) :=
          div_le_div_of_nonneg_right hle hden_pos.le
      _ = 1 / 2 + 1 / (2 * (d : ℝ)) := by
          field_simp [hd_pos.ne', hd1_pos.ne']

/-- Explicit linear-reciprocal upper bound: for every `d ≥ 2`,
`maxZeroSumFreeSphereDensity d ≤ 1 / 2 + 1 / (2 * d)`. -/
theorem maxZeroSumFreeSphereDensity_le_one_half_add {d : ℕ} (hd : 2 ≤ d) :
    maxZeroSumFreeSphereDensity d ≤ 1 / 2 + 1 / (2 * (d : ℝ)) :=
  (maxZeroSumFreeSphereDensity_le hd).trans (floor_bound_sandwich (by omega)).2

/-- **Quantitative two-sided density sandwich**: for every `d ≥ 2`,
`1 / 2 ≤ maxZeroSumFreeSphereDensity d ≤ 1 / 2 + 1 / (2 * d)`. -/
theorem maxZeroSumFreeSphereDensity_sandwich {d : ℕ} (hd : 2 ≤ d) :
    1 / 2 ≤ maxZeroSumFreeSphereDensity d ∧
      maxZeroSumFreeSphereDensity d ≤ 1 / 2 + 1 / (2 * (d : ℝ)) :=
  ⟨one_half_le_maxZeroSumFreeSphereDensity hd, maxZeroSumFreeSphereDensity_le_one_half_add hd⟩

/-- The upper bound `⌊(d + 1)^2 / 2⌋ / (d * (d + 1))` exceeds `1 / 2` by `O(1 / d)` as
`d → ∞`. -/
theorem isBigO_floor_sq_div_two_sub_one_half :
    Asymptotics.IsBigO Filter.atTop
      (fun d : ℕ ↦ (⌊((d + 1 : ℝ) ^ 2) / 2⌋ : ℝ) / ((d : ℝ) * (d + 1)) - 1 / 2)
      (fun d : ℕ ↦ 1 / (d : ℝ)) := by
  refine Asymptotics.IsBigO.of_bound (1 / 2) (Filter.eventually_atTop.mpr ⟨1, fun d hd ↦ ?_⟩)
  obtain ⟨hlo, hhi⟩ := floor_bound_sandwich hd
  have hd_pos : (0 : ℝ) < (d : ℝ) := by positivity
  rw [Real.norm_of_nonneg (sub_nonneg.mpr hlo), Real.norm_of_nonneg (by positivity)]
  have h1 : (⌊((d + 1 : ℝ) ^ 2) / 2⌋ : ℝ) / ((d : ℝ) * (d + 1)) - 1 / 2 ≤
      1 / (2 * (d : ℝ)) := by linarith
  have h2 : (1 : ℝ) / (2 * (d : ℝ)) = (1 / 2) * (1 / (d : ℝ)) := by ring
  linarith

/-- **Asymptotic $O(1 / d)$ rate**: `maxZeroSumFreeSphereDensity d - 1 / 2 = O(1 / d)` as
`d → ∞`. -/
theorem isBigO_maxZeroSumFreeSphereDensity_sub_one_half :
    Asymptotics.IsBigO Filter.atTop
      (fun d : ℕ ↦ maxZeroSumFreeSphereDensity d - 1 / 2)
      (fun d : ℕ ↦ 1 / (d : ℝ)) := by
  refine Asymptotics.IsBigO.of_bound (1 / 2) (Filter.eventually_atTop.mpr ⟨2, fun d hd ↦ ?_⟩)
  obtain ⟨hlo, hhi⟩ := maxZeroSumFreeSphereDensity_sandwich hd
  rw [Real.norm_of_nonneg (sub_nonneg.mpr hlo), Real.norm_of_nonneg (by positivity)]
  have h1 : maxZeroSumFreeSphereDensity d - 1 / 2 ≤ 1 / (2 * (d : ℝ)) := by linarith
  have h2 : (1 : ℝ) / (2 * (d : ℝ)) = (1 / 2) * (1 / (d : ℝ)) := by ring
  linarith

/-- **Sharp asymptotic zero-sum-free spherical density**:
$\lim_{d \to \infty} m_d = 1 / 2$. -/
theorem tendsto_maxZeroSumFreeSphereDensity :
    Tendsto maxZeroSumFreeSphereDensity atTop (𝓝 (1 / 2 : ℝ)) := by
  have hinv : Tendsto (fun d : ℕ ↦ 1 / (2 * (d : ℝ))) atTop (𝓝 (0 : ℝ)) := by
    have hmul : Tendsto (fun d : ℕ ↦ (2 : ℝ) * (d : ℝ)) atTop atTop :=
      Filter.Tendsto.const_mul_atTop zero_lt_two tendsto_natCast_atTop_atTop
    have hfun : (fun d : ℕ ↦ 1 / (2 * (d : ℝ))) =
        (fun r : ℝ ↦ r⁻¹) ∘ fun d : ℕ ↦ (2 : ℝ) * (d : ℝ) := by
      ext d
      simp [one_div]
    rw [hfun]
    exact tendsto_inv_atTop_zero.comp hmul
  have hupper : Tendsto (fun d : ℕ ↦ (1 / 2 : ℝ) + 1 / (2 * (d : ℝ))) atTop (𝓝 (1 / 2 : ℝ)) := by
    simpa [add_zero] using tendsto_const_nhds.add hinv
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper
    (eventually_atTop.mpr ⟨2, fun _ hd ↦ one_half_le_maxZeroSumFreeSphereDensity hd⟩)
    (eventually_atTop.mpr ⟨2, fun _ hd ↦ maxZeroSumFreeSphereDensity_le_one_half_add hd⟩)

end Asymptotics

/-! ### 5. Intended-Domain Joint Non-Vacuity Witness -/

section Witnesses

/-- Intended-domain joint non-vacuity witness on $\mathbb{S}^2 \subseteq \mathbb{R}^3$: the open
hemisphere `Metric.openHemisphere (EuclideanSpace.single 0 1)` simultaneously satisfies all
hypotheses of the spherical zero-sum-free upper bound (`2 ≤ 3`, Borel measurability, and
`IsZeroSumFreeSphere`), achieves exact normalized surface measure `1 / 2`, and obeys the
explicit upper bound `(⌊((3 + 1 : ℝ) ^ 2) / 2⌋ : ℝ) / ((3 : ℝ) * (3 + 1)) = 2 / 3`. -/
theorem openHemisphere_finThree_zeroSumFree_witness :
    let A : Set (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
      openHemisphere (EuclideanSpace.single (0 : Fin 3) (1 : ℝ))
    2 ≤ 3 ∧
      MeasurableSet A ∧
      IsZeroSumFreeSphere A ∧
      (TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin 3))).real A = 1 / 2 ∧
      (TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin 3))).real A ≤
        (⌊((3 + 1 : ℝ) ^ 2) / 2⌋ : ℝ) / ((3 : ℝ) * (3 + 1)) := by
  dsimp only
  let u : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single (0 : Fin 3) (1 : ℝ)
  have hd : 2 ≤ 3 := by decide
  have hu : u ≠ 0 := by
    intro h0
    have h1 : u 0 = 0 := by simp [h0]
    simp [u] at h1
  have hmeas : MeasurableSet (openHemisphere u) := (isOpen_openHemisphere u).measurableSet
  have hzsf : IsZeroSumFreeSphere (openHemisphere u) := isZeroSumFreeSphere_openHemisphere u
  exact ⟨hd, hmeas, hzsf, uniformSphereMeasure_real_openHemisphere hd hu,
    uniformSphereMeasure_real_le_floor_of_isZeroSumFreeSphere hd hmeas hzsf⟩

end Witnesses

end Papers.arxiv_2607_05099
