module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David V. Feldman, Alexander Wilce, "A Note
   on Compactness and Clique Size", arXiv:2608.13320, https://arxiv.org/abs/2608.13320. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Papers.arxiv_2608_13320.Defs
public import TauCeti.Geometry.Sphere.LinearIsometry
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-!
# Literal Orthogonality, Cliques, and Chromatic Bounds on Euclidean Unit Spheres

This module formalizes the Euclidean sphere results from Section 5 of David V. Feldman and
Alexander Wilce, *A Note on Compactness and Clique Size* (`arXiv:2608.13320`), proved under
standard Lean axioms.

On $S^{n-1} \subseteq \mathbb{R}^n$ (`EuclideanUnitSphere n`), literal orthogonality
(`sphereOrthogonalityRel n`) is a closed orthogonality whose cliques correspond to orthonormal
subsets of $\mathbb{R}^n$, giving `cliqueSupremum (sphereOrthogonalityRel n) = n`. On $S^2$, a
$13$-direction non-$3$-colorable subgraph in $\{-1, 0, 1\}^3 \setminus \{0\}$ and an octahedral
ternary sign-pattern $4$-coloring establish $\chi(S^2, \perp) = 4$, while rotated open octants
from three explicit rational orthonormal frames yield $24$ orthogonality-free open sets covering
$S^2$, proving $4 = \chi(S^2, \perp) \le \chi_{\mathrm{op}}(S^2, \perp) \le 24$.

## Main declarations

- `Papers.arxiv_2608_13320.EuclideanUnitSphere`,
  `Papers.arxiv_2608_13320.sphereOrthogonalityRel`,
  `Papers.arxiv_2608_13320.isClosedOrthogonality_sphereOrthogonalityRel`,
  `Papers.arxiv_2608_13320.isRelClique_sphereOrthogonalityRel_iff_orthonormal`,
  `Papers.arxiv_2608_13320.sphereStandardBasisClique`,
  `Papers.arxiv_2608_13320.cliqueSupremum_sphereOrthogonalityRel`: cliques and clique number $n$.
- `Papers.arxiv_2608_13320.ks13Adj`, `Papers.arxiv_2608_13320.ks13SpherePoint`,
  `Papers.arxiv_2608_13320.not_exists_three_coloring_ks13Adj`,
  `Papers.arxiv_2608_13320.octahedralSignColor`,
  `Papers.arxiv_2608_13320.sphereTwoFourColoring`,
  `Papers.arxiv_2608_13320.chromaticNumber_sphereOrthogonalityRel_three`: $\chi(S^2, \perp) = 4$.
- `Papers.arxiv_2608_13320.sphereOpenOrthant`,
  `Papers.arxiv_2608_13320.sphereCoordGreatCircles`,
  `Papers.arxiv_2608_13320.sphereOpenOrthant_mem_orthogonalityCov`,
  `Papers.arxiv_2608_13320.preimage_unitSphereIsometryEquiv_mem_orthogonalityCov`,
  `Papers.arxiv_2608_13320.image_unitSphereIsometryEquiv_mem_orthogonalityCov`,
  `Papers.arxiv_2608_13320.sphereThreeRotation`,
  `Papers.arxiv_2608_13320.openChromaticNumber_sphereOrthogonalityRel_three_le`,
  `Papers.arxiv_2608_13320.sphere_three_chromatic_bounds`: open orthants and
  $4 = \chi(S^2, \perp) \le \chi_{\mathrm{op}}(S^2, \perp) \le 24$.

## Source correspondence

- Section 5 (line 360): `EuclideanUnitSphere`, `sphereOrthogonalityRel`,
  `isClosedOrthogonality_sphereOrthogonalityRel`,
  `isRelClique_sphereOrthogonalityRel_iff_orthonormal`, `sphereStandardBasisClique`,
  `cliqueSupremum_sphereOrthogonalityRel`, `chromaticNumber_sphereOrthogonalityRel_three`.
- Section 5 (lines 362–367): `sphereOpenOrthant`, `sphereCoordGreatCircles`,
  `sphereOpenOrthant_mem_orthogonalityCov`,
  `iUnion_sphereOpenOrthant_eq_compl_sphereCoordGreatCircles`,
  `preimage_unitSphereIsometryEquiv_mem_orthogonalityCov`,
  `image_unitSphereIsometryEquiv_mem_orthogonalityCov`,
  `inter_preimage_sphereCoordGreatCircles_eq_empty`,
  `openChromaticNumber_sphereOrthogonalityRel_three_le`, `sphere_three_chromatic_bounds`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2608_13320

open Function Metric Set Topology
open scoped InnerProductSpace

/-! ### 1. Literal orthogonality on $S^{n-1}$ and exact clique number $n$ -/

/-- The Euclidean unit sphere $S^{n-1} = \{x \in \mathbb{R}^n : \|x\| = 1\}$. -/
abbrev EuclideanUnitSphere (n : ℕ) : Type := Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1
/-- Every point of `EuclideanUnitSphere n` has Euclidean norm $1$. -/
theorem norm_coe_euclideanUnitSphere {n : ℕ} (x : EuclideanUnitSphere n) :
    ‖(x : EuclideanSpace ℝ (Fin n))‖ = 1 := mem_sphere_zero_iff_norm.mp x.2
/-- Every point of `EuclideanUnitSphere n` has self inner product $1$. -/
theorem inner_self_euclideanUnitSphere {n : ℕ} (x : EuclideanUnitSphere n) :
    ⟪(x : EuclideanSpace ℝ (Fin n)), (x : EuclideanSpace ℝ (Fin n))⟫_ℝ = 1 := by
  rw [real_inner_self_eq_norm_sq, norm_coe_euclideanUnitSphere, one_pow]
/-- Coordinate sum-of-squares identity $\sum_{i=0}^{n-1} x_i^2 = 1$ on `EuclideanUnitSphere n`. -/
theorem sum_sq_euclideanUnitSphere {n : ℕ} (x : EuclideanUnitSphere n) :
    ∑ i : Fin n, (x.1 i) ^ 2 = 1 := by
  have h := EuclideanSpace.real_norm_sq_eq x.1
  rw [norm_coe_euclideanUnitSphere, one_pow] at h; exact h.symm
/-- The unit sphere in $\mathbb{R}^0$ is empty. -/
theorem isEmpty_euclideanUnitSphere_zero : IsEmpty (EuclideanUnitSphere 0) :=
  ⟨fun x ↦ by have h := sum_sq_euclideanUnitSphere x; simp at h⟩

/-- Literal Euclidean orthogonality
$\{(x, y) \in S^{n-1} \times S^{n-1} : \langle x, y\rangle = 0\}$ on $S^{n-1}$. -/
def sphereOrthogonalityRel (n : ℕ) : Set (EuclideanUnitSphere n × EuclideanUnitSphere n) :=
  {p | ⟪p.1.1, p.2.1⟫_ℝ = 0}
lemma sphereOrthogonalityRel_def (n : ℕ) :
    sphereOrthogonalityRel n = {p | ⟪p.1.1, p.2.1⟫_ℝ = 0} := by rfl
@[simp, grind =] theorem mem_sphereOrthogonalityRel_iff {n : ℕ}
    {p : EuclideanUnitSphere n × EuclideanUnitSphere n} :
    p ∈ sphereOrthogonalityRel n ↔ ⟪p.1.1, p.2.1⟫_ℝ = 0 := by rfl
/-- Literal orthogonality on $S^{n-1}$ is a closed orthogonality relation. -/
theorem isClosedOrthogonality_sphereOrthogonalityRel (n : ℕ) :
    IsClosedOrthogonality (sphereOrthogonalityRel n) := by
  refine isClosedOrthogonality_iff.mpr ⟨?_, isOrthogonalityRel_iff.mpr ⟨fun x hx ↦ ?_, ?_⟩⟩
  · rw [sphereOrthogonalityRel_def]
    have hf : Continuous (fun p : EuclideanUnitSphere n × EuclideanUnitSphere n ↦ p.1.1) :=
      continuous_subtype_val.comp continuous_fst
    have hg : Continuous (fun p : EuclideanUnitSphere n × EuclideanUnitSphere n ↦ p.2.1) :=
      continuous_subtype_val.comp continuous_snd
    exact isClosed_eq (hf.inner hg) continuous_const
  · have hself := inner_self_euclideanUnitSphere x
    rw [mem_sphereOrthogonalityRel_iff] at hx; linarith
  · intro x y hxy; rw [mem_sphereOrthogonalityRel_iff] at hxy ⊢; rwa [real_inner_comm]
/-- A subset $A \subseteq S^{n-1}$ is a clique of `sphereOrthogonalityRel n` if and only if its
ambient vectors in $\mathbb{R}^n$ form an orthonormal family over $\mathbb{R}$. -/
theorem isRelClique_sphereOrthogonalityRel_iff_orthonormal {n : ℕ}
    {A : Set (EuclideanUnitSphere n)} :
    IsRelClique (sphereOrthogonalityRel n) A ↔ Orthonormal ℝ (fun a : A ↦ a.1.1) := by
  classical
  rw [isRelClique_iff, orthonormal_iff_ite]
  refine ⟨fun hA a b ↦ ?_, fun hon x hx y hy hxy ↦ ?_⟩
  · split_ifs with hab
    · subst hab; exact inner_self_euclideanUnitSphere a.1
    · exact mem_sphereOrthogonalityRel_iff.mp (hA a.2 b.2 (Subtype.coe_ne_coe.mpr hab))
  · have hab : (⟨x, hx⟩ : A) ≠ ⟨y, hy⟩ := fun h ↦ hxy (congrArg Subtype.val h)
    have hinner := hon ⟨x, hx⟩ ⟨y, hy⟩
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h hab] at hinner
    exact mem_sphereOrthogonalityRel_iff.mpr hinner

/-- The $i$-th standard basis vector $e_i \in \mathbb{R}^n$ viewed as a point of $S^{n-1}$. -/
noncomputable def sphereStandardBasisPoint (n : ℕ) (i : Fin n) : EuclideanUnitSphere n :=
  ⟨EuclideanSpace.single i (1 : ℝ), mem_sphere_zero_iff_norm.mpr
    ((EuclideanSpace.orthonormal_single (𝕜 := ℝ) (ι := Fin n)).norm_eq_one i)⟩
lemma sphereStandardBasisPoint_def (n : ℕ) (i : Fin n) :
    sphereStandardBasisPoint n i = ⟨EuclideanSpace.single i (1 : ℝ), mem_sphere_zero_iff_norm.mpr
      ((EuclideanSpace.orthonormal_single (𝕜 := ℝ) (ι := Fin n)).norm_eq_one i)⟩ := by rfl
@[simp, grind =] theorem coe_sphereStandardBasisPoint (n : ℕ) (i : Fin n) :
    ((sphereStandardBasisPoint n i : EuclideanUnitSphere n) : EuclideanSpace ℝ (Fin n)) =
      EuclideanSpace.single i (1 : ℝ) := by rfl
/-- Distinct indices yield distinct standard basis points on $S^{n-1}$. -/
theorem sphereStandardBasisPoint_injective (n : ℕ) : Injective (sphereStandardBasisPoint n) :=
  fun _ _ hij ↦
    (EuclideanSpace.orthonormal_single (𝕜 := ℝ) (ι := Fin n)).linearIndependent.injective
      (congrArg Subtype.val hij)
/-- The standard orthonormal basis clique $\{e_0, \dots, e_{n-1}\} \subseteq S^{n-1}$. -/
noncomputable def sphereStandardBasisClique (n : ℕ) : Set (EuclideanUnitSphere n) :=
  range (sphereStandardBasisPoint n)
lemma sphereStandardBasisClique_def (n : ℕ) :
    sphereStandardBasisClique n = range (sphereStandardBasisPoint n) := by rfl
@[simp, grind =] theorem mem_sphereStandardBasisClique_iff {n : ℕ} {x : EuclideanUnitSphere n} :
    x ∈ sphereStandardBasisClique n ↔ ∃ i : Fin n, sphereStandardBasisPoint n i = x := by rfl
/-- The standard basis subset `sphereStandardBasisClique n` is a
`sphereOrthogonalityRel n`-clique. -/
theorem isRelClique_sphereStandardBasisClique (n : ℕ) :
    IsRelClique (sphereOrthogonalityRel n) (sphereStandardBasisClique n) := by
  refine isRelClique_iff.mpr ?_; rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩ hne
  have hij : i ≠ j := fun h ↦ hne (congrArg (sphereStandardBasisPoint n) h)
  rw [mem_sphereOrthogonalityRel_iff, coe_sphereStandardBasisPoint, coe_sphereStandardBasisPoint]
  exact (EuclideanSpace.orthonormal_single (𝕜 := ℝ) (ι := Fin n)).inner_eq_zero hij
/-- The standard basis clique on $S^{n-1}$ has extended cardinality $n$. -/
theorem encard_sphereStandardBasisClique (n : ℕ) :
    (sphereStandardBasisClique n).encard = (n : ℕ∞) := by
  rw [sphereStandardBasisClique_def, (sphereStandardBasisPoint_injective n).encard_range,
    ENat.card_eq_coe_fintype_card, Fintype.card_fin]
/-- Lower bound $n \le \mathrm{cliqueSupremum}(S^{n-1}, \perp)$ from the standard basis clique. -/
theorem natCast_le_cliqueSupremum_sphereOrthogonalityRel (n : ℕ) :
    (n : ℕ∞) ≤ cliqueSupremum (sphereOrthogonalityRel n) :=
  encard_sphereStandardBasisClique n ▸
    encard_le_cliqueSupremum_of_isRelClique (isRelClique_sphereStandardBasisClique n)
/-- Every `sphereOrthogonalityRel n`-clique in $S^{n-1}$ has extended cardinality at most $n$. -/
theorem encard_le_of_isRelClique_sphereOrthogonalityRel {n : ℕ}
    {A : Set (EuclideanUnitSphere n)} (hA : IsRelClique (sphereOrthogonalityRel n) A) :
    A.encard ≤ (n : ℕ∞) := by
  classical
  have hli := (isRelClique_sphereOrthogonalityRel_iff_orthonormal.mp hA).linearIndependent
  have _ : Finite A := hli.finite
  let _ : Fintype A := Fintype.ofFinite A
  have hcard : Fintype.card A ≤ n := by
    simpa [finrank_euclideanSpace_fin] using hli.fintype_card_le_finrank
  rw [← ENat.card_coe_set_eq, ENat.card_eq_coe_fintype_card]
  exact ENat.natCast_le_natCast.mpr hcard
/-- Upper bound $\mathrm{cliqueSupremum}(S^{n-1}, \perp) \le n$ via linear independence. -/
theorem cliqueSupremum_sphereOrthogonalityRel_le (n : ℕ) :
    cliqueSupremum (sphereOrthogonalityRel n) ≤ (n : ℕ∞) :=
  cliqueSupremum_le_iff.mpr fun _ ↦ encard_le_of_isRelClique_sphereOrthogonalityRel
/-- Exact clique number of literal orthogonality on $S^{n-1}$: the clique supremum equals $n$. -/
theorem cliqueSupremum_sphereOrthogonalityRel (n : ℕ) :
    cliqueSupremum (sphereOrthogonalityRel n) = (n : ℕ∞) :=
  le_antisymm (cliqueSupremum_sphereOrthogonalityRel_le n)
    (natCast_le_cliqueSupremum_sphereOrthogonalityRel n)

/-! ### 2. Unrestricted chromatic number $\chi(S^2, \perp) = 4$ -/

private def mkFinThree {α : Type*} (a b c : α) : Fin 3 → α | 0 => a | 1 => b | 2 => c

/-- Thirteen nonzero integer vectors in $\{-1, 0, 1\}^3 \setminus \{0\}$ whose orthogonality
relation admits no proper $3$-coloring. -/
def ks13IntVec : Fin 13 → Fin 3 → ℤ
  | 0 => mkFinThree 1 1 1
  | 1 => mkFinThree 1 1 0
  | 2 => mkFinThree 1 1 (-1)
  | 3 => mkFinThree 1 0 1
  | 4 => mkFinThree 1 0 0
  | 5 => mkFinThree 1 0 (-1)
  | 6 => mkFinThree 1 (-1) 1
  | 7 => mkFinThree 1 (-1) 0
  | 8 => mkFinThree 1 (-1) (-1)
  | 9 => mkFinThree 0 1 1
  | 10 => mkFinThree 0 1 0
  | 11 => mkFinThree 0 1 (-1)
  | 12 => mkFinThree 0 0 1

/-- Finite orthogonality relation on `Fin 13` given by vanishing integer dot product of
`ks13IntVec`. -/
def ks13Adj (i j : Fin 13) : Prop := ∑ k : Fin 3, ks13IntVec i k * ks13IntVec j k = 0
lemma ks13Adj_def (i j : Fin 13) :
    ks13Adj i j = (∑ k : Fin 3, ks13IntVec i k * ks13IntVec j k = 0) := by rfl
@[simp, grind =] theorem ks13Adj_iff {i j : Fin 13} :
    ks13Adj i j ↔ ∑ k : Fin 3, ks13IntVec i k * ks13IntVec j k = 0 := by rfl
/-- Decidability of the finite orthogonality relation `ks13Adj` on `Fin 13`. -/
instance instDecidableRelKs13Adj : DecidableRel ks13Adj :=
  fun i j ↦ by rw [ks13Adj_def]; infer_instance

private lemma fin3_pair_eq {a b d x y : Fin 3} (hab : a ≠ b) (had : a ≠ d) (hbd : b ≠ d)
    (hxa : x ≠ a) (hya : y ≠ a) (hxy : x ≠ y) : (x = b ∧ y = d) ∨ (x = d ∧ y = b) := by
  simp only [ne_eq, Fin.ext_iff] at *; omega
private lemma fin3_no_fourth {a b d z : Fin 3} (hab : a ≠ b) (had : a ≠ d) (hbd : b ≠ d)
    (hza : z ≠ a) (hzb : z ≠ b) (hzd : z ≠ d) : False := by
  simp only [ne_eq, Fin.ext_iff] at *; omega
/-- The $13$-vertex orthogonality graph `ks13Adj` does not admit any proper `Fin 3`-coloring. -/
theorem not_exists_three_coloring_ks13Adj :
    ¬ ∃ c : Fin 13 → Fin 3, ∀ i j : Fin 13, ks13Adj i j → c i ≠ c j := by
  rintro ⟨c, hc⟩
  have hab : c 4 ≠ c 10 := hc 4 10 (by decide); have had : c 4 ≠ c 12 := hc 4 12 (by decide)
  have hbd : c 10 ≠ c 12 := hc 10 12 (by decide)
  have h0 : _ ∧ _ ∧ _ := ⟨hc 0 5 (by decide), hc 0 7 (by decide), hc 0 11 (by decide)⟩
  have h2 : _ ∧ _ ∧ _ := ⟨hc 2 3 (by decide), hc 2 7 (by decide), hc 2 9 (by decide)⟩
  have h6 : _ ∧ _ ∧ _ := ⟨hc 6 1 (by decide), hc 6 5 (by decide), hc 6 9 (by decide)⟩
  have h8 : _ ∧ _ ∧ _ := ⟨hc 8 1 (by decide), hc 8 3 (by decide), hc 8 11 (by decide)⟩
  have h9_11 := fin3_pair_eq hab had hbd (hc 9 4 (by decide)) (hc 11 4 (by decide))
    (hc 9 11 (by decide))
  have h3_5 := fin3_pair_eq hab.symm hbd had (hc 3 10 (by decide)) (hc 5 10 (by decide))
    (hc 3 5 (by decide))
  have h1_7 := fin3_pair_eq had.symm hbd.symm hab (hc 1 12 (by decide)) (hc 7 12 (by decide))
    (hc 1 7 (by decide))
  rcases h9_11 with ⟨h9, h11⟩ | ⟨h9, h11⟩ <;> rcases h3_5 with ⟨h3, h5⟩ | ⟨h3, h5⟩ <;>
    rcases h1_7 with ⟨h1, h7⟩ | ⟨h1, h7⟩ <;>
    (rw [h5, h7, h11] at h0; rw [h3, h7, h9] at h2; rw [h1, h5, h9] at h6; rw [h1, h3, h11] at h8)
  · exact fin3_no_fourth hab had hbd h6.1 h6.2.2 h6.2.1
  · exact fin3_no_fourth hab had hbd h8.2.1 h8.1 h8.2.2
  · exact fin3_no_fourth hab had hbd h0.1 h0.2.1 h0.2.2
  · exact fin3_no_fourth hab had hbd h2.2.1 h2.2.2 h2.1
  · exact fin3_no_fourth hab had hbd h2.1 h2.2.1 h2.2.2
  · exact fin3_no_fourth hab had hbd h0.2.1 h0.2.2 h0.1
  · exact fin3_no_fourth hab had hbd h8.1 h8.2.2 h8.2.1
  · exact fin3_no_fourth hab had hbd h6.2.1 h6.1 h6.2.2
private def ks13EuclideanVec (i : Fin 13) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 fun k : Fin 3 ↦ (ks13IntVec i k : ℝ)
private lemma ks13EuclideanVec_ne_zero (i : Fin 13) : ks13EuclideanVec i ≠ 0 := by
  have hex : ∃ k : Fin 3, ks13IntVec i k = 1 := by revert i; decide
  obtain ⟨k, hk⟩ := hex; intro hzero
  have hcoord : (ks13IntVec i k : ℝ) = 0 := congrFun (congrArg WithLp.ofLp hzero) k
  rw [hk] at hcoord; norm_num at hcoord
/-- Normalized unit-sphere point in $S^2$ corresponding to `ks13IntVec i`. -/
noncomputable def ks13SpherePoint (i : Fin 13) : EuclideanUnitSphere 3 :=
  ⟨‖ks13EuclideanVec i‖⁻¹ • ks13EuclideanVec i, by
    rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm]
    exact inv_mul_cancel₀ (norm_ne_zero_iff.mpr (ks13EuclideanVec_ne_zero i))⟩
/-- Adjacent indices under `ks13Adj` map to orthogonal unit vectors on $S^2$. -/
theorem ks13SpherePoint_mem_sphereOrthogonalityRel {i j : Fin 13} (hij : ks13Adj i j) :
    (ks13SpherePoint i, ks13SpherePoint j) ∈ sphereOrthogonalityRel 3 := by
  rw [mem_sphereOrthogonalityRel_iff]; dsimp only [ks13SpherePoint]
  rw [real_inner_smul_left, real_inner_smul_right]
  have hinner : ⟪ks13EuclideanVec i, ks13EuclideanVec j⟫_ℝ = 0 := by
    rw [PiLp.inner_apply]
    have hsum : (∑ k : Fin 3, (ks13IntVec i k : ℝ) * (ks13IntVec j k : ℝ)) = 0 := by
      exact_mod_cast ks13Adj_iff.mp hij
    simpa [ks13EuclideanVec, mul_comm] using hsum
  rw [hinner, mul_zero, mul_zero]
/-- The orthogonality graph of $S^2$ is not $3$-colorable: $\neg (\chi(S^2, \perp) \le 3)$. -/
theorem not_chromaticNumber_sphereOrthogonalityRel_three_le_three :
    ¬ chromaticNumber (sphereOrthogonalityRel 3) ≤ (3 : ℕ∞) := fun hle ↦
  let ⟨c, hc⟩ := chromaticNumber_le_natCast_iff_exists_coloring.mp hle
  not_exists_three_coloring_ks13Adj
    ⟨fun i ↦ c (ks13SpherePoint i),
      fun _ _ hij ↦ hc (ks13SpherePoint_mem_sphereOrthogonalityRel hij)⟩
/-- Unrestricted chromatic lower bound $4 \le \chi(S^2, \perp)$. -/
theorem four_le_chromaticNumber_sphereOrthogonalityRel_three :
    (4 : ℕ∞) ≤ chromaticNumber (sphereOrthogonalityRel 3) :=
  Order.add_one_le_of_lt (not_le.mp not_chromaticNumber_sphereOrthogonalityRel_three_le_three)

/-- Ternary sign interpretation mapping `0, 1, 2 : Fin 3` to `-1, 0, 1 : ℤ`. -/
def signCodeToInt : Fin 3 → ℤ | 0 => -1 | 1 => 0 | 2 => 1
/-- Explicit octahedral `Fin 4`-coloring of ternary sign triples `Fin 3 → Fin 3`. -/
def octahedralSignColor (s : Fin 3 → Fin 3) : Fin 4 :=
  match signCodeToInt (s 0), signCodeToInt (s 1), signCodeToInt (s 2) with
  | 1, 1, 1 | -1, -1, -1 | -1, -1, 0 | -1, 0, -1
  | -1, 0, 0 | 1, 0, 0 | 1, 0, 1 | 1, 1, 0 => 0
  | 1, 1, -1 | -1, -1, 1 | -1, 0, 1 | 0, -1, 1
  | 0, 0, -1 | 0, 0, 1 | 0, 1, -1 | 1, 0, -1 => 1
  | 1, -1, 1 | -1, 1, -1 | -1, 1, 0 | 0, -1, 0
  | 0, 1, 0 | 1, -1, 0 => 2
  | _, _, _ => 3

/-- Predicate that a ternary sign triple `s : Fin 3 → Fin 3` is not identically zero (`1`). -/
def IsNonzeroSignTriple (s : Fin 3 → Fin 3) : Prop := ∃ k : Fin 3, s k ≠ 1
lemma isNonzeroSignTriple_def (s : Fin 3 → Fin 3) :
    IsNonzeroSignTriple s = ∃ k : Fin 3, s k ≠ 1 := by rfl
@[simp, grind =] theorem isNonzeroSignTriple_iff {s : Fin 3 → Fin 3} :
    IsNonzeroSignTriple s ↔ ∃ k : Fin 3, s k ≠ 1 := by rfl
/-- Necessary sign-product condition for two vectors in $\mathbb{R}^3$ to have inner product $0$:
either all coordinate products vanish, or there is both a positive and a negative product. -/
def signTripleOrthogonalCompat (s t : Fin 3 → Fin 3) : Prop :=
  (∀ k : Fin 3, signCodeToInt (s k) * signCodeToInt (t k) = 0) ∨
    ((∃ k : Fin 3, signCodeToInt (s k) * signCodeToInt (t k) = 1) ∧
      (∃ k : Fin 3, signCodeToInt (s k) * signCodeToInt (t k) = -1))
lemma signTripleOrthogonalCompat_def (s t : Fin 3 → Fin 3) :
    signTripleOrthogonalCompat s t =
      ((∀ k : Fin 3, signCodeToInt (s k) * signCodeToInt (t k) = 0) ∨
        ((∃ k : Fin 3, signCodeToInt (s k) * signCodeToInt (t k) = 1) ∧
          (∃ k : Fin 3, signCodeToInt (s k) * signCodeToInt (t k) = -1))) := by rfl
@[simp, grind =] theorem signTripleOrthogonalCompat_iff {s t : Fin 3 → Fin 3} :
    signTripleOrthogonalCompat s t ↔
      (∀ k : Fin 3, signCodeToInt (s k) * signCodeToInt (t k) = 0) ∨
        ((∃ k : Fin 3, signCodeToInt (s k) * signCodeToInt (t k) = 1) ∧
          (∃ k : Fin 3, signCodeToInt (s k) * signCodeToInt (t k) = -1)) := by rfl
private instance instDecidableIsNonzeroSignTriple (s : Fin 3 → Fin 3) :
    Decidable (IsNonzeroSignTriple s) := by rw [isNonzeroSignTriple_def]; infer_instance
private instance instDecidableSignTripleOrthogonalCompat (s t : Fin 3 → Fin 3) :
    Decidable (signTripleOrthogonalCompat s t) := by
  rw [signTripleOrthogonalCompat_def]; infer_instance

/-- No two nonzero orthogonality-compatible ternary sign triples share the same color under
`octahedralSignColor`. -/
theorem octahedralSignColor_ne_of_compat {s t : Fin 3 → Fin 3}
    (hs : IsNonzeroSignTriple s) (ht : IsNonzeroSignTriple t)
    (hcompat : signTripleOrthogonalCompat s t) :
    octahedralSignColor s ≠ octahedralSignColor t := by
  have heq : ∀ u : Fin 3 → Fin 3, u = mkFinThree (u 0) (u 1) (u 2) := fun u ↦ by
    ext k; fin_cases k <;> rfl
  have hdec : ∀ (a₀ a₁ a₂ : Fin 3) (q : Fin 3 × Fin 3 × Fin 3),
      IsNonzeroSignTriple (mkFinThree a₀ a₁ a₂) →
      IsNonzeroSignTriple (mkFinThree q.1 q.2.1 q.2.2) →
      signTripleOrthogonalCompat (mkFinThree a₀ a₁ a₂) (mkFinThree q.1 q.2.1 q.2.2) →
      octahedralSignColor (mkFinThree a₀ a₁ a₂) ≠
        octahedralSignColor (mkFinThree q.1 q.2.1 q.2.2) := by
    intro a₀ a₁ a₂; fin_cases a₀ <;> fin_cases a₁ <;> fin_cases a₂ <;> decide
  have hne := hdec (s 0) (s 1) (s 2) (t 0, t 1, t 2) (heq s ▸ hs) (heq t ▸ ht)
    (by rwa [← heq s, ← heq t])
  rwa [← heq s, ← heq t] at hne

/-- Ternary sign code of a real number: `0` if negative, `1` if zero, `2` if positive. -/
noncomputable def realSignCode (r : ℝ) : Fin 3 := by
  classical exact if r < 0 then 0 else if r = 0 then 1 else 2
private lemma realSignCode_eq_one_iff {r : ℝ} : realSignCode r = 1 ↔ r = 0 := by
  classical
  dsimp only [realSignCode]; split_ifs with hlt heq
  · exact ⟨fun h ↦ absurd h (by decide), fun h ↦ absurd h (ne_of_lt hlt)⟩
  · exact ⟨fun _ ↦ heq, fun _ ↦ rfl⟩
  · exact ⟨fun h ↦ absurd h (by decide), fun h ↦ absurd h heq⟩
private lemma mul_signCodeToInt_realSignCode (x y : ℝ) :
    let p := signCodeToInt (realSignCode x) * signCodeToInt (realSignCode y)
    (p = 0 ∧ x * y = 0) ∨ (p = 1 ∧ 0 < x * y) ∨ (p = -1 ∧ x * y < 0) := by
  classical
  have spec : ∀ r : ℝ, (signCodeToInt (realSignCode r) = -1 ∧ r < 0) ∨
      (signCodeToInt (realSignCode r) = 0 ∧ r = 0) ∨
      (signCodeToInt (realSignCode r) = 1 ∧ 0 < r) := fun r ↦ by
    dsimp only [realSignCode]; split_ifs with hlt heq
    · exact Or.inl ⟨rfl, hlt⟩
    · exact Or.inr (Or.inl ⟨rfl, heq⟩)
    · exact Or.inr (Or.inr ⟨rfl, lt_of_le_of_ne (not_lt.mp hlt) (Ne.symm heq)⟩)
  dsimp only
  rcases spec x with ⟨hx, hxlt⟩ | ⟨hx, hx0⟩ | ⟨hx, hxgt⟩ <;>
    rcases spec y with ⟨hy, hylt⟩ | ⟨hy, hy0⟩ | ⟨hy, hygt⟩
  · exact Or.inr (Or.inl ⟨by rw [hx, hy]; norm_num, mul_pos_of_neg_of_neg hxlt hylt⟩)
  · exact Or.inl ⟨by rw [hx, hy]; norm_num, by simp [hy0]⟩
  · exact Or.inr (Or.inr ⟨by rw [hx, hy]; norm_num, mul_neg_of_neg_of_pos hxlt hygt⟩)
  · exact Or.inl ⟨by rw [hx, hy]; norm_num, by simp [hx0]⟩
  · exact Or.inl ⟨by rw [hx, hy]; norm_num, by simp [hx0]⟩
  · exact Or.inl ⟨by rw [hx, hy]; norm_num, by simp [hx0]⟩
  · exact Or.inr (Or.inr ⟨by rw [hx, hy]; norm_num, mul_neg_of_pos_of_neg hxgt hylt⟩)
  · exact Or.inl ⟨by rw [hx, hy]; norm_num, by simp [hy0]⟩
  · exact Or.inr (Or.inl ⟨by rw [hx, hy]; norm_num, mul_pos hxgt hygt⟩)

/-- Ternary coordinate sign triple in `Fin 3 → Fin 3` of a point on $S^2$. -/
noncomputable def signTriple (x : EuclideanUnitSphere 3) : Fin 3 → Fin 3 :=
  fun k ↦ realSignCode (x.1 k)
lemma signTriple_def (x : EuclideanUnitSphere 3) :
    signTriple x = fun k ↦ realSignCode (x.1 k) := by rfl
@[simp, grind =] theorem signTriple_apply (x : EuclideanUnitSphere 3) (k : Fin 3) :
    signTriple x k = realSignCode (x.1 k) := by rfl
/-- Every point of $S^2$ has a nonzero ternary sign triple. -/
theorem isNonzeroSignTriple_signTriple (x : EuclideanUnitSphere 3) :
    IsNonzeroSignTriple (signTriple x) := by
  rw [isNonzeroSignTriple_iff]; by_contra! hall
  have hzero : ∀ k : Fin 3, x.1 k = 0 := fun k ↦ realSignCode_eq_one_iff.mp (by simpa using hall k)
  have hsum := sum_sq_euclideanUnitSphere x; simp [hzero] at hsum
/-- Orthogonal unit vectors on $S^2$ have orthogonality-compatible ternary sign triples. -/
theorem signTripleOrthogonalCompat_of_mem_sphereOrthogonalityRel {x y : EuclideanUnitSphere 3}
    (hxy : (x, y) ∈ sphereOrthogonalityRel 3) :
    signTripleOrthogonalCompat (signTriple x) (signTriple y) := by
  rw [mem_sphereOrthogonalityRel_iff, PiLp.inner_apply, Fin.sum_univ_three] at hxy
  have hsum : x.1 0 * y.1 0 + x.1 1 * y.1 1 + x.1 2 * y.1 2 = 0 := by simpa [mul_comm] using hxy
  rw [signTripleOrthogonalCompat_iff, or_iff_not_imp_right]; intro hnot k
  have hz : ∀ j : Fin 3, x.1 j * y.1 j = 0 →
      signCodeToInt (signTriple x j) * signCodeToInt (signTriple y j) = 0 := fun j hj ↦ by
    rcases mul_signCodeToInt_realSignCode (x.1 j) (y.1 j) with ⟨hp, _⟩ | ⟨_, hpos⟩ | ⟨_, hneg⟩
    · simpa using hp
    · linarith
    · linarith
  have hprod : x.1 0 * y.1 0 = 0 ∧ x.1 1 * y.1 1 = 0 ∧ x.1 2 * y.1 2 = 0 := by
    by_cases hpos_ex : ∃ j : Fin 3,
        signCodeToInt (signTriple x j) * signCodeToInt (signTriple y j) = 1
    · have hnn : ∀ j : Fin 3, 0 ≤ x.1 j * y.1 j := fun j ↦ by
        rcases mul_signCodeToInt_realSignCode (x.1 j) (y.1 j) with ⟨_, h0⟩ | ⟨_, hp⟩ | ⟨hm, _⟩
        · exact h0.symm.le
        · exact hp.le
        · exact absurd ⟨hpos_ex, ⟨j, by simpa using hm⟩⟩ hnot
      have h0 := hnn 0; have h1 := hnn 1; have h2 := hnn 2
      exact ⟨by linarith, by linarith, by linarith⟩
    · have hnp : ∀ j : Fin 3, x.1 j * y.1 j ≤ 0 := fun j ↦ by
        rcases mul_signCodeToInt_realSignCode (x.1 j) (y.1 j) with ⟨_, h0⟩ | ⟨hp, _⟩ | ⟨_, hm⟩
        · exact h0.le
        · exact absurd ⟨j, by simpa using hp⟩ hpos_ex
        · exact hm.le
      have h0 := hnp 0; have h1 := hnp 1; have h2 := hnp 2
      exact ⟨by linarith, by linarith, by linarith⟩
  fin_cases k <;> [exact hz 0 hprod.1; exact hz 1 hprod.2.1; exact hz 2 hprod.2.2]

/-- Explicit proper `Fin 4`-coloring of $(S^2, \perp)$ obtained by pulling back
`octahedralSignColor` along `signTriple`. -/
noncomputable def sphereTwoFourColoring (x : EuclideanUnitSphere 3) : Fin 4 :=
  octahedralSignColor (signTriple x)
lemma sphereTwoFourColoring_def (x : EuclideanUnitSphere 3) :
    sphereTwoFourColoring x = octahedralSignColor (signTriple x) := by rfl
@[simp, grind =] theorem sphereTwoFourColoring_apply (x : EuclideanUnitSphere 3) :
    sphereTwoFourColoring x = octahedralSignColor (signTriple x) := by rfl
/-- `sphereTwoFourColoring` assigns distinct colors in `Fin 4` to every orthogonal pair on $S^2$. -/
theorem sphereTwoFourColoring_ne_of_mem_sphereOrthogonalityRel {x y : EuclideanUnitSphere 3}
    (hxy : (x, y) ∈ sphereOrthogonalityRel 3) :
    sphereTwoFourColoring x ≠ sphereTwoFourColoring y :=
  octahedralSignColor_ne_of_compat (isNonzeroSignTriple_signTriple x)
    (isNonzeroSignTriple_signTriple y)
    (signTripleOrthogonalCompat_of_mem_sphereOrthogonalityRel hxy)
/-- Unrestricted chromatic upper bound $\chi(S^2, \perp) \le 4$. -/
theorem chromaticNumber_sphereOrthogonalityRel_three_le_four :
    chromaticNumber (sphereOrthogonalityRel 3) ≤ (4 : ℕ∞) :=
  chromaticNumber_le_natCast_iff_exists_coloring.mpr
    ⟨sphereTwoFourColoring, fun _ _ ↦ sphereTwoFourColoring_ne_of_mem_sphereOrthogonalityRel⟩
/-- Exact unrestricted chromatic number of the orthogonality graph of $S^2$:
$\chi(S^2, \perp) = 4$. -/
theorem chromaticNumber_sphereOrthogonalityRel_three :
    chromaticNumber (sphereOrthogonalityRel 3) = 4 :=
  le_antisymm chromaticNumber_sphereOrthogonalityRel_three_le_four
    four_le_chromaticNumber_sphereOrthogonalityRel_three
/-- Open chromatic lower bound $4 \le \chi_{\mathrm{op}}(S^2, \perp)$. -/
theorem four_le_openChromaticNumber_sphereOrthogonalityRel_three :
    (4 : ℕ∞) ≤ openChromaticNumber (sphereOrthogonalityRel 3) :=
  chromaticNumber_sphereOrthogonalityRel_three ▸ chromaticNumber_le_openChromaticNumber _

/-! ### 3. Open orthants, rotation invariance, and $\chi_{\mathrm{op}}(S^2, \perp) \le 24$ -/

/-- Open orthant on $S^{n-1}$ indexed by coordinate signs
$\sigma : \mathrm{Fin}\ n \to \mathrm{Bool}$. -/
def sphereOpenOrthant (n : ℕ) (σ : Fin n → Bool) : Set (EuclideanUnitSphere n) :=
  {x | ∀ i : Fin n, if σ i then 0 < x.1 i else x.1 i < 0}
lemma sphereOpenOrthant_def (n : ℕ) (σ : Fin n → Bool) :
    sphereOpenOrthant n σ = {x | ∀ i : Fin n, if σ i then 0 < x.1 i else x.1 i < 0} := by rfl
@[simp, grind =] theorem mem_sphereOpenOrthant_iff {n : ℕ} {σ : Fin n → Bool}
    {x : EuclideanUnitSphere n} :
    x ∈ sphereOpenOrthant n σ ↔ ∀ i : Fin n, if σ i then 0 < x.1 i else x.1 i < 0 := by rfl

/-- Union of the $n$ coordinate great hyperplanes $\{x \in S^{n-1} : \exists i,\, x_i = 0\}$. -/
def sphereCoordGreatCircles (n : ℕ) : Set (EuclideanUnitSphere n) := {x | ∃ i : Fin n, x.1 i = 0}
lemma sphereCoordGreatCircles_def (n : ℕ) :
    sphereCoordGreatCircles n = {x | ∃ i : Fin n, x.1 i = 0} := by rfl
@[simp, grind =] theorem mem_sphereCoordGreatCircles_iff {n : ℕ} {x : EuclideanUnitSphere n} :
    x ∈ sphereCoordGreatCircles n ↔ ∃ i : Fin n, x.1 i = 0 := by rfl

/-- Every open orthant `sphereOpenOrthant n σ` is open in $S^{n-1}$. -/
theorem isOpen_sphereOpenOrthant (n : ℕ) (σ : Fin n → Bool) : IsOpen (sphereOpenOrthant n σ) := by
  have heq : sphereOpenOrthant n σ =
      ⋂ i : Fin n, {x : EuclideanUnitSphere n | if σ i then 0 < x.1 i else x.1 i < 0} := by
    ext x; simp
  rw [heq]; refine isOpen_iInter_of_finite fun i ↦ ?_
  have hc : Continuous (fun x : EuclideanUnitSphere n ↦ x.1 i) :=
    (EuclideanSpace.proj i).continuous.comp continuous_subtype_val
  cases hσ : σ i <;>
    [simpa [hσ] using isOpen_lt hc continuous_const; simpa [hσ] using isOpen_lt continuous_const hc]
/-- Every open orthant belongs to `orthogonalityCov (sphereOrthogonalityRel n)`. -/
theorem sphereOpenOrthant_mem_orthogonalityCov (n : ℕ) (σ : Fin n → Bool) :
    sphereOpenOrthant n σ ∈ orthogonalityCov (sphereOrthogonalityRel n) := by
  refine mem_orthogonalityCov_iff.mpr ⟨isOpen_sphereOpenOrthant n σ, ?_⟩
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact disjoint_left.mpr fun p _ ↦ isEmptyElim p.1
  · refine disjoint_left.mpr fun ⟨x, y⟩ ⟨hx, hy⟩ hxy ↦ ?_
    rw [mem_sphereOrthogonalityRel_iff, PiLp.inner_apply] at hxy
    have hpos : ∀ i : Fin n, 0 < y.1 i * x.1 i := fun i ↦ by
      have hxi := mem_sphereOpenOrthant_iff.mp hx i; have hyi := mem_sphereOpenOrthant_iff.mp hy i
      cases hσ : σ i <;> rw [hσ] at hxi hyi
      · exact mul_pos_of_neg_of_neg (by simpa using hyi) (by simpa using hxi)
      · exact mul_pos (by simpa using hyi) (by simpa using hxi)
    have hsum_pos := Finset.sum_pos (fun i _ ↦ hpos i) ⟨⟨0, hn⟩, Finset.mem_univ _⟩
    have hsum_eq : (∑ i : Fin n, y.1 i * x.1 i) = 0 := by simpa using hxy
    linarith
/-- The $2^n$ open orthants cover the complement of `sphereCoordGreatCircles n` in $S^{n-1}$. -/
theorem iUnion_sphereOpenOrthant_eq_compl_sphereCoordGreatCircles (n : ℕ) :
    (⋃ σ : Fin n → Bool, sphereOpenOrthant n σ) = (sphereCoordGreatCircles n)ᶜ := by
  classical
  ext x
  simp only [mem_iUnion, mem_sphereOpenOrthant_iff, mem_compl_iff, mem_sphereCoordGreatCircles_iff]
  push Not
  refine ⟨fun ⟨σ, hσ⟩ i hxi ↦ ?_, fun hne ↦ ⟨fun i ↦ decide (0 < x.1 i), fun i ↦ ?_⟩⟩
  · have hi := hσ i; cases h : σ i <;> simp [h, hxi] at hi
  · by_cases hpos : 0 < x.1 i <;>
      [simp [hpos]; simp [hpos, lt_of_le_of_ne (not_lt.mp hpos) (hne i)]]

/-- Linear isometric equivalences of $\mathbb{R}^n$ preserve `sphereOrthogonalityRel n` on
`EuclideanUnitSphere n`. -/
theorem unitSphereIsometryEquiv_mem_sphereOrthogonalityRel_iff {n : ℕ}
    (e : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n)) {x y : EuclideanUnitSphere n} :
    (e.unitSphereIsometryEquiv x, e.unitSphereIsometryEquiv y) ∈ sphereOrthogonalityRel n ↔
      (x, y) ∈ sphereOrthogonalityRel n := by
  rw [mem_sphereOrthogonalityRel_iff, mem_sphereOrthogonalityRel_iff,
    LinearIsometryEquiv.coe_unitSphereIsometryEquiv_apply,
    LinearIsometryEquiv.coe_unitSphereIsometryEquiv_apply, e.inner_map_map]
/-- Preimages of orthogonality-free open subsets of $S^{n-1}$ under linear isometric equivalences
remain in `orthogonalityCov (sphereOrthogonalityRel n)`. -/
theorem preimage_unitSphereIsometryEquiv_mem_orthogonalityCov {n : ℕ}
    (e : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n))
    {U : Set (EuclideanUnitSphere n)} (hU : U ∈ orthogonalityCov (sphereOrthogonalityRel n)) :
    e.unitSphereIsometryEquiv ⁻¹' U ∈ orthogonalityCov (sphereOrthogonalityRel n) := by
  obtain ⟨hUo, hUdisj⟩ := mem_orthogonalityCov_iff.mp hU
  exact mem_orthogonalityCov_iff.mpr ⟨hUo.preimage e.unitSphereIsometryEquiv.continuous,
    disjoint_left.mpr fun ⟨_, _⟩ ⟨hx, hy⟩ hxy ↦ disjoint_left.mp hUdisj
      ⟨mem_preimage.mp hx, mem_preimage.mp hy⟩
      ((unitSphereIsometryEquiv_mem_sphereOrthogonalityRel_iff e).mpr hxy)⟩
/-- Images of orthogonality-free open subsets of $S^{n-1}$ under linear isometric equivalences
remain in `orthogonalityCov (sphereOrthogonalityRel n)`. -/
theorem image_unitSphereIsometryEquiv_mem_orthogonalityCov {n : ℕ}
    (e : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n))
    {U : Set (EuclideanUnitSphere n)} (hU : U ∈ orthogonalityCov (sphereOrthogonalityRel n)) :
    e.unitSphereIsometryEquiv '' U ∈ orthogonalityCov (sphereOrthogonalityRel n) := by
  have heq : e.unitSphereIsometryEquiv '' U = e.symm.unitSphereIsometryEquiv ⁻¹' U := by
    rw [← LinearIsometryEquiv.unitSphereIsometryEquiv_symm]
    exact e.unitSphereIsometryEquiv.toEquiv.image_eq_preimage_symm U
  rw [heq]; exact preimage_unitSphereIsometryEquiv_mem_orthogonalityCov e.symm hU

/-- Three explicit rational orthonormal frames of $\mathbb{R}^3$ whose coordinate zero loci on
$S^2$ have empty triple intersection. -/
noncomputable def sphereThreeFrameVec (m i : Fin 3) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 <| match m, i with
    | 0, 0 => mkFinThree 1 0 0
    | 0, 1 => mkFinThree 0 1 0
    | 0, 2 => mkFinThree 0 0 1
    | 1, 0 => mkFinThree (3 / 7) (2 / 7) (6 / 7)
    | 1, 1 => mkFinThree (6 / 7) (-3 / 7) (-2 / 7)
    | 1, 2 => mkFinThree (2 / 7) (6 / 7) (-3 / 7)
    | 2, 0 => mkFinThree (7 / 9) (4 / 9) (4 / 9)
    | 2, 1 => mkFinThree (4 / 9) (1 / 9) (-8 / 9)
    | 2, 2 => mkFinThree (-4 / 9) (8 / 9) (-1 / 9)
/-- Each of the three rational frames `sphereThreeFrameVec m` is orthonormal in $\mathbb{R}^3$. -/
theorem orthonormal_sphereThreeFrameVec (m : Fin 3) : Orthonormal ℝ (sphereThreeFrameVec m) := by
  rw [orthonormal_iff_ite]; intro i j
  fin_cases m <;> fin_cases i <;> fin_cases j <;>
    simp only [sphereThreeFrameVec, mkFinThree, PiLp.inner_apply, Fin.sum_univ_three,
      RCLike.inner_apply, conj_trivial] <;> norm_num
private noncomputable def sphereThreeOrthonormalBasis (m : Fin 3) :
    OrthonormalBasis (Fin 3) ℝ (EuclideanSpace ℝ (Fin 3)) :=
  (basisOfOrthonormalOfCardEqFinrank (orthonormal_sphereThreeFrameVec m)
    (by simp)).toOrthonormalBasis
    (by rw [coe_basisOfOrthonormalOfCardEqFinrank]; exact orthonormal_sphereThreeFrameVec m)

/-- Orthogonal transformation of $\mathbb{R}^3$ taking coordinates with respect to the $m$-th
rational orthonormal frame `sphereThreeFrameVec m`. -/
noncomputable def sphereThreeRotation (m : Fin 3) :
    EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3) := (sphereThreeOrthonormalBasis m).repr
@[simp, grind =] theorem sphereThreeRotation_apply_coord (m : Fin 3)
    (x : EuclideanSpace ℝ (Fin 3)) (i : Fin 3) :
    sphereThreeRotation m x i = ⟪sphereThreeFrameVec m i, x⟫_ℝ := by
  rw [sphereThreeRotation, OrthonormalBasis.repr_apply_apply]; simp [sphereThreeOrthonormalBasis]
/-- The $0$-th orthogonal transformation `sphereThreeRotation 0` acts as the identity on
$\mathbb{R}^3$. -/
theorem sphereThreeRotation_zero_apply (x : EuclideanSpace ℝ (Fin 3)) :
    sphereThreeRotation 0 x = x := by
  ext i; rw [sphereThreeRotation_apply_coord, PiLp.inner_apply, Fin.sum_univ_three]
  fin_cases i <;> simp [sphereThreeFrameVec, mkFinThree]

private lemma eq_zero_of_three_frame_equations (i j k : Fin 3) {x₀ x₁ x₂ : ℝ}
    (h0 : (match i with | 0 => x₀ | 1 => x₁ | 2 => x₂) = 0)
    (h1 : ⟪sphereThreeFrameVec 1 j, WithLp.toLp 2 (mkFinThree x₀ x₁ x₂)⟫_ℝ = 0)
    (h2 : ⟪sphereThreeFrameVec 2 k, WithLp.toLp 2 (mkFinThree x₀ x₁ x₂)⟫_ℝ = 0) :
    x₀ = 0 ∧ x₁ = 0 ∧ x₂ = 0 := by
  fin_cases i <;> fin_cases j <;> fin_cases k <;>
    simp only [sphereThreeFrameVec, mkFinThree, PiLp.inner_apply, Fin.sum_univ_three,
      RCLike.inner_apply, conj_trivial] at h0 h1 h2 <;>
    refine ⟨by linarith, by linarith, by linarith⟩
/-- The coordinate great-circle locus `sphereCoordGreatCircles 3` and its preimages under
`sphereThreeRotation 1` and `sphereThreeRotation 2` have empty triple intersection on $S^2$. -/
theorem inter_preimage_sphereCoordGreatCircles_eq_empty :
    sphereCoordGreatCircles 3 ∩
      ((sphereThreeRotation 1).unitSphereIsometryEquiv ⁻¹' sphereCoordGreatCircles 3) ∩
      ((sphereThreeRotation 2).unitSphereIsometryEquiv ⁻¹' sphereCoordGreatCircles 3) = ∅ := by
  ext x
  simp only [mem_inter_iff, mem_preimage, mem_sphereCoordGreatCircles_iff,
    LinearIsometryEquiv.coe_unitSphereIsometryEquiv_apply, sphereThreeRotation_apply_coord,
    mem_empty_iff_false, iff_false]
  rintro ⟨⟨⟨i, hi⟩, ⟨j, hj⟩⟩, ⟨k, hk⟩⟩
  have hvec : x.1 = WithLp.toLp 2 (mkFinThree (x.1 0) (x.1 1) (x.1 2)) := by
    ext idx; fin_cases idx <;> rfl
  have hi' : (match i with | 0 => x.1 0 | 1 => x.1 1 | 2 => x.1 2) = 0 := by
    fin_cases i <;> exact hi
  rw [hvec] at hj hk
  obtain ⟨hx0, hx1, hx2⟩ := eq_zero_of_three_frame_equations i j k hi' hj hk
  have hsum := sum_sq_euclideanUnitSphere x; rw [Fin.sum_univ_three, hx0, hx1, hx2] at hsum
  norm_num at hsum

private noncomputable def sphereTwoOpenCoverSet (p : Fin 3 × (Fin 3 → Bool)) :
    Set (EuclideanUnitSphere 3) :=
  (sphereThreeRotation p.1).unitSphereIsometryEquiv ⁻¹' sphereOpenOrthant 3 p.2
/-- Explicit $24$-set open cover of $S^2$ by orthogonality-free rotated open octants. -/
noncomputable def sphereTwoOpenCover24 : Set (Set (EuclideanUnitSphere 3)) :=
  range sphereTwoOpenCoverSet
/-- Every member of `sphereTwoOpenCover24` is open and orthogonality-free on $S^2$. -/
theorem sphereTwoOpenCover24_subset_orthogonalityCov :
    sphereTwoOpenCover24 ⊆ orthogonalityCov (sphereOrthogonalityRel 3) := fun _ ⟨p, hp⟩ ↦
  hp ▸ preimage_unitSphereIsometryEquiv_mem_orthogonalityCov (sphereThreeRotation p.1)
    (sphereOpenOrthant_mem_orthogonalityCov 3 p.2)
/-- The $24$ rotated open octants in `sphereTwoOpenCover24` cover $S^2$. -/
theorem sUnion_sphereTwoOpenCover24_eq_univ : ⋃₀ sphereTwoOpenCover24 = Set.univ := by
  refine eq_univ_iff_forall.mpr fun x ↦ ?_
  have hex : ∃ m : Fin 3,
      (sphereThreeRotation m).unitSphereIsometryEquiv x ∉ sphereCoordGreatCircles 3 := by
    by_contra! hall
    have heq : (sphereThreeRotation 0).unitSphereIsometryEquiv x = x := by
      ext1; rw [LinearIsometryEquiv.coe_unitSphereIsometryEquiv_apply]
      exact sphereThreeRotation_zero_apply x.1
    have hmem : x ∈ (∅ : Set (EuclideanUnitSphere 3)) := by
      rw [← inter_preimage_sphereCoordGreatCircles_eq_empty]
      exact ⟨⟨by simpa [heq] using hall 0, hall 1⟩, hall 2⟩
    exact hmem
  obtain ⟨m, hm⟩ := hex
  rw [← mem_compl_iff, ← iUnion_sphereOpenOrthant_eq_compl_sphereCoordGreatCircles,
    mem_iUnion] at hm
  obtain ⟨σ, hσ⟩ := hm
  exact mem_sUnion.mpr ⟨sphereTwoOpenCoverSet (m, σ), ⟨(m, σ), rfl⟩, hσ⟩
/-- The family `sphereTwoOpenCover24` has extended cardinality at most $24$. -/
theorem encard_sphereTwoOpenCover24_le : sphereTwoOpenCover24.encard ≤ (24 : ℕ∞) := by
  calc sphereTwoOpenCover24.encard
      = (sphereTwoOpenCoverSet '' univ).encard := by rw [sphereTwoOpenCover24, image_univ]
    _ ≤ (univ : Set (Fin 3 × (Fin 3 → Bool))).encard := encard_image_le _ _
    _ = (24 : ℕ∞) := by rw [encard_univ, ENat.card_eq_coe_fintype_card]; decide
/-- Open chromatic upper bound $\chi_{\mathrm{op}}(S^2, \perp) \le 24$. -/
theorem openChromaticNumber_sphereOrthogonalityRel_three_le :
    openChromaticNumber (sphereOrthogonalityRel 3) ≤ 24 :=
  openChromaticNumber_le_natCast_iff.mpr
    ⟨sphereTwoOpenCover24, sphereTwoOpenCover24_subset_orthogonalityCov,
      sUnion_sphereTwoOpenCover24_eq_univ, encard_sphereTwoOpenCover24_le⟩
/-- Combined chromatic summary on $S^2$:
$4 = \chi(S^2, \perp) \le \chi_{\mathrm{op}}(S^2, \perp) \le 24$. -/
theorem sphere_three_chromatic_bounds :
    chromaticNumber (sphereOrthogonalityRel 3) = 4 ∧
      (4 : ℕ∞) ≤ openChromaticNumber (sphereOrthogonalityRel 3) ∧
      openChromaticNumber (sphereOrthogonalityRel 3) ≤ 24 :=
  ⟨chromaticNumber_sphereOrthogonalityRel_three,
    four_le_openChromaticNumber_sphereOrthogonalityRel_three,
    openChromaticNumber_sphereOrthogonalityRel_three_le⟩

end Papers.arxiv_2608_13320

end
