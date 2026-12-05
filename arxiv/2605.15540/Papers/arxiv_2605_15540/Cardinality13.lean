module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhipeng Xu, "Three Quantum Latin Squares of
   Order 6 with Cardinalities 13, 15, and 17", arXiv:2605.15540,
   https://arxiv.org/abs/2605.15540. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_15540.Preliminaries
public import Mathlib.Analysis.InnerProductSpace.Orthogonal

import Mathlib.Tactic.FinCases

/-!
# Section 2: A QLS(6) of Cardinality 13

Formalization of Section 2 ("A QLS(6) of cardinality 13") of Zhipeng Xu, "Three Quantum Latin
Squares of Order 6 with Cardinalities 13, 15, and 17" (`arXiv:2605.15540`).

The construction decomposes `\mathbb{C}^6 = U \oplus V` into the orthogonal four-dimensional and
two-dimensional coordinate subspaces `subspaceU` and `subspaceV`, builds three orthonormal bases
`basisU0`, `basisU1`, `basisU2` of `subspaceU` via iterated `2 × 2` Hadamard rotations and two
orthonormal bases `basisV0`, `basisV1` of `subspaceV`, assembles the `6 × 6` array `phi13Array` so
that every row and column is a direct-sum union `B_i \cup S_j`, and proves that `phi13` is a
quantum Latin square of order `6` with exact cardinality `13`.

## Main declarations

- `subspaceU`, `subspaceU_def`, `subspaceV`, `subspaceV_def`, `subspaceU_orthogonal_subspaceV`,
  `subspaceU_disjoint_subspaceV`, `subspaceU_sup_subspaceV_eq_top`, `mem_subspaceU_support`,
  `mem_subspaceV_support`: orthogonal `4 + 2` direct-sum decomposition of `EuclideanSpace ℂ (Fin 6)`
  and coordinate-support characterizations.
- `vecA`, `vecB`, `vecC`, `vecD`, `vecE`, `vecV`, `vecF`, `vecG`, `vecH`, `vecR`, `vecX`, `vecY`,
  `vecZ`, `vecW` (together with `*_def`, `*_eq_vec6`, `*_mem_subspaceU`, `*_mem_subspaceV`):
  the fourteen unit vectors of the construction, their explicit coordinate representations, and
  their subspace memberships.
- `basisU0`, `basisU1`, `basisU2`, `basisV0`, `basisV1` (with `*_def`, `orthonormal_*`,
  `span_*_eq`): the three orthonormal bases of `subspaceU` and two orthonormal bases of `subspaceV`.
- `phi13Array`, `phi13Array_def`, `orthonormal_phi13Array_row`, `orthonormal_phi13Array_col`,
  `isQLS_phi13Array`, `phi13`, `phi13_apply`, `vec13List`, `vec13List_def`,
  `pairwise_not_phaseSim_vec13List`, `phi13_card`, `exists_qls6_card_13`: the `6 × 6` array, proof
  that it forms a `\mathrm{QLS}(6)`, pairwise global-phase separation of its `13` distinct
  vectors, and proof that `qlsCard phi13 = 13`.

## Source correspondence

- `arXiv:2605.15540`, Section 2 (`A QLS(6) of cardinality 13`):
  - Direct-sum decomposition `\C^6 = U \oplus V`: `subspaceU`, `subspaceV`,
    `subspaceU_orthogonal_subspaceV`, `subspaceU_sup_subspaceV_eq_top`.
  - Vectors `a, b, c, d, e, v, f, g, h, r \in U` and `x, y, z, w \in V` and their coordinate forms:
    `vecA`..`vecW`, `vecA_eq_vec6`..`vecW_eq_vec6`, `vecA_mem_subspaceU`..`vecW_mem_subspaceV`.
  - Orthonormal bases `B_0, B_1, B_2` of `U` and `S_0, S_1` of `V`: `basisU0`, `basisU1`,
    `basisU2`, `basisV0`, `basisV1`, `orthonormal_basisU0`..`orthonormal_basisV1`,
    `span_basisU0_eq`..`span_basisV1_eq`.
  - Array `\Phi_{13}` and Proposition 1 (`\Phi_{13}` is a `\QLS(6)` with cardinality `13`):
    `phi13Array`, `isQLS_phi13Array`, `phi13`, `phi13_card`, `exists_qls6_card_13`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2605_15540

open PaperLib
open PaperLib.QuantumLatinSquare

/-! ### Orthogonal direct-sum subspaces `U` and `V` -/

section Subspaces

/-- The four-dimensional subspace `U = \mathrm{span}\{\ket{0}, \ket{1}, \ket{2}, \ket{3}\}` of
`EuclideanSpace ℂ (Fin 6)`. -/
noncomputable def subspaceU : Submodule ℂ (EuclideanSpace ℂ (Fin 6)) :=
  Submodule.span ℂ {ket6 0, ket6 1, ket6 2, ket6 3}

/-- Definitional unfolding of `subspaceU`. -/
lemma subspaceU_def :
    subspaceU = Submodule.span ℂ {ket6 0, ket6 1, ket6 2, ket6 3} :=
  rfl

/-- The two-dimensional subspace `V = \mathrm{span}\{\ket{4}, \ket{5}\}` of
`EuclideanSpace ℂ (Fin 6)`. -/
noncomputable def subspaceV : Submodule ℂ (EuclideanSpace ℂ (Fin 6)) :=
  Submodule.span ℂ {ket6 4, ket6 5}

/-- Definitional unfolding of `subspaceV`. -/
lemma subspaceV_def :
    subspaceV = Submodule.span ℂ {ket6 4, ket6 5} :=
  rfl

/-- The subspaces `subspaceU` and `subspaceV` are orthogonal. -/
theorem subspaceU_orthogonal_subspaceV : subspaceU ⟂ subspaceV := by
  rw [subspaceU_def, subspaceV_def, Submodule.isOrtho_span]
  intro u hu v hv
  rcases hu with rfl | rfl | rfl | rfl <;> rcases hv with rfl | rfl <;> simp [inner_ket6]

/-- The subspaces `subspaceU` and `subspaceV` have trivial intersection (`Disjoint`). -/
theorem subspaceU_disjoint_subspaceV : Disjoint subspaceU subspaceV :=
  subspaceU_orthogonal_subspaceV.disjoint

/-- The subspaces `subspaceU` and `subspaceV` span the full space `EuclideanSpace ℂ (Fin 6)`. -/
theorem subspaceU_sup_subspaceV_eq_top : subspaceU ⊔ subspaceV = ⊤ := by
  have hket : Orthonormal ℂ ket6 := orthonormal_iff_ite.mpr inner_ket6
  have hrange : ({ket6 0, ket6 1, ket6 2, ket6 3} ∪ {ket6 4, ket6 5} :
      Set (EuclideanSpace ℂ (Fin 6))) = Set.range ket6 := by
    ext x
    simp only [Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_range]
    constructor
    · rintro ((rfl | rfl | rfl | rfl) | (rfl | rfl)) <;> exact ⟨_, rfl⟩
    · rintro ⟨k, rfl⟩
      fin_cases k <;> simp
  rw [subspaceU_def, subspaceV_def, ← Submodule.span_union, hrange, orthonormal_span_eq_top hket]

/-- Every vector in `subspaceU` vanishes at coordinates outside `{0, 1, 2, 3}`. -/
theorem mem_subspaceU_support {u : EuclideanSpace ℂ (Fin 6)} (hu : u ∈ subspaceU)
    {k : Fin 6} (hk : k ∉ ({0, 1, 2, 3} : Finset (Fin 6))) : u k = 0 := by
  rw [subspaceU_def] at hu
  induction hu using Submodule.span_induction with
  | mem x hx =>
    rcases hx with rfl | rfl | rfl | rfl <;> fin_cases k <;> simp_all [ket6_apply]
  | zero => simp
  | add x y _ _ hx hy => simp [PiLp.add_apply, hx, hy]
  | smul c x _ hx => simp [PiLp.smul_apply, hx]

/-- Every vector in `subspaceV` vanishes at coordinates outside `{4, 5}`. -/
theorem mem_subspaceV_support {v : EuclideanSpace ℂ (Fin 6)} (hv : v ∈ subspaceV)
    {k : Fin 6} (hk : k ∉ ({4, 5} : Finset (Fin 6))) : v k = 0 := by
  rw [subspaceV_def] at hv
  induction hv using Submodule.span_induction with
  | mem x hx =>
    rcases hx with rfl | rfl <;> fin_cases k <;> simp_all [ket6_apply]
  | zero => simp
  | add x y _ _ hx hy => simp [PiLp.add_apply, hx, hy]
  | smul c x _ hx => simp [PiLp.smul_apply, hx]

end Subspaces

/-! ### The fourteen construction vectors, coordinates, and subspace memberships -/

section Vectors

/-- The computational basis vector `\ket{0}` in `U`. -/
noncomputable def vecA : EuclideanSpace ℂ (Fin 6) :=
  ket6 0

/-- Definitional unfolding of `vecA`. -/
lemma vecA_def : vecA = ket6 0 :=
  rfl

/-- The computational basis vector `\ket{1}` in `U`. -/
noncomputable def vecB : EuclideanSpace ℂ (Fin 6) :=
  ket6 1

/-- Definitional unfolding of `vecB`. -/
lemma vecB_def : vecB = ket6 1 :=
  rfl

/-- The computational basis vector `\ket{2}` in `U`. -/
noncomputable def vecC : EuclideanSpace ℂ (Fin 6) :=
  ket6 2

/-- Definitional unfolding of `vecC`. -/
lemma vecC_def : vecC = ket6 2 :=
  rfl

/-- The computational basis vector `\ket{3}` in `U`. -/
noncomputable def vecD : EuclideanSpace ℂ (Fin 6) :=
  ket6 3

/-- Definitional unfolding of `vecD`. -/
lemma vecD_def : vecD = ket6 3 :=
  rfl

/-- The Hadamard sum vector `(c + d) / \sqrt{2}` in `U`. -/
noncomputable def vecE : EuclideanSpace ℂ (Fin 6) :=
  ((1 / Real.sqrt 2 : ℝ) : ℂ) • (vecC + vecD)

/-- Definitional unfolding of `vecE`. -/
lemma vecE_def : vecE = ((1 / Real.sqrt 2 : ℝ) : ℂ) • (vecC + vecD) :=
  rfl

/-- The Hadamard difference vector `(c - d) / \sqrt{2}` in `U`. -/
noncomputable def vecV : EuclideanSpace ℂ (Fin 6) :=
  ((1 / Real.sqrt 2 : ℝ) : ℂ) • (vecC - vecD)

/-- Definitional unfolding of `vecV`. -/
lemma vecV_def : vecV = ((1 / Real.sqrt 2 : ℝ) : ℂ) • (vecC - vecD) :=
  rfl

/-- The iterated Hadamard vector `(b + v) / \sqrt{2}` in `U`. -/
noncomputable def vecF : EuclideanSpace ℂ (Fin 6) :=
  ((1 / Real.sqrt 2 : ℝ) : ℂ) • (vecB + vecV)

/-- Definitional unfolding of `vecF`. -/
lemma vecF_def : vecF = ((1 / Real.sqrt 2 : ℝ) : ℂ) • (vecB + vecV) :=
  rfl

/-- The iterated Hadamard vector `(b - v) / \sqrt{2}` in `U`. -/
noncomputable def vecG : EuclideanSpace ℂ (Fin 6) :=
  ((1 / Real.sqrt 2 : ℝ) : ℂ) • (vecB - vecV)

/-- Definitional unfolding of `vecG`. -/
lemma vecG_def : vecG = ((1 / Real.sqrt 2 : ℝ) : ℂ) • (vecB - vecV) :=
  rfl

/-- The iterated Hadamard vector `(a + v) / \sqrt{2}` in `U`. -/
noncomputable def vecH : EuclideanSpace ℂ (Fin 6) :=
  ((1 / Real.sqrt 2 : ℝ) : ℂ) • (vecA + vecV)

/-- Definitional unfolding of `vecH`. -/
lemma vecH_def : vecH = ((1 / Real.sqrt 2 : ℝ) : ℂ) • (vecA + vecV) :=
  rfl

/-- The iterated Hadamard vector `(a - v) / \sqrt{2}` in `U`. -/
noncomputable def vecR : EuclideanSpace ℂ (Fin 6) :=
  ((1 / Real.sqrt 2 : ℝ) : ℂ) • (vecA - vecV)

/-- Definitional unfolding of `vecR`. -/
lemma vecR_def : vecR = ((1 / Real.sqrt 2 : ℝ) : ℂ) • (vecA - vecV) :=
  rfl

/-- The computational basis vector `\ket{4}` in `V`. -/
noncomputable def vecX : EuclideanSpace ℂ (Fin 6) :=
  ket6 4

/-- Definitional unfolding of `vecX`. -/
lemma vecX_def : vecX = ket6 4 :=
  rfl

/-- The computational basis vector `\ket{5}` in `V`. -/
noncomputable def vecY : EuclideanSpace ℂ (Fin 6) :=
  ket6 5

/-- Definitional unfolding of `vecY`. -/
lemma vecY_def : vecY = ket6 5 :=
  rfl

/-- The Hadamard sum vector `(x + y) / \sqrt{2}` in `V`. -/
noncomputable def vecZ : EuclideanSpace ℂ (Fin 6) :=
  ((1 / Real.sqrt 2 : ℝ) : ℂ) • (vecX + vecY)

/-- Definitional unfolding of `vecZ`. -/
lemma vecZ_def : vecZ = ((1 / Real.sqrt 2 : ℝ) : ℂ) • (vecX + vecY) :=
  rfl

/-- The Hadamard difference vector `(x - y) / \sqrt{2}` in `V`. -/
noncomputable def vecW : EuclideanSpace ℂ (Fin 6) :=
  ((1 / Real.sqrt 2 : ℝ) : ℂ) • (vecX - vecY)

/-- Definitional unfolding of `vecW`. -/
lemma vecW_def : vecW = ((1 / Real.sqrt 2 : ℝ) : ℂ) • (vecX - vecY) :=
  rfl

private lemma eq_vec6 (u : EuclideanSpace ℂ (Fin 6)) :
    u = vec6 (u 0) (u 1) (u 2) (u 3) (u 4) (u 5) := by
  ext k
  fin_cases k <;> simp [vec6_apply]

private lemma inv_sqrt2_mul_self :
    (Real.sqrt 2 : ℂ)⁻¹ * (Real.sqrt 2 : ℂ)⁻¹ = 1 / 2 := by
  rw [← sq, inv_pow, ← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]
  norm_num

/-- Coordinate form of `vecA` in the computational basis. -/
theorem vecA_eq_vec6 : vecA = vec6 1 0 0 0 0 0 := by
  rw [eq_vec6 vecA, vec6_eq_iff]
  simp [vecA_def, ket6_apply]

/-- Coordinate form of `vecB` in the computational basis. -/
theorem vecB_eq_vec6 : vecB = vec6 0 1 0 0 0 0 := by
  rw [eq_vec6 vecB, vec6_eq_iff]
  simp [vecB_def, ket6_apply]

/-- Coordinate form of `vecC` in the computational basis. -/
theorem vecC_eq_vec6 : vecC = vec6 0 0 1 0 0 0 := by
  rw [eq_vec6 vecC, vec6_eq_iff]
  simp [vecC_def, ket6_apply]

/-- Coordinate form of `vecD` in the computational basis. -/
theorem vecD_eq_vec6 : vecD = vec6 0 0 0 1 0 0 := by
  rw [eq_vec6 vecD, vec6_eq_iff]
  simp [vecD_def, ket6_apply]

/-- Coordinate form of `vecE` in the computational basis. -/
theorem vecE_eq_vec6 :
    vecE = vec6 0 0 ((1 / Real.sqrt 2 : ℝ) : ℂ) ((1 / Real.sqrt 2 : ℝ) : ℂ) 0 0 := by
  rw [eq_vec6 vecE, vec6_eq_iff]
  simp [vecE_def, vecC_def, vecD_def, PiLp.add_apply, PiLp.smul_apply, ket6_apply]

/-- Coordinate form of `vecV` in the computational basis. -/
theorem vecV_eq_vec6 :
    vecV = vec6 0 0 ((1 / Real.sqrt 2 : ℝ) : ℂ) (-((1 / Real.sqrt 2 : ℝ) : ℂ)) 0 0 := by
  rw [eq_vec6 vecV, vec6_eq_iff]
  simp [vecV_def, vecC_def, vecD_def, PiLp.sub_apply, PiLp.smul_apply, ket6_apply]

/-- Coordinate form of `vecF` in the computational basis. -/
theorem vecF_eq_vec6 :
    vecF = vec6 0 ((1 / Real.sqrt 2 : ℝ) : ℂ) (1 / 2) (-(1 / 2)) 0 0 := by
  rw [eq_vec6 vecF, vec6_eq_iff]
  simp [vecF_def, vecB_eq_vec6, vecV_eq_vec6, PiLp.add_apply, PiLp.smul_apply,
    inv_sqrt2_mul_self]

/-- Coordinate form of `vecG` in the computational basis. -/
theorem vecG_eq_vec6 :
    vecG = vec6 0 ((1 / Real.sqrt 2 : ℝ) : ℂ) (-(1 / 2)) (1 / 2) 0 0 := by
  rw [eq_vec6 vecG, vec6_eq_iff]
  simp [vecG_def, vecB_eq_vec6, vecV_eq_vec6, PiLp.sub_apply, PiLp.smul_apply,
    inv_sqrt2_mul_self]

/-- Coordinate form of `vecH` in the computational basis. -/
theorem vecH_eq_vec6 :
    vecH = vec6 ((1 / Real.sqrt 2 : ℝ) : ℂ) 0 (1 / 2) (-(1 / 2)) 0 0 := by
  rw [eq_vec6 vecH, vec6_eq_iff]
  simp [vecH_def, vecA_eq_vec6, vecV_eq_vec6, PiLp.add_apply, PiLp.smul_apply,
    inv_sqrt2_mul_self]

/-- Coordinate form of `vecR` in the computational basis. -/
theorem vecR_eq_vec6 :
    vecR = vec6 ((1 / Real.sqrt 2 : ℝ) : ℂ) 0 (-(1 / 2)) (1 / 2) 0 0 := by
  rw [eq_vec6 vecR, vec6_eq_iff]
  simp [vecR_def, vecA_eq_vec6, vecV_eq_vec6, PiLp.sub_apply, PiLp.smul_apply,
    inv_sqrt2_mul_self]

/-- Coordinate form of `vecX` in the computational basis. -/
theorem vecX_eq_vec6 : vecX = vec6 0 0 0 0 1 0 := by
  rw [eq_vec6 vecX, vec6_eq_iff]
  simp [vecX_def, ket6_apply]

/-- Coordinate form of `vecY` in the computational basis. -/
theorem vecY_eq_vec6 : vecY = vec6 0 0 0 0 0 1 := by
  rw [eq_vec6 vecY, vec6_eq_iff]
  simp [vecY_def, ket6_apply]

/-- Coordinate form of `vecZ` in the computational basis. -/
theorem vecZ_eq_vec6 :
    vecZ = vec6 0 0 0 0 ((1 / Real.sqrt 2 : ℝ) : ℂ) ((1 / Real.sqrt 2 : ℝ) : ℂ) := by
  rw [eq_vec6 vecZ, vec6_eq_iff]
  simp [vecZ_def, vecX_def, vecY_def, PiLp.add_apply, PiLp.smul_apply, ket6_apply]

/-- Coordinate form of `vecW` in the computational basis. -/
theorem vecW_eq_vec6 :
    vecW = vec6 0 0 0 0 ((1 / Real.sqrt 2 : ℝ) : ℂ) (-((1 / Real.sqrt 2 : ℝ) : ℂ)) := by
  rw [eq_vec6 vecW, vec6_eq_iff]
  simp [vecW_def, vecX_def, vecY_def, PiLp.sub_apply, PiLp.smul_apply, ket6_apply]

/-- The vector `vecA` belongs to `subspaceU`. -/
theorem vecA_mem_subspaceU : vecA ∈ subspaceU :=
  Submodule.subset_span (by simp [vecA_def])

/-- The vector `vecB` belongs to `subspaceU`. -/
theorem vecB_mem_subspaceU : vecB ∈ subspaceU :=
  Submodule.subset_span (by simp [vecB_def])

/-- The vector `vecC` belongs to `subspaceU`. -/
theorem vecC_mem_subspaceU : vecC ∈ subspaceU :=
  Submodule.subset_span (by simp [vecC_def])

/-- The vector `vecD` belongs to `subspaceU`. -/
theorem vecD_mem_subspaceU : vecD ∈ subspaceU :=
  Submodule.subset_span (by simp [vecD_def])

/-- The vector `vecE` belongs to `subspaceU`. -/
theorem vecE_mem_subspaceU : vecE ∈ subspaceU :=
  Submodule.smul_mem _ _ (Submodule.add_mem _ vecC_mem_subspaceU vecD_mem_subspaceU)

/-- The vector `vecV` belongs to `subspaceU`. -/
theorem vecV_mem_subspaceU : vecV ∈ subspaceU :=
  Submodule.smul_mem _ _ (Submodule.sub_mem _ vecC_mem_subspaceU vecD_mem_subspaceU)

/-- The vector `vecF` belongs to `subspaceU`. -/
theorem vecF_mem_subspaceU : vecF ∈ subspaceU :=
  Submodule.smul_mem _ _ (Submodule.add_mem _ vecB_mem_subspaceU vecV_mem_subspaceU)

/-- The vector `vecG` belongs to `subspaceU`. -/
theorem vecG_mem_subspaceU : vecG ∈ subspaceU :=
  Submodule.smul_mem _ _ (Submodule.sub_mem _ vecB_mem_subspaceU vecV_mem_subspaceU)

/-- The vector `vecH` belongs to `subspaceU`. -/
theorem vecH_mem_subspaceU : vecH ∈ subspaceU :=
  Submodule.smul_mem _ _ (Submodule.add_mem _ vecA_mem_subspaceU vecV_mem_subspaceU)

/-- The vector `vecR` belongs to `subspaceU`. -/
theorem vecR_mem_subspaceU : vecR ∈ subspaceU :=
  Submodule.smul_mem _ _ (Submodule.sub_mem _ vecA_mem_subspaceU vecV_mem_subspaceU)

/-- The vector `vecX` belongs to `subspaceV`. -/
theorem vecX_mem_subspaceV : vecX ∈ subspaceV :=
  Submodule.subset_span (by simp [vecX_def])

/-- The vector `vecY` belongs to `subspaceV`. -/
theorem vecY_mem_subspaceV : vecY ∈ subspaceV :=
  Submodule.subset_span (by simp [vecY_def])

/-- The vector `vecZ` belongs to `subspaceV`. -/
theorem vecZ_mem_subspaceV : vecZ ∈ subspaceV :=
  Submodule.smul_mem _ _ (Submodule.add_mem _ vecX_mem_subspaceV vecY_mem_subspaceV)

/-- The vector `vecW` belongs to `subspaceV`. -/
theorem vecW_mem_subspaceV : vecW ∈ subspaceV :=
  Submodule.smul_mem _ _ (Submodule.sub_mem _ vecX_mem_subspaceV vecY_mem_subspaceV)

end Vectors

/-! ### Orthonormal bases of `subspaceU` and `subspaceV` -/

section SubspaceBases

/-- The computational orthonormal basis `B_0 = (a, b, c, d)` of `subspaceU`. -/
noncomputable def basisU0 : Fin 4 → EuclideanSpace ℂ (Fin 6) :=
  ![vecA, vecB, vecC, vecD]

/-- Definitional unfolding of `basisU0`. -/
lemma basisU0_def : basisU0 = ![vecA, vecB, vecC, vecD] :=
  rfl

/-- The iterated Hadamard orthonormal basis `B_1 = (a, e, f, g)` of `subspaceU`. -/
noncomputable def basisU1 : Fin 4 → EuclideanSpace ℂ (Fin 6) :=
  ![vecA, vecE, vecF, vecG]

/-- Definitional unfolding of `basisU1`. -/
lemma basisU1_def : basisU1 = ![vecA, vecE, vecF, vecG] :=
  rfl

/-- The iterated Hadamard orthonormal basis `B_2 = (b, e, h, r)` of `subspaceU`. -/
noncomputable def basisU2 : Fin 4 → EuclideanSpace ℂ (Fin 6) :=
  ![vecB, vecE, vecH, vecR]

/-- Definitional unfolding of `basisU2`. -/
lemma basisU2_def : basisU2 = ![vecB, vecE, vecH, vecR] :=
  rfl

/-- The computational orthonormal basis `S_0 = (x, y)` of `subspaceV`. -/
noncomputable def basisV0 : Fin 2 → EuclideanSpace ℂ (Fin 6) :=
  ![vecX, vecY]

/-- Definitional unfolding of `basisV0`. -/
lemma basisV0_def : basisV0 = ![vecX, vecY] :=
  rfl

/-- The Hadamard orthonormal basis `S_1 = (z, w)` of `subspaceV`. -/
noncomputable def basisV1 : Fin 2 → EuclideanSpace ℂ (Fin 6) :=
  ![vecZ, vecW]

/-- Definitional unfolding of `basisV1`. -/
lemma basisV1_def : basisV1 = ![vecZ, vecW] :=
  rfl

/-- The family `basisU0` is orthonormal. -/
theorem orthonormal_basisU0 : Orthonormal ℂ basisU0 := by
  rw [orthonormal_iff_ite]
  intro i j
  fin_cases i <;> fin_cases j <;>
    simp [basisU0_def, vecA_def, vecB_def, vecC_def, vecD_def, inner_ket6]

private lemma inner_basisU0 (i j : Fin 4) (h : i ≠ j := by decide) :
    inner ℂ (basisU0 i) (basisU0 j) = 0 :=
  orthonormal_basisU0.inner_eq_zero h

/-- The family `basisU1` is orthonormal. -/
theorem orthonormal_basisU1 : Orthonormal ℂ basisU1 :=
  orthonormal_iteratedHadamard4
    (orthonormal_basisU0.norm_eq_one 0) (orthonormal_basisU0.norm_eq_one 1)
    (orthonormal_basisU0.norm_eq_one 2) (orthonormal_basisU0.norm_eq_one 3)
    (inner_basisU0 0 1) (inner_basisU0 0 2) (inner_basisU0 0 3)
    (inner_basisU0 1 2) (inner_basisU0 1 3) (inner_basisU0 2 3)

/-- The family `basisU2` is orthonormal. -/
theorem orthonormal_basisU2 : Orthonormal ℂ basisU2 :=
  orthonormal_iteratedHadamard4
    (orthonormal_basisU0.norm_eq_one 1) (orthonormal_basisU0.norm_eq_one 0)
    (orthonormal_basisU0.norm_eq_one 2) (orthonormal_basisU0.norm_eq_one 3)
    (inner_basisU0 1 0) (inner_basisU0 1 2) (inner_basisU0 1 3)
    (inner_basisU0 0 2) (inner_basisU0 0 3) (inner_basisU0 2 3)

/-- The family `basisV0` is orthonormal. -/
theorem orthonormal_basisV0 : Orthonormal ℂ basisV0 := by
  rw [orthonormal_iff_ite]
  intro i j
  fin_cases i <;> fin_cases j <;>
    simp [basisV0_def, vecX_def, vecY_def, inner_ket6]

/-- The family `basisV1` is orthonormal. -/
theorem orthonormal_basisV1 : Orthonormal ℂ basisV1 :=
  orthonormal_hadamardPair
    (orthonormal_basisV0.norm_eq_one 0) (orthonormal_basisV0.norm_eq_one 1)
    (orthonormal_basisV0.inner_eq_zero (i := 0) (j := 1) (by decide))

private lemma hadamard_inv_coeff :
    ((Real.sqrt 2 / 2 : ℝ) : ℂ) * ((1 / Real.sqrt 2 : ℝ) : ℂ) = 1 / 2 := by
  have hne : Real.sqrt 2 ≠ 0 := by positivity
  rw [← Complex.ofReal_mul]
  have hreal : (Real.sqrt 2 / 2) * (1 / Real.sqrt 2) = (1 / 2 : ℝ) := by
    field_simp
  rw [hreal]
  push_cast
  rfl

private lemma hadamard_left_mem {S : Submodule ℂ (EuclideanSpace ℂ (Fin 6))}
    {u v : EuclideanSpace ℂ (Fin 6)}
    (hp : ((1 / Real.sqrt 2 : ℝ) : ℂ) • (u + v) ∈ S)
    (hm : ((1 / Real.sqrt 2 : ℝ) : ℂ) • (u - v) ∈ S) : u ∈ S := by
  have hsum : ((Real.sqrt 2 / 2 : ℝ) : ℂ) •
      (((1 / Real.sqrt 2 : ℝ) : ℂ) • (u + v) + ((1 / Real.sqrt 2 : ℝ) : ℂ) • (u - v)) ∈ S :=
    S.smul_mem _ (S.add_mem hp hm)
  have heq : ((Real.sqrt 2 / 2 : ℝ) : ℂ) •
      (((1 / Real.sqrt 2 : ℝ) : ℂ) • (u + v) + ((1 / Real.sqrt 2 : ℝ) : ℂ) • (u - v)) = u := by
    rw [← smul_add, add_add_sub_cancel, ← two_smul ℂ u, smul_smul, smul_smul, hadamard_inv_coeff]
    simp
  rwa [heq] at hsum

private lemma hadamard_right_mem {S : Submodule ℂ (EuclideanSpace ℂ (Fin 6))}
    {u v : EuclideanSpace ℂ (Fin 6)}
    (hp : ((1 / Real.sqrt 2 : ℝ) : ℂ) • (u + v) ∈ S)
    (hm : ((1 / Real.sqrt 2 : ℝ) : ℂ) • (u - v) ∈ S) : v ∈ S := by
  have hdiff : ((Real.sqrt 2 / 2 : ℝ) : ℂ) •
      (((1 / Real.sqrt 2 : ℝ) : ℂ) • (u + v) - ((1 / Real.sqrt 2 : ℝ) : ℂ) • (u - v)) ∈ S :=
    S.smul_mem _ (S.sub_mem hp hm)
  have heq : ((Real.sqrt 2 / 2 : ℝ) : ℂ) •
      (((1 / Real.sqrt 2 : ℝ) : ℂ) • (u + v) - ((1 / Real.sqrt 2 : ℝ) : ℂ) • (u - v)) = v := by
    rw [← smul_sub, add_sub_sub_cancel, ← two_smul ℂ v, smul_smul, smul_smul, hadamard_inv_coeff]
    simp
  rwa [heq] at hdiff

/-- The basis `basisU0` spans `subspaceU`. -/
theorem span_basisU0_eq : Submodule.span ℂ (Set.range basisU0) = subspaceU := by
  rw [subspaceU_def]
  congr 1
  ext x
  simp only [Set.mem_range, Fin.exists_fin_succ, Fin.isValue, Matrix.cons_val_zero,
    Matrix.cons_val_succ, IsEmpty.exists_iff, or_false, basisU0_def, vecA_def, vecB_def,
    vecC_def, vecD_def, Set.mem_insert_iff, Set.mem_singleton_iff]
  tauto

/-- The basis `basisU1` spans `subspaceU`. -/
theorem span_basisU1_eq : Submodule.span ℂ (Set.range basisU1) = subspaceU := by
  refine le_antisymm ?_ ?_
  · rw [Submodule.span_le]
    rintro x ⟨i, rfl⟩
    fin_cases i
    · exact vecA_mem_subspaceU
    · exact vecE_mem_subspaceU
    · exact vecF_mem_subspaceU
    · exact vecG_mem_subspaceU
  · rw [subspaceU_def, Submodule.span_le]
    have ha : vecA ∈ Submodule.span ℂ (Set.range basisU1) :=
      Submodule.subset_span ⟨0, rfl⟩
    have he : vecE ∈ Submodule.span ℂ (Set.range basisU1) :=
      Submodule.subset_span ⟨1, rfl⟩
    have hf : vecF ∈ Submodule.span ℂ (Set.range basisU1) :=
      Submodule.subset_span ⟨2, rfl⟩
    have hg : vecG ∈ Submodule.span ℂ (Set.range basisU1) :=
      Submodule.subset_span ⟨3, rfl⟩
    have hb : vecB ∈ Submodule.span ℂ (Set.range basisU1) :=
      hadamard_left_mem hf hg
    have hv : vecV ∈ Submodule.span ℂ (Set.range basisU1) :=
      hadamard_right_mem hf hg
    have hc : vecC ∈ Submodule.span ℂ (Set.range basisU1) :=
      hadamard_left_mem he hv
    have hd : vecD ∈ Submodule.span ℂ (Set.range basisU1) :=
      hadamard_right_mem he hv
    rintro x (rfl | rfl | rfl | rfl) <;> assumption

/-- The basis `basisU2` spans `subspaceU`. -/
theorem span_basisU2_eq : Submodule.span ℂ (Set.range basisU2) = subspaceU := by
  refine le_antisymm ?_ ?_
  · rw [Submodule.span_le]
    rintro x ⟨i, rfl⟩
    fin_cases i
    · exact vecB_mem_subspaceU
    · exact vecE_mem_subspaceU
    · exact vecH_mem_subspaceU
    · exact vecR_mem_subspaceU
  · rw [subspaceU_def, Submodule.span_le]
    have hb : vecB ∈ Submodule.span ℂ (Set.range basisU2) :=
      Submodule.subset_span ⟨0, rfl⟩
    have he : vecE ∈ Submodule.span ℂ (Set.range basisU2) :=
      Submodule.subset_span ⟨1, rfl⟩
    have hh : vecH ∈ Submodule.span ℂ (Set.range basisU2) :=
      Submodule.subset_span ⟨2, rfl⟩
    have hr : vecR ∈ Submodule.span ℂ (Set.range basisU2) :=
      Submodule.subset_span ⟨3, rfl⟩
    have ha : vecA ∈ Submodule.span ℂ (Set.range basisU2) :=
      hadamard_left_mem hh hr
    have hv : vecV ∈ Submodule.span ℂ (Set.range basisU2) :=
      hadamard_right_mem hh hr
    have hc : vecC ∈ Submodule.span ℂ (Set.range basisU2) :=
      hadamard_left_mem he hv
    have hd : vecD ∈ Submodule.span ℂ (Set.range basisU2) :=
      hadamard_right_mem he hv
    rintro x (rfl | rfl | rfl | rfl) <;> assumption

/-- The basis `basisV0` spans `subspaceV`. -/
theorem span_basisV0_eq : Submodule.span ℂ (Set.range basisV0) = subspaceV := by
  rw [subspaceV_def]
  congr 1
  ext x
  simp only [Set.mem_range, Fin.exists_fin_succ, Fin.isValue, Matrix.cons_val_zero,
    Matrix.cons_val_succ, IsEmpty.exists_iff, or_false, basisV0_def, vecX_def, vecY_def,
    Set.mem_insert_iff, Set.mem_singleton_iff]
  tauto

/-- The basis `basisV1` spans `subspaceV`. -/
theorem span_basisV1_eq : Submodule.span ℂ (Set.range basisV1) = subspaceV := by
  refine le_antisymm ?_ ?_
  · rw [Submodule.span_le]
    rintro x ⟨i, rfl⟩
    fin_cases i
    · exact vecZ_mem_subspaceV
    · exact vecW_mem_subspaceV
  · rw [subspaceV_def, Submodule.span_le]
    have hz : vecZ ∈ Submodule.span ℂ (Set.range basisV1) :=
      Submodule.subset_span ⟨0, rfl⟩
    have hw : vecW ∈ Submodule.span ℂ (Set.range basisV1) :=
      Submodule.subset_span ⟨1, rfl⟩
    have hx : vecX ∈ Submodule.span ℂ (Set.range basisV1) :=
      hadamard_left_mem hz hw
    have hy : vecY ∈ Submodule.span ℂ (Set.range basisV1) :=
      hadamard_right_mem hz hw
    rintro x (rfl | rfl) <;> assumption

end SubspaceBases

/-! ### The 6 × 6 array `\Phi_{13}` and its QLS(6) and cardinality-13 proofs -/

section ArrayAndQLS

/-- The explicit `6 × 6` array `\Phi_{13}` in `EuclideanSpace ℂ (Fin 6)`. -/
noncomputable def phi13Array : Fin 6 → Fin 6 → EuclideanSpace ℂ (Fin 6) :=
  ![ ![vecC, vecA, vecX, vecY, vecB, vecD],
     ![vecD, vecW, vecA, vecB, vecZ, vecC],
     ![vecY, vecF, vecG, vecX, vecE, vecA],
     ![vecA, vecG, vecF, vecE, vecW, vecZ],
     ![vecX, vecE, vecY, vecH, vecR, vecB],
     ![vecB, vecZ, vecE, vecR, vecH, vecW] ]

/-- Definitional unfolding of `phi13Array`. -/
lemma phi13Array_def :
    phi13Array =
      ![ ![vecC, vecA, vecX, vecY, vecB, vecD],
         ![vecD, vecW, vecA, vecB, vecZ, vecC],
         ![vecY, vecF, vecG, vecX, vecE, vecA],
         ![vecA, vecG, vecF, vecE, vecW, vecZ],
         ![vecX, vecE, vecY, vecH, vecR, vecB],
         ![vecB, vecZ, vecE, vecR, vecH, vecW] ] :=
  rfl

private lemma basisU0_support :
    ∀ i : Fin 4, ∀ k : Fin 6, k ∉ ({0, 1, 2, 3} : Finset (Fin 6)) → basisU0 i k = 0 :=
  fun i _ hk ↦ mem_subspaceU_support (by
    fin_cases i
    · exact vecA_mem_subspaceU
    · exact vecB_mem_subspaceU
    · exact vecC_mem_subspaceU
    · exact vecD_mem_subspaceU) hk

private lemma basisU1_support :
    ∀ i : Fin 4, ∀ k : Fin 6, k ∉ ({0, 1, 2, 3} : Finset (Fin 6)) → basisU1 i k = 0 :=
  fun i _ hk ↦ mem_subspaceU_support (by
    fin_cases i
    · exact vecA_mem_subspaceU
    · exact vecE_mem_subspaceU
    · exact vecF_mem_subspaceU
    · exact vecG_mem_subspaceU) hk

private lemma basisU2_support :
    ∀ i : Fin 4, ∀ k : Fin 6, k ∉ ({0, 1, 2, 3} : Finset (Fin 6)) → basisU2 i k = 0 :=
  fun i _ hk ↦ mem_subspaceU_support (by
    fin_cases i
    · exact vecB_mem_subspaceU
    · exact vecE_mem_subspaceU
    · exact vecH_mem_subspaceU
    · exact vecR_mem_subspaceU) hk

private lemma basisV0_support :
    ∀ j : Fin 2, ∀ k : Fin 6, k ∉ ({4, 5} : Finset (Fin 6)) → basisV0 j k = 0 :=
  fun j _ hk ↦ mem_subspaceV_support (by
    fin_cases j
    · exact vecX_mem_subspaceV
    · exact vecY_mem_subspaceV) hk

private lemma basisV1_support :
    ∀ j : Fin 2, ∀ k : Fin 6, k ∉ ({4, 5} : Finset (Fin 6)) → basisV1 j k = 0 :=
  fun j _ hk ↦ mem_subspaceV_support (by
    fin_cases j
    · exact vecZ_mem_subspaceV
    · exact vecW_mem_subspaceV) hk

private def mkEquiv6 (f : Fin 6 → Fin 4 ⊕ Fin 2) (g : Fin 4 ⊕ Fin 2 → Fin 6)
    (hfg : ∀ x, g (f x) = x := by decide) (hgf : ∀ y, f (g y) = y := by decide) :
    Fin 6 ≃ Fin 4 ⊕ Fin 2 where
  toFun := f
  invFun := g
  left_inv := hfg
  right_inv := hgf

/-- Every row of `phi13Array` is an orthonormal family in `EuclideanSpace ℂ (Fin 6)`. -/
theorem orthonormal_phi13Array_row (i : Fin 6) : Orthonormal ℂ (phi13Array i) := by
  fin_cases i
  · exact orthonormal_uv_split orthonormal_basisU0 orthonormal_basisV0
      basisU0_support basisV0_support
      (mkEquiv6 ![Sum.inl 2, Sum.inl 0, Sum.inr 0, Sum.inr 1, Sum.inl 1, Sum.inl 3]
        (Sum.elim ![1, 4, 0, 5] ![2, 3]))
      (fun a ↦ by fin_cases a <;> rfl)
  · exact orthonormal_uv_split orthonormal_basisU0 orthonormal_basisV1
      basisU0_support basisV1_support
      (mkEquiv6 ![Sum.inl 3, Sum.inr 1, Sum.inl 0, Sum.inl 1, Sum.inr 0, Sum.inl 2]
        (Sum.elim ![2, 3, 5, 0] ![4, 1]))
      (fun a ↦ by fin_cases a <;> rfl)
  · exact orthonormal_uv_split orthonormal_basisU1 orthonormal_basisV0
      basisU1_support basisV0_support
      (mkEquiv6 ![Sum.inr 1, Sum.inl 2, Sum.inl 3, Sum.inr 0, Sum.inl 1, Sum.inl 0]
        (Sum.elim ![5, 4, 1, 2] ![3, 0]))
      (fun a ↦ by fin_cases a <;> rfl)
  · exact orthonormal_uv_split orthonormal_basisU1 orthonormal_basisV1
      basisU1_support basisV1_support
      (mkEquiv6 ![Sum.inl 0, Sum.inl 3, Sum.inl 2, Sum.inl 1, Sum.inr 1, Sum.inr 0]
        (Sum.elim ![0, 3, 2, 1] ![5, 4]))
      (fun a ↦ by fin_cases a <;> rfl)
  · exact orthonormal_uv_split orthonormal_basisU2 orthonormal_basisV0
      basisU2_support basisV0_support
      (mkEquiv6 ![Sum.inr 0, Sum.inl 1, Sum.inr 1, Sum.inl 2, Sum.inl 3, Sum.inl 0]
        (Sum.elim ![5, 1, 3, 4] ![0, 2]))
      (fun a ↦ by fin_cases a <;> rfl)
  · exact orthonormal_uv_split orthonormal_basisU2 orthonormal_basisV1
      basisU2_support basisV1_support
      (mkEquiv6 ![Sum.inl 0, Sum.inr 0, Sum.inl 1, Sum.inl 3, Sum.inl 2, Sum.inr 1]
        (Sum.elim ![0, 2, 4, 3] ![1, 5]))
      (fun a ↦ by fin_cases a <;> rfl)

/-- Every column of `phi13Array` is an orthonormal family in `EuclideanSpace ℂ (Fin 6)`. -/
theorem orthonormal_phi13Array_col (j : Fin 6) : Orthonormal ℂ (fun i ↦ phi13Array i j) := by
  fin_cases j
  · exact orthonormal_uv_split orthonormal_basisU0 orthonormal_basisV0
      basisU0_support basisV0_support
      (mkEquiv6 ![Sum.inl 2, Sum.inl 3, Sum.inr 1, Sum.inl 0, Sum.inr 0, Sum.inl 1]
        (Sum.elim ![3, 5, 0, 1] ![4, 2]))
      (fun a ↦ by fin_cases a <;> rfl)
  · exact orthonormal_uv_split orthonormal_basisU1 orthonormal_basisV1
      basisU1_support basisV1_support
      (mkEquiv6 ![Sum.inl 0, Sum.inr 1, Sum.inl 2, Sum.inl 3, Sum.inl 1, Sum.inr 0]
        (Sum.elim ![0, 4, 2, 3] ![5, 1]))
      (fun a ↦ by fin_cases a <;> rfl)
  · exact orthonormal_uv_split orthonormal_basisU1 orthonormal_basisV0
      basisU1_support basisV0_support
      (mkEquiv6 ![Sum.inr 0, Sum.inl 0, Sum.inl 3, Sum.inl 2, Sum.inr 1, Sum.inl 1]
        (Sum.elim ![1, 5, 3, 2] ![0, 4]))
      (fun a ↦ by fin_cases a <;> rfl)
  · exact orthonormal_uv_split orthonormal_basisU2 orthonormal_basisV0
      basisU2_support basisV0_support
      (mkEquiv6 ![Sum.inr 1, Sum.inl 0, Sum.inr 0, Sum.inl 1, Sum.inl 2, Sum.inl 3]
        (Sum.elim ![1, 3, 4, 5] ![2, 0]))
      (fun a ↦ by fin_cases a <;> rfl)
  · exact orthonormal_uv_split orthonormal_basisU2 orthonormal_basisV1
      basisU2_support basisV1_support
      (mkEquiv6 ![Sum.inl 0, Sum.inr 0, Sum.inl 1, Sum.inr 1, Sum.inl 3, Sum.inl 2]
        (Sum.elim ![0, 2, 5, 4] ![1, 3]))
      (fun a ↦ by fin_cases a <;> rfl)
  · exact orthonormal_uv_split orthonormal_basisU0 orthonormal_basisV1
      basisU0_support basisV1_support
      (mkEquiv6 ![Sum.inl 3, Sum.inl 2, Sum.inl 0, Sum.inr 0, Sum.inl 1, Sum.inr 1]
        (Sum.elim ![2, 4, 1, 0] ![3, 5]))
      (fun a ↦ by fin_cases a <;> rfl)

/-- The array `phi13Array` satisfies `IsQLS 6 phi13Array`. -/
theorem isQLS_phi13Array : IsQLS 6 phi13Array :=
  isQLS_of_orthonormal orthonormal_phi13Array_row orthonormal_phi13Array_col

/-- The bundled quantum Latin square `phi13 : QLS 6` of order `6` and cardinality `13`. -/
noncomputable def phi13 : QLS 6 :=
  QLS.ofOrthonormal phi13Array orthonormal_phi13Array_row orthonormal_phi13Array_col

/-- Entry evaluation of `phi13` agrees with `phi13Array`. -/
@[simp]
lemma phi13_apply (i j : Fin 6) : phi13 i j = phi13Array i j :=
  QLS.ofOrthonormal_apply phi13Array orthonormal_phi13Array_row orthonormal_phi13Array_col i j

/-- The thirteen distinct vectors appearing in `phi13`. -/
noncomputable def vec13List : Fin 13 → EuclideanSpace ℂ (Fin 6) :=
  ![vecA, vecB, vecC, vecD, vecE, vecF, vecG, vecH, vecR, vecX, vecY, vecZ, vecW]

/-- Definitional unfolding of `vec13List`. -/
lemma vec13List_def :
    vec13List = ![vecA, vecB, vecC, vecD, vecE, vecF, vecG, vecH, vecR, vecX, vecY, vecZ, vecW] :=
  rfl

private noncomputable def evalZ2 (x : ℤ × ℤ) : ℂ :=
  ((x.1 : ℂ) + (x.2 : ℂ) * ((1 / Real.sqrt 2 : ℝ) : ℂ)) / 2

private lemma sqrt2_inv_ne_zero : ((1 / Real.sqrt 2 : ℝ) : ℂ) ≠ 0 := by
  have hpos : (0 : ℝ) < 1 / Real.sqrt 2 := by positivity
  exact Complex.ofReal_ne_zero.mpr (ne_of_gt hpos)

private lemma evalZ2_zero : evalZ2 (0, 0) = 0 := by
  simp [evalZ2]

private lemma evalZ2_ne_zero {x : ℤ × ℤ} (h : (x.1 = 0 ∨ x.2 = 0) ∧ x ≠ (0, 0)) :
    evalZ2 x ≠ 0 := by
  rcases h with ⟨hpq, hne⟩
  rw [evalZ2, div_ne_zero_iff]
  refine ⟨?_, two_ne_zero⟩
  rcases hpq with hp | hq
  · have hq : (x.2 : ℂ) ≠ 0 := Int.cast_ne_zero.mpr fun h ↦ hne (Prod.ext hp h)
    simpa [hp] using mul_ne_zero hq sqrt2_inv_ne_zero
  · have hp : (x.1 : ℂ) ≠ 0 := Int.cast_ne_zero.mpr fun h ↦ hne (Prod.ext h hq)
    simpa [hq] using hp

private lemma evalZ2_cross_diff (x₁ y₂ x₂ y₁ : ℤ × ℤ) :
    evalZ2 x₁ * evalZ2 y₂ - evalZ2 x₂ * evalZ2 y₁ =
      evalZ2
        ((2 * x₁.1 * y₂.1 + x₁.2 * y₂.2) - (2 * x₂.1 * y₁.1 + x₂.2 * y₁.2),
         2 * (x₁.1 * y₂.2 + x₁.2 * y₂.1 - x₂.1 * y₁.2 - x₂.2 * y₁.1)) / 4 := by
  have hsq : (Real.sqrt 2 : ℂ)⁻¹ ^ 2 = 1 / 2 := by
    rw [sq, inv_sqrt2_mul_self]
  simp only [evalZ2]
  push_cast
  ring_nf
  rw [hsq]
  ring

private def isPureZ2 (x : ℤ × ℤ) : Bool :=
  (x.1 == 0 || x.2 == 0) && x != (0, 0)

private def isSepZ2 (u v : Fin 6 → ℤ × ℤ) : Bool :=
  (List.finRange 6).any (fun k ↦
    (isPureZ2 (u k) && v k == (0, 0)) || (u k == (0, 0) && isPureZ2 (v k))) ||
  (List.finRange 6).any (fun k₁ ↦
    (List.finRange 6).any (fun k₂ ↦
      let d : ℤ × ℤ :=
        ((2 * (u k₁).1 * (v k₂).1 + (u k₁).2 * (v k₂).2) -
           (2 * (u k₂).1 * (v k₁).1 + (u k₂).2 * (v k₁).2),
         2 * ((u k₁).1 * (v k₂).2 + (u k₁).2 * (v k₂).1 -
           (u k₂).1 * (v k₁).2 - (u k₂).2 * (v k₁).1))
      isPureZ2 (v k₁) && isPureZ2 (v k₂) && isPureZ2 d))

private lemma not_phaseEquiv_of_isSepZ2 {u v : EuclideanSpace ℂ (Fin 6)}
    {cu cv : Fin 6 → ℤ × ℤ} (hu : ∀ k, u k = evalZ2 (cu k))
    (hv : ∀ k, v k = evalZ2 (cv k)) (hsep : isSepZ2 cu cv = true) :
    ¬ PhaseEquiv u v := by
  simp only [isSepZ2, Bool.or_eq_true, List.any_eq_true, List.mem_finRange, true_and,
    Bool.and_eq_true, beq_iff_eq, bne_iff_ne, isPureZ2] at hsep
  rcases hsep with ⟨k, (⟨⟨hp1, hne1⟩, hz2⟩ | ⟨hz1, ⟨hp2, hne2⟩⟩)⟩ |
    ⟨k₁, k₂, ⟨⟨⟨hp1, hne1⟩, ⟨hp2, hne2⟩⟩, ⟨hpd, hned⟩⟩⟩
  · have huk : u k ≠ 0 := by rw [hu k]; exact evalZ2_ne_zero ⟨hp1, hne1⟩
    have hvk : v k = 0 := by rw [hv k, hz2, evalZ2_zero]
    exact not_phaseEquiv_of_coord_ne_zero_eq_zero huk hvk
  · have hvk : v k ≠ 0 := by rw [hv k]; exact evalZ2_ne_zero ⟨hp2, hne2⟩
    have huk : u k = 0 := by rw [hu k, hz1, evalZ2_zero]
    exact fun h ↦ not_phaseEquiv_of_coord_ne_zero_eq_zero hvk huk (phaseEquiv_symm h)
  · have hv₁ : v k₁ ≠ 0 := by rw [hv k₁]; exact evalZ2_ne_zero ⟨hp1, hne1⟩
    have hv₂ : v k₂ ≠ 0 := by rw [hv k₂]; exact evalZ2_ne_zero ⟨hp2, hne2⟩
    have hdiff : u k₁ * v k₂ - u k₂ * v k₁ ≠ 0 := by
      rw [hu k₁, hv k₂, hu k₂, hv k₁, evalZ2_cross_diff]
      exact div_ne_zero (evalZ2_ne_zero ⟨hpd, hned⟩) (by norm_num)
    refine not_phaseEquiv_of_two_coords (k₁ := k₁) (k₂ := k₂)
      (c₁ := u k₁ / v k₁) (c₂ := u k₂ / v k₂)
      (div_mul_cancel₀ _ hv₁).symm hv₁ (div_mul_cancel₀ _ hv₂).symm hv₂ ?_
    intro heq
    rw [div_eq_div_iff hv₁ hv₂] at heq
    exact hdiff (sub_eq_zero.mpr heq)

private def code13 : Fin 13 → Fin 6 → ℤ × ℤ :=
  ![ ![(2, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)],
     ![(0, 0), (2, 0), (0, 0), (0, 0), (0, 0), (0, 0)],
     ![(0, 0), (0, 0), (2, 0), (0, 0), (0, 0), (0, 0)],
     ![(0, 0), (0, 0), (0, 0), (2, 0), (0, 0), (0, 0)],
     ![(0, 0), (0, 0), (0, 2), (0, 2), (0, 0), (0, 0)],
     ![(0, 0), (0, 2), (1, 0), (-1, 0), (0, 0), (0, 0)],
     ![(0, 0), (0, 2), (-1, 0), (1, 0), (0, 0), (0, 0)],
     ![(0, 2), (0, 0), (1, 0), (-1, 0), (0, 0), (0, 0)],
     ![(0, 2), (0, 0), (-1, 0), (1, 0), (0, 0), (0, 0)],
     ![(0, 0), (0, 0), (0, 0), (0, 0), (2, 0), (0, 0)],
     ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (2, 0)],
     ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 2), (0, 2)],
     ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 2), (0, -2)] ]

private lemma vec13List_eq_evalZ2 (a : Fin 13) (k : Fin 6) :
    vec13List a k = evalZ2 (code13 a k) := by
  fin_cases a <;>
    simp only [vec13List_def, code13, evalZ2, vecA_eq_vec6, vecB_eq_vec6, vecC_eq_vec6,
      vecD_eq_vec6, vecE_eq_vec6, vecF_eq_vec6, vecG_eq_vec6, vecH_eq_vec6, vecR_eq_vec6,
      vecX_eq_vec6, vecY_eq_vec6, vecZ_eq_vec6, vecW_eq_vec6] <;>
    fin_cases k <;>
    simp <;>
    ring

private lemma code13_pairwise_sep :
    ∀ a b : Fin 13, a ≠ b → isSepZ2 (code13 a) (code13 b) = true := by
  decide

/-- The thirteen vectors in `vec13List` are pairwise globally phase-inequivalent. -/
theorem pairwise_not_phaseSim_vec13List :
    Pairwise fun a b ↦ ¬ PhaseSim (vec13List a) (vec13List b) := by
  intro a b hab
  rw [phaseSim_def]
  exact not_phaseEquiv_of_isSepZ2 (vec13List_eq_evalZ2 a) (vec13List_eq_evalZ2 b)
    (code13_pairwise_sep a b hab)

/-- The quantum Latin square `phi13` has exact cardinality `13`. -/
theorem phi13_card : qlsCard phi13 = 13 := by
  rw [qlsCard_def]
  refine QuantumLatinSquare.card_eq_of_list phi13 vec13List ?_ ?_ ?_
  · intro i j
    fin_cases i <;> fin_cases j <;> simp only [phi13_apply, phi13Array_def, vec13List_def]
    · exact ⟨2, phaseEquiv_refl _⟩
    · exact ⟨0, phaseEquiv_refl _⟩
    · exact ⟨9, phaseEquiv_refl _⟩
    · exact ⟨10, phaseEquiv_refl _⟩
    · exact ⟨1, phaseEquiv_refl _⟩
    · exact ⟨3, phaseEquiv_refl _⟩
    · exact ⟨3, phaseEquiv_refl _⟩
    · exact ⟨12, phaseEquiv_refl _⟩
    · exact ⟨0, phaseEquiv_refl _⟩
    · exact ⟨1, phaseEquiv_refl _⟩
    · exact ⟨11, phaseEquiv_refl _⟩
    · exact ⟨2, phaseEquiv_refl _⟩
    · exact ⟨10, phaseEquiv_refl _⟩
    · exact ⟨5, phaseEquiv_refl _⟩
    · exact ⟨6, phaseEquiv_refl _⟩
    · exact ⟨9, phaseEquiv_refl _⟩
    · exact ⟨4, phaseEquiv_refl _⟩
    · exact ⟨0, phaseEquiv_refl _⟩
    · exact ⟨0, phaseEquiv_refl _⟩
    · exact ⟨6, phaseEquiv_refl _⟩
    · exact ⟨5, phaseEquiv_refl _⟩
    · exact ⟨4, phaseEquiv_refl _⟩
    · exact ⟨12, phaseEquiv_refl _⟩
    · exact ⟨11, phaseEquiv_refl _⟩
    · exact ⟨9, phaseEquiv_refl _⟩
    · exact ⟨4, phaseEquiv_refl _⟩
    · exact ⟨10, phaseEquiv_refl _⟩
    · exact ⟨7, phaseEquiv_refl _⟩
    · exact ⟨8, phaseEquiv_refl _⟩
    · exact ⟨1, phaseEquiv_refl _⟩
    · exact ⟨1, phaseEquiv_refl _⟩
    · exact ⟨11, phaseEquiv_refl _⟩
    · exact ⟨4, phaseEquiv_refl _⟩
    · exact ⟨8, phaseEquiv_refl _⟩
    · exact ⟨7, phaseEquiv_refl _⟩
    · exact ⟨12, phaseEquiv_refl _⟩
  · intro a
    fin_cases a <;> simp only [phi13_apply, phi13Array_def, vec13List_def]
    · exact ⟨0, 1, phaseEquiv_refl _⟩
    · exact ⟨0, 4, phaseEquiv_refl _⟩
    · exact ⟨0, 0, phaseEquiv_refl _⟩
    · exact ⟨0, 5, phaseEquiv_refl _⟩
    · exact ⟨2, 4, phaseEquiv_refl _⟩
    · exact ⟨2, 1, phaseEquiv_refl _⟩
    · exact ⟨2, 2, phaseEquiv_refl _⟩
    · exact ⟨4, 3, phaseEquiv_refl _⟩
    · exact ⟨4, 4, phaseEquiv_refl _⟩
    · exact ⟨0, 2, phaseEquiv_refl _⟩
    · exact ⟨0, 3, phaseEquiv_refl _⟩
    · exact ⟨1, 4, phaseEquiv_refl _⟩
    · exact ⟨1, 1, phaseEquiv_refl _⟩
  · intro a b hab
    rw [← phaseSim_def]
    exact pairwise_not_phaseSim_vec13List hab

/-- There exists a quantum Latin square of order `6` with cardinality `13`. -/
theorem exists_qls6_card_13 : ∃ Φ : QLS 6, qlsCard Φ = 13 :=
  ⟨phi13, phi13_card⟩

end ArrayAndQLS

end Papers.arxiv_2605_15540
