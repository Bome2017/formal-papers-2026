module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sören von der Gracht, Alexander Lohse,
   "Design of Hierarchical Excitable Networks", arXiv:2603.06157 (v2),
   https://arxiv.org/abs/2603.06157v2. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
public import Papers.arxiv_2603_06157.Defs

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Analytical Properties of the Bump Function and Invariant Subspaces

Smoothness, range, support, and monotonicity of the paper's transition function `bumpFn ε z`
and superstructure bump `subBumpFn ε j X`, together with invariance of coordinate hyperplanes and
affine slices, equilibria, and partial $\mathbb{Z}_2$ reflection equivariance for the coupled
simplex--simplex system (`arXiv:2603.06157v2`).

## Main declarations

* `bumpFn_eq_one_sub_smoothTransition`: exact identity
  `bumpFn ε z = 1 - Real.smoothTransition (z / ε)` for all `ε > 0` (proving
  `ContDiff ℝ m (bumpFn ε)` and `bumpFn ε z ∈ Icc 0 1`).
* `subBumpFn_contDiff`, `subBumpFn_basisVec_self`, `subBumpFn_eq_zero_of_le_sq_norm`,
  `subBumpFn_disjoint_of_le_half`: smoothness and disjointness of supports of `subBumpFn ε j` for
  `0 < ε ≤ 1 / 2` (for failure at `X = (e_j + e_k) / 2` when `1 / 2 < ε`, see `Errata`).
* `simplexVF_basisVec`, `simplexSimplexAdaptedVF_sliceEmbed`,
  `simplexSimplexAdaptedVF_eq_zero_at_basisVec`: vanishing on coordinate hyperplanes,
  restriction to `affineSlice N n j`, and embedded equilibria `ξ^j_i`.
* `simplexSimplexAdaptedVF_sub_reflection_equivariant`,
  `simplexSimplexVF_not_super_reflection_equivariant`: exact $\mathbb{Z}_2^{n_1} \times \cdots
  \times \mathbb{Z}_2^{n_N}$ equivariance and failure of $\mathbb{Z}_2^N$ equivariance from
  Section 3.3 (`Robustness`).

## Source correspondence

* `paper1_revision.tex:272-286` (`\eqref{eq:bump}`, `b^j_\varepsilon`): `bumpFn_*`, `subBumpFn_*`.
* `paper1_revision.tex:312-321` (disjoint supports, affine slices `\mathbb{A}^j`, equilibria
  `\xi^j_i`): `subBumpFn_disjoint_of_le_half`, `simplexSimplexAdaptedVF_sliceEmbed`,
  `simplexSimplexAdaptedVF_eq_zero_at_basisVec`.
* `paper1_revision.tex:368-371` (`Robustness`, partial `\mathbb{Z}_2` symmetry):
  `simplexSimplexAdaptedVF_sub_reflection_equivariant`,
  `simplexSimplexVF_not_super_reflection_equivariant`.

## Formalization notes

* In `paper1_revision.tex:282, 302, 321`, the theorem requires `ε < √2 / 2` to guarantee
  disjoint supports for `b^j_ε(X) = b_ε(‖X - Ξ^j‖^2)`. Because
  `‖(e_j + e_k) / 2 - e_j‖^2 = 1/2 < √2 / 2`, for `ε > 0` disjoint supports of `b^j_ε` and
  `b^k_ε` under the squared-norm definition hold iff `0 < ε ≤ 1/2` (or `‖X - Ξ^j‖ < √2 / 2`,
  i.e., `‖X - Ξ^j‖^2 < 1/2`).
-/

@[expose] public section

namespace Papers.arxiv_2603_06157

open Metric Set

section BumpProperties

/-- `bumpFn ε z` equals `1` when `z ≤ 0`. -/
@[simp]
theorem bumpFn_of_nonpos {ε z : ℝ} (hz : z ≤ 0) : bumpFn ε z = 1 := by
  rw [bumpFn_def]
  simp [hz]

/-- `bumpFn ε z` equals `0` when `0 < z` and `ε ≤ z`. -/
theorem bumpFn_of_le {ε z : ℝ} (hz : 0 < z) (hε : ε ≤ z) : bumpFn ε z = 0 := by
  rw [bumpFn_def]
  simp [not_le.mpr hz, not_lt.mpr hε]

/-- `bumpFn ε` vanishes for `z ≥ ε` whenever `0 < ε`. -/
theorem bumpFn_of_pos_of_le {ε z : ℝ} (hε : 0 < ε) (hz : ε ≤ z) : bumpFn ε z = 0 :=
  bumpFn_of_le (hε.trans_le hz) hz

/-- For `ε > 0`, `bumpFn ε z` coincides everywhere with `1 - Real.smoothTransition (z / ε)`. -/
theorem bumpFn_eq_one_sub_smoothTransition {ε : ℝ} (hε : 0 < ε) (z : ℝ) :
    bumpFn ε z = 1 - Real.smoothTransition (z / ε) := by
  rcases le_or_gt z 0 with hz | hz
  · have hdiv : z / ε ≤ 0 := div_nonpos_of_nonpos_of_nonneg hz hε.le
    rw [bumpFn_of_nonpos hz, Real.smoothTransition.zero_of_nonpos hdiv, sub_zero]
  · rcases lt_or_ge z ε with hzε | hεz
    · have hlt : z < ε := hzε
      have hz_pos : 0 < z := hz
      have hdiv_pos : 0 < z / ε := div_pos hz_pos hε
      have hdiv_lt : z / ε < 1 := (div_lt_one hε).mpr hlt
      have h1 : (z / ε)⁻¹ = ε / z := inv_div z ε
      have h2 : (1 - z / ε)⁻¹ = ε / (ε - z) := by
        have hsub : 1 - z / ε = (ε - z) / ε := by
          field_simp [hε.ne']
        rw [hsub, inv_div]
      rw [bumpFn_def]
      simp only [not_le.mpr hz_pos, ↓reduceIte, hlt]
      simp only [Real.smoothTransition, expNegInvGlue, not_le.mpr hdiv_pos,
        not_le.mpr (sub_pos.mpr hdiv_lt), ↓reduceIte, h1, h2]
      ring_nf
    · have hdiv : 1 ≤ z / ε := (one_le_div hε).mpr hεz
      rw [bumpFn_of_le hz hεz, Real.smoothTransition.one_of_one_le hdiv, sub_self]

/-- For `ε > 0`, `bumpFn ε` is `C^∞` on `ℝ`. -/
@[fun_prop]
theorem bumpFn_contDiff {ε : ℝ} (hε : 0 < ε) {m : ℕ∞} : ContDiff ℝ m (bumpFn ε) := by
  have hfun : bumpFn ε = fun z ↦ 1 - Real.smoothTransition (z / ε) :=
    funext (bumpFn_eq_one_sub_smoothTransition hε)
  rw [hfun]
  exact contDiff_const.sub (Real.smoothTransition.contDiff.comp (contDiff_id.div_const ε))

/-- For `ε > 0`, `bumpFn ε z ∈ [0, 1]` for all `z : ℝ`. -/
theorem bumpFn_mem_Icc {ε : ℝ} (hε : 0 < ε) (z : ℝ) : bumpFn ε z ∈ Icc (0 : ℝ) 1 := by
  rw [bumpFn_eq_one_sub_smoothTransition hε]
  exact ⟨sub_nonneg.mpr (Real.smoothTransition.le_one _),
    sub_le_self 1 (Real.smoothTransition.nonneg _)⟩

/-- For `ε > 0`, `0 ≤ bumpFn ε z`. -/
theorem bumpFn_nonneg {ε : ℝ} (hε : 0 < ε) (z : ℝ) : 0 ≤ bumpFn ε z :=
  (bumpFn_mem_Icc hε z).1

/-- For `ε > 0`, `bumpFn ε z ≤ 1`. -/
theorem bumpFn_le_one {ε : ℝ} (hε : 0 < ε) (z : ℝ) : bumpFn ε z ≤ 1 :=
  (bumpFn_mem_Icc hε z).2

/-- For `ε > 0` and `z < ε`, `0 < bumpFn ε z`. -/
theorem bumpFn_pos_of_lt {ε z : ℝ} (hε : 0 < ε) (hz : z < ε) : 0 < bumpFn ε z := by
  rw [bumpFn_eq_one_sub_smoothTransition hε]
  exact sub_pos.mpr (Real.smoothTransition.lt_one_of_lt_one ((div_lt_one hε).mpr hz))

/-- For `ε > 0` and `0 < z`, `bumpFn ε z < 1`. -/
theorem bumpFn_lt_one_of_pos {ε z : ℝ} (hε : 0 < ε) (hz : 0 < z) : bumpFn ε z < 1 := by
  rw [bumpFn_eq_one_sub_smoothTransition hε]
  exact sub_lt_self 1 (Real.smoothTransition.pos_of_pos (div_pos hz hε))

/-- For `ε > 0`, `bumpFn ε` is antitone on `ℝ`. -/
theorem bumpFn_antitone {ε : ℝ} (hε : 0 < ε) : Antitone (bumpFn ε) := by
  intro x y hxy
  rw [bumpFn_eq_one_sub_smoothTransition hε, bumpFn_eq_one_sub_smoothTransition hε]
  exact sub_le_sub_left (Real.smoothTransition.monotone (div_le_div_of_nonneg_right hxy hε.le)) 1

/-- For `ε > 0`, `bumpFn ε z = 1` if and only if `z ≤ 0`. -/
theorem bumpFn_eq_one_iff {ε : ℝ} (hε : 0 < ε) (z : ℝ) : bumpFn ε z = 1 ↔ z ≤ 0 := by
  rw [bumpFn_eq_one_sub_smoothTransition hε, sub_eq_self,
    Real.smoothTransition.zero_iff_nonpos, div_nonpos_iff]
  constructor
  · rintro (⟨-, h2⟩ | ⟨h1, -⟩)
    · linarith
    · exact h1
  · intro hz
    exact Or.inr ⟨hz, hε.le⟩

/-- For `ε > 0`, `subBumpFn ε j` is `C^∞` on `EuclideanSpace ℝ (Fin N)`. -/
@[fun_prop]
theorem subBumpFn_contDiff {N : ℕ} {ε : ℝ} (hε : 0 < ε) (j : Fin N) {m : ℕ∞} :
    ContDiff ℝ m (subBumpFn ε j) :=
  (bumpFn_contDiff hε).comp
    (((contDiff_id (E := EuclideanSpace ℝ (Fin N))).sub contDiff_const).norm_sq ℝ)

/-- `subBumpFn ε j X ∈ [0, 1]` for `ε > 0`. -/
theorem subBumpFn_mem_Icc {N : ℕ} {ε : ℝ} (hε : 0 < ε) (j : Fin N)
    (X : EuclideanSpace ℝ (Fin N)) : subBumpFn ε j X ∈ Icc (0 : ℝ) 1 :=
  bumpFn_mem_Icc hε _

/-- At the `j`-th unit basis equilibrium `basisVec j`, `subBumpFn ε j (basisVec j) = 1`. -/
@[simp]
theorem subBumpFn_basisVec_self {N : ℕ} (ε : ℝ) (j : Fin N) :
    subBumpFn ε j (basisVec j) = 1 := by
  rw [subBumpFn_def]
  simp

/-- `subBumpFn ε j X = 1` if and only if `X = basisVec j` (for `ε > 0`). -/
theorem subBumpFn_eq_one_iff {N : ℕ} {ε : ℝ} (hε : 0 < ε) (j : Fin N)
    (X : EuclideanSpace ℝ (Fin N)) : subBumpFn ε j X = 1 ↔ X = basisVec j := by
  rw [subBumpFn_def, bumpFn_eq_one_iff hε]
  constructor
  · intro h
    have h0 : ‖X - basisVec j‖ ^ 2 = 0 := le_antisymm h (sq_nonneg _)
    exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp h0))
  · rintro rfl
    simp

/-- `subBumpFn ε j X = 0` whenever `ε ≤ ‖X - basisVec j‖ ^ 2` and `0 < ε`. -/
theorem subBumpFn_eq_zero_of_le_sq_norm {N : ℕ} {ε : ℝ} (hε : 0 < ε) (j : Fin N)
    {X : EuclideanSpace ℝ (Fin N)} (hdist : ε ≤ ‖X - basisVec j‖ ^ 2) :
    subBumpFn ε j X = 0 :=
  bumpFn_of_pos_of_le hε hdist

/-- The squared distance between two distinct basis vectors `basisVec j` and `basisVec k` is `2`. -/
theorem norm_sq_basisVec_sub_basisVec {N : ℕ} {j k : Fin N} (hjk : j ≠ k) :
    ‖basisVec j - basisVec k‖ ^ 2 = 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  have hterm : ∀ i : Fin N, ‖(basisVec j - basisVec k) i‖ ^ 2 =
      (if i = j then (1 : ℝ) else 0) + (if i = k then 1 else 0) := by
    intro i
    simp only [PiLp.sub_apply, basisVec_apply, Real.norm_eq_abs, sq_abs]
    by_cases hij : i = j
    · subst hij
      simp [hjk]
    · by_cases hik : i = k
      · subst hik
        simp [Ne.symm hjk]
      · simp [hij, hik]
  rw [Finset.sum_congr rfl fun i _ ↦ hterm i, Finset.sum_add_distrib]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  norm_num

/-- The distance between two distinct basis vectors `basisVec j` and `basisVec k` is `√2`. -/
theorem dist_basisVec_ne {N : ℕ} {j k : Fin N} (hjk : j ≠ k) :
    dist (basisVec j) (basisVec k) = Real.sqrt 2 := by
  rw [dist_eq_norm, ← Real.sqrt_sq (norm_nonneg _), norm_sq_basisVec_sub_basisVec hjk]

/-- For any `X : EuclideanSpace ℝ (Fin N)` and `j ≠ k`, `‖X - e_j‖^2 + ‖X - e_k‖^2 ≥ 1`. -/
theorem sq_norm_add_sq_norm_ge_one {N : ℕ} {j k : Fin N} (hjk : j ≠ k)
    (X : EuclideanSpace ℝ (Fin N)) :
    1 ≤ ‖X - basisVec j‖ ^ 2 + ‖X - basisVec k‖ ^ 2 := by
  have htri : dist (basisVec j) (basisVec k) ≤ dist X (basisVec j) + dist X (basisVec k) :=
    dist_triangle_left (basisVec j) (basisVec k) X
  rw [dist_eq_norm, dist_eq_norm, dist_eq_norm] at htri
  have hsq2 : 2 ≤ (‖X - basisVec j‖ + ‖X - basisVec k‖) ^ 2 := by
    have h2 : ‖basisVec j - basisVec k‖ ^ 2 = 2 := norm_sq_basisVec_sub_basisVec hjk
    have hnonneg : 0 ≤ ‖basisVec j - basisVec k‖ := norm_nonneg _
    nlinarith [htri, h2, hnonneg]
  nlinarith [sq_nonneg (‖X - basisVec j‖ - ‖X - basisVec k‖)]

/-- Disjointness of supports of `subBumpFn ε j` and `subBumpFn ε k` (`j ≠ k`) holds under
`0 < ε ≤ 1 / 2` (since `‖X - Ξ^j‖^2 + ‖X - Ξ^k‖^2 ≥ 1`). -/
theorem subBumpFn_disjoint_of_le_half {N : ℕ} {ε : ℝ} (hε0 : 0 < ε) (hε : ε ≤ 1 / 2)
    {j k : Fin N} (hjk : j ≠ k) (X : EuclideanSpace ℝ (Fin N)) :
    subBumpFn ε j X = 0 ∨ subBumpFn ε k X = 0 := by
  have hsum := sq_norm_add_sq_norm_ge_one hjk X
  rcases le_or_gt ε (‖X - basisVec j‖ ^ 2) with hj | hj
  · exact Or.inl (subBumpFn_eq_zero_of_le_sq_norm hε0 j hj)
  · exact Or.inr (subBumpFn_eq_zero_of_le_sq_norm hε0 k (by linarith))

/-- At a different basis equilibrium `basisVec k` (`k ≠ j`), `subBumpFn ε j (basisVec k) = 0` for
any `0 < ε ≤ 2` (in particular for `0 < ε < √2 / 2`). -/
theorem subBumpFn_basisVec_of_ne {N : ℕ} {ε : ℝ} (hε0 : 0 < ε) (hε2 : ε ≤ 2)
    {j k : Fin N} (hjk : j ≠ k) :
    subBumpFn ε j (basisVec k) = 0 := by
  apply subBumpFn_eq_zero_of_le_sq_norm hε0 j
  rw [norm_sub_rev, norm_sq_basisVec_sub_basisVec hjk]
  exact hε2

end BumpProperties

section InvariantSubspacesAndSymmetry

/-- Every unit basis vector `basisVec j` has Euclidean norm `1`. -/
@[simp]
theorem norm_sq_basisVec {n : ℕ} (j : Fin n) : ‖basisVec j‖ ^ 2 = 1 := by
  rw [EuclideanSpace.norm_sq_eq]
  simp [basisVec_apply]

/-- Every unit basis vector `basisVec j` is an equilibrium of `simplexVF a` provided `a j j = 0`. -/
@[simp]
theorem simplexVF_basisVec {n : ℕ} {a : Matrix (Fin n) (Fin n) ℝ} (hdiag : ∀ i, a i i = 0)
    (j : Fin n) : simplexVF a (basisVec j) = 0 := by
  ext i
  simp only [simplexVF_apply, basisVec_apply, PiLp.zero_apply]
  by_cases hij : i = j
  · subst hij
    simp [norm_sq_basisVec, hdiag]
  · simp [hij]

/-- On the hyperplane `{X_j = 0}`, the `j`-th superstructure component of
`simplexSimplexAdaptedVF` vanishes. -/
theorem simplexSimplexAdaptedVF_inl_eq_zero {N : ℕ} {n : Fin N → ℕ}
    (a : Matrix (Fin N) (Fin N) ℝ) (α : ∀ j : Fin N, Matrix (Fin (n j)) (Fin (n j)) ℝ)
    (ε Φ Ψ Ω : ℝ) {x : HierSpace N n} {j : Fin N} (hxj : x (Sum.inl j) = 0) :
    simplexSimplexAdaptedVF a α ε Φ Ψ Ω x (Sum.inl j) = 0 := by
  simp [hxj]

/-- On the hyperplane `{x^j_i = 0}`, the `(j, i)`-th substructure component of
`simplexSimplexAdaptedVF` vanishes. -/
theorem simplexSimplexAdaptedVF_inr_eq_zero {N : ℕ} {n : Fin N → ℕ}
    (a : Matrix (Fin N) (Fin N) ℝ) (α : ∀ j : Fin N, Matrix (Fin (n j)) (Fin (n j)) ℝ)
    (ε Φ Ψ Ω : ℝ) {x : HierSpace N n} {j : Fin N} {i : Fin (n j)}
    (hxji : x (Sum.inr ⟨j, i⟩) = 0) :
    simplexSimplexAdaptedVF a α ε Φ Ψ Ω x (Sum.inr ⟨j, i⟩) = 0 := by
  simp [hxji]

/-- Projection of `sliceEmbed j y` onto the superstructure coordinates equals `basisVec j`. -/
@[simp]
theorem superProj_sliceEmbed {N : ℕ} {n : Fin N → ℕ} (j : Fin N)
    (y : EuclideanSpace ℝ (Fin (n j))) :
    superProj (sliceEmbed j y) = basisVec j := by
  ext l
  simp

/-- Projection of `sliceEmbed j y` onto the `j`-th substructure coordinates equals `y`. -/
@[simp]
theorem subProj_sliceEmbed_self {N : ℕ} {n : Fin N → ℕ} (j : Fin N)
    (y : EuclideanSpace ℝ (Fin (n j))) :
    subProj (sliceEmbed j y) j = y := by
  ext i
  simp

/-- Projection of `sliceEmbed j y` onto the `l`-th substructure (`l ≠ j`) is `0`. -/
@[simp]
theorem subProj_sliceEmbed_of_ne {N : ℕ} {n : Fin N → ℕ} {j l : Fin N} (hl : l ≠ j)
    (y : EuclideanSpace ℝ (Fin (n j))) :
    subProj (sliceEmbed j y) l = 0 := by
  ext i
  simp [hl]

/-- On `affineSlice N n j` (i.e., `sliceEmbed j y`), assuming `a j j = 0`,
`simplexSimplexAdaptedVF` has zero superstructure components, zero components on all `l ≠ j`
substructures, and equals `Ψ • simplexVF (α j) y` on the `j`-th substructure. -/
theorem simplexSimplexAdaptedVF_sliceEmbed {N : ℕ} {n : Fin N → ℕ}
    {a : Matrix (Fin N) (Fin N) ℝ} (hdiag : ∀ j, a j j = 0)
    (α : ∀ j : Fin N, Matrix (Fin (n j)) (Fin (n j)) ℝ)
    (ε Φ Ψ Ω : ℝ) (j : Fin N) (y : EuclideanSpace ℝ (Fin (n j))) :
    simplexSimplexAdaptedVF a α ε Φ Ψ Ω (sliceEmbed j y) =
      WithLp.toLp 2 fun idx ↦
        match idx with
        | Sum.inl _ => 0
        | Sum.inr ⟨l, i⟩ => if h : l = j then Ψ * simplexVF (α j) y (h ▸ i) else 0 := by
  ext idx
  rcases idx with l | ⟨l, i⟩
  · simp [simplexVF_basisVec hdiag]
  · by_cases hlj : l = j
    · subst hlj
      simp [subBumpFn_basisVec_self]
    · simp [hlj]

/-- Every embedded basis vector `sliceEmbed j (basisVec i)` (`ξ^j_i`) is an equilibrium of
`simplexSimplexAdaptedVF` whenever `a j j = 0` and `α j i i = 0`. -/
@[simp]
theorem simplexSimplexAdaptedVF_eq_zero_at_basisVec {N : ℕ} {n : Fin N → ℕ}
    {a : Matrix (Fin N) (Fin N) ℝ} (ha : ∀ j, a j j = 0)
    {α : ∀ j : Fin N, Matrix (Fin (n j)) (Fin (n j)) ℝ} (hα : ∀ j i, α j i i = 0)
    (ε Φ Ψ Ω : ℝ) (j : Fin N) (i : Fin (n j)) :
    simplexSimplexAdaptedVF a α ε Φ Ψ Ω (sliceEmbed j (basisVec i)) = 0 := by
  rw [simplexSimplexAdaptedVF_sliceEmbed ha]
  ext idx
  rcases idx with l | ⟨l, k⟩
  · simp
  · by_cases hlj : l = j
    · subst hlj
      simp [simplexVF_basisVec (hα l)]
    · simp [hlj]

/-- Coordinate reflection operator `subReflect σ` flipping the sign of each substructure coordinate
`x^j_i` by `σ j i ∈ {+1, -1}` while leaving superstructure coordinates `X` fixed. -/
noncomputable def subReflect {N : ℕ} {n : Fin N → ℕ} (σ : ∀ j : Fin N, Fin (n j) → ℤ)
    (x : HierSpace N n) : HierSpace N n :=
  WithLp.toLp 2 fun idx ↦
    match idx with
    | Sum.inl j => x (Sum.inl j)
    | Sum.inr ⟨j, i⟩ => ((σ j i : ℝ) * x (Sum.inr ⟨j, i⟩))

/-- Definitional unfolding of `subReflect`. -/
lemma subReflect_def {N : ℕ} {n : Fin N → ℕ} (σ : ∀ j : Fin N, Fin (n j) → ℤ)
    (x : HierSpace N n) :
    subReflect σ x =
      WithLp.toLp 2 fun idx ↦
        match idx with
        | Sum.inl j => x (Sum.inl j)
        | Sum.inr ⟨j, i⟩ => ((σ j i : ℝ) * x (Sum.inr ⟨j, i⟩)) :=
  rfl

/-- Superstructure coordinate of `subReflect σ x`. -/
@[simp]
theorem subReflect_inl {N : ℕ} {n : Fin N → ℕ} (σ : ∀ j : Fin N, Fin (n j) → ℤ)
    (x : HierSpace N n) (j : Fin N) :
    subReflect σ x (Sum.inl j) = x (Sum.inl j) :=
  rfl

/-- Substructure coordinate of `subReflect σ x`. -/
@[simp]
theorem subReflect_inr {N : ℕ} {n : Fin N → ℕ} (σ : ∀ j : Fin N, Fin (n j) → ℤ)
    (x : HierSpace N n) (j : Fin N) (i : Fin (n j)) :
    subReflect σ x (Sum.inr ⟨j, i⟩) = (σ j i : ℝ) * x (Sum.inr ⟨j, i⟩) :=
  rfl

/-- `simplexSimplexAdaptedVF` is equivariant with respect to the full substructure reflection
group `ℤ₂^{n₁} × ⋯ × ℤ₂^{n_N}` (`Section 3.3`, Robustness). -/
theorem simplexSimplexAdaptedVF_sub_reflection_equivariant {N : ℕ} {n : Fin N → ℕ}
    (a : Matrix (Fin N) (Fin N) ℝ) (α : ∀ j : Fin N, Matrix (Fin (n j)) (Fin (n j)) ℝ)
    (ε Φ Ψ Ω : ℝ) (σ : ∀ j : Fin N, Fin (n j) → ℤ)
    (hσ : ∀ j i, (σ j i : ℝ) ^ 2 = 1) (x : HierSpace N n) :
    simplexSimplexAdaptedVF a α ε Φ Ψ Ω (subReflect σ x) =
      subReflect σ (simplexSimplexAdaptedVF a α ε Φ Ψ Ω x) := by
  have hsuper : superProj (subReflect σ x) = superProj x := by
    ext j
    simp
  have hnorm_sq : ∀ j : Fin N, ‖subProj (subReflect σ x) j‖ ^ 2 = ‖subProj x j‖ ^ 2 := by
    intro j
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp [mul_pow, hσ j k]
  ext idx
  rcases idx with j | ⟨j, i⟩
  · simp [hsuper]
  · have hsum : ∑ k : Fin (n j), α j k i * ((σ j k : ℝ) * x (Sum.inr ⟨j, k⟩)) ^ 2 =
        ∑ k : Fin (n j), α j k i * (x (Sum.inr ⟨j, k⟩)) ^ 2 := by
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      simp only [mul_pow, hσ j k, one_mul]
    simp only [simplexSimplexAdaptedVF_inr, simplexVF_apply, subProj_apply, subReflect_inr]
    rw [hsuper, hnorm_sq j, hsum]
    ring

/-- The superstructure subsystem `simplexVF a` is equivariant under all coordinate reflections
`ℤ₂^N`. -/
theorem simplexVF_reflection_equivariant {N : ℕ} (a : Matrix (Fin N) (Fin N) ℝ)
    (τ : Fin N → ℤ) (hτ : ∀ j, (τ j : ℝ) ^ 2 = 1) (X : EuclideanSpace ℝ (Fin N)) :
    simplexVF a (WithLp.toLp 2 fun j ↦ (τ j : ℝ) * X j) =
      WithLp.toLp 2 fun j ↦ (τ j : ℝ) * simplexVF a X j := by
  have hnorm : ‖WithLp.toLp 2 (fun j ↦ (τ j : ℝ) * X j)‖ ^ 2 = ‖X‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp [mul_pow, hτ k]
  ext j
  simp only [simplexVF_apply, hnorm]
  have hsum : ∑ k : Fin N, a k j * ((τ k : ℝ) * X k) ^ 2 = ∑ k : Fin N, a k j * (X k) ^ 2 := by
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [mul_pow, hτ k, one_mul]
  rw [hsum]
  ring

/-- Counterexample showing that `simplexSimplexVF` is NOT equivariant with respect to
superstructure coordinate reflections `X ↦ -X` (`Section 3.3`): at `x₀ = sliceEmbed 0 (basisVec i₀)`
(with `α 0 i₀ i₀ = 0`), `simplexSimplexVF` vanishes on `x₀`, whereas flipping `X ↦ -X` yields
nonzero `-1` in coordinate `(0, i₀)`. -/
theorem simplexSimplexVF_not_super_reflection_equivariant
    {N : ℕ} [NeZero N] {n : Fin N → ℕ} (hn0 : 0 < n 0)
    (a : Matrix (Fin N) (Fin N) ℝ) (α : ∀ j : Fin N, Matrix (Fin (n j)) (Fin (n j)) ℝ)
    (hα : α 0 ⟨0, hn0⟩ ⟨0, hn0⟩ = 0) {ε : ℝ} (hε0 : 0 < ε) (hε4 : ε ≤ 4) :
    let i₀ : Fin (n 0) := ⟨0, hn0⟩
    let x₀ : HierSpace N n := sliceEmbed 0 (basisVec i₀)
    let negSuper : HierSpace N n → HierSpace N n := fun x ↦
      WithLp.toLp 2 fun idx ↦
        match idx with
        | Sum.inl j => -x (Sum.inl j)
        | Sum.inr p => x (Sum.inr p)
    simplexSimplexVF a α ε (negSuper x₀) ≠ negSuper (simplexSimplexVF a α ε x₀) := by
  intro i₀ x₀ negSuper hEq
  have hcomp := congrArg (fun v : HierSpace N n ↦ v (Sum.inr ⟨0, i₀⟩)) hEq
  have hnorm4 : ‖-basisVec (0 : Fin N) - basisVec 0‖ ^ 2 = 4 := by
    have heq : -basisVec (0 : Fin N) - basisVec 0 = (-2 : ℝ) • basisVec 0 := by
      ext j
      simp only [PiLp.sub_apply, PiLp.neg_apply, PiLp.smul_apply, basisVec_apply, smul_eq_mul]
      split_ifs <;> ring
    rw [heq, norm_smul, Real.norm_eq_abs, mul_pow, norm_sq_basisVec]
    norm_num
  have hsuper_neg : superProj (negSuper x₀) = -basisVec 0 := by
    ext j
    simp [negSuper, x₀]
  have hbump0 : subBumpFn ε 0 (superProj (negSuper x₀)) = 0 := by
    rw [hsuper_neg]
    exact subBumpFn_eq_zero_of_le_sq_norm hε0 0 (hnorm4 ▸ hε4)
  have hsuper_pos : superProj x₀ = basisVec 0 := by
    simp [x₀]
  have hbump1 : subBumpFn ε 0 (superProj x₀) = 1 := by
    rw [hsuper_pos, subBumpFn_basisVec_self]
  have hneg_val : negSuper x₀ (Sum.inr ⟨0, i₀⟩) = 1 := by
    simp [negSuper, x₀, i₀]
  have hlhs : simplexSimplexVF a α ε (negSuper x₀) (Sum.inr ⟨0, i₀⟩) = -1 := by
    simp [simplexSimplexVF_apply, simplexSimplexAdaptedVF_inr, hbump0, hneg_val]
  have hsub_val : subProj x₀ 0 = basisVec i₀ := by
    simp [x₀]
  have hzero : simplexVF (α 0) (basisVec i₀) i₀ = 0 := by
    rw [simplexVF_apply, norm_sq_basisVec, sub_self, zero_add]
    have hsum : ∑ k : Fin (n 0), α 0 k i₀ * (basisVec i₀ k) ^ 2 = 0 := by
      rw [Finset.sum_eq_single i₀]
      · simp [i₀, hα]
      · intro k _ hk
        simp [hk]
      · intro h
        exact False.elim (h (Finset.mem_univ _))
    rw [hsum, mul_zero]
  have hrhs : negSuper (simplexSimplexVF a α ε x₀) (Sum.inr ⟨0, i₀⟩) = 0 := by
    change (simplexSimplexVF a α ε x₀) (Sum.inr ⟨0, i₀⟩) = 0
    simp only [simplexSimplexVF_apply, simplexSimplexAdaptedVF_inr, hbump1, hsub_val,
      sub_self, mul_zero, zero_mul, sub_zero, mul_one, one_mul]
    exact hzero
  rw [hlhs, hrhs] at hcomp
  norm_num at hcomp

end InvariantSubspacesAndSymmetry

end Papers.arxiv_2603_06157
