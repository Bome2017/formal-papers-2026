module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Othmane Aboussaad, Adam Miraoui, Boumediene Hamzi, Houman Owhadi, "Adaptive Kernel Selection for
Kernelized Diffusion Maps", arXiv:2604.18402 (v1), https://arxiv.org/abs/2604.18402v1, published in
Physica A: Statistical Mechanics and its Applications 700 (2026) 131853,
https://doi.org/10.1016/j.physa.2026.131853. Original paper copyright (c) 2026 the authors,
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import PaperLib.Analysis.Matrix.OrthogonalProcrustes

/-!
# Eigenfunction Identifiability, Sign Fixing, Orthogonal Procrustes, and Subspace Alignment

Formalization of the eigenfunction gauge-fixing and subspace identifiability results from Othmane
Aboussaad, Adam Miraoui, Boumediene Hamzi, and Houman Owhadi, *Adaptive Kernel Selection for
Kernelized Diffusion Maps* (`arXiv:2604.18402v1`, <https://arxiv.org/abs/2604.18402v1>):

1. **Sign-fixing by anchoring**: uniqueness of the sign representative in `{u, -u}` having
   strictly positive inner product with an anchor `a` (`⟪a, u⟫_ℝ ≠ 0`), together with strict
   minimization of the squared Euclidean distance `w ↦ ‖w - a‖ ^ 2` (in both
   `EuclideanSpace ℝ (Fin N)` and coordinate `Fin N → ℝ` form).
2. **Orthogonal Procrustes alignment**: variational minimum
   `2 * r - 2 * Matrix.nuclearNorm (Utildeᵀ * U)` and explicit singular value decomposition
   minimizer `Q_star = M * Vᵀ ∈ OrthogonalGroupMatrix r` for `min_{Q ∈ O(r)} ‖Utilde * Q - U‖_F^2`,
   along with uniqueness when `Utildeᵀ * U` is nonsingular.
3. **Empirical $L^2(\mu)$ gauge constraints and $\mathrm{SubR}^2$ invariance**: empirical
   centering and orthonormality (`IsEmpOrthonormalCentered`), rescaling by `(√N)⁻¹` to
   column-orthonormal matrices (`HasOrthonormalCols`), column-space invariance under `O(r)`, and
   the subspace projection score `subR2Score` with `O(r)` invariance, `[0, 1]` bounds, and
   characterization of `subR2Score = 1`.

## Main declarations

- **Sign-fixing by anchoring**: `KernelizedDiffusionMaps.signAnchor`,
  `KernelizedDiffusionMaps.signAnchor_def`,
  `KernelizedDiffusionMaps.signAnchor_pos_of_inner_pos`,
  `KernelizedDiffusionMaps.signAnchor_neg_of_inner_nonpos`,
  `KernelizedDiffusionMaps.signAnchor_sq`, `KernelizedDiffusionMaps.abs_signAnchor`,
  `KernelizedDiffusionMaps.signAnchor_ne_zero`, `KernelizedDiffusionMaps.signAnchor_mem_pair`,
  `KernelizedDiffusionMaps.signAligned`, `KernelizedDiffusionMaps.signAligned_def`,
  `KernelizedDiffusionMaps.norm_signAligned`, `KernelizedDiffusionMaps.inner_signAligned_right`,
  `KernelizedDiffusionMaps.signAligned_mem_pair`,
  `KernelizedDiffusionMaps.inner_signAligned_pos`,
  `KernelizedDiffusionMaps.exists_unique_pos_inner_sign`,
  `KernelizedDiffusionMaps.sign_fixing_unique_min`, `KernelizedDiffusionMaps.signAnchorVec`,
  `KernelizedDiffusionMaps.signAnchorVec_def`, `KernelizedDiffusionMaps.signAnchorVec_toLp`,
  `KernelizedDiffusionMaps.signAlignedVec`, `KernelizedDiffusionMaps.signAlignedVec_def`,
  `KernelizedDiffusionMaps.toLp_signAlignedVec`,
  `KernelizedDiffusionMaps.signAlignedVec_mem_pair`,
  `KernelizedDiffusionMaps.sign_fixing_unique_min_vec`.
- **Orthogonal Procrustes alignment**: `KernelizedDiffusionMaps.OrthogonalGroupMatrix`,
  `KernelizedDiffusionMaps.orthogonalGroupMatrix_def`,
  `KernelizedDiffusionMaps.mem_orthogonalGroupMatrix_iff`,
  `KernelizedDiffusionMaps.one_mem_orthogonalGroupMatrix`,
  `KernelizedDiffusionMaps.transpose_mem_orthogonalGroupMatrix`,
  `KernelizedDiffusionMaps.mul_mem_orthogonalGroupMatrix`,
  `KernelizedDiffusionMaps.mul_transpose_mem_orthogonalGroupMatrix`,
  `KernelizedDiffusionMaps.HasOrthonormalCols`, `KernelizedDiffusionMaps.hasOrthonormalCols_def`,
  `KernelizedDiffusionMaps.hasOrthonormalCols_iff`,
  `KernelizedDiffusionMaps.hasOrthonormalCols_one`,
  `KernelizedDiffusionMaps.hasOrthonormalCols_mul_orthogonal`,
  `KernelizedDiffusionMaps.frobenius_norm_sq_of_hasOrthonormalCols`,
  `KernelizedDiffusionMaps.procrustes_isLeast`,
  `KernelizedDiffusionMaps.procrustes_svd_minimizer`,
  `KernelizedDiffusionMaps.exists_procrustes_svd_minimizer`,
  `KernelizedDiffusionMaps.procrustes_unique_minimizer_of_det_ne_zero`.
- **Empirical $L^2(\mu)$ gauge constraints & $\mathrm{SubR}^2$**:
  `KernelizedDiffusionMaps.IsEmpOrthonormalCentered`,
  `KernelizedDiffusionMaps.isEmpOrthonormalCentered_def`,
  `KernelizedDiffusionMaps.isEmpOrthonormalCentered_iff`,
  `KernelizedDiffusionMaps.isEmpOrthonormalCentered_iff_gram`,
  `KernelizedDiffusionMaps.isEmpOrthonormalCentered_mul_orthogonal`,
  `KernelizedDiffusionMaps.range_mulVecLin_mul_orthogonal`,
  `KernelizedDiffusionMaps.hasOrthonormalCols_inv_sqrt_smul_of_isEmpOrthonormalCentered`,
  `KernelizedDiffusionMaps.isEmpOrthonormalCentered_iff_centered_and_hasOrthonormalCols`,
  `KernelizedDiffusionMaps.subR2Score`, `KernelizedDiffusionMaps.subR2Score_def`,
  `KernelizedDiffusionMaps.subR2Score_eq_sum_sq`, `KernelizedDiffusionMaps.subR2Score_nonneg`,
  `KernelizedDiffusionMaps.subR2Score_zero_left`, `KernelizedDiffusionMaps.subR2Score_zero_right`,
  `KernelizedDiffusionMaps.subR2Score_mul_orthogonal`,
  `KernelizedDiffusionMaps.subR2Score_orthogonal_mul`, `KernelizedDiffusionMaps.subR2Score_self`,
  `KernelizedDiffusionMaps.subR2Score_le_one`, `KernelizedDiffusionMaps.one_sub_subR2Score_eq`,
  `KernelizedDiffusionMaps.subR2Score_eq_one_iff`,
  `KernelizedDiffusionMaps.subR2Score_inv_sqrt_smul`.

## Source correspondence

- `main_19042026.tex`:
  - Section 4.5, `\label{prop:sign-fixing}`:
    `KernelizedDiffusionMaps.signAnchor` through
    `KernelizedDiffusionMaps.sign_fixing_unique_min_vec`.
  - Section 4.5, `\label{prop:procrustes}`:
    `KernelizedDiffusionMaps.OrthogonalGroupMatrix` through
    `KernelizedDiffusionMaps.procrustes_unique_minimizer_of_det_ne_zero`.
  - Section 3 (`\eqref{eq:normalize-orth}`) and Appendix:
    `KernelizedDiffusionMaps.IsEmpOrthonormalCentered` through
    `KernelizedDiffusionMaps.isEmpOrthonormalCentered_iff_centered_and_hasOrthonormalCols`.
  - Section 5.1 (`\label{subsec:exp-protocol}`, $\mathrm{SubR}^2$ metric):
    `KernelizedDiffusionMaps.subR2Score` through `KernelizedDiffusionMaps.subR2Score_inv_sqrt_smul`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open scoped Matrix InnerProductSpace

namespace KernelizedDiffusionMaps

/-! ### 1. Sign-Fixing by Anchoring -/

section SignFixing

/-- Sign-fixing multiplier `±1` for a vector `u` relative to an anchor `a`, chosen as `1` when
`0 < ⟪a, u⟫_ℝ` and `-1` otherwise. -/
def signAnchor {N : ℕ} (a u : EuclideanSpace ℝ (Fin N)) : ℝ :=
  if 0 < ⟪a, u⟫_ℝ then 1 else -1

/-- Definitional expansion of `signAnchor`. -/
theorem signAnchor_def {N : ℕ} (a u : EuclideanSpace ℝ (Fin N)) :
    signAnchor a u = if 0 < ⟪a, u⟫_ℝ then 1 else -1 := rfl

/-- When `0 < ⟪a, u⟫_ℝ`, the sign anchor multiplier equals `1`. -/
@[simp]
theorem signAnchor_pos_of_inner_pos {N : ℕ} {a u : EuclideanSpace ℝ (Fin N)}
    (h : 0 < ⟪a, u⟫_ℝ) : signAnchor a u = 1 := by
  simp [signAnchor_def, h]

/-- When `¬ 0 < ⟪a, u⟫_ℝ`, the sign anchor multiplier equals `-1`. -/
@[simp]
theorem signAnchor_neg_of_inner_nonpos {N : ℕ} {a u : EuclideanSpace ℝ (Fin N)}
    (h : ¬ 0 < ⟪a, u⟫_ℝ) : signAnchor a u = -1 := by
  simp [signAnchor_def, h]

/-- The sign anchor multiplier always squares to `1`. -/
@[simp]
theorem signAnchor_sq {N : ℕ} (a u : EuclideanSpace ℝ (Fin N)) :
    signAnchor a u ^ 2 = 1 := by
  by_cases h : 0 < ⟪a, u⟫_ℝ <;> simp [h]

/-- The sign anchor multiplier has absolute value `1`. -/
@[simp]
theorem abs_signAnchor {N : ℕ} (a u : EuclideanSpace ℝ (Fin N)) :
    |signAnchor a u| = 1 := by
  by_cases h : 0 < ⟪a, u⟫_ℝ <;> simp [h]

/-- The sign anchor multiplier is nonzero. -/
theorem signAnchor_ne_zero {N : ℕ} (a u : EuclideanSpace ℝ (Fin N)) :
    signAnchor a u ≠ 0 := by
  by_cases h : 0 < ⟪a, u⟫_ℝ <;> simp [h]

/-- The sign anchor multiplier belongs to `{1, -1}`. -/
theorem signAnchor_mem_pair {N : ℕ} (a u : EuclideanSpace ℝ (Fin N)) :
    signAnchor a u ∈ ({1, -1} : Set ℝ) := by
  by_cases h : 0 < ⟪a, u⟫_ℝ <;> simp [h]

/-- Anchor-aligned representative of `{u, -u}` obtained by scaling `u` by `signAnchor a u`. -/
def signAligned {N : ℕ} (a u : EuclideanSpace ℝ (Fin N)) : EuclideanSpace ℝ (Fin N) :=
  signAnchor a u • u

/-- Definitional expansion of `signAligned`. -/
theorem signAligned_def {N : ℕ} (a u : EuclideanSpace ℝ (Fin N)) :
    signAligned a u = signAnchor a u • u := rfl

/-- Scaling by `signAnchor a u` preserves Euclidean norm. -/
@[simp]
theorem norm_signAligned {N : ℕ} (a u : EuclideanSpace ℝ (Fin N)) :
    ‖signAligned a u‖ = ‖u‖ := by
  rw [signAligned_def, norm_smul, Real.norm_eq_abs, abs_signAnchor, one_mul]

/-- The inner product of `a` with `signAligned a u` equals `|⟪a, u⟫_ℝ|`. -/
@[simp]
theorem inner_signAligned_right {N : ℕ} (a u : EuclideanSpace ℝ (Fin N)) :
    ⟪a, signAligned a u⟫_ℝ = |⟪a, u⟫_ℝ| := by
  rw [signAligned_def, inner_smul_right]
  by_cases h : 0 < ⟪a, u⟫_ℝ
  · simp [h, abs_of_pos h]
  · simp [h, abs_of_nonpos (not_lt.mp h)]

/-- The aligned vector `signAligned a u` belongs to the pair `{u, -u}`. -/
theorem signAligned_mem_pair {N : ℕ} (a u : EuclideanSpace ℝ (Fin N)) :
    signAligned a u ∈ ({u, -u} : Set (EuclideanSpace ℝ (Fin N))) := by
  rw [signAligned_def]
  by_cases h : 0 < ⟪a, u⟫_ℝ <;> simp [h]

/-- When `⟪a, u⟫_ℝ ≠ 0`, the aligned vector `signAligned a u` has strictly positive inner product
with `a`. -/
theorem inner_signAligned_pos {N : ℕ} {a u : EuclideanSpace ℝ (Fin N)}
    (hau : ⟪a, u⟫_ℝ ≠ 0) : 0 < ⟪a, signAligned a u⟫_ℝ := by
  rw [inner_signAligned_right]
  exact abs_pos.mpr hau

/-- When `⟪a, u⟫_ℝ ≠ 0`, there is a unique sign `s ∈ {1, -1}` such that `0 < ⟪a, s • u⟫_ℝ`. -/
theorem exists_unique_pos_inner_sign {N : ℕ} {a u : EuclideanSpace ℝ (Fin N)}
    (hau : ⟪a, u⟫_ℝ ≠ 0) :
    ∃! s : ℝ, s ∈ ({1, -1} : Set ℝ) ∧ 0 < ⟪a, s • u⟫_ℝ := by
  refine ⟨signAnchor a u, ⟨signAnchor_mem_pair a u, inner_signAligned_pos hau⟩, ?_⟩
  rintro s ⟨hs_mem, hs_pos⟩
  rw [inner_smul_right] at hs_pos
  rcases Set.mem_insert_iff.mp hs_mem with rfl | hneg
  · rw [one_mul] at hs_pos
    exact (signAnchor_pos_of_inner_pos hs_pos).symm
  · rw [Set.mem_singleton_iff] at hneg
    subst hneg
    have hlt : ¬ 0 < ⟪a, u⟫_ℝ := by linarith
    exact (signAnchor_neg_of_inner_nonpos hlt).symm

private lemma norm_sub_sq_unit_of_mem_pair {N : ℕ} {u a w : EuclideanSpace ℝ (Fin N)}
    (hu : ‖u‖ = 1) (hw : w ∈ ({u, -u} : Set (EuclideanSpace ℝ (Fin N)))) :
    ‖w - a‖ ^ 2 = 1 + ‖a‖ ^ 2 - 2 * ⟪a, w⟫_ℝ := by
  have hwnorm : ‖w‖ = 1 := by
    rcases Set.mem_insert_iff.mp hw with rfl | hneg
    · exact hu
    · rw [Set.mem_singleton_iff.mp hneg, norm_neg, hu]
  rw [norm_sub_sq_real, hwnorm, real_inner_comm]
  ring

/-- **Anchoring resolves sign ambiguity**: for a unit vector `u` and anchor `a` with
`⟪a, u⟫_ℝ ≠ 0`, `v := signAligned a u` is the unique element of `{u, -u}` satisfying
`0 < ⟪a, v⟫_ℝ`, achieves `‖v - a‖ ^ 2 = 1 + ‖a‖ ^ 2 - 2 * |⟪a, u⟫_ℝ|`, and strictly minimizes
`w ↦ ‖w - a‖ ^ 2` over `{u, -u}`. -/
theorem sign_fixing_unique_min {N : ℕ} {u a : EuclideanSpace ℝ (Fin N)}
    (hu : ‖u‖ = 1) (hau : ⟪a, u⟫_ℝ ≠ 0) :
    let v := signAligned a u
    (v ∈ ({u, -u} : Set (EuclideanSpace ℝ (Fin N))) ∧ 0 < ⟪a, v⟫_ℝ ∧
        ∀ w ∈ ({u, -u} : Set (EuclideanSpace ℝ (Fin N))), 0 < ⟪a, w⟫_ℝ → w = v) ∧
      ‖v - a‖ ^ 2 = 1 + ‖a‖ ^ 2 - 2 * |⟪a, u⟫_ℝ| ∧
      (∀ w ∈ ({u, -u} : Set (EuclideanSpace ℝ (Fin N))), w ≠ v → ‖v - a‖ ^ 2 < ‖w - a‖ ^ 2) ∧
      IsLeast ((fun w : EuclideanSpace ℝ (Fin N) ↦ ‖w - a‖ ^ 2) '' {u, -u}) (‖v - a‖ ^ 2) := by
  intro v
  have hv_mem : v ∈ ({u, -u} : Set (EuclideanSpace ℝ (Fin N))) := signAligned_mem_pair a u
  have hv_pos : 0 < ⟪a, v⟫_ℝ := inner_signAligned_pos hau
  have hv_uniq : ∀ w ∈ ({u, -u} : Set (EuclideanSpace ℝ (Fin N))), 0 < ⟪a, w⟫_ℝ → w = v := by
    intro w hw hw_pos
    rcases Set.mem_insert_iff.mp hw with rfl | hneg
    · simp only [v, signAligned_def, signAnchor_pos_of_inner_pos hw_pos, one_smul]
    · rw [Set.mem_singleton_iff.mp hneg] at hw_pos ⊢
      rw [inner_neg_right] at hw_pos
      have hnot : ¬ 0 < ⟪a, u⟫_ℝ := by linarith
      simp only [v, signAligned_def, signAnchor_neg_of_inner_nonpos hnot, neg_one_smul]
  have hv_sq : ‖v - a‖ ^ 2 = 1 + ‖a‖ ^ 2 - 2 * |⟪a, u⟫_ℝ| := by
    rw [norm_sub_sq_unit_of_mem_pair hu hv_mem, inner_signAligned_right]
  have hv_strict :
      ∀ w ∈ ({u, -u} : Set (EuclideanSpace ℝ (Fin N))), w ≠ v → ‖v - a‖ ^ 2 < ‖w - a‖ ^ 2 := by
    intro w hw hwne
    have hw_neg : w = -v := by
      by_cases hpos : 0 < ⟪a, u⟫_ℝ
      · have hv_eq : v = u := by simp [v, signAligned_def, hpos]
        rcases Set.mem_insert_iff.mp hw with rfl | hneg
        · exact absurd hv_eq.symm hwne
        · rw [Set.mem_singleton_iff.mp hneg, hv_eq]
      · have hv_eq : v = -u := by simp [v, signAligned_def, hpos]
        rcases Set.mem_insert_iff.mp hw with rfl | hneg
        · rw [hv_eq, neg_neg]
        · exact absurd (Set.mem_singleton_iff.mp hneg |>.trans hv_eq.symm) hwne
    rw [norm_sub_sq_unit_of_mem_pair hu hv_mem, norm_sub_sq_unit_of_mem_pair hu hw, hw_neg,
      inner_neg_right]
    linarith
  have hv_least :
      IsLeast ((fun w : EuclideanSpace ℝ (Fin N) ↦ ‖w - a‖ ^ 2) '' {u, -u}) (‖v - a‖ ^ 2) := by
    refine ⟨⟨v, hv_mem, rfl⟩, ?_⟩
    rintro _ ⟨w, hw, rfl⟩
    rcases eq_or_ne w v with rfl | hwne
    · exact le_rfl
    · exact le_of_lt (hv_strict w hw hwne)
  exact ⟨⟨hv_mem, hv_pos, hv_uniq⟩, hv_sq, hv_strict, hv_least⟩

/-- Coordinate-vector sign-fixing multiplier `±1` for `u : Fin N → ℝ` relative to `a : Fin N → ℝ`.
-/
def signAnchorVec {N : ℕ} (a u : Fin N → ℝ) : ℝ :=
  if 0 < a ⬝ᵥ u then 1 else -1

/-- Definitional expansion of `signAnchorVec`. -/
theorem signAnchorVec_def {N : ℕ} (a u : Fin N → ℝ) :
    signAnchorVec a u = if 0 < a ⬝ᵥ u then 1 else -1 := rfl

private lemma inner_toLp_eq_dotProduct {N : ℕ} (x y : Fin N → ℝ) :
    ⟪WithLp.toLp 2 x, WithLp.toLp 2 y⟫_ℝ = x ⬝ᵥ y := by
  rw [PiLp.inner_apply]
  simp only [RCLike.inner_apply, conj_trivial, dotProduct, mul_comm]

private lemma norm_sq_toLp_eq_sum_sq {N : ℕ} (x : Fin N → ℝ) :
    ‖WithLp.toLp 2 x‖ ^ 2 = ∑ i, x i ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, inner_toLp_eq_dotProduct]
  simp only [dotProduct, sq]

private lemma norm_sub_sq_toLp {N : ℕ} (x y : Fin N → ℝ) :
    ‖WithLp.toLp 2 x - WithLp.toLp 2 y‖ ^ 2 = ∑ i, (x i - y i) ^ 2 := by
  rw [← WithLp.toLp_sub, norm_sq_toLp_eq_sum_sq]
  simp only [Pi.sub_apply]

/-- `signAnchorVec a u` coincides with `signAnchor` applied to `WithLp.toLp 2` vectors. -/
@[simp]
theorem signAnchorVec_toLp {N : ℕ} (a u : Fin N → ℝ) :
    signAnchorVec a u = signAnchor (WithLp.toLp 2 a) (WithLp.toLp 2 u) := by
  simp only [signAnchorVec_def, signAnchor_def, inner_toLp_eq_dotProduct]

/-- Coordinate-vector anchor-aligned representative of `{u, -u}`. -/
def signAlignedVec {N : ℕ} (a u : Fin N → ℝ) : Fin N → ℝ :=
  signAnchorVec a u • u

/-- Definitional expansion of `signAlignedVec`. -/
theorem signAlignedVec_def {N : ℕ} (a u : Fin N → ℝ) :
    signAlignedVec a u = signAnchorVec a u • u := rfl

/-- `WithLp.toLp 2` intertwines `signAlignedVec` with `signAligned`. -/
@[simp]
theorem toLp_signAlignedVec {N : ℕ} (a u : Fin N → ℝ) :
    WithLp.toLp 2 (signAlignedVec a u) = signAligned (WithLp.toLp 2 a) (WithLp.toLp 2 u) := by
  simp only [signAlignedVec_def, signAligned_def, signAnchorVec_toLp, WithLp.toLp_smul]

/-- The aligned coordinate vector `signAlignedVec a u` belongs to `{u, -u}`. -/
theorem signAlignedVec_mem_pair {N : ℕ} (a u : Fin N → ℝ) :
    signAlignedVec a u ∈ ({u, -u} : Set (Fin N → ℝ)) := by
  rw [signAlignedVec_def, signAnchorVec_def]
  by_cases h : 0 < a ⬝ᵥ u <;> simp [h]

private lemma mem_pair_toLp_iff {N : ℕ} (u w : Fin N → ℝ) :
    WithLp.toLp 2 w ∈ ({WithLp.toLp 2 u, -WithLp.toLp 2 u} : Set (EuclideanSpace ℝ (Fin N))) ↔
      w ∈ ({u, -u} : Set (Fin N → ℝ)) := by
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, ← WithLp.toLp_neg,
    (WithLp.toLp_injective 2).eq_iff]

/-- Coordinate-vector form of sign-fixing by anchoring (`Fin N → ℝ` with Euclidean dot product):
for `u, a : Fin N → ℝ` with `∑ i, u i ^ 2 = 1` and `a ⬝ᵥ u ≠ 0`, `v := signAlignedVec a u` is the
unique element of `{u, -u}` satisfying `0 < a ⬝ᵥ v`, achieves
`∑ i, (v i - a i) ^ 2 = 1 + (∑ i, a i ^ 2) - 2 * |a ⬝ᵥ u|`, and strictly minimizes
`w ↦ ∑ i, (w i - a i) ^ 2` over `{u, -u}`. -/
theorem sign_fixing_unique_min_vec {N : ℕ} {u a : Fin N → ℝ}
    (hu : ∑ i, u i ^ 2 = 1) (hau : a ⬝ᵥ u ≠ 0) :
    let v := signAlignedVec a u
    (v ∈ ({u, -u} : Set (Fin N → ℝ)) ∧ 0 < a ⬝ᵥ v ∧
        ∀ w ∈ ({u, -u} : Set (Fin N → ℝ)), 0 < a ⬝ᵥ w → w = v) ∧
      ∑ i, (v i - a i) ^ 2 = 1 + (∑ i, a i ^ 2) - 2 * |a ⬝ᵥ u| ∧
      (∀ w ∈ ({u, -u} : Set (Fin N → ℝ)), w ≠ v →
        ∑ i, (v i - a i) ^ 2 < ∑ i, (w i - a i) ^ 2) ∧
      IsLeast ((fun w : Fin N → ℝ ↦ ∑ i, (w i - a i) ^ 2) '' {u, -u})
        (∑ i, (v i - a i) ^ 2) := by
  intro v
  let uE : EuclideanSpace ℝ (Fin N) := WithLp.toLp 2 u
  let aE : EuclideanSpace ℝ (Fin N) := WithLp.toLp 2 a
  have huE : ‖uE‖ = 1 :=
    (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp (by rw [norm_sq_toLp_eq_sum_sq, hu, one_pow])
  have hauE : ⟪aE, uE⟫_ℝ ≠ 0 := by rwa [inner_toLp_eq_dotProduct]
  obtain ⟨⟨_, hv_pos, hv_uniq⟩, hv_sq, hv_strict, _⟩ := sign_fixing_unique_min huE hauE
  have hv_toLp : WithLp.toLp 2 v = signAligned aE uE := toLp_signAlignedVec a u
  have hv_mem : v ∈ ({u, -u} : Set (Fin N → ℝ)) := signAlignedVec_mem_pair a u
  have hv_pos' : 0 < a ⬝ᵥ v := by
    rwa [← inner_toLp_eq_dotProduct, hv_toLp]
  have hv_uniq' : ∀ w ∈ ({u, -u} : Set (Fin N → ℝ)), 0 < a ⬝ᵥ w → w = v := by
    intro w hw hw_pos
    apply WithLp.toLp_injective 2
    rw [hv_toLp]
    exact hv_uniq (WithLp.toLp 2 w) ((mem_pair_toLp_iff u w).mpr hw)
      (by rwa [inner_toLp_eq_dotProduct])
  have hv_sq' : ∑ i, (v i - a i) ^ 2 = 1 + (∑ i, a i ^ 2) - 2 * |a ⬝ᵥ u| := by
    rw [← norm_sub_sq_toLp, hv_toLp, hv_sq, norm_sq_toLp_eq_sum_sq, inner_toLp_eq_dotProduct]
  have hv_strict' :
      ∀ w ∈ ({u, -u} : Set (Fin N → ℝ)), w ≠ v → ∑ i, (v i - a i) ^ 2 < ∑ i, (w i - a i) ^ 2 := by
    intro w hw hwne
    rw [← norm_sub_sq_toLp, ← norm_sub_sq_toLp, hv_toLp]
    refine hv_strict (WithLp.toLp 2 w) ((mem_pair_toLp_iff u w).mpr hw) ?_
    intro h_eq
    apply hwne
    apply WithLp.toLp_injective 2
    rwa [hv_toLp]
  have hv_least' :
      IsLeast ((fun w : Fin N → ℝ ↦ ∑ i, (w i - a i) ^ 2) '' {u, -u})
        (∑ i, (v i - a i) ^ 2) := by
    refine ⟨⟨v, hv_mem, rfl⟩, ?_⟩
    rintro _ ⟨w, hw, rfl⟩
    rcases eq_or_ne w v with rfl | hwne
    · exact le_rfl
    · exact le_of_lt (hv_strict' w hw hwne)
  exact ⟨⟨hv_mem, hv_pos', hv_uniq'⟩, hv_sq', hv_strict', hv_least'⟩

end SignFixing

/-! ### 2. Orthogonal Procrustes Alignment -/

section OrthogonalProcrustes

/-- The real orthogonal group `O(r)` realized as the set of `r × r` matrices `Q` satisfying
`Qᵀ * Q = 1`. -/
def OrthogonalGroupMatrix (r : ℕ) : Set (Matrix (Fin r) (Fin r) ℝ) :=
  {Q | Qᵀ * Q = 1}

/-- Definitional expansion of `OrthogonalGroupMatrix`. -/
theorem orthogonalGroupMatrix_def (r : ℕ) :
    OrthogonalGroupMatrix r = {Q | Qᵀ * Q = 1} := rfl

/-- Membership characterization for `OrthogonalGroupMatrix`. -/
@[simp, grind =]
theorem mem_orthogonalGroupMatrix_iff {r : ℕ} {Q : Matrix (Fin r) (Fin r) ℝ} :
    Q ∈ OrthogonalGroupMatrix r ↔ Qᵀ * Q = 1 := Iff.rfl

/-- The identity matrix belongs to `OrthogonalGroupMatrix r`. -/
theorem one_mem_orthogonalGroupMatrix (r : ℕ) :
    (1 : Matrix (Fin r) (Fin r) ℝ) ∈ OrthogonalGroupMatrix r := by
  simp

/-- The transpose of an orthogonal matrix is orthogonal. -/
theorem transpose_mem_orthogonalGroupMatrix {r : ℕ} {Q : Matrix (Fin r) (Fin r) ℝ}
    (hQ : Q ∈ OrthogonalGroupMatrix r) : Qᵀ ∈ OrthogonalGroupMatrix r := by
  rw [mem_orthogonalGroupMatrix_iff, Matrix.transpose_transpose]
  exact mul_eq_one_comm.mp hQ

/-- The product of two orthogonal matrices is orthogonal. -/
theorem mul_mem_orthogonalGroupMatrix {r : ℕ} {Q₁ Q₂ : Matrix (Fin r) (Fin r) ℝ}
    (h₁ : Q₁ ∈ OrthogonalGroupMatrix r) (h₂ : Q₂ ∈ OrthogonalGroupMatrix r) :
    Q₁ * Q₂ ∈ OrthogonalGroupMatrix r := by
  rw [mem_orthogonalGroupMatrix_iff, Matrix.transpose_mul, Matrix.mul_assoc,
    ← Matrix.mul_assoc Q₁ᵀ Q₁ Q₂, h₁, Matrix.one_mul, h₂]

/-- If `M` and `V` have orthonormal columns (`Mᵀ * M = 1`, `Vᵀ * V = 1`), then `M * Vᵀ` belongs
to `OrthogonalGroupMatrix r`. -/
theorem mul_transpose_mem_orthogonalGroupMatrix {r : ℕ} {M V : Matrix (Fin r) (Fin r) ℝ}
    (hM : Mᵀ * M = 1) (hV : Vᵀ * V = 1) :
    M * Vᵀ ∈ OrthogonalGroupMatrix r :=
  mul_mem_orthogonalGroupMatrix hM (transpose_mem_orthogonalGroupMatrix hV)

/-- Predicate stating that an `N × r` real matrix `U` has orthonormal columns (`Uᵀ * U = 1`). -/
def HasOrthonormalCols {N r : ℕ} (U : Matrix (Fin N) (Fin r) ℝ) : Prop :=
  Uᵀ * U = 1

/-- Definitional expansion of `HasOrthonormalCols`. -/
theorem hasOrthonormalCols_def {N r : ℕ} (U : Matrix (Fin N) (Fin r) ℝ) :
    HasOrthonormalCols U ↔ Uᵀ * U = 1 := Iff.rfl

/-- Characterization of `HasOrthonormalCols`. -/
@[simp, grind =]
theorem hasOrthonormalCols_iff {N r : ℕ} (U : Matrix (Fin N) (Fin r) ℝ) :
    HasOrthonormalCols U ↔ Uᵀ * U = 1 := Iff.rfl

/-- The `r × r` identity matrix has orthonormal columns. -/
theorem hasOrthonormalCols_one (r : ℕ) :
    HasOrthonormalCols (1 : Matrix (Fin r) (Fin r) ℝ) := by
  simp

/-- Right multiplication by an orthogonal matrix preserves column orthonormality. -/
theorem hasOrthonormalCols_mul_orthogonal {N r : ℕ} {U : Matrix (Fin N) (Fin r) ℝ}
    {Q : Matrix (Fin r) (Fin r) ℝ} (hU : HasOrthonormalCols U)
    (hQ : Q ∈ OrthogonalGroupMatrix r) : HasOrthonormalCols (U * Q) := by
  rw [hasOrthonormalCols_iff] at hU ⊢
  rw [Matrix.transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Uᵀ U Q, hU, Matrix.one_mul, hQ]

open scoped Matrix.Norms.Frobenius in
/-- Any `N × r` matrix with orthonormal columns has squared Frobenius norm equal to `r`. -/
theorem frobenius_norm_sq_of_hasOrthonormalCols {N r : ℕ} {U : Matrix (Fin N) (Fin r) ℝ}
    (hU : HasOrthonormalCols U) : ‖U‖ ^ 2 = (r : ℝ) := by
  rw [Matrix.frobenius_norm_sq_eq_trace_transpose_mul_self, hU, Matrix.trace_one, Fintype.card_fin]

open scoped Matrix.Norms.Frobenius in
/-- **Orthogonal Procrustes variational minimum (nuclear-norm form)**: for matrices
`U, Utilde : Matrix (Fin N) (Fin r) ℝ` with orthonormal columns, the minimum of
`Q ↦ ‖Utilde * Q - U‖ ^ 2` over `OrthogonalGroupMatrix r` is
`2 * r - 2 * Matrix.nuclearNorm (Utildeᵀ * U)`. -/
theorem procrustes_isLeast {N r : ℕ} {U Utilde : Matrix (Fin N) (Fin r) ℝ}
    (hU : HasOrthonormalCols U) (hUtilde : HasOrthonormalCols Utilde) :
    IsLeast ((fun Q : Matrix (Fin r) (Fin r) ℝ ↦ ‖Utilde * Q - U‖ ^ 2) ''
      OrthogonalGroupMatrix r) (2 * (r : ℝ) - 2 * Matrix.nuclearNorm (Utildeᵀ * U)) := by
  have hbase := Matrix.isLeast_frobenius_sub_sq_orthogonal U Utilde
  have hfun : (fun Q : Matrix (Fin r) (Fin r) ℝ ↦ ‖U - Utilde * Q‖ ^ 2) =
      (fun Q : Matrix (Fin r) (Fin r) ℝ ↦ ‖Utilde * Q - U‖ ^ 2) := by
    ext Q
    rw [norm_sub_rev]
  have hval : ‖U‖ ^ 2 + ‖Utilde‖ ^ 2 - 2 * Matrix.nuclearNorm (Uᵀ * Utilde) =
      2 * (r : ℝ) - 2 * Matrix.nuclearNorm (Utildeᵀ * U) := by
    rw [frobenius_norm_sq_of_hasOrthonormalCols hU,
      frobenius_norm_sq_of_hasOrthonormalCols hUtilde,
      show Uᵀ * Utilde = (Utildeᵀ * U)ᵀ by rw [Matrix.transpose_mul, Matrix.transpose_transpose],
      Matrix.nuclearNorm_transpose]
    ring
  rwa [hfun, hval] at hbase

open scoped Matrix.Norms.Frobenius in
/-- **Procrustes alignment resolves rotational ambiguity (explicit SVD form)**: given
`U, Utilde : Matrix (Fin N) (Fin r) ℝ` with orthonormal columns and a singular value
decomposition `Utildeᵀ * U = M * Matrix.diagonal σ * Vᵀ` with `Mᵀ * M = 1`, `Vᵀ * V = 1`, and
`∀ i, 0 ≤ σ i`, the orthogonal matrix `Q_star := M * Vᵀ` belongs to `OrthogonalGroupMatrix r`,
attains `‖Utilde * Q_star - U‖ ^ 2 = 2 * r - 2 * (Matrix.diagonal σ).trace`, and minimizes
`Q ↦ ‖Utilde * Q - U‖ ^ 2` over `OrthogonalGroupMatrix r`. -/
theorem procrustes_svd_minimizer {N r : ℕ} {U Utilde : Matrix (Fin N) (Fin r) ℝ}
    {M V : Matrix (Fin r) (Fin r) ℝ} {σ : Fin r → ℝ}
    (hU : HasOrthonormalCols U) (hUtilde : HasOrthonormalCols Utilde)
    (hM : Mᵀ * M = 1) (hV : Vᵀ * V = 1) (hσ : ∀ i, 0 ≤ σ i)
    (hSVD : Utildeᵀ * U = M * Matrix.diagonal σ * Vᵀ) :
    let Q_star := M * Vᵀ
    Q_star ∈ OrthogonalGroupMatrix r ∧
      ‖Utilde * Q_star - U‖ ^ 2 = 2 * (r : ℝ) - 2 * (Matrix.diagonal σ).trace ∧
      ∀ Q ∈ OrthogonalGroupMatrix r,
        2 * (r : ℝ) - 2 * (Matrix.diagonal σ).trace ≤ ‖Utilde * Q - U‖ ^ 2 := by
  intro Q_star
  have hQ_star : Q_star ∈ OrthogonalGroupMatrix r :=
    mul_transpose_mem_orthogonalGroupMatrix hM hV
  have hnuc : Matrix.nuclearNorm (Utildeᵀ * U) = (Matrix.diagonal σ).trace := by
    rw [hSVD, Matrix.nuclearNorm_of_svd hM hV hσ, Matrix.trace_diagonal]
  have hSVD_t : Uᵀ * Utilde = V * Matrix.diagonal σ * Mᵀ := by
    calc Uᵀ * Utilde = (Utildeᵀ * U)ᵀ := by rw [Matrix.transpose_mul, Matrix.transpose_transpose]
      _ = (M * Matrix.diagonal σ * Vᵀ)ᵀ := by rw [hSVD]
      _ = V * Matrix.diagonal σ * Mᵀ := by
        simp only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.diagonal_transpose,
          Matrix.mul_assoc]
  have hmax : Q_star ∈ Matrix.traceMaximizerSet (Uᵀ * Utilde) :=
    Matrix.mul_transpose_mem_traceMaximizerSet_of_svd hV hM hσ hSVD_t
  have hattain : ‖Utilde * Q_star - U‖ ^ 2 = 2 * (r : ℝ) - 2 * (Matrix.diagonal σ).trace := by
    rw [norm_sub_rev,
      (Matrix.frobenius_sub_mul_sq_eq_iff_mem_traceMaximizerSet U Utilde hQ_star).mpr hmax,
      frobenius_norm_sq_of_hasOrthonormalCols hU,
      frobenius_norm_sq_of_hasOrthonormalCols hUtilde,
      show Uᵀ * Utilde = (Utildeᵀ * U)ᵀ by rw [Matrix.transpose_mul, Matrix.transpose_transpose],
      Matrix.nuclearNorm_transpose, hnuc]
    ring
  have hmin : ∀ Q ∈ OrthogonalGroupMatrix r,
      2 * (r : ℝ) - 2 * (Matrix.diagonal σ).trace ≤ ‖Utilde * Q - U‖ ^ 2 := by
    intro Q hQ
    have hlow := (procrustes_isLeast hU hUtilde).2 ⟨Q, hQ, rfl⟩
    rwa [hnuc] at hlow
  exact ⟨hQ_star, hattain, hmin⟩

open scoped Matrix.Norms.Frobenius in
/-- Existence of an explicit SVD orthogonal Procrustes minimizer `Q_star = M * Vᵀ` for any
pair of matrices `U, Utilde : Matrix (Fin N) (Fin r) ℝ` with orthonormal columns. -/
theorem exists_procrustes_svd_minimizer {N r : ℕ} {U Utilde : Matrix (Fin N) (Fin r) ℝ}
    (hU : HasOrthonormalCols U) (hUtilde : HasOrthonormalCols Utilde) :
    ∃ (M V : Matrix (Fin r) (Fin r) ℝ) (σ : Fin r → ℝ),
      Mᵀ * M = 1 ∧ Vᵀ * V = 1 ∧ (∀ i, 0 ≤ σ i) ∧
      Utildeᵀ * U = M * Matrix.diagonal σ * Vᵀ ∧
      let Q_star := M * Vᵀ
      Q_star ∈ OrthogonalGroupMatrix r ∧
        ‖Utilde * Q_star - U‖ ^ 2 = 2 * (r : ℝ) - 2 * (Matrix.diagonal σ).trace ∧
        ∀ Q ∈ OrthogonalGroupMatrix r,
          2 * (r : ℝ) - 2 * (Matrix.diagonal σ).trace ≤ ‖Utilde * Q - U‖ ^ 2 := by
  obtain ⟨M, V, σ, hM, hV, hσ, hSVD⟩ := Matrix.exists_real_svd (Utildeᵀ * U)
  exact ⟨M, V, σ, hM, hV, hσ, hSVD, procrustes_svd_minimizer hU hUtilde hM hV hσ hSVD⟩

open scoped Matrix.Norms.Frobenius in
/-- When `Utildeᵀ * U` is nonsingular (`(Utildeᵀ * U).det ≠ 0`), the SVD Procrustes minimizer
`Q_star = M * Vᵀ` is the unique orthogonal minimizer of `Q ↦ ‖Utilde * Q - U‖ ^ 2`. -/
theorem procrustes_unique_minimizer_of_det_ne_zero {N r : ℕ}
    {U Utilde : Matrix (Fin N) (Fin r) ℝ} {M V : Matrix (Fin r) (Fin r) ℝ} {σ : Fin r → ℝ}
    (hU : HasOrthonormalCols U) (hUtilde : HasOrthonormalCols Utilde)
    (hM : Mᵀ * M = 1) (hV : Vᵀ * V = 1) (hσ : ∀ i, 0 ≤ σ i)
    (hSVD : Utildeᵀ * U = M * Matrix.diagonal σ * Vᵀ) (hdet : (Utildeᵀ * U).det ≠ 0)
    {Q : Matrix (Fin r) (Fin r) ℝ} (hQ : Q ∈ OrthogonalGroupMatrix r)
    (hmin : ‖Utilde * Q - U‖ ^ 2 = 2 * (r : ℝ) - 2 * (Matrix.diagonal σ).trace) :
    Q = M * Vᵀ := by
  have hnuc : Matrix.nuclearNorm (Uᵀ * Utilde) = (Matrix.diagonal σ).trace := by
    rw [show Uᵀ * Utilde = (Utildeᵀ * U)ᵀ by rw [Matrix.transpose_mul, Matrix.transpose_transpose],
      Matrix.nuclearNorm_transpose, hSVD, Matrix.nuclearNorm_of_svd hM hV hσ, Matrix.trace_diagonal]
  have hQmax : Q ∈ Matrix.traceMaximizerSet (Uᵀ * Utilde) := by
    rw [← Matrix.frobenius_sub_mul_sq_eq_iff_mem_traceMaximizerSet U Utilde hQ, norm_sub_rev,
      frobenius_norm_sq_of_hasOrthonormalCols hU,
      frobenius_norm_sq_of_hasOrthonormalCols hUtilde, hnuc, hmin]
    ring
  have hSVD_t : Uᵀ * Utilde = V * Matrix.diagonal σ * Mᵀ := by
    calc Uᵀ * Utilde = (Utildeᵀ * U)ᵀ := by rw [Matrix.transpose_mul, Matrix.transpose_transpose]
      _ = (M * Matrix.diagonal σ * Vᵀ)ᵀ := by rw [hSVD]
      _ = V * Matrix.diagonal σ * Mᵀ := by
        simp only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.diagonal_transpose,
          Matrix.mul_assoc]
  have hdet_t : (Uᵀ * Utilde).det ≠ 0 := by
    rwa [show Uᵀ * Utilde = (Utildeᵀ * U)ᵀ by rw [Matrix.transpose_mul, Matrix.transpose_transpose],
      Matrix.det_transpose]
  have hsing := Matrix.traceMaximizerSet_eq_singleton_of_svd_of_det_ne_zero hV hM hσ hSVD_t hdet_t
  rw [hsing, Set.mem_singleton_iff] at hQmax
  exact hQmax

end OrthogonalProcrustes

/-! ### 3. Empirical $L^2(\mu)$ Gauge Constraints and $\mathrm{SubR}^2$ Invariance -/

section EmpiricalGaugeAndSubR2

/-- Empirical $L^2(\mu)$ centering and orthonormality constraints for sample evaluations
`Φ : Matrix (Fin N) (Fin r) ℝ`: zero empirical mean `(N : ℝ)⁻¹ * ∑ i, Φ i k = 0` and empirical
Gram orthonormality `(N : ℝ)⁻¹ * ∑ i, Φ i k * Φ i j = if k = j then 1 else 0`. -/
def IsEmpOrthonormalCentered {N r : ℕ} (Φ : Matrix (Fin N) (Fin r) ℝ) : Prop :=
  (∀ k, (N : ℝ)⁻¹ * ∑ i, Φ i k = 0) ∧
    ∀ k j, (N : ℝ)⁻¹ * ∑ i, Φ i k * Φ i j = if k = j then 1 else 0

/-- Definitional expansion of `IsEmpOrthonormalCentered`. -/
theorem isEmpOrthonormalCentered_def {N r : ℕ} (Φ : Matrix (Fin N) (Fin r) ℝ) :
    IsEmpOrthonormalCentered Φ ↔
      (∀ k, (N : ℝ)⁻¹ * ∑ i, Φ i k = 0) ∧
        ∀ k j, (N : ℝ)⁻¹ * ∑ i, Φ i k * Φ i j = if k = j then 1 else 0 := Iff.rfl

/-- Characterization of `IsEmpOrthonormalCentered`. -/
@[simp, grind =]
theorem isEmpOrthonormalCentered_iff {N r : ℕ} (Φ : Matrix (Fin N) (Fin r) ℝ) :
    IsEmpOrthonormalCentered Φ ↔
      (∀ k, (N : ℝ)⁻¹ * ∑ i, Φ i k = 0) ∧
        ∀ k j, (N : ℝ)⁻¹ * ∑ i, Φ i k * Φ i j = if k = j then 1 else 0 := Iff.rfl

/-- Matrix Gram characterization of `IsEmpOrthonormalCentered`: empirical centering together with
`(N : ℝ)⁻¹ • (Φᵀ * Φ) = 1`. -/
theorem isEmpOrthonormalCentered_iff_gram {N r : ℕ} (Φ : Matrix (Fin N) (Fin r) ℝ) :
    IsEmpOrthonormalCentered Φ ↔
      (∀ k, (N : ℝ)⁻¹ * ∑ i, Φ i k = 0) ∧ (N : ℝ)⁻¹ • (Φᵀ * Φ) = 1 := by
  rw [isEmpOrthonormalCentered_iff]
  refine and_congr_right fun _ ↦ ?_
  constructor
  · intro horth
    ext k j
    simpa only [Matrix.smul_apply, Matrix.mul_apply, Matrix.transpose_apply, smul_eq_mul,
      Matrix.one_apply] using horth k j
  · intro hgram k j
    simpa only [Matrix.smul_apply, Matrix.mul_apply, Matrix.transpose_apply, smul_eq_mul,
      Matrix.one_apply] using congrFun (congrFun hgram k) j

/-- Right multiplication by an orthogonal matrix `Q ∈ OrthogonalGroupMatrix r` preserves
empirical centering and orthonormality. -/
theorem isEmpOrthonormalCentered_mul_orthogonal {N r : ℕ} {Φ : Matrix (Fin N) (Fin r) ℝ}
    {Q : Matrix (Fin r) (Fin r) ℝ} (hΦ : IsEmpOrthonormalCentered Φ)
    (hQ : Q ∈ OrthogonalGroupMatrix r) : IsEmpOrthonormalCentered (Φ * Q) := by
  rw [isEmpOrthonormalCentered_iff_gram] at hΦ ⊢
  refine ⟨fun k ↦ ?_, ?_⟩
  · have hsum : ∑ i, (Φ * Q) i k = ∑ l, Q l k * ∑ i, Φ i l := by
      simp_rw [Matrix.mul_apply, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
      ring
    rw [hsum, Finset.mul_sum]
    refine Finset.sum_eq_zero fun l _ ↦ ?_
    rw [mul_left_comm, hΦ.1 l, mul_zero]
  · calc (N : ℝ)⁻¹ • ((Φ * Q)ᵀ * (Φ * Q))
        = Qᵀ * ((N : ℝ)⁻¹ • (Φᵀ * Φ)) * Q := by
          rw [Matrix.transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Φᵀ Φ Q,
            mul_smul_comm, Matrix.smul_mul]
          simp only [Matrix.mul_assoc]
      _ = Qᵀ * 1 * Q := by rw [hΦ.2]
      _ = 1 := by rw [Matrix.mul_one, hQ]

/-- Right multiplication by an orthogonal matrix `Q ∈ OrthogonalGroupMatrix r` preserves the
column space (`LinearMap.range Φ.mulVecLin`). -/
theorem range_mulVecLin_mul_orthogonal {N r : ℕ} (Φ : Matrix (Fin N) (Fin r) ℝ)
    {Q : Matrix (Fin r) (Fin r) ℝ} (hQ : Q ∈ OrthogonalGroupMatrix r) :
    LinearMap.range (Φ * Q).mulVecLin = LinearMap.range Φ.mulVecLin := by
  have hQt : Q * Qᵀ = 1 := mul_eq_one_comm.mp hQ
  ext y
  simp only [LinearMap.mem_range, Matrix.mulVecLin_apply]
  constructor
  · rintro ⟨x, rfl⟩
    exact ⟨Q *ᵥ x, by rw [Matrix.mulVec_mulVec]⟩
  · rintro ⟨x, rfl⟩
    refine ⟨Qᵀ *ᵥ x, ?_⟩
    rw [Matrix.mulVec_mulVec, Matrix.mul_assoc, hQt, Matrix.mul_one]

/-- Rescaling an empirically orthonormal centered matrix `Φ : Matrix (Fin N) (Fin r) ℝ` (`0 < N`)
by `(Real.sqrt N)⁻¹` produces a matrix with Euclidean orthonormal columns. -/
theorem hasOrthonormalCols_inv_sqrt_smul_of_isEmpOrthonormalCentered {N r : ℕ} (hN : 0 < N)
    {Φ : Matrix (Fin N) (Fin r) ℝ} (hΦ : IsEmpOrthonormalCentered Φ) :
    HasOrthonormalCols (((Real.sqrt (N : ℝ))⁻¹) • Φ) := by
  have hsq : ((Real.sqrt (N : ℝ))⁻¹) * ((Real.sqrt (N : ℝ))⁻¹) = (N : ℝ)⁻¹ := by
    rw [← mul_inv, Real.mul_self_sqrt (Nat.cast_pos.mpr hN).le]
  rw [hasOrthonormalCols_iff]
  ext k j
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.smul_apply, smul_eq_mul,
    Matrix.one_apply]
  have hterm : ∑ i : Fin N,
      ((Real.sqrt (N : ℝ))⁻¹ * Φ i k) * ((Real.sqrt (N : ℝ))⁻¹ * Φ i j) =
      (((Real.sqrt (N : ℝ))⁻¹) * ((Real.sqrt (N : ℝ))⁻¹)) * ∑ i : Fin N, Φ i k * Φ i j := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    ring
  rw [hterm, hsq]
  exact hΦ.2 k j

/-- Equivalence between `IsEmpOrthonormalCentered Φ` (for `0 < N`) and empirical centering
together with `HasOrthonormalCols (((Real.sqrt N)⁻¹) • Φ)`. -/
theorem isEmpOrthonormalCentered_iff_centered_and_hasOrthonormalCols {N r : ℕ} (hN : 0 < N)
    (Φ : Matrix (Fin N) (Fin r) ℝ) :
    IsEmpOrthonormalCentered Φ ↔
      (∀ k, (N : ℝ)⁻¹ * ∑ i, Φ i k = 0) ∧
        HasOrthonormalCols (((Real.sqrt (N : ℝ))⁻¹) • Φ) := by
  have hsq : ((Real.sqrt (N : ℝ))⁻¹) * ((Real.sqrt (N : ℝ))⁻¹) = (N : ℝ)⁻¹ := by
    rw [← mul_inv, Real.mul_self_sqrt (Nat.cast_pos.mpr hN).le]
  constructor
  · intro hΦ
    exact ⟨hΦ.1, hasOrthonormalCols_inv_sqrt_smul_of_isEmpOrthonormalCentered hN hΦ⟩
  · rintro ⟨hcent, horth⟩
    rw [isEmpOrthonormalCentered_iff]
    refine ⟨hcent, fun k j ↦ ?_⟩
    rw [hasOrthonormalCols_iff] at horth
    have hkj := congrFun (congrFun horth k) j
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.smul_apply, smul_eq_mul,
      Matrix.one_apply] at hkj
    have hterm : ∑ i : Fin N,
        ((Real.sqrt (N : ℝ))⁻¹ * Φ i k) * ((Real.sqrt (N : ℝ))⁻¹ * Φ i j) =
        (((Real.sqrt (N : ℝ))⁻¹) * ((Real.sqrt (N : ℝ))⁻¹)) * ∑ i : Fin N, Φ i k * Φ i j := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      ring
    rwa [hterm, hsq] at hkj

open scoped Matrix.Norms.Frobenius in
/-- Subspace projection score `SubR^2(U, Utilde) = r⁻¹ * ‖Utildeᵀ * U‖_F ^ 2` measuring subspace
alignment between `N × r` orthonormal bases `U` and `Utilde`. -/
def subR2Score {N r : ℕ} (U Utilde : Matrix (Fin N) (Fin r) ℝ) : ℝ :=
  (r : ℝ)⁻¹ * ‖Utildeᵀ * U‖ ^ 2

open scoped Matrix.Norms.Frobenius in
/-- Definitional expansion of `subR2Score`. -/
theorem subR2Score_def {N r : ℕ} (U Utilde : Matrix (Fin N) (Fin r) ℝ) :
    subR2Score U Utilde = (r : ℝ)⁻¹ * ‖Utildeᵀ * U‖ ^ 2 := rfl

/-- Coordinate double-sum expansion of `subR2Score`:
`subR2Score U Utilde = r⁻¹ * ∑ k, ∑ j, (∑ i, Utilde i j * U i k) ^ 2`. -/
theorem subR2Score_eq_sum_sq {N r : ℕ} (U Utilde : Matrix (Fin N) (Fin r) ℝ) :
    subR2Score U Utilde = (r : ℝ)⁻¹ * ∑ k, ∑ j, (∑ i, Utilde i j * U i k) ^ 2 := by
  open scoped Matrix.Norms.Frobenius in
  rw [subR2Score_def, Matrix.frobenius_norm_sq_eq_trace_transpose_mul_self]
  congr 1
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply, sq]

/-- `subR2Score` is always nonnegative. -/
theorem subR2Score_nonneg {N r : ℕ} (U Utilde : Matrix (Fin N) (Fin r) ℝ) :
    0 ≤ subR2Score U Utilde := by
  open scoped Matrix.Norms.Frobenius in
  rw [subR2Score_def]
  positivity

/-- `subR2Score` vanishes when the first argument is zero. -/
@[simp]
theorem subR2Score_zero_left {N r : ℕ} (Utilde : Matrix (Fin N) (Fin r) ℝ) :
    subR2Score 0 Utilde = 0 := by
  open scoped Matrix.Norms.Frobenius in
  simp [subR2Score_def]

/-- `subR2Score` vanishes when the second argument is zero. -/
@[simp]
theorem subR2Score_zero_right {N r : ℕ} (U : Matrix (Fin N) (Fin r) ℝ) :
    subR2Score U 0 = 0 := by
  open scoped Matrix.Norms.Frobenius in
  simp [subR2Score_def]

/-- `subR2Score` is invariant under right multiplication of `Utilde` by an orthogonal matrix
`Q ∈ OrthogonalGroupMatrix r`. -/
theorem subR2Score_mul_orthogonal {N r : ℕ} (U Utilde : Matrix (Fin N) (Fin r) ℝ)
    {Q : Matrix (Fin r) (Fin r) ℝ} (hQ : Q ∈ OrthogonalGroupMatrix r) :
    subR2Score U (Utilde * Q) = subR2Score U Utilde := by
  open scoped Matrix.Norms.Frobenius in
  have hQt : Q * Qᵀ = 1 := mul_eq_one_comm.mp hQ
  rw [subR2Score_def, subR2Score_def, Matrix.frobenius_norm_sq_eq_trace_transpose_mul_self,
    Matrix.frobenius_norm_sq_eq_trace_transpose_mul_self]
  congr 2
  calc ((Utilde * Q)ᵀ * U)ᵀ * ((Utilde * Q)ᵀ * U)
      = Uᵀ * Utilde * (Q * Qᵀ) * Utildeᵀ * U := by
        simp only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]
    _ = Uᵀ * Utilde * Utildeᵀ * U := by rw [hQt, Matrix.mul_one]
    _ = (Utildeᵀ * U)ᵀ * (Utildeᵀ * U) := by
        simp only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]

/-- `subR2Score` is invariant under right multiplication of `U` by an orthogonal matrix
`Q ∈ OrthogonalGroupMatrix r`. -/
theorem subR2Score_orthogonal_mul {N r : ℕ} (U Utilde : Matrix (Fin N) (Fin r) ℝ)
    {Q : Matrix (Fin r) (Fin r) ℝ} (hQ : Q ∈ OrthogonalGroupMatrix r) :
    subR2Score (U * Q) Utilde = subR2Score U Utilde := by
  open scoped Matrix.Norms.Frobenius in
  have hQt : Q * Qᵀ = 1 := mul_eq_one_comm.mp hQ
  rw [subR2Score_def, subR2Score_def, Matrix.frobenius_norm_sq_eq_trace_transpose_mul_self,
    Matrix.frobenius_norm_sq_eq_trace_transpose_mul_self]
  congr 1
  calc ((Utildeᵀ * (U * Q))ᵀ * (Utildeᵀ * (U * Q))).trace
      = (Qᵀ * ((Utildeᵀ * U)ᵀ * (Utildeᵀ * U)) * Q).trace := by
        simp only [Matrix.transpose_mul, Matrix.mul_assoc]
    _ = (Q * Qᵀ * ((Utildeᵀ * U)ᵀ * (Utildeᵀ * U))).trace := by
        rw [Matrix.trace_mul_comm, Matrix.mul_assoc]
    _ = ((Utildeᵀ * U)ᵀ * (Utildeᵀ * U)).trace := by rw [hQt, Matrix.one_mul]

/-- For `0 < r` and `U` with orthonormal columns, `subR2Score U U = 1`. -/
theorem subR2Score_self {N r : ℕ} (hr : 0 < r) {U : Matrix (Fin N) (Fin r) ℝ}
    (hU : HasOrthonormalCols U) : subR2Score U U = 1 := by
  open scoped Matrix.Norms.Frobenius in
  rw [subR2Score_def, hU, Matrix.frobenius_norm_sq_eq_trace_transpose_mul_self,
    Matrix.transpose_one, Matrix.mul_one, Matrix.trace_one, Fintype.card_fin]
  exact inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hr.ne')

open scoped Matrix.Norms.Frobenius in
private lemma frobenius_proj_pythagorean {N r : ℕ} {U Utilde : Matrix (Fin N) (Fin r) ℝ}
    (hU : HasOrthonormalCols U) (hUtilde : HasOrthonormalCols Utilde) :
    ‖U - Utilde * (Utildeᵀ * U)‖ ^ 2 + ‖Utildeᵀ * U‖ ^ 2 = (r : ℝ) := by
  let B : Matrix (Fin N) (Fin r) ℝ := U - Utilde * (Utildeᵀ * U)
  have hBB : Bᵀ * B = 1 - (Utildeᵀ * U)ᵀ * (Utildeᵀ * U) := by
    have h1 : Bᵀ * B = Uᵀ * U - Uᵀ * Utilde * (Utildeᵀ * U) -
        (Utildeᵀ * U)ᵀ * Utildeᵀ * U + (Utildeᵀ * U)ᵀ * (Utildeᵀ * Utilde) * (Utildeᵀ * U) := by
      simp only [B, Matrix.transpose_sub, Matrix.transpose_mul, Matrix.transpose_transpose,
        Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_assoc]
      abel
    rw [h1, hU, hUtilde, Matrix.mul_one,
      show Uᵀ * Utilde = (Utildeᵀ * U)ᵀ by rw [Matrix.transpose_mul, Matrix.transpose_transpose]]
    simp only [Matrix.mul_assoc]
    abel
  have htr : (Bᵀ * B).trace = (r : ℝ) - ‖Utildeᵀ * U‖ ^ 2 := by
    rw [hBB, Matrix.trace_sub, Matrix.trace_one, Fintype.card_fin,
      ← Matrix.frobenius_norm_sq_eq_trace_transpose_mul_self]
  have hBsq := Matrix.frobenius_norm_sq_eq_trace_transpose_mul_self B
  change ‖B‖ ^ 2 + ‖Utildeᵀ * U‖ ^ 2 = (r : ℝ)
  linarith

/-- For `0 < r` and matrices `U, Utilde` with orthonormal columns, `subR2Score U Utilde ≤ 1`. -/
theorem subR2Score_le_one {N r : ℕ} (hr : 0 < r) {U Utilde : Matrix (Fin N) (Fin r) ℝ}
    (hU : HasOrthonormalCols U) (hUtilde : HasOrthonormalCols Utilde) :
    subR2Score U Utilde ≤ 1 := by
  open scoped Matrix.Norms.Frobenius in
  have hpyth := frobenius_proj_pythagorean hU hUtilde
  have hle : ‖Utildeᵀ * U‖ ^ 2 ≤ (r : ℝ) := by linarith [sq_nonneg ‖U - Utilde * (Utildeᵀ * U)‖]
  have hrpos : 0 ≤ (r : ℝ)⁻¹ := inv_nonneg.mpr (Nat.cast_nonneg r)
  calc subR2Score U Utilde
      = (r : ℝ)⁻¹ * ‖Utildeᵀ * U‖ ^ 2 := subR2Score_def U Utilde
    _ ≤ (r : ℝ)⁻¹ * (r : ℝ) := mul_le_mul_of_nonneg_left hle hrpos
    _ = 1 := inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hr.ne')

open scoped Matrix.Norms.Frobenius in
/-- Exact subspace projection error identity: for `0 < r` and `U, Utilde` with orthonormal
columns, `1 - subR2Score U Utilde = r⁻¹ * ‖U - Utilde * (Utildeᵀ * U)‖_F ^ 2`. -/
theorem one_sub_subR2Score_eq {N r : ℕ} (hr : 0 < r) {U Utilde : Matrix (Fin N) (Fin r) ℝ}
    (hU : HasOrthonormalCols U) (hUtilde : HasOrthonormalCols Utilde) :
    1 - subR2Score U Utilde = (r : ℝ)⁻¹ * ‖U - Utilde * (Utildeᵀ * U)‖ ^ 2 := by
  have hrne : (r : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hr.ne'
  have hpyth := frobenius_proj_pythagorean hU hUtilde
  rw [subR2Score_def]
  calc 1 - (r : ℝ)⁻¹ * ‖Utildeᵀ * U‖ ^ 2
      = (r : ℝ)⁻¹ * (r : ℝ) - (r : ℝ)⁻¹ * ‖Utildeᵀ * U‖ ^ 2 := by rw [inv_mul_cancel₀ hrne]
    _ = (r : ℝ)⁻¹ * ((r : ℝ) - ‖Utildeᵀ * U‖ ^ 2) := by ring
    _ = (r : ℝ)⁻¹ * ‖U - Utilde * (Utildeᵀ * U)‖ ^ 2 := by rw [eq_sub_of_add_eq hpyth]

/-- Perfect subspace score characterization: for `0 < r` and `U, Utilde` with orthonormal
columns, `subR2Score U Utilde = 1` if and only if `U = Utilde * Q` for some orthogonal matrix
`Q ∈ OrthogonalGroupMatrix r`. -/
theorem subR2Score_eq_one_iff {N r : ℕ} (hr : 0 < r) {U Utilde : Matrix (Fin N) (Fin r) ℝ}
    (hU : HasOrthonormalCols U) (hUtilde : HasOrthonormalCols Utilde) :
    subR2Score U Utilde = 1 ↔ ∃ Q ∈ OrthogonalGroupMatrix r, U = Utilde * Q := by
  open scoped Matrix.Norms.Frobenius in
  constructor
  · intro hone
    have herr := one_sub_subR2Score_eq hr hU hUtilde
    rw [hone, sub_self] at herr
    have hrne : (r : ℝ)⁻¹ ≠ 0 := inv_ne_zero (Nat.cast_ne_zero.mpr hr.ne')
    have hsq0 : ‖U - Utilde * (Utildeᵀ * U)‖ ^ 2 = 0 :=
      (mul_eq_zero.mp herr.symm).resolve_left hrne
    have hUeq : U = Utilde * (Utildeᵀ * U) :=
      sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hsq0))
    refine ⟨Utildeᵀ * U, ?_, hUeq⟩
    rw [mem_orthogonalGroupMatrix_iff, Matrix.transpose_mul, Matrix.transpose_transpose,
      Matrix.mul_assoc, ← hUeq, hU]
  · rintro ⟨Q, hQ, rfl⟩
    rw [subR2Score_orthogonal_mul Utilde Utilde hQ, subR2Score_self hr hUtilde]

/-- Empirical $L^2(\mu)$ inner-product form of `subR2Score`: for sample matrices
`Φ, Φstar : Matrix (Fin N) (Fin r) ℝ`, `subR2Score` of their `(√N)⁻¹`-rescalings equals
`r⁻¹ * ∑ k, ∑ j, ((N : ℝ)⁻¹ * ∑ i, Φ i j * Φstar i k) ^ 2`. -/
theorem subR2Score_inv_sqrt_smul {N r : ℕ} (Φ Φstar : Matrix (Fin N) (Fin r) ℝ) :
    subR2Score (((Real.sqrt (N : ℝ))⁻¹) • Φstar) (((Real.sqrt (N : ℝ))⁻¹) • Φ) =
      (r : ℝ)⁻¹ * ∑ k, ∑ j, ((N : ℝ)⁻¹ * ∑ i, Φ i j * Φstar i k) ^ 2 := by
  have hsq : ((Real.sqrt (N : ℝ))⁻¹) * ((Real.sqrt (N : ℝ))⁻¹) = (N : ℝ)⁻¹ := by
    rw [← mul_inv, Real.mul_self_sqrt (Nat.cast_nonneg N)]
  rw [subR2Score_eq_sum_sq]
  congr 1
  refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  congr 1
  simp only [Matrix.smul_apply, smul_eq_mul]
  calc ∑ i : Fin N, ((Real.sqrt (N : ℝ))⁻¹ * Φ i j) * ((Real.sqrt (N : ℝ))⁻¹ * Φstar i k)
      = (((Real.sqrt (N : ℝ))⁻¹) * ((Real.sqrt (N : ℝ))⁻¹)) * ∑ i : Fin N, Φ i j * Φstar i k := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        ring
    _ = (N : ℝ)⁻¹ * ∑ i : Fin N, Φ i j * Φstar i k := by rw [hsq]

end EmpiricalGaugeAndSubR2

end KernelizedDiffusionMaps

end
