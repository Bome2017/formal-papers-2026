module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shinji Kataoka, Kaoru Teranishi, Yasumasa
   Fujisaki, "Equivalence Between Continuous-Time Risk-Sensitive Control and Rényi Divergence
   Minimization", arXiv:2609.07045, https://arxiv.org/abs/2609.07045. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.Matrix.GeneralizedInverse
public import PaperLib.LinearAlgebra.Matrix.OrthogonalProjectionMinor
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Analysis.Matrix.PosDef

import PaperLib.LinearAlgebra.Matrix.CoreEP.CompositeInverses
import TauCeti.LinearAlgebra.Matrix.Rank

/-!
# Channel Matrix Projections, Noise-Channel Drift, and Risk-Scaled Control Weights

This module formalizes under standard Lean axioms the finite-dimensional linear-algebraic and
Euclidean inner-product infrastructure underlying control-to-noise channel matching,
minimum-norm Girsanov drift representation, noise-dependent control penalties, risk-sensitivity
reparametrization, and quadratic running costs in `manuscript.tex`.

## Main declarations

* `Papers.arxiv_2609_07045.pinv_mul_transpose_self`,
  `Papers.arxiv_2609_07045.pinv_mul_transpose_self_mul`,
  `Papers.arxiv_2609_07045.mul_pinv_eq_starProjectionMatrix`: Gram Moore–Penrose identities and
  identification of `H * H.pinv` with the orthogonal projection matrix onto the column space of
  `H`.
* `Papers.arxiv_2609_07045.IsMatchedFullRankChannel`,
  `Papers.arxiv_2609_07045.channelDrift`,
  `Papers.arxiv_2609_07045.toEuclideanLin_channelDrift`,
  `Papers.arxiv_2609_07045.norm_channelDrift_le`,
  `Papers.arxiv_2609_07045.norm_channelDrift_eq_iff`,
  `Papers.arxiv_2609_07045.channelDrift_injective`,
  `Papers.arxiv_2609_07045.norm_channelDrift_sq`,
  `Papers.arxiv_2609_07045.sum_sq_channelDrift`: matched full-rank channel condition, canonical
  drift `γ = h(t, x)⁺ g(t, x) u`, minimum-norm optimality, and unconditional quadratic form.
* `Papers.arxiv_2609_07045.noiseControlWeight`,
  `Papers.arxiv_2609_07045.posDef_noiseControlWeight`,
  `Papers.arxiv_2609_07045.inv_noiseControlWeight`,
  `Papers.arxiv_2609_07045.norm_channelDrift_sq_eq_quad_scaled`,
  `Papers.arxiv_2609_07045.noiseControlWeight_le_of_le`,
  `Papers.arxiv_2609_07045.inner_noiseControlWeight_lt_of_lt`,
  `Papers.arxiv_2609_07045.riskOrder`, `Papers.arxiv_2609_07045.riskSensitivity`,
  `Papers.arxiv_2609_07045.matching_eq_of_eq_noiseControlWeight`,
  `Papers.arxiv_2609_07045.eq_noiseControlWeight_and_matched_of_matching_eq`: noise-dependent
  control weight matrix `R_t`, strict positive definiteness, explicit inverse, risk monotonicity,
  parameter bijection, and bidirectional matching equivalence.
* `Papers.arxiv_2609_07045.quadraticRunningCost`,
  `Papers.arxiv_2609_07045.quadraticRunningCost_nonneg`: quadratic running cost function.
* `Papers.arxiv_2609_07045.benchmarkG`, `Papers.arxiv_2609_07045.benchmarkH`,
  `Papers.arxiv_2609_07045.isMatchedFullRankChannel_benchmark`,
  `Papers.arxiv_2609_07045.posDef_noiseControlWeight_benchmark`,
  `Papers.arxiv_2609_07045.matching_eq_benchmark`: concrete coupled `(2, 2, 3)` benchmark.

## Source correspondence

* `manuscript.tex`:
  - Section `\label{sec:problem_formulation}` (lines 126–173, 290–295):
    - `\label{ass:col_space}` -> `IsMatchedFullRankChannel`
    - `\label{eq:gamma_t}` and line 170 -> `channelDrift`, `toEuclideanLin_channelDrift`,
      `mul_pinv_eq_starProjectionMatrix`
    - `\label{eq:input_condition}` (line 182) -> `norm_channelDrift_sq`, `sum_sq_channelDrift`
    - `\label{eq:running_cost}` (lines 290–295) -> `quadraticRunningCost`,
      `quadraticRunningCost_nonneg`
  - Section `\label{sec:main_result}` (lines 340–351, 434–438, 458–466, 481–486):
    - Theorem statement (lines 344–345, 350) -> `noiseControlWeight`,
      `posDef_noiseControlWeight`, `riskSensitivity`
    - `\label{eq:norm_gamma_t}` (lines 434–438) -> `norm_channelDrift_sq_eq_quad_scaled`,
      `quadraticRunningCost_noiseControlWeight_smul`
    - Inverse matching condition (lines 458–466) -> `riskOrder`, `riskSensitivity`,
      `matching_eq_of_eq_noiseControlWeight`, `eq_noiseControlWeight_and_matched_of_matching_eq`
    - Risk attenuation / amplification monotonicity (lines 481–486) ->
      `noiseControlWeight_le_of_le`, `inner_noiseControlWeight_le_of_le`,
      `inner_noiseControlWeight_lt_of_lt`

## Formalization Notes

None.
-/

@[expose] public section

open scoped InnerProductSpace Matrix MatrixOrder NNReal

namespace Papers.arxiv_2609_07045

/-! ### 1. Real Euclidean-space, transpose, and Gram Moore–Penrose identities -/

section RealEuclideanHelpers

private lemma toEuclideanLin_apply {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    Matrix.toEuclideanLin A x = WithLp.toLp 2 (A *ᵥ x.ofLp) := rfl

private lemma inner_euclideanSpace_eq_dotProduct {n : ℕ} (x y : EuclideanSpace ℝ (Fin n)) :
    ⟪x, y⟫_ℝ = x.ofLp ⬝ᵥ y.ofLp := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm]

private lemma inner_toEuclideanLin_right {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (y : EuclideanSpace ℝ (Fin m)) :
    ⟪y, Matrix.toEuclideanLin A x⟫_ℝ = y.ofLp ⬝ᵥ (A *ᵥ x.ofLp) := by
  rw [inner_euclideanSpace_eq_dotProduct, toEuclideanLin_apply, WithLp.ofLp_toLp]

private lemma inner_toEuclideanLin_left {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (y : EuclideanSpace ℝ (Fin m)) :
    ⟪Matrix.toEuclideanLin A x, y⟫_ℝ = (A *ᵥ x.ofLp) ⬝ᵥ y.ofLp := by
  rw [inner_euclideanSpace_eq_dotProduct, toEuclideanLin_apply, WithLp.ofLp_toLp]

/-- Adjoint identity for `Matrix.toEuclideanLin` over `ℝ`:
`⟪y, Matrix.toEuclideanLin A x⟫_ℝ = ⟪Matrix.toEuclideanLin Aᵀ y, x⟫_ℝ`. -/
theorem inner_toEuclideanLin_adj {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (y : EuclideanSpace ℝ (Fin m)) :
    ⟪y, Matrix.toEuclideanLin A x⟫_ℝ = ⟪Matrix.toEuclideanLin Aᵀ y, x⟫_ℝ := by
  rw [inner_toEuclideanLin_right, inner_toEuclideanLin_left, Matrix.dotProduct_mulVec,
    ← Matrix.mulVec_transpose]

/-- Inner product representation of the squared Euclidean norm of `Matrix.toEuclideanLin A u`:
`⟪u, Matrix.toEuclideanLin (Aᵀ * A) u⟫_ℝ = ‖Matrix.toEuclideanLin A u‖ ^ 2`. -/
theorem inner_toEuclideanLin_transpose_mul_self {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (u : EuclideanSpace ℝ (Fin n)) :
    ⟪u, Matrix.toEuclideanLin (Aᵀ * A) u⟫_ℝ = ‖Matrix.toEuclideanLin A u‖ ^ 2 := by
  rw [Matrix.toLpLin_mul_same, LinearMap.comp_apply, inner_toEuclideanLin_adj,
    Matrix.transpose_transpose, real_inner_self_eq_norm_sq]

/-- Transpose commutes with the Moore–Penrose pseudoinverse over `ℝ`. -/
@[simp, grind =] theorem pinv_transpose {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    Aᵀ.pinv = (A.pinv)ᵀ := by
  simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using Matrix.pinv_conjTranspose A

/-- For any real matrix `A`, `A * A.pinv` is symmetric. -/
@[simp] theorem isSymm_mul_pinv {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    (A * A.pinv).IsSymm := by
  simpa only [Matrix.isHermitian_iff_isSymm] using Matrix.isHermitian_mul_pinv A

/-- For any real matrix `A`, `A.pinv * A` is symmetric. -/
@[simp] theorem isSymm_pinv_mul {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    (A.pinv * A).IsSymm := by
  simpa only [Matrix.isHermitian_iff_isSymm] using Matrix.isHermitian_pinv_mul A

/-- Normal equation `Aᵀ * A * A.pinv = Aᵀ` for real matrices. -/
@[simp] theorem transpose_mul_self_mul_pinv {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    Aᵀ * A * A.pinv = Aᵀ := by
  simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
    Matrix.conjTranspose_mul_self_mul_pinv A

private lemma mul_pinv_eq_transpose_pinv_mul_transpose {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    A * A.pinv = (A.pinv)ᵀ * Aᵀ := by
  rw [← (isSymm_mul_pinv A).eq, Matrix.transpose_mul]

private lemma pinv_mul_eq_transpose_mul_transpose_pinv {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    A.pinv * A = Aᵀ * (A.pinv)ᵀ := by
  rw [← (isSymm_pinv_mul A).eq, Matrix.transpose_mul]

private lemma pinv_mul_self_eq_one_of_mulVecLin_injective {m n : ℕ} {G : Matrix (Fin m) (Fin n) ℝ}
    (hG : Function.Injective G.mulVecLin) : G.pinv * G = 1 := by
  have hG' : Function.Injective G.mulVec := hG
  have hUnit : IsUnit (Gᴴ * G) :=
    (Matrix.isUnit_conjTranspose_mul_self_iff_mulVec_injective G).mpr hG'
  have hdet : IsUnit (Gᴴ * G).det := (Matrix.isUnit_iff_isUnit_det _).mp hUnit
  rw [Matrix.pinv_eq_of_mulVec_injective hG', Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hdet]

end RealEuclideanHelpers

section GramMoorePenrose

/-- Moore–Penrose pseudoinverse of the real Gram matrix `H * Hᵀ`:
`(H * Hᵀ).pinv = (H.pinv)ᵀ * H.pinv`. -/
@[grind =] theorem pinv_mul_transpose_self {n r : ℕ} (H : Matrix (Fin n) (Fin r) ℝ) :
    (H * Hᵀ).pinv = (H.pinv)ᵀ * H.pinv := by
  refine Matrix.pinv_eq_iff_isMoorePenroseInverse.mpr ?_
  have hAG : (H * Hᵀ) * ((H.pinv)ᵀ * H.pinv) = H * H.pinv := by
    calc (H * Hᵀ) * ((H.pinv)ᵀ * H.pinv)
        = H * (Hᵀ * (H.pinv)ᵀ) * H.pinv := by simp only [Matrix.mul_assoc]
      _ = (H * H.pinv * H) * H.pinv := by
          rw [← pinv_mul_eq_transpose_mul_transpose_pinv]; simp only [Matrix.mul_assoc]
      _ = H * H.pinv := by rw [Matrix.mul_pinv_mul_self]
  have hGA : ((H.pinv)ᵀ * H.pinv) * (H * Hᵀ) = H * H.pinv := by
    calc ((H.pinv)ᵀ * H.pinv) * (H * Hᵀ)
        = (H.pinv)ᵀ * (H.pinv * H) * Hᵀ := by simp only [Matrix.mul_assoc]
      _ = ((H.pinv)ᵀ * Hᵀ) * ((H.pinv)ᵀ * Hᵀ) := by
          rw [pinv_mul_eq_transpose_mul_transpose_pinv]; simp only [Matrix.mul_assoc]
      _ = (H * H.pinv) * (H * H.pinv) := by
          rw [← mul_pinv_eq_transpose_pinv_mul_transpose]
      _ = H * H.pinv := by rw [← Matrix.mul_assoc, Matrix.mul_pinv_mul_self]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hAG]
    calc (H * H.pinv) * (H * Hᵀ)
        = (H * H.pinv * H) * Hᵀ := by simp only [Matrix.mul_assoc]
      _ = H * Hᵀ := by rw [Matrix.mul_pinv_mul_self]
  · rw [Matrix.mul_assoc, hAG]
    calc ((H.pinv)ᵀ * H.pinv) * (H * H.pinv)
        = (H.pinv)ᵀ * (H.pinv * H * H.pinv) := by simp only [Matrix.mul_assoc]
      _ = (H.pinv)ᵀ * H.pinv := by rw [Matrix.pinv_mul_self_mul_pinv]
  · rw [hAG]
    exact Matrix.isHermitian_mul_pinv H
  · rw [hGA]
    exact Matrix.isHermitian_mul_pinv H

/-- Left Gram-pseudoinverse identity `(H * Hᵀ).pinv * H = (H.pinv)ᵀ`. -/
@[grind =] theorem pinv_mul_transpose_self_mul {n r : ℕ} (H : Matrix (Fin n) (Fin r) ℝ) :
    (H * Hᵀ).pinv * H = (H.pinv)ᵀ := by
  rw [pinv_mul_transpose_self, Matrix.mul_assoc, ← (isSymm_pinv_mul H).eq, ← Matrix.transpose_mul,
    Matrix.pinv_mul_self_mul_pinv]

/-- Right Gram-pseudoinverse projection identity `(H * Hᵀ).pinv * (H * Hᵀ) = H * H.pinv`. -/
theorem pinv_mul_transpose_self_mul_self {n r : ℕ} (H : Matrix (Fin n) (Fin r) ℝ) :
    (H * Hᵀ).pinv * (H * Hᵀ) = H * H.pinv := by
  rw [← Matrix.mul_assoc, pinv_mul_transpose_self_mul, ← mul_pinv_eq_transpose_pinv_mul_transpose]

/-- For every real matrix `H : Matrix (Fin n) (Fin r) ℝ`, `H * H.pinv` is the orthogonal projection
matrix onto the column space `LinearMap.range (Matrix.toEuclideanLin H)`. -/
theorem mul_pinv_eq_starProjectionMatrix {n r : ℕ} (H : Matrix (Fin n) (Fin r) ℝ) :
    H * H.pinv = (LinearMap.range (Matrix.toEuclideanLin H)).starProjectionMatrix := by
  let W : Submodule ℝ (EuclideanSpace ℝ (Fin n)) := LinearMap.range (Matrix.toEuclideanLin H)
  apply Matrix.toEuclideanLin.injective
  rw [Submodule.toEuclideanLin_starProjectionMatrix]
  ext1 v
  symm
  refine Submodule.eq_starProjection_of_mem_of_inner_eq_zero ?_ ?_
  · refine ⟨Matrix.toEuclideanLin H.pinv v, ?_⟩
    rw [← LinearMap.comp_apply, ← Matrix.toLpLin_mul_same]
  · intro w hw
    rcases hw with ⟨z, rfl⟩
    rw [inner_toEuclideanLin_adj]
    have hzero : Matrix.toEuclideanLin Hᵀ (v - Matrix.toEuclideanLin (H * H.pinv) v) = 0 := by
      rw [map_sub, ← LinearMap.comp_apply, ← Matrix.toLpLin_mul_same, ← Matrix.mul_assoc,
        transpose_mul_self_mul_pinv, sub_self]
    rw [hzero, inner_zero_left]

end GramMoorePenrose

/-! ### 2. Matched full-rank channel condition and canonical noise-channel drift -/

section MatchedChannel

/-- The matched full-rank channel condition on `[0, T]`: at every `(t, x) ∈ [0, T] × ℝⁿ`, the
input matrix `g t x` and diffusion matrix `h t x` share the same column space and `g t x` has full
column rank. -/
def IsMatchedFullRankChannel {n m r : ℕ} (T : ℝ≥0)
    (g : ℝ≥0 → EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin m) ℝ)
    (h : ℝ≥0 → EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin r) ℝ) : Prop :=
  ∀ t ∈ Set.Icc (0 : ℝ≥0) T, ∀ x : EuclideanSpace ℝ (Fin n),
    LinearMap.range (g t x).mulVecLin = LinearMap.range (h t x).mulVecLin ∧
      Function.Injective (g t x).mulVecLin

/-- Definitional equivalence for `IsMatchedFullRankChannel`. -/
theorem isMatchedFullRankChannel_def {n m r : ℕ} (T : ℝ≥0)
    (g : ℝ≥0 → EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin m) ℝ)
    (h : ℝ≥0 → EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin r) ℝ) :
    IsMatchedFullRankChannel T g h ↔
      ∀ t ∈ Set.Icc (0 : ℝ≥0) T, ∀ x : EuclideanSpace ℝ (Fin n),
        LinearMap.range (g t x).mulVecLin = LinearMap.range (h t x).mulVecLin ∧
          Function.Injective (g t x).mulVecLin :=
  Iff.rfl

/-- Characterization of `IsMatchedFullRankChannel`. -/
@[simp, grind =] theorem isMatchedFullRankChannel_iff {n m r : ℕ} {T : ℝ≥0}
    {g : ℝ≥0 → EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin m) ℝ}
    {h : ℝ≥0 → EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin r) ℝ} :
    IsMatchedFullRankChannel T g h ↔
      ∀ t ∈ Set.Icc (0 : ℝ≥0) T, ∀ x : EuclideanSpace ℝ (Fin n),
        LinearMap.range (g t x).mulVecLin = LinearMap.range (h t x).mulVecLin ∧
          Function.Injective (g t x).mulVecLin :=
  Iff.rfl

private lemma mem_range_toEuclideanLin_iff {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (y : EuclideanSpace ℝ (Fin m)) :
    y ∈ LinearMap.range (Matrix.toEuclideanLin A) ↔ y.ofLp ∈ LinearMap.range A.mulVecLin := by
  constructor
  · rintro ⟨x, rfl⟩
    exact ⟨x.ofLp, rfl⟩
  · rintro ⟨x, hx⟩
    refine ⟨WithLp.toLp 2 x, ?_⟩
    apply PiLp.ext
    intro i
    exact congrFun hx i

/-- Equivalence between column-space equality for `Matrix.toEuclideanLin` and `Matrix.mulVecLin`.
-/
theorem range_toEuclideanLin_eq_iff {n m r : ℕ} (A : Matrix (Fin n) (Fin m) ℝ)
    (B : Matrix (Fin n) (Fin r) ℝ) :
    LinearMap.range (Matrix.toEuclideanLin A) = LinearMap.range (Matrix.toEuclideanLin B) ↔
      LinearMap.range A.mulVecLin = LinearMap.range B.mulVecLin := by
  constructor
  · intro heq
    ext v
    have hmem : WithLp.toLp 2 v ∈ LinearMap.range (Matrix.toEuclideanLin A) ↔
        WithLp.toLp 2 v ∈ LinearMap.range (Matrix.toEuclideanLin B) := by rw [heq]
    simpa only [mem_range_toEuclideanLin_iff, WithLp.ofLp_toLp] using hmem
  · intro heq
    ext v
    rw [mem_range_toEuclideanLin_iff, mem_range_toEuclideanLin_iff, heq]

/-- Equivalence between `IsMatchedFullRankChannel` and the Euclidean linear-map range and
matrix-rank formulation. -/
theorem isMatchedFullRankChannel_iff_toEuclideanLin_and_rank {n m r : ℕ} {T : ℝ≥0}
    {g : ℝ≥0 → EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin m) ℝ}
    {h : ℝ≥0 → EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin r) ℝ} :
    IsMatchedFullRankChannel T g h ↔
      ∀ t ∈ Set.Icc (0 : ℝ≥0) T, ∀ x : EuclideanSpace ℝ (Fin n),
        LinearMap.range (Matrix.toEuclideanLin (g t x)) =
          LinearMap.range (Matrix.toEuclideanLin (h t x)) ∧ (g t x).rank = m := by
  refine forall_congr' fun t ↦ forall_congr' fun _ ↦ forall_congr' fun x ↦ ?_
  have hrank : Function.Injective (g t x).mulVecLin ↔ (g t x).rank = m := by
    change Function.Injective (g t x).mulVec ↔ (g t x).rank = m
    simpa only [Fintype.card_fin] using (Matrix.rank_eq_card_iff_mulVec_injective (g t x)).symm
  rw [range_toEuclideanLin_eq_iff, hrank]

/-- Extracts column-space equality from `IsMatchedFullRankChannel`. -/
theorem IsMatchedFullRankChannel.range_mulVecLin_eq {n m r : ℕ} {T : ℝ≥0}
    {g : ℝ≥0 → EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin m) ℝ}
    {h : ℝ≥0 → EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin r) ℝ}
    (hMatch : IsMatchedFullRankChannel T g h) {t : ℝ≥0} (ht : t ∈ Set.Icc (0 : ℝ≥0) T)
    (x : EuclideanSpace ℝ (Fin n)) :
    LinearMap.range (g t x).mulVecLin = LinearMap.range (h t x).mulVecLin :=
  (hMatch t ht x).1

/-- Extracts Euclidean column-space equality from `IsMatchedFullRankChannel`. -/
theorem IsMatchedFullRankChannel.range_toEuclideanLin_eq {n m r : ℕ} {T : ℝ≥0}
    {g : ℝ≥0 → EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin m) ℝ}
    {h : ℝ≥0 → EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin r) ℝ}
    (hMatch : IsMatchedFullRankChannel T g h) {t : ℝ≥0} (ht : t ∈ Set.Icc (0 : ℝ≥0) T)
    (x : EuclideanSpace ℝ (Fin n)) :
    LinearMap.range (Matrix.toEuclideanLin (g t x)) =
      LinearMap.range (Matrix.toEuclideanLin (h t x)) :=
  (range_toEuclideanLin_eq_iff (g t x) (h t x)).mpr (hMatch.range_mulVecLin_eq ht x)

/-- Extracts injectivity of `(g t x).mulVecLin` from `IsMatchedFullRankChannel`. -/
theorem IsMatchedFullRankChannel.mulVecLin_injective {n m r : ℕ} {T : ℝ≥0}
    {g : ℝ≥0 → EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin m) ℝ}
    {h : ℝ≥0 → EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin r) ℝ}
    (hMatch : IsMatchedFullRankChannel T g h) {t : ℝ≥0} (ht : t ∈ Set.Icc (0 : ℝ≥0) T)
    (x : EuclideanSpace ℝ (Fin n)) :
    Function.Injective (g t x).mulVecLin :=
  (hMatch t ht x).2

/-- Extracts full column rank `(g t x).rank = m` from `IsMatchedFullRankChannel`. -/
theorem IsMatchedFullRankChannel.rank_eq {n m r : ℕ} {T : ℝ≥0}
    {g : ℝ≥0 → EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin m) ℝ}
    {h : ℝ≥0 → EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin r) ℝ}
    (hMatch : IsMatchedFullRankChannel T g h) {t : ℝ≥0} (ht : t ∈ Set.Icc (0 : ℝ≥0) T)
    (x : EuclideanSpace ℝ (Fin n)) :
    (g t x).rank = m :=
  (isMatchedFullRankChannel_iff_toEuclideanLin_and_rank.mp hMatch t ht x).2

/-- Extracts injectivity of `Matrix.toEuclideanLin (g t x)` from `IsMatchedFullRankChannel`. -/
theorem IsMatchedFullRankChannel.toEuclideanLin_injective {n m r : ℕ} {T : ℝ≥0}
    {g : ℝ≥0 → EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin m) ℝ}
    {h : ℝ≥0 → EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin r) ℝ}
    (hMatch : IsMatchedFullRankChannel T g h) {t : ℝ≥0} (ht : t ∈ Set.Icc (0 : ℝ≥0) T)
    (x : EuclideanSpace ℝ (Fin n)) :
    Function.Injective (Matrix.toEuclideanLin (g t x)) := by
  intro u₁ u₂ hu
  have hmv : (g t x).mulVecLin u₁.ofLp = (g t x).mulVecLin u₂.ofLp :=
    congrArg WithLp.ofLp hu
  exact PiLp.ext fun i ↦ congrFun (hMatch.mulVecLin_injective ht x hmv) i

/-- Under `IsMatchedFullRankChannel`, the orthogonal projections onto the column spaces of `g t x`
and `h t x` coincide: `g t x * (g t x).pinv = h t x * (h t x).pinv`. -/
theorem mul_pinv_eq_mul_pinv_of_isMatchedFullRankChannel {n m r : ℕ} {T : ℝ≥0}
    {g : ℝ≥0 → EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin m) ℝ}
    {h : ℝ≥0 → EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin r) ℝ}
    (hMatch : IsMatchedFullRankChannel T g h) {t : ℝ≥0} (ht : t ∈ Set.Icc (0 : ℝ≥0) T)
    (x : EuclideanSpace ℝ (Fin n)) :
    g t x * (g t x).pinv = h t x * (h t x).pinv := by
  rw [mul_pinv_eq_starProjectionMatrix, mul_pinv_eq_starProjectionMatrix,
    hMatch.range_toEuclideanLin_eq ht x]

end MatchedChannel

section ChannelDrift

/-- The canonical noise-channel drift `γ(t, x, u) = h(t, x)⁺ g(t, x) u` in
`EuclideanSpace ℝ (Fin r)` realizing the control action `g(t, x) u` through the stochastic noise
channel `h(t, x)`. -/
noncomputable def channelDrift {n m r : ℕ}
    (g : ℝ≥0 → EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin m) ℝ)
    (h : ℝ≥0 → EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin r) ℝ)
    (t : ℝ≥0) (x : EuclideanSpace ℝ (Fin n)) (u : EuclideanSpace ℝ (Fin m)) :
    EuclideanSpace ℝ (Fin r) :=
  Matrix.toEuclideanLin ((h t x).pinv * g t x) u

/-- Definitional unfolding of `channelDrift`. -/
theorem channelDrift_def {n m r : ℕ}
    (g : ℝ≥0 → EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin m) ℝ)
    (h : ℝ≥0 → EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin r) ℝ)
    (t : ℝ≥0) (x : EuclideanSpace ℝ (Fin n)) (u : EuclideanSpace ℝ (Fin m)) :
    channelDrift g h t x u = Matrix.toEuclideanLin ((h t x).pinv * g t x) u := rfl

/-- Coordinatewise formula for `channelDrift`. -/
@[simp, grind =] theorem channelDrift_apply {n m r : ℕ}
    {g : ℝ≥0 → EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin m) ℝ}
    {h : ℝ≥0 → EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin r) ℝ}
    {t : ℝ≥0} {x : EuclideanSpace ℝ (Fin n)} {u : EuclideanSpace ℝ (Fin m)} (k : Fin r) :
    channelDrift g h t x u k = (((h t x).pinv * g t x) *ᵥ u.ofLp) k := rfl

/-- `channelDrift` maps the zero control to zero. -/
@[simp] theorem channelDrift_zero {n m r : ℕ}
    (g : ℝ≥0 → EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin m) ℝ)
    (h : ℝ≥0 → EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin r) ℝ)
    (t : ℝ≥0) (x : EuclideanSpace ℝ (Fin n)) :
    channelDrift g h t x 0 = 0 := by
  rw [channelDrift_def, map_zero]

/-- `channelDrift` is additive in the control vector `u`. -/
@[simp] theorem channelDrift_add {n m r : ℕ}
    (g : ℝ≥0 → EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin m) ℝ)
    (h : ℝ≥0 → EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin r) ℝ)
    (t : ℝ≥0) (x : EuclideanSpace ℝ (Fin n)) (u v : EuclideanSpace ℝ (Fin m)) :
    channelDrift g h t x (u + v) = channelDrift g h t x u + channelDrift g h t x v := by
  rw [channelDrift_def, map_add, channelDrift_def, channelDrift_def]

/-- `channelDrift` is homogeneous in the control vector `u`. -/
@[simp] theorem channelDrift_smul {n m r : ℕ}
    (g : ℝ≥0 → EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin m) ℝ)
    (h : ℝ≥0 → EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin r) ℝ)
    (t : ℝ≥0) (x : EuclideanSpace ℝ (Fin n)) (c : ℝ) (u : EuclideanSpace ℝ (Fin m)) :
    channelDrift g h t x (c • u) = c • channelDrift g h t x u := by
  rw [channelDrift_def, map_smul, channelDrift_def]

/-- Under `IsMatchedFullRankChannel`, `h(t, x) * h(t, x)⁺ * g(t, x) = g(t, x)`. -/
theorem mul_pinv_mul_eq_of_isMatchedFullRankChannel {n m r : ℕ} {T : ℝ≥0}
    {g : ℝ≥0 → EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin m) ℝ}
    {h : ℝ≥0 → EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin r) ℝ}
    (hMatch : IsMatchedFullRankChannel T g h) {t : ℝ≥0} (ht : t ∈ Set.Icc (0 : ℝ≥0) T)
    (x : EuclideanSpace ℝ (Fin n)) :
    h t x * (h t x).pinv * g t x = g t x :=
  PaperLib.Matrix.range_le_iff_mul_pinv_mul.mp (hMatch.range_mulVecLin_eq ht x).le

/-- Under `IsMatchedFullRankChannel`, the noise-channel drift realizes the control drift:
`h(t, x) γ(t, x, u) = g(t, x) u`. -/
theorem toEuclideanLin_channelDrift {n m r : ℕ} {T : ℝ≥0}
    {g : ℝ≥0 → EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin m) ℝ}
    {h : ℝ≥0 → EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin r) ℝ}
    (hMatch : IsMatchedFullRankChannel T g h) {t : ℝ≥0} (ht : t ∈ Set.Icc (0 : ℝ≥0) T)
    (x : EuclideanSpace ℝ (Fin n)) (u : EuclideanSpace ℝ (Fin m)) :
    Matrix.toEuclideanLin (h t x) (channelDrift g h t x u) =
      Matrix.toEuclideanLin (g t x) u := by
  rw [channelDrift_def, ← LinearMap.comp_apply, ← Matrix.toLpLin_mul_same, ← Matrix.mul_assoc,
    mul_pinv_mul_eq_of_isMatchedFullRankChannel hMatch ht x]

private lemma channelDrift_eq_proj_of_toEuclideanLin_eq {n m r : ℕ}
    {g : ℝ≥0 → EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin m) ℝ}
    {h : ℝ≥0 → EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin r) ℝ}
    {t : ℝ≥0} {x : EuclideanSpace ℝ (Fin n)} {u : EuclideanSpace ℝ (Fin m)}
    {γ' : EuclideanSpace ℝ (Fin r)}
    (hγ' : Matrix.toEuclideanLin (h t x) γ' = Matrix.toEuclideanLin (g t x) u) :
    channelDrift g h t x u = Matrix.toEuclideanLin ((h t x).pinv * h t x) γ' := by
  rw [channelDrift_def, Matrix.toLpLin_mul_same, LinearMap.comp_apply, ← hγ',
    ← LinearMap.comp_apply, ← Matrix.toLpLin_mul_same]

private lemma inner_channelDrift_sub_eq_zero {n m r : ℕ}
    {g : ℝ≥0 → EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin m) ℝ}
    {h : ℝ≥0 → EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin r) ℝ}
    {t : ℝ≥0} {x : EuclideanSpace ℝ (Fin n)} {u : EuclideanSpace ℝ (Fin m)}
    {γ' : EuclideanSpace ℝ (Fin r)}
    (hγ' : Matrix.toEuclideanLin (h t x) γ' = Matrix.toEuclideanLin (g t x) u) :
    ⟪channelDrift g h t x u, γ' - channelDrift g h t x u⟫_ℝ = 0 := by
  rw [channelDrift_eq_proj_of_toEuclideanLin_eq hγ']
  have hsym : ((h t x).pinv * h t x)ᵀ = (h t x).pinv * h t x := (isSymm_pinv_mul (h t x)).eq
  let w := γ' - Matrix.toEuclideanLin ((h t x).pinv * h t x) γ'
  calc ⟪Matrix.toEuclideanLin ((h t x).pinv * h t x) γ', w⟫_ℝ
      = ⟪Matrix.toEuclideanLin (((h t x).pinv * h t x)ᵀ) γ', w⟫_ℝ := by rw [hsym]
    _ = ⟪γ', Matrix.toEuclideanLin ((h t x).pinv * h t x) w⟫_ℝ :=
        (inner_toEuclideanLin_adj ((h t x).pinv * h t x) w γ').symm
    _ = 0 := by
        dsimp [w]
        rw [map_sub, ← LinearMap.comp_apply, ← Matrix.toLpLin_mul_same, Matrix.mul_assoc,
          ← Matrix.mul_assoc (h t x) (h t x).pinv (h t x), Matrix.mul_pinv_mul_self, sub_self,
          inner_zero_right]

private lemma norm_sq_eq_channelDrift_add_sub {n m r : ℕ}
    {g : ℝ≥0 → EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin m) ℝ}
    {h : ℝ≥0 → EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin r) ℝ}
    {t : ℝ≥0} {x : EuclideanSpace ℝ (Fin n)} {u : EuclideanSpace ℝ (Fin m)}
    {γ' : EuclideanSpace ℝ (Fin r)}
    (hγ' : Matrix.toEuclideanLin (h t x) γ' = Matrix.toEuclideanLin (g t x) u) :
    ‖γ'‖ ^ 2 = ‖channelDrift g h t x u‖ ^ 2 + ‖γ' - channelDrift g h t x u‖ ^ 2 := by
  have hsum : channelDrift g h t x u + (γ' - channelDrift g h t x u) = γ' := add_sub_cancel _ _
  conv_lhs => rw [← hsum]
  simpa only [sq] using norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero
    (channelDrift g h t x u) (γ' - channelDrift g h t x u)
    (inner_channelDrift_sub_eq_zero hγ')

/-- Minimum Euclidean norm optimality of `channelDrift`: among all vectors `γ'` satisfying
`h(t, x) γ' = g(t, x) u`, `channelDrift g h t x u` has minimal Euclidean norm. -/
theorem norm_channelDrift_le {n m r : ℕ}
    {g : ℝ≥0 → EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin m) ℝ}
    {h : ℝ≥0 → EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin r) ℝ}
    {t : ℝ≥0} {x : EuclideanSpace ℝ (Fin n)} {u : EuclideanSpace ℝ (Fin m)}
    {γ' : EuclideanSpace ℝ (Fin r)}
    (hγ' : Matrix.toEuclideanLin (h t x) γ' = Matrix.toEuclideanLin (g t x) u) :
    ‖channelDrift g h t x u‖ ≤ ‖γ'‖ := by
  rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), norm_sq_eq_channelDrift_add_sub hγ']
  exact le_add_of_nonneg_right (sq_nonneg _)

/-- Uniqueness of the minimum-norm preimage: for any `γ'` satisfying `h(t, x) γ' = g(t, x) u`,
`‖channelDrift g h t x u‖ = ‖γ'‖` holds if and only if `γ' = channelDrift g h t x u`. -/
theorem norm_channelDrift_eq_iff {n m r : ℕ}
    {g : ℝ≥0 → EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin m) ℝ}
    {h : ℝ≥0 → EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin r) ℝ}
    {t : ℝ≥0} {x : EuclideanSpace ℝ (Fin n)} {u : EuclideanSpace ℝ (Fin m)}
    {γ' : EuclideanSpace ℝ (Fin r)}
    (hγ' : Matrix.toEuclideanLin (h t x) γ' = Matrix.toEuclideanLin (g t x) u) :
    ‖channelDrift g h t x u‖ = ‖γ'‖ ↔ γ' = channelDrift g h t x u := by
  constructor
  · intro heq
    have hsq : ‖γ'‖ ^ 2 = ‖channelDrift g h t x u‖ ^ 2 := by rw [heq]
    rw [norm_sq_eq_channelDrift_add_sub hγ'] at hsq
    have hdiff : ‖γ' - channelDrift g h t x u‖ ^ 2 = 0 := by linarith
    exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hdiff))
  · rintro rfl
    rfl

/-- Under `IsMatchedFullRankChannel`, the control-to-noise drift map `u ↦ channelDrift g h t x u`
is injective. -/
theorem channelDrift_injective {n m r : ℕ} {T : ℝ≥0}
    {g : ℝ≥0 → EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin m) ℝ}
    {h : ℝ≥0 → EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin r) ℝ}
    (hMatch : IsMatchedFullRankChannel T g h) {t : ℝ≥0} (ht : t ∈ Set.Icc (0 : ℝ≥0) T)
    (x : EuclideanSpace ℝ (Fin n)) :
    Function.Injective (channelDrift g h t x) := by
  intro u₁ u₂ hu
  apply hMatch.toEuclideanLin_injective ht x
  rw [← toEuclideanLin_channelDrift hMatch ht x u₁,
    ← toEuclideanLin_channelDrift hMatch ht x u₂, hu]

/-- Unconditional quadratic-form identity for the squared Euclidean norm of `channelDrift`:
`‖channelDrift g h t x u‖ ^ 2` equals
`⟪u, Matrix.toEuclideanLin ((g t x)ᵀ * (h t x * (h t x)ᵀ)⁺ * g t x) u⟫_ℝ`. -/
theorem norm_channelDrift_sq {n m r : ℕ}
    (g : ℝ≥0 → EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin m) ℝ)
    (h : ℝ≥0 → EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin r) ℝ)
    (t : ℝ≥0) (x : EuclideanSpace ℝ (Fin n)) (u : EuclideanSpace ℝ (Fin m)) :
    ‖channelDrift g h t x u‖ ^ 2 =
      ⟪u, Matrix.toEuclideanLin ((g t x)ᵀ * (h t x * (h t x)ᵀ).pinv * g t x) u⟫_ℝ := by
  rw [channelDrift_def, ← inner_toEuclideanLin_transpose_mul_self,
    Matrix.transpose_mul, pinv_mul_transpose_self]
  simp only [Matrix.mul_assoc]

/-- Coordinatewise sum-of-squares expansion of `‖channelDrift g h t x u‖ ^ 2`. -/
theorem sum_sq_channelDrift {n m r : ℕ}
    (g : ℝ≥0 → EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin m) ℝ)
    (h : ℝ≥0 → EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin r) ℝ)
    (t : ℝ≥0) (x : EuclideanSpace ℝ (Fin n)) (u : EuclideanSpace ℝ (Fin m)) :
    ∑ k : Fin r, (channelDrift g h t x u k) ^ 2 = ‖channelDrift g h t x u‖ ^ 2 :=
  (EuclideanSpace.real_norm_sq_eq (channelDrift g h t x u)).symm

end ChannelDrift

/-! ### 3. Noise-dependent control weight matrix, risk scaling, and matching equivalence -/

section NoiseControlWeight

/-- The noise-dependent control weight matrix
`R_t = (λ / α) • g(t, x)ᵀ (h(t, x) h(t, x)ᵀ)⁺ g(t, x)`. -/
noncomputable def noiseControlWeight {n m r : ℕ} (lam α : ℝ)
    (g : ℝ≥0 → EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin m) ℝ)
    (h : ℝ≥0 → EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin r) ℝ)
    (t : ℝ≥0) (x : EuclideanSpace ℝ (Fin n)) : Matrix (Fin m) (Fin m) ℝ :=
  (lam / α) • ((g t x)ᵀ * (h t x * (h t x)ᵀ).pinv * g t x)

/-- Definitional unfolding of `noiseControlWeight`. -/
theorem noiseControlWeight_def {n m r : ℕ} (lam α : ℝ)
    (g : ℝ≥0 → EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin m) ℝ)
    (h : ℝ≥0 → EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin r) ℝ)
    (t : ℝ≥0) (x : EuclideanSpace ℝ (Fin n)) :
    noiseControlWeight lam α g h t x =
      (lam / α) • ((g t x)ᵀ * (h t x * (h t x)ᵀ).pinv * g t x) := rfl

/-- Entrywise formula for `noiseControlWeight`. -/
@[simp, grind =] theorem noiseControlWeight_apply {n m r : ℕ} {lam α : ℝ}
    {g : ℝ≥0 → EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin m) ℝ}
    {h : ℝ≥0 → EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin r) ℝ}
    {t : ℝ≥0} {x : EuclideanSpace ℝ (Fin n)} (i j : Fin m) :
    noiseControlWeight lam α g h t x i j =
      (lam / α) * ((g t x)ᵀ * (h t x * (h t x)ᵀ).pinv * g t x) i j := rfl

/-- Factored Gram representation of `noiseControlWeight`:
`noiseControlWeight lam α g h t x = (lam / α) • ((h(t, x)⁺ g(t, x))ᵀ * (h(t, x)⁺ g(t, x)))`. -/
theorem noiseControlWeight_eq_smul_transpose_mul_self {n m r : ℕ} (lam α : ℝ)
    (g : ℝ≥0 → EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin m) ℝ)
    (h : ℝ≥0 → EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin r) ℝ)
    (t : ℝ≥0) (x : EuclideanSpace ℝ (Fin n)) :
    noiseControlWeight lam α g h t x =
      (lam / α) • (((h t x).pinv * g t x)ᵀ * ((h t x).pinv * g t x)) := by
  rw [noiseControlWeight_def, pinv_mul_transpose_self, Matrix.transpose_mul]
  simp only [Matrix.mul_assoc]

/-- The control weight matrix `noiseControlWeight lam α g h t x` is always symmetric. -/
theorem isSymm_noiseControlWeight {n m r : ℕ} (lam α : ℝ)
    (g : ℝ≥0 → EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin m) ℝ)
    (h : ℝ≥0 → EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin r) ℝ)
    (t : ℝ≥0) (x : EuclideanSpace ℝ (Fin n)) :
    (noiseControlWeight lam α g h t x).IsSymm := by
  rw [noiseControlWeight_eq_smul_transpose_mul_self, ← Matrix.isHermitian_iff_isSymm]
  have hH : (((h t x).pinv * g t x)ᵀ * ((h t x).pinv * g t x)).IsHermitian := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
      Matrix.isHermitian_conjTranspose_mul_self ((h t x).pinv * g t x)
  exact IsSelfAdjoint.smul (IsSelfAdjoint.all _) hH

/-- The control weight matrix `noiseControlWeight lam α g h t x` is always Hermitian. -/
theorem isHermitian_noiseControlWeight {n m r : ℕ} (lam α : ℝ)
    (g : ℝ≥0 → EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin m) ℝ)
    (h : ℝ≥0 → EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin r) ℝ)
    (t : ℝ≥0) (x : EuclideanSpace ℝ (Fin n)) :
    (noiseControlWeight lam α g h t x).IsHermitian :=
  Matrix.isHermitian_iff_isSymm.mpr (isSymm_noiseControlWeight lam α g h t x)

/-- For `0 ≤ lam` and `0 ≤ α`, `noiseControlWeight lam α g h t x` is unconditionally positive
semidefinite. -/
theorem posSemidef_noiseControlWeight {n m r : ℕ} {lam α : ℝ} (hlam : 0 ≤ lam) (hα : 0 ≤ α)
    (g : ℝ≥0 → EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin m) ℝ)
    (h : ℝ≥0 → EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin r) ℝ)
    (t : ℝ≥0) (x : EuclideanSpace ℝ (Fin n)) :
    (noiseControlWeight lam α g h t x).PosSemidef := by
  rw [noiseControlWeight_eq_smul_transpose_mul_self]
  have hPSD : (((h t x).pinv * g t x)ᵀ * ((h t x).pinv * g t x)).PosSemidef := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
      Matrix.posSemidef_conjTranspose_mul_self ((h t x).pinv * g t x)
  exact hPSD.smul (div_nonneg hlam hα)

private lemma mulVec_pinv_mul_injective_of_pointwise {n m r : ℕ}
    {G : Matrix (Fin n) (Fin m) ℝ} {H : Matrix (Fin n) (Fin r) ℝ}
    (hRange : LinearMap.range G.mulVecLin ≤ LinearMap.range H.mulVecLin)
    (hInj : Function.Injective G.mulVecLin) :
    Function.Injective (H.pinv * G).mulVec := by
  intro u₁ u₂ hu
  have hmul : H * H.pinv * G = G := PaperLib.Matrix.range_le_iff_mul_pinv_mul.mp hRange
  have hmv : G *ᵥ u₁ = G *ᵥ u₂ := by
    calc G *ᵥ u₁ = (H * H.pinv * G) *ᵥ u₁ := by rw [hmul]
      _ = H *ᵥ ((H.pinv * G) *ᵥ u₁) := by rw [Matrix.mul_assoc, Matrix.mulVec_mulVec]
      _ = H *ᵥ ((H.pinv * G) *ᵥ u₂) := by rw [hu]
      _ = (H * (H.pinv * G)) *ᵥ u₂ := by rw [Matrix.mulVec_mulVec]
      _ = (H * H.pinv * G) *ᵥ u₂ := by rw [← Matrix.mul_assoc]
      _ = G *ᵥ u₂ := by rw [hmul]
  exact hInj hmv

private lemma posDef_smul_gram_of_pointwise {n m r : ℕ} {lam α : ℝ}
    (hlam : 0 < lam) (hα : 0 < α)
    {G : Matrix (Fin n) (Fin m) ℝ} {H : Matrix (Fin n) (Fin r) ℝ}
    (hRange : LinearMap.range G.mulVecLin ≤ LinearMap.range H.mulVecLin)
    (hInj : Function.Injective G.mulVecLin) :
    ((lam / α) • ((H.pinv * G)ᵀ * (H.pinv * G))).PosDef := by
  have hPD : ((H.pinv * G)ᵀ * (H.pinv * G)).PosDef := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
      Matrix.PosDef.conjTranspose_mul_self (H.pinv * G)
        (mulVec_pinv_mul_injective_of_pointwise hRange hInj)
  exact hPD.smul (div_pos hlam hα)

private lemma inv_smul_gram_of_pointwise {n m r : ℕ} {lam α : ℝ}
    (hlam : 0 < lam) (hα : 0 < α)
    {G : Matrix (Fin n) (Fin m) ℝ} {H : Matrix (Fin n) (Fin r) ℝ}
    (hRange : LinearMap.range G.mulVecLin = LinearMap.range H.mulVecLin)
    (hInj : Function.Injective G.mulVecLin) :
    ((lam / α) • (Gᵀ * (H * Hᵀ).pinv * G))⁻¹ =
      (α / lam) • (G.pinv * (H * Hᵀ) * (G.pinv)ᵀ) := by
  have hEq : (lam / α) • (Gᵀ * (H * Hᵀ).pinv * G) =
      (lam / α) • ((H.pinv * G)ᵀ * (H.pinv * G)) := by
    rw [pinv_mul_transpose_self, Matrix.transpose_mul]
    simp only [Matrix.mul_assoc]
  have hPD : ((lam / α) • (Gᵀ * (H * Hᵀ).pinv * G)).PosDef := by
    rw [hEq]
    exact posDef_smul_gram_of_pointwise hlam hα hRange.le hInj
  have hdet : IsUnit ((lam / α) • (Gᵀ * (H * Hᵀ).pinv * G)).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp hPD.isUnit
  have hGGH : G * G.pinv * H = H := PaperLib.Matrix.range_le_iff_mul_pinv_mul.mp hRange.ge
  have hHHG : H * H.pinv * G = G := PaperLib.Matrix.range_le_iff_mul_pinv_mul.mp hRange.le
  have hGpG : G.pinv * G = 1 := pinv_mul_self_eq_one_of_mulVecLin_injective hInj
  have hmat : (Gᵀ * (H * Hᵀ).pinv * G) * (G.pinv * (H * Hᵀ) * (G.pinv)ᵀ) = 1 := by
    calc (Gᵀ * (H * Hᵀ).pinv * G) * (G.pinv * (H * Hᵀ) * (G.pinv)ᵀ)
        = Gᵀ * (H * Hᵀ).pinv * (G * G.pinv * H) * Hᵀ * (G.pinv)ᵀ := by
            simp only [Matrix.mul_assoc]
      _ = Gᵀ * ((H * Hᵀ).pinv * (H * Hᵀ)) * (G.pinv)ᵀ := by
            rw [hGGH]; simp only [Matrix.mul_assoc]
      _ = (Gᵀ * (H * H.pinv)) * (G.pinv)ᵀ := by
            rw [pinv_mul_transpose_self_mul_self]
      _ = (H * H.pinv * G)ᵀ * (G.pinv)ᵀ := by
            rw [Matrix.transpose_mul, (isSymm_mul_pinv H).eq]
      _ = (G.pinv * G)ᵀ := by rw [hHHG, Matrix.transpose_mul]
      _ = 1 := by rw [hGpG, Matrix.transpose_one]
  have hRS : ((lam / α) • (Gᵀ * (H * Hᵀ).pinv * G)) *
      ((α / lam) • (G.pinv * (H * Hᵀ) * (G.pinv)ᵀ)) = 1 := by
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, hmat]
    have hc : (lam / α) * (α / lam) = 1 := by
      field_simp [hlam.ne', hα.ne']
    rw [hc, one_smul]
  calc ((lam / α) • (Gᵀ * (H * Hᵀ).pinv * G))⁻¹
      = ((lam / α) • (Gᵀ * (H * Hᵀ).pinv * G))⁻¹ * 1 := (Matrix.mul_one _).symm
    _ = ((lam / α) • (Gᵀ * (H * Hᵀ).pinv * G))⁻¹ *
          (((lam / α) • (Gᵀ * (H * Hᵀ).pinv * G)) *
            ((α / lam) • (G.pinv * (H * Hᵀ) * (G.pinv)ᵀ))) := by rw [hRS]
    _ = (α / lam) • (G.pinv * (H * Hᵀ) * (G.pinv)ᵀ) := by
          rw [← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hdet, Matrix.one_mul]

/-- Under `IsMatchedFullRankChannel`, for `0 < lam` and `0 < α`, the noise-dependent control
weight matrix `noiseControlWeight lam α g h t x` is strictly positive definite. -/
theorem posDef_noiseControlWeight {n m r : ℕ} {T : ℝ≥0} {lam α : ℝ}
    {g : ℝ≥0 → EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin m) ℝ}
    {h : ℝ≥0 → EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin r) ℝ}
    (hMatch : IsMatchedFullRankChannel T g h) {t : ℝ≥0} (ht : t ∈ Set.Icc (0 : ℝ≥0) T)
    (x : EuclideanSpace ℝ (Fin n)) (hlam : 0 < lam) (hα : 0 < α) :
    (noiseControlWeight lam α g h t x).PosDef := by
  rw [noiseControlWeight_eq_smul_transpose_mul_self]
  exact posDef_smul_gram_of_pointwise hlam hα
    (hMatch.range_mulVecLin_eq ht x).le (hMatch.mulVecLin_injective ht x)

/-- Under `IsMatchedFullRankChannel`, for `0 < lam` and `0 < α`,
`noiseControlWeight lam α g h t x` is an invertible matrix (`IsUnit`). -/
theorem isUnit_noiseControlWeight {n m r : ℕ} {T : ℝ≥0} {lam α : ℝ}
    {g : ℝ≥0 → EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin m) ℝ}
    {h : ℝ≥0 → EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin r) ℝ}
    (hMatch : IsMatchedFullRankChannel T g h) {t : ℝ≥0} (ht : t ∈ Set.Icc (0 : ℝ≥0) T)
    (x : EuclideanSpace ℝ (Fin n)) (hlam : 0 < lam) (hα : 0 < α) :
    IsUnit (noiseControlWeight lam α g h t x) :=
  (posDef_noiseControlWeight hMatch ht x hlam hα).isUnit

/-- Explicit inverse formula for `noiseControlWeight`:
`(noiseControlWeight lam α g h t x)⁻¹ = (α / lam) • (g⁺ * (h * hᵀ) * (g⁺)ᵀ)`. -/
theorem inv_noiseControlWeight {n m r : ℕ} {T : ℝ≥0} {lam α : ℝ}
    {g : ℝ≥0 → EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin m) ℝ}
    {h : ℝ≥0 → EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin r) ℝ}
    (hMatch : IsMatchedFullRankChannel T g h) {t : ℝ≥0} (ht : t ∈ Set.Icc (0 : ℝ≥0) T)
    (x : EuclideanSpace ℝ (Fin n)) (hlam : 0 < lam) (hα : 0 < α) :
    (noiseControlWeight lam α g h t x)⁻¹ =
      (α / lam) • ((g t x).pinv * (h t x * (h t x)ᵀ) * ((g t x).pinv)ᵀ) := by
  rw [noiseControlWeight_def]
  exact inv_smul_gram_of_pointwise hlam hα
    (hMatch.range_mulVecLin_eq ht x) (hMatch.mulVecLin_injective ht x)

/-- Scaled-control quadratic form identity: for `α ≠ 0` and `lam ≠ 0`,
`‖channelDrift g h t x u‖ ^ 2 = (1 / (α * lam)) * ⟪α • u, R(α • u)⟫_ℝ`. -/
theorem norm_channelDrift_sq_eq_quad_scaled {n m r : ℕ} {lam α : ℝ}
    (hα : α ≠ 0) (hlam : lam ≠ 0)
    (g : ℝ≥0 → EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin m) ℝ)
    (h : ℝ≥0 → EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin r) ℝ)
    (t : ℝ≥0) (x : EuclideanSpace ℝ (Fin n)) (u : EuclideanSpace ℝ (Fin m)) :
    ‖channelDrift g h t x u‖ ^ 2 =
      (1 / (α * lam)) *
        ⟪α • u, Matrix.toEuclideanLin (noiseControlWeight lam α g h t x) (α • u)⟫_ℝ := by
  rw [norm_channelDrift_sq, noiseControlWeight_def]
  simp only [map_smul, LinearMap.smul_apply, inner_smul_left, inner_smul_right, conj_trivial]
  field_simp [hα, hlam]

/-- Difference of `noiseControlWeight` at two order parameters is positive semidefinite when
`0 < lam` and `0 < α₁ ≤ α₂`. -/
theorem posSemidef_noiseControlWeight_sub_of_le {n m r : ℕ} {lam α₁ α₂ : ℝ}
    (hlam : 0 < lam) (hα₁ : 0 < α₁) (hα₁₂ : α₁ ≤ α₂)
    (g : ℝ≥0 → EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin m) ℝ)
    (h : ℝ≥0 → EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin r) ℝ)
    (t : ℝ≥0) (x : EuclideanSpace ℝ (Fin n)) :
    (noiseControlWeight lam α₁ g h t x - noiseControlWeight lam α₂ g h t x).PosSemidef := by
  rw [noiseControlWeight_eq_smul_transpose_mul_self, noiseControlWeight_eq_smul_transpose_mul_self,
    ← sub_smul]
  have hPSD : (((h t x).pinv * g t x)ᵀ * ((h t x).pinv * g t x)).PosSemidef := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
      Matrix.posSemidef_conjTranspose_mul_self ((h t x).pinv * g t x)
  exact hPSD.smul (sub_nonneg.mpr (div_le_div_of_nonneg_left hlam.le hα₁ hα₁₂))

/-- Loewner monotonicity of `noiseControlWeight`: for `0 < lam` and `0 < α₁ ≤ α₂`,
`noiseControlWeight lam α₂ g h t x ≤ noiseControlWeight lam α₁ g h t x`. -/
theorem noiseControlWeight_le_of_le {n m r : ℕ} {lam α₁ α₂ : ℝ}
    (hlam : 0 < lam) (hα₁ : 0 < α₁) (hα₁₂ : α₁ ≤ α₂)
    (g : ℝ≥0 → EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin m) ℝ)
    (h : ℝ≥0 → EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin r) ℝ)
    (t : ℝ≥0) (x : EuclideanSpace ℝ (Fin n)) :
    noiseControlWeight lam α₂ g h t x ≤ noiseControlWeight lam α₁ g h t x :=
  Matrix.le_iff.mpr (posSemidef_noiseControlWeight_sub_of_le hlam hα₁ hα₁₂ g h t x)

/-- Quadratic-form monotonicity of `noiseControlWeight`: for `0 < lam` and `0 < α₁ ≤ α₂`,
`⟪u, R(α₂) u⟫_ℝ ≤ ⟪u, R(α₁) u⟫_ℝ` for every control vector `u`. -/
theorem inner_noiseControlWeight_le_of_le {n m r : ℕ} {lam α₁ α₂ : ℝ}
    (hlam : 0 < lam) (hα₁ : 0 < α₁) (hα₁₂ : α₁ ≤ α₂)
    (g : ℝ≥0 → EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin m) ℝ)
    (h : ℝ≥0 → EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin r) ℝ)
    (t : ℝ≥0) (x : EuclideanSpace ℝ (Fin n)) (u : EuclideanSpace ℝ (Fin m)) :
    ⟪u, Matrix.toEuclideanLin (noiseControlWeight lam α₂ g h t x) u⟫_ℝ ≤
      ⟪u, Matrix.toEuclideanLin (noiseControlWeight lam α₁ g h t x) u⟫_ℝ := by
  have hPSD := posSemidef_noiseControlWeight_sub_of_le hlam hα₁ hα₁₂ g h t x
  have hnn : 0 ≤ u.ofLp ⬝ᵥ
      ((noiseControlWeight lam α₁ g h t x - noiseControlWeight lam α₂ g h t x) *ᵥ u.ofLp) := by
    simpa only [star_trivial] using hPSD.dotProduct_mulVec_nonneg u.ofLp
  rw [← inner_toEuclideanLin_right, map_sub, LinearMap.sub_apply, inner_sub_right] at hnn
  linarith

/-- Under `IsMatchedFullRankChannel`, for `0 < lam` and `0 < α₁ < α₂`, the difference
`noiseControlWeight lam α₁ g h t x - noiseControlWeight lam α₂ g h t x` is positive definite. -/
theorem posDef_noiseControlWeight_sub_of_lt {n m r : ℕ} {T : ℝ≥0} {lam α₁ α₂ : ℝ}
    {g : ℝ≥0 → EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin m) ℝ}
    {h : ℝ≥0 → EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin r) ℝ}
    (hMatch : IsMatchedFullRankChannel T g h) {t : ℝ≥0} (ht : t ∈ Set.Icc (0 : ℝ≥0) T)
    (x : EuclideanSpace ℝ (Fin n)) (hlam : 0 < lam) (hα₁ : 0 < α₁) (hα₁₂ : α₁ < α₂) :
    (noiseControlWeight lam α₁ g h t x - noiseControlWeight lam α₂ g h t x).PosDef := by
  rw [noiseControlWeight_eq_smul_transpose_mul_self, noiseControlWeight_eq_smul_transpose_mul_self,
    ← sub_smul]
  have hPD : (((h t x).pinv * g t x)ᵀ * ((h t x).pinv * g t x)).PosDef := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
      Matrix.PosDef.conjTranspose_mul_self ((h t x).pinv * g t x)
        (mulVec_pinv_mul_injective_of_pointwise (hMatch.range_mulVecLin_eq ht x).le
          (hMatch.mulVecLin_injective ht x))
  exact hPD.smul (sub_pos.mpr (div_lt_div_of_pos_left hlam hα₁ hα₁₂))

/-- Under `IsMatchedFullRankChannel`, for `0 < lam`, `0 < α₁ < α₂`, and `u ≠ 0`,
`⟪u, R(α₂) u⟫_ℝ < ⟪u, R(α₁) u⟫_ℝ`. -/
theorem inner_noiseControlWeight_lt_of_lt {n m r : ℕ} {T : ℝ≥0} {lam α₁ α₂ : ℝ}
    {g : ℝ≥0 → EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin m) ℝ}
    {h : ℝ≥0 → EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin r) ℝ}
    (hMatch : IsMatchedFullRankChannel T g h) {t : ℝ≥0} (ht : t ∈ Set.Icc (0 : ℝ≥0) T)
    (x : EuclideanSpace ℝ (Fin n)) {u : EuclideanSpace ℝ (Fin m)} (hu : u ≠ 0)
    (hlam : 0 < lam) (hα₁ : 0 < α₁) (hα₁₂ : α₁ < α₂) :
    ⟪u, Matrix.toEuclideanLin (noiseControlWeight lam α₂ g h t x) u⟫_ℝ <
      ⟪u, Matrix.toEuclideanLin (noiseControlWeight lam α₁ g h t x) u⟫_ℝ := by
  have hPD := posDef_noiseControlWeight_sub_of_lt hMatch ht x hlam hα₁ hα₁₂
  have hu' : u.ofLp ≠ 0 := fun h0 ↦ hu (PiLp.ext fun i ↦ congrFun h0 i)
  have hpos : 0 < u.ofLp ⬝ᵥ
      ((noiseControlWeight lam α₁ g h t x - noiseControlWeight lam α₂ g h t x) *ᵥ u.ofLp) := by
    simpa only [star_trivial] using hPD.dotProduct_mulVec_pos hu'
  rw [← inner_toEuclideanLin_right, map_sub, LinearMap.sub_apply, inner_sub_right] at hpos
  linarith

end NoiseControlWeight

section RiskReparametrizationAndMatching

/-- Rényi divergence order `α = 1 + λ θ` associated with scaling parameter `λ` and risk
sensitivity `θ`. -/
def riskOrder (lam θ : ℝ) : ℝ := 1 + lam * θ

/-- Definitional unfolding of `riskOrder`. -/
theorem riskOrder_def (lam θ : ℝ) : riskOrder lam θ = 1 + lam * θ := rfl

/-- Risk sensitivity `θ = (α - 1) / λ` associated with scaling parameter `λ` and Rényi divergence
order `α`. -/
noncomputable def riskSensitivity (lam α : ℝ) : ℝ := (α - 1) / lam

/-- Definitional unfolding of `riskSensitivity`. -/
theorem riskSensitivity_def (lam α : ℝ) : riskSensitivity lam α = (α - 1) / lam := rfl

/-- Right inverse identity `riskOrder lam (riskSensitivity lam α) = α` for `lam ≠ 0`. -/
@[simp, grind =] theorem riskOrder_riskSensitivity {lam : ℝ} (hlam : lam ≠ 0) (α : ℝ) :
    riskOrder lam (riskSensitivity lam α) = α := by
  rw [riskOrder_def, riskSensitivity_def]
  field_simp [hlam]
  ring

/-- Left inverse identity `riskSensitivity lam (riskOrder lam θ) = θ` for `lam ≠ 0`. -/
@[simp, grind =] theorem riskSensitivity_riskOrder {lam : ℝ} (hlam : lam ≠ 0) (θ : ℝ) :
    riskSensitivity lam (riskOrder lam θ) = θ := by
  rw [riskOrder_def, riskSensitivity_def]
  field_simp [hlam]
  ring

/-- For `0 < lam`, `1 < α ↔ 0 < riskSensitivity lam α` (risk-averse regime). -/
theorem one_lt_iff_zero_lt_riskSensitivity {lam α : ℝ} (hlam : 0 < lam) :
    1 < α ↔ 0 < riskSensitivity lam α := by
  rw [riskSensitivity_def, lt_div_iff₀ hlam, zero_mul, sub_pos]

/-- For `0 < lam`, `0 < α ∧ α < 1 ↔ -1 / lam < riskSensitivity lam α ∧ riskSensitivity lam α < 0`
(risk-seeking regime). -/
theorem mem_Ioo_zero_one_iff_riskSensitivity {lam α : ℝ} (hlam : 0 < lam) :
    (0 < α ∧ α < 1) ↔
      (-1 / lam < riskSensitivity lam α ∧ riskSensitivity lam α < 0) := by
  rw [riskSensitivity_def, div_lt_iff₀ hlam, div_lt_iff₀ hlam, div_mul_cancel₀ _ hlam.ne']
  constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨by linarith, by linarith⟩

/-- For `0 < lam`, `0 < riskOrder lam θ ↔ -1 / lam < θ`. -/
theorem zero_lt_riskOrder_iff {lam θ : ℝ} (hlam : 0 < lam) :
    0 < riskOrder lam θ ↔ -1 / lam < θ := by
  rw [riskOrder_def, div_lt_iff₀ hlam]
  constructor <;> intro h <;> linarith

/-- For `0 < lam`, `1 < riskOrder lam θ ↔ 0 < θ` (risk-averse regime). -/
theorem one_lt_riskOrder_iff {lam θ : ℝ} (hlam : 0 < lam) :
    1 < riskOrder lam θ ↔ 0 < θ := by
  rw [riskOrder_def, lt_add_iff_pos_right, mul_pos_iff_of_pos_left hlam]

/-- For `0 < lam`, `0 < riskOrder lam θ ∧ riskOrder lam θ < 1 ↔ -1 / lam < θ ∧ θ < 0`
(risk-seeking regime). -/
theorem mem_Ioo_zero_one_riskOrder_iff {lam θ : ℝ} (hlam : 0 < lam) :
    (0 < riskOrder lam θ ∧ riskOrder lam θ < 1) ↔ (-1 / lam < θ ∧ θ < 0) := by
  rw [zero_lt_riskOrder_iff hlam, riskOrder_def]
  refine and_congr_right fun _ ↦ ?_
  constructor <;> intro h <;> nlinarith

/-- Forward covariance-matching identity: under `IsMatchedFullRankChannel`, if
`R = noiseControlWeight lam (1 + lam * θ) g h t x` with `0 < lam` and `0 < 1 + lam * θ`, then
`h(t, x) h(t, x)ᵀ = (λ / (1 + λ θ)) • (g(t, x) R⁻¹ g(t, x)ᵀ)`. -/
theorem matching_eq_of_eq_noiseControlWeight {n m r : ℕ} {T : ℝ≥0} {lam θ : ℝ}
    {g : ℝ≥0 → EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin m) ℝ}
    {h : ℝ≥0 → EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin r) ℝ}
    {R : Matrix (Fin m) (Fin m) ℝ}
    (hMatch : IsMatchedFullRankChannel T g h) {t : ℝ≥0} (ht : t ∈ Set.Icc (0 : ℝ≥0) T)
    (x : EuclideanSpace ℝ (Fin n)) (hlam : 0 < lam) (hα : 0 < 1 + lam * θ)
    (hR : R = noiseControlWeight lam (1 + lam * θ) g h t x) :
    h t x * (h t x)ᵀ =
      (lam / (1 + lam * θ)) • (g t x * R⁻¹ * (g t x)ᵀ) := by
  subst hR
  rw [inv_noiseControlWeight hMatch ht x hlam hα, Matrix.mul_smul, Matrix.smul_mul, smul_smul]
  have hc : (lam / (1 + lam * θ)) * ((1 + lam * θ) / lam) = 1 := by
    field_simp [hlam.ne', hα.ne']
  rw [hc, one_smul]
  have hGGH : g t x * (g t x).pinv * h t x = h t x :=
    PaperLib.Matrix.range_le_iff_mul_pinv_mul.mp (hMatch.range_mulVecLin_eq ht x).ge
  symm
  calc g t x * ((g t x).pinv * (h t x * (h t x)ᵀ) * ((g t x).pinv)ᵀ) * (g t x)ᵀ
      = (g t x * (g t x).pinv * h t x) * ((h t x)ᵀ * (((g t x).pinv)ᵀ * (g t x)ᵀ)) := by
          simp only [Matrix.mul_assoc]
    _ = h t x * (h t x)ᵀ := by
          rw [← Matrix.transpose_mul (g t x), ← Matrix.transpose_mul (g t x * (g t x).pinv), hGGH]

private lemma range_mul_transpose_self {n k : ℕ} (A : Matrix (Fin n) (Fin k) ℝ) :
    LinearMap.range (A * Aᵀ).mulVecLin = LinearMap.range A.mulVecLin := by
  refine le_antisymm ?_ ?_
  · rw [Matrix.mulVecLin_mul]
    exact LinearMap.range_comp_le_range Aᵀ.mulVecLin A.mulVecLin
  · have hfact : (A * Aᵀ) * (A.pinv)ᵀ = A := by
      calc (A * Aᵀ) * (A.pinv)ᵀ = A * (Aᵀ * (A.pinv)ᵀ) := Matrix.mul_assoc _ _ _
        _ = A * A.pinv * A := by
            rw [← pinv_mul_eq_transpose_mul_transpose_pinv, Matrix.mul_assoc]
        _ = A := Matrix.mul_pinv_mul_self A
    conv_lhs => rw [← hfact]
    rw [Matrix.mulVecLin_mul]
    exact LinearMap.range_comp_le_range (A.pinv)ᵀ.mulVecLin (A * Aᵀ).mulVecLin

private lemma range_smul_mulVecLin {n k : ℕ} {c : ℝ} (hc : c ≠ 0)
    (A : Matrix (Fin n) (Fin k) ℝ) :
    LinearMap.range (c • A).mulVecLin = LinearMap.range A.mulVecLin := by
  ext y
  simp only [LinearMap.mem_range, Matrix.mulVecLin_apply, Matrix.smul_mulVec]
  constructor
  · rintro ⟨v, hv⟩
    exact ⟨c • v, by simpa only [Matrix.mulVec_smul] using hv⟩
  · rintro ⟨v, hv⟩
    refine ⟨c⁻¹ • v, ?_⟩
    rw [Matrix.mulVec_smul, smul_smul, mul_inv_cancel₀ hc, one_smul, hv]

/-- Converse covariance-matching equivalence: if `g(t, x)` has full column rank, `R` is
positive definite, `0 < lam`, `0 < 1 + lam * θ`, and
`h(t, x) h(t, x)ᵀ = (λ / (1 + λ θ)) • (g(t, x) R⁻¹ g(t, x)ᵀ)`, then `g(t, x)` and `h(t, x)` have
identical column spaces and `R = noiseControlWeight lam (1 + lam * θ) g h t x`. -/
theorem eq_noiseControlWeight_and_matched_of_matching_eq {n m r : ℕ} {lam θ : ℝ}
    {g : ℝ≥0 → EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin m) ℝ}
    {h : ℝ≥0 → EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin r) ℝ}
    {R : Matrix (Fin m) (Fin m) ℝ} {t : ℝ≥0} {x : EuclideanSpace ℝ (Fin n)}
    (hG_inj : Function.Injective (g t x).mulVecLin) (hR : R.PosDef)
    (hlam : 0 < lam) (hα : 0 < 1 + lam * θ)
    (hEq : h t x * (h t x)ᵀ =
      (lam / (1 + lam * θ)) • (g t x * R⁻¹ * (g t x)ᵀ)) :
    LinearMap.range (g t x).mulVecLin = LinearMap.range (h t x).mulVecLin ∧
      R = noiseControlWeight lam (1 + lam * θ) g h t x := by
  have hRdet : IsUnit R.det := (Matrix.isUnit_iff_isUnit_det R).mp hR.isUnit
  have hGpG : (g t x).pinv * g t x = 1 := pinv_mul_self_eq_one_of_mulVecLin_injective hG_inj
  have hcne : lam / (1 + lam * θ) ≠ 0 := (div_pos hlam hα).ne'
  have hRangeM : LinearMap.range (g t x * R⁻¹ * (g t x)ᵀ).mulVecLin =
      LinearMap.range (g t x).mulVecLin := by
    refine le_antisymm ?_ ?_
    · rw [Matrix.mul_assoc, Matrix.mulVecLin_mul]
      exact LinearMap.range_comp_le_range _ (g t x).mulVecLin
    · have hfact : (g t x * R⁻¹ * (g t x)ᵀ) * (((g t x).pinv)ᵀ * R) = g t x := by
        calc (g t x * R⁻¹ * (g t x)ᵀ) * (((g t x).pinv)ᵀ * R)
            = g t x * R⁻¹ * ((g t x)ᵀ * ((g t x).pinv)ᵀ) * R := by
                simp only [Matrix.mul_assoc]
          _ = g t x * (R⁻¹ * R) := by
                rw [← Matrix.transpose_mul, hGpG, Matrix.transpose_one, Matrix.mul_one,
                  Matrix.mul_assoc]
          _ = g t x := by rw [Matrix.nonsing_inv_mul R hRdet, Matrix.mul_one]
      conv_lhs => rw [← hfact]
      rw [Matrix.mulVecLin_mul]
      exact LinearMap.range_comp_le_range _ _
  have hRange : LinearMap.range (g t x).mulVecLin = LinearMap.range (h t x).mulVecLin := by
    rw [← hRangeM, ← range_smul_mulVecLin hcne, ← hEq, range_mul_transpose_self]
  refine ⟨hRange, ?_⟩
  let W : Matrix (Fin m) (Fin m) ℝ := noiseControlWeight lam (1 + lam * θ) g h t x
  have hW_eq : W = (lam / (1 + lam * θ)) •
      (((h t x).pinv * g t x)ᵀ * ((h t x).pinv * g t x)) :=
    noiseControlWeight_eq_smul_transpose_mul_self lam (1 + lam * θ) g h t x
  have hW_PD : W.PosDef := by
    rw [hW_eq]
    exact posDef_smul_gram_of_pointwise hlam hα hRange.le hG_inj
  have hWdet : IsUnit W.det := (Matrix.isUnit_iff_isUnit_det W).mp hW_PD.isUnit
  have hW_inv : W⁻¹ = ((1 + lam * θ) / lam) •
      ((g t x).pinv * (h t x * (h t x)ᵀ) * ((g t x).pinv)ᵀ) := by
    dsimp [W]
    rw [noiseControlWeight_def]
    exact inv_smul_gram_of_pointwise hlam hα hRange hG_inj
  have hconj : (g t x).pinv * (h t x * (h t x)ᵀ) * ((g t x).pinv)ᵀ =
      (lam / (1 + lam * θ)) • R⁻¹ := by
    rw [hEq, Matrix.mul_smul, Matrix.smul_mul]
    congr 1
    calc (g t x).pinv * (g t x * R⁻¹ * (g t x)ᵀ) * ((g t x).pinv)ᵀ
        = ((g t x).pinv * g t x) * R⁻¹ * ((g t x).pinv * g t x)ᵀ := by
            rw [Matrix.transpose_mul]; simp only [Matrix.mul_assoc]
      _ = R⁻¹ := by rw [hGpG, Matrix.transpose_one, Matrix.one_mul, Matrix.mul_one]
  have hinv_eq : R⁻¹ = W⁻¹ := by
    rw [hW_inv, hconj, smul_smul]
    have hc : ((1 + lam * θ) / lam) * (lam / (1 + lam * θ)) = 1 := by
      field_simp [hlam.ne', hα.ne']
    rw [hc, one_smul]
  calc R = R * 1 := (Matrix.mul_one R).symm
    _ = R * (W⁻¹ * W) := by rw [Matrix.nonsing_inv_mul W hWdet]
    _ = (R * R⁻¹) * W := by rw [← hinv_eq, Matrix.mul_assoc]
    _ = W := by rw [Matrix.mul_nonsing_inv R hRdet, Matrix.one_mul]

end RiskReparametrizationAndMatching

/-! ### 4. Quadratic running cost function -/

section RunningCost

/-- Quadratic running cost `c(t, x, u) = ℓ(t, x) + (1 / 2) * ⟪u, R(t, x) u⟫_ℝ`. -/
noncomputable def quadraticRunningCost {n m : ℕ}
    (ℓ : ℝ≥0 → EuclideanSpace ℝ (Fin n) → ℝ)
    (R : ℝ≥0 → EuclideanSpace ℝ (Fin n) → Matrix (Fin m) (Fin m) ℝ)
    (t : ℝ≥0) (x : EuclideanSpace ℝ (Fin n)) (u : EuclideanSpace ℝ (Fin m)) : ℝ :=
  ℓ t x + (1 / 2) * ⟪u, Matrix.toEuclideanLin (R t x) u⟫_ℝ

/-- Definitional unfolding of `quadraticRunningCost`. -/
theorem quadraticRunningCost_def {n m : ℕ}
    (ℓ : ℝ≥0 → EuclideanSpace ℝ (Fin n) → ℝ)
    (R : ℝ≥0 → EuclideanSpace ℝ (Fin n) → Matrix (Fin m) (Fin m) ℝ)
    (t : ℝ≥0) (x : EuclideanSpace ℝ (Fin n)) (u : EuclideanSpace ℝ (Fin m)) :
    quadraticRunningCost ℓ R t x u =
      ℓ t x + (1 / 2) * ⟪u, Matrix.toEuclideanLin (R t x) u⟫_ℝ := rfl

/-- Evaluation formula for `quadraticRunningCost`. -/
@[simp, grind =] theorem quadraticRunningCost_apply {n m : ℕ}
    {ℓ : ℝ≥0 → EuclideanSpace ℝ (Fin n) → ℝ}
    {R : ℝ≥0 → EuclideanSpace ℝ (Fin n) → Matrix (Fin m) (Fin m) ℝ}
    {t : ℝ≥0} {x : EuclideanSpace ℝ (Fin n)} {u : EuclideanSpace ℝ (Fin m)} :
    quadraticRunningCost ℓ R t x u =
      ℓ t x + (1 / 2) * ⟪u, Matrix.toEuclideanLin (R t x) u⟫_ℝ := rfl

/-- Nonnegativity of `quadraticRunningCost` when `0 ≤ ℓ t x` and `R t x` is positive semidefinite.
-/
theorem quadraticRunningCost_nonneg {n m : ℕ}
    {ℓ : ℝ≥0 → EuclideanSpace ℝ (Fin n) → ℝ}
    {R : ℝ≥0 → EuclideanSpace ℝ (Fin n) → Matrix (Fin m) (Fin m) ℝ}
    {t : ℝ≥0} {x : EuclideanSpace ℝ (Fin n)} (hℓ : 0 ≤ ℓ t x) (hR : (R t x).PosSemidef)
    (u : EuclideanSpace ℝ (Fin m)) :
    0 ≤ quadraticRunningCost ℓ R t x u := by
  rw [quadraticRunningCost_def]
  have hquad : 0 ≤ ⟪u, Matrix.toEuclideanLin (R t x) u⟫_ℝ := by
    rw [inner_toEuclideanLin_right]
    simpa only [star_trivial] using hR.dotProduct_mulVec_nonneg u.ofLp
  positivity

/-- Nonnegativity of `quadraticRunningCost` when `0 ≤ ℓ t x` and `R t x` is positive definite. -/
theorem quadraticRunningCost_nonneg_of_posDef {n m : ℕ}
    {ℓ : ℝ≥0 → EuclideanSpace ℝ (Fin n) → ℝ}
    {R : ℝ≥0 → EuclideanSpace ℝ (Fin n) → Matrix (Fin m) (Fin m) ℝ}
    {t : ℝ≥0} {x : EuclideanSpace ℝ (Fin n)} (hℓ : 0 ≤ ℓ t x) (hR : (R t x).PosDef)
    (u : EuclideanSpace ℝ (Fin m)) :
    0 ≤ quadraticRunningCost ℓ R t x u :=
  quadraticRunningCost_nonneg hℓ hR.posSemidef u

/-- Evaluation of `quadraticRunningCost` at the scaled control `α • u` with the noise-dependent
weight matrix `noiseControlWeight lam α g h`. -/
theorem quadraticRunningCost_noiseControlWeight_smul {n m r : ℕ} {lam α : ℝ}
    (hα : α ≠ 0) (hlam : lam ≠ 0)
    (ℓ : ℝ≥0 → EuclideanSpace ℝ (Fin n) → ℝ)
    (g : ℝ≥0 → EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin m) ℝ)
    (h : ℝ≥0 → EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin r) ℝ)
    (t : ℝ≥0) (x : EuclideanSpace ℝ (Fin n)) (u : EuclideanSpace ℝ (Fin m)) :
    quadraticRunningCost ℓ (noiseControlWeight lam α g h) t x (α • u) =
      ℓ t x + ((α * lam) / 2) * ‖channelDrift g h t x u‖ ^ 2 := by
  rw [quadraticRunningCost_def, norm_channelDrift_sq_eq_quad_scaled hα hlam g h t x u]
  field_simp [hα, hlam]

end RunningCost

/-! ### 5. Concrete non-degenerate rectangular `(2, 2, 3)` benchmark -/

section Benchmark

/-- Coupled time- and state-dependent `2 × 2` input matrix `benchmarkG` with nonzero entries and
full column rank. -/
noncomputable def benchmarkG : ℝ≥0 → EuclideanSpace ℝ (Fin 2) → Matrix (Fin 2) (Fin 2) ℝ :=
  fun t x ↦ Matrix.of ![![2 + (t : ℝ) + ‖x‖ ^ 2, 1], ![1, 1]]

/-- Coupled time- and state-dependent `2 × 3` diffusion matrix `benchmarkH` with `r = 3 > m = 2`
and nonzero coupled entries across all three noise channels. -/
noncomputable def benchmarkH : ℝ≥0 → EuclideanSpace ℝ (Fin 2) → Matrix (Fin 2) (Fin 3) ℝ :=
  fun t x ↦ Matrix.of ![![1 + (t : ℝ), 1, 1], ![1, -1, 2 + ‖x‖ ^ 2]]

private lemma benchmarkG_mulVecLin_injective (t : ℝ≥0) (x : EuclideanSpace ℝ (Fin 2)) :
    Function.Injective (benchmarkG t x).mulVecLin := by
  intro u₁ u₂ hu
  have h0 := congrFun hu 0
  have h1 := congrFun hu 1
  simp only [Matrix.mulVecLin_apply, benchmarkG, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
    Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, one_mul] at h0 h1
  have hpos : (0 : ℝ) < 1 + (t : ℝ) + ‖x‖ ^ 2 := by positivity
  have hu0 : u₁ 0 = u₂ 0 := by
    have hmul : (1 + (t : ℝ) + ‖x‖ ^ 2) * (u₁ 0 - u₂ 0) = 0 := by linarith
    exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left hpos.ne')
  have hu1 : u₁ 1 = u₂ 1 := by linarith
  ext i
  fin_cases i <;> assumption

private lemma range_benchmarkG_eq_top (t : ℝ≥0) (x : EuclideanSpace ℝ (Fin 2)) :
    LinearMap.range (benchmarkG t x).mulVecLin = ⊤ := by
  rw [eq_top_iff]
  intro y _
  let d : ℝ := 1 + (t : ℝ) + ‖x‖ ^ 2
  have hd : d ≠ 0 := (by positivity : (0 : ℝ) < d).ne'
  refine ⟨![(y 0 - y 1) / d, y 1 - (y 0 - y 1) / d], ?_⟩
  rw [funext_iff, Fin.forall_fin_two]
  constructor
  · simp only [Matrix.mulVecLin_apply, benchmarkG, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
    dsimp [d]
    field_simp [hd]
    ring
  · simp only [Matrix.mulVecLin_apply, benchmarkG, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
    ring

private lemma range_benchmarkH_eq_top (t : ℝ≥0) (x : EuclideanSpace ℝ (Fin 2)) :
    LinearMap.range (benchmarkH t x).mulVecLin = ⊤ := by
  rw [eq_top_iff]
  intro y _
  let c : ℝ := 2 + (t : ℝ)
  have hc : c ≠ 0 := (by positivity : (0 : ℝ) < c).ne'
  refine ⟨![(y 0 + y 1) / c, (y 0 + y 1) / c - y 1, 0], ?_⟩
  rw [funext_iff, Fin.forall_fin_two]
  constructor
  · simp only [Matrix.mulVecLin_apply, benchmarkH, Matrix.mulVec, dotProduct, Fin.sum_univ_three,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons, mul_zero, add_zero]
    dsimp [c]
    field_simp [hc]
    ring
  · simp only [Matrix.mulVecLin_apply, benchmarkH, Matrix.mulVec, dotProduct, Fin.sum_univ_three,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons, mul_zero, add_zero]
    ring

/-- The concrete coupled `(2, 2, 3)` system `(benchmarkG, benchmarkH)` satisfies
`IsMatchedFullRankChannel` on `[0, T]` for every horizon `T`. -/
theorem isMatchedFullRankChannel_benchmark (T : ℝ≥0) :
    IsMatchedFullRankChannel T benchmarkG benchmarkH := by
  intro t _ x
  exact ⟨(range_benchmarkG_eq_top t x).trans (range_benchmarkH_eq_top t x).symm,
    benchmarkG_mulVecLin_injective t x⟩

/-- The noise-dependent control weight matrix of `(benchmarkG, benchmarkH)` is strictly positive
definite for all `0 < lam`, `0 < α`, `t : ℝ≥0`, and `x : EuclideanSpace ℝ (Fin 2)`. -/
theorem posDef_noiseControlWeight_benchmark {lam α : ℝ} (hlam : 0 < lam) (hα : 0 < α)
    (t : ℝ≥0) (x : EuclideanSpace ℝ (Fin 2)) :
    (noiseControlWeight lam α benchmarkG benchmarkH t x).PosDef :=
  posDef_noiseControlWeight (isMatchedFullRankChannel_benchmark t)
    ⟨zero_le, le_rfl⟩ x hlam hα

/-- The concrete coupled `(2, 2, 3)` system `(benchmarkG, benchmarkH)` satisfies the inverse
covariance-matching identity with
`R = noiseControlWeight lam (1 + lam * θ) benchmarkG benchmarkH t x` for all `0 < lam` and
`0 < 1 + lam * θ`. -/
theorem matching_eq_benchmark {lam θ : ℝ} (hlam : 0 < lam) (hα : 0 < 1 + lam * θ)
    (t : ℝ≥0) (x : EuclideanSpace ℝ (Fin 2)) :
    benchmarkH t x * (benchmarkH t x)ᵀ =
      (lam / (1 + lam * θ)) •
        (benchmarkG t x *
          (noiseControlWeight lam (1 + lam * θ) benchmarkG benchmarkH t x)⁻¹ *
          (benchmarkG t x)ᵀ) :=
  matching_eq_of_eq_noiseControlWeight (isMatchedFullRankChannel_benchmark t)
    ⟨zero_le, le_rfl⟩ x hlam hα rfl

end Benchmark

end Papers.arxiv_2609_07045
