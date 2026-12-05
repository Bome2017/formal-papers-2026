module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Mohit Sinha, "Finite-Precision Symmetric Krylov Methods: Exact Rounding Examples, Block Paige
Identities, and a Variable-Block Lanczos Model", arXiv:2609.08066,
https://arxiv.org/abs/2609.08066. Original paper copyright (c) 2026 Mohit Sinha, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original author is implied.
See README.md. -/

public import Mathlib.Topology.MetricSpace.HausdorffDistance
public import Papers.arxiv_2609_08066.BlockRankSelection
public import Papers.arxiv_2609_08066.RitzOverlap

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Analysis.InnerProductSpace.SingularValues
import TauCeti.Analysis.Matrix.Eigenvalues.Basic
import TauCeti.Analysis.OperatorIdeal.ApproximationNumber.EckartYoung
import TauCeti.Analysis.OperatorIdeal.ApproximationNumber.MinMax

/-!
# Chronological Overlap Accumulation and Physical-Rank Test for Ritz Ghosts

Formalizes the chronological overlap accumulation formula `\label{eq:accumulated-ritz-overlap}`
with singular-value monotonicity, ghost multiplicity `q - rank_η(𝒴)`, the spectral projector `P_I`,
Corollary `\label{cor:physical-rank-ghosts}` (`\label{eq:physical-rank-bound}`), and a genuine
non-vacuity witness with `q = 2 > r = 1` from `arXiv:2609.08066` under standard Lean axioms.

## Main declarations
- `ritzPrefixBasis`, `ritzZeroPadZ`, `ritzAccumulatedGram`, `ritzAccumulatedWZ`,
  `ritzZeroPadZ_isOrthonormalCols`, `ritzPrefixBasis_mul_ritzZeroPadZ`,
  `accumulated_ritz_overlap_step`, `accumulated_ritz_overlap`,
  `ritzAccumulatedWZ_singularValue_mono`, `ritzOverlapWZ_singularValue_le_accumulated`.
- `ghostMultiplicity`, `ghostMultiplicity_monotone_eta`, `ritzSpectralProjector`,
  `ritzSpectralProjector_isSymm`, `ritzSpectralProjector_mul_self`,
  `mul_ritzSpectralProjector_comm`, `ritzSpectralProjector_rank`,
  `le_abs_sub_eigenvalues_of_le_infDist`, `norm_one_sub_ritzSpectralProjector_mulVec_le`.
- `singularValue_le_spectralNorm_one_sub_proj_mul`, `spectralNorm_le_sqrt_cols_mul_colNorm`,
  `physical_rank_ghosts`, `additional_ritz_values_physical_rank_ghosts`,
  `ritz_accumulated_overlap_witness`, `ritz_ghosts_witness`.

## Source correspondence
- `main.tex` (`arXiv:2609.08066`), Section 6.3
  (`\label{eq:accumulated-ritz-overlap}`, numerical-rank ghost multiplicity, and
  `\label{cor:physical-rank-ghosts}` / `\label{eq:physical-rank-hypotheses}`–
  `\label{eq:physical-rank-bound}`).

## Formalization notes
None.
-/

public section

namespace Papers.arxiv_2609_08066

open scoped InnerProductSpace Matrix Matrix.Norms.L2Operator

section PrivateLinHelpers
private lemma mul_toEuclideanLin_eq {l m n : Type*} [Fintype m] [DecidableEq m] [Fintype n]
    [DecidableEq n] (M : Matrix l m ℝ) (N : Matrix m n ℝ) (x : EuclideanSpace ℝ n) :
    (M * N).toEuclideanLin x = M.toEuclideanLin (N.toEuclideanLin x) :=
  WithLp.ofLp_injective 2 (Matrix.mulVec_mulVec x.ofLp M N).symm

private lemma inner_toEuclideanLin_transpose {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n]
    [DecidableEq n] (M : Matrix m n ℝ) (x : EuclideanSpace ℝ n) (y : EuclideanSpace ℝ m) :
    ⟪M.toEuclideanLin x, y⟫_ℝ = ⟪x, Mᵀ.toEuclideanLin y⟫_ℝ := by
  have hconj : Mᵀ = Mᴴ := (Matrix.conjTranspose_eq_transpose_of_trivial M).symm
  rw [hconj, Matrix.toEuclideanLin_conjTranspose_eq_adjoint, LinearMap.adjoint_inner_right]

private lemma one_toEuclideanLin_apply {m : Type*} [Fintype m] [DecidableEq m]
    (x : EuclideanSpace ℝ m) : (1 : Matrix m m ℝ).toEuclideanLin x = x := by
  ext i; exact congrFun (Matrix.one_mulVec x.ofLp) i

private lemma norm_toEuclideanLin_sq_eq_inner_transpose_mul {m n : Type*} [Fintype m]
    [Fintype n] [DecidableEq n] (M : Matrix m n ℝ) (x : EuclideanSpace ℝ n) :
    ‖M.toEuclideanLin x‖ ^ 2 = ⟪(Mᵀ * M).toEuclideanLin x, x⟫_ℝ := by
  classical
  rw [← real_inner_self_eq_norm_sq, inner_toEuclideanLin_transpose, ← mul_toEuclideanLin_eq,
    real_inner_comm]
end PrivateLinHelpers

/-! ### Chronological Overlap Accumulation (`eq:accumulated-ritz-overlap`) -/

section ChronologicalOverlapAccumulation

/-- Prefix basis `[V_0 ⋯ V_{ℓ-1}]` on variable-width block indices `Fin ℓ`. -/
def ritzPrefixBasis {n : ℕ} {r : ℕ → ℕ} (V : ∀ h : ℕ, Matrix (Fin n) (Fin (r h)) ℝ)
    (ℓ : ℕ) : Matrix (Fin n) (BlockIdx fun h : Fin ℓ ↦ r h.1) ℝ :=
  blockHorizConcat fun h : Fin ℓ ↦ V h.1

theorem ritzPrefixBasis_def {n : ℕ} {r : ℕ → ℕ}
    (V : ∀ h : ℕ, Matrix (Fin n) (Fin (r h)) ℝ) (ℓ : ℕ) :
    ritzPrefixBasis V ℓ = blockHorizConcat fun h : Fin ℓ ↦ V h.1 := by rfl

/-- Zero-padding of `Z` from prefix length `j` to prefix length `ℓ` (`main.tex:3843-3844`). -/
def ritzZeroPadZ {r : ℕ → ℕ} (j ℓ : ℕ) {d : ℕ}
    (Z : Matrix (BlockIdx fun h : Fin j ↦ r h.1) (Fin d) ℝ) :
    Matrix (BlockIdx fun h : Fin ℓ ↦ r h.1) (Fin d) ℝ :=
  Matrix.of fun p c ↦ if hp : p.1.1 < j then Z ⟨⟨p.1.1, hp⟩, p.2⟩ c else 0

theorem ritzZeroPadZ_def {r : ℕ → ℕ} (j ℓ : ℕ) {d : ℕ}
    (Z : Matrix (BlockIdx fun h : Fin j ↦ r h.1) (Fin d) ℝ) :
    ritzZeroPadZ j ℓ Z =
      Matrix.of fun p c ↦ if hp : p.1.1 < j then Z ⟨⟨p.1.1, hp⟩, p.2⟩ c else 0 := by rfl

@[simp]
theorem ritzZeroPadZ_self {r : ℕ → ℕ} (j : ℕ) {d : ℕ}
    (Z : Matrix (BlockIdx fun h : Fin j ↦ r h.1) (Fin d) ℝ) :
    ritzZeroPadZ j j Z = Z := by
  ext ⟨⟨h, hh⟩, x⟩ c; simp [ritzZeroPadZ_def]

/-- Accumulated Gram matrix `G_ℓ = [V_0 ⋯ V_{ℓ-1}]ᵀ [V_0 ⋯ V_{ℓ-1}]`. -/
def ritzAccumulatedGram {n : ℕ} {r : ℕ → ℕ}
    (V : ∀ h : ℕ, Matrix (Fin n) (Fin (r h)) ℝ) (ℓ : ℕ) :
    Matrix (BlockIdx fun h : Fin ℓ ↦ r h.1) (BlockIdx fun h : Fin ℓ ↦ r h.1) ℝ :=
  ritzGram (ritzPrefixBasis V ℓ)

theorem ritzAccumulatedGram_def {n : ℕ} {r : ℕ → ℕ}
    (V : ∀ h : ℕ, Matrix (Fin n) (Fin (r h)) ℝ) (ℓ : ℕ) :
    ritzAccumulatedGram V ℓ = ritzGram (ritzPrefixBasis V ℓ) := by rfl

/-- Accumulated overlap matrix `W_{Z,ℓ} = (I - Z_ℓ Z_ℓᵀ) G_ℓ Z_ℓ`. -/
def ritzAccumulatedWZ {n : ℕ} {r : ℕ → ℕ}
    (V : ∀ h : ℕ, Matrix (Fin n) (Fin (r h)) ℝ) (j ℓ : ℕ) {d : ℕ}
    (Z : Matrix (BlockIdx fun h : Fin j ↦ r h.1) (Fin d) ℝ) :
    Matrix (BlockIdx fun h : Fin ℓ ↦ r h.1) (Fin d) ℝ :=
  ritzOverlapWZ (ritzAccumulatedGram V ℓ) (ritzZeroPadZ j ℓ Z)

theorem ritzAccumulatedWZ_def {n : ℕ} {r : ℕ → ℕ}
    (V : ∀ h : ℕ, Matrix (Fin n) (Fin (r h)) ℝ) (j ℓ : ℕ) {d : ℕ}
    (Z : Matrix (BlockIdx fun h : Fin j ↦ r h.1) (Fin d) ℝ) :
    ritzAccumulatedWZ V j ℓ Z = ritzOverlapWZ (ritzAccumulatedGram V ℓ) (ritzZeroPadZ j ℓ Z) := by
  rfl

private lemma sum_fin_lt_eq_sum {j ℓ : ℕ} (hjℓ : j ≤ ℓ) {M : Type*} [AddCommMonoid M]
    (f : Fin ℓ → M) (g : Fin j → M) (hf0 : ∀ h : Fin ℓ, j ≤ h.1 → f h = 0)
    (hfg : ∀ h : Fin j, f (Fin.castLE hjℓ h) = g h) : ∑ h : Fin ℓ, f h = ∑ h : Fin j, g h := by
  classical
  rw [← Finset.sum_filter_of_ne (s := (Finset.univ : Finset (Fin ℓ)))
    (p := fun h : Fin ℓ ↦ h.1 < j) fun h _ hne ↦ by_contra fun hn ↦ hne (hf0 h (not_lt.mp hn))]
  symm
  refine Finset.sum_bij (fun h _ ↦ Fin.castLE hjℓ h)
    (fun h _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, h.2⟩)
    (fun _ _ _ _ h ↦ Fin.castLE_injective hjℓ h)
    (fun h hh ↦ ⟨⟨h.1, (Finset.mem_filter.mp hh).2⟩, Finset.mem_univ _, rfl⟩)
    (fun h _ ↦ (hfg h).symm)

theorem ritzZeroPadZ_isOrthonormalCols {r : ℕ → ℕ} {j ℓ d : ℕ} (hjℓ : j ≤ ℓ)
    {Z : Matrix (BlockIdx fun h : Fin j ↦ r h.1) (Fin d) ℝ} (hZ : Z.IsOrthonormalCols) :
    (ritzZeroPadZ j ℓ Z).IsOrthonormalCols := by
  rw [Matrix.isOrthonormalCols_iff] at hZ ⊢
  rw [← hZ]; ext a b
  simp only [Matrix.mul_apply, Matrix.transpose_apply, ritzZeroPadZ_def, Matrix.of_apply,
    Fintype.sum_sigma]
  refine sum_fin_lt_eq_sum hjℓ _ _
    (fun h hh ↦ Finset.sum_eq_zero fun x _ ↦ by simp [not_lt.mpr hh])
    (fun h ↦ Finset.sum_congr rfl fun x _ ↦ by simp [h.2])

theorem ritzPrefixBasis_mul_ritzZeroPadZ {n : ℕ} {r : ℕ → ℕ}
    (V : ∀ h : ℕ, Matrix (Fin n) (Fin (r h)) ℝ) {j ℓ d : ℕ} (hjℓ : j ≤ ℓ)
    (Z : Matrix (BlockIdx fun h : Fin j ↦ r h.1) (Fin d) ℝ) :
    ritzPrefixBasis V ℓ * ritzZeroPadZ j ℓ Z = ritzPrefixBasis V j * Z := by
  ext row col
  simp only [Matrix.mul_apply, ritzPrefixBasis_def, blockHorizConcat_apply, ritzZeroPadZ_def,
    Matrix.of_apply, Fintype.sum_sigma]
  refine sum_fin_lt_eq_sum hjℓ _ _
    (fun h hh ↦ Finset.sum_eq_zero fun x _ ↦ by simp [not_lt.mpr hh])
    (fun h ↦ Finset.sum_congr rfl fun x _ ↦ by simp [h.2])

private lemma ritzPrefixBasis_mul_transpose_eq_sum {n : ℕ} {r : ℕ → ℕ}
    (V : ∀ h : ℕ, Matrix (Fin n) (Fin (r h)) ℝ) (ℓ : ℕ) :
    ritzPrefixBasis V ℓ * (ritzPrefixBasis V ℓ)ᵀ = ∑ h : Fin ℓ, V h.1 * (V h.1)ᵀ := by
  ext a b
  simp only [Matrix.mul_apply, Matrix.transpose_apply, ritzPrefixBasis_def, blockHorizConcat_apply,
    Fintype.sum_sigma, Matrix.sum_apply]

private lemma ritzPrefixBasis_mul_transpose_step {n : ℕ} {r : ℕ → ℕ}
    (V : ∀ h : ℕ, Matrix (Fin n) (Fin (r h)) ℝ) {ℓ₁ ℓ₂ : ℕ} (hℓ : ℓ₁ ≤ ℓ₂) :
    ritzPrefixBasis V ℓ₂ * (ritzPrefixBasis V ℓ₂)ᵀ =
      ritzPrefixBasis V ℓ₁ * (ritzPrefixBasis V ℓ₁)ᵀ + ∑ h ∈ Finset.Ico ℓ₁ ℓ₂, V h * (V h)ᵀ := by
  rw [ritzPrefixBasis_mul_transpose_eq_sum, ritzPrefixBasis_mul_transpose_eq_sum,
    Fin.sum_univ_eq_sum_range (fun h ↦ V h * (V h)ᵀ) ℓ₂,
    Fin.sum_univ_eq_sum_range (fun h ↦ V h * (V h)ᵀ) ℓ₁, ← Nat.Ico_zero_eq_range,
    ← Nat.Ico_zero_eq_range, Finset.sum_Ico_consecutive _ (Nat.zero_le ℓ₁) hℓ]

private lemma ritzOverlapWZ_transpose_mul_self {ι : Type*} [Fintype ι] [DecidableEq ι] {d : ℕ}
    (G : Matrix ι ι ℝ) {Z : Matrix ι (Fin d) ℝ} (hZ : Z.IsOrthonormalCols) :
    (ritzOverlapWZ G Z)ᵀ * ritzOverlapWZ G Z =
      (G * Z)ᵀ * (G * Z) - (ritzOverlapKZ G Z)ᵀ * ritzOverlapKZ G Z := by
  have h1 : G * Z = Z * ritzOverlapKZ G Z + ritzOverlapWZ G Z :=
    mul_eq_mul_ritzOverlapKZ_add_ritzOverlapWZ G Z
  have h2 : Zᵀ * ritzOverlapWZ G Z = 0 := transpose_mul_ritzOverlapWZ G hZ
  have h2T : (ritzOverlapWZ G Z)ᵀ * Z = 0 := by
    have htr := congrArg Matrix.transpose h2
    simpa only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.transpose_zero] using htr
  have hsq : (G * Z)ᵀ * (G * Z) =
      (ritzOverlapKZ G Z)ᵀ * ritzOverlapKZ G Z + (ritzOverlapWZ G Z)ᵀ * ritzOverlapWZ G Z := by
    calc (G * Z)ᵀ * (G * Z)
        = (Z * ritzOverlapKZ G Z + ritzOverlapWZ G Z)ᵀ *
            (Z * ritzOverlapKZ G Z + ritzOverlapWZ G Z) := by rw [← h1]
      _ = (ritzOverlapKZ G Z)ᵀ * (Zᵀ * Z) * ritzOverlapKZ G Z +
            (ritzOverlapKZ G Z)ᵀ * (Zᵀ * ritzOverlapWZ G Z) +
            ((ritzOverlapWZ G Z)ᵀ * Z) * ritzOverlapKZ G Z +
            (ritzOverlapWZ G Z)ᵀ * ritzOverlapWZ G Z := by
          simp only [Matrix.transpose_add, Matrix.transpose_mul, Matrix.add_mul, Matrix.mul_add,
            Matrix.mul_assoc]; abel
      _ = _ := by
          rw [Matrix.isOrthonormalCols_iff.mp hZ, Matrix.mul_one, h2, h2T, Matrix.mul_zero,
            Matrix.zero_mul, add_zero, add_zero]
  exact eq_sub_of_add_eq' hsq.symm

/-- Incremental chronological overlap identity for `j ≤ ℓ₁ ≤ ℓ₂`. -/
theorem accumulated_ritz_overlap_step {n : ℕ} {r : ℕ → ℕ}
    (V : ∀ h : ℕ, Matrix (Fin n) (Fin (r h)) ℝ) {j ℓ₁ ℓ₂ d : ℕ} (hjℓ₁ : j ≤ ℓ₁) (hℓ₁₂ : ℓ₁ ≤ ℓ₂)
    {Z : Matrix (BlockIdx fun h : Fin j ↦ r h.1) (Fin d) ℝ} (hZ : Z.IsOrthonormalCols) :
    let X0 := ritzPrefixBasis V j * Z
    (ritzAccumulatedWZ V j ℓ₂ Z)ᵀ * ritzAccumulatedWZ V j ℓ₂ Z =
      (ritzAccumulatedWZ V j ℓ₁ Z)ᵀ * ritzAccumulatedWZ V j ℓ₁ Z +
        ∑ h ∈ Finset.Ico ℓ₁ ℓ₂, X0ᵀ * V h * (V h)ᵀ * X0 := by
  intro X0
  have h1 := ritzOverlapWZ_transpose_mul_self (ritzAccumulatedGram V ℓ₁)
    (ritzZeroPadZ_isOrthonormalCols hjℓ₁ hZ)
  have h2 := ritzOverlapWZ_transpose_mul_self (ritzAccumulatedGram V ℓ₂)
    (ritzZeroPadZ_isOrthonormalCols (hjℓ₁.trans hℓ₁₂) hZ)
  have hGZ : ∀ {ℓ : ℕ}, j ≤ ℓ →
      (ritzAccumulatedGram V ℓ * ritzZeroPadZ j ℓ Z)ᵀ *
        (ritzAccumulatedGram V ℓ * ritzZeroPadZ j ℓ Z) =
      X0ᵀ * (ritzPrefixBasis V ℓ * (ritzPrefixBasis V ℓ)ᵀ) * X0 := fun {ℓ} hjℓ ↦ by
    rw [ritzAccumulatedGram_def, ritzGram_def, Matrix.mul_assoc,
      ritzPrefixBasis_mul_ritzZeroPadZ V hjℓ Z, Matrix.transpose_mul, Matrix.transpose_mul,
      Matrix.transpose_transpose]
    simp only [X0, Matrix.mul_assoc]
  have hKZ : ∀ {ℓ : ℕ}, j ≤ ℓ →
      ritzOverlapKZ (ritzAccumulatedGram V ℓ) (ritzZeroPadZ j ℓ Z) = X0ᵀ * X0 := fun {ℓ} hjℓ ↦ by
    rw [ritzOverlapKZ_def, ritzAccumulatedGram_def, ritzGram_def, Matrix.mul_assoc,
      Matrix.mul_assoc, ritzPrefixBasis_mul_ritzZeroPadZ V hjℓ Z,
      ← Matrix.mul_assoc _ (ritzPrefixBasis V ℓ)ᵀ, ← Matrix.transpose_mul,
      ritzPrefixBasis_mul_ritzZeroPadZ V hjℓ Z]
  rw [ritzAccumulatedWZ_def, h2, hGZ (hjℓ₁.trans hℓ₁₂), hKZ (hjℓ₁.trans hℓ₁₂),
    ritzAccumulatedWZ_def, h1, hGZ hjℓ₁, hKZ hjℓ₁, ritzPrefixBasis_mul_transpose_step V hℓ₁₂,
    Matrix.mul_add, Matrix.add_mul, Matrix.mul_sum, Matrix.sum_mul]
  have hsum_assoc : ∑ h ∈ Finset.Ico ℓ₁ ℓ₂, X0ᵀ * (V h * (V h)ᵀ) * X0 =
      ∑ h ∈ Finset.Ico ℓ₁ ℓ₂, X0ᵀ * V h * (V h)ᵀ * X0 :=
    Finset.sum_congr rfl fun h _ ↦ by simp only [Matrix.mul_assoc]
  rw [hsum_assoc]; abel

/-- **Chronological overlap accumulation** (`\label{eq:accumulated-ritz-overlap}`):
`W_{Z,ℓ}ᵀ W_{Z,ℓ} = W_{Z,j}ᵀ W_{Z,j} + ∑_{h=j}^{ℓ-1} X_0ᵀ V_h V_hᵀ X_0` for `j ≤ ℓ`. -/
theorem accumulated_ritz_overlap {n : ℕ} {r : ℕ → ℕ}
    (V : ∀ h : ℕ, Matrix (Fin n) (Fin (r h)) ℝ) {j ℓ d : ℕ} (hjℓ : j ≤ ℓ)
    {Z : Matrix (BlockIdx fun h : Fin j ↦ r h.1) (Fin d) ℝ} (hZ : Z.IsOrthonormalCols) :
    let X0 := ritzPrefixBasis V j * Z
    let WZj := ritzOverlapWZ (ritzGram (ritzPrefixBasis V j)) Z
    (ritzAccumulatedWZ V j ℓ Z)ᵀ * ritzAccumulatedWZ V j ℓ Z =
      WZjᵀ * WZj + ∑ h ∈ Finset.Ico j ℓ, X0ᵀ * V h * (V h)ᵀ * X0 := by
  simpa only [ritzAccumulatedWZ_def, ritzAccumulatedGram_def, ritzZeroPadZ_self] using
    accumulated_ritz_overlap_step V le_rfl hjℓ hZ

/-- Every singular value of `W_{Z,ℓ}` is nondecreasing in `ℓ ≥ j` (`main.tex:3861-3863`). -/
theorem ritzAccumulatedWZ_singularValue_mono {n : ℕ} {r : ℕ → ℕ}
    (V : ∀ h : ℕ, Matrix (Fin n) (Fin (r h)) ℝ) {j ℓ₁ ℓ₂ d : ℕ} (hjℓ₁ : j ≤ ℓ₁) (hℓ₁₂ : ℓ₁ ≤ ℓ₂)
    {Z : Matrix (BlockIdx fun h : Fin j ↦ r h.1) (Fin d) ℝ} (hZ : Z.IsOrthonormalCols) (s : ℕ) :
    (ritzAccumulatedWZ V j ℓ₁ Z).singularValue s ≤
      (ritzAccumulatedWZ V j ℓ₂ Z).singularValue s := by
  have hacc := accumulated_ritz_overlap_step V hjℓ₁ hℓ₁₂ hZ
  set X0 := ritzPrefixBasis V j * Z
  set W1 := ritzAccumulatedWZ V j ℓ₁ Z
  set W2 := ritzAccumulatedWZ V j ℓ₂ Z
  have hnorm : ∀ x : EuclideanSpace ℝ (Fin d),
      ‖W1.toEuclideanLin x‖ ≤ 1 * ‖W2.toEuclideanLin x‖ := fun x ↦ by
    rw [one_mul]
    refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
    rw [norm_toEuclideanLin_sq_eq_inner_transpose_mul,
      norm_toEuclideanLin_sq_eq_inner_transpose_mul, hacc, map_add, LinearMap.add_apply,
      inner_add_left]
    have hsum_nn : 0 ≤ ⟪(∑ h ∈ Finset.Ico ℓ₁ ℓ₂, X0ᵀ * V h * (V h)ᵀ * X0).toEuclideanLin x,
        x⟫_ℝ := by
      rw [map_sum, LinearMap.sum_apply, sum_inner]
      refine Finset.sum_nonneg fun h _ ↦ ?_
      have hterm : X0ᵀ * V h * (V h)ᵀ * X0 = ((V h)ᵀ * X0)ᵀ * ((V h)ᵀ * X0) := by
        dsimp only [X0]; simp only [Matrix.transpose_mul, Matrix.transpose_transpose,
          Matrix.mul_assoc]
      rw [hterm, ← norm_toEuclideanLin_sq_eq_inner_transpose_mul]
      exact sq_nonneg _
    linarith
  simpa only [Matrix.singularValue_def, one_mul] using
    LinearMap.singularValues_le_mul_of_norm_apply_le hnorm s

theorem ritzOverlapWZ_singularValue_le_accumulated {n : ℕ} {r : ℕ → ℕ}
    (V : ∀ h : ℕ, Matrix (Fin n) (Fin (r h)) ℝ) {j ℓ d : ℕ} (hjℓ : j ≤ ℓ)
    {Z : Matrix (BlockIdx fun h : Fin j ↦ r h.1) (Fin d) ℝ} (hZ : Z.IsOrthonormalCols) (s : ℕ) :
    (ritzOverlapWZ (ritzGram (ritzPrefixBasis V j)) Z).singularValue s ≤
      (ritzAccumulatedWZ V j ℓ Z).singularValue s := by
  simpa only [ritzAccumulatedWZ_def, ritzAccumulatedGram_def, ritzZeroPadZ_self] using
    ritzAccumulatedWZ_singularValue_mono V le_rfl hjℓ hZ s

end ChronologicalOverlapAccumulation

/-! ### Ghost Multiplicity and Spectral Projector -/

section GhostMultiplicityAndProjector

/-- Ghost multiplicity `q - rank_η(Y)` measuring numerical redundancy (`main.tex:3876-3877`). -/
noncomputable def ghostMultiplicity {m k : ℕ} (eta : ℝ) (Y : Matrix (Fin m) (Fin k) ℝ) : ℕ :=
  k - numericalRank eta Y

theorem ghostMultiplicity_def {m k : ℕ} (eta : ℝ) (Y : Matrix (Fin m) (Fin k) ℝ) :
    ghostMultiplicity eta Y = k - numericalRank eta Y := by rfl

theorem ghostMultiplicity_monotone_eta {m k : ℕ} (Y : Matrix (Fin m) (Fin k) ℝ) :
    Monotone fun eta ↦ ghostMultiplicity eta Y := fun _ _ h ↦
  Nat.sub_le_sub_left (numericalRank_antitone_tau Y h) k

/-- Orthogonal spectral projector `P_I` of symmetric `A` onto a real set `I : Set ℝ`
(`main.tex:3887`). -/
noncomputable def ritzSpectralProjector {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℝ} (hA : A.IsSymm) (I : Set ℝ) : Matrix ι ι ℝ :=
  let hAH : A.IsHermitian := Matrix.isHermitian_iff_isSymm.mpr hA
  let U : Matrix ι ι ℝ := hAH.eigenvectorUnitary
  U * Matrix.diagonal (I.indicator (fun _ ↦ (1 : ℝ)) ∘ hAH.eigenvalues) * Uᵀ

theorem ritzSpectralProjector_def {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℝ} (hA : A.IsSymm) (I : Set ℝ) :
    let hAH : A.IsHermitian := Matrix.isHermitian_iff_isSymm.mpr hA
    let U : Matrix ι ι ℝ := hAH.eigenvectorUnitary
    ritzSpectralProjector hA I =
      U * Matrix.diagonal (I.indicator (fun _ ↦ (1 : ℝ)) ∘ hAH.eigenvalues) * Uᵀ := by rfl

private lemma eigenvectorUnitary_mul_transpose {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℝ} (hAH : A.IsHermitian) :
    (hAH.eigenvectorUnitary : Matrix ι ι ℝ) * (hAH.eigenvectorUnitary : Matrix ι ι ℝ)ᵀ = 1 := by
  have h := Unitary.coe_mul_star_self hAH.eigenvectorUnitary
  rwa [Unitary.coe_star, Matrix.star_eq_conjTranspose,
    Matrix.conjTranspose_eq_transpose_of_trivial] at h

private lemma eigenvectorUnitary_transpose_mul {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℝ} (hAH : A.IsHermitian) :
    (hAH.eigenvectorUnitary : Matrix ι ι ℝ)ᵀ * (hAH.eigenvectorUnitary : Matrix ι ι ℝ) = 1 := by
  have h := Unitary.coe_star_mul_self hAH.eigenvectorUnitary
  rwa [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] at h

private lemma isHermitian_spectral_decomp_real {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℝ} (hAH : A.IsHermitian) :
    A = (hAH.eigenvectorUnitary : Matrix ι ι ℝ) * Matrix.diagonal hAH.eigenvalues *
      (hAH.eigenvectorUnitary : Matrix ι ι ℝ)ᵀ := by
  have hsp := hAH.spectral_theorem
  rw [Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose,
    Matrix.conjTranspose_eq_transpose_of_trivial] at hsp
  have hdiag : Matrix.diagonal (RCLike.ofReal ∘ hAH.eigenvalues) =
      Matrix.diagonal hAH.eigenvalues := by
    ext i j; by_cases hij : i = j <;> simp [hij]
  rwa [hdiag] at hsp

theorem ritzSpectralProjector_isSymm {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℝ} (hA : A.IsSymm) (I : Set ℝ) : (ritzSpectralProjector hA I).IsSymm := by
  rw [ritzSpectralProjector_def, Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_mul,
    Matrix.transpose_transpose, Matrix.diagonal_transpose, Matrix.mul_assoc]

theorem ritzSpectralProjector_mul_self {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℝ} (hA : A.IsSymm) (I : Set ℝ) :
    ritzSpectralProjector hA I * ritzSpectralProjector hA I = ritzSpectralProjector hA I := by
  let hAH := Matrix.isHermitian_iff_isSymm.mpr hA
  let U : Matrix ι ι ℝ := hAH.eigenvectorUnitary
  let d := I.indicator (fun _ ↦ (1 : ℝ)) ∘ hAH.eigenvalues
  have hdd : Matrix.diagonal d * Matrix.diagonal d = Matrix.diagonal d := by
    rw [Matrix.diagonal_mul_diagonal]
    ext i j; by_cases hij : i = j
    · subst hij
      by_cases hi : hAH.eigenvalues i ∈ I <;> simp [d, hi]
    · simp [hij]
  rw [ritzSpectralProjector_def]
  calc (U * Matrix.diagonal d * Uᵀ) * (U * Matrix.diagonal d * Uᵀ)
      = U * (Matrix.diagonal d * (Uᵀ * U) * Matrix.diagonal d) * Uᵀ := by
        simp only [Matrix.mul_assoc]
    _ = U * (Matrix.diagonal d * Matrix.diagonal d) * Uᵀ := by
        rw [eigenvectorUnitary_transpose_mul hAH, Matrix.mul_one]
    _ = U * Matrix.diagonal d * Uᵀ := by rw [hdd]

theorem mul_ritzSpectralProjector_comm {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℝ} (hA : A.IsSymm) (I : Set ℝ) :
    A * ritzSpectralProjector hA I = ritzSpectralProjector hA I * A := by
  let hAH := Matrix.isHermitian_iff_isSymm.mpr hA
  let U : Matrix ι ι ℝ := hAH.eigenvectorUnitary
  let d := I.indicator (fun _ ↦ (1 : ℝ)) ∘ hAH.eigenvalues
  have hAeq : A = U * Matrix.diagonal hAH.eigenvalues * Uᵀ :=
    isHermitian_spectral_decomp_real hAH
  have hcomm : Matrix.diagonal hAH.eigenvalues * Matrix.diagonal d =
      Matrix.diagonal d * Matrix.diagonal hAH.eigenvalues := by
    rw [Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
    congr 1; ext k; exact mul_comm _ _
  rw [ritzSpectralProjector_def]
  calc A * (U * Matrix.diagonal d * Uᵀ)
      = (U * Matrix.diagonal hAH.eigenvalues * Uᵀ) * (U * Matrix.diagonal d * Uᵀ) := by
        rw [← hAeq]
    _ = U * (Matrix.diagonal hAH.eigenvalues * (Uᵀ * U) * Matrix.diagonal d) * Uᵀ := by
        simp only [Matrix.mul_assoc]
    _ = U * (Matrix.diagonal d * (Uᵀ * U) * Matrix.diagonal hAH.eigenvalues) * Uᵀ := by
        rw [eigenvectorUnitary_transpose_mul hAH, Matrix.mul_one, hcomm, Matrix.mul_one]
    _ = (U * Matrix.diagonal d * Uᵀ) * (U * Matrix.diagonal hAH.eigenvalues * Uᵀ) := by
        simp only [Matrix.mul_assoc]
    _ = (U * Matrix.diagonal d * Uᵀ) * A := by rw [← hAeq]

theorem ritzSpectralProjector_rank {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℝ} (hA : A.IsSymm) (I : Set ℝ) :
    let hAH : A.IsHermitian := Matrix.isHermitian_iff_isSymm.mpr hA
    (ritzSpectralProjector hA I).rank = {k : ι | hAH.eigenvalues k ∈ I}.ncard := by
  classical
  intro hAH
  let U : Matrix ι ι ℝ := hAH.eigenvectorUnitary
  let d := I.indicator (fun _ ↦ (1 : ℝ)) ∘ hAH.eigenvalues
  have hU : U.IsOrthonormalCols :=
    Matrix.isOrthonormalCols_iff.mpr (eigenvectorUnitary_transpose_mul hAH)
  rw [ritzSpectralProjector_def, Matrix.mul_assoc, hU.rank_mul_left, ← Matrix.rank_transpose,
    Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.diagonal_transpose,
    hU.rank_mul_left, Matrix.rank_diagonal, Fintype.card_subtype, ← Set.ncard_coe_finset,
    Finset.coe_filter_univ]
  congr 1; ext k
  by_cases hk : hAH.eigenvalues k ∈ I <;> simp [hk]

theorem le_abs_sub_eigenvalues_of_le_infDist {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℝ} (hA : A.IsSymm) {I : Set ℝ} {θ γ : ℝ}
    (hne : (spectrum ℝ A \ I).Nonempty) (hdist : γ ≤ Metric.infDist θ (spectrum ℝ A \ I)) :
    let hAH : A.IsHermitian := Matrix.isHermitian_iff_isSymm.mpr hA
    ∀ k : ι, hAH.eigenvalues k ∉ I → γ ≤ |θ - hAH.eigenvalues k| := fun k hk ↦ by
  have hmem : (Matrix.isHermitian_iff_isSymm.mpr hA).eigenvalues k ∈ spectrum ℝ A \ I :=
    ⟨(Matrix.isHermitian_iff_isSymm.mpr hA).eigenvalues_mem_spectrum_real k, hk⟩
  simpa only [Real.dist_eq] using (Metric.le_infDist hne).mp hdist hmem

private lemma one_sub_ritzSpectralProjector_eigenvectorBasis {ι : Type*} [Fintype ι]
    [DecidableEq ι] {A : Matrix ι ι ℝ} (hA : A.IsSymm) (I : Set ℝ) (k : ι) :
    let hAH : A.IsHermitian := Matrix.isHermitian_iff_isSymm.mpr hA
    (1 - ritzSpectralProjector hA I).toEuclideanLin (hAH.eigenvectorBasis k) =
      (1 - I.indicator (fun _ ↦ (1 : ℝ)) (hAH.eigenvalues k)) • hAH.eigenvectorBasis k := by
  classical
  intro hAH
  let U : Matrix ι ι ℝ := hAH.eigenvectorUnitary
  let d := I.indicator (fun _ ↦ (1 : ℝ)) ∘ hAH.eigenvalues
  have hUTv : Uᵀ *ᵥ ⇑(hAH.eigenvectorBasis k) = Pi.single k 1 := by
    have h := hAH.star_eigenvectorUnitary_mulVec k
    have hstar : star (hAH.eigenvectorUnitary : Matrix ι ι ℝ) = Uᵀ := by
      rw [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial]
    rwa [hstar] at h
  have hPIv : (ritzSpectralProjector hA I).toEuclideanLin (hAH.eigenvectorBasis k) =
      d k • hAH.eigenvectorBasis k := by
    have hsm : Pi.single k (d k) = d k • Pi.single k (1 : ℝ) := by
      ext j; by_cases hj : j = k <;> simp [hj]
    ext i
    change ((U * Matrix.diagonal d * Uᵀ) *ᵥ ⇑(hAH.eigenvectorBasis k)) i = _
    rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hUTv,
      Matrix.diagonal_mulVec_single, mul_one, hsm, Matrix.mulVec_smul,
      hAH.eigenvectorUnitary_mulVec]
    rfl
  rw [map_sub Matrix.toEuclideanLin, LinearMap.sub_apply, one_toEuclideanLin_apply, hPIv]
  conv_lhs => lhs; rw [← one_smul ℝ (hAH.eigenvectorBasis k)]
  rw [← sub_smul]; rfl

theorem norm_one_sub_ritzSpectralProjector_mulVec_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℝ} (hA : A.IsSymm) (I : Set ℝ) {θ ρ γ : ℝ} (hγ : 0 < γ)
    (hSep : ∀ k : ι, (Matrix.isHermitian_iff_isSymm.mpr hA).eigenvalues k ∉ I →
      γ ≤ |θ - (Matrix.isHermitian_iff_isSymm.mpr hA).eigenvalues k|)
    {y : EuclideanSpace ℝ ι} (hy : ‖(A - θ • 1).toEuclideanLin y‖ ≤ ρ) :
    ‖(1 - ritzSpectralProjector hA I).toEuclideanLin y‖ ≤ ρ / γ := by
  classical
  let hAH := Matrix.isHermitian_iff_isSymm.mpr hA
  let m := Fintype.card ι
  let e : Fin m ≃ ι := Fintype.equivOfCardEq (Fintype.card_fin m)
  let w : OrthonormalBasis (Fin m) ℝ (EuclideanSpace ℝ ι) := hAH.eigenvectorBasis.reindex e.symm
  have hP_eig : ∀ k : Fin m, (1 - ritzSpectralProjector hA I).toEuclideanLin (w k) =
      (if hAH.eigenvalues (e k) ∈ I then (0 : ℝ) else 1) • w k := fun k ↦ by
    have hwk : w k = hAH.eigenvectorBasis (e k) := by simp [w]
    rw [hwk, one_sub_ritzSpectralProjector_eigenvectorBasis]
    by_cases hk : hAH.eigenvalues (e k) ∈ I <;> simp [hk]
  have hA_eig : ∀ k : Fin m, (A - θ • 1).toEuclideanLin (w k) =
      (hAH.eigenvalues (e k) - θ) • w k := fun k ↦ by
    have hwk : w k = hAH.eigenvectorBasis (e k) := by simp [w]
    have hAk : A.toEuclideanLin (w k) = hAH.eigenvalues (e k) • w k := by
      rw [hwk]; ext i
      exact congrArg (fun v : ι → ℝ ↦ v i) (hAH.mulVec_eigenvectorBasis (e k))
    rw [map_sub Matrix.toEuclideanLin, LinearMap.sub_apply, hAk, map_smul Matrix.toEuclideanLin,
      LinearMap.smul_apply, one_toEuclideanLin_apply, sub_smul]
  have hsq1 := LinearMap.sq_norm_apply_eq_sum_of_eigenbasis
    (1 - ritzSpectralProjector hA I).toEuclideanLin w hP_eig y
  have hsq2 := LinearMap.sq_norm_apply_eq_sum_of_eigenbasis (A - θ • 1).toEuclideanLin w hA_eig y
  have hmul_sq : γ ^ 2 * ‖(1 - ritzSpectralProjector hA I).toEuclideanLin y‖ ^ 2 ≤
      ‖(A - θ • 1).toEuclideanLin y‖ ^ 2 := by
    rw [hsq1, hsq2, Finset.mul_sum]
    refine Finset.sum_le_sum fun k _ ↦ ?_
    by_cases hk : hAH.eigenvalues (e k) ∈ I
    · simp only [hk, ↓reduceIte, norm_zero, zero_pow two_ne_zero, zero_mul, mul_zero]
      positivity
    · simp only [hk, ↓reduceIte, norm_one, one_pow, one_mul, Real.norm_eq_abs, sq_abs]
      have hsep := pow_le_pow_left₀ hγ.le (hSep (e k) hk) 2
      refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
      have hsq_eq : (θ - hAH.eigenvalues (e k)) ^ 2 = (hAH.eigenvalues (e k) - θ) ^ 2 := by ring
      rwa [sq_abs, hsq_eq] at hsep
  have hle_mul : γ * ‖(1 - ritzSpectralProjector hA I).toEuclideanLin y‖ ≤
      ‖(A - θ • 1).toEuclideanLin y‖ := by
    refine (sq_le_sq₀ (mul_nonneg hγ.le (norm_nonneg _)) (norm_nonneg _)).mp ?_
    rwa [mul_pow]
  exact (le_div_iff₀' hγ).mpr (hle_mul.trans hy)

end GhostMultiplicityAndProjector

/-! ### Corollary `cor:physical-rank-ghosts` -/

section PhysicalRankGhosts

/-- Eckart–Young projector bound (`main.tex:3922-3927`):
`σ_{r+1}(Y) ≤ ‖(I - P) Y‖_2` (0-indexed: `Y.singularValue P.rank`), since `(P Y).rank ≤ P.rank`. -/
theorem singularValue_le_spectralNorm_one_sub_proj_mul {n q : ℕ}
    (P : Matrix (Fin n) (Fin n) ℝ) (Y : Matrix (Fin n) (Fin q) ℝ) :
    Y.singularValue P.rank ≤ Matrix.spectralNorm ((1 - P) * Y) := by
  let TY := LinearMap.toContinuousLinearMap Y.toEuclideanLin
  let TPY := LinearMap.toContinuousLinearMap (P * Y).toEuclideanLin
  have hrank : TPY.rank ≤ P.rank := by
    change LinearMap.rank (P * Y).toEuclideanLin ≤ (P.rank : Cardinal)
    rw [LinearMap.rank, ← Module.finrank_eq_rank, ← Matrix.rank_eq_finrank_range_toEuclideanLin]
    exact Nat.cast_le.mpr (Matrix.rank_mul_le_left P Y)
  have hEY := ContinuousLinearMap.singularValue_le_nnnorm_sub TY hrank
  have hEq : (TY.singularValue P.rank : ℝ) = Y.toEuclideanLin.singularValues P.rank :=
    ContinuousLinearMap.singularValue_eq_linearMap_singularValues TY P.rank
  have hEY_real : Y.singularValue P.rank ≤ Matrix.spectralNorm (Y - P * Y) := by
    rw [Matrix.singularValue_def, ← hEq]
    simpa only [TY, TPY, ← map_sub, Matrix.spectralNorm_def, coe_nnNorm] using
      (NNReal.coe_le_coe.mpr hEY)
  rwa [show Y - P * Y = (1 - P) * Y by rw [Matrix.sub_mul, Matrix.one_mul]] at hEY_real

/-- Columnwise norm bound via Frobenius/Cauchy–Schwarz (`main.tex:3927-3929`):
if every column of `M : Matrix (Fin n) (Fin q) ℝ` has norm `≤ C`, then `‖M‖_2 ≤ √q * C`. -/
theorem spectralNorm_le_sqrt_cols_mul_colNorm {n q : ℕ} (M : Matrix (Fin n) (Fin q) ℝ) {C : ℝ}
    (hC : 0 ≤ C)
    (hCol : ∀ i : Fin q, ‖(WithLp.toLp 2 fun row ↦ M row i : EuclideanSpace ℝ (Fin n))‖ ≤ C) :
    Matrix.spectralNorm M ≤ Real.sqrt q * C := by
  refine (Matrix.spectralNorm_le_iff (mul_nonneg (Real.sqrt_nonneg _) hC)).mpr fun x ↦ ?_
  let col : Fin q → EuclideanSpace ℝ (Fin n) := fun i ↦ WithLp.toLp 2 fun row ↦ M row i
  have hMx : M.toEuclideanLin x = ∑ i : Fin q, x.ofLp i • col i := by
    ext row; simp [col, Matrix.mulVec, dotProduct, Finset.sum_apply, mul_comm]
  have htri : ‖M.toEuclideanLin x‖ ≤ C * ∑ i : Fin q, ‖x.ofLp i‖ := by
    rw [hMx]
    refine (norm_sum_le _ _).trans ?_
    calc ∑ i : Fin q, ‖x.ofLp i • col i‖
        = ∑ i : Fin q, ‖x.ofLp i‖ * ‖col i‖ := by
          refine Finset.sum_congr rfl fun i _ ↦ norm_smul _ _
      _ ≤ ∑ i : Fin q, ‖x.ofLp i‖ * C :=
          Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left (hCol i) (norm_nonneg _)
      _ = C * ∑ i : Fin q, ‖x.ofLp i‖ := by rw [← Finset.sum_mul, mul_comm]
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin q))
    (fun i ↦ ‖x.ofLp i‖) (fun _ ↦ (1 : ℝ))
  simp only [mul_one, one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    ← EuclideanSpace.norm_sq_eq] at hcs
  have hsum_le : ∑ i : Fin q, ‖x.ofLp i‖ ≤ Real.sqrt q * ‖x‖ := by
    refine (sq_le_sq₀ (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)
      (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))).mp ?_
    rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
    linarith
  calc ‖M.toEuclideanLin x‖ ≤ C * ∑ i : Fin q, ‖x.ofLp i‖ := htri
    _ ≤ C * (Real.sqrt q * ‖x‖) := mul_le_mul_of_nonneg_left hsum_le hC
    _ = (Real.sqrt q * C) * ‖x‖ := by ring

/-- **Corollary `\label{cor:physical-rank-ghosts}`** (`main.tex:3882-3912`):
if `q > r = rank(P_I)` normalized physical Ritz vectors `y_i = V z_i / ‖V z_i‖` satisfy
`‖A y_i - θ_i y_i‖ ≤ ρ` with `θ_i` separated by `γ > 0` from `σ(A) \ I`, then
`σ_{r+1}(𝒴) ≤ √q · (ρ / γ)` (0-indexed `𝒴.singularValue r`), so for every `η ≥ √q · (ρ / γ)`,
`numericalRank η 𝒴 ≤ r` and `0 < q - r ≤ ghostMultiplicity η 𝒴`. -/
theorem physical_rank_ghosts {n q : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsSymm) (V : Matrix (Fin n) ι ℝ) (I : Set ℝ)
    (z : Fin q → EuclideanSpace ℝ ι) (hVz_ne : ∀ i : Fin q, V.toEuclideanLin (z i) ≠ 0)
    (theta : Fin q → ℝ) {ρ γ : ℝ} (hρ : 0 ≤ ρ) (hγ : 0 < γ)
    (hrq : (ritzSpectralProjector hA I).rank < q)
    (hRes : ∀ i : Fin q,
      let y := (‖V.toEuclideanLin (z i)‖)⁻¹ • V.toEuclideanLin (z i)
      ‖(A - theta i • 1).toEuclideanLin y‖ ≤ ρ)
    (hSep : ∀ i : Fin q, (spectrum ℝ A \ I).Nonempty →
      γ ≤ Metric.infDist (theta i) (spectrum ℝ A \ I)) :
    let PI := ritzSpectralProjector hA I
    let r := PI.rank
    let y : Fin q → EuclideanSpace ℝ (Fin n) := fun i ↦
      (‖V.toEuclideanLin (z i)‖)⁻¹ • V.toEuclideanLin (z i)
    let Y : Matrix (Fin n) (Fin q) ℝ := Matrix.of fun row i ↦ (y i).ofLp row
    (∀ i : Fin q, ‖y i‖ = 1) ∧
      (∀ i : Fin q, ‖(1 - PI).toEuclideanLin (y i)‖ ≤ ρ / γ) ∧
      Y.singularValue r ≤ Real.sqrt q * (ρ / γ) ∧
      (∀ eta : ℝ, Real.sqrt q * (ρ / γ) ≤ eta →
        numericalRank eta Y ≤ r ∧ q - r ≤ ghostMultiplicity eta Y ∧
          0 < ghostMultiplicity eta Y) := by
  intro PI r y Y
  have hy_norm : ∀ i : Fin q, ‖y i‖ = 1 := fun i ↦ by
    dsimp only [y]
    rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_norm,
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr (hVz_ne i))]
  have hcol_le : ∀ i : Fin q, ‖(1 - PI).toEuclideanLin (y i)‖ ≤ ρ / γ := fun i ↦ by
    have hEigSep : ∀ k : Fin n,
        (Matrix.isHermitian_iff_isSymm.mpr hA).eigenvalues k ∉ I →
        γ ≤ |theta i - (Matrix.isHermitian_iff_isSymm.mpr hA).eigenvalues k| := fun k hk ↦ by
      have hne : (spectrum ℝ A \ I).Nonempty :=
        ⟨(Matrix.isHermitian_iff_isSymm.mpr hA).eigenvalues k,
          (Matrix.isHermitian_iff_isSymm.mpr hA).eigenvalues_mem_spectrum_real k, hk⟩
      exact le_abs_sub_eigenvalues_of_le_infDist hA hne (hSep i hne) k hk
    exact norm_one_sub_ritzSpectralProjector_mulVec_le hA I hγ hEigSep (hRes i)
  let M : Matrix (Fin n) (Fin q) ℝ := (1 - PI) * Y
  have hcol_M : ∀ i : Fin q,
      ‖(WithLp.toLp 2 fun row ↦ M row i : EuclideanSpace ℝ (Fin n))‖ ≤ ρ / γ := fun i ↦ by
    have heq : (WithLp.toLp 2 fun row ↦ M row i : EuclideanSpace ℝ (Fin n)) =
        (1 - PI).toEuclideanLin (y i) := by
      ext row
      change M row i = ((1 - PI) *ᵥ (y i).ofLp) row
      simp only [M, Matrix.mul_apply, Matrix.mulVec, dotProduct, Y, Matrix.of_apply]
    rw [heq]; exact hcol_le i
  have hSV : Y.singularValue r ≤ Real.sqrt q * (ρ / γ) :=
    (singularValue_le_spectralNorm_one_sub_proj_mul PI Y).trans
      (spectralNorm_le_sqrt_cols_mul_colNorm M (div_nonneg hρ hγ.le) hcol_M)
  refine ⟨hy_norm, hcol_le, hSV, fun eta heta ↦ ?_⟩
  have hrk : numericalRank eta Y ≤ r := by
    rw [numericalRank_def]
    have hsub : {j : ℕ | j < min n q ∧ eta < Y.singularValue j} ⊆ (Finset.range r : Set ℕ) := by
      intro j hj
      rw [Finset.mem_coe, Finset.mem_range]
      by_contra hge
      have hle : Y.singularValue j ≤ Y.singularValue r := Y.singularValue_antitone (not_lt.mp hge)
      linarith [hj.2, hSV, heta]
    exact (Set.ncard_le_ncard hsub (Finset.finite_toSet _)).trans_eq
      (by rw [Set.ncard_coe_finset, Finset.card_range])
  have hghost : q - r ≤ ghostMultiplicity eta Y := by
    rw [ghostMultiplicity_def]; exact Nat.sub_le_sub_left hrk q
  exact ⟨hrk, hghost, lt_of_lt_of_le (Nat.sub_pos_of_lt hrq) hghost⟩

/-- Combined bridge connecting Theorem `\label{thm:additional-ritz-values}` and Corollary
`\label{cor:physical-rank-ghosts}` (`main.tex:3884-3912`): when `J = [c - ε_Z, c + ε_Z] ⊆ I`,
the `q = d + t` orthonormal Ritz eigenvectors in `J` yield physical-rank and ghost-multiplicity
bounds whenever their physical residuals are `≤ ρ` and `I` is `γ`-separated from `σ(A) \ I`. -/
theorem additional_ritz_values_physical_rank_ghosts {n d t : ℕ} {ι : Type*} [Fintype ι]
    [DecidableEq ι] {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsSymm)
    {T : Matrix ι ι ℝ} (hT : T.IsSymm) (V : Matrix (Fin n) ι ℝ) {Z : Matrix ι (Fin d) ℝ}
    (hZ : Z.IsOrthonormalCols) (c : ℝ) (ht : 1 ≤ t)
    (ht_rank : t ≤ (ritzOverlapWZ (ritzGram V) Z).rank) (I : Set ℝ) {ρ γ : ℝ} (hρ : 0 ≤ ρ)
    (hγ : 0 < γ) (hrq : (ritzSpectralProjector hA I).rank < d + t)
    (hSep_I : ∀ θ ∈ I, (spectrum ℝ A \ I).Nonempty → γ ≤ Metric.infDist θ (spectrum ℝ A \ I)) :
    ∃ (PW : Matrix (Fin d) (Fin t) ℝ) (QW : Matrix ι (Fin t) ℝ)
      (SigmaW : Matrix (Fin t) (Fin t) ℝ),
      ritzOverlapWZ (ritzGram V) Z * PW = QW * SigmaW ∧
        QW.IsOrthonormalCols ∧ Zᵀ * QW = 0 ∧
      let epsZ := ritzOverlapRadius T (ritzGram V) c Z PW SigmaW
      let J := Set.Icc (c - epsZ) (c + epsZ)
      (J ⊆ I →
        (∀ u : EuclideanSpace ℝ ι, ∀ θ ∈ J, ‖u‖ = 1 → T.toEuclideanLin u = θ • u →
          V.toEuclideanLin u ≠ 0 ∧
            ‖(A - θ • 1).toEuclideanLin ((‖V.toEuclideanLin u‖)⁻¹ • V.toEuclideanLin u)‖ ≤ ρ) →
        ∃ (z : Fin (d + t) → EuclideanSpace ℝ ι) (theta : Fin (d + t) → ℝ),
          Orthonormal ℝ z ∧ (∀ i, theta i ∈ J) ∧ (∀ i, T.toEuclideanLin (z i) = theta i • z i) ∧
          let PI := ritzSpectralProjector hA I
          let r := PI.rank
          let y : Fin (d + t) → EuclideanSpace ℝ (Fin n) := fun i ↦
            (‖V.toEuclideanLin (z i)‖)⁻¹ • V.toEuclideanLin (z i)
          let Y : Matrix (Fin n) (Fin (d + t)) ℝ := Matrix.of fun row i ↦ (y i).ofLp row
          (∀ i, ‖y i‖ = 1) ∧ (∀ i, ‖(1 - PI).toEuclideanLin (y i)‖ ≤ ρ / γ) ∧
            Y.singularValue r ≤ Real.sqrt (d + t) * (ρ / γ) ∧
            (∀ eta : ℝ, Real.sqrt (d + t) * (ρ / γ) ≤ eta →
              numericalRank eta Y ≤ r ∧ (d + t) - r ≤ ghostMultiplicity eta Y ∧
                0 < ghostMultiplicity eta Y)) := by
  classical
  obtain ⟨_, PW, QW, SigmaW, hWZP, _, _, hQW, _, _, _, horth, _, _, _, hcount0, _⟩ :=
    additional_ritz_values hT V hZ c ht ht_rank
  refine ⟨PW, QW, SigmaW, hWZP, hQW, horth, fun hJI hEig ↦ ?_⟩
  let hTHerm : T.IsHermitian := Matrix.isHermitian_iff_isSymm.mpr hT
  let epsZ := ritzOverlapRadius T (ritzGram V) c Z PW SigmaW
  let J := Set.Icc (c - epsZ) (c + epsZ)
  let S : Finset (Fin (Fintype.card ι)) :=
    Finset.univ.filter fun k ↦ hTHerm.eigenvalues₀ k ∈ J
  have hScard : d + t ≤ S.card := by
    change d + t ≤ {k : Fin (Fintype.card ι) | hTHerm.eigenvalues₀ k ∈ J}.ncard at hcount0
    rwa [← Finset.coe_filter_univ, Set.ncard_coe_finset] at hcount0
  obtain ⟨S', hS'sub, hS'card⟩ := Finset.exists_subset_card_eq hScard
  let eS : Fin (d + t) ≃ ↥S' :=
    (Fin.castOrderIso hS'card.symm).toEquiv.trans S'.equivFin.symm
  let e0 : Fin (Fintype.card ι) ≃ ι := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card ι))
  let z : Fin (d + t) → EuclideanSpace ℝ ι := fun i ↦ hTHerm.eigenvectorBasis (e0 (eS i).1)
  let theta : Fin (d + t) → ℝ := fun i ↦ hTHerm.eigenvalues (e0 (eS i).1)
  have hz_orth : Orthonormal ℝ z := by
    refine hTHerm.eigenvectorBasis.orthonormal.comp _ fun i j hij ↦ ?_
    exact eS.injective (Subtype.ext (e0.injective hij))
  have hthetaJ : ∀ i, theta i ∈ J := fun i ↦ by
    have hm : (eS i).1 ∈ S := hS'sub (eS i).2
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hm
    simpa only [theta, e0, Matrix.IsHermitian.eigenvalues_apply_equivOfCardEq hTHerm] using hm
  have hTz : ∀ i, T.toEuclideanLin (z i) = theta i • z i := fun i ↦ by
    ext a; exact congrArg (fun v : ι → ℝ ↦ v a) (hTHerm.mulVec_eigenvectorBasis (e0 (eS i).1))
  have hPhys := physical_rank_ghosts hA V I z
    (fun i ↦ (hEig (z i) (theta i) (hthetaJ i) (hz_orth.1 i) (hTz i)).1) theta hρ hγ hrq
    (fun i ↦ (hEig (z i) (theta i) (hthetaJ i) (hz_orth.1 i) (hTz i)).2)
    (fun i hne ↦ hSep_I (theta i) (hJI (hthetaJ i)) hne)
  exact ⟨z, theta, hz_orth, hthetaJ, hTz, by simpa only [Nat.cast_add] using hPhys⟩

end PhysicalRankGhosts

/-! ### Non-Vacuity Witness (`q = 2 > r = 1` Ritz Ghost) -/

section Witness

private lemma multiset_map_eigenvalues_diag3 {A : Matrix (Fin 3) (Fin 3) ℝ}
    (hA_diag : A = Matrix.diagonal ![A 0 0, A 1 1, A 2 2]) (hAH : A.IsHermitian) :
    Multiset.map hAH.eigenvalues Finset.univ.val = ({A 0 0, A 1 1, A 2 2} : Multiset ℝ) := by
  have hroots := hAH.roots_charpoly_eq_eigenvalues
  have h1 : Multiset.map (RCLike.ofReal ∘ hAH.eigenvalues) Finset.univ.val =
      Multiset.map hAH.eigenvalues Finset.univ.val :=
    Multiset.map_congr rfl fun k _ ↦ by simp
  rw [h1] at hroots
  have hcp : A.charpoly =
      (Polynomial.X - Polynomial.C (A 0 0)) * (Polynomial.X - Polynomial.C (A 1 1)) *
        (Polynomial.X - Polynomial.C (A 2 2)) := by
    conv_lhs => rw [hA_diag, Matrix.charpoly_diagonal]
    rw [Fin.prod_univ_three,
      show ![A 0 0, A 1 1, A 2 2] 0 = A 0 0 from rfl,
      show ![A 0 0, A 1 1, A 2 2] 1 = A 1 1 from rfl,
      show ![A 0 0, A 1 1, A 2 2] 2 = A 2 2 from rfl]
  have hcp_roots : A.charpoly.roots = ({A 0 0, A 1 1, A 2 2} : Multiset ℝ) := by
    rw [hcp, Polynomial.roots_mul, Polynomial.roots_mul, Polynomial.roots_X_sub_C,
      Polynomial.roots_X_sub_C, Polynomial.roots_X_sub_C]
    · simp
    · exact mul_ne_zero (Polynomial.X_sub_C_ne_zero _) (Polynomial.X_sub_C_ne_zero _)
    · exact mul_ne_zero (mul_ne_zero (Polynomial.X_sub_C_ne_zero _)
        (Polynomial.X_sub_C_ne_zero _)) (Polynomial.X_sub_C_ne_zero _)
  exact hroots.symm.trans hcp_roots

/-- Concrete non-vacuity witness instantiating `accumulated_ritz_overlap` and
`ritzAccumulatedWZ_singularValue_mono` for `n = 3`, `j = 2`, `ℓ = 3`, where `σ₀(W_{Z,ℓ})` jumps
strictly from `0` at `ℓ = 2` to `≥ 12/13` at `ℓ = 3`. -/
theorem ritz_accumulated_overlap_witness :
    let Vseq : ∀ _h : ℕ, Matrix (Fin 3) (Fin 1) ℝ := fun h ↦
      if h = 0 then !![1; 0; 0] else if h = 1 then !![0; 0; 1] else
      if h = 2 then !![12 / 13; 5 / 13; 0] else 0
    let Z2 : Matrix (BlockIdx fun _h : Fin 2 ↦ (1 : ℕ)) (Fin 1) ℝ :=
      Matrix.of fun p _ ↦ if p.1.1 = 0 then 1 else 0
    ∃ _hZ2 : Z2.IsOrthonormalCols,
      let X0 := ritzPrefixBasis Vseq 2 * Z2
      let WZ2 := ritzOverlapWZ (ritzGram (ritzPrefixBasis Vseq 2)) Z2
      (ritzAccumulatedWZ Vseq 2 3 Z2)ᵀ * ritzAccumulatedWZ Vseq 2 3 Z2 =
        WZ2ᵀ * WZ2 + ∑ h ∈ Finset.Ico 2 3, X0ᵀ * Vseq h * (Vseq h)ᵀ * X0 ∧
      (ritzAccumulatedWZ Vseq 2 2 Z2).singularValue 0 ≤
        (ritzAccumulatedWZ Vseq 2 3 Z2).singularValue 0 ∧
      (ritzAccumulatedWZ Vseq 2 2 Z2).singularValue 0 = 0 ∧
      (12 / 13 : ℝ) ≤ (ritzAccumulatedWZ Vseq 2 3 Z2).singularValue 0 := by
  intro Vseq Z2
  have hZ2 : Z2.IsOrthonormalCols := Matrix.isOrthonormalCols_iff.mpr <| by
    ext i j; fin_cases i; fin_cases j
    simp [Z2, Matrix.mul_apply, Fintype.sum_sigma]
  have hacc := accumulated_ritz_overlap Vseq (j := 2) (ℓ := 3) (by decide) hZ2
  have hmono := ritzAccumulatedWZ_singularValue_mono Vseq (j := 2) (ℓ₁ := 2) (ℓ₂ := 3)
    le_rfl (by decide) hZ2 0
  have hWZ2_zero : ritzAccumulatedWZ Vseq 2 2 Z2 = 0 := by
    rw [ritzAccumulatedWZ_def, ritzZeroPadZ_self, ritzOverlapWZ_eq_sub, ritzOverlapKZ_def,
      ritzAccumulatedGram_def, ritzGram_def]
    ext ⟨⟨h, hh⟩, x⟩ c
    fin_cases x; fin_cases c
    simp only [Matrix.sub_apply, Matrix.mul_apply, Matrix.transpose_apply, Fintype.sum_sigma,
      ritzPrefixBasis_def, blockHorizConcat_apply, Fin.sum_univ_two, Fin.sum_univ_three,
      Fin.sum_univ_one, Matrix.zero_apply]
    rcases (by omega : h = 0 ∨ h = 1) with rfl | rfl <;>
      norm_num [Vseq, Z2]
  have hSV2_zero : (ritzAccumulatedWZ Vseq 2 2 Z2).singularValue 0 = 0 := by
    rw [hWZ2_zero, Matrix.singularValue_zero_eq_spectralNorm, Matrix.spectralNorm_zero]
  have he0_norm : ‖(EuclideanSpace.single (0 : Fin 1) (1 : ℝ))‖ = 1 := by
    rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, EuclideanSpace.norm_sq_eq]
    simp
  have hWZ3_val : ∀ p, (ritzAccumulatedWZ Vseq 2 3 Z2) p 0 =
      if p.1.1 = 2 then (12 / 13 : ℝ) else 0 := fun ⟨⟨h, hh⟩, x⟩ ↦ by
    rw [ritzAccumulatedWZ_def, ritzOverlapWZ_eq_sub, ritzOverlapKZ_def, ritzAccumulatedGram_def,
      ritzGram_def]
    fin_cases x
    simp only [Matrix.sub_apply, Matrix.mul_apply, Matrix.transpose_apply, Fintype.sum_sigma,
      ritzZeroPadZ_def, Matrix.of_apply, ritzPrefixBasis_def, blockHorizConcat_apply,
      Fin.sum_univ_three, Fin.sum_univ_one]
    rcases (by omega : h = 0 ∨ h = 1 ∨ h = 2) with rfl | rfl | rfl <;>
      norm_num [Vseq, Z2]
  have hSV3_ge : (12 / 13 : ℝ) ≤ (ritzAccumulatedWZ Vseq 2 3 Z2).singularValue 0 := by
    have hnorm : ‖(ritzAccumulatedWZ Vseq 2 3 Z2).toEuclideanLin
        (EuclideanSpace.single 0 1)‖ = 12 / 13 := by
      rw [← sq_eq_sq₀ (norm_nonneg _) (by norm_num), EuclideanSpace.norm_sq_eq, Fintype.sum_sigma]
      have hcol : ∀ p, ((ritzAccumulatedWZ Vseq 2 3 Z2).toEuclideanLin
          (EuclideanSpace.single (0 : Fin 1) (1 : ℝ))).ofLp p =
          (ritzAccumulatedWZ Vseq 2 3 Z2) p 0 := fun p ↦ by
        simp [Matrix.mulVec, dotProduct]
      simp_rw [hcol, hWZ3_val, Fin.sum_univ_three, Fin.sum_univ_one]
      norm_num
    have hle := Matrix.norm_toEuclideanLin_le_spectralNorm (ritzAccumulatedWZ Vseq 2 3 Z2)
      (EuclideanSpace.single 0 1)
    rw [hnorm, he0_norm, mul_one, ← Matrix.singularValue_zero_eq_spectralNorm] at hle
    exact hle
  exact ⟨hZ2, hacc, hmono, hSV2_zero, hSV3_ge⟩

/-- Concrete non-vacuity witness instantiating `additional_ritz_values` and `physical_rank_ghosts`
with `n = 3`, `d = 1`, `t = 1`, `q = 2 > r = 1`, `numericalRank (3/4) 𝒴 = 1`, and
`ghostMultiplicity (3/4) 𝒴 = 1`. -/
theorem ritz_ghosts_witness :
    let A : Matrix (Fin 3) (Fin 3) ℝ := Matrix.diagonal ![1, 2, 5]
    let I : Set ℝ := Set.Icc 0 (3 / 2)
    let T : Matrix (Fin 3) (Fin 3) ℝ := Matrix.diagonal ![1, 5, 9 / 8]
    let c : ℝ := 1
    let Z : Matrix (Fin 3) (Fin 1) ℝ := !![1; 0; 0]
    let V : Matrix (Fin 3) (Fin 3) ℝ := !![1, 0, 12 / 13; 0, 0, 5 / 13; 0, 1, 0]
    let z : Fin 2 → EuclideanSpace ℝ (Fin 3) :=
      ![EuclideanSpace.single 0 1, EuclideanSpace.single 2 1]
    let theta : Fin 2 → ℝ := ![1, 9 / 8]
    let y : Fin 2 → EuclideanSpace ℝ (Fin 3) := fun i ↦
      (‖V.toEuclideanLin (z i)‖)⁻¹ • V.toEuclideanLin (z i)
    let Y : Matrix (Fin 3) (Fin 2) ℝ := Matrix.of fun row i ↦ (y i).ofLp row
    ∃ (hA : A.IsSymm) (hT : T.IsSymm), Z.IsOrthonormalCols ∧
      let PI := ritzSpectralProjector hA I
      PI.rank = 1 ∧ 1 ≤ (ritzOverlapWZ (ritzGram V) Z).rank ∧
        (∃ (PW : Matrix (Fin 1) (Fin 1) ℝ) (QW : Matrix (Fin 3) (Fin 1) ℝ)
            (SigmaW : Matrix (Fin 1) (Fin 1) ℝ),
          ritzOverlapWZ (ritzGram V) Z * PW = QW * SigmaW ∧ Zᵀ * QW = 0 ∧
          let epsZ := ritzOverlapRadius T (ritzGram V) c Z PW SigmaW
          Set.Icc (c - epsZ) (c + epsZ) ⊆ I ∧
            2 ≤ {j : Fin 3 | (Matrix.isHermitian_iff_isSymm.mpr hT).eigenvalues j ∈
              Set.Icc (c - epsZ) (c + epsZ)}.ncard) ∧
        (∀ i : Fin 2, T.toEuclideanLin (z i) = theta i • z i ∧
          ‖(A - theta i • 1).toEuclideanLin (y i)‖ ≤ 37 / 104) ∧
        Y.singularValue 1 ≤ Real.sqrt 2 * ((37 / 104) / (7 / 8)) ∧
        numericalRank (3 / 4) Y = 1 ∧ ghostMultiplicity (3 / 4) Y = 1 := by
  classical
  intro A I T c Z V z theta y Y
  have hA : A.IsSymm := by simp [A, Matrix.IsSymm]
  have hT : T.IsSymm := by simp [T, Matrix.IsSymm]
  have hZ : Z.IsOrthonormalCols := Matrix.isOrthonormalCols_iff.mpr <| by
    ext i j; fin_cases i; fin_cases j; simp [Z, Matrix.mul_apply, Fin.sum_univ_three]
  let hAH : A.IsHermitian := Matrix.isHermitian_iff_isSymm.mpr hA
  have hA_diag : A = Matrix.diagonal ![A 0 0, A 1 1, A 2 2] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [A]
  have hms : Multiset.map hAH.eigenvalues Finset.univ.val = ({1, 2, 5} : Multiset ℝ) := by
    simpa [A] using multiset_map_eigenvalues_diag3 hA_diag hAH
  have hPI_rank : (ritzSpectralProjector hA I).rank = 1 := by
    rw [ritzSpectralProjector_rank hA I, ← Finset.coe_filter_univ, Set.ncard_coe_finset,
      Finset.card_filter]
    have hsum : (∑ k : Fin 3, if hAH.eigenvalues k ∈ I then 1 else 0) =
        (Multiset.map (fun x : ℝ ↦ if x ∈ I then (1 : ℕ) else 0)
          (Multiset.map hAH.eigenvalues Finset.univ.val)).sum := by
      rw [Multiset.map_map]; rfl
    rw [hsum, hms]
    have h1 : (1 : ℝ) ∈ I := ⟨by norm_num, by norm_num⟩
    have h2 : (2 : ℝ) ∉ I := fun h ↦ by linarith [h.2]
    have h5 : (5 : ℝ) ∉ I := fun h ↦ by linarith [h.2]
    simp [h1, h2, h5]
  have hspec_A : spectrum ℝ A = ({1, 2, 5} : Set ℝ) := by
    rw [hAH.spectrum_real_eq_range_eigenvalues]
    ext x
    have hmem : x ∈ Set.range hAH.eigenvalues ↔
        x ∈ Multiset.map hAH.eigenvalues Finset.univ.val := by
      rw [Set.mem_range]
      constructor
      · rintro ⟨k, rfl⟩; exact Multiset.mem_map_of_mem _ (Finset.mem_univ k)
      · intro hx; obtain ⟨k, _, hk⟩ := Multiset.mem_map.mp hx; exact ⟨k, hk⟩
    rw [hmem, hms]; simp
  have hWZ_eq : ritzOverlapWZ (ritzGram V) Z = !![0; 0; 12 / 13] := by
    rw [ritzOverlapWZ_eq_sub, ritzOverlapKZ_def, ritzGram_def]
    ext i j; fin_cases i <;> fin_cases j
    · simp only [Matrix.sub_apply, Matrix.mul_apply, Matrix.transpose_apply,
        Fin.sum_univ_three, Fin.sum_univ_one]
      norm_num [V, Z]
    · simp only [Matrix.sub_apply, Matrix.mul_apply, Matrix.transpose_apply,
        Fin.sum_univ_three, Fin.sum_univ_one]
      norm_num [V, Z]
    · simp only [Matrix.sub_apply, Matrix.mul_apply, Matrix.transpose_apply,
        Fin.sum_univ_three, Fin.sum_univ_one]
      norm_num [V, Z]
  let PW : Matrix (Fin 1) (Fin 1) ℝ := 1
  let QW : Matrix (Fin 3) (Fin 1) ℝ := !![0; 0; 1]
  let SigmaW : Matrix (Fin 1) (Fin 1) ℝ := Matrix.diagonal ![12 / 13]
  have hWZP : ritzOverlapWZ (ritzGram V) Z * PW = QW * SigmaW := by
    rw [hWZ_eq]; ext i j; fin_cases i <;> fin_cases j <;> norm_num [PW, QW, SigmaW]
  have hQW_orth : QW.IsOrthonormalCols := Matrix.isOrthonormalCols_iff.mpr <| by
    ext i j; fin_cases i; fin_cases j; simp [QW, Matrix.mul_apply, Fin.sum_univ_three]
  have hS_diag : SigmaW.IsDiag := Matrix.isDiag_diagonal _
  have hS_pos : ∀ i : Fin 1, 0 < SigmaW i i := fun i ↦ by fin_cases i; norm_num [SigmaW]
  have hSdet : IsUnit SigmaW.det := isUnit_iff_ne_zero.mpr (by
    rw [Matrix.det_diagonal, Fin.prod_univ_one]; norm_num [SigmaW])
  have hWZ_rank : 1 ≤ (ritzOverlapWZ (ritzGram V) Z).rank := by
    have h1 : QW.rank ≤ (ritzOverlapWZ (ritzGram V) Z).rank := by
      rw [← Matrix.rank_mul_eq_left_of_isUnit_det SigmaW QW hSdet, ← hWZP]
      exact Matrix.rank_mul_le_left _ _
    simpa [hQW_orth.rank_eq_card] using h1
  have hZQW : Zᵀ * QW = 0 := transpose_mul_QW_eq_zero (ritzGram V) hZ hWZP hS_diag hS_pos
  obtain ⟨hcount_ι, _⟩ := additional_ritz_values_interval hT (ritzGram V) hZ c (by decide)
    hWZP hQW_orth hS_diag hS_pos
  have heps_le : ritzOverlapRadius T (ritzGram V) c Z PW SigmaW ≤ 1 / 8 := by
    rw [ritzOverlapRadius_eq_spectralNorm_fromCols T (ritzGram V) c Z hWZP hS_diag hS_pos]
    refine (Matrix.spectralNorm_le_iff (by norm_num)).mpr fun x ↦ ?_
    refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp ?_
    rw [mul_pow, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
    have hmul : ∀ row, (((T - c • 1) * Matrix.fromCols Z QW) *ᵥ x.ofLp) row =
        if row = 2 then (1 / 8 : ℝ) * x.ofLp (Sum.inr 0) else 0 := fun row ↦ by
      fin_cases row <;>
        (simp only [T, c, Z, QW, Matrix.mulVec, dotProduct, Matrix.mul_apply, Matrix.sub_apply,
          Matrix.smul_apply, Matrix.one_apply, Matrix.diagonal_apply, Matrix.fromCols_apply_inl,
          Matrix.fromCols_apply_inr, Fin.sum_univ_three, Fintype.sum_sum_type, Fin.sum_univ_one,
          Fin.isValue, smul_eq_mul, ↓reduceIte, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
          Fin.reduceEq, Matrix.vecHead, Matrix.vecTail, Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.cons_val_two, Matrix.of_apply]; norm_num)
    change ∑ row : Fin 3, ‖(((T - c • 1) * Matrix.fromCols Z QW) *ᵥ x.ofLp) row‖ ^ 2 ≤ _
    simp_rw [hmul, Fin.sum_univ_three, Fintype.sum_sum_type, Fin.sum_univ_one, Real.norm_eq_abs,
      sq_abs]
    norm_num
    nlinarith [sq_nonneg (x.ofLp (Sum.inl 0)), sq_nonneg (x.ofLp (Sum.inr 0))]
  have hJ_sub : Set.Icc (c - ritzOverlapRadius T (ritzGram V) c Z PW SigmaW)
      (c + ritzOverlapRadius T (ritzGram V) c Z PW SigmaW) ⊆ I := fun x hx ↦
    ⟨by linarith [hx.1, heps_le], by linarith [hx.2, heps_le]⟩
  have hTz : ∀ i : Fin 2, T.toEuclideanLin (z i) = theta i • z i := fun i ↦ by
    fin_cases i <;>
      (ext r; fin_cases r <;> simp [T, z, theta, Matrix.mulVec, dotProduct, Fin.sum_univ_three])
  have hVz0 : V.toEuclideanLin (z 0) = WithLp.toLp 2 ![1, 0, 0] := by
    ext i; fin_cases i <;> simp [z, V, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  have hVz1 : V.toEuclideanLin (z 1) = WithLp.toLp 2 ![12 / 13, 5 / 13, 0] := by
    ext i; fin_cases i <;> simp [z, V, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  have hVz0_norm : ‖V.toEuclideanLin (z 0)‖ = 1 := by
    rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, EuclideanSpace.norm_sq_eq, hVz0]
    simp [Fin.sum_univ_three]
  have hVz1_norm : ‖V.toEuclideanLin (z 1)‖ = 1 := by
    rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, EuclideanSpace.norm_sq_eq, hVz1]
    simp [Fin.sum_univ_three]; norm_num
  have hVz_ne : ∀ i : Fin 2, V.toEuclideanLin (z i) ≠ 0 := fun i ↦ by
    fin_cases i <;> dsimp <;> intro h0
    · exact absurd (congrArg norm h0) (by rw [hVz0_norm, norm_zero]; norm_num)
    · exact absurd (congrArg norm h0) (by rw [hVz1_norm, norm_zero]; norm_num)
  have hy0 : y 0 = WithLp.toLp 2 ![1, 0, 0] := by
    dsimp only [y]; rw [hVz0_norm, inv_one, one_smul, hVz0]
  have hy1 : y 1 = WithLp.toLp 2 ![12 / 13, 5 / 13, 0] := by
    dsimp only [y]; rw [hVz1_norm, inv_one, one_smul, hVz1]
  have hRes : ∀ i : Fin 2,
      ‖(A - theta i • 1).toEuclideanLin (y i)‖ ≤ 37 / 104 := fun i ↦ by
    fin_cases i <;> dsimp
    · have hres0 : (A - theta 0 • 1).toEuclideanLin (y 0) = 0 := by
        ext r; fin_cases r <;> simp [A, theta, hy0, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
      rw [hres0, norm_zero]; norm_num
    · have hres1 : (A - theta 1 • 1).toEuclideanLin (y 1) =
          WithLp.toLp 2 ![-3 / 26, 35 / 104, 0] := by
        ext r; fin_cases r <;>
          simp [A, theta, hy1, Matrix.mulVec, dotProduct, Fin.sum_univ_three] <;> norm_num
      rw [hres1, ← sq_le_sq₀ (norm_nonneg _) (by norm_num), EuclideanSpace.norm_sq_eq,
        Fin.sum_univ_three]
      norm_num
  have hSep : ∀ i : Fin 2, (spectrum ℝ A \ I).Nonempty →
      7 / 8 ≤ Metric.infDist (theta i) (spectrum ℝ A \ I) := fun i _ ↦ by
    refine (Metric.le_infDist ⟨2, by rw [hspec_A]; simp [I]; norm_num⟩).mpr fun μ hμ ↦ ?_
    rw [hspec_A] at hμ
    have hμ25 : μ = 2 ∨ μ = 5 := by
      rcases hμ with ⟨rfl | rfl | rfl, hnot⟩
      · exact False.elim (hnot ⟨by norm_num, by norm_num⟩)
      · exact Or.inl rfl
      · exact Or.inr rfl
    rw [Real.dist_eq]
    fin_cases i <;> rcases hμ25 with rfl | rfl <;> norm_num [theta, abs_of_neg]
  obtain ⟨_, _, hSV, hEta⟩ := physical_rank_ghosts hA V I z hVz_ne theta
    (by norm_num : (0 : ℝ) ≤ 37 / 104) (by norm_num : (0 : ℝ) < 7 / 8)
    (by rw [hPI_rank]; decide) hRes hSep
  have heta_le : Real.sqrt 2 * ((37 / 104) / (7 / 8)) ≤ 3 / 4 := by
    refine (sq_le_sq₀ (by positivity) (by norm_num)).mp ?_
    rw [mul_pow, Real.sq_sqrt (by norm_num)]
    norm_num
  obtain ⟨hrk_le, _, _⟩ := hEta (3 / 4) heta_le
  rw [hPI_rank] at hrk_le
  have hSV0_ge : 1 ≤ Y.singularValue 0 := by
    have hx : ‖Y.toEuclideanLin (EuclideanSpace.single 0 1)‖ = 1 := by
      rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
      have hcol0 : ∀ row, (Y.toEuclideanLin (EuclideanSpace.single 0 1)).ofLp row =
          (y 0).ofLp row := fun row ↦ by
        simp [Y, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
      simp_rw [hcol0, hy0]; norm_num
    have hs0 : ‖(EuclideanSpace.single (0 : Fin 2) (1 : ℝ))‖ = 1 := by
      rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      simp
    have hle := Matrix.norm_toEuclideanLin_le_spectralNorm Y (EuclideanSpace.single 0 1)
    rw [hx, hs0, mul_one, ← Matrix.singularValue_zero_eq_spectralNorm] at hle
    exact hle
  have hrk_ge : 1 ≤ numericalRank (3 / 4) Y := by
    rw [numericalRank_def]
    have h0 : 0 ∈ {j : ℕ | j < min 3 2 ∧ (3 / 4 : ℝ) < Y.singularValue j} :=
      ⟨by decide, by linarith⟩
    have hfin : {j : ℕ | j < min 3 2 ∧ (3 / 4 : ℝ) < Y.singularValue j}.Finite :=
      (Set.finite_lt_nat (min 3 2)).subset fun j hj ↦ hj.1
    exact Nat.succ_le_of_lt ((Set.ncard_pos hfin).mpr ⟨0, h0⟩)
  have hrk_eq : numericalRank (3 / 4) Y = 1 := le_antisymm hrk_le hrk_ge
  have hSV_Y : Y.singularValue 1 ≤ Real.sqrt 2 * ((37 / 104) / (7 / 8)) := by
    change (Matrix.of fun row i ↦ (y i).ofLp row).singularValue
      (ritzSpectralProjector hA I).rank ≤ _ at hSV
    rwa [hPI_rank] at hSV
  exact ⟨hA, hT, hZ, hPI_rank, hWZ_rank, ⟨PW, QW, SigmaW, hWZP, hZQW, hJ_sub, hcount_ι⟩,
    fun i ↦ ⟨hTz i, hRes i⟩, hSV_Y, hrk_eq, by simp [ghostMultiplicity_def, hrk_eq]⟩

end Witness

end Papers.arxiv_2609_08066
