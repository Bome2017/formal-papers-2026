module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Aida Abiad and Nichola Castriota, "Spectral and Additive Combinatorial Methods for Cycles and
Absorbing Sets in Lifted-Product Quantum LDPC Codes", arXiv:2607.13666 (v1),
https://arxiv.org/abs/2607.13666. Original paper copyright (c) 2026 the authors, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
Papers/arxiv_2607_13666/README.md. -/

public import PaperLib.Analysis.Matrix.SingularSubspacePerturbation
public import Papers.arxiv_2607_13666.SpectralTrace
public import Papers.arxiv_2607_13666.Substructures

import PaperLib.FieldTheory.Minpoly.Charpoly
import TauCeti.Analysis.InnerProductSpace.SingularValues

/-!
# Spectral Lower Bound on the QC-GHP Stopping Distance

This module formalizes §5 of
`main.tex` (`arXiv:2607.13666v1`), proved under standard Lean
axioms. It establishes Haemers' bipartite expander mixing lemma for `(γ, k)`-regular parity-check
matrices, the DFT second-singular-value formula from the disjoint-union
spectrum decomposition of `H_X H_Xᵀ`, the spectral stopping-set quadratic bound and its root
dichotomy, and the
applicability-regime analysis, including both the structural `r₁ ≥ 2` /
`[[882, 24, d]]` vacuity obstruction and a tight non-vacuous generalized-bicycle QC-GHP instance
where `σ₂(H_X)² < γ / 2` forces `stoppingDistance = 2`.

## Main declarations

- **Bipartite expander mixing (§5)**: `edgeCountBetween`, `singularValue_zero_toRealMatrix`,
  `spectralNorm_centered_toRealMatrix`, `bipartite_expander_mixing_lemma`,
  `bipartite_expander_mixing_lemma_edges`.
- **DFT singular-value identity (§5)**: `secondEigenvalueOrZero`, `maxNonzeroFourierEigenvalue`,
  `qcGhp_gram_eigenvalues_multiset_eq`, `qcGhpFourierGram_zero_max_eigenvalue`,
  `qcGhp_singularValue_one_sq`, `qcGhp_singularValue_one_sq_of_two_le`, `gb_singularValue_one_sq`.
- **Stopping-set spectral bound (§5)**: `stoppingSpectralConst`, `stoppingLowerRoot`,
  `stoppingUpperRoot`, `stoppingSet_spectral_bound`, `qcGhp_stoppingSet_spectral_bound`,
  `stoppingDiscriminant_pos_iff`, `stopping_quadratic_uninformative_of_ge`,
  `stopping_quadratic_le_iff`, `stoppingSet_card_dichotomy`, `qcGhp_stoppingSet_card_dichotomy`,
  `stoppingUpperRoot_le_stoppingDistance`, `qcGhp_stoppingUpperRoot_le_stoppingDistance`.
- **Regime analysis & witnesses (§5)**: `qcGhp_singularValue_one_sq_ge_sq_of_two_le`,
  `qcGhp_not_stopping_regime_of_two_le`, `ghp882_singularValue_one_sq_ge_nine`,
  `ghp882_not_stopping_regime`, `gbRegimeWitnessSet`, `qcGhpRegimeWitnessH1`,
  `qcGhpRegimeWitnessB`, `qcGhpRegimeWitness_singularValue_one_sq`,
  `qcGhpRegimeWitness_stoppingUpperRoot_le_stoppingDistance`,
  `qcGhpRegimeWitness_stoppingDistance_eq_two`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2607.13666v1`):
- §5: `bipartite_expander_mixing_lemma`,
  `bipartite_expander_mixing_lemma_edges`, `qcGhp_singularValue_one_sq`,
  `qcGhp_singularValue_one_sq_of_two_le`, `stoppingSet_spectral_bound`,
  `qcGhp_stoppingSet_spectral_bound`, `stoppingDiscriminant_pos_iff`,
  `stopping_quadratic_uninformative_of_ge`, `stoppingSet_card_dichotomy`,
  `qcGhp_stoppingSet_card_dichotomy`, `stoppingUpperRoot_le_stoppingDistance`,
  `qcGhp_stoppingUpperRoot_le_stoppingDistance`.
- §5: `qcGhp_singularValue_one_sq_ge_sq_of_two_le`,
  `qcGhp_not_stopping_regime_of_two_le`, `ghp882_singularValue_one_sq_ge_nine`,
  `ghp882_not_stopping_regime`, `qcGhpRegimeWitness_singularValue_one_sq`,
  `qcGhpRegimeWitness_stoppingUpperRoot_le_stoppingDistance`,
  `qcGhpRegimeWitness_stoppingDistance_eq_two`.

## Formalization Notes

None in this module.
-/

public section

namespace Papers.arxiv_2607_13666

open Finset SimpleGraph
open scoped Matrix InnerProductSpace ComplexOrder

/-! ### 1. Bipartite Edge Counts and Haemers' Expander Mixing Lemma -/

section ExpanderMixing

variable {W V : Type*}

/-- Number of edges `|E(S, T)|` in `tannerGraph H` between `S ⊆ V` and `T ⊆ W`. -/
def edgeCountBetween (H : Matrix W V (ZMod 2)) (S : Finset V) (T : Finset W) : ℕ :=
  ((S ×ˢ T).filter fun vc ↦ H vc.2 vc.1 = 1).card

theorem edgeCountBetween_def (H : Matrix W V (ZMod 2)) (S : Finset V) (T : Finset W) :
    edgeCountBetween H S T = ((S ×ˢ T).filter fun vc ↦ H vc.2 vc.1 = 1).card := by rfl

@[simp, grind =] theorem edgeCountBetween_empty_left (H : Matrix W V (ZMod 2)) (T : Finset W) :
    edgeCountBetween H ∅ T = 0 := by simp [edgeCountBetween_def]

@[simp, grind =] theorem edgeCountBetween_empty_right (H : Matrix W V (ZMod 2)) (S : Finset V) :
    edgeCountBetween H S ∅ = 0 := by simp [edgeCountBetween_def]

/-- `edgeCountBetween H S T` equals the sum of induced check degrees `checkInducedDeg` over `T`. -/
theorem edgeCountBetween_eq_sum_checkInducedDeg (H : Matrix W V (ZMod 2)) (S : Finset V)
    (T : Finset W) :
    edgeCountBetween H S T = ∑ c ∈ T, checkInducedDeg (tannerGraph H) S c := by
  rw [edgeCountBetween_def, Finset.card_filter, Finset.sum_product_right]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  rw [checkInducedDeg_def, Finset.card_filter]; simp

/-- Over `ℝ`, `edgeCountBetween H S T` equals `∑ c ∈ T, ∑ v ∈ S, toRealMatrix H c v`. -/
theorem edgeCountBetween_eq_sum_toRealMatrix (H : Matrix W V (ZMod 2)) (S : Finset V)
    (T : Finset W) :
    (edgeCountBetween H S T : ℝ) = ∑ c ∈ T, ∑ v ∈ S, toRealMatrix H c v := by
  rw [edgeCountBetween_def, Finset.card_filter, Nat.cast_sum, Finset.sum_product_right]
  refine Finset.sum_congr rfl fun c _ ↦ Finset.sum_congr rfl fun v _ ↦ ?_
  by_cases h : H c v = 1 <;> simp [h, toRealMatrix_apply, zmodTwoToReal_def]

/-- Zero edges connect `S` to the complement `Finset.univ \ checkNeighborhood (tannerGraph H) S`. -/
theorem edgeCountBetween_compl_checkNeighborhood_eq_zero [Fintype W] [DecidableEq W]
    (H : Matrix W V (ZMod 2)) (S : Finset V) :
    edgeCountBetween H S (Finset.univ \ checkNeighborhood (tannerGraph H) S) = 0 := by
  rw [edgeCountBetween_eq_sum_checkInducedDeg]
  refine Finset.sum_eq_zero fun c hc ↦ ?_
  rw [Finset.mem_sdiff, mem_checkNeighborhood_iff_pos, not_lt, Nat.le_zero] at hc
  exact hc.2

private lemma toEuclideanLin_coord_aux {𝕜 m n : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]
    (A : Matrix m n 𝕜) (x : EuclideanSpace 𝕜 n) (i : m) :
    (A.toEuclideanLin x).ofLp i = (A *ᵥ x.ofLp) i := rfl

private lemma mul_toEuclideanLin_aux {l m n : Type*} [Fintype m] [DecidableEq m] [Fintype n]
    [DecidableEq n] (A : Matrix l m ℝ) (B : Matrix m n ℝ) (x : EuclideanSpace ℝ n) :
    (A * B).toEuclideanLin x = A.toEuclideanLin (B.toEuclideanLin x) := by
  ext i; exact (congrFun (Matrix.mulVec_mulVec x.ofLp A B) i).symm

private lemma inner_toEuclideanLin_transpose_aux {m n : Type*} [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] (A : Matrix m n ℝ)
    (x : EuclideanSpace ℝ n) (y : EuclideanSpace ℝ m) :
    ⟪A.toEuclideanLin x, y⟫_ℝ = ⟪x, Aᵀ.toEuclideanLin y⟫_ℝ := by
  have hconj : Aᵀ = Aᴴ := by ext i j; simp [Matrix.conjTranspose_apply]
  rw [hconj, Matrix.toEuclideanLin_conjTranspose_eq_adjoint, LinearMap.adjoint_inner_right]

private lemma zmodTwo_ne_zero_iff_one (x : ZMod 2) : x ≠ 0 ↔ x = 1 := by
  rcases (by fin_cases x <;> [exact Or.inl rfl; exact Or.inr rfl] : x = 0 ∨ x = 1) with
    rfl | rfl <;> decide

private lemma colWeight_of_reg [Fintype W] [Fintype V] {H : Matrix W V (ZMod 2)} {γ k : ℕ}
    (hreg : IsRegularParityCheck H γ k) (v : V) : colWeight H v = γ :=
  ((isRegularParityCheck_iff H γ k).mp hreg).1 v

private lemma rowWeight_of_reg [Fintype W] [Fintype V] {H : Matrix W V (ZMod 2)} {γ k : ℕ}
    (hreg : IsRegularParityCheck H γ k) (c : W) : rowWeight H c = k :=
  ((isRegularParityCheck_iff H γ k).mp hreg).2 c

private lemma sum_toRealMatrix_row [Fintype V] {H : Matrix W V (ZMod 2)} {c : W} {k : ℕ}
    (hrow : rowWeight H c = k) : ∑ v : V, toRealMatrix H c v = (k : ℝ) := by
  have h1 : (k : ℝ) = ((Finset.univ.filter fun v : V ↦ H c v = 1).card : ℝ) := by
    rw [← hrow, rowWeight_def]; congr 2; ext v; simp [zmodTwo_ne_zero_iff_one]
  rw [h1, Finset.card_filter, Nat.cast_sum]
  exact Finset.sum_congr rfl fun v _ ↦ by
    by_cases hv : H c v = 1 <;> simp [hv, toRealMatrix_apply, zmodTwoToReal_def]

private lemma sum_toRealMatrix_col [Fintype W] {H : Matrix W V (ZMod 2)} {v : V} {γ : ℕ}
    (hcol : colWeight H v = γ) : ∑ c : W, toRealMatrix H c v = (γ : ℝ) := by
  have h1 : (γ : ℝ) = ((Finset.univ.filter fun c : W ↦ H c v = 1).card : ℝ) := by
    rw [← hcol, colWeight_def]; congr 2; ext c; simp [zmodTwo_ne_zero_iff_one]
  rw [h1, Finset.card_filter, Nat.cast_sum]
  exact Finset.sum_congr rfl fun c _ ↦ by
    by_cases hc : H c v = 1 <;> simp [hc, toRealMatrix_apply, zmodTwoToReal_def]

private lemma norm_sq_transpose_toRealMatrix_le [Fintype W] [Fintype V] [DecidableEq W]
    {H : Matrix W V (ZMod 2)} {γ k : ℕ} (hreg : IsRegularParityCheck H γ k)
    (y : EuclideanSpace ℝ W) :
    ‖(toRealMatrix H)ᵀ.toEuclideanLin y‖ ^ 2 ≤ ((γ : ℝ) * (k : ℝ)) * ‖y‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
  have hstep : ∀ v : V, ‖((toRealMatrix H)ᵀ.toEuclideanLin y) v‖ ^ 2 ≤
      (γ : ℝ) * ∑ c : W, toRealMatrix H c v * ‖y c‖ ^ 2 := fun v ↦ by
    have hcoord : ((toRealMatrix H)ᵀ.toEuclideanLin y) v =
        ∑ c : W, toRealMatrix H c v * (toRealMatrix H c v * y c) := by
      rw [toEuclideanLin_coord_aux, Matrix.mulVec, dotProduct]
      refine Finset.sum_congr rfl fun c _ ↦ ?_
      simp only [Matrix.transpose_apply, toRealMatrix_apply]
      linarith [congrArg (· * y c) (zmodTwoToReal_sq (H c v))]
    rw [Real.norm_eq_abs, sq_abs, hcoord]
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
      (fun c : W ↦ toRealMatrix H c v) (fun c : W ↦ toRealMatrix H c v * y c)
    have hsum1 : ∑ c : W, (toRealMatrix H c v) ^ 2 = (γ : ℝ) := by
      rw [← sum_toRealMatrix_col (colWeight_of_reg hreg v)]
      exact Finset.sum_congr rfl fun c _ ↦ by simp [toRealMatrix_apply]
    have hsum2 : ∑ c : W, (toRealMatrix H c v * y c) ^ 2 =
        ∑ c : W, toRealMatrix H c v * ‖y c‖ ^ 2 :=
      Finset.sum_congr rfl fun c _ ↦ by
        rw [mul_pow, Real.norm_eq_abs, sq_abs, toRealMatrix_apply, zmodTwoToReal_sq]
    rwa [hsum1, hsum2] at hcs
  calc ∑ v : V, ‖((toRealMatrix H)ᵀ.toEuclideanLin y) v‖ ^ 2
      ≤ ∑ v : V, (γ : ℝ) * ∑ c : W, toRealMatrix H c v * ‖y c‖ ^ 2 :=
        Finset.sum_le_sum fun v _ ↦ hstep v
    _ = (γ : ℝ) * ∑ c : W, (∑ v : V, toRealMatrix H c v) * ‖y c‖ ^ 2 := by
        rw [← Finset.mul_sum, Finset.sum_comm]; congr 1
        exact Finset.sum_congr rfl fun c _ ↦ (Finset.sum_mul _ _ _).symm
    _ = ((γ : ℝ) * (k : ℝ)) * ∑ c : W, ‖y c‖ ^ 2 := by
        simp_rw [sum_toRealMatrix_row (rowWeight_of_reg hreg _), ← Finset.mul_sum, mul_assoc]

/-- The real Gram matrix `B * Bᵀ` of any real matrix `B` is symmetric (`IsHermitian`). -/
theorem isHermitian_mul_transpose_real [Fintype V] (B : Matrix W V ℝ) : (B * Bᵀ).IsHermitian := by
  ext i j; simp [Matrix.conjTranspose_apply, Matrix.mul_apply, mul_comm]

private lemma singularValue_sq_eq_eigenvalues₀ [Fintype W] [Fintype V] [DecidableEq W]
    [DecidableEq V] (B : Matrix W V ℝ) {i : ℕ} (hi : i < Fintype.card W) :
    (B.singularValue i) ^ 2 = (isHermitian_mul_transpose_real B).eigenvalues₀ ⟨i, hi⟩ := by
  rw [Matrix.singularValue_def, B.toEuclideanLin.sq_singularValues_eq_eigenvalues_self_comp_adjoint
    (finrank_euclideanSpace (𝕜 := ℝ) (ι := W)) hi]
  have hcomp : B.toEuclideanLin ∘ₗ LinearMap.adjoint B.toEuclideanLin =
      (B * Bᵀ).toEuclideanLin := by
    have hB : Bᴴ = Bᵀ := by ext r c; simp [Matrix.conjTranspose_apply]
    rw [← Matrix.toEuclideanLin_conjTranspose_eq_adjoint, hB]; ext x c
    exact (congrArg (fun v : EuclideanSpace ℝ W ↦ v c) (mul_toEuclideanLin_aux B Bᵀ x)).symm
  exact congrFun (LinearMap.IsSymmetric.eigenvalues_congr hcomp
    B.toEuclideanLin.isSymmetric_self_comp_adjoint
    (Matrix.isSymmetric_toEuclideanLin_iff.mpr (isHermitian_mul_transpose_real B))
    (finrank_euclideanSpace (𝕜 := ℝ) (ι := W))) ⟨i, hi⟩

private lemma singularValue_eq_zero_of_card_le_left [Fintype W] [Fintype V] [DecidableEq V]
    (B : Matrix W V ℝ) {i : ℕ} (hi : Fintype.card W ≤ i) : B.singularValue i = 0 := by
  classical
  exact B.toEuclideanLin.singularValues_of_finrank_le_right
    (by simpa [finrank_euclideanSpace] using hi)

private lemma gram_toRealMatrix_apply_const [Fintype W] [Fintype V] [DecidableEq W]
    {H : Matrix W V (ZMod 2)} {γ k : ℕ} (hreg : IsRegularParityCheck H γ k) (α : ℝ) :
    (toRealMatrix H * (toRealMatrix H)ᵀ).toEuclideanLin (WithLp.toLp 2 fun _ : W ↦ α) =
      ((γ : ℝ) * (k : ℝ)) • WithLp.toLp 2 (fun _ : W ↦ α) := by
  ext c; rw [toEuclideanLin_coord_aux, Matrix.mulVec, dotProduct]
  simp only [PiLp.smul_apply, smul_eq_mul, Matrix.mul_apply, Matrix.transpose_apply]
  have hswap : (∑ c' : W, (∑ v : V, toRealMatrix H c v * toRealMatrix H c' v) * α) =
      ∑ v : V, toRealMatrix H c v * ((∑ c' : W, toRealMatrix H c' v) * α) := by
    simp_rw [Finset.sum_mul, mul_assoc]; rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun v _ ↦ (Finset.mul_sum _ _ _).symm
  rw [hswap]; simp_rw [sum_toRealMatrix_col (colWeight_of_reg hreg _), ← Finset.sum_mul,
    sum_toRealMatrix_row (rowWeight_of_reg hreg c)]; ring

/-- For a `(γ, k)`-regular parity-check matrix `H` on nonempty `W`, `σ₁(H)² = γ * k`. -/
theorem singularValue_zero_toRealMatrix_sq [Fintype W] [Fintype V] [DecidableEq V] [Nonempty W]
    {H : Matrix W V (ZMod 2)} {γ k : ℕ} (hreg : IsRegularParityCheck H γ k) :
    ((toRealMatrix H).singularValue 0) ^ 2 = (γ : ℝ) * (k : ℝ) := by
  classical
  let M := toRealMatrix H
  have hW_pos : (0 : ℝ) < Fintype.card W := Nat.cast_pos.mpr Fintype.card_pos
  let u₀ : EuclideanSpace ℝ W := WithLp.toLp 2 fun _ : W ↦ (Real.sqrt (Fintype.card W))⁻¹
  have hu₀_norm : ‖u₀‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq]
    simp only [u₀, Real.norm_eq_abs, sq_abs, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      inv_pow, Real.sq_sqrt hW_pos.le]
    exact mul_inv_cancel₀ hW_pos.ne'
  rw [Matrix.singularValue_zero_eq_spectralNorm, ← Matrix.spectralNorm_transpose]
  apply le_antisymm
  · have hle : Matrix.spectralNorm Mᵀ ≤ Real.sqrt ((γ : ℝ) * (k : ℝ)) := by
      rw [Matrix.spectralNorm_le_iff (Real.sqrt_nonneg _)]; intro y
      have hsq := norm_sq_transpose_toRealMatrix_le hreg y
      rw [← Real.sq_sqrt (by positivity : 0 ≤ (γ : ℝ) * (k : ℝ)), ← mul_pow] at hsq
      exact (pow_le_pow_iff_left₀ (norm_nonneg _)
        (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _)) two_ne_zero).mp hsq
    exact (pow_le_pow_left₀ (Matrix.spectralNorm_nonneg _) hle 2).trans_eq
      (Real.sq_sqrt (by positivity))
  · have hsq :=
      pow_le_pow_left₀ (norm_nonneg _) (Matrix.norm_toEuclideanLin_le_spectralNorm Mᵀ u₀) 2
    rwa [mul_pow, hu₀_norm, mul_one, ← real_inner_self_eq_norm_sq,
      inner_toEuclideanLin_transpose_aux, ← mul_toEuclideanLin_aux, Matrix.transpose_transpose,
      gram_toRealMatrix_apply_const hreg, real_inner_smul_right, real_inner_self_eq_norm_sq,
      hu₀_norm, mul_one] at hsq

/-- Top singular value `σ₁(H) = √(γ * k)` for a `(γ, k)`-regular parity-check matrix `H`. -/
theorem singularValue_zero_toRealMatrix [Fintype W] [Fintype V] [DecidableEq V] [Nonempty W]
    {H : Matrix W V (ZMod 2)} {γ k : ℕ} (hreg : IsRegularParityCheck H γ k) :
    (toRealMatrix H).singularValue 0 = Real.sqrt ((γ : ℝ) * (k : ℝ)) := by
  rw [← Real.sqrt_sq (Matrix.singularValue_nonneg _ 0), singularValue_zero_toRealMatrix_sq hreg]

private lemma centered_mul_transpose_eq [Fintype W] [Fintype V] [Nonempty W]
    {H : Matrix W V (ZMod 2)} {γ k : ℕ} (hreg : IsRegularParityCheck H γ k) :
    let M' := toRealMatrix H - ((γ : ℝ) / (Fintype.card W : ℝ)) • Matrix.of fun _ _ ↦ (1 : ℝ)
    M' * M'ᵀ = toRealMatrix H * (toRealMatrix H)ᵀ -
      (((γ : ℝ) * (k : ℝ)) / (Fintype.card W : ℝ)) • Matrix.of fun _ _ ↦ (1 : ℝ) := by
  intro M'
  have hW_ne : (Fintype.card W : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hcard : (γ : ℝ) * (Fintype.card V : ℝ) = (k : ℝ) * (Fintype.card W : ℝ) := by
    exact_mod_cast hreg.mul_card_eq
  ext c₁ c₂
  simp only [M', Matrix.sub_apply, Matrix.mul_apply, Matrix.transpose_apply, Matrix.smul_apply,
    Matrix.of_apply, smul_eq_mul]
  have expand : ∀ v : V,
      (toRealMatrix H c₁ v - (γ : ℝ) / (Fintype.card W : ℝ) * 1) *
        (toRealMatrix H c₂ v - (γ : ℝ) / (Fintype.card W : ℝ) * 1) =
      toRealMatrix H c₁ v * toRealMatrix H c₂ v -
        ((γ : ℝ) / (Fintype.card W : ℝ)) * toRealMatrix H c₁ v -
        ((γ : ℝ) / (Fintype.card W : ℝ)) * toRealMatrix H c₂ v +
        ((γ : ℝ) / (Fintype.card W : ℝ)) ^ 2 := fun v ↦ by ring
  simp_rw [expand, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
    sum_toRealMatrix_row (rowWeight_of_reg hreg c₁),
    sum_toRealMatrix_row (rowWeight_of_reg hreg c₂), Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul, mul_one]
  field_simp [hW_ne]; linarith [congrArg (· * (γ : ℝ)) hcard]

/-- Centering `toRealMatrix H` by subtracting `(γ / |W|) J` leaves spectral norm equal to
`(toRealMatrix H).singularValue 1`. -/
theorem spectralNorm_centered_toRealMatrix [Fintype W] [Fintype V] [DecidableEq V] [Nonempty W]
    {H : Matrix W V (ZMod 2)} {γ k : ℕ} (hreg : IsRegularParityCheck H γ k) :
    Matrix.spectralNorm
        (toRealMatrix H - ((γ : ℝ) / (Fintype.card W : ℝ)) • Matrix.of fun _ _ ↦ (1 : ℝ)) =
      (toRealMatrix H).singularValue 1 := by
  classical
  let M := toRealMatrix H
  let J_WV : Matrix W V ℝ := Matrix.of fun _ _ ↦ 1
  let J_WW : Matrix W W ℝ := Matrix.of fun _ _ ↦ 1
  let M' : Matrix W V ℝ := M - ((γ : ℝ) / (Fintype.card W : ℝ)) • J_WV
  change Matrix.spectralNorm M' = M.singularValue 1
  by_cases hcard1 : Fintype.card W ≤ 1
  · have hW1 : Fintype.card W = 1 := le_antisymm hcard1 Fintype.card_pos
    have _ : Subsingleton W := Fintype.card_le_one_iff_subsingleton.mp hcard1
    have hM'0 : M' = 0 := by
      ext c v; have hcol := sum_toRealMatrix_col (colWeight_of_reg hreg v)
      rw [Fintype.sum_subsingleton _ c] at hcol
      simp only [M', M, J_WV, hW1, Matrix.sub_apply, Matrix.smul_apply, Matrix.of_apply,
        Matrix.zero_apply, Nat.cast_one, div_one, smul_eq_mul, mul_one, hcol, sub_self]
    rw [hM'0, Matrix.spectralNorm_zero, singularValue_eq_zero_of_card_le_left M hcard1]
  · push Not at hcard1
    have h0_lt : 0 < Fintype.card W := Fintype.card_pos
    have hW_pos : (0 : ℝ) < Fintype.card W := Nat.cast_pos.mpr h0_lt
    have hM'_gram : M' * M'ᵀ = M * Mᵀ - (((γ : ℝ) * (k : ℝ)) / (Fintype.card W : ℝ)) • J_WW :=
      centered_mul_transpose_eq hreg
    let hA := isHermitian_mul_transpose_real M
    have hsig1_sq : M.singularValue 1 ^ 2 = hA.eigenvalues₀ ⟨1, hcard1⟩ :=
      singularValue_sq_eq_eigenvalues₀ M hcard1
    let u₀ : EuclideanSpace ℝ W := WithLp.toLp 2 fun _ : W ↦ (Real.sqrt (Fintype.card W))⁻¹
    have hu₀_norm : ‖u₀‖ = 1 := by
      have hsq : ‖u₀‖ ^ 2 = 1 := by
        rw [EuclideanSpace.norm_sq_eq]
        simp only [u₀, Real.norm_eq_abs, sq_abs, Finset.sum_const, Finset.card_univ,
          nsmul_eq_mul, inv_pow, Real.sq_sqrt hW_pos.le]
        exact mul_inv_cancel₀ hW_pos.ne'
      exact (sq_eq_one_iff.mp hsq).resolve_right (by linarith [norm_nonneg u₀])
    have hquad : ∀ y : EuclideanSpace ℝ W,
        ‖M'ᵀ.toEuclideanLin y‖ ^ 2 =
          ⟪y, (M * Mᵀ).toEuclideanLin y⟫_ℝ - ((γ : ℝ) * (k : ℝ)) * ⟪u₀, y⟫_ℝ ^ 2 := fun y ↦ by
      rw [← real_inner_self_eq_norm_sq, inner_toEuclideanLin_transpose_aux,
        ← mul_toEuclideanLin_aux, Matrix.transpose_transpose, hM'_gram, map_sub,
        LinearMap.sub_apply, inner_sub_right]
      congr 1; rw [map_smul, LinearMap.smul_apply, real_inner_smul_right]
      have hyJ : ⟪y, J_WW.toEuclideanLin y⟫_ℝ = (∑ c : W, y c) ^ 2 := by
        rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
        simp only [J_WW, star_trivial, toEuclideanLin_coord_aux, Matrix.mulVec, dotProduct,
          Matrix.of_apply, one_mul, sq]; rw [← Finset.mul_sum]
      have hu_in : ⟪u₀, y⟫_ℝ = (Real.sqrt (Fintype.card W))⁻¹ * ∑ c : W, y c := by
        rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Finset.mul_sum]
        exact Finset.sum_congr rfl fun c _ ↦ by simp [u₀, mul_comm]
      rw [hyJ, hu_in, mul_pow, inv_pow, Real.sq_sqrt hW_pos.le]; field_simp [hW_pos.ne']
    let hS := Matrix.isSymmetric_toEuclideanLin_iff.mpr hA
    let hn := finrank_euclideanSpace (𝕜 := ℝ) (ι := W)
    let e := hS.eigenvectorBasis hn
    have hev : hS.eigenvalues hn = hA.eigenvalues₀ := rfl
    have heb : hS.eigenvectorBasis hn = e := rfl
    have heig_apply : ∀ i : Fin (Fintype.card W),
        (M * Mᵀ).toEuclideanLin (e i) = hA.eigenvalues₀ i • e i := fun i ↦ by
      have h := hS.apply_eigenvectorBasis hn i
      rwa [heb, hev, RCLike.ofReal_real_eq_id, id_eq] at h
    have heig0 : hA.eigenvalues₀ ⟨0, h0_lt⟩ = (γ : ℝ) * (k : ℝ) :=
      (singularValue_sq_eq_eigenvalues₀ M h0_lt).symm.trans
        (singularValue_zero_toRealMatrix_sq hreg)
    suffices hsq : Matrix.spectralNorm M' ^ 2 = M.singularValue 1 ^ 2 from
      (sq_eq_sq₀ (Matrix.spectralNorm_nonneg _) (Matrix.singularValue_nonneg _ 1)).mp hsq
    apply le_antisymm
    · suffices hle_all : ∀ y : EuclideanSpace ℝ W,
          ‖M'ᵀ.toEuclideanLin y‖ ≤ M.singularValue 1 * ‖y‖ by
        have hsp : Matrix.spectralNorm M' ≤ M.singularValue 1 := by
          rw [← Matrix.spectralNorm_transpose,
            Matrix.spectralNorm_le_iff (Matrix.singularValue_nonneg M 1)]
          exact hle_all
        exact pow_le_pow_left₀ (Matrix.spectralNorm_nonneg _) hsp 2
      intro y
      suffices hsq_y : ‖M'ᵀ.toEuclideanLin y‖ ^ 2 ≤ (M.singularValue 1 * ‖y‖) ^ 2 from
        (pow_le_pow_iff_left₀ (norm_nonneg _)
          (mul_nonneg (Matrix.singularValue_nonneg M 1) (norm_nonneg y)) two_ne_zero).mp hsq_y
      rw [mul_pow, hsig1_sq, hquad y]
      rcases le_or_gt ((γ : ℝ) * (k : ℝ)) (hA.eigenvalues₀ ⟨1, hcard1⟩) with hge | hlt
      · have hschur : ⟪y, (M * Mᵀ).toEuclideanLin y⟫_ℝ ≤ ((γ : ℝ) * (k : ℝ)) * ‖y‖ ^ 2 := by
          rw [show ⟪y, (M * Mᵀ).toEuclideanLin y⟫_ℝ = ‖Mᵀ.toEuclideanLin y‖ ^ 2 by
            rw [← real_inner_self_eq_norm_sq, inner_toEuclideanLin_transpose_aux,
              ← mul_toEuclideanLin_aux, Matrix.transpose_transpose]]
          exact norm_sq_transpose_toRealMatrix_le hreg y
        have hsub : ⟪y, (M * Mᵀ).toEuclideanLin y⟫_ℝ -
            ((γ : ℝ) * (k : ℝ)) * ⟪u₀, y⟫_ℝ ^ 2 ≤ ⟪y, (M * Mᵀ).toEuclideanLin y⟫_ℝ := by
          linarith [mul_nonneg (by positivity : 0 ≤ (γ : ℝ) * (k : ℝ)) (sq_nonneg ⟪u₀, y⟫_ℝ)]
        exact hsub.trans (hschur.trans (mul_le_mul_of_nonneg_right hge (sq_nonneg ‖y‖)))
      · have hu₀_eig : (M * Mᵀ).toEuclideanLin u₀ = ((γ : ℝ) * (k : ℝ)) • u₀ :=
          gram_toRealMatrix_apply_const hreg _
        have horth : ∀ i : Fin (Fintype.card W), i ≠ ⟨0, h0_lt⟩ → e.repr u₀ i = 0 := fun i hi0 ↦ by
          have hi1 : (⟨1, hcard1⟩ : Fin (Fintype.card W)) ≤ i := by
            change 1 ≤ i.val; have hne : i.val ≠ 0 := fun h ↦ hi0 (Fin.ext h); omega
          have hμ_lt : hA.eigenvalues₀ i < (γ : ℝ) * (k : ℝ) :=
            (hA.eigenvalues₀_antitone hi1).trans_lt hlt
          have h1 : ⟪(M * Mᵀ).toEuclideanLin (e i), u₀⟫_ℝ = hA.eigenvalues₀ i * ⟪e i, u₀⟫_ℝ := by
            rw [heig_apply i, real_inner_smul_left]
          have h2 : ⟪(M * Mᵀ).toEuclideanLin (e i), u₀⟫_ℝ =
              ((γ : ℝ) * (k : ℝ)) * ⟪e i, u₀⟫_ℝ := by
            rw [hS (e i) u₀, hu₀_eig, real_inner_smul_right]
          have hzero : ⟪e i, u₀⟫_ℝ = 0 := by
            by_contra hne; exact hμ_lt.ne (mul_right_cancel₀ hne (h1.symm.trans h2))
          simpa [OrthonormalBasis.repr_apply_apply] using hzero
        have hu₀_c0_sq : (e.repr u₀ ⟨0, h0_lt⟩) ^ 2 = 1 := by
          have hn1 : ∑ i : Fin (Fintype.card W), ‖e.repr u₀ i‖ ^ 2 = 1 := by
            rw [← EuclideanSpace.norm_sq_eq, e.repr.norm_map, hu₀_norm, one_pow]
          rw [Finset.sum_eq_single ⟨0, h0_lt⟩] at hn1
          · simpa [Real.norm_eq_abs, sq_abs] using hn1
          · intro i _ hi0; simp [horth i hi0]
          · intro hnot; exact False.elim (hnot (Finset.mem_univ _))
        have hinner_u₀ : ⟪u₀, y⟫_ℝ ^ 2 = (e.repr y ⟨0, h0_lt⟩) ^ 2 := by
          have hin : ⟪u₀, y⟫_ℝ = e.repr u₀ ⟨0, h0_lt⟩ * e.repr y ⟨0, h0_lt⟩ := by
            rw [← e.repr.inner_map_map u₀ y, EuclideanSpace.inner_eq_star_dotProduct, dotProduct,
              Finset.sum_eq_single ⟨0, h0_lt⟩]
            · simp [mul_comm]
            · intro i _ hi0; simp [horth i hi0]
            · intro hnot; exact False.elim (hnot (Finset.mem_univ _))
          rw [hin, mul_pow, hu₀_c0_sq, one_mul]
        have hexp_y : ⟪y, (M * Mᵀ).toEuclideanLin y⟫_ℝ =
            ∑ i : Fin (Fintype.card W), hA.eigenvalues₀ i * (e.repr y i) ^ 2 := by
          have hre := hS.re_inner_apply_self_eq_sum_eigenvalues_mul_sq hn y
          rw [hev, heb] at hre; simp only [RCLike.re_to_real, Real.norm_eq_abs, sq_abs] at hre
          rwa [real_inner_comm]
        rw [hexp_y, hinner_u₀, ← heig0,
          ← Finset.add_sum_erase _ _ (Finset.mem_univ (⟨0, h0_lt⟩ : Fin (Fintype.card W))),
          add_sub_cancel_left]
        have htail : ∑ i ∈ Finset.univ.erase (⟨0, h0_lt⟩ : Fin (Fintype.card W)),
            hA.eigenvalues₀ i * (e.repr y i) ^ 2 ≤ hA.eigenvalues₀ ⟨1, hcard1⟩ *
              ∑ i ∈ Finset.univ.erase (⟨0, h0_lt⟩ : Fin (Fintype.card W)), (e.repr y i) ^ 2 := by
          rw [Finset.mul_sum]; refine Finset.sum_le_sum fun i hi ↦ ?_
          have hi0 : i ≠ ⟨0, h0_lt⟩ := (Finset.mem_erase.mp hi).1
          have hi1 : (⟨1, hcard1⟩ : Fin (Fintype.card W)) ≤ i := by
            change 1 ≤ i.val; have hne : i.val ≠ 0 := fun h ↦ hi0 (Fin.ext h); omega
          exact mul_le_mul_of_nonneg_right (hA.eigenvalues₀_antitone hi1) (sq_nonneg _)
        have hsub_sum : ∑ i ∈ Finset.univ.erase (⟨0, h0_lt⟩ : Fin (Fintype.card W)),
            (e.repr y i) ^ 2 ≤ ‖y‖ ^ 2 := by
          have hnorm_y : ∑ i : Fin (Fintype.card W), (e.repr y i) ^ 2 = ‖y‖ ^ 2 := by
            rw [← e.repr.norm_map y, EuclideanSpace.norm_sq_eq]
            exact Finset.sum_congr rfl fun i _ ↦ (sq_abs _).symm
          rw [← hnorm_y]
          exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _) fun _ _ _ ↦
            sq_nonneg _
        exact htail.trans (mul_le_mul_of_nonneg_left hsub_sum (by rw [← hsig1_sq]; positivity))
    · rw [hsig1_sq, ← Matrix.spectralNorm_transpose]
      let i₀ : Fin (Fintype.card W) := ⟨0, h0_lt⟩; let i₁ : Fin (Fintype.card W) := ⟨1, hcard1⟩
      have hne01 : i₀ ≠ i₁ := Fin.ne_of_val_ne (by simp [i₀, i₁])
      let a₀ := ⟪u₀, e i₀⟫_ℝ; let a₁ := ⟪u₀, e i₁⟫_ℝ
      have he00 : ⟪e i₀, e i₀⟫_ℝ = 1 :=
        (real_inner_self_eq_norm_sq (e i₀)).trans (by rw [e.orthonormal.1 i₀, one_pow])
      have he11 : ⟪e i₁, e i₁⟫_ℝ = 1 :=
        (real_inner_self_eq_norm_sq (e i₁)).trans (by rw [e.orthonormal.1 i₁, one_pow])
      have he01 : ⟪e i₀, e i₁⟫_ℝ = 0 := e.orthonormal.2 hne01
      have he10 : ⟪e i₁, e i₀⟫_ℝ = 0 := e.orthonormal.2 hne01.symm
      by_cases ha₁ : a₁ = 0
      · have hqw := hquad (e i₁)
        rw [heig_apply i₁, real_inner_smul_right, he11, mul_one,
          show ⟪u₀, e i₁⟫_ℝ = 0 from ha₁, zero_pow two_ne_zero, mul_zero, sub_zero] at hqw
        have hbd := pow_le_pow_left₀ (norm_nonneg _)
          (Matrix.norm_toEuclideanLin_le_spectralNorm M'ᵀ (e i₁)) 2
        rwa [hqw, e.orthonormal.1 i₁, mul_one] at hbd
      · let w : EuclideanSpace ℝ W := a₁ • e i₀ - a₀ • e i₁
        have huw : ⟪u₀, w⟫_ℝ = 0 := by
          simp only [w, inner_sub_right, real_inner_smul_right, a₀, a₁]; ring
        have hwnorm : ‖w‖ ^ 2 = a₁ ^ 2 + a₀ ^ 2 := by
          rw [← real_inner_self_eq_norm_sq]
          simp only [w, inner_sub_left, inner_sub_right, real_inner_smul_left,
            real_inner_smul_right, he00, he11, he01, he10]; ring
        have hw_pos : 0 < ‖w‖ ^ 2 := by
          rw [hwnorm]; exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero ha₁) (sq_nonneg a₀)
        have hAw : ⟪w, (M * Mᵀ).toEuclideanLin w⟫_ℝ =
            hA.eigenvalues₀ i₀ * a₁ ^ 2 + hA.eigenvalues₀ i₁ * a₀ ^ 2 := by
          simp only [w, map_sub, map_smul, heig_apply i₀, heig_apply i₁, inner_sub_left,
            inner_sub_right, real_inner_smul_left, real_inner_smul_right, he00, he11, he01, he10]
          ring
        have hle_Aw : hA.eigenvalues₀ i₁ * ‖w‖ ^ 2 ≤ ‖M'ᵀ.toEuclideanLin w‖ ^ 2 := by
          rw [hquad w, huw, zero_pow two_ne_zero, mul_zero, sub_zero, hAw, hwnorm, mul_add]
          exact add_le_add_left (mul_le_mul_of_nonneg_right
            (hA.eigenvalues₀_antitone (Nat.zero_le _)) (sq_nonneg a₁)) _
        have hbd := pow_le_pow_left₀ (norm_nonneg _)
          (Matrix.norm_toEuclideanLin_le_spectralNorm M'ᵀ w) 2
        rw [mul_pow] at hbd; exact le_of_mul_le_mul_right (hle_Aw.trans hbd) hw_pos

/-- Haemers' bipartite expander mixing lemma: for any `(γ, k)`-regular parity-check matrix
`H : Matrix W V (ZMod 2)` and subsets `S ⊆ V`, `T ⊆ W`,
`||E(S, T)| - γ |S| |T| / |W|| ≤ σ₂(H) √(|S| |T|)`. -/
theorem bipartite_expander_mixing_lemma [Fintype W] [Fintype V] [DecidableEq V]
    {H : Matrix W V (ZMod 2)} {γ k : ℕ} (hreg : IsRegularParityCheck H γ k)
    (S : Finset V) (T : Finset W) :
    |(edgeCountBetween H S T : ℝ) -
        (γ : ℝ) * (S.card : ℝ) * (T.card : ℝ) / (Fintype.card W : ℝ)| ≤
      (toRealMatrix H).singularValue 1 * Real.sqrt ((S.card : ℝ) * (T.card : ℝ)) := by
  classical
  by_cases hW : Nonempty W
  · let M' : Matrix W V ℝ :=
      toRealMatrix H - ((γ : ℝ) / (Fintype.card W : ℝ)) • Matrix.of fun _ _ ↦ (1 : ℝ)
    let xS : EuclideanSpace ℝ V := WithLp.toLp 2 fun v : V ↦ if v ∈ S then (1 : ℝ) else 0
    let yT : EuclideanSpace ℝ W := WithLp.toLp 2 fun c : W ↦ if c ∈ T then (1 : ℝ) else 0
    have hxS : ‖xS‖ = Real.sqrt (S.card : ℝ) := by
      rw [← Real.sqrt_sq (norm_nonneg xS), EuclideanSpace.norm_sq_eq]; congr 1
      simp [xS, Finset.sum_ite_mem]
    have hyT : ‖yT‖ = Real.sqrt (T.card : ℝ) := by
      rw [← Real.sqrt_sq (norm_nonneg yT), EuclideanSpace.norm_sq_eq]; congr 1
      simp [yT, Finset.sum_ite_mem]
    have hinner : ⟪yT, M'.toEuclideanLin xS⟫_ℝ =
        (edgeCountBetween H S T : ℝ) -
          (γ : ℝ) * (S.card : ℝ) * (T.card : ℝ) / (Fintype.card W : ℝ) := by
      rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
      simp only [M', star_trivial, toEuclideanLin_coord_aux, Matrix.mulVec, dotProduct,
        Matrix.sub_apply, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul, mul_one, sub_mul,
        Finset.sum_sub_distrib]
      have h1 : ∑ c : W, (∑ v : V, toRealMatrix H c v * xS v) * yT c =
          (edgeCountBetween H S T : ℝ) := by
        rw [edgeCountBetween_eq_sum_toRealMatrix]
        simp only [xS, yT, mul_ite, mul_one, mul_zero, Finset.sum_ite_mem, Finset.univ_inter]
      have h2 : ∑ c : W, (∑ v : V, (γ : ℝ) / (Fintype.card W : ℝ) * xS v) * yT c =
          (γ : ℝ) * (S.card : ℝ) * (T.card : ℝ) / (Fintype.card W : ℝ) := by
        simp only [xS, yT, mul_ite, mul_one, mul_zero, Finset.sum_ite_mem, Finset.univ_inter,
          Finset.sum_const, nsmul_eq_mul]; ring
      rw [h1, h2]
    rw [← hinner]
    calc
      |⟪yT, M'.toEuclideanLin xS⟫_ℝ| ≤ ‖yT‖ * ‖M'.toEuclideanLin xS‖ := abs_real_inner_le_norm yT _
      _ ≤ ‖yT‖ * (Matrix.spectralNorm M' * ‖xS‖) :=
        mul_le_mul_of_nonneg_left (Matrix.norm_toEuclideanLin_le_spectralNorm M' xS)
          (norm_nonneg yT)
      _ = (toRealMatrix H).singularValue 1 * Real.sqrt ((S.card : ℝ) * (T.card : ℝ)) := by
        rw [spectralNorm_centered_toRealMatrix hreg, hxS, hyT, Real.sqrt_mul (Nat.cast_nonneg _)]
        ring
  · rw [not_nonempty_iff] at hW; rw [Finset.eq_empty_of_isEmpty T]; simp

/-- Edge-density form of Haemers' bipartite expander mixing lemma:
`||E(S, T)| - (|E| / (|W| |V|)) |S| |T|| ≤ σ₂(H) √(|S| |T|)`. -/
theorem bipartite_expander_mixing_lemma_edges [Fintype W] [Fintype V] [DecidableEq V]
    {H : Matrix W V (ZMod 2)} {γ k : ℕ} (hreg : IsRegularParityCheck H γ k)
    (S : Finset V) (T : Finset W) :
    |(edgeCountBetween H S T : ℝ) -
        ((#(tannerGraph H).edgeFinset : ℝ) /
          ((Fintype.card W : ℝ) * (Fintype.card V : ℝ))) * (S.card : ℝ) * (T.card : ℝ)| ≤
      (toRealMatrix H).singularValue 1 * Real.sqrt ((S.card : ℝ) * (T.card : ℝ)) := by
  by_cases hV : Fintype.card V = 0
  · let _ : IsEmpty V := Fintype.card_eq_zero_iff.mp hV
    rw [Finset.eq_empty_of_isEmpty S]; simp
  · have hV' : (Fintype.card V : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hV
    have hedge : (#(tannerGraph H).edgeFinset : ℝ) = (γ : ℝ) * (Fintype.card V : ℝ) := by
      exact_mod_cast
        ((isRegularParityCheck_iff_isBiregular_tannerGraph H γ k).mp hreg).card_edgeFinset_eq_left
    have hterm : ((#(tannerGraph H).edgeFinset : ℝ) /
        ((Fintype.card W : ℝ) * (Fintype.card V : ℝ))) * (S.card : ℝ) * (T.card : ℝ) =
        (γ : ℝ) * (S.card : ℝ) * (T.card : ℝ) / (Fintype.card W : ℝ) := by
      rw [hedge]; by_cases hW : (Fintype.card W : ℝ) = 0 <;> [simp [hW]; field_simp [hW, hV']]
    rw [hterm]; exact bipartite_expander_mixing_lemma hreg S T

end ExpanderMixing

/-! ### 2. DFT Spectrum Union and Second Singular Value Identity -/

section DFTSingularValue

/-- Largest eigenvalue `λ_max(M)` of a Hermitian matrix `M : Matrix ι ι ℂ` (`0` if `ι` is empty). -/
noncomputable def maxEigenvalueOrZero {ι : Type*} [Fintype ι] [DecidableEq ι] {M : Matrix ι ι ℂ}
    (hM : M.IsHermitian) : ℝ :=
  if h : 0 < Fintype.card ι then hM.eigenvalues₀ ⟨0, h⟩ else 0

theorem maxEigenvalueOrZero_def {ι : Type*} [Fintype ι] [DecidableEq ι] {M : Matrix ι ι ℂ}
    (hM : M.IsHermitian) :
    maxEigenvalueOrZero hM = if h : 0 < Fintype.card ι then hM.eigenvalues₀ ⟨0, h⟩ else 0 := by rfl

/-- Second-largest eigenvalue `λ₂(M)` of `M : Matrix ι ι ℂ` (`0` when `Fintype.card ι ≤ 1`). -/
noncomputable def secondEigenvalueOrZero {ι : Type*} [Fintype ι] [DecidableEq ι] {M : Matrix ι ι ℂ}
    (hM : M.IsHermitian) : ℝ :=
  if h : 1 < Fintype.card ι then hM.eigenvalues₀ ⟨1, h⟩ else 0

theorem secondEigenvalueOrZero_def {ι : Type*} [Fintype ι] [DecidableEq ι] {M : Matrix ι ι ℂ}
    (hM : M.IsHermitian) :
    secondEigenvalueOrZero hM = if h : 1 < Fintype.card ι then hM.eigenvalues₀ ⟨1, h⟩ else 0 := by
  rfl

/-- Maximum over nonzero frequencies `j ≠ 0` of `λ_max(M_j)` (`0` when `ℓ = 1`). -/
noncomputable def maxNonzeroFourierEigenvalue {r₁ n₁ ℓ : ℕ} [NeZero ℓ]
    (H₁ : Matrix (Fin r₁) (Fin n₁) (AddMonoidAlgebra (ZMod 2) (ZMod ℓ)))
    (b : AddMonoidAlgebra (ZMod 2) (ZMod ℓ)) : ℝ :=
  if h : (Finset.univ.erase (0 : ZMod ℓ)).Nonempty then
    (Finset.univ.erase (0 : ZMod ℓ)).sup' h fun j ↦
      maxEigenvalueOrZero (isHermitian_qcGhpFourierGram H₁ b j)
  else 0

theorem maxNonzeroFourierEigenvalue_def {r₁ n₁ ℓ : ℕ} [NeZero ℓ]
    (H₁ : Matrix (Fin r₁) (Fin n₁) (AddMonoidAlgebra (ZMod 2) (ZMod ℓ)))
    (b : AddMonoidAlgebra (ZMod 2) (ZMod ℓ)) :
    maxNonzeroFourierEigenvalue H₁ b =
      if h : (Finset.univ.erase (0 : ZMod ℓ)).Nonempty then
        (Finset.univ.erase (0 : ZMod ℓ)).sup' h fun j ↦
          maxEigenvalueOrZero (isHermitian_qcGhpFourierGram H₁ b j)
      else 0 := by rfl

private lemma isHermitian_map_ofReal {ι : Type*} {A : Matrix ι ι ℝ} (hA : A.IsHermitian) :
    (A.map Complex.ofReal).IsHermitian := by
  ext i j
  have hij := congrArg (fun M : Matrix ι ι ℝ ↦ M i j) hA.eq
  simp only [Matrix.conjTranspose_apply, star_trivial] at hij
  simp only [Matrix.conjTranspose_apply, Matrix.map_apply, Complex.star_def, Complex.conj_ofReal]
  exact congrArg Complex.ofReal hij

private lemma eigenvalues₀_map_ofReal_eq {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℝ} (hA : A.IsHermitian) :
    (isHermitian_map_ofReal hA).eigenvalues₀ = hA.eigenvalues₀ := by
  let hAC := isHermitian_map_ofReal hA
  have hmap_eq : A.map Complex.ofReal = A.map Complex.ofRealHom := rfl
  have hroots : ((A.map Complex.ofReal).charpoly.roots.map Complex.re) =
      Multiset.map hA.eigenvalues₀ Finset.univ.val := by
    rw [hmap_eq, Matrix.charpoly_map A Complex.ofRealHom, hA.charpoly_eq, Polynomial.map_prod]
    simp only [Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C, Complex.ofRealHom_eq_coe,
      RCLike.ofReal_real_eq_id, id_eq]
    have hprod_ne : (∏ i : ι, (Polynomial.X - Polynomial.C (hA.eigenvalues i : ℂ))) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun i _ ↦ Polynomial.X_sub_C_ne_zero _
    rw [Polynomial.roots_prod _ _ hprod_ne]
    simp only [Polynomial.roots_X_sub_C, Multiset.bind_singleton, Multiset.map_map,
      Function.comp_def, Complex.ofReal_re]
    let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card ι))
    change Multiset.map (hA.eigenvalues₀ ∘ e.symm) Finset.univ.val = _
    rw [← Multiset.map_map]; exact congrArg (Multiset.map hA.eigenvalues₀)
      (congrArg Finset.val (Finset.map_univ_equiv e.symm))
  have hsort_C := hAC.sort_roots_charpoly_eq_eigenvalues₀
  have hsort_R := hA.sort_roots_charpoly_eq_eigenvalues₀
  rw [hA.roots_charpoly_eq_eigenvalues₀, Multiset.map_map] at hsort_R
  exact List.ofFn_injective (by rw [← hsort_C, ← hsort_R]; congr 1)

/-- The eigenvalue multiset of `H_X H_Xᵀ` equals the disjoint union over `j : ZMod ℓ` of the
eigenvalue multisets of `M_j`. -/
theorem qcGhp_gram_eigenvalues_multiset_eq {r₁ n₁ ℓ : ℕ} [NeZero ℓ]
    (H₁ : Matrix (Fin r₁) (Fin n₁) (AddMonoidAlgebra (ZMod 2) (ZMod ℓ)))
    (b : AddMonoidAlgebra (ZMod 2) (ZMod ℓ)) :
    Multiset.map (isHermitian_mul_transpose_real (toRealMatrix (qcGhpHX H₁ b))).eigenvalues₀
        Finset.univ.val =
      ∑ j : ZMod ℓ,
        Multiset.map (isHermitian_qcGhpFourierGram H₁ b j).eigenvalues₀ Finset.univ.val := by
  let GR := toRealMatrix (qcGhpHX H₁ b) * (toRealMatrix (qcGhpHX H₁ b))ᵀ
  let hGR := isHermitian_mul_transpose_real (toRealMatrix (qcGhpHX H₁ b))
  let GC := GR.map Complex.ofReal; let hGC := isHermitian_map_ofReal hGR
  have hbd_char : GC.charpoly = ∏ j : ZMod ℓ, (qcGhpFourierGram H₁ b j).charpoly := by
    rw [← Matrix.charpoly_blockDiagonal, ← qcGhp_gram_conj_eq_blockDiagonal H₁ b,
      Matrix.charpoly_mul_comm, ← Matrix.mul_assoc, conjTranspose_mul_qcGhpLeftUnitary,
      Matrix.one_mul]
  have hprod_ne : (∏ j : ZMod ℓ, (qcGhpFourierGram H₁ b j).charpoly) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun j _ ↦ (Matrix.charpoly_monic _).ne_zero
  have hroots := congrArg (fun p : Polynomial ℂ ↦ p.roots.map Complex.re) hbd_char
  rw [hGC.roots_charpoly_eq_eigenvalues₀, Multiset.map_map,
    Polynomial.roots_prod _ _ hprod_ne] at hroots
  have hlhs : Multiset.map (Complex.re ∘ (RCLike.ofReal ∘ hGC.eigenvalues₀)) Finset.univ.val =
      Multiset.map hGR.eigenvalues₀ Finset.univ.val := by
    rw [eigenvalues₀_map_ofReal_eq hGR]; exact Multiset.map_congr rfl fun i _ ↦ by simp
  rw [hlhs, Multiset.map_bind] at hroots
  rw [hroots, Finset.sum_eq_multiset_sum]; congr 1; funext j
  rw [(isHermitian_qcGhpFourierGram H₁ b j).roots_charpoly_eq_eigenvalues₀, Multiset.map_map]
  exact Multiset.map_congr rfl fun i _ ↦ by simp

/-- For a `(γ, k)`-regular QC-GHP code, the all-ones vector on `Fin r₁` is an eigenvector of `M_0`
with eigenvalue `γ * k`. -/
theorem qcGhpFourierGram_zero_mulVec_one {r₁ n₁ ℓ : ℕ} [NeZero ℓ]
    {H₁ : Matrix (Fin r₁) (Fin n₁) (AddMonoidAlgebra (ZMod 2) (ZMod ℓ))}
    {b : AddMonoidAlgebra (ZMod 2) (ZMod ℓ)} {γ k : ℕ}
    (hreg : IsRegularParityCheck (qcGhpHX H₁ b) γ k) :
    qcGhpFourierGram H₁ b 0 *ᵥ (fun _ : Fin r₁ ↦ (1 : ℂ)) =
      ((γ : ℂ) * (k : ℂ)) • (fun _ : Fin r₁ ↦ (1 : ℂ)) := by
  let GR := toRealMatrix (qcGhpHX H₁ b) * (toRealMatrix (qcGhpHX H₁ b))ᵀ
  let GC := GR.map Complex.ofReal
  have hGR_one : GR *ᵥ (fun _ ↦ (1 : ℝ)) = ((γ : ℝ) * (k : ℝ)) • (fun _ ↦ (1 : ℝ)) := by
    have h := gram_toRealMatrix_apply_const hreg 1
    ext x; simpa [GR, toEuclideanLin_coord_aux] using
      congrArg (fun v : EuclideanSpace ℝ (Fin r₁ × ZMod ℓ) ↦ v x) h
  have hGC_one : GC *ᵥ (fun _ ↦ (1 : ℂ)) = ((γ : ℂ) * (k : ℂ)) • (fun _ ↦ (1 : ℂ)) := by
    ext x; simpa [GC, Matrix.mulVec, dotProduct] using congrArg Complex.ofReal (congrFun hGR_one x)
  let v : Fin r₁ × ZMod ℓ → ℂ := qcGhpLeftUnitary r₁ ℓ *ᵥ (fun _ ↦ 1)
  have hv : ∀ (i : Fin r₁) (j : ZMod ℓ),
      v (i, j) = if j = 0 then (Real.sqrt ℓ : ℂ) else 0 := fun i j ↦ by
    simp only [v, Matrix.mulVec, dotProduct, qcGhpLeftUnitary_def, Matrix.kroneckerMap_apply,
      Fintype.sum_prod_type, mul_one]
    rw [Finset.sum_eq_single i]
    · simp only [Matrix.one_apply_eq, one_mul, unitaryFourierMatrix_apply, ← Finset.mul_sum]
      have hsum : ∑ g : ZMod ℓ, (primRoot ℓ) ^ (j.val * g.val) =
          if j = 0 then (ℓ : ℂ) else 0 := by simpa [mul_comm] using sum_primRoot_mul_eq_ite ℓ j
      rw [hsum]
      have hℓ : (0 : ℝ) < (ℓ : ℝ) := Nat.cast_pos.mpr (NeZero.pos ℓ)
      have hne : (Real.sqrt ℓ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr hℓ)
      have hsq : (Real.sqrt ℓ : ℂ) ^ 2 = (ℓ : ℂ) := by exact_mod_cast Real.sq_sqrt hℓ.le
      by_cases hj : j = 0
      · subst hj; simp only [↓reduceIte]; field_simp [hne]; exact hsq.symm
      · simp [hj]
    · intro i' _ hi'; exact Finset.sum_eq_zero fun g _ ↦ by simp [Ne.symm hi']
    · intro hi; exact False.elim (hi (Finset.mem_univ i))
  have hbd_v : Matrix.blockDiagonal (qcGhpFourierGram H₁ b) *ᵥ v = ((γ : ℂ) * (k : ℂ)) • v := by
    rw [← qcGhp_gram_conj_eq_blockDiagonal H₁ b]
    calc (qcGhpLeftUnitary r₁ ℓ * GC * (qcGhpLeftUnitary r₁ ℓ)ᴴ) *ᵥ v
        = (qcGhpLeftUnitary r₁ ℓ * GC) *ᵥ
            (((qcGhpLeftUnitary r₁ ℓ)ᴴ * qcGhpLeftUnitary r₁ ℓ) *ᵥ (fun _ ↦ 1)) := by
          simp only [v, Matrix.mulVec_mulVec, Matrix.mul_assoc]
      _ = ((γ : ℂ) * (k : ℂ)) • v := by
          rw [conjTranspose_mul_qcGhpLeftUnitary, Matrix.one_mulVec, ← Matrix.mulVec_mulVec,
            hGC_one, Matrix.mulVec_smul]
  have hsqrt_ne : (Real.sqrt ℓ : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr (Nat.cast_pos.mpr (NeZero.pos ℓ)))
  ext i; have hi := congrFun hbd_v (i, 0)
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Matrix.blockDiagonal_apply,
    Pi.smul_apply, smul_eq_mul, hv] at hi ⊢
  rw [Finset.sum_comm, Finset.sum_eq_single (0 : ZMod ℓ)] at hi
  · simp only [↓reduceIte] at hi
    have hmul : ∑ x : Fin r₁, qcGhpFourierGram H₁ b 0 i x * (Real.sqrt ℓ : ℂ) =
        (Real.sqrt ℓ : ℂ) * ∑ x : Fin r₁, qcGhpFourierGram H₁ b 0 i x * 1 := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun x _ ↦ by ring
    rw [hmul] at hi; exact mul_left_cancel₀ hsqrt_ne (hi.trans (by ring))
  · intro j _ hj0; exact Finset.sum_eq_zero fun x _ ↦ by simp [hj0]
  · intro hnot; exact False.elim (hnot (Finset.mem_univ 0))

/-- For a `(γ, k)`-regular QC-GHP code with `[NeZero r₁]` and `[NeZero ℓ]`,
`λ_max(M_0) = γ * k = σ₁(H_X)²`. -/
theorem qcGhpFourierGram_zero_max_eigenvalue {r₁ n₁ ℓ : ℕ} [NeZero r₁] [NeZero ℓ]
    {H₁ : Matrix (Fin r₁) (Fin n₁) (AddMonoidAlgebra (ZMod 2) (ZMod ℓ))}
    {b : AddMonoidAlgebra (ZMod 2) (ZMod ℓ)} {γ k : ℕ}
    (hreg : IsRegularParityCheck (qcGhpHX H₁ b) γ k) :
    (isHermitian_qcGhpFourierGram H₁ b 0).eigenvalues₀ ⟨0, by simp [NeZero.pos r₁]⟩ =
      (γ : ℝ) * (k : ℝ) := by
  have hr_pos : 0 < Fintype.card (Fin r₁) := by simp [NeZero.pos r₁]
  have hN_pos : 0 < Fintype.card (Fin r₁ × ZMod ℓ) := by simp [NeZero.pos r₁, NeZero.pos ℓ]
  let _ : Nonempty (Fin r₁ × ZMod ℓ) := Fintype.card_pos_iff.mp hN_pos
  let hGR := isHermitian_mul_transpose_real (toRealMatrix (qcGhpHX H₁ b))
  let hM0 := isHermitian_qcGhpFourierGram H₁ b 0
  apply le_antisymm
  · have hmem : hM0.eigenvalues₀ ⟨0, hr_pos⟩ ∈ Multiset.map hGR.eigenvalues₀ Finset.univ.val := by
      rw [qcGhp_gram_eigenvalues_multiset_eq H₁ b,
        ← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : ZMod ℓ))]
      exact Multiset.mem_add.mpr (Or.inl (Multiset.mem_map.mpr ⟨⟨0, hr_pos⟩,
        Finset.mem_val.mpr (Finset.mem_univ _), rfl⟩))
    obtain ⟨idx, _, hidx⟩ := Multiset.mem_map.mp hmem; rw [← hidx]
    exact (hGR.eigenvalues₀_antitone (Nat.zero_le _)).trans_eq
      ((singularValue_sq_eq_eigenvalues₀ _ hN_pos).symm.trans
        (singularValue_zero_toRealMatrix_sq hreg))
  · let hS := Matrix.isSymmetric_toEuclideanLin_iff.mpr hM0
    let hn := finrank_euclideanSpace (𝕜 := ℂ) (ι := Fin r₁)
    let e := hS.eigenvectorBasis hn
    have hev : hS.eigenvalues hn = hM0.eigenvalues₀ := rfl
    have heb : hS.eigenvectorBasis hn = e := rfl
    let u1 : EuclideanSpace ℂ (Fin r₁) := WithLp.toLp 2 fun _ : Fin r₁ ↦ (Real.sqrt r₁ : ℂ)⁻¹
    have hr_real : (0 : ℝ) < (r₁ : ℝ) := Nat.cast_pos.mpr (NeZero.pos r₁)
    have hu1_norm : ‖u1‖ ^ 2 = 1 := by
      rw [EuclideanSpace.norm_sq_eq]
      simp only [u1, norm_inv, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (Real.sqrt_nonneg _), Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, inv_pow, Real.sq_sqrt hr_real.le]
      exact mul_inv_cancel₀ hr_real.ne'
    have hu1_n : ‖u1‖ = 1 :=
      (sq_eq_one_iff.mp hu1_norm).resolve_right (by linarith [norm_nonneg u1])
    have hu1_eig : (qcGhpFourierGram H₁ b 0).toEuclideanLin u1 =
        (((γ : ℝ) * (k : ℝ) : ℝ) : ℂ) • u1 := by
      have hm := qcGhpFourierGram_zero_mulVec_one hreg
      ext i; rw [toEuclideanLin_coord_aux, Matrix.mulVec, dotProduct]
      have hi := congrFun hm i
      simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul] at hi
      simp only [u1, PiLp.smul_apply, smul_eq_mul]
      have hfactor : ∑ x : Fin r₁, qcGhpFourierGram H₁ b 0 i x * (Real.sqrt r₁ : ℂ)⁻¹ =
          (Real.sqrt r₁ : ℂ)⁻¹ * ∑ x : Fin r₁, qcGhpFourierGram H₁ b 0 i x * 1 := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun x _ ↦ by ring
      rw [hfactor, hi]; push_cast; ring
    have hre1 : RCLike.re ⟪(qcGhpFourierGram H₁ b 0).toEuclideanLin u1, u1⟫_ℂ =
        (γ : ℝ) * (k : ℝ) := by
      rw [hu1_eig, inner_smul_left, Complex.conj_ofReal]; simp [hu1_n]
    have hre2 := hS.re_inner_apply_self_eq_sum_eigenvalues_mul_sq hn u1
    rw [hre1, hev, heb] at hre2
    have hsum_le : ∑ i : Fin (Fintype.card (Fin r₁)), hM0.eigenvalues₀ i * ‖e.repr u1 i‖ ^ 2 ≤
        hM0.eigenvalues₀ ⟨0, hr_pos⟩ * ∑ i : Fin (Fintype.card (Fin r₁)), ‖e.repr u1 i‖ ^ 2 := by
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun i _ ↦
        mul_le_mul_of_nonneg_right (hM0.eigenvalues₀_antitone (Nat.zero_le _)) (sq_nonneg _)
    have hnorm_repr : ∑ i : Fin (Fintype.card (Fin r₁)), ‖e.repr u1 i‖ ^ 2 = 1 := by
      rw [← EuclideanSpace.norm_sq_eq, e.repr.norm_map, hu1_norm]
    rw [hnorm_repr, mul_one] at hsum_le; linarith [hre2, hsum_le]

private lemma eigenvalues₀_le_one_of_mem_erase {n : ℕ} {f : Fin n → ℝ} (hf : Antitone f)
    (h0 : 0 < n) (h1 : 1 < n) {idx : Fin n} (hidx : idx ∈ (Finset.univ.erase ⟨0, h0⟩).val) :
    f idx ≤ f ⟨1, h1⟩ := by
  have hne : idx ≠ ⟨0, h0⟩ := (Finset.mem_erase.mp (Finset.mem_val.mp hidx)).1
  exact hf (by change 1 ≤ idx.val; have hv : idx.val ≠ 0 := fun h ↦ hne (Fin.ext h); omega)

/-- For any `(γ, k)`-regular QC-GHP parity-check matrix `qcGhpHX H₁ b` with `[NeZero r₁]` and
`[NeZero ℓ]`, `σ₂(H_X)² = max(λ₂(M_0), max_{j ≠ 0} λ_max(M_j))`. -/
theorem qcGhp_singularValue_one_sq {r₁ n₁ ℓ : ℕ} [NeZero r₁] [NeZero ℓ]
    {H₁ : Matrix (Fin r₁) (Fin n₁) (AddMonoidAlgebra (ZMod 2) (ZMod ℓ))}
    {b : AddMonoidAlgebra (ZMod 2) (ZMod ℓ)} {γ k : ℕ}
    (hreg : IsRegularParityCheck (qcGhpHX H₁ b) γ k) :
    ((toRealMatrix (qcGhpHX H₁ b)).singularValue 1) ^ 2 =
      max (secondEigenvalueOrZero (isHermitian_qcGhpFourierGram H₁ b 0))
        (maxNonzeroFourierEigenvalue H₁ b) := by
  have hr_pos : 0 < Fintype.card (Fin r₁) := by simp [NeZero.pos r₁]
  have hN_pos : 0 < Fintype.card (Fin r₁ × ZMod ℓ) := by simp [NeZero.pos r₁, NeZero.pos ℓ]
  let _ : Nonempty (Fin r₁ × ZMod ℓ) := Fintype.card_pos_iff.mp hN_pos
  let hGR := isHermitian_mul_transpose_real (toRealMatrix (qcGhpHX H₁ b))
  let hMj := fun j : ZMod ℓ ↦ isHermitian_qcGhpFourierGram H₁ b j
  have hmult := qcGhp_gram_eigenvalues_multiset_eq H₁ b
  have hlhs_split : Multiset.map hGR.eigenvalues₀ Finset.univ.val =
      ((γ : ℝ) * (k : ℝ)) ::ₘ
        Multiset.map hGR.eigenvalues₀ (Finset.univ.erase ⟨0, hN_pos⟩).val := by
    have h0 : hGR.eigenvalues₀ ⟨0, hN_pos⟩ = (γ : ℝ) * (k : ℝ) :=
      (singularValue_sq_eq_eigenvalues₀ _ hN_pos).symm.trans
        (singularValue_zero_toRealMatrix_sq hreg)
    have hu : (Finset.univ : Finset (Fin (Fintype.card (Fin r₁ × ZMod ℓ)))).val =
        ⟨0, hN_pos⟩ ::ₘ (Finset.univ.erase ⟨0, hN_pos⟩).val := by
      rw [Finset.erase_val, Multiset.cons_erase (Finset.mem_val.mpr (Finset.mem_univ _))]
    rw [hu, Multiset.map_cons, h0]
  have hrhs_split : (∑ j : ZMod ℓ, Multiset.map (hMj j).eigenvalues₀ Finset.univ.val) =
      ((γ : ℝ) * (k : ℝ)) ::ₘ
        (Multiset.map (hMj 0).eigenvalues₀ (Finset.univ.erase ⟨0, hr_pos⟩).val +
          ∑ j ∈ Finset.univ.erase (0 : ZMod ℓ),
            Multiset.map (hMj j).eigenvalues₀ Finset.univ.val) := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : ZMod ℓ))]
    have hu : (Finset.univ : Finset (Fin (Fintype.card (Fin r₁)))).val =
        ⟨0, hr_pos⟩ ::ₘ (Finset.univ.erase ⟨0, hr_pos⟩).val := by
      rw [Finset.erase_val, Multiset.cons_erase (Finset.mem_val.mpr (Finset.mem_univ _))]
    rw [hu, Multiset.map_cons, qcGhpFourierGram_zero_max_eigenvalue hreg, Multiset.cons_add]
  have htail : Multiset.map hGR.eigenvalues₀ (Finset.univ.erase ⟨0, hN_pos⟩).val =
      Multiset.map (hMj 0).eigenvalues₀ (Finset.univ.erase ⟨0, hr_pos⟩).val +
        ∑ j ∈ Finset.univ.erase (0 : ZMod ℓ),
          Multiset.map (hMj j).eigenvalues₀ Finset.univ.val := by
    rwa [hlhs_split, hrhs_split, Multiset.cons_inj_right] at hmult
  by_cases hN1 : Fintype.card (Fin r₁ × ZMod ℓ) ≤ 1
  · have hsig0 : (toRealMatrix (qcGhpHX H₁ b)).singularValue 1 = 0 :=
      singularValue_eq_zero_of_card_le_left _ hN1
    have hr1 : ¬ (1 < Fintype.card (Fin r₁)) := by
      simp only [Fintype.card_prod, Fintype.card_fin, ZMod.card] at hN1 ⊢
      have := NeZero.pos ℓ; intro hgt; nlinarith
    have hℓ1 : ¬ (Finset.univ.erase (0 : ZMod ℓ)).Nonempty := by
      simp only [Fintype.card_prod, Fintype.card_fin, ZMod.card] at hN1
      have hℓ_eq : ℓ = 1 := Nat.le_antisymm (by have := NeZero.pos r₁; nlinarith) (NeZero.pos ℓ)
      subst hℓ_eq; rintro ⟨j, hj⟩; exact (Finset.mem_erase.mp hj).1 (Subsingleton.elim j 0)
    rw [hsig0, zero_pow two_ne_zero, secondEigenvalueOrZero_def, maxNonzeroFourierEigenvalue_def]
    split_ifs; exact (max_self 0).symm
  · push Not at hN1; rw [singularValue_sq_eq_eigenvalues₀ _ hN1]; apply le_antisymm
    · have hne10 : (⟨1, hN1⟩ : Fin (Fintype.card (Fin r₁ × ZMod ℓ))) ≠ ⟨0, hN_pos⟩ :=
        Fin.ne_of_val_ne (by simp)
      have hmem : hGR.eigenvalues₀ ⟨1, hN1⟩ ∈
          Multiset.map hGR.eigenvalues₀ (Finset.univ.erase ⟨0, hN_pos⟩).val :=
        Multiset.mem_map.mpr ⟨⟨1, hN1⟩,
          Finset.mem_val.mpr (Finset.mem_erase.mpr ⟨hne10, Finset.mem_univ _⟩), rfl⟩
      rw [htail, Multiset.mem_add] at hmem
      rcases hmem with hm0 | hmj
      · obtain ⟨i, hi, heq⟩ := Multiset.mem_map.mp hm0
        have hi0 : i ≠ ⟨0, hr_pos⟩ := (Finset.mem_erase.mp (Finset.mem_val.mp hi)).1
        have hr1 : 1 < Fintype.card (Fin r₁) := by
          have hne : i.val ≠ 0 := fun h ↦ hi0 (Fin.ext h); omega
        refine le_max_of_le_left ?_; rw [secondEigenvalueOrZero_def]; split_ifs; rw [← heq]
        exact eigenvalues₀_le_one_of_mem_erase (hMj 0).eigenvalues₀_antitone hr_pos hr1 hi
      · rw [Multiset.mem_sum] at hmj; obtain ⟨j, hj_mem, hmem_j⟩ := hmj
        obtain ⟨i, _, heq⟩ := Multiset.mem_map.mp hmem_j
        have hne_er : (Finset.univ.erase (0 : ZMod ℓ)).Nonempty := ⟨j, hj_mem⟩
        refine le_max_of_le_right ?_; rw [maxNonzeroFourierEigenvalue_def]; split_ifs; rw [← heq]
        have hle0 : (hMj j).eigenvalues₀ i ≤ maxEigenvalueOrZero (hMj j) := by
          rw [maxEigenvalueOrZero_def]; split_ifs
          exact (hMj j).eigenvalues₀_antitone (Nat.zero_le _)
        exact hle0.trans (Finset.le_sup' (f := fun j ↦ maxEigenvalueOrZero (hMj j)) hj_mem)
    · apply max_le
      · rw [secondEigenvalueOrZero_def]; split_ifs with hr1
        · have hne10 : (⟨1, hr1⟩ : Fin (Fintype.card (Fin r₁))) ≠ ⟨0, hr_pos⟩ :=
            Fin.ne_of_val_ne (by simp)
          have hmem : (hMj 0).eigenvalues₀ ⟨1, hr1⟩ ∈
              Multiset.map hGR.eigenvalues₀ (Finset.univ.erase ⟨0, hN_pos⟩).val := by
            rw [htail]
            exact Multiset.mem_add.mpr (Or.inl (Multiset.mem_map.mpr ⟨⟨1, hr1⟩,
              Finset.mem_val.mpr (Finset.mem_erase.mpr ⟨hne10, Finset.mem_univ _⟩), rfl⟩))
          obtain ⟨idx, hidx, heq⟩ := Multiset.mem_map.mp hmem; rw [← heq]
          exact eigenvalues₀_le_one_of_mem_erase hGR.eigenvalues₀_antitone hN_pos hN1 hidx
        · rw [← singularValue_sq_eq_eigenvalues₀ _ hN1]; positivity
      · rw [maxNonzeroFourierEigenvalue_def]; split_ifs with hne_er
        · refine Finset.sup'_le hne_er _ fun j hj ↦ ?_
          rw [maxEigenvalueOrZero_def]; split_ifs
          have hmem : (hMj j).eigenvalues₀ ⟨0, hr_pos⟩ ∈
              Multiset.map hGR.eigenvalues₀ (Finset.univ.erase ⟨0, hN_pos⟩).val := by
            rw [htail, ← Finset.add_sum_erase _ _ hj]
            exact Multiset.mem_add.mpr (Or.inr (Multiset.mem_add.mpr (Or.inl
              (Multiset.mem_map.mpr ⟨⟨0, hr_pos⟩, Finset.mem_val.mpr (Finset.mem_univ _), rfl⟩))))
          obtain ⟨idx, hidx, heq⟩ := Multiset.mem_map.mp hmem; rw [← heq]
          exact eigenvalues₀_le_one_of_mem_erase hGR.eigenvalues₀_antitone hN_pos hN1 hidx
        · rw [← singularValue_sq_eq_eigenvalues₀ _ hN1]; positivity

/-- For `2 ≤ r₁` and `2 ≤ ℓ`, any `(γ, k)`-regular QC-GHP parity-check matrix satisfies
`σ₂(H_X)² = max(λ₂(M_0), sup'_{j ≠ 0} λ_max(M_j))`. -/
theorem qcGhp_singularValue_one_sq_of_two_le {r₁ n₁ ℓ : ℕ} [NeZero r₁] [NeZero ℓ]
    (hr : 2 ≤ r₁) (hℓ : 2 ≤ ℓ)
    {H₁ : Matrix (Fin r₁) (Fin n₁) (AddMonoidAlgebra (ZMod 2) (ZMod ℓ))}
    {b : AddMonoidAlgebra (ZMod 2) (ZMod ℓ)} {γ k : ℕ}
    (hreg : IsRegularParityCheck (qcGhpHX H₁ b) γ k) :
    ((toRealMatrix (qcGhpHX H₁ b)).singularValue 1) ^ 2 =
      max ((isHermitian_qcGhpFourierGram H₁ b 0).eigenvalues₀ ⟨1, by simp; omega⟩)
        ((Finset.univ.erase (0 : ZMod ℓ)).sup'
          (by
            have : Fact (1 < ℓ) := ⟨hℓ⟩
            exact ⟨1, Finset.mem_erase.mpr ⟨one_ne_zero, mem_univ _⟩⟩)
          fun j ↦ (isHermitian_qcGhpFourierGram H₁ b j).eigenvalues₀ ⟨0, by simp; omega⟩) := by
  have h_erase : (Finset.univ.erase (0 : ZMod ℓ)).Nonempty := by
    have : Fact (1 < ℓ) := ⟨hℓ⟩; exact ⟨1, Finset.mem_erase.mpr ⟨one_ne_zero, Finset.mem_univ _⟩⟩
  rw [qcGhp_singularValue_one_sq hreg]
  have hr1 : 1 < Fintype.card (Fin r₁) := by simp; omega
  have hr0 : 0 < Fintype.card (Fin r₁) := by simp; omega
  congr 1
  · rw [secondEigenvalueOrZero_def]; split_ifs; rfl
  · rw [maxNonzeroFourierEigenvalue_def]; split_ifs
    refine Finset.sup'_congr h_erase rfl fun j _ ↦ ?_
    rw [maxEigenvalueOrZero_def]; split_ifs; rfl

private lemma eigenvalues₀_fin1_eq_re {M : Matrix (Fin 1) (Fin 1) ℂ} (hM : M.IsHermitian) :
    hM.eigenvalues₀ ⟨0, by simp⟩ = Complex.re (M 0 0) := by
  have htr := hM.trace_pow_eq_sum_eigenvalues_pow 1
  simp only [pow_one, Matrix.trace, Matrix.diag_apply, Fin.sum_univ_one] at htr
  have hev : hM.eigenvalues 0 = hM.eigenvalues₀ ⟨0, by simp⟩ := by
    have h := hM.eigenvalues_apply_equivOfCardEq ⟨0, by simp⟩
    have he0 : Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin 1))) ⟨0, by simp⟩ =
        (0 : Fin 1) := Subsingleton.elim _ _
    rwa [he0] at h
  rw [hev] at htr; simpa using (congrArg Complex.re htr).symm

/-- For a generalized-bicycle parity-check matrix `gbHX Sa Sb` with `2 ≤ ℓ` and `#Sa = #Sb = γ`,
`σ₂(gbHX Sa Sb)² = max_{j ≠ 0} (|a(ω^j)|² + |b(ω^j)|²)`. -/
theorem gb_singularValue_one_sq {ℓ : ℕ} [NeZero ℓ] (hℓ : 2 ≤ ℓ)
    {Sa Sb : Finset (ZMod ℓ)} {γ : ℕ} (ha : Sa.card = γ) (hb : Sb.card = γ) :
    ((toRealMatrix (gbHX Sa Sb)).singularValue 1) ^ 2 =
      (Finset.univ.erase (0 : ZMod ℓ)).sup'
        (by
          have : Fact (1 < ℓ) := ⟨hℓ⟩
          exact ⟨1, Finset.mem_erase.mpr ⟨one_ne_zero, mem_univ _⟩⟩)
        fun j ↦ ‖fourierEvalPoly (gbPoly Sa) j‖ ^ 2 + ‖fourierEvalPoly (gbPoly Sb) j‖ ^ 2 := by
  have h_erase : (Finset.univ.erase (0 : ZMod ℓ)).Nonempty := by
    have : Fact (1 < ℓ) := ⟨hℓ⟩; exact ⟨1, Finset.mem_erase.mpr ⟨one_ne_zero, Finset.mem_univ _⟩⟩
  let H₁ : Matrix (Fin 1) (Fin 1) (AddMonoidAlgebra (ZMod 2) (ZMod ℓ)) :=
    Matrix.of fun _ _ ↦ gbPoly Sa
  let b' := groupRingInvolution (gbPoly Sb)
  let eL : ZMod ℓ ≃ Fin 1 × ZMod ℓ :=
    { toFun := fun g ↦ (0, g), invFun := fun p ↦ p.2,
      left_inv := fun _ ↦ rfl, right_inv := fun ⟨i, _⟩ ↦ by fin_cases i; rfl }
  let eR : ZMod ℓ ⊕ ZMod ℓ ≃ (Fin 1 × ZMod ℓ) ⊕ (Fin 1 × ZMod ℓ) := Equiv.sumCongr eL eL
  have hreal : toRealMatrix (gbHX Sa Sb) = (toRealMatrix (qcGhpHX H₁ b')).submatrix eL eR := by
    ext g (h | h) <;> simp [toRealMatrix_apply, gbHX_eq_submatrix_qcGhpHX Sa Sb, H₁, b', eL, eR]
  have hgram : toRealMatrix (gbHX Sa Sb) * (toRealMatrix (gbHX Sa Sb))ᵀ =
      Matrix.reindex eL.symm eL.symm
        (toRealMatrix (qcGhpHX H₁ b') * (toRealMatrix (qcGhpHX H₁ b'))ᵀ) := by
    rw [hreal]; ext g g'
    simp only [Matrix.mul_apply, Matrix.submatrix_apply, Matrix.transpose_apply,
      Matrix.reindex_apply]
    exact Equiv.sum_comp eR
      (fun x ↦ toRealMatrix (qcGhpHX H₁ b') (eL g) x * toRealMatrix (qcGhpHX H₁ b') (eL g') x)
  have h1_gb : 1 < Fintype.card (ZMod ℓ) := by simp [ZMod.card]; omega
  have h1_qc : 1 < Fintype.card (Fin 1 × ZMod ℓ) := by simp [ZMod.card]; omega
  have hsig_eq : ((toRealMatrix (gbHX Sa Sb)).singularValue 1) ^ 2 =
      ((toRealMatrix (qcGhpHX H₁ b')).singularValue 1) ^ 2 := by
    rw [singularValue_sq_eq_eigenvalues₀ _ h1_gb, singularValue_sq_eq_eigenvalues₀ _ h1_qc]
    let hG1 := isHermitian_mul_transpose_real (toRealMatrix (gbHX Sa Sb))
    let hG2 := isHermitian_mul_transpose_real (toRealMatrix (qcGhpHX H₁ b'))
    have hcp : (toRealMatrix (gbHX Sa Sb) * (toRealMatrix (gbHX Sa Sb))ᵀ).charpoly =
        (toRealMatrix (qcGhpHX H₁ b') * (toRealMatrix (qcGhpHX H₁ b'))ᵀ).charpoly := by
      rw [hgram, Matrix.charpoly_reindex]
    have hsort1 := hG1.sort_roots_charpoly_eq_eigenvalues₀
    rw [hcp, hG2.sort_roots_charpoly_eq_eigenvalues₀] at hsort1
    have hget := congrArg (fun L : List ℝ ↦ L[1]?) hsort1
    rw [List.getElem?_ofFn, List.getElem?_ofFn] at hget
    simp only [h1_gb, h1_qc, ↓reduceDIte, Option.some.injEq] at hget; exact hget.symm
  have hb'_wt : groupRingWeight b' = γ := by
    rw [groupRingWeight_def, ← hb]
    refine Finset.card_bij (fun g _ ↦ -g)
      (fun g hg ↦ by
        rw [Finsupp.mem_support_iff, groupRingInvolution_coeff, gbPoly_coeff] at hg
        by_cases hm : -g ∈ Sb <;> simp [hm] at hg ⊢)
      (fun g₁ _ g₂ _ heq ↦ neg_inj.mp heq) fun s hs ↦
      ⟨-s, Finsupp.mem_support_iff.mpr (by
        rw [groupRingInvolution_coeff, neg_neg, gbPoly_coeff]; simp [hs]), neg_neg s⟩
  have hreg_qc : IsRegularParityCheck (qcGhpHX H₁ b') γ (γ + γ) :=
    isRegularParityCheck_qcGhpHX (fun j ↦ by fin_cases j; simp [H₁, ha])
      (fun i ↦ by fin_cases i; simp [H₁, ha]) hb'_wt
  rw [hsig_eq, qcGhp_singularValue_one_sq hreg_qc]
  have hr1_not : ¬ (1 < Fintype.card (Fin 1)) := by simp
  have hr0 : 0 < Fintype.card (Fin 1) := by simp
  have hval : ∀ j : ZMod ℓ, maxEigenvalueOrZero (isHermitian_qcGhpFourierGram H₁ b' j) =
      ‖fourierEvalPoly (gbPoly Sa) j‖ ^ 2 + ‖fourierEvalPoly (gbPoly Sb) j‖ ^ 2 := fun j ↦ by
    rw [maxEigenvalueOrZero_def]; split_ifs; rw [eigenvalues₀_fin1_eq_re]
    have hb'_norm : ‖fourierEvalPoly b' j‖ = ‖fourierEvalPoly (gbPoly Sb) j‖ := by
      rw [fourierEvalPoly_involution, norm_star]
    simp only [qcGhpFourierGram_def, Matrix.add_apply, Matrix.mul_apply,
      Matrix.conjTranspose_apply, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one,
      Fin.sum_univ_one, fourierEvalMat_apply, H₁, Matrix.of_apply, hb'_norm]
    rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    simp only [Complex.add_re, Complex.ofReal_re]
  rw [secondEigenvalueOrZero_def, maxNonzeroFourierEigenvalue_def]; split_ifs
  rcases id h_erase with ⟨j₀, hj₀⟩
  have h0_le : 0 ≤ (Finset.univ.erase (0 : ZMod ℓ)).sup' h_erase fun j ↦
      maxEigenvalueOrZero (isHermitian_qcGhpFourierGram H₁ b' j) := by
    have hj₀_nonneg : 0 ≤ maxEigenvalueOrZero (isHermitian_qcGhpFourierGram H₁ b' j₀) := by
      rw [hval j₀]; positivity
    exact hj₀_nonneg.trans (Finset.le_sup'
      (f := fun j : ZMod ℓ ↦ maxEigenvalueOrZero (isHermitian_qcGhpFourierGram H₁ b' j)) hj₀)
  rw [max_eq_right h0_le]; exact Finset.sup'_congr h_erase rfl fun j _ ↦ hval j

end DFTSingularValue

/-! ### 3. Stopping-Set Spectral Bound and Cardinality Dichotomy -/

section StoppingSpectralBound

variable {W V : Type*}

/-- Right-hand constant `C = (σ₂(H) |W| / γ)²` in the stopping-set spectral inequality. -/
noncomputable def stoppingSpectralConst [Fintype W] [Fintype V] [DecidableEq V]
    (H : Matrix W V (ZMod 2)) (γ : ℕ) : ℝ :=
  ((toRealMatrix H).singularValue 1 * (Fintype.card W : ℝ) / (γ : ℝ)) ^ 2

theorem stoppingSpectralConst_def [Fintype W] [Fintype V] [DecidableEq V]
    (H : Matrix W V (ZMod 2)) (γ : ℕ) :
    stoppingSpectralConst H γ =
      ((toRealMatrix H).singularValue 1 * (Fintype.card W : ℝ) / (γ : ℝ)) ^ 2 := by rfl

/-- Lower quadratic root `a_- = (|W| - √(|W|² - 2 γ C)) / γ` of `a (|W| - a γ / 2) = C`. -/
noncomputable def stoppingLowerRoot [Fintype W] [Fintype V] [DecidableEq V]
    (H : Matrix W V (ZMod 2)) (γ : ℕ) : ℝ :=
  ((Fintype.card W : ℝ) -
      Real.sqrt ((Fintype.card W : ℝ) ^ 2 - 2 * (γ : ℝ) * stoppingSpectralConst H γ)) / (γ : ℝ)

theorem stoppingLowerRoot_def [Fintype W] [Fintype V] [DecidableEq V]
    (H : Matrix W V (ZMod 2)) (γ : ℕ) :
    stoppingLowerRoot H γ =
      ((Fintype.card W : ℝ) -
        Real.sqrt ((Fintype.card W : ℝ) ^ 2 - 2 * (γ : ℝ) * stoppingSpectralConst H γ)) /
        (γ : ℝ) := by rfl

/-- Upper quadratic root `a_+ = (|W| + √(|W|² - 2 γ C)) / γ` of `a (|W| - a γ / 2) = C`. -/
noncomputable def stoppingUpperRoot [Fintype W] [Fintype V] [DecidableEq V]
    (H : Matrix W V (ZMod 2)) (γ : ℕ) : ℝ :=
  ((Fintype.card W : ℝ) +
      Real.sqrt ((Fintype.card W : ℝ) ^ 2 - 2 * (γ : ℝ) * stoppingSpectralConst H γ)) / (γ : ℝ)

theorem stoppingUpperRoot_def [Fintype W] [Fintype V] [DecidableEq V]
    (H : Matrix W V (ZMod 2)) (γ : ℕ) :
    stoppingUpperRoot H γ =
      ((Fintype.card W : ℝ) +
        Real.sqrt ((Fintype.card W : ℝ) ^ 2 - 2 * (γ : ℝ) * stoppingSpectralConst H γ)) /
        (γ : ℝ) := by rfl

/-- For any `(γ, k)`-regular parity-check matrix `H` with `0 < γ`, every nonempty stopping set `S`
satisfies `|S| (|W| - |S| γ / 2) ≤ (σ₂(H) |W| / γ)²`. -/
theorem stoppingSet_spectral_bound [Fintype W] [Fintype V] [DecidableEq V]
    {H : Matrix W V (ZMod 2)} {γ k : ℕ} (hreg : IsRegularParityCheck H γ k) (hγ : 0 < γ)
    {S : Finset V} (hSne : S.Nonempty) (hS : IsStoppingSet (tannerGraph H) S) :
    (S.card : ℝ) * ((Fintype.card W : ℝ) - (S.card : ℝ) * (γ : ℝ) / 2) ≤
      ((toRealMatrix H).singularValue 1 * (Fintype.card W : ℝ) / (γ : ℝ)) ^ 2 := by
  classical
  have ha_pos : (0 : ℝ) < S.card := Nat.cast_pos.mpr hSne.card_pos
  obtain ⟨v₀, _⟩ := hSne
  have hW_pos_nat : 0 < Fintype.card W := by
    have hcol : 0 < (Finset.univ.filter fun c : W ↦ H c v₀ ≠ 0).card := by
      rw [← colWeight_def, colWeight_of_reg hreg v₀]; exact hγ
    obtain ⟨c₀, _⟩ := Finset.card_pos.mp hcol; exact Fintype.card_pos_iff.mpr ⟨c₀⟩
  have hm_pos : (0 : ℝ) < Fintype.card W := Nat.cast_pos.mpr hW_pos_nat
  have hγ_pos : (0 : ℝ) < γ := Nat.cast_pos.mpr hγ
  let N := checkNeighborhood (tannerGraph H) S; let T : Finset W := Finset.univ \ N
  have hdeg : ∀ v ∈ S,
      (Finset.univ.filter fun c : W ↦ (tannerGraph H).Adj (.inl v) (.inr c)).card = γ := by
    intro v _
    have hf : (Finset.univ.filter fun c : W ↦ (tannerGraph H).Adj (.inl v) (.inr c)) =
        (Finset.univ.filter fun c : W ↦ H c v ≠ 0) := by ext c; simp [zmodTwo_ne_zero_iff_one]
    rw [hf, ← colWeight_def, colWeight_of_reg hreg v]
  have hN_bound : 2 * (N.card : ℝ) ≤ (S.card : ℝ) * (γ : ℝ) := by
    exact_mod_cast two_mul_card_checkNeighborhood_le_of_isStoppingSet (tannerGraph H) hS hdeg
  have hT_card : (Fintype.card W : ℝ) - (S.card : ℝ) * (γ : ℝ) / 2 ≤ (T.card : ℝ) := by
    have hsdiff : T.card + N.card = Fintype.card W := by
      simpa [T, Finset.inter_univ] using Finset.card_sdiff_add_card_eq_card (Finset.subset_univ N)
    have hcast : (T.card : ℝ) + (N.card : ℝ) = (Fintype.card W : ℝ) := by exact_mod_cast hsdiff
    linarith
  rcases Nat.eq_zero_or_pos T.card with hT0 | hT_pos
  · have hT0' : (T.card : ℝ) = 0 := by exact_mod_cast hT0
    exact (mul_nonpos_of_nonneg_of_nonpos ha_pos.le (by linarith)).trans (sq_nonneg _)
  · have ht_pos : (0 : ℝ) < T.card := Nat.cast_pos.mpr hT_pos
    have heml := bipartite_expander_mixing_lemma hreg S T
    rw [edgeCountBetween_compl_checkNeighborhood_eq_zero, Nat.cast_zero, zero_sub, abs_neg] at heml
    have hpos_lhs : 0 ≤ (γ : ℝ) * (S.card : ℝ) * (T.card : ℝ) / (Fintype.card W : ℝ) := by
      positivity
    rw [abs_of_nonneg hpos_lhs] at heml
    have hsq := pow_le_pow_left₀ hpos_lhs heml 2
    rw [mul_pow, Real.sq_sqrt (by positivity)] at hsq
    have hrew : ((γ : ℝ) * (S.card : ℝ) * (T.card : ℝ) / (Fintype.card W : ℝ)) ^ 2 =
        ((S.card : ℝ) * (T.card : ℝ)) *
          (((S.card : ℝ) * (T.card : ℝ)) * ((γ : ℝ) / (Fintype.card W : ℝ)) ^ 2) := by
      field_simp [hm_pos.ne']
    rw [hrew] at hsq
    have hcancel : ((S.card : ℝ) * (T.card : ℝ)) * ((γ : ℝ) / (Fintype.card W : ℝ)) ^ 2 ≤
        (toRealMatrix H).singularValue 1 ^ 2 :=
      le_of_mul_le_mul_left (by linarith) (mul_pos ha_pos ht_pos)
    have hmul := mul_le_mul_of_nonneg_right hcancel (sq_nonneg ((Fintype.card W : ℝ) / (γ : ℝ)))
    have haT_bound : (S.card : ℝ) * (T.card : ℝ) ≤
        ((toRealMatrix H).singularValue 1 * (Fintype.card W : ℝ) / (γ : ℝ)) ^ 2 := by
      have hl : ((S.card : ℝ) * (T.card : ℝ)) * ((γ : ℝ) / (Fintype.card W : ℝ)) ^ 2 *
          ((Fintype.card W : ℝ) / (γ : ℝ)) ^ 2 = (S.card : ℝ) * (T.card : ℝ) := by
        field_simp [hm_pos.ne', hγ_pos.ne']
      have hr : (toRealMatrix H).singularValue 1 ^ 2 * ((Fintype.card W : ℝ) / (γ : ℝ)) ^ 2 =
          ((toRealMatrix H).singularValue 1 * (Fintype.card W : ℝ) / (γ : ℝ)) ^ 2 := by
        field_simp [hγ_pos.ne']
      rwa [hl, hr] at hmul
    exact (mul_le_mul_of_nonneg_left hT_card ha_pos.le).trans haT_bound

/-- For any `(γ, k)`-regular QC-GHP code over `ZMod ℓ` with `0 < γ` and `m = r₁ * ℓ` check nodes,
every nonempty stopping set `S` satisfies
`|S| * (r₁ * ℓ - |S| * γ / 2) ≤ (σ₂(H_X) * (r₁ * ℓ) / γ)²`. -/
theorem qcGhp_stoppingSet_spectral_bound {r₁ n₁ ℓ : ℕ} [NeZero ℓ]
    {H₁ : Matrix (Fin r₁) (Fin n₁) (AddMonoidAlgebra (ZMod 2) (ZMod ℓ))}
    {b : AddMonoidAlgebra (ZMod 2) (ZMod ℓ)} {γ k : ℕ}
    (hreg : IsRegularParityCheck (qcGhpHX H₁ b) γ k) (hγ : 0 < γ)
    {S : Finset ((Fin n₁ × ZMod ℓ) ⊕ (Fin r₁ × ZMod ℓ))}
    (hSne : S.Nonempty) (hS : IsStoppingSet (tannerGraph (qcGhpHX H₁ b)) S) :
    (S.card : ℝ) * (((r₁ * ℓ : ℕ) : ℝ) - (S.card : ℝ) * (γ : ℝ) / 2) ≤
      ((toRealMatrix (qcGhpHX H₁ b)).singularValue 1 * ((r₁ * ℓ : ℕ) : ℝ) / (γ : ℝ)) ^ 2 := by
  have hcard : Fintype.card (Fin r₁ × ZMod ℓ) = r₁ * ℓ := by simp [ZMod.card]
  simpa [hcard] using stoppingSet_spectral_bound hreg hγ hSne hS

private lemma stoppingDiscriminant_eq [Fintype W] [Fintype V] [DecidableEq V]
    (H : Matrix W V (ZMod 2)) {γ : ℕ} (hγ : 0 < γ) :
    (Fintype.card W : ℝ) ^ 2 - 2 * (γ : ℝ) * stoppingSpectralConst H γ =
      (2 * (Fintype.card W : ℝ) ^ 2 / (γ : ℝ)) *
        ((γ : ℝ) / 2 - (toRealMatrix H).singularValue 1 ^ 2) := by
  rw [stoppingSpectralConst_def]; field_simp [Nat.cast_ne_zero.mpr hγ.ne']

private lemma stopping_quadratic_complete_sq [Fintype W] [Fintype V] [DecidableEq V]
    (H : Matrix W V (ZMod 2)) {γ : ℕ} (hγ : 0 < γ) (a : ℝ) :
    a * ((Fintype.card W : ℝ) - a * (γ : ℝ) / 2) - stoppingSpectralConst H γ =
      ((Fintype.card W : ℝ) ^ 2 - 2 * (γ : ℝ) * stoppingSpectralConst H γ) / (2 * (γ : ℝ)) -
        ((γ : ℝ) / 2) * (a - (Fintype.card W : ℝ) / (γ : ℝ)) ^ 2 := by
  field_simp [Nat.cast_ne_zero.mpr hγ.ne']; ring

/-- On nonempty `W` with `0 < γ`, the discriminant `|W|² - 2 γ C` is strictly positive iff
`σ₂(H)² < γ / 2`. -/
theorem stoppingDiscriminant_pos_iff [Fintype W] [Fintype V] [DecidableEq V] [Nonempty W]
    (H : Matrix W V (ZMod 2)) {γ : ℕ} (hγ : 0 < γ) :
    0 < (Fintype.card W : ℝ) ^ 2 - 2 * (γ : ℝ) * stoppingSpectralConst H γ ↔
      (toRealMatrix H).singularValue 1 ^ 2 < (γ : ℝ) / 2 := by
  rw [stoppingDiscriminant_eq H hγ]
  have hm_pos : (0 : ℝ) < Fintype.card W := Nat.cast_pos.mpr Fintype.card_pos
  have hγ_pos : (0 : ℝ) < γ := Nat.cast_pos.mpr hγ
  rw [mul_pos_iff_of_pos_left (by positivity : 0 < 2 * (Fintype.card W : ℝ) ^ 2 / (γ : ℝ)),
    sub_pos]

/-- When `γ / 2 ≤ σ₂(H)²` and `0 < γ`, the quadratic inequality `a (|W| - a γ / 2) ≤ C` holds for
every `a : ℝ`. -/
theorem stopping_quadratic_uninformative_of_ge [Fintype W] [Fintype V] [DecidableEq V]
    (H : Matrix W V (ZMod 2)) {γ : ℕ} (hγ : 0 < γ)
    (hge : (γ : ℝ) / 2 ≤ (toRealMatrix H).singularValue 1 ^ 2) (a : ℝ) :
    a * ((Fintype.card W : ℝ) - a * (γ : ℝ) / 2) ≤ stoppingSpectralConst H γ := by
  have hγ_pos : (0 : ℝ) < γ := Nat.cast_pos.mpr hγ
  have hdisc_nonpos : (Fintype.card W : ℝ) ^ 2 - 2 * (γ : ℝ) * stoppingSpectralConst H γ ≤ 0 := by
    rw [stoppingDiscriminant_eq H hγ]
    exact mul_nonpos_of_nonneg_of_nonpos (by positivity) (sub_nonpos.mpr hge)
  have h1 : ((Fintype.card W : ℝ) ^ 2 - 2 * (γ : ℝ) * stoppingSpectralConst H γ) /
      (2 * (γ : ℝ)) ≤ 0 := div_nonpos_of_nonpos_of_nonneg hdisc_nonpos (by positivity)
  have h2 : 0 ≤ ((γ : ℝ) / 2) * (a - (Fintype.card W : ℝ) / (γ : ℝ)) ^ 2 := by positivity
  linarith [stopping_quadratic_complete_sq H hγ a]

/-- When `σ₂(H)² < γ / 2` on nonempty `W` with `0 < γ`, `a (|W| - a γ / 2) ≤ C` iff
`a ≤ a_- ∨ a_+ ≤ a`. -/
theorem stopping_quadratic_le_iff [Fintype W] [Fintype V] [DecidableEq V] [Nonempty W]
    (H : Matrix W V (ZMod 2)) {γ : ℕ} (hγ : 0 < γ)
    (hreg_lt : (toRealMatrix H).singularValue 1 ^ 2 < (γ : ℝ) / 2) (a : ℝ) :
    a * ((Fintype.card W : ℝ) - a * (γ : ℝ) / 2) ≤ stoppingSpectralConst H γ ↔
      a ≤ stoppingLowerRoot H γ ∨ stoppingUpperRoot H γ ≤ a := by
  have hγ_pos : (0 : ℝ) < γ := Nat.cast_pos.mpr hγ
  have hdisc : 0 < (Fintype.card W : ℝ) ^ 2 - 2 * (γ : ℝ) * stoppingSpectralConst H γ :=
    (stoppingDiscriminant_pos_iff H hγ).mpr hreg_lt
  let s := Real.sqrt ((Fintype.card W : ℝ) ^ 2 - 2 * (γ : ℝ) * stoppingSpectralConst H γ)
  have hs_nonneg : 0 ≤ s := Real.sqrt_nonneg _
  have hs_sq : s ^ 2 = (Fintype.card W : ℝ) ^ 2 - 2 * (γ : ℝ) * stoppingSpectralConst H γ :=
    Real.sq_sqrt hdisc.le
  have hcomp := stopping_quadratic_complete_sq H hγ a
  constructor
  · intro hle
    have hdiff : ((Fintype.card W : ℝ) ^ 2 - 2 * (γ : ℝ) * stoppingSpectralConst H γ) /
        (2 * (γ : ℝ)) ≤ ((γ : ℝ) / 2) * (a - (Fintype.card W : ℝ) / (γ : ℝ)) ^ 2 := by linarith
    have hmul := mul_le_mul_of_nonneg_left hdiff (by positivity : 0 ≤ 2 / (γ : ℝ))
    have hsq : (s / (γ : ℝ)) ^ 2 ≤ (a - (Fintype.card W : ℝ) / (γ : ℝ)) ^ 2 := by
      have hl : (2 / (γ : ℝ)) * (((Fintype.card W : ℝ) ^ 2 - 2 * (γ : ℝ) *
          stoppingSpectralConst H γ) / (2 * (γ : ℝ))) = (s / (γ : ℝ)) ^ 2 := by
        rw [div_pow, hs_sq]; field_simp [hγ_pos.ne']
      have hr : (2 / (γ : ℝ)) * (((γ : ℝ) / 2) * (a - (Fintype.card W : ℝ) / (γ : ℝ)) ^ 2) =
          (a - (Fintype.card W : ℝ) / (γ : ℝ)) ^ 2 := by field_simp [hγ_pos.ne']
      rwa [hl, hr] at hmul
    have habs : s / (γ : ℝ) ≤ |a - (Fintype.card W : ℝ) / (γ : ℝ)| := by
      simpa [abs_of_nonneg (div_nonneg hs_nonneg hγ_pos.le)] using sq_le_sq.mp hsq
    rcases le_abs.mp habs with hpos | hneg
    · right; rw [stoppingUpperRoot_def, add_div]; linarith
    · left; rw [stoppingLowerRoot_def, sub_div]; linarith
  · intro hor
    have habs : s / (γ : ℝ) ≤ |a - (Fintype.card W : ℝ) / (γ : ℝ)| := by
      rw [le_abs]; rcases hor with hl | hr
      · right; rw [stoppingLowerRoot_def, sub_div] at hl; linarith
      · left; rw [stoppingUpperRoot_def, add_div] at hr; linarith
    have hsq : (s / (γ : ℝ)) ^ 2 ≤ (a - (Fintype.card W : ℝ) / (γ : ℝ)) ^ 2 :=
      sq_le_sq.mpr (by rwa [abs_of_nonneg (div_nonneg hs_nonneg hγ_pos.le)])
    have hmul := mul_le_mul_of_nonneg_left hsq (by positivity : 0 ≤ (γ : ℝ) / 2)
    have hl : ((γ : ℝ) / 2) * (s / (γ : ℝ)) ^ 2 =
        ((Fintype.card W : ℝ) ^ 2 - 2 * (γ : ℝ) * stoppingSpectralConst H γ) /
          (2 * (γ : ℝ)) := by rw [div_pow, hs_sq]; field_simp [hγ_pos.ne']
    rw [hl] at hmul; linarith

/-- Stopping-set cardinality dichotomy: for a `(γ, k)`-regular parity-check matrix `H` on nonempty
`W` with `0 < γ` and `σ₂(H)² < γ / 2`, we have `0 ≤ a_- < a_+` and every nonempty stopping set `S`
satisfies `|S| ≤ a_-` or `a_+ ≤ |S|`. -/
theorem stoppingSet_card_dichotomy [Fintype W] [Fintype V] [DecidableEq V] [Nonempty W]
    {H : Matrix W V (ZMod 2)} {γ k : ℕ} (hreg : IsRegularParityCheck H γ k) (hγ : 0 < γ)
    (hreg_lt : (toRealMatrix H).singularValue 1 ^ 2 < (γ : ℝ) / 2) :
    0 ≤ stoppingLowerRoot H γ ∧ stoppingLowerRoot H γ < stoppingUpperRoot H γ ∧
      ∀ S : Finset V, S.Nonempty → IsStoppingSet (tannerGraph H) S →
        (S.card : ℝ) ≤ stoppingLowerRoot H γ ∨ stoppingUpperRoot H γ ≤ (S.card : ℝ) := by
  have hγ_pos : (0 : ℝ) < γ := Nat.cast_pos.mpr hγ
  have hsqrt_pos :
      0 < Real.sqrt ((Fintype.card W : ℝ) ^ 2 - 2 * (γ : ℝ) * stoppingSpectralConst H γ) :=
    Real.sqrt_pos.mpr ((stoppingDiscriminant_pos_iff H hγ).mpr hreg_lt)
  have hsqrt_le :
      Real.sqrt ((Fintype.card W : ℝ) ^ 2 - 2 * (γ : ℝ) * stoppingSpectralConst H γ) ≤
        (Fintype.card W : ℝ) :=
    (Real.sqrt_le_sqrt (sub_le_self _ (mul_nonneg (by positivity)
      (by rw [stoppingSpectralConst_def]; positivity)))).trans_eq
      (Real.sqrt_sq (Nat.cast_nonneg _))
  refine ⟨?_, ?_, fun S hSne hS ↦ (stopping_quadratic_le_iff H hγ hreg_lt (S.card : ℝ)).mp
    (stoppingSet_spectral_bound hreg hγ hSne hS)⟩
  · rw [stoppingLowerRoot_def]; exact div_nonneg (sub_nonneg.mpr hsqrt_le) hγ_pos.le
  · rw [stoppingLowerRoot_def, stoppingUpperRoot_def]
    exact div_lt_div_of_pos_right (by linarith) hγ_pos

/-- QC-GHP specialization of the stopping-set cardinality dichotomy when `σ₂(H_X)² < γ / 2`. -/
theorem qcGhp_stoppingSet_card_dichotomy {r₁ n₁ ℓ : ℕ} [NeZero r₁] [NeZero ℓ]
    {H₁ : Matrix (Fin r₁) (Fin n₁) (AddMonoidAlgebra (ZMod 2) (ZMod ℓ))}
    {b : AddMonoidAlgebra (ZMod 2) (ZMod ℓ)} {γ k : ℕ}
    (hreg : IsRegularParityCheck (qcGhpHX H₁ b) γ k) (hγ : 0 < γ)
    (hreg_lt : (toRealMatrix (qcGhpHX H₁ b)).singularValue 1 ^ 2 < (γ : ℝ) / 2)
    {S : Finset ((Fin n₁ × ZMod ℓ) ⊕ (Fin r₁ × ZMod ℓ))}
    (hSne : S.Nonempty) (hS : IsStoppingSet (tannerGraph (qcGhpHX H₁ b)) S) :
    (S.card : ℝ) ≤ stoppingLowerRoot (qcGhpHX H₁ b) γ ∨
      stoppingUpperRoot (qcGhpHX H₁ b) γ ≤ (S.card : ℝ) := by
  let _ : Nonempty (Fin r₁ × ZMod ℓ) := ⟨(⟨0, NeZero.pos r₁⟩, 0)⟩
  exact (stoppingSet_card_dichotomy hreg hγ hreg_lt).2.2 S hSne hS

/-- In any `(γ, k)`-regular parity-check matrix with `2 ≤ k`, `Finset.univ` is a stopping set. -/
theorem isStoppingSet_univ_of_two_le [Fintype W] [Fintype V]
    {H : Matrix W V (ZMod 2)} {γ k : ℕ} (hreg : IsRegularParityCheck H γ k) (hk : 2 ≤ k) :
    IsStoppingSet (tannerGraph H) Finset.univ := by
  rw [isStoppingSet_iff]; intro c _
  have hdeg : checkInducedDeg (tannerGraph H) Finset.univ c = k := by
    rw [checkInducedDeg_def, ← rowWeight_of_reg hreg c, rowWeight_def]
    congr 1; ext v; simp [zmodTwo_ne_zero_iff_one]
  omega

/-- Spectral lower bound on stopping distance: if `σ₂(H)² < γ / 2`, a nonempty stopping set exists,
and every nonempty stopping set has size strictly exceeding `a_-`, then
`a_+ ≤ stoppingDistance (tannerGraph H)`. -/
theorem stoppingUpperRoot_le_stoppingDistance [Fintype W] [Fintype V] [DecidableEq V] [Nonempty W]
    {H : Matrix W V (ZMod 2)} {γ k : ℕ} (hreg : IsRegularParityCheck H γ k) (hγ : 0 < γ)
    (hreg_lt : (toRealMatrix H).singularValue 1 ^ 2 < (γ : ℝ) / 2)
    (hex : ∃ S : Finset V, S.Nonempty ∧ IsStoppingSet (tannerGraph H) S)
    (hexcl : ∀ S : Finset V, S.Nonempty → IsStoppingSet (tannerGraph H) S →
      stoppingLowerRoot H γ < (S.card : ℝ)) :
    stoppingUpperRoot H γ ≤ (stoppingDistance (tannerGraph H) : ℝ) := by
  obtain ⟨S, hSne, hS, hcard⟩ := exists_isStoppingSet_card_eq_stoppingDistance (tannerGraph H) hex
  rw [← hcard]
  exact ((stoppingSet_card_dichotomy hreg hγ hreg_lt).2.2 S hSne hS).resolve_left
    (hexcl S hSne hS).not_ge

/-- QC-GHP specialization of the spectral lower bound on stopping distance when `2 ≤ k`. -/
theorem qcGhp_stoppingUpperRoot_le_stoppingDistance {r₁ n₁ ℓ : ℕ} [NeZero r₁] [NeZero ℓ]
    {H₁ : Matrix (Fin r₁) (Fin n₁) (AddMonoidAlgebra (ZMod 2) (ZMod ℓ))}
    {b : AddMonoidAlgebra (ZMod 2) (ZMod ℓ)} {γ k : ℕ}
    (hreg : IsRegularParityCheck (qcGhpHX H₁ b) γ k) (hγ : 0 < γ) (hk : 2 ≤ k)
    (hreg_lt : (toRealMatrix (qcGhpHX H₁ b)).singularValue 1 ^ 2 < (γ : ℝ) / 2)
    (hexcl : ∀ S : Finset ((Fin n₁ × ZMod ℓ) ⊕ (Fin r₁ × ZMod ℓ)),
      S.Nonempty → IsStoppingSet (tannerGraph (qcGhpHX H₁ b)) S →
        stoppingLowerRoot (qcGhpHX H₁ b) γ < (S.card : ℝ)) :
    stoppingUpperRoot (qcGhpHX H₁ b) γ ≤ (stoppingDistance (tannerGraph (qcGhpHX H₁ b)) : ℝ) := by
  let _ : Nonempty (Fin r₁ × ZMod ℓ) := ⟨(⟨0, NeZero.pos r₁⟩, 0)⟩
  have huniv_ne : (Finset.univ : Finset ((Fin n₁ × ZMod ℓ) ⊕ (Fin r₁ × ZMod ℓ))).Nonempty :=
    ⟨.inr (⟨0, NeZero.pos r₁⟩, 0), Finset.mem_univ _⟩
  exact stoppingUpperRoot_le_stoppingDistance hreg hγ hreg_lt
    ⟨Finset.univ, huniv_ne, isStoppingSet_univ_of_two_le hreg hk⟩ hexcl

end StoppingSpectralBound

/-! ### 4. Regime Analysis, `[[882, 24, d]]` Vacuity, and Non-Vacuous Witness -/

section RegimeAnalysis

private lemma fourierEvalPoly_zero_eq_weight {ℓ : ℕ} [NeZero ℓ]
    (p : AddMonoidAlgebra (ZMod 2) (ZMod ℓ)) :
    fourierEvalPoly p 0 = (groupRingWeight p : ℂ) := by
  rw [fourierEvalPoly_def, groupRingWeight_def, Finset.card_eq_sum_ones, Nat.cast_sum]
  simp only [ZMod.val_zero, zero_mul, pow_zero, mul_one]
  rw [← Finset.sum_subset (Finset.subset_univ p.coeff.support)]
  · refine Finset.sum_congr rfl fun s hs ↦ ?_
    rw [Finsupp.mem_support_iff, zmodTwo_ne_zero_iff_one] at hs; simp [hs]
  · intro s _ hs; rw [Finsupp.notMem_support_iff] at hs; simp [hs]

/-- For any `(γ, k)`-regular QC-GHP code with `2 ≤ r₁`, the scalar shift `|b(1)|² = γ²` in `M_0`
forces `γ² ≤ λ₂(M_0) ≤ σ₂(H_X)²`. -/
theorem qcGhp_singularValue_one_sq_ge_sq_of_two_le {r₁ n₁ ℓ : ℕ} [NeZero ℓ] (hr : 2 ≤ r₁)
    {H₁ : Matrix (Fin r₁) (Fin n₁) (AddMonoidAlgebra (ZMod 2) (ZMod ℓ))}
    {b : AddMonoidAlgebra (ZMod 2) (ZMod ℓ)} {γ k : ℕ}
    (hreg : IsRegularParityCheck (qcGhpHX H₁ b) γ k) :
    (γ : ℝ) ^ 2 ≤ ((toRealMatrix (qcGhpHX H₁ b)).singularValue 1) ^ 2 := by
  let _ : NeZero r₁ := ⟨by omega⟩
  have hb_wt : groupRingWeight b = γ := by
    simpa [qcGhp_colWeight_right] using colWeight_of_reg hreg (.inr (⟨0, by omega⟩, 0))
  have hr1 : 1 < Fintype.card (Fin r₁) := by simp; omega
  have hshift := qcGhpFourierGram_eigenvalues₀_eq_add_norm_sq H₁ b 0 ⟨1, hr1⟩
  have hpsd_mat : (fourierEvalMat H₁ 0 * (fourierEvalMat H₁ 0)ᴴ).PosSemidef := by
    simpa [Matrix.conjTranspose_conjTranspose] using
      Matrix.posSemidef_conjTranspose_mul_self (fourierEvalMat H₁ 0)ᴴ
  have hpsd : 0 ≤
      (Matrix.isHermitian_mul_conjTranspose_self (fourierEvalMat H₁ 0)).eigenvalues₀ ⟨1, hr1⟩ :=
    hpsd_mat.eigenvalues₀_nonneg ⟨1, hr1⟩
  have hnorm_b : ‖fourierEvalPoly b 0‖ ^ 2 = (γ : ℝ) ^ 2 := by
    rw [fourierEvalPoly_zero_eq_weight, hb_wt, Complex.norm_natCast]
  have hM0_ge : (γ : ℝ) ^ 2 ≤ secondEigenvalueOrZero (isHermitian_qcGhpFourierGram H₁ b 0) := by
    rw [secondEigenvalueOrZero_def]; split_ifs; linarith [hshift, hnorm_b]
  rw [qcGhp_singularValue_one_sq hreg]; exact hM0_ge.trans (le_max_left _ _)

/-- For any `(γ, k)`-regular QC-GHP code with `2 ≤ r₁` and `0 < γ`, `¬ (σ₂(H_X)² < γ / 2)`. -/
theorem qcGhp_not_stopping_regime_of_two_le {r₁ n₁ ℓ : ℕ} [NeZero ℓ] (hr : 2 ≤ r₁)
    {H₁ : Matrix (Fin r₁) (Fin n₁) (AddMonoidAlgebra (ZMod 2) (ZMod ℓ))}
    {b : AddMonoidAlgebra (ZMod 2) (ZMod ℓ)} {γ k : ℕ}
    (hreg : IsRegularParityCheck (qcGhpHX H₁ b) γ k) (hγ : 0 < γ) :
    ¬ (((toRealMatrix (qcGhpHX H₁ b)).singularValue 1) ^ 2 < (γ : ℝ) / 2) := by
  have hge := qcGhp_singularValue_one_sq_ge_sq_of_two_le hr hreg
  have h1 : (1 : ℝ) ≤ (γ : ℝ) := by exact_mod_cast hγ
  intro hlt; nlinarith

/-- For the `(3, 6)`-regular `[[882, 24, d]]` QC-GHP code, `9 ≤ σ₂(H_X)²`. -/
theorem ghp882_singularValue_one_sq_ge_nine :
    (9 : ℝ) ≤ ((toRealMatrix (qcGhpHX ghp882H1 ghp882B)).singularValue 1) ^ 2 := by
  have h := qcGhp_singularValue_one_sq_ge_sq_of_two_le (by decide : 2 ≤ 7)
    isRegularParityCheck_ghp882HX
  norm_num at h; exact h

/-- For the `(3, 6)`-regular `[[882, 24, d]]` QC-GHP code, `σ₂(H_X)² < 3 / 2` fails. -/
theorem ghp882_not_stopping_regime :
    ¬ (((toRealMatrix (qcGhpHX ghp882H1 ghp882B)).singularValue 1) ^ 2 < (3 : ℝ) / 2) :=
  qcGhp_not_stopping_regime_of_two_le (by decide : 2 ≤ 7) isRegularParityCheck_ghp882HX (by decide)

/-- Non-vacuous generalized-bicycle support `S = ZMod 7 \ {0}` (`γ = 6`, `k = 12`, `m = 7`,
`n = 14`) realizing `σ₂(H_X)² = 2 < 6 / 2`. -/
def gbRegimeWitnessSet : Finset (ZMod 7) := Finset.univ.erase 0

theorem gbRegimeWitnessSet_def : gbRegimeWitnessSet = Finset.univ.erase (0 : ZMod 7) := by rfl

/-- `1 × 1` QC-GHP base matrix `H₁` for the `ℓ = 7`, `γ = 6` non-vacuous witness. -/
noncomputable def qcGhpRegimeWitnessH1 :
    Matrix (Fin 1) (Fin 1) (AddMonoidAlgebra (ZMod 2) (ZMod 7)) :=
  Matrix.of fun _ _ ↦ gbPoly gbRegimeWitnessSet

theorem qcGhpRegimeWitnessH1_def :
    qcGhpRegimeWitnessH1 = Matrix.of fun _ _ : Fin 1 ↦ gbPoly gbRegimeWitnessSet := by rfl

/-- Second-block polynomial `b` for the `ℓ = 7`, `γ = 6` non-vacuous QC-GHP witness. -/
noncomputable def qcGhpRegimeWitnessB : AddMonoidAlgebra (ZMod 2) (ZMod 7) :=
  gbPoly gbRegimeWitnessSet

theorem qcGhpRegimeWitnessB_def : qcGhpRegimeWitnessB = gbPoly gbRegimeWitnessSet := by rfl

/-- `qcGhpHX qcGhpRegimeWitnessH1 qcGhpRegimeWitnessB` is `(6, 12)`-regular. -/
theorem isRegularParityCheck_qcGhpRegimeWitness :
    IsRegularParityCheck (qcGhpHX qcGhpRegimeWitnessH1 qcGhpRegimeWitnessB) 6 12 := by
  have hcard : gbRegimeWitnessSet.card = 6 := by rw [gbRegimeWitnessSet_def]; decide
  have hwt : groupRingWeight (gbPoly gbRegimeWitnessSet) = 6 := by simp [hcard]
  exact isRegularParityCheck_qcGhpHX
    (fun j ↦ by fin_cases j; simp [qcGhpRegimeWitnessH1_def, hwt])
    (fun i ↦ by fin_cases i; simp [qcGhpRegimeWitnessH1_def, hwt])
    (by rw [qcGhpRegimeWitnessB_def, hwt])

private lemma fourierEvalPoly_gbRegimeWitnessSet {j : ZMod 7} (hj : j ≠ 0) :
    fourierEvalPoly (gbPoly gbRegimeWitnessSet) j = -1 := by
  rw [gbRegimeWitnessSet_def, fourierEvalPoly_gbPoly]
  have hsum := Finset.add_sum_erase Finset.univ
    (fun s : ZMod 7 ↦ (primRoot 7) ^ (j.val * s.val)) (Finset.mem_univ 0)
  have h0 : ∑ s : ZMod 7, (primRoot 7) ^ (j.val * s.val) = 0 := by
    simpa [mul_comm, hj] using sum_primRoot_mul_eq_ite 7 j
  rw [ZMod.val_zero, mul_zero, pow_zero, h0] at hsum; exact eq_neg_of_add_eq_zero_right hsum

/-- Exact second squared singular value `σ₂(H_X)² = 2` for the `ℓ = 7`, `γ = 6` QC-GHP witness. -/
theorem qcGhpRegimeWitness_singularValue_one_sq :
    ((toRealMatrix (qcGhpHX qcGhpRegimeWitnessH1 qcGhpRegimeWitnessB)).singularValue 1) ^ 2 =
      2 := by
  rw [qcGhp_singularValue_one_sq isRegularParityCheck_qcGhpRegimeWitness]
  have hr1_not : ¬ (1 < Fintype.card (Fin 1)) := by simp
  have hr0 : 0 < Fintype.card (Fin 1) := by simp
  have h_erase : (Finset.univ.erase (0 : ZMod 7)).Nonempty :=
    ⟨1, Finset.mem_erase.mpr ⟨by decide, Finset.mem_univ _⟩⟩
  have hj_eq : ∀ j ∈ Finset.univ.erase (0 : ZMod 7), maxEigenvalueOrZero
      (isHermitian_qcGhpFourierGram qcGhpRegimeWitnessH1 qcGhpRegimeWitnessB j) = 2 := by
    intro j hj; have hj0 : j ≠ 0 := (Finset.mem_erase.mp hj).1
    rw [maxEigenvalueOrZero_def]; split_ifs; rw [eigenvalues₀_fin1_eq_re]
    simp only [qcGhpFourierGram_def, qcGhpRegimeWitnessH1_def, qcGhpRegimeWitnessB_def,
      Matrix.add_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.smul_apply,
      Matrix.one_apply_eq, smul_eq_mul, mul_one, Fin.sum_univ_one, fourierEvalMat_apply,
      Matrix.of_apply, fourierEvalPoly_gbRegimeWitnessSet hj0, star_neg, star_one, norm_neg,
      norm_one]; norm_num
  rw [secondEigenvalueOrZero_def, maxNonzeroFourierEigenvalue_def]; split_ifs
  rw [Finset.sup'_congr h_erase rfl hj_eq, Finset.sup'_const]; norm_num

/-- Strict regime inequality `σ₂(H_X)² < 6 / 2` for the `ℓ = 7`, `γ = 6` QC-GHP witness. -/
theorem qcGhpRegimeWitness_singularValue_one_sq_lt :
    ((toRealMatrix (qcGhpHX qcGhpRegimeWitnessH1 qcGhpRegimeWitnessB)).singularValue 1) ^ 2 <
      (6 : ℝ) / 2 := by rw [qcGhpRegimeWitness_singularValue_one_sq]; norm_num

/-- On the `ℓ = 7`, `γ = 6` QC-GHP witness, `a_- < 1` and `1 < a_+`, so `(0, a_-]` contains no
positive integers. -/
theorem qcGhpRegimeWitness_roots_bounds :
    stoppingLowerRoot (qcGhpHX qcGhpRegimeWitnessH1 qcGhpRegimeWitnessB) 6 < 1 ∧
      1 < stoppingUpperRoot (qcGhpHX qcGhpRegimeWitnessH1 qcGhpRegimeWitnessB) 6 := by
  have hcard : (Fintype.card (Fin 1 × ZMod 7) : ℝ) = 7 := by simp [ZMod.card]
  have hC : stoppingSpectralConst (qcGhpHX qcGhpRegimeWitnessH1 qcGhpRegimeWitnessB) 6 =
      49 / 18 := by
    rw [stoppingSpectralConst_def, hcard, div_pow, mul_pow,
      qcGhpRegimeWitness_singularValue_one_sq]; norm_num
  have hdisc : (Fintype.card (Fin 1 × ZMod 7) : ℝ) ^ 2 - 2 * ((6 : ℕ) : ℝ) *
      stoppingSpectralConst (qcGhpHX qcGhpRegimeWitnessH1 qcGhpRegimeWitnessB) 6 = 49 / 3 := by
    rw [hcard, hC]; norm_num
  have hgt1 : (1 : ℝ) < Real.sqrt (49 / 3) := by
    rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  exact ⟨by rw [stoppingLowerRoot_def, hdisc, hcard]; push_cast; linarith,
    by rw [stoppingUpperRoot_def, hdisc, hcard]; push_cast; linarith⟩

/-- On the `ℓ = 7`, `γ = 6` QC-GHP witness, `a_+ ≤ stoppingDistance` holds unconditionally without
any separate girth exclusion. -/
theorem qcGhpRegimeWitness_stoppingUpperRoot_le_stoppingDistance :
    stoppingUpperRoot (qcGhpHX qcGhpRegimeWitnessH1 qcGhpRegimeWitnessB) 6 ≤
      (stoppingDistance
        (tannerGraph (qcGhpHX qcGhpRegimeWitnessH1 qcGhpRegimeWitnessB)) : ℝ) := by
  refine qcGhp_stoppingUpperRoot_le_stoppingDistance isRegularParityCheck_qcGhpRegimeWitness
    (by decide) (by decide) qcGhpRegimeWitness_singularValue_one_sq_lt fun S hSne _ ↦ ?_
  exact qcGhpRegimeWitness_roots_bounds.1.trans_le (by exact_mod_cast hSne.card_pos)

/-- Exact stopping distance `stoppingDistance = 2` for the `ℓ = 7`, `γ = 6` QC-GHP witness,
showing that the spectral bound `⌈a_+⌉ = 2 ≤ stoppingDistance` is tight. -/
theorem qcGhpRegimeWitness_stoppingDistance_eq_two :
    stoppingDistance (tannerGraph (qcGhpHX qcGhpRegimeWitnessH1 qcGhpRegimeWitnessB)) = 2 := by
  apply le_antisymm
  · let S₂ : Finset ((Fin 1 × ZMod 7) ⊕ (Fin 1 × ZMod 7)) := {.inl (0, 0), .inr (0, 0)}
    have hS₂_card : S₂.card = 2 := by decide
    have hentry : ∀ (c : Fin 1 × ZMod 7) (x : (Fin 1 × ZMod 7) ⊕ (Fin 1 × ZMod 7)),
        qcGhpHX qcGhpRegimeWitnessH1 qcGhpRegimeWitnessB c x =
          match x with
          | .inl (_, h) => if c.2 - h ∈ Finset.univ.erase (0 : ZMod 7) then 1 else 0
          | .inr (_, h) => if h - c.2 ∈ Finset.univ.erase (0 : ZMod 7) then 1 else 0 := by
      rintro ⟨i, g⟩ (⟨_, h⟩ | ⟨j, h⟩)
      · simp [qcGhpHX_def, qcGhpRegimeWitnessH1_def, gbRegimeWitnessSet_def, gbPoly_coeff]
      · cases Subsingleton.elim i j
        simp [qcGhpHX_def, qcGhpRegimeWitnessB_def, gbRegimeWitnessSet_def,
          Matrix.kroneckerMap_apply, gbPoly_coeff]
    have hS₂_stop : IsStoppingSet
        (tannerGraph (qcGhpHX qcGhpRegimeWitnessH1 qcGhpRegimeWitnessB)) S₂ := by
      rw [isStoppingSet_iff_ne_one]; intro c; rw [checkInducedDeg_def]
      simp only [tannerGraph_adj_inl_inr, hentry, S₂]; revert c; decide
    rw [← hS₂_card]; exact stoppingDistance_le _ (by decide) hS₂_stop
  · have h1_lt : (1 : ℝ) <
        (stoppingDistance (tannerGraph (qcGhpHX qcGhpRegimeWitnessH1 qcGhpRegimeWitnessB)) : ℝ) :=
      qcGhpRegimeWitness_roots_bounds.2.trans_le
        qcGhpRegimeWitness_stoppingUpperRoot_le_stoppingDistance
    have h1_lt_nat :
        1 < stoppingDistance (tannerGraph (qcGhpHX qcGhpRegimeWitnessH1 qcGhpRegimeWitnessB)) := by
      exact_mod_cast h1_lt
    omega

end RegimeAnalysis

end Papers.arxiv_2607_13666
