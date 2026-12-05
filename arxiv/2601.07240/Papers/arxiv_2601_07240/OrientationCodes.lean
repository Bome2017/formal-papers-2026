module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohammad Rowshan, "Bias-Aware BP Decoding
   of Quantum Codes via Directional Degeneracy", arXiv:2601.07240 (v1),
   https://arxiv.org/abs/2601.07240. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.Coding.CSSCode
public import Mathlib.Analysis.Real.Sqrt
public import Papers.arxiv_2601_07240.DirectionalEnumerator

/-!
# Orientation-Based Directional Weights and Toric Code Embedding

This module formalizes the orientation-based directional weight construction, checkerboard toric
code embedding, CSS parity-check matrices for the `L × L` periodic square-lattice toric code, and
alternative spatial directional fields from Section 6.1 of Mohammad Rowshan,
*Bias-Aware BP Decoding of Quantum Codes via Directional Degeneracy* (`arXiv:2601.07240v1`),
verified under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2601_07240.sampleMean`,
  `Papers.arxiv_2601_07240.sampleVariance`,
  `Papers.arxiv_2601_07240.standardizedWeights`,
  `Papers.arxiv_2601_07240.sum_standardizedWeights_eq_zero`,
  `Papers.arxiv_2601_07240.sampleVariance_standardizedWeights_eq_one`:
  sample mean `\bar c`, unbiased sample variance `\sigma_c^2`, standardized directional weights
  `w_i = (c_i - \bar c) / \sigma_c`, and proofs that non-degenerate standardized weights have zero
  sum and unit sample variance.
* `Papers.arxiv_2601_07240.toricHorizIdx`,
  `Papers.arxiv_2601_07240.toricVertIdx`,
  `Papers.arxiv_2601_07240.toricIdxEquiv`,
  `Papers.arxiv_2601_07240.toricCoord`,
  `Papers.arxiv_2601_07240.toricCoord_injective`,
  `Papers.arxiv_2601_07240.toricCoord_lt_two_mul`,
  `Papers.arxiv_2601_07240.toricCoord_even_iff`:
  row-major indexing of the `2 L^2` edges of an `L × L` torus and injective checkerboard
  coordinate embedding into `{0, ..., 2L - 1}^2` separating horizontal (even-parity) and vertical
  (odd-parity) sublattices.
* `Papers.arxiv_2601_07240.toricCheckX`,
  `Papers.arxiv_2601_07240.toricCheckZ`,
  `Papers.arxiv_2601_07240.toricCheckX_mul_transpose`,
  `Papers.arxiv_2601_07240.toricCSSCode`,
  `Papers.arxiv_2601_07240.card_toric_qubits`,
  `Papers.arxiv_2601_07240.card_toric_qubits_nine`:
  star (`X`) and plaquette (`Z`) parity-check matrices on the `L × L` torus, proof of CSS
  orthogonality `H_X H_Zᵀ = 0`, resulting `InformationTheory.CSSCode` on `2 L^2` qubits, and the
  `162`-qubit specialization at `L = 9`.
* `Papers.arxiv_2601_07240.toricHorizRawCoord`,
  `Papers.arxiv_2601_07240.toricVertRawCoord`,
  `Papers.arxiv_2601_07240.toricHorizontalWeights`,
  `Papers.arxiv_2601_07240.toricVerticalWeights`,
  `Papers.arxiv_2601_07240.horizontalCoord`,
  `Papers.arxiv_2601_07240.verticalCoord`,
  `Papers.arxiv_2601_07240.stripwiseWeights`,
  `Papers.arxiv_2601_07240.radialCoord`,
  `Papers.arxiv_2601_07240.radialWeights`:
  toric horizontal and vertical standardized weights together with planar horizontal, vertical,
  strip-wise, and radial directional fields compatible with `directionalEnumeratorX`.

## Source correspondence

Compiled source: `Anisotropic_Decoding_qLDPC_short.tex`
(`arXiv:2601.07240v1`):
* Section 6.1: `sampleMean`, `sampleVariance`, `standardizedWeights`,
  `sum_standardizedWeights_eq_zero`, `sampleMean_standardizedWeights_eq_zero`,
  `sampleVariance_standardizedWeights_eq_one`, `sampleVariance_pos_of_ne`.
* Section 6.1 (Toric code embedding): `toricHorizIdx`, `toricVertIdx`, `toricHorizIdx_injective`,
  `toricVertIdx_injective`, `toricHorizIdx_ne_toricVertIdx`, `toricIdx_cases`, `toricIdxEquiv`,
  `toricCoord`, `toricCoord_toricHorizIdx`, `toricCoord_toricVertIdx`, `toricCoord_injective`,
  `toricCoord_lt_two_mul`, `toricCoord_even_iff`, `toricCheckX`, `toricCheckZ`,
  `toricCheckX_mul_transpose`, `toricCSSCode`, `card_toric_qubits`, `card_toric_qubits_nine`,
  `toricHorizRawCoord`, `toricVertRawCoord`, `toricHorizontalWeights`, `toricVerticalWeights`.
* Section 6.1 (Alternative directional fields): `horizontalCoord`, `verticalCoord`,
  `stripwiseWeights`, `radialCoord`, `radialWeights`, `toricHorizontal_tail_bound`,
  `toricVertical_tail_bound`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2601_07240

open Finset Matrix

/-! ### 1. Standardized directional weights -/

section Standardization

variable {ι : Type*} [Fintype ι]

/-- Sample mean `\bar c = n^{-1} \sum_i c_i` of a finite family of scalar qubit coordinates
`c : ι → ℝ`. -/
noncomputable def sampleMean (c : ι → ℝ) : ℝ :=
  (Fintype.card ι : ℝ)⁻¹ * ∑ i : ι, c i

/-- Definitional unfolding of `sampleMean`. -/
theorem sampleMean_def (c : ι → ℝ) :
    sampleMean c = (Fintype.card ι : ℝ)⁻¹ * ∑ i : ι, c i := rfl

/-- Unbiased sample variance `\sigma_c^2 = (n - 1)^{-1} \sum_i (c_i - \bar c)^2` of a finite
family of scalar qubit coordinates `c : ι → ℝ`. -/
noncomputable def sampleVariance (c : ι → ℝ) : ℝ :=
  ((Fintype.card ι - 1 : ℕ) : ℝ)⁻¹ * ∑ i : ι, (c i - sampleMean c) ^ 2

/-- Definitional unfolding of `sampleVariance`. -/
theorem sampleVariance_def (c : ι → ℝ) :
    sampleVariance c = ((Fintype.card ι - 1 : ℕ) : ℝ)⁻¹ * ∑ i : ι, (c i - sampleMean c) ^ 2 := rfl

/-- Sample variance is always nonnegative. -/
theorem sampleVariance_nonneg (c : ι → ℝ) : 0 ≤ sampleVariance c :=
  mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))
    (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

/-- Dimensionless standardized directional weights `w_i = (c_i - \bar c) / \sigma_c` obtained by
centering `c` at `sampleMean c` and dividing by `Real.sqrt (sampleVariance c)`. -/
noncomputable def standardizedWeights (c : ι → ℝ) : ι → ℝ :=
  fun i ↦ (c i - sampleMean c) / Real.sqrt (sampleVariance c)

/-- Definitional unfolding of `standardizedWeights`. -/
theorem standardizedWeights_def (c : ι → ℝ) :
    standardizedWeights c = fun i ↦ (c i - sampleMean c) / Real.sqrt (sampleVariance c) := rfl

/-- Pointwise evaluation of `standardizedWeights`. -/
@[simp]
theorem standardizedWeights_apply (c : ι → ℝ) (i : ι) :
    standardizedWeights c i = (c i - sampleMean c) / Real.sqrt (sampleVariance c) := rfl

/-- Centered coordinates `c i - sampleMean c` sum to zero whenever `1 ≤ Fintype.card ι`. -/
theorem sum_sub_sampleMean_eq_zero (c : ι → ℝ) (hcard : 1 ≤ Fintype.card ι) :
    ∑ i : ι, (c i - sampleMean c) = 0 := by
  have hne : (Fintype.card ι : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.succ_le_iff.mp hcard).ne'
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, sampleMean_def,
    ← mul_assoc, mul_inv_cancel₀ hne, one_mul, sub_self]

/-- Standardized directional weights sum to zero whenever `1 ≤ Fintype.card ι` and
`0 < sampleVariance c`. -/
theorem sum_standardizedWeights_eq_zero (c : ι → ℝ) (hcard : 1 ≤ Fintype.card ι)
    (hvar : 0 < sampleVariance c) :
    ∑ i : ι, standardizedWeights c i = 0 := by
  simp only [standardizedWeights_apply]
  simp_rw [div_eq_mul_inv]
  rw [← Finset.sum_mul, ← div_eq_mul_inv, div_eq_iff (Real.sqrt_pos.mpr hvar).ne', zero_mul]
  exact sum_sub_sampleMean_eq_zero c hcard

/-- Standardized directional weights have sample mean zero whenever `1 ≤ Fintype.card ι` and
`0 < sampleVariance c`. -/
theorem sampleMean_standardizedWeights_eq_zero (c : ι → ℝ) (hcard : 1 ≤ Fintype.card ι)
    (hvar : 0 < sampleVariance c) :
    sampleMean (standardizedWeights c) = 0 := by
  rw [sampleMean_def, sum_standardizedWeights_eq_zero c hcard hvar, mul_zero]

/-- Standardized directional weights have unbiased sample variance `1` whenever `2 ≤ Fintype.card ι`
and `0 < sampleVariance c`. -/
theorem sampleVariance_standardizedWeights_eq_one (c : ι → ℝ) (hcard : 2 ≤ Fintype.card ι)
    (hvar : 0 < sampleVariance c) :
    sampleVariance (standardizedWeights c) = 1 := by
  have hcard1 : 1 ≤ Fintype.card ι := le_trans (by decide) hcard
  have hmean : sampleMean (standardizedWeights c) = 0 :=
    sampleMean_standardizedWeights_eq_zero c hcard1 hvar
  rw [sampleVariance_def]
  simp only [hmean, sub_zero, standardizedWeights_apply]
  simp_rw [div_pow, Real.sq_sqrt hvar.le, div_eq_mul_inv]
  rw [← Finset.sum_mul, ← mul_assoc, ← sampleVariance_def, mul_inv_cancel₀ hvar.ne']

/-- If `2 ≤ Fintype.card ι` and `c` takes at least two distinct values, then `sampleVariance c`
is strictly positive. -/
theorem sampleVariance_pos_of_ne (c : ι → ℝ) (hcard : 2 ≤ Fintype.card ι) {i j : ι}
    (hij : c i ≠ c j) :
    0 < sampleVariance c := by
  have hinv_pos : (0 : ℝ) < ((Fintype.card ι - 1 : ℕ) : ℝ)⁻¹ := by
    have hsub : 0 < Fintype.card ι - 1 := by omega
    exact inv_pos.mpr (Nat.cast_pos.mpr hsub)
  have hex : ∃ k : ι, 0 < (c k - sampleMean c) ^ 2 := by
    by_cases hi : c i = sampleMean c
    · exact ⟨j, sq_pos_of_ne_zero (sub_ne_zero.mpr fun hj ↦ hij (hi.trans hj.symm))⟩
    · exact ⟨i, sq_pos_of_ne_zero (sub_ne_zero.mpr hi)⟩
  obtain ⟨k, hk⟩ := hex
  have hsum_pos : 0 < ∑ m : ι, (c m - sampleMean c) ^ 2 :=
    Finset.sum_pos' (fun m _ ↦ sq_nonneg _) ⟨k, Finset.mem_univ k, hk⟩
  exact mul_pos hinv_pos hsum_pos

end Standardization

/-! ### 2. Toric code CSS construction and checkerboard coordinate embedding -/

section ToricCode

/-- Index `y L + x` in `Fin (2 * L * L)` assigned to the horizontal edge at lattice site
`(x, y) : Fin L × Fin L` on the `L × L` periodic square lattice. -/
def toricHorizIdx (L : ℕ) [NeZero L] (x y : Fin L) : Fin (2 * L * L) :=
  ⟨y.1 * L + x.1, by
    have hL : 0 < L := NeZero.pos L
    nlinarith [x.2, y.2]⟩

/-- Index `L^2 + y L + x` in `Fin (2 * L * L)` assigned to the vertical edge at lattice site
`(x, y) : Fin L × Fin L` on the `L × L` periodic square lattice. -/
def toricVertIdx (L : ℕ) [NeZero L] (x y : Fin L) : Fin (2 * L * L) :=
  ⟨L * L + y.1 * L + x.1, by
    have hL : 0 < L := NeZero.pos L
    nlinarith [x.2, y.2]⟩

/-- Underlying natural number of `toricHorizIdx`. -/
@[simp]
theorem toricHorizIdx_val (L : ℕ) [NeZero L] (x y : Fin L) :
    (toricHorizIdx L x y).1 = y.1 * L + x.1 := rfl

/-- Underlying natural number of `toricVertIdx`. -/
@[simp]
theorem toricVertIdx_val (L : ℕ) [NeZero L] (x y : Fin L) :
    (toricVertIdx L x y).1 = L * L + y.1 * L + x.1 := rfl

/-- `toricHorizIdx` is strictly below `L * L`. -/
theorem toricHorizIdx_lt_sq (L : ℕ) [NeZero L] (x y : Fin L) :
    (toricHorizIdx L x y).1 < L * L := by
  have hL : 0 < L := NeZero.pos L
  dsimp only [toricHorizIdx_val]
  nlinarith [x.2, y.2]

/-- `toricVertIdx` is at least `L * L`. -/
theorem sq_le_toricVertIdx (L : ℕ) [NeZero L] (x y : Fin L) :
    L * L ≤ (toricVertIdx L x y).1 := by
  dsimp only [toricVertIdx_val]
  omega

/-- Horizontal edge indices on the `L × L` torus are injective in `(x, y)`. -/
theorem toricHorizIdx_injective (L : ℕ) [NeZero L] :
    Function.Injective (fun p : Fin L × Fin L ↦ toricHorizIdx L p.1 p.2) := by
  rintro ⟨x₁, y₁⟩ ⟨x₂, y₂⟩ h
  have hv : y₁.1 * L + x₁.1 = y₂.1 * L + x₂.1 := congrArg Fin.val h
  have hy : y₁ = y₂ := Fin.ext (by nlinarith [x₁.2, x₂.2])
  subst hy
  have hx : x₁ = x₂ := Fin.ext (by omega)
  subst hx
  rfl

/-- Vertical edge indices on the `L × L` torus are injective in `(x, y)`. -/
theorem toricVertIdx_injective (L : ℕ) [NeZero L] :
    Function.Injective (fun p : Fin L × Fin L ↦ toricVertIdx L p.1 p.2) := by
  rintro ⟨x₁, y₁⟩ ⟨x₂, y₂⟩ h
  have hv : L * L + y₁.1 * L + x₁.1 = L * L + y₂.1 * L + x₂.1 := congrArg Fin.val h
  have hy : y₁ = y₂ := Fin.ext (by nlinarith [x₁.2, x₂.2])
  subst hy
  have hx : x₁ = x₂ := Fin.ext (by omega)
  subst hx
  rfl

/-- Horizontal and vertical edge indices on the `L × L` torus are disjoint. -/
theorem toricHorizIdx_ne_toricVertIdx (L : ℕ) [NeZero L] (x₁ y₁ x₂ y₂ : Fin L) :
    toricHorizIdx L x₁ y₁ ≠ toricVertIdx L x₂ y₂ := by
  intro h
  have h1 := toricHorizIdx_lt_sq L x₁ y₁
  have h2 := sq_le_toricVertIdx L x₂ y₂
  rw [h] at h1
  omega

/-- Every qubit index in `Fin (2 * L * L)` is either a horizontal edge `toricHorizIdx L x y` or
a vertical edge `toricVertIdx L x y`. -/
theorem toricIdx_cases (L : ℕ) [NeZero L] (i : Fin (2 * L * L)) :
    (∃ x y : Fin L, i = toricHorizIdx L x y) ∨
      (∃ x y : Fin L, i = toricVertIdx L x y) := by
  have hL : 0 < L := NeZero.pos L
  have h2L : 2 * L * L = L * L + L * L := by ring
  by_cases hi : i.1 < L * L
  · left
    let x : Fin L := ⟨i.1 % L, Nat.mod_lt _ hL⟩
    let y : Fin L := ⟨i.1 / L, Nat.div_lt_of_lt_mul (by linarith)⟩
    refine ⟨x, y, Fin.ext ?_⟩
    dsimp only [toricHorizIdx_val, x, y]
    have hdm := Nat.div_add_mod i.1 L
    linarith [mul_comm L (i.1 / L)]
  · right
    let r : ℕ := i.1 - L * L
    have hr : r < L * L := by omega
    let x : Fin L := ⟨r % L, Nat.mod_lt _ hL⟩
    let y : Fin L := ⟨r / L, Nat.div_lt_of_lt_mul (by linarith)⟩
    refine ⟨x, y, Fin.ext ?_⟩
    dsimp only [toricVertIdx_val, x, y]
    have hdm := Nat.div_add_mod r L
    have hmul : (r / L) * L = L * (r / L) := mul_comm _ _
    omega

private lemma toric_mul_add_mod {L : ℕ} (x y : Fin L) :
    (y.1 * L + x.1) % L = x.1 := by
  rw [Nat.add_comm, Nat.mul_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt x.2]

private lemma toric_mul_add_div {L : ℕ} (hL : 0 < L) (x y : Fin L) :
    (y.1 * L + x.1) / L = y.1 := by
  rw [Nat.add_comm, Nat.mul_comm, Nat.add_mul_div_left _ _ hL, Nat.div_eq_of_lt x.2,
    Nat.zero_add]

/-- Explicit bijection between `(Fin L × Fin L) ⊕ (Fin L × Fin L)` (horizontal and vertical torus
edges) and `Fin (2 * L * L)`. -/
def toricIdxEquiv (L : ℕ) [NeZero L] :
    (Fin L × Fin L) ⊕ (Fin L × Fin L) ≃ Fin (2 * L * L) where
  toFun
    | Sum.inl (x, y) => toricHorizIdx L x y
    | Sum.inr (x, y) => toricVertIdx L x y
  invFun i :=
    let hL : 0 < L := NeZero.pos L
    if hi : i.1 < L * L then
      Sum.inl (⟨i.1 % L, Nat.mod_lt _ hL⟩, ⟨i.1 / L, Nat.div_lt_of_lt_mul (by linarith)⟩)
    else
      let r := i.1 - L * L
      have h2L : 2 * L * L = L * L + L * L := by ring
      have hr : r < L * L := by omega
      Sum.inr (⟨r % L, Nat.mod_lt _ hL⟩, ⟨r / L, Nat.div_lt_of_lt_mul (by linarith)⟩)
  left_inv p := by
    have hL : 0 < L := NeZero.pos L
    rcases p with ⟨x, y⟩ | ⟨x, y⟩
    · dsimp only
      split_ifs with hi
      · simp only [toricHorizIdx_val, Sum.inl.injEq, Prod.mk.injEq, Fin.ext_iff]
        exact ⟨toric_mul_add_mod x y, toric_mul_add_div hL x y⟩
      · exact False.elim (hi (toricHorizIdx_lt_sq L x y))
    · dsimp only
      split_ifs with hi
      · exact False.elim (not_lt.mpr (sq_le_toricVertIdx L x y) hi)
      · simp only [toricVertIdx_val, Sum.inr.injEq, Prod.mk.injEq, Fin.ext_iff]
        have hr : L * L + y.1 * L + x.1 - L * L = y.1 * L + x.1 := by omega
        rw [hr]
        exact ⟨toric_mul_add_mod x y, toric_mul_add_div hL x y⟩
  right_inv i := by
    have hL : 0 < L := NeZero.pos L
    rcases toricIdx_cases L i with ⟨x, y, rfl⟩ | ⟨x, y, rfl⟩
    · dsimp only
      split_ifs with hi
      · simp only [toricHorizIdx_val, Fin.ext_iff]
        rw [toric_mul_add_mod x y, toric_mul_add_div hL x y]
      · exact False.elim (hi (toricHorizIdx_lt_sq L x y))
    · dsimp only
      split_ifs with hi
      · exact False.elim (not_lt.mpr (sq_le_toricVertIdx L x y) hi)
      · simp only [toricVertIdx_val, Fin.ext_iff]
        have hr : L * L + y.1 * L + x.1 - L * L = y.1 * L + x.1 := by omega
        rw [hr, toric_mul_add_mod x y, toric_mul_add_div hL x y]

/-- Evaluation of `toricIdxEquiv` on horizontal edges. -/
@[simp]
theorem toricIdxEquiv_inl (L : ℕ) [NeZero L] (p : Fin L × Fin L) :
    toricIdxEquiv L (Sum.inl p) = toricHorizIdx L p.1 p.2 := rfl

/-- Evaluation of `toricIdxEquiv` on vertical edges. -/
@[simp]
theorem toricIdxEquiv_inr (L : ℕ) [NeZero L] (p : Fin L × Fin L) :
    toricIdxEquiv L (Sum.inr p) = toricVertIdx L p.1 p.2 := rfl

/-- Checkerboard plane coordinate map embedding the `2 L^2` toric qubits into
`{0, ..., 2L - 1}^2`, sending horizontal edges `toricHorizIdx L x y` to `(2x, 2y)` and vertical
edges `toricVertIdx L x y` to `(2x + 1, 2y + 1)`. -/
def toricCoord (L : ℕ) (i : Fin (2 * L * L)) : ℕ × ℕ :=
  if i.1 < L * L then
    (2 * (i.1 % L), 2 * (i.1 / L))
  else
    let r := i.1 - L * L
    (2 * (r % L) + 1, 2 * (r / L) + 1)

/-- `toricCoord` maps horizontal edge `toricHorizIdx L x y` to `(2 * x.1, 2 * y.1)`. -/
@[simp]
theorem toricCoord_toricHorizIdx (L : ℕ) [NeZero L] (x y : Fin L) :
    toricCoord L (toricHorizIdx L x y) = (2 * x.1, 2 * y.1) := by
  have hL : 0 < L := NeZero.pos L
  rw [toricCoord]
  split_ifs with hi
  · simp only [toricHorizIdx_val]
    rw [toric_mul_add_mod x y, toric_mul_add_div hL x y]
  · exact False.elim (hi (toricHorizIdx_lt_sq L x y))

/-- `toricCoord` maps vertical edge `toricVertIdx L x y` to `(2 * x.1 + 1, 2 * y.1 + 1)`. -/
@[simp]
theorem toricCoord_toricVertIdx (L : ℕ) [NeZero L] (x y : Fin L) :
    toricCoord L (toricVertIdx L x y) = (2 * x.1 + 1, 2 * y.1 + 1) := by
  have hL : 0 < L := NeZero.pos L
  rw [toricCoord]
  split_ifs with hi
  · exact False.elim (not_lt.mpr (sq_le_toricVertIdx L x y) hi)
  · simp only [toricVertIdx_val]
    have hr : L * L + y.1 * L + x.1 - L * L = y.1 * L + x.1 := by omega
    rw [hr, toric_mul_add_mod x y, toric_mul_add_div hL x y]

/-- The checkerboard coordinate embedding `toricCoord L` is injective. -/
theorem toricCoord_injective (L : ℕ) [NeZero L] :
    Function.Injective (toricCoord L) := by
  intro i₁ i₂ h
  rcases toricIdx_cases L i₁ with ⟨x₁, y₁, rfl⟩ | ⟨x₁, y₁, rfl⟩ <;>
    rcases toricIdx_cases L i₂ with ⟨x₂, y₂, rfl⟩ | ⟨x₂, y₂, rfl⟩ <;>
    simp only [toricCoord_toricHorizIdx, toricCoord_toricVertIdx, Prod.mk.injEq] at h
  · have hx : x₁ = x₂ := Fin.ext (by omega)
    have hy : y₁ = y₂ := Fin.ext (by omega)
    rw [hx, hy]
  · omega
  · omega
  · have hx : x₁ = x₂ := Fin.ext (by omega)
    have hy : y₁ = y₂ := Fin.ext (by omega)
    rw [hx, hy]

/-- Every checkerboard coordinate `(x_i, y_i) = toricCoord L i` lies in `{0, ..., 2L - 1}^2`. -/
theorem toricCoord_lt_two_mul (L : ℕ) [NeZero L] (i : Fin (2 * L * L)) :
    (toricCoord L i).1 < 2 * L ∧ (toricCoord L i).2 < 2 * L := by
  rcases toricIdx_cases L i with ⟨x, y, rfl⟩ | ⟨x, y, rfl⟩ <;>
    simp only [toricCoord_toricHorizIdx, toricCoord_toricVertIdx] <;>
    exact ⟨by omega, by omega⟩

/-- Checkerboard parity separation: both coordinates of `toricCoord L i` have the same parity
(even on horizontal edges, odd on vertical edges). -/
theorem toricCoord_even_iff (L : ℕ) [NeZero L] (i : Fin (2 * L * L)) :
    Even (toricCoord L i).1 ↔ Even (toricCoord L i).2 := by
  rcases toricIdx_cases L i with ⟨x, y, rfl⟩ | ⟨x, y, rfl⟩ <;> simp

/-- Star (`X`-type) parity-check matrix `H_X` of the `L × L` periodic toric code: the star at
vertex `(u, v)` acts on `toricHorizIdx L u v`, `toricHorizIdx L (u - 1) v`, `toricVertIdx L u v`,
and `toricVertIdx L u (v - 1)`. -/
def toricCheckX (L : ℕ) [NeZero L] :
    Matrix (Fin L × Fin L) (Fin (2 * L * L)) (ZMod 2) :=
  Matrix.of fun (u, v) i ↦
    (if i = toricHorizIdx L u v then 1 else 0) +
    (if i = toricHorizIdx L (u - 1) v then 1 else 0) +
    (if i = toricVertIdx L u v then 1 else 0) +
    (if i = toricVertIdx L u (v - 1) then 1 else 0)

/-- Plaquette (`Z`-type) parity-check matrix `H_Z` of the `L × L` periodic toric code: the
plaquette at face `(p, q)` acts on `toricHorizIdx L p q`, `toricHorizIdx L p (q + 1)`,
`toricVertIdx L p q`, and `toricVertIdx L (p + 1) q`. -/
def toricCheckZ (L : ℕ) [NeZero L] :
    Matrix (Fin L × Fin L) (Fin (2 * L * L)) (ZMod 2) :=
  Matrix.of fun (p, q) i ↦
    (if i = toricHorizIdx L p q then 1 else 0) +
    (if i = toricHorizIdx L p (q + 1) then 1 else 0) +
    (if i = toricVertIdx L p q then 1 else 0) +
    (if i = toricVertIdx L (p + 1) q then 1 else 0)

/-- Evaluation of `toricCheckX L` on a horizontal edge `toricHorizIdx L x y`. -/
theorem toricCheckX_toricHorizIdx (L : ℕ) [NeZero L] (u v x y : Fin L) :
    toricCheckX L (u, v) (toricHorizIdx L x y) =
      (if x = u ∧ y = v then 1 else 0) + (if x = u - 1 ∧ y = v then 1 else 0) := by
  simp only [toricCheckX, Matrix.of_apply, toricHorizIdx_ne_toricVertIdx, ↓reduceIte, add_zero]
  have h1 : (toricHorizIdx L x y = toricHorizIdx L u v) ↔ (x = u ∧ y = v) :=
    ⟨fun h ↦ Prod.mk.inj (toricHorizIdx_injective L h), fun ⟨hx, hy⟩ ↦ by rw [hx, hy]⟩
  have h2 : (toricHorizIdx L x y = toricHorizIdx L (u - 1) v) ↔ (x = u - 1 ∧ y = v) :=
    ⟨fun h ↦ Prod.mk.inj (toricHorizIdx_injective L h), fun ⟨hx, hy⟩ ↦ by rw [hx, hy]⟩
  simp only [h1, h2]

/-- Evaluation of `toricCheckX L` on a vertical edge `toricVertIdx L x y`. -/
theorem toricCheckX_toricVertIdx (L : ℕ) [NeZero L] (u v x y : Fin L) :
    toricCheckX L (u, v) (toricVertIdx L x y) =
      (if x = u ∧ y = v then 1 else 0) + (if x = u ∧ y = v - 1 then 1 else 0) := by
  have hne1 : toricVertIdx L x y ≠ toricHorizIdx L u v :=
    (toricHorizIdx_ne_toricVertIdx L u v x y).symm
  have hne2 : toricVertIdx L x y ≠ toricHorizIdx L (u - 1) v :=
    (toricHorizIdx_ne_toricVertIdx L (u - 1) v x y).symm
  simp only [toricCheckX, Matrix.of_apply, hne1, hne2, ↓reduceIte, zero_add]
  have h1 : (toricVertIdx L x y = toricVertIdx L u v) ↔ (x = u ∧ y = v) :=
    ⟨fun h ↦ Prod.mk.inj (toricVertIdx_injective L h), fun ⟨hx, hy⟩ ↦ by rw [hx, hy]⟩
  have h2 : (toricVertIdx L x y = toricVertIdx L u (v - 1)) ↔ (x = u ∧ y = v - 1) :=
    ⟨fun h ↦ Prod.mk.inj (toricVertIdx_injective L h), fun ⟨hx, hy⟩ ↦ by rw [hx, hy]⟩
  simp only [h1, h2]

/-- Evaluation of `toricCheckZ L` on a horizontal edge `toricHorizIdx L x y`. -/
theorem toricCheckZ_toricHorizIdx (L : ℕ) [NeZero L] (p q x y : Fin L) :
    toricCheckZ L (p, q) (toricHorizIdx L x y) =
      (if x = p ∧ y = q then 1 else 0) + (if x = p ∧ y = q + 1 then 1 else 0) := by
  simp only [toricCheckZ, Matrix.of_apply, toricHorizIdx_ne_toricVertIdx, ↓reduceIte, add_zero]
  have h1 : (toricHorizIdx L x y = toricHorizIdx L p q) ↔ (x = p ∧ y = q) :=
    ⟨fun h ↦ Prod.mk.inj (toricHorizIdx_injective L h), fun ⟨hx, hy⟩ ↦ by rw [hx, hy]⟩
  have h2 : (toricHorizIdx L x y = toricHorizIdx L p (q + 1)) ↔ (x = p ∧ y = q + 1) :=
    ⟨fun h ↦ Prod.mk.inj (toricHorizIdx_injective L h), fun ⟨hx, hy⟩ ↦ by rw [hx, hy]⟩
  simp only [h1, h2]

/-- Evaluation of `toricCheckZ L` on a vertical edge `toricVertIdx L x y`. -/
theorem toricCheckZ_toricVertIdx (L : ℕ) [NeZero L] (p q x y : Fin L) :
    toricCheckZ L (p, q) (toricVertIdx L x y) =
      (if x = p ∧ y = q then 1 else 0) + (if x = p + 1 ∧ y = q then 1 else 0) := by
  have hne1 : toricVertIdx L x y ≠ toricHorizIdx L p q :=
    (toricHorizIdx_ne_toricVertIdx L p q x y).symm
  have hne2 : toricVertIdx L x y ≠ toricHorizIdx L p (q + 1) :=
    (toricHorizIdx_ne_toricVertIdx L p (q + 1) x y).symm
  simp only [toricCheckZ, Matrix.of_apply, hne1, hne2, ↓reduceIte, zero_add]
  have h1 : (toricVertIdx L x y = toricVertIdx L p q) ↔ (x = p ∧ y = q) :=
    ⟨fun h ↦ Prod.mk.inj (toricVertIdx_injective L h), fun ⟨hx, hy⟩ ↦ by rw [hx, hy]⟩
  have h2 : (toricVertIdx L x y = toricVertIdx L (p + 1) q) ↔ (x = p + 1 ∧ y = q) :=
    ⟨fun h ↦ Prod.mk.inj (toricVertIdx_injective L h), fun ⟨hx, hy⟩ ↦ by rw [hx, hy]⟩
  simp only [h1, h2]

private lemma sum_prod_ite_eq {α β R : Type*} [Fintype α] [Fintype β] [DecidableEq α]
    [DecidableEq β] [AddCommMonoid R] (a₀ : α) (b₀ : β) (v : R) :
    (∑ p : α × β, if p.1 = a₀ ∧ p.2 = b₀ then v else 0) = v := by
  have hiff : ∀ p : α × β, (p.1 = a₀ ∧ p.2 = b₀) ↔ p = (a₀, b₀) :=
    fun p ↦ ⟨fun h ↦ Prod.ext h.1 h.2, fun h ↦ ⟨congrArg Prod.fst h, congrArg Prod.snd h⟩⟩
  simp only [hiff, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

private lemma sum_prod_ite_and_ite {α β R : Type*} [Fintype α] [Fintype β] [DecidableEq α]
    [DecidableEq β] [Semiring R] (a₁ a₂ : α) (b₁ b₂ : β) :
    (∑ p : α × β,
      (if p.1 = a₁ ∧ p.2 = b₁ then (1 : R) else 0) *
      (if p.1 = a₂ ∧ p.2 = b₂ then (1 : R) else 0)) =
    if a₁ = a₂ ∧ b₁ = b₂ then 1 else 0 := by
  have hterm : ∀ p : α × β,
      (if p.1 = a₁ ∧ p.2 = b₁ then (1 : R) else 0) *
      (if p.1 = a₂ ∧ p.2 = b₂ then (1 : R) else 0) =
      if p.1 = a₁ ∧ p.2 = b₁ then (if a₁ = a₂ ∧ b₁ = b₂ then 1 else 0) else 0 := by
    intro p
    by_cases hp : p.1 = a₁ ∧ p.2 = b₁
    · rcases hp with ⟨hp1, hp2⟩
      simp [hp1, hp2]
    · simp [hp]
  simp only [hterm]
  exact sum_prod_ite_eq a₁ b₁ _

/-- CSS orthogonality `H_X H_Zᵀ = 0` for the star and plaquette parity-check matrices on the
`L × L` periodic square lattice. -/
theorem toricCheckX_mul_transpose (L : ℕ) [NeZero L] :
    toricCheckX L * (toricCheckZ L)ᵀ = 0 := by
  ext ⟨u, v⟩ ⟨p, q⟩
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.zero_apply]
  rw [← Equiv.sum_comp (toricIdxEquiv L), Fintype.sum_sum_type]
  have hhoriz :
      (∑ e : Fin L × Fin L,
        toricCheckX L (u, v) (toricIdxEquiv L (Sum.inl e)) *
        toricCheckZ L (p, q) (toricIdxEquiv L (Sum.inl e))) =
      (if u = p ∧ v = q then (1 : ZMod 2) else 0) +
      (if u = p ∧ v = q + 1 then 1 else 0) +
      (if u - 1 = p ∧ v = q then 1 else 0) +
      (if u - 1 = p ∧ v = q + 1 then 1 else 0) := by
    simp only [toricIdxEquiv_inl, toricCheckX_toricHorizIdx, toricCheckZ_toricHorizIdx,
      add_mul, mul_add, Finset.sum_add_distrib, sum_prod_ite_and_ite]
    ring
  have hvert :
      (∑ e : Fin L × Fin L,
        toricCheckX L (u, v) (toricIdxEquiv L (Sum.inr e)) *
        toricCheckZ L (p, q) (toricIdxEquiv L (Sum.inr e))) =
      (if u = p ∧ v = q then (1 : ZMod 2) else 0) +
      (if u = p + 1 ∧ v = q then 1 else 0) +
      (if u = p ∧ v - 1 = q then 1 else 0) +
      (if u = p + 1 ∧ v - 1 = q then 1 else 0) := by
    simp only [toricIdxEquiv_inr, toricCheckX_toricVertIdx, toricCheckZ_toricVertIdx,
      add_mul, mul_add, Finset.sum_add_distrib, sum_prod_ite_and_ite]
    ring
  rw [hhoriz, hvert]
  have hu : (u - 1 = p) ↔ (u = p + 1) := sub_eq_iff_eq_add
  have hv : (v - 1 = q) ↔ (v = q + 1) := sub_eq_iff_eq_add
  simp only [hu, hv]
  have hswap :
      (((if u = p ∧ v = q then (1 : ZMod 2) else 0) +
        (if u = p + 1 ∧ v = q then 1 else 0)) +
       (if u = p ∧ v = q + 1 then 1 else 0)) +
      (if u = p + 1 ∧ v = q + 1 then 1 else 0) =
      (((if u = p ∧ v = q then (1 : ZMod 2) else 0) +
        (if u = p ∧ v = q + 1 then 1 else 0)) +
       (if u = p + 1 ∧ v = q then 1 else 0)) +
      (if u = p + 1 ∧ v = q + 1 then 1 else 0) := by
    abel
  rw [hswap]
  exact CharTwo.add_self_eq_zero (_ : ZMod 2)

/-- The binary CSS code `toricCSSCode L` on `2 L^2` physical qubits with `L^2` star (`X`) checks
and `L^2` plaquette (`Z`) checks on an `L × L` periodic square lattice. -/
def toricCSSCode (L : ℕ) [NeZero L] :
    InformationTheory.CSSCode (ZMod 2) (Fin L × Fin L) (Fin L × Fin L) (Fin (2 * L * L)) where
  hX := toricCheckX L
  hZ := toricCheckZ L
  comm := toricCheckX_mul_transpose L

/-- The physical qubit count of `toricCSSCode L` is `2 L^2`. -/
theorem card_toric_qubits (L : ℕ) :
    Fintype.card (Fin (2 * L * L)) = 2 * L ^ 2 := by
  rw [Fintype.card_fin, sq, mul_assoc]

/-- For `L = 9`, `toricCSSCode 9` has `162` physical qubits. -/
theorem card_toric_qubits_nine :
    Fintype.card (Fin (2 * 9 * 9)) = 162 := by
  rw [card_toric_qubits]
  norm_num

/-! ### 3. Toric and alternative directional weight fields -/

/-- Raw horizontal checkerboard coordinate `c_i = x_i` on the `L × L` toric code. -/
def toricHorizRawCoord (L : ℕ) (i : Fin (2 * L * L)) : ℝ :=
  ((toricCoord L i).1 : ℝ)

/-- Raw vertical checkerboard coordinate `c_i = y_i` on the `L × L` toric code. -/
def toricVertRawCoord (L : ℕ) (i : Fin (2 * L * L)) : ℝ :=
  ((toricCoord L i).2 : ℝ)

/-- Standardized horizontal directional weights `w_i` on the `L × L` toric code. -/
noncomputable def toricHorizontalWeights (L : ℕ) : Fin (2 * L * L) → ℝ :=
  standardizedWeights (toricHorizRawCoord L)

/-- Standardized vertical directional weights `w_i` on the `L × L` toric code. -/
noncomputable def toricVerticalWeights (L : ℕ) : Fin (2 * L * L) → ℝ :=
  standardizedWeights (toricVertRawCoord L)

/-- For `2 ≤ L`, the sample variance of `toricHorizRawCoord L` is strictly positive. -/
theorem toricHorizRawCoord_sampleVariance_pos (L : ℕ) [NeZero L] (hL : 2 ≤ L) :
    0 < sampleVariance (toricHorizRawCoord L) := by
  have hcard : 2 ≤ Fintype.card (Fin (2 * L * L)) := by
    rw [Fintype.card_fin]
    nlinarith
  let z0 : Fin L := ⟨0, by omega⟩
  have hne : toricHorizRawCoord L (toricHorizIdx L z0 z0) ≠
      toricHorizRawCoord L (toricVertIdx L z0 z0) := by
    simp [toricHorizRawCoord, z0]
  exact sampleVariance_pos_of_ne (toricHorizRawCoord L) hcard hne

/-- For `2 ≤ L`, the sample variance of `toricVertRawCoord L` is strictly positive. -/
theorem toricVertRawCoord_sampleVariance_pos (L : ℕ) [NeZero L] (hL : 2 ≤ L) :
    0 < sampleVariance (toricVertRawCoord L) := by
  have hcard : 2 ≤ Fintype.card (Fin (2 * L * L)) := by
    rw [Fintype.card_fin]
    nlinarith
  let z0 : Fin L := ⟨0, by omega⟩
  have hne : toricVertRawCoord L (toricHorizIdx L z0 z0) ≠
      toricVertRawCoord L (toricVertIdx L z0 z0) := by
    simp [toricVertRawCoord, z0]
  exact sampleVariance_pos_of_ne (toricVertRawCoord L) hcard hne

/-- For `2 ≤ L`, `toricHorizontalWeights L` sums to `0` and has sample variance `1`. -/
theorem toricHorizontalWeights_normalized (L : ℕ) [NeZero L] (hL : 2 ≤ L) :
    (∑ i : Fin (2 * L * L), toricHorizontalWeights L i = 0) ∧
      sampleVariance (toricHorizontalWeights L) = 1 := by
  have hvar := toricHorizRawCoord_sampleVariance_pos L hL
  have hcard2 : 2 ≤ Fintype.card (Fin (2 * L * L)) := by
    rw [Fintype.card_fin]
    nlinarith
  have hcard1 : 1 ≤ Fintype.card (Fin (2 * L * L)) := le_trans (by decide) hcard2
  exact ⟨sum_standardizedWeights_eq_zero _ hcard1 hvar,
    sampleVariance_standardizedWeights_eq_one _ hcard2 hvar⟩

/-- For `2 ≤ L`, `toricVerticalWeights L` sums to `0` and has sample variance `1`. -/
theorem toricVerticalWeights_normalized (L : ℕ) [NeZero L] (hL : 2 ≤ L) :
    (∑ i : Fin (2 * L * L), toricVerticalWeights L i = 0) ∧
      sampleVariance (toricVerticalWeights L) = 1 := by
  have hvar := toricVertRawCoord_sampleVariance_pos L hL
  have hcard2 : 2 ≤ Fintype.card (Fin (2 * L * L)) := by
    rw [Fintype.card_fin]
    nlinarith
  have hcard1 : 1 ≤ Fintype.card (Fin (2 * L * L)) := le_trans (by decide) hcard2
  exact ⟨sum_standardizedWeights_eq_zero _ hcard1 hvar,
    sampleVariance_standardizedWeights_eq_one _ hcard2 hvar⟩

/-- On the `162`-qubit `L = 9` toric code, `toricHorizontalWeights 9` sums to `0` and has
sample variance `1`. -/
theorem toricHorizontalWeights_nine_normalized :
    (∑ i : Fin (2 * 9 * 9), toricHorizontalWeights 9 i = 0) ∧
      sampleVariance (toricHorizontalWeights 9) = 1 :=
  toricHorizontalWeights_normalized 9 (by decide)

/-- On the `162`-qubit `L = 9` toric code, `toricVerticalWeights 9` sums to `0` and has
sample variance `1`. -/
theorem toricVerticalWeights_nine_normalized :
    (∑ i : Fin (2 * 9 * 9), toricVerticalWeights 9 i = 0) ∧
      sampleVariance (toricVerticalWeights 9) = 1 :=
  toricVerticalWeights_normalized 9 (by decide)

end ToricCode

section AlternativeFields

/-- Horizontal scalar coordinate `c_i = x_i` extracted from planar qubit coordinates
`coord : ι → ℝ × ℝ`. -/
def horizontalCoord {ι : Type*} (coord : ι → ℝ × ℝ) (i : ι) : ℝ :=
  (coord i).1

/-- Definitional unfolding of `horizontalCoord`. -/
theorem horizontalCoord_def {ι : Type*} (coord : ι → ℝ × ℝ) (i : ι) :
    horizontalCoord coord i = (coord i).1 := rfl

/-- Vertical scalar coordinate `c_i = y_i` extracted from planar qubit coordinates
`coord : ι → ℝ × ℝ`. -/
def verticalCoord {ι : Type*} (coord : ι → ℝ × ℝ) (i : ι) : ℝ :=
  (coord i).2

/-- Definitional unfolding of `verticalCoord`. -/
theorem verticalCoord_def {ι : Type*} (coord : ι → ℝ × ℝ) (i : ι) :
    verticalCoord coord i = (coord i).2 := rfl

/-- Strip-wise directional weights assigning `+w₀` to qubits whose column coordinate `col i` lies
in a favoured subset `favoured : Set α` and `-w₀` otherwise. -/
noncomputable def stripwiseWeights {ι α : Type*} (col : ι → α) (favoured : Set α) (w₀ : ℝ) :
    ι → ℝ :=
  fun i ↦ by
    classical
    exact if col i ∈ favoured then w₀ else -w₀

/-- `stripwiseWeights` evaluates to `+w₀` when `col i ∈ favoured`. -/
theorem stripwiseWeights_apply_of_mem {ι α : Type*} {col : ι → α} {favoured : Set α}
    {w₀ : ℝ} {i : ι} (hi : col i ∈ favoured) :
    stripwiseWeights col favoured w₀ i = w₀ := by
  classical
  simp [stripwiseWeights, hi]

/-- `stripwiseWeights` evaluates to `-w₀` when `col i ∉ favoured`. -/
theorem stripwiseWeights_apply_of_notMem {ι α : Type*} {col : ι → α} {favoured : Set α}
    {w₀ : ℝ} {i : ι} (hi : col i ∉ favoured) :
    stripwiseWeights col favoured w₀ i = -w₀ := by
  classical
  simp [stripwiseWeights, hi]

/-- Every strip-wise directional weight is bounded between `-w₀` and `+w₀` when `0 ≤ w₀`. -/
theorem neg_le_stripwiseWeights_and_le {ι α : Type*} (col : ι → α) (favoured : Set α)
    {w₀ : ℝ} (hw₀ : 0 ≤ w₀) (i : ι) :
    -w₀ ≤ stripwiseWeights col favoured w₀ i ∧ stripwiseWeights col favoured w₀ i ≤ w₀ := by
  classical
  by_cases hi : col i ∈ favoured
  · rw [stripwiseWeights_apply_of_mem hi]
    exact ⟨by linarith, le_rfl⟩
  · rw [stripwiseWeights_apply_of_notMem hi]
    exact ⟨le_rfl, by linarith⟩

/-- Radial Euclidean coordinate `c_i = \sqrt{(x_i - x_0)^2 + (y_i - y_0)^2}` relative to a center
`center : ℝ × ℝ` for planar qubit coordinates `coord : ι → ℝ × ℝ`. -/
noncomputable def radialCoord {ι : Type*} (center : ℝ × ℝ) (coord : ι → ℝ × ℝ) (i : ι) : ℝ :=
  Real.sqrt (((coord i).1 - center.1) ^ 2 + ((coord i).2 - center.2) ^ 2)

/-- Definitional unfolding of `radialCoord`. -/
theorem radialCoord_def {ι : Type*} (center : ℝ × ℝ) (coord : ι → ℝ × ℝ) (i : ι) :
    radialCoord center coord i =
      Real.sqrt (((coord i).1 - center.1) ^ 2 + ((coord i).2 - center.2) ^ 2) := rfl

/-- `radialCoord` is always nonnegative. -/
theorem radialCoord_nonneg {ι : Type*} (center : ℝ × ℝ) (coord : ι → ℝ × ℝ) (i : ι) :
    0 ≤ radialCoord center coord i :=
  Real.sqrt_nonneg _

/-- Squaring `radialCoord` recovers the squared Euclidean distance to `center`. -/
theorem radialCoord_sq {ι : Type*} (center : ℝ × ℝ) (coord : ι → ℝ × ℝ) (i : ι) :
    (radialCoord center coord i) ^ 2 =
      ((coord i).1 - center.1) ^ 2 + ((coord i).2 - center.2) ^ 2 :=
  Real.sq_sqrt (by positivity)

/-- Standardized radial directional weights `standardizedWeights (radialCoord center coord)`. -/
noncomputable def radialWeights {ι : Type*} [Fintype ι] (center : ℝ × ℝ) (coord : ι → ℝ × ℝ) :
    ι → ℝ :=
  standardizedWeights (radialCoord center coord)

/-- Tail bound for low-cost `X`-degeneracy classes on `toricCSSCode L` under horizontal
orientation weights `toricHorizontalWeights L`. -/
theorem toricHorizontal_tail_bound (L : ℕ) [NeZero L]
    (e₀ : Fin (2 * L * L) → ZMod 2) [Fintype (toricCSSCode L).xStabilizer]
    {β : ℝ} (hβ : 0 ≤ β) (t : ℝ) :
    (lowCostClassCount (toricCSSCode L) e₀ (toricHorizontalWeights L) t : ℝ) ≤
      Real.exp (β * t) *
        directionalEnumeratorX (toricCSSCode L) e₀ (toricHorizontalWeights L) β :=
  tail_bound_low_cost_classes (toricCSSCode L) e₀ (toricHorizontalWeights L) hβ t

/-- Tail bound for low-cost `X`-degeneracy classes on `toricCSSCode L` under vertical
orientation weights `toricVerticalWeights L`. -/
theorem toricVertical_tail_bound (L : ℕ) [NeZero L]
    (e₀ : Fin (2 * L * L) → ZMod 2) [Fintype (toricCSSCode L).xStabilizer]
    {β : ℝ} (hβ : 0 ≤ β) (t : ℝ) :
    (lowCostClassCount (toricCSSCode L) e₀ (toricVerticalWeights L) t : ℝ) ≤
      Real.exp (β * t) *
        directionalEnumeratorX (toricCSSCode L) e₀ (toricVerticalWeights L) β :=
  tail_bound_low_cost_classes (toricCSSCode L) e₀ (toricVerticalWeights L) hβ t

end AlternativeFields

end Papers.arxiv_2601_07240
