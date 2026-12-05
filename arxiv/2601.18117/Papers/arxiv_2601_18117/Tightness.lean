module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Boxiao Chen, Jiashuo Jiang, Stefanus Jasin,
   "Decentralized Multi-product Pricing: Diagonal Dominance, Nash Equilibrium, and Price of
   Anarchy", arXiv:2601.18117 (v2), https://arxiv.org/abs/2601.18117. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2601_18117.CentralizedAndNash

/-!
# Tightness Analysis via the Fully Symmetric Exchangeable Model

Formalizes Section 4.4 and Appendix C of Chen–Jiang–Jasin (`arXiv:2601.18117v2`): the fully
symmetric exchangeable demand matrix `B = -(1 + ρ) I + ρ 1 1ᵀ`, its diagonal dominance
characterization, eigenvalues and explicit Sherman–Morrison inverse, closed-form centralized and
Nash equilibrium prices and revenues for symmetric intercept vectors `a • 1`, exact attainment of
the worst-case Price of Anarchy bound `4(1 - μ) / (2 - μ)^2`, and nonnegativity of the Price of
Anarchy under two-sided strict diagonal dominance.

## Main declarations

- `symmExchangeableMatrix`: fully symmetric exchangeable sensitivity matrix
  `-(1 + ρ) • 1 + ρ • Matrix.of (fun _ _ ↦ 1)`.
- `symmExchangeableMatrix_rowAbsSum`, `symmExchangeableMatrix_diagDom`,
  `symmExchangeableMatrix_twoSided_diagDom`, `symmExchangeableMatrix_strictDiagDom_iff`: diagonal
  dominance equivalence `μ = (|ι| - 1) ρ`.
- `onesOrthSubspace`, `symmExchangeableMatrix_mulVec_ones`, `symmExchangeableMatrix_mulVec_orth`,
  `symmExchangeableMatrix_onesOrth_finrank`, `symmExchangeableMatrix_onesOrth_le_eigenspace`,
  `symmExchangeableMatrix_inv`: spectral decomposition and explicit inverse of `B`.
- `symmExchangeable_centralOptimalPrice`, `symmExchangeable_centralOptimalRevenue`:
  centralized optimum for symmetric baseline demands.
- `symmExchangeable_nashEquilibriumPrice`, `symmExchangeable_nashEquilibriumRevenue`:
  Nash equilibrium prices and revenue for symmetric baseline demands.
- `symmExchangeable_priceOfAnarchy`, `priceOfAnarchy_nonneg_of_diagDom`,
  `minPriceOfAnarchy_symmExchangeable_le`: attainment of the worst-case bound.

## Source correspondence

Formalizes results from `paper.tex` (`arXiv:2601.18117v2`):
- `\label{def:symmetric-model}`: `symmExchangeableMatrix`, `isSymm_symmExchangeableMatrix`,
  `symmExchangeableMatrix_diag_neg`, `symmExchangeableMatrix_rowAbsSum`,
  `symmExchangeableMatrix_diagDom`, `symmExchangeableMatrix_twoSided_diagDom`,
  `symmExchangeableMatrix_strictDiagDom_iff`.
- `\label{lem:symmetric-B-eigenvalues}`: `symmExchangeableMatrix_mulVec_ones`,
  `symmExchangeableMatrix_mulVec_orth`, `symmExchangeableMatrix_onesOrth_finrank`,
  `symmExchangeableMatrix_onesOrth_le_eigenspace`, `symmExchangeableMatrix_inv`.
- `\label{prop:symmetric-optimal}`: `symmExchangeable_centralOptimalPrice`,
  `symmExchangeable_centralOptimalRevenue`.
- `\label{prop:symmetric-nash}`: `symmExchangeable_nashEquilibriumPrice`,
  `symmExchangeable_nashEquilibriumRevenue`.
- `\label{thm:PoA-tight}`: `symmExchangeable_priceOfAnarchy`,
  `minPriceOfAnarchy_symmExchangeable_le`.

## Formalization Notes

None.
-/

public section

open scoped Matrix

namespace Papers.arxiv_2601_18117

/-! ### Fully Symmetric Exchangeable Model and Diagonal Dominance -/

section SymmetricModel

variable {ι : Type*}

/-- Fully symmetric exchangeable price sensitivity matrix `B = -(1 + ρ) I + ρ 1 1ᵀ` with
diagonal entries `-1` and off-diagonal entries `ρ`. -/
noncomputable def symmExchangeableMatrix (ι : Type*) [DecidableEq ι] (ρ : ℝ) : Matrix ι ι ℝ :=
  -(1 + ρ) • (1 : Matrix ι ι ℝ) + ρ • Matrix.of (fun _ _ ↦ (1 : ℝ))

theorem symmExchangeableMatrix_def [DecidableEq ι] (ρ : ℝ) :
    symmExchangeableMatrix ι ρ =
      -(1 + ρ) • (1 : Matrix ι ι ℝ) + ρ • Matrix.of (fun _ _ ↦ (1 : ℝ)) := by rfl

theorem symmExchangeableMatrix_apply [DecidableEq ι] (ρ : ℝ) (i j : ι) :
    symmExchangeableMatrix ι ρ i j = if i = j then -1 else ρ := by
  rw [symmExchangeableMatrix_def, Matrix.add_apply, Matrix.smul_apply, Matrix.smul_apply,
    Matrix.one_apply, Matrix.of_apply, smul_eq_mul, smul_eq_mul]
  split_ifs <;> ring

@[simp]
theorem symmExchangeableMatrix_apply_diag [DecidableEq ι] (ρ : ℝ) (i : ι) :
    symmExchangeableMatrix ι ρ i i = -1 := by
  simp only [symmExchangeableMatrix_apply, ↓reduceIte]

@[simp]
theorem symmExchangeableMatrix_apply_ne [DecidableEq ι] (ρ : ℝ) {i j : ι} (hij : i ≠ j) :
    symmExchangeableMatrix ι ρ i j = ρ := by
  simp only [symmExchangeableMatrix_apply, hij, ↓reduceIte]

/-- Equivalent decomposition `B = -I + ρ (1 1ᵀ - I)` of the symmetric exchangeable matrix. -/
theorem symmExchangeableMatrix_eq_neg_one_add [DecidableEq ι] (ρ : ℝ) :
    symmExchangeableMatrix ι ρ =
      -(1 : Matrix ι ι ℝ) + ρ • (Matrix.of (fun _ _ ↦ (1 : ℝ)) - 1) := by
  ext i j
  rw [symmExchangeableMatrix_apply, Matrix.add_apply, Matrix.neg_apply, Matrix.smul_apply,
    Matrix.sub_apply, Matrix.of_apply, Matrix.one_apply, smul_eq_mul]
  split_ifs <;> ring

/-- The fully symmetric exchangeable demand matrix is symmetric. -/
theorem isSymm_symmExchangeableMatrix [DecidableEq ι] (ρ : ℝ) :
    (symmExchangeableMatrix ι ρ).IsSymm := by
  ext i j
  rw [Matrix.transpose_apply, symmExchangeableMatrix_apply, symmExchangeableMatrix_apply]
  split_ifs with h1 h2 h2 <;> first | rfl | exact absurd h1.symm h2 | exact absurd h2.symm h1

/-- Every diagonal entry of `symmExchangeableMatrix ι ρ` is `-1 < 0`. -/
theorem symmExchangeableMatrix_diag_neg [DecidableEq ι] (ρ : ℝ) (i : ι) :
    symmExchangeableMatrix ι ρ i i < 0 := by
  rw [symmExchangeableMatrix_apply_diag]; norm_num

/-- Off-diagonal row `ℓ₁` sum of `symmExchangeableMatrix ι ρ` when `0 ≤ ρ`:
`∑_{j ≠ i} |b_{ij}| = (|ι| - 1) ρ`. -/
theorem symmExchangeableMatrix_rowAbsSum [Fintype ι] [DecidableEq ι] {ρ : ℝ} (hρ : 0 ≤ ρ)
    (i : ι) :
    ∑ j ∈ Finset.univ.erase i, |symmExchangeableMatrix ι ρ i j| =
      ((Fintype.card ι : ℝ) - 1) * ρ := by
  have : Nonempty ι := ⟨i⟩
  have hcard1 : 1 ≤ Fintype.card ι := Fintype.card_pos
  have hsum : ∑ j ∈ Finset.univ.erase i, |symmExchangeableMatrix ι ρ i j| =
      ∑ _ ∈ Finset.univ.erase i, ρ :=
    Finset.sum_congr rfl fun j hj ↦ by
      rw [symmExchangeableMatrix_apply_ne ρ (Finset.ne_of_mem_erase hj).symm, abs_of_nonneg hρ]
  rw [hsum, Finset.sum_const, nsmul_eq_mul, Finset.card_erase_of_mem (Finset.mem_univ i),
    Finset.card_univ, Nat.cast_sub hcard1, Nat.cast_one]

/-- Local diagonal-dominance parameter of `symmExchangeableMatrix ι ρ` at every product `i`
equals `(|ι| - 1) ρ` when `0 ≤ ρ`. -/
theorem localDiagDomAbs_symmExchangeableMatrix [Fintype ι] [DecidableEq ι] {ρ : ℝ} (hρ : 0 ≤ ρ)
    (i : ι) :
    localDiagDomAbs (symmExchangeableMatrix ι ρ) i = ((Fintype.card ι : ℝ) - 1) * ρ := by
  rw [localDiagDomAbs_def, symmExchangeableMatrix_rowAbsSum hρ i,
    symmExchangeableMatrix_apply_diag]
  ring

/-- Row diagonal dominance bound for `symmExchangeableMatrix ι ρ` with parameter
`μ = (|ι| - 1) ρ` when `0 ≤ ρ`. -/
theorem symmExchangeableMatrix_diagDom [Fintype ι] [DecidableEq ι] {ρ : ℝ} (hρ : 0 ≤ ρ)
    (i : ι) :
    ∑ j ∈ Finset.univ.erase i, |symmExchangeableMatrix ι ρ i j| ≤
      (((Fintype.card ι : ℝ) - 1) * ρ) * |symmExchangeableMatrix ι ρ i i| := by
  rw [symmExchangeableMatrix_rowAbsSum hρ i, symmExchangeableMatrix_apply_diag, abs_neg,
    abs_one, mul_one]

/-- Two-sided diagonal dominance bound for `symmExchangeableMatrix ι ρ` with parameter
`μ = (|ι| - 1) ρ` when `0 ≤ ρ`. -/
theorem symmExchangeableMatrix_twoSided_diagDom [Fintype ι] [DecidableEq ι] {ρ : ℝ} (hρ : 0 ≤ ρ)
    (i : ι) :
    max (∑ j ∈ Finset.univ.erase i, |symmExchangeableMatrix ι ρ i j|)
      (∑ j ∈ Finset.univ.erase i, |symmExchangeableMatrix ι ρ j i|) ≤
      (((Fintype.card ι : ℝ) - 1) * ρ) * |symmExchangeableMatrix ι ρ i i| := by
  have hcol : ∑ j ∈ Finset.univ.erase i, |symmExchangeableMatrix ι ρ j i| =
      ∑ j ∈ Finset.univ.erase i, |symmExchangeableMatrix ι ρ i j| :=
    Finset.sum_congr rfl fun j _ ↦ by rw [(isSymm_symmExchangeableMatrix ρ).apply j i]
  rw [hcol, max_self]; exact symmExchangeableMatrix_diagDom hρ i

/-- Strict diagonal dominance of `symmExchangeableMatrix ι ρ` holds if and only if
`(|ι| - 1) ρ < 1`. -/
theorem symmExchangeableMatrix_strictDiagDom_iff [Fintype ι] [DecidableEq ι] {ρ : ℝ}
    (hρ : 0 ≤ ρ) :
    ((Fintype.card ι : ℝ) - 1) * ρ < 1 ↔
      ∀ i : ι, ∑ j ∈ Finset.univ.erase i, |symmExchangeableMatrix ι ρ i j| <
        |symmExchangeableMatrix ι ρ i i| := by
  rcases isEmpty_or_nonempty ι with hE | ⟨⟨i₀⟩⟩
  · refine ⟨fun _ i ↦ hE.elim i, fun _ ↦ ?_⟩
    rw [Fintype.card_eq_zero, Nat.cast_zero]
    linarith
  · constructor
    · intro h i
      rw [symmExchangeableMatrix_rowAbsSum hρ i, symmExchangeableMatrix_apply_diag, abs_neg,
        abs_one]
      exact h
    · intro h
      have hi := h i₀
      rwa [symmExchangeableMatrix_rowAbsSum hρ i₀, symmExchangeableMatrix_apply_diag, abs_neg,
        abs_one] at hi

/-- When `2 ≤ |ι|` and `0 ≤ ρ`, strict diagonal dominance holds if and only if
`ρ < 1 / (|ι| - 1)`. -/
theorem symmExchangeableMatrix_strictDiagDom_iff_lt_inv [Fintype ι] [DecidableEq ι]
    (hcard : 2 ≤ Fintype.card ι) {ρ : ℝ} (hρ : 0 ≤ ρ) :
    ρ < 1 / ((Fintype.card ι : ℝ) - 1) ↔
      ∀ i : ι, ∑ j ∈ Finset.univ.erase i, |symmExchangeableMatrix ι ρ i j| <
        |symmExchangeableMatrix ι ρ i i| := by
  have hpos : (0 : ℝ) < (Fintype.card ι : ℝ) - 1 := by
    have h2 : (2 : ℝ) ≤ Fintype.card ι := by exact_mod_cast hcard
    linarith
  rw [← symmExchangeableMatrix_strictDiagDom_iff hρ, lt_div_iff₀ hpos, mul_comm]

end SymmetricModel

/-! ### Eigenvalues and Inverse of the Symmetric Demand Matrix -/

section SymmetricSpectrumAndInverse

variable {ι : Type*}

/-- Subspace `{v : ι → ℝ | (fun _ ↦ 1) ⬝ᵥ v = 0}` orthogonal to the all-ones vector. -/
noncomputable def onesOrthSubspace (ι : Type*) [Fintype ι] : Submodule ℝ (ι → ℝ) :=
  LinearMap.ker (dotProductBilin ℝ ℝ (fun _ : ι ↦ (1 : ℝ)))

theorem onesOrthSubspace_def (ι : Type*) [Fintype ι] :
    onesOrthSubspace ι = LinearMap.ker (dotProductBilin ℝ ℝ (fun _ : ι ↦ (1 : ℝ))) := by rfl

@[simp]
theorem mem_onesOrthSubspace_iff [Fintype ι] {v : ι → ℝ} :
    v ∈ onesOrthSubspace ι ↔ (fun _ : ι ↦ (1 : ℝ)) ⬝ᵥ v = 0 := by
  rw [onesOrthSubspace_def, LinearMap.mem_ker, dotProductBilin_apply_apply]

/-- The all-ones vector is an eigenvector of `symmExchangeableMatrix ι ρ` with eigenvalue
`-1 + (|ι| - 1) ρ`. -/
theorem symmExchangeableMatrix_mulVec_ones [Fintype ι] [DecidableEq ι] (ρ : ℝ) :
    symmExchangeableMatrix ι ρ *ᵥ (fun _ : ι ↦ (1 : ℝ)) =
      (-1 + ((Fintype.card ι : ℝ) - 1) * ρ) • (fun _ : ι ↦ (1 : ℝ)) := by
  ext i
  rw [symmExchangeableMatrix_def, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec,
    Matrix.one_mulVec, Pi.add_apply, Pi.smul_apply, Pi.smul_apply, Pi.smul_apply,
    smul_eq_mul, smul_eq_mul, smul_eq_mul]
  have hJ : (Matrix.of (fun _ _ : ι ↦ (1 : ℝ)) *ᵥ fun _ ↦ (1 : ℝ)) i = Fintype.card ι := by
    simp [Matrix.mulVec, dotProduct]
  rw [hJ]
  ring

/-- For nonempty finite `ι`, `fun _ ↦ 1` is an eigenvector of `Matrix.toLin' B` with eigenvalue
`-1 + (|ι| - 1) ρ`. -/
theorem symmExchangeableMatrix_hasEigenvector_ones [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (ρ : ℝ) :
    Module.End.HasEigenvector (Matrix.toLin' (symmExchangeableMatrix ι ρ))
      (-1 + ((Fintype.card ι : ℝ) - 1) * ρ) (fun _ : ι ↦ (1 : ℝ)) := by
  refine Module.End.hasEigenvector_iff.mpr ⟨?_, ?_⟩
  · rw [Module.End.mem_eigenspace_iff]
    exact symmExchangeableMatrix_mulVec_ones ρ
  · intro h0
    obtain ⟨i⟩ := ‹Nonempty ι›
    have hi := congrFun h0 i
    norm_num at hi

/-- For nonempty finite `ι`, `-1 + (|ι| - 1) ρ` is an eigenvalue of `symmExchangeableMatrix ι ρ`.
-/
theorem symmExchangeableMatrix_hasEigenvalue_ones [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (ρ : ℝ) :
    Module.End.HasEigenvalue (Matrix.toLin' (symmExchangeableMatrix ι ρ))
      (-1 + ((Fintype.card ι : ℝ) - 1) * ρ) :=
  (symmExchangeableMatrix_hasEigenvector_ones ρ).hasUnifEigenvalue

/-- Every vector orthogonal to the all-ones vector satisfies `B *ᵥ v = (-1 - ρ) • v`. -/
theorem symmExchangeableMatrix_mulVec_orth [Fintype ι] [DecidableEq ι] (ρ : ℝ) {v : ι → ℝ}
    (hv : (fun _ : ι ↦ (1 : ℝ)) ⬝ᵥ v = 0) :
    symmExchangeableMatrix ι ρ *ᵥ v = (-1 - ρ) • v := by
  ext i
  rw [symmExchangeableMatrix_def, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec,
    Matrix.one_mulVec, Pi.add_apply, Pi.smul_apply, Pi.smul_apply, Pi.smul_apply,
    smul_eq_mul, smul_eq_mul, smul_eq_mul]
  have hJ : (Matrix.of (fun _ _ : ι ↦ (1 : ℝ)) *ᵥ v) i = 0 := by
    simpa [Matrix.mulVec, dotProduct] using hv
  rw [hJ]
  ring

/-- For nonempty finite `ι`, the hyperplane orthogonal to the all-ones vector has dimension
`|ι| - 1`. -/
theorem symmExchangeableMatrix_onesOrth_finrank [Fintype ι] [Nonempty ι] :
    Module.finrank ℝ (onesOrthSubspace ι) = Fintype.card ι - 1 := by
  set f : Module.Dual ℝ (ι → ℝ) := dotProductBilin ℝ ℝ (fun _ : ι ↦ (1 : ℝ))
  have hf : f ≠ 0 := by
    intro h0
    have hval : f (fun _ : ι ↦ (1 : ℝ)) = 0 := by rw [h0]; rfl
    have hsum : f (fun _ : ι ↦ (1 : ℝ)) = (Fintype.card ι : ℝ) := by
      simp [f, dotProduct]
    have hpos : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.mpr Fintype.card_pos
    linarith
  have hfin := Module.Dual.finrank_ker_add_one_of_ne_zero hf
  rw [Module.finrank_fintype_fun_eq_card] at hfin
  dsimp only [f] at hfin
  rw [onesOrthSubspace_def]
  omega

/-- Every vector orthogonal to the all-ones vector lies in the `(-1 - ρ)`-eigenspace of
`symmExchangeableMatrix ι ρ`. -/
theorem symmExchangeableMatrix_onesOrth_le_eigenspace [Fintype ι] [DecidableEq ι] (ρ : ℝ) :
    onesOrthSubspace ι ≤
      Module.End.eigenspace (Matrix.toLin' (symmExchangeableMatrix ι ρ)) (-1 - ρ) := by
  intro v hv
  rw [mem_onesOrthSubspace_iff] at hv
  rw [Module.End.mem_eigenspace_iff]
  exact symmExchangeableMatrix_mulVec_orth ρ hv

/-- When `ρ ≠ 0`, the `(-1 - ρ)`-eigenspace of `symmExchangeableMatrix ι ρ` equals
`onesOrthSubspace ι`. -/
theorem symmExchangeableMatrix_eigenspace_orth_eq [Fintype ι] [DecidableEq ι] {ρ : ℝ}
    (hρ : ρ ≠ 0) :
    Module.End.eigenspace (Matrix.toLin' (symmExchangeableMatrix ι ρ)) (-1 - ρ) =
      onesOrthSubspace ι := by
  refine le_antisymm ?_ (symmExchangeableMatrix_onesOrth_le_eigenspace ρ)
  intro v hv
  rw [mem_onesOrthSubspace_iff]
  rcases isEmpty_or_nonempty ι with hE | ⟨⟨i⟩⟩
  · simp [dotProduct]
  · rw [Module.End.mem_eigenspace_iff] at hv
    have hi := congrFun hv i
    rw [Matrix.toLin'_apply, symmExchangeableMatrix_def, Matrix.add_mulVec, Matrix.smul_mulVec,
      Matrix.smul_mulVec, Matrix.one_mulVec, Pi.add_apply, Pi.smul_apply, Pi.smul_apply,
      Pi.smul_apply, smul_eq_mul, smul_eq_mul, smul_eq_mul] at hi
    have hJ : (Matrix.of (fun _ _ : ι ↦ (1 : ℝ)) *ᵥ v) i = (fun _ : ι ↦ (1 : ℝ)) ⬝ᵥ v := by
      simp [Matrix.mulVec, dotProduct]
    rw [hJ] at hi
    have hmul : ρ * ((fun _ : ι ↦ (1 : ℝ)) ⬝ᵥ v) = 0 := by linarith
    exact (mul_eq_zero.mp hmul).resolve_left hρ

/-- When `ρ ≠ 0` and `ι` is nonempty, the `(-1 - ρ)`-eigenspace has multiplicity `|ι| - 1`. -/
theorem symmExchangeableMatrix_finrank_eigenspace_orth [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {ρ : ℝ} (hρ : ρ ≠ 0) :
    Module.finrank ℝ
        (Module.End.eigenspace (Matrix.toLin' (symmExchangeableMatrix ι ρ)) (-1 - ρ)) =
      Fintype.card ι - 1 := by
  rw [symmExchangeableMatrix_eigenspace_orth_eq hρ, symmExchangeableMatrix_onesOrth_finrank]

/-- When `2 ≤ |ι|`, `-1 - ρ` is an eigenvalue of `symmExchangeableMatrix ι ρ`. -/
theorem symmExchangeableMatrix_hasEigenvalue_orth [Fintype ι] [DecidableEq ι]
    (hcard : 2 ≤ Fintype.card ι) (ρ : ℝ) :
    Module.End.HasEigenvalue (Matrix.toLin' (symmExchangeableMatrix ι ρ)) (-1 - ρ) := by
  have : Nonempty ι := Fintype.card_pos_iff.mp (by omega)
  rw [Module.End.hasEigenvalue_iff]
  intro hbot
  have hle := Submodule.finrank_mono (symmExchangeableMatrix_onesOrth_le_eigenspace (ι := ι) ρ)
  rw [symmExchangeableMatrix_onesOrth_finrank, hbot, finrank_bot] at hle
  omega

/-- Explicit Sherman–Morrison inverse of `symmExchangeableMatrix ι ρ` when `0 ≤ ρ` and
`(|ι| - 1) ρ < 1`. -/
theorem symmExchangeableMatrix_inv [Fintype ι] [DecidableEq ι] {ρ : ℝ} (hρ : 0 ≤ ρ)
    (hμ : ((Fintype.card ι : ℝ) - 1) * ρ < 1) :
    (symmExchangeableMatrix ι ρ)⁻¹ =
      -(1 / (1 + ρ)) • (1 : Matrix ι ι ℝ) -
        (ρ / ((1 + ρ) * (1 - ((Fintype.card ι : ℝ) - 1) * ρ))) •
          Matrix.of (fun _ _ ↦ (1 : ℝ)) := by
  set J : Matrix ι ι ℝ := Matrix.of (fun _ _ ↦ (1 : ℝ))
  set μ : ℝ := ((Fintype.card ι : ℝ) - 1) * ρ
  set c₁ : ℝ := -(1 / (1 + ρ))
  set c₂ : ℝ := -(ρ / ((1 + ρ) * (1 - μ)))
  have hJJ : J * J = (Fintype.card ι : ℝ) • J := by
    ext i k
    simp [J, Matrix.mul_apply]
  have hmul : symmExchangeableMatrix ι ρ * (c₁ • (1 : Matrix ι ι ℝ) + c₂ • J) = 1 := by
    have hdef : symmExchangeableMatrix ι ρ = -(1 + ρ) • (1 : Matrix ι ι ℝ) + ρ • J :=
      symmExchangeableMatrix_def ρ
    rw [hdef]
    simp only [Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul,
      Matrix.one_mul, Matrix.mul_one, hJJ, smul_add, smul_smul]
    have h1ρ : 1 + ρ ≠ 0 := by linarith
    have h1μ : 1 - μ ≠ 0 := by linarith
    have hdiag : c₁ * -(1 + ρ) = 1 := by
      dsimp only [c₁]
      field_simp
    have hoff : c₁ * ρ + (c₂ * -(1 + ρ) + c₂ * (ρ * (Fintype.card ι : ℝ))) = 0 := by
      dsimp only [c₁, c₂]
      have hnum : -(ρ * (1 - μ)) + ((1 + ρ) * ρ - ρ * (ρ * (Fintype.card ι : ℝ))) = 0 := by
        dsimp only [μ]
        ring
      calc
        -(1 / (1 + ρ)) * ρ + (-(ρ / ((1 + ρ) * (1 - μ))) * -(1 + ρ) +
            -(ρ / ((1 + ρ) * (1 - μ))) * (ρ * (Fintype.card ι : ℝ)))
            = (-(ρ * (1 - μ)) + ((1 + ρ) * ρ - ρ * (ρ * (Fintype.card ι : ℝ)))) /
                ((1 + ρ) * (1 - μ)) := by
              field_simp [h1ρ, h1μ]
              ring
        _ = 0 := by rw [hnum, zero_div]
    rw [add_assoc, ← add_smul, ← add_smul, hdiag, hoff, one_smul, zero_smul, add_zero]
  rw [Matrix.inv_eq_right_inv hmul]
  ext i j
  simp [c₁, c₂, μ, sub_eq_add_neg, neg_smul]

end SymmetricSpectrumAndInverse

/-! ### Centralized Optimum and Nash Equilibrium in the Symmetric Model -/

section SymmetricSolutions

variable {ι : Type*} [DecidableEq ι]

/-- Matrix formula `A^NE = -(2 + ρ) I + ρ 1 1ᵀ` for the Nash matrix of the symmetric
exchangeable model. -/
theorem nashMatrix_symmExchangeableMatrix_eq (ρ : ℝ) :
    nashMatrix (symmExchangeableMatrix ι ρ) =
      -(2 + ρ) • (1 : Matrix ι ι ℝ) + ρ • Matrix.of (fun _ _ ↦ (1 : ℝ)) := by
  ext i j
  rw [nashMatrix_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.smul_apply,
    Matrix.one_apply, Matrix.of_apply, smul_eq_mul, smul_eq_mul]
  split_ifs with h
  · rw [symmExchangeableMatrix_apply_diag]
    ring
  · rw [symmExchangeableMatrix_apply_ne ρ h]
    ring

variable [Fintype ι]

private lemma symmExchangeableMatrix_inv_mulVec_const {ρ : ℝ} (hρ : 0 ≤ ρ)
    (hμ : ((Fintype.card ι : ℝ) - 1) * ρ < 1) (a : ℝ) :
    (symmExchangeableMatrix ι ρ)⁻¹ *ᵥ (fun _ ↦ a) =
      -(a / (1 - ((Fintype.card ι : ℝ) - 1) * ρ)) • (fun _ : ι ↦ (1 : ℝ)) := by
  set μ : ℝ := ((Fintype.card ι : ℝ) - 1) * ρ
  have h1ρ : 1 + ρ ≠ 0 := by linarith
  have h1μ : 1 - μ ≠ 0 := by linarith
  have hcoeff :
      -(1 / (1 + ρ)) * a - ρ / ((1 + ρ) * (1 - μ)) * ((Fintype.card ι : ℝ) * a) =
        -(a / (1 - μ)) := by
    have hμ' : 1 - μ + ρ * (Fintype.card ι : ℝ) = 1 + ρ := by
      dsimp only [μ]
      ring
    calc
      -(1 / (1 + ρ)) * a - ρ / ((1 + ρ) * (1 - μ)) * ((Fintype.card ι : ℝ) * a)
          = -(a * (1 - μ + ρ * (Fintype.card ι : ℝ))) / ((1 + ρ) * (1 - μ)) := by
            field_simp [h1ρ, h1μ]
            ring
      _ = -(a * (1 + ρ)) / ((1 + ρ) * (1 - μ)) := by rw [hμ']
      _ = -(a / (1 - μ)) := by field_simp [h1ρ, h1μ]
  rw [symmExchangeableMatrix_inv hρ hμ, Matrix.sub_mulVec, Matrix.smul_mulVec,
    Matrix.smul_mulVec, Matrix.one_mulVec]
  ext i
  have hJ : (Matrix.of (fun _ _ : ι ↦ (1 : ℝ)) *ᵥ fun _ ↦ a) i = (Fintype.card ι : ℝ) * a := by
    simp [Matrix.mulVec, dotProduct]
  rw [Pi.sub_apply, Pi.smul_apply, Pi.smul_apply, hJ, Pi.smul_apply]
  simp only [smul_eq_mul, mul_one]
  exact hcoeff

/-- Closed-form centralized optimal price vector `p* = (a / (2 (1 - μ))) 1` for the symmetric
exchangeable model with symmetric intercept vector `fun _ ↦ a`. -/
theorem symmExchangeable_centralOptimalPrice {ρ : ℝ} (hρ : 0 ≤ ρ)
    (hμ : ((Fintype.card ι : ℝ) - 1) * ρ < 1) (a : ℝ) :
    centralOptimalPrice (symmExchangeableMatrix ι ρ) (fun _ ↦ a) =
      (a / (2 * (1 - ((Fintype.card ι : ℝ) - 1) * ρ))) • (fun _ : ι ↦ (1 : ℝ)) := by
  rw [centralOptimalPrice_def, symmPart_eq_self (isSymm_symmExchangeableMatrix ρ),
    symmExchangeableMatrix_inv_mulVec_const hρ hμ a, smul_smul]
  congr 1
  have h1μ : 1 - ((Fintype.card ι : ℝ) - 1) * ρ ≠ 0 := by linarith
  field_simp

/-- Closed-form centralized optimal revenue `R(p*) = |ι| a^2 / (4 (1 - μ))` for the symmetric
exchangeable model with symmetric intercept vector `fun _ ↦ a`. -/
theorem symmExchangeable_centralOptimalRevenue {ρ : ℝ} (hρ : 0 ≤ ρ)
    (hμ : ((Fintype.card ι : ℝ) - 1) * ρ < 1) (a : ℝ) :
    revenue (fun _ ↦ a) (symmExchangeableMatrix ι ρ)
        (centralOptimalPrice (symmExchangeableMatrix ι ρ) (fun _ ↦ a)) =
      (Fintype.card ι : ℝ) * a ^ 2 / (4 * (1 - ((Fintype.card ι : ℝ) - 1) * ρ)) := by
  rw [revenue_centralOptimalPrice (fun _ ↦ a) (symmExchangeableMatrix_diag_neg ρ) hμ
      (symmExchangeableMatrix_twoSided_diagDom hρ),
    symmPart_eq_self (isSymm_symmExchangeableMatrix ρ),
    symmExchangeableMatrix_inv_mulVec_const hρ hμ a, dotProduct_smul, smul_eq_mul]
  have hdot : ((fun _ : ι ↦ a) ⬝ᵥ fun _ : ι ↦ (1 : ℝ)) = (Fintype.card ι : ℝ) * a := by
    simp [dotProduct]
  rw [hdot]
  have h1μ : 1 - ((Fintype.card ι : ℝ) - 1) * ρ ≠ 0 := by linarith
  field_simp

/-- The all-ones vector is an eigenvector of `nashMatrix (symmExchangeableMatrix ι ρ)` with
eigenvalue `-(2 - (|ι| - 1) ρ)`. -/
theorem nashMatrix_symmExchangeableMatrix_mulVec_ones (ρ : ℝ) :
    nashMatrix (symmExchangeableMatrix ι ρ) *ᵥ (fun _ : ι ↦ (1 : ℝ)) =
      -(2 - ((Fintype.card ι : ℝ) - 1) * ρ) • (fun _ : ι ↦ (1 : ℝ)) := by
  ext i
  rw [nashMatrix_symmExchangeableMatrix_eq, Matrix.add_mulVec, Matrix.smul_mulVec,
    Matrix.smul_mulVec, Matrix.one_mulVec, Pi.add_apply, Pi.smul_apply, Pi.smul_apply,
    Pi.smul_apply, smul_eq_mul, smul_eq_mul, smul_eq_mul]
  have hJ : (Matrix.of (fun _ _ : ι ↦ (1 : ℝ)) *ᵥ fun _ ↦ (1 : ℝ)) i = Fintype.card ι := by
    simp [Matrix.mulVec, dotProduct]
  rw [hJ]
  ring

/-- Any vector orthogonal to the all-ones vector is scaled by `-(2 + ρ)` under
`nashMatrix (symmExchangeableMatrix ι ρ)`. -/
theorem nashMatrix_symmExchangeableMatrix_mulVec_orth (ρ : ℝ) {v : ι → ℝ}
    (hv : (fun _ : ι ↦ (1 : ℝ)) ⬝ᵥ v = 0) :
    nashMatrix (symmExchangeableMatrix ι ρ) *ᵥ v = -(2 + ρ) • v := by
  rw [nashMatrix_symmExchangeableMatrix_eq, Matrix.add_mulVec, Matrix.smul_mulVec,
    Matrix.smul_mulVec, Matrix.one_mulVec]
  have hJ : Matrix.of (fun _ _ : ι ↦ (1 : ℝ)) *ᵥ v = 0 := by
    ext i
    simpa [Matrix.mulVec, dotProduct] using hv
  rw [hJ, smul_zero, add_zero]

/-- Closed-form Nash equilibrium price vector `p^NE = (a / (2 - μ)) 1` for the symmetric
exchangeable model with symmetric intercept vector `fun _ ↦ a`. -/
theorem symmExchangeable_nashEquilibriumPrice {ρ : ℝ} (hρ : 0 ≤ ρ)
    (hμ : ((Fintype.card ι : ℝ) - 1) * ρ < 1) (a : ℝ) :
    nashEquilibriumPrice (symmExchangeableMatrix ι ρ) (fun _ ↦ a) =
      (a / (2 - ((Fintype.card ι : ℝ) - 1) * ρ)) • (fun _ : ι ↦ (1 : ℝ)) := by
  set pNE : ι → ℝ := (a / (2 - ((Fintype.card ι : ℝ) - 1) * ρ)) • (fun _ : ι ↦ (1 : ℝ))
  have hunit : IsUnit (nashMatrix (symmExchangeableMatrix ι ρ)) :=
    nashMatrix_isUnit (symmExchangeableMatrix_diag_neg ρ) hμ
      (symmExchangeableMatrix_twoSided_diagDom hρ)
  have hdet : IsUnit (nashMatrix (symmExchangeableMatrix ι ρ)).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp hunit
  have hAp : nashMatrix (symmExchangeableMatrix ι ρ) *ᵥ pNE = -(fun _ ↦ a) := by
    rw [Matrix.mulVec_smul, nashMatrix_symmExchangeableMatrix_mulVec_ones, smul_smul]
    ext i
    have h2μ : 2 - ((Fintype.card ι : ℝ) - 1) * ρ ≠ 0 := by linarith
    simp only [Pi.smul_apply, Pi.neg_apply, smul_eq_mul, mul_one]
    field_simp
  calc
    nashEquilibriumPrice (symmExchangeableMatrix ι ρ) (fun _ ↦ a)
        = -((nashMatrix (symmExchangeableMatrix ι ρ))⁻¹ *ᵥ (fun _ ↦ a)) :=
          nashEquilibriumPrice_def _ _
    _ = (nashMatrix (symmExchangeableMatrix ι ρ))⁻¹ *ᵥ (-(fun _ ↦ a)) :=
          (Matrix.mulVec_neg _ _).symm
    _ = (nashMatrix (symmExchangeableMatrix ι ρ))⁻¹ *ᵥ
          (nashMatrix (symmExchangeableMatrix ι ρ) *ᵥ pNE) := by rw [hAp]
    _ = ((nashMatrix (symmExchangeableMatrix ι ρ))⁻¹ *
          nashMatrix (symmExchangeableMatrix ι ρ)) *ᵥ pNE := Matrix.mulVec_mulVec _ _ _
    _ = pNE := by rw [Matrix.nonsing_inv_mul _ hdet, Matrix.one_mulVec]

/-- Closed-form Nash equilibrium revenue `R(p^NE) = |ι| a^2 / (2 - μ)^2` for the symmetric
exchangeable model with symmetric intercept vector `fun _ ↦ a`. -/
theorem symmExchangeable_nashEquilibriumRevenue {ρ : ℝ} (hρ : 0 ≤ ρ)
    (hμ : ((Fintype.card ι : ℝ) - 1) * ρ < 1) (a : ℝ) :
    revenue (fun _ ↦ a) (symmExchangeableMatrix ι ρ)
        (nashEquilibriumPrice (symmExchangeableMatrix ι ρ) (fun _ ↦ a)) =
      (Fintype.card ι : ℝ) * a ^ 2 / (2 - ((Fintype.card ι : ℝ) - 1) * ρ) ^ 2 := by
  rw [symmExchangeable_nashEquilibriumPrice hρ hμ, revenue_def]
  set μ : ℝ := ((Fintype.card ι : ℝ) - 1) * ρ
  have hBmul : symmExchangeableMatrix ι ρ *ᵥ ((a / (2 - μ)) • fun _ : ι ↦ (1 : ℝ)) =
      ((a / (2 - μ)) * (-1 + μ)) • fun _ : ι ↦ (1 : ℝ) := by
    rw [Matrix.mulVec_smul, symmExchangeableMatrix_mulVec_ones, smul_smul, mul_comm]
  rw [hBmul, dotProduct_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul,
    smul_eq_mul]
  have hdot1 : ((fun _ : ι ↦ a) ⬝ᵥ fun _ : ι ↦ (1 : ℝ)) = (Fintype.card ι : ℝ) * a := by
    simp [dotProduct]
  have hdot2 : ((fun _ : ι ↦ (1 : ℝ)) ⬝ᵥ fun _ : ι ↦ (1 : ℝ)) = (Fintype.card ι : ℝ) := by
    simp [dotProduct]
  rw [hdot1, hdot2]
  have h2μ : 2 - μ ≠ 0 := by linarith
  field_simp
  ring

end SymmetricSolutions

/-! ### Tightness of the Price of Anarchy Bound -/

section TightnessAndNonneg

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- At the Nash equilibrium `nashEquilibriumPrice B b`, aggregate equilibrium revenue is
nonnegative because every player can unilaterally deviate to price `0` for zero payoff. -/
theorem revenue_nashEquilibriumPrice_nonneg {B : Matrix ι ι ℝ} {μ : ℝ} (b : ι → ℝ)
    (hB_neg : ∀ i, B i i < 0) (hμ1 : μ < 1)
    (hB_dom : ∀ i, max (∑ j ∈ Finset.univ.erase i, |B i j|)
      (∑ j ∈ Finset.univ.erase i, |B j i|) ≤ μ * |B i i|) :
    0 ≤ revenue b B (nashEquilibriumPrice B b) := by
  have hpNE : IsPricingNashEquilibrium b B (nashEquilibriumPrice B b) :=
    (existsUnique_isPricingNashEquilibrium b hB_neg hμ1 hB_dom).2
  rw [← sum_pricingPayoff_eq_revenue]
  refine Finset.sum_nonneg fun i _ ↦ ?_
  have hdev := (isPricingNashEquilibrium_iff.mp hpNE) i 0
  have hzero : pricingPayoff b B i (Function.update (nashEquilibriumPrice B b) i 0) = 0 := by
    rw [pricingPayoff_apply, Function.update_self, zero_mul]
  linarith

/-- Under negative own-price effects and two-sided strict diagonal dominance,
`priceOfAnarchy B b` is nonnegative for every intercept vector `b`. -/
theorem priceOfAnarchy_nonneg_of_diagDom {B : Matrix ι ι ℝ} {μ : ℝ} (b : ι → ℝ)
    (hB_neg : ∀ i, B i i < 0) (hμ1 : μ < 1)
    (hB_dom : ∀ i, max (∑ j ∈ Finset.univ.erase i, |B i j|)
      (∑ j ∈ Finset.univ.erase i, |B j i|) ≤ μ * |B i i|) :
    0 ≤ priceOfAnarchy B b := by
  rw [priceOfAnarchy_def]
  have hnum := revenue_nashEquilibriumPrice_nonneg b hB_neg hμ1 hB_dom
  have hmax : revenue b B 0 ≤ revenue b B (centralOptimalPrice B b) :=
    centralOptimalPrice_isMax b hB_neg hμ1 hB_dom (Set.mem_univ 0)
  have h0 : revenue b B 0 = 0 := by
    rw [revenue_def, Matrix.mulVec_zero, dotProduct_zero, dotProduct_zero, add_zero]
  have hden : 0 ≤ revenue b B (centralOptimalPrice B b) := by linarith
  exact div_nonneg hnum hden

/-- Exact Price of Anarchy for the symmetric exchangeable model at any nonzero symmetric intercept
vector `a • 1`: `PoA(a • 1) = 4(1 - μ) / (2 - μ)^2`. -/
theorem symmExchangeable_priceOfAnarchy [Nonempty ι] {ρ : ℝ} (hρ : 0 ≤ ρ)
    (hμ : ((Fintype.card ι : ℝ) - 1) * ρ < 1) {a : ℝ} (ha : a ≠ 0) :
    priceOfAnarchy (symmExchangeableMatrix ι ρ) (fun _ ↦ a) =
      poaBoundFun (((Fintype.card ι : ℝ) - 1) * ρ) := by
  rw [priceOfAnarchy_def, symmExchangeable_nashEquilibriumRevenue hρ hμ a,
    symmExchangeable_centralOptimalRevenue hρ hμ a, poaBoundFun_def]
  have hcard : (Fintype.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have h1μ : 1 - ((Fintype.card ι : ℝ) - 1) * ρ ≠ 0 := by linarith
  have h2μ : 2 - ((Fintype.card ι : ℝ) - 1) * ρ ≠ 0 := by linarith
  field_simp

/-- Tightness upper bound on the worst-case Price of Anarchy:
`minPriceOfAnarchy (symmExchangeableMatrix ι ρ) ≤ 4(1 - μ) / (2 - μ)^2`. -/
theorem minPriceOfAnarchy_symmExchangeable_le [Nonempty ι] {ρ : ℝ} (hρ : 0 ≤ ρ)
    (hμ : ((Fintype.card ι : ℝ) - 1) * ρ < 1) :
    minPriceOfAnarchy (symmExchangeableMatrix ι ρ) ≤
      poaBoundFun (((Fintype.card ι : ℝ) - 1) * ρ) := by
  rw [minPriceOfAnarchy_def]
  have hbdd : BddBelow
      {r : ℝ | ∃ b : ι → ℝ, b ≠ 0 ∧ priceOfAnarchy (symmExchangeableMatrix ι ρ) b = r} := by
    refine ⟨0, fun r hr ↦ ?_⟩
    obtain ⟨b, _, rfl⟩ := hr
    exact priceOfAnarchy_nonneg_of_diagDom b (symmExchangeableMatrix_diag_neg ρ) hμ
      (symmExchangeableMatrix_twoSided_diagDom hρ)
  have hne : (fun _ : ι ↦ (1 : ℝ)) ≠ 0 := fun h0 ↦ by
    obtain ⟨i⟩ := ‹Nonempty ι›; have hi := congrFun h0 i; norm_num at hi
  have hmem : poaBoundFun (((Fintype.card ι : ℝ) - 1) * ρ) ∈
      {r : ℝ | ∃ b : ι → ℝ, b ≠ 0 ∧ priceOfAnarchy (symmExchangeableMatrix ι ρ) b = r} :=
    ⟨fun _ ↦ 1, hne, symmExchangeable_priceOfAnarchy hρ hμ one_ne_zero⟩
  exact csInf_le hbdd hmem

end TightnessAndNonneg

end Papers.arxiv_2601_18117
