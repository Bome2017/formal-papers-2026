/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Weiqi Jiang, "Discrete Concavity of
   Token-Graph Spectral Radii via Lorentzian Semigroups", arXiv:2609.25037,
   https://arxiv.org/abs/2609.25037v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.Matrix.SymmetricPerron
public import Papers.arxiv_2609_25037.TokenMatrix
public import TauCeti.Analysis.Matrix.Spectrum

import PaperLib.Combinatorics.SpectralGraph.SpectralRadius
import TauCeti.LinearAlgebra.Matrix.PerronFrobenius.Nonnegative

/-!
# Metzler Positivity, Shifted Perron Witness, Spectral Expansion, and Large-Time Limits

Formalizes the Metzler positivity, shifted Perron–Frobenius witness, spectral expansion of the
heat content, large-time exponential growth rate, and top-eigenspace projection limit from
Sections 5–7 of `arXiv:2609.25037v1` (`main.tex`) inside
`namespace Papers.arxiv_2609_25037`.

## Main declarations

- **Metzler exponential positivity (`eq:metzler-exponential`)**:
  `exp_tokenHamiltonian_eq_exp_neg_smul_exp_shifted`,
  `isEntrywiseNonneg_exp_tokenHamiltonian`, `exp_tokenHamiltonian_mulVec_ones_nonneg`.
- **Shifted Perron–Frobenius witness (`eq:perron-shift`)**: `perronShiftConst`,
  `zero_le_perronShiftConst`, `tokenDeg_neg_mul_le_perronShiftConst`,
  `shiftedTokenHamiltonian`, `isSymm_shiftedTokenHamiltonian`,
  `isHermitian_shiftedTokenHamiltonian`, `isEntrywiseNonneg_shiftedTokenHamiltonian`,
  `exists_nonneg_topEigenvector_tokenHamiltonian`.
- **Top eigenspace, spectral expansion, and positivity (`eq:spectral-expansion`)**:
  `tokenTopEigenspace`, `tokenTopProj`, `tokenTopProj_ones_ne_zero`,
  `exp_smul_mulVec_eigenvectorBasis`, `exp_smul_mulVec_eq_sum_eigenvectorBasis`,
  `posDef_exp_tokenHamiltonian`, `tokenHeatContent_eq_sum_eigenvalues`, `tokenHeatContent_pos`.
- **Large-time growth rate (`eq:growth-rate`) and projection limit (`eq:projection-limit`)**:
  `tokenTopProj_eq_sum_eigenvectorBasis`,
  `exists_eigenvalue_eq_topEigenvalue_and_repr_ones_ne_zero`,
  `tendsto_one_div_mul_log_tokenHeatContent`, `tendsto_exp_neg_smul_exp_mulVec`,
  `tendsto_exp_neg_smul_exp_mulVec_ones`, `tokenTopProj_ones_neg_one`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2609.25037v1`):
Section 5 (`eq:metzler-exponential`, strict positivity $a_k^{(\vartheta)}(t) > 0$),
Section 6 (`eq:perron-shift`, `eq:spectral-expansion`, `eq:growth-rate`), and
Section 7 (`eq:projection-limit`).

## Formalization Notes

None.
-/

@[expose] public section

open Filter WeightedGraph
open scoped Matrix RealInnerProductSpace Topology

namespace Papers.arxiv_2609_25037

/-! ### 1. Metzler Exponential Positivity (`eq:metzler-exponential`) -/

section MetzlerPositivity

variable {V : Type*}

/-- Shift identity `exp(t • H_k^(ϑ)) = exp(-(t * c)) • exp(t • (H_k^(ϑ) + c • 1))`. -/
theorem exp_tokenHamiltonian_eq_exp_neg_smul_exp_shifted [Fintype V] [DecidableEq V]
    (w : V → V → ℝ) (k : ℕ) (ϑ c t : ℝ) :
    NormedSpace.exp (t • tokenHamiltonian w k ϑ) =
      Real.exp (-(t * c)) •
        NormedSpace.exp (t • (tokenHamiltonian w k ϑ + c • (1 : Matrix _ _ ℝ))) := by
  have hsplit : t • tokenHamiltonian w k ϑ =
      (-(t * c)) • (1 : Matrix (TokenConfig V k) (TokenConfig V k) ℝ) +
        t • (tokenHamiltonian w k ϑ + c • (1 : Matrix (TokenConfig V k) (TokenConfig V k) ℝ)) := by
    rw [smul_add, smul_smul, neg_smul]
    abel
  have hcomm : Commute ((-(t * c)) • (1 : Matrix (TokenConfig V k) (TokenConfig V k) ℝ))
      (t • (tokenHamiltonian w k ϑ + c • (1 : Matrix (TokenConfig V k) (TokenConfig V k) ℝ))) :=
    (Commute.one_left _).smul_left _
  rw [hsplit, Matrix.exp_add_of_commute _ _ hcomm, Matrix.exp_smul_one, Matrix.smul_mul,
    Matrix.one_mul]

/-- For a graph weight `w` and `t ≥ 0`, `exp(t • H_k^(ϑ))` is entrywise nonnegative. -/
theorem isEntrywiseNonneg_exp_tokenHamiltonian [Fintype V] [DecidableEq V] {w : V → V → ℝ}
    (hw : IsGraphWeight w) (k : ℕ) (ϑ : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    Matrix.IsEntrywiseNonneg (NormedSpace.exp (t • tokenHamiltonian w k ϑ)) :=
  (Matrix.isMetzler_iff_forall_exp_nonneg (tokenHamiltonian w k ϑ)).mp
    (isMetzler_tokenHamiltonian hw k ϑ) t ht

/-- For a graph weight `w` and `t ≥ 0`, `exp(t • H_k^(ϑ)) *ᵥ 1_k` is entrywise nonnegative. -/
theorem exp_tokenHamiltonian_mulVec_ones_nonneg [Fintype V] [DecidableEq V] {w : V → V → ℝ}
    (hw : IsGraphWeight w) (k : ℕ) (ϑ : ℝ) {t : ℝ} (ht : 0 ≤ t) (S : TokenConfig V k) :
    0 ≤ (NormedSpace.exp (t • tokenHamiltonian w k ϑ) *ᵥ tokenOnes V k) S :=
  (isEntrywiseNonneg_exp_tokenHamiltonian hw k ϑ ht).mulVec_nonneg (fun _ ↦ zero_le_one) S

end MetzlerPositivity

/-! ### 2. Shifted Perron–Frobenius Witness (`eq:perron-shift`) -/

section ShiftedPerron

variable {V : Type*}

/-- Nonnegative diagonal shift constant `max_{S} {-(ϑ * d_k(S)), 0}` making `H_k^(ϑ) + c • 1`
entrywise nonnegative. -/
noncomputable def perronShiftConst [Fintype V] (w : V → V → ℝ) (k : ℕ) (ϑ : ℝ) : ℝ := by
  classical exact Finset.univ.fold max 0 (fun S : TokenConfig V k ↦ -(ϑ * tokenDeg w k S))

theorem perronShiftConst_def [Fintype V] (w : V → V → ℝ) (k : ℕ) (ϑ : ℝ) :
    perronShiftConst w k ϑ = by
      classical exact Finset.univ.fold max 0 (fun S : TokenConfig V k ↦ -(ϑ * tokenDeg w k S)) :=
  rfl

private lemma zero_le_fold_max {α : Type*} (s : Finset α) (f : α → ℝ) :
    0 ≤ s.fold max 0 f := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.fold_insert ha]
    exact le_max_of_le_right ih

private lemma le_fold_max {α : Type*} (s : Finset α) (f : α → ℝ) {x : α} (hx : x ∈ s) :
    f x ≤ s.fold max 0 f := by
  classical
  induction s using Finset.induction_on with
  | empty => exact absurd hx (Finset.notMem_empty x)
  | insert a s ha ih =>
    rw [Finset.fold_insert ha]
    rcases Finset.mem_insert.mp hx with rfl | hxs
    · exact le_max_left _ _
    · exact (ih hxs).trans (le_max_right _ _)

/-- `perronShiftConst w k ϑ` is nonnegative. -/
theorem zero_le_perronShiftConst [Fintype V] (w : V → V → ℝ) (k : ℕ) (ϑ : ℝ) :
    0 ≤ perronShiftConst w k ϑ := by
  classical
  rw [perronShiftConst_def]
  exact zero_le_fold_max Finset.univ (fun S : TokenConfig V k ↦ -(ϑ * tokenDeg w k S))

/-- `perronShiftConst w k ϑ` dominates `-(ϑ * tokenDeg w k S)` for every `S`. -/
theorem tokenDeg_neg_mul_le_perronShiftConst [Fintype V] (w : V → V → ℝ) (k : ℕ) (ϑ : ℝ)
    (S : TokenConfig V k) : -(ϑ * tokenDeg w k S) ≤ perronShiftConst w k ϑ := by
  classical
  rw [perronShiftConst_def]
  exact le_fold_max Finset.univ (fun T : TokenConfig V k ↦ -(ϑ * tokenDeg w k T))
    (Finset.mem_univ S)

/-- The shifted nonnegative Hamiltonian `B_k = H_k^(ϑ) + c • 1`. -/
noncomputable def shiftedTokenHamiltonian [Fintype V] (w : V → V → ℝ) (k : ℕ) (ϑ : ℝ) :
    Matrix (TokenConfig V k) (TokenConfig V k) ℝ := by
  classical exact tokenHamiltonian w k ϑ + perronShiftConst w k ϑ • (1 : Matrix _ _ ℝ)

theorem shiftedTokenHamiltonian_def [Fintype V] (w : V → V → ℝ) (k : ℕ) (ϑ : ℝ) :
    shiftedTokenHamiltonian w k ϑ = by
      classical exact tokenHamiltonian w k ϑ + perronShiftConst w k ϑ • (1 : Matrix _ _ ℝ) :=
  rfl

/-- Explicit `DecidableEq`-independent expansion of `shiftedTokenHamiltonian w k ϑ`. -/
theorem shiftedTokenHamiltonian_eq [Fintype V] [DecidableEq V] (w : V → V → ℝ) (k : ℕ)
    (ϑ : ℝ) :
    shiftedTokenHamiltonian w k ϑ =
      tokenHamiltonian w k ϑ + perronShiftConst w k ϑ • (1 : Matrix _ _ ℝ) := by
  classical rw [shiftedTokenHamiltonian_def]; convert rfl

/-- `shiftedTokenHamiltonian w k ϑ` is symmetric. -/
theorem isSymm_shiftedTokenHamiltonian [Fintype V] (w : V → V → ℝ) (k : ℕ) (ϑ : ℝ) :
    (shiftedTokenHamiltonian w k ϑ).IsSymm := by
  classical
  rw [shiftedTokenHamiltonian_eq]
  exact (isSymm_tokenHamiltonian w k ϑ).add ((Matrix.isSymm_one).smul _)

/-- `shiftedTokenHamiltonian w k ϑ` is Hermitian over `ℝ`. -/
theorem isHermitian_shiftedTokenHamiltonian [Fintype V] (w : V → V → ℝ) (k : ℕ) (ϑ : ℝ) :
    (shiftedTokenHamiltonian w k ϑ).IsHermitian :=
  Matrix.isHermitian_iff_isSymm.mpr (isSymm_shiftedTokenHamiltonian w k ϑ)

/-- For a graph weight `w`, `shiftedTokenHamiltonian w k ϑ` is entrywise nonnegative. -/
theorem isEntrywiseNonneg_shiftedTokenHamiltonian [Fintype V] {w : V → V → ℝ}
    (hw : IsGraphWeight w) (k : ℕ) (ϑ : ℝ) :
    Matrix.IsEntrywiseNonneg (shiftedTokenHamiltonian w k ϑ) := by
  classical
  intro S T
  rw [shiftedTokenHamiltonian_eq, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  by_cases hST : S = T
  · subst hST
    rw [Matrix.one_apply_eq, mul_one, tokenHamiltonian_def, Matrix.add_apply, Matrix.smul_apply,
      tokenAdjMatrix_apply_diag, zero_add, tokenDegMatrix_apply_diag, smul_eq_mul]
    linarith [tokenDeg_neg_mul_le_perronShiftConst w k ϑ S]
  · rw [Matrix.one_apply_ne hST, mul_zero, add_zero]
    exact isMetzler_tokenHamiltonian hw k ϑ S T hST

private lemma maxEigenvalue_add_smul_one {ι : Type*} [Fintype ι] [Nonempty ι] [DecidableEq ι]
    {A : Matrix ι ι ℝ} (hA : A.IsSymm) (c : ℝ) :
    (hA.add ((Matrix.isSymm_one (n := ι) (α := ℝ)).smul c)).maxEigenvalue =
      hA.maxEigenvalue + c := by
  let hB := hA.add ((Matrix.isSymm_one (n := ι) (α := ℝ)).smul c)
  have hquad : ∀ x : ι → ℝ,
      x ⬝ᵥ ((A + c • (1 : Matrix ι ι ℝ)) *ᵥ x) = x ⬝ᵥ (A *ᵥ x) + c * (x ⬝ᵥ x) := fun x ↦ by
    rw [Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_add, dotProduct_smul,
      smul_eq_mul]
  refine le_antisymm ?_ ?_
  · refine hB.maxEigenvalue_le_of_forall_le_dotProduct fun x ↦ ?_
    rw [hquad, add_mul]
    linarith [hA.dotProduct_mulVec_le_maxEigenvalue_mul x]
  · have hle : hA.maxEigenvalue ≤ hB.maxEigenvalue - c := by
      refine hA.maxEigenvalue_le_of_forall_le_dotProduct fun x ↦ ?_
      have hBx := hB.dotProduct_mulVec_le_maxEigenvalue_mul x
      rw [hquad] at hBx
      rw [sub_mul]
      linarith
    linarith

/-- Shifted Perron–Frobenius witness (`eq:perron-shift`): for `k ≤ Fintype.card V`, there exists a
nonzero nonnegative eigenvector `q` of `H_k^(ϑ)` with eigenvalue `h_k^(ϑ)` and `0 < q ⬝ᵥ 1_k`. -/
theorem exists_nonneg_topEigenvector_tokenHamiltonian [Fintype V] {w : V → V → ℝ}
    (hw : IsGraphWeight w) {k : ℕ} (hk : k ≤ Fintype.card V) (ϑ : ℝ) :
    ∃ q : TokenConfig V k → ℝ,
      (∀ S, 0 ≤ q S) ∧ q ≠ 0 ∧ 0 < q ⬝ᵥ tokenOnes V k ∧
        tokenHamiltonian w k ϑ *ᵥ q = tokenTopEigenvalue w k ϑ • q := by
  classical
  have hne : Nonempty (TokenConfig V k) := nonempty_tokenConfig hk
  set B := shiftedTokenHamiltonian w k ϑ
  set c := perronShiftConst w k ϑ
  have hBnn := isEntrywiseNonneg_shiftedTokenHamiltonian hw k ϑ
  obtain ⟨r, hr0, hspec, q, hq_nn, hq_ne, hBq⟩ := Matrix.exists_mulVec_eq_smul_of_nonneg hBnn
  have hr_eq : B.realSpectralRadius = r := by
    rw [Matrix.realSpectralRadius_def]
    change (spectralRadius ℂ (B.map (↑) : Matrix _ _ ℂ)).toReal = r
    rw [hspec, ENNReal.toReal_ofReal hr0]
  have hB_max : B.realSpectralRadius = (isSymm_shiftedTokenHamiltonian w k ϑ).maxEigenvalue :=
    (isSymm_shiftedTokenHamiltonian w k ϑ).realSpectralRadius_eq_maxEigenvalue_of_nonneg hBnn
  have hmax_B : (isSymm_shiftedTokenHamiltonian w k ϑ).maxEigenvalue =
      tokenTopEigenvalue w k ϑ + c := by
    rw [tokenTopEigenvalue_def]
    have hcongr : (isSymm_shiftedTokenHamiltonian w k ϑ).maxEigenvalue =
        ((isSymm_tokenHamiltonian w k ϑ).add
          ((Matrix.isSymm_one (n := TokenConfig V k) (α := ℝ)).smul c)).maxEigenvalue := by
      congr 1
    rw [hcongr, maxEigenvalue_add_smul_one]
  have hr_val : r = tokenTopEigenvalue w k ϑ + c := by
    rw [← hr_eq, hB_max, hmax_B]
  have hHq : tokenHamiltonian w k ϑ *ᵥ q = tokenTopEigenvalue w k ϑ • q := by
    have hadd : tokenHamiltonian w k ϑ *ᵥ q + c • q = r • q := by
      calc tokenHamiltonian w k ϑ *ᵥ q + c • q
          = (tokenHamiltonian w k ϑ + c • (1 : Matrix _ _ ℝ)) *ᵥ q := by
            rw [Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec]
        _ = B *ᵥ q := by dsimp only [B, c]; rw [shiftedTokenHamiltonian_eq]
        _ = r • q := hBq
    rw [hr_val] at hadd
    ext S
    have hS := congrFun hadd S
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hS ⊢
    linarith
  have hdot : 0 < q ⬝ᵥ tokenOnes V k := by
    obtain ⟨S₀, hS₀⟩ := Function.ne_iff.mp hq_ne
    have hpos₀ : 0 < q S₀ := (hq_nn S₀).lt_of_ne' hS₀
    simp only [dotProduct, tokenOnes_apply, mul_one]
    exact lt_of_lt_of_le hpos₀
      (Finset.single_le_sum (fun S _ ↦ hq_nn S) (Finset.mem_univ S₀))
  exact ⟨q, hq_nn, hq_ne, hdot, hHq⟩

end ShiftedPerron

/-! ### 3. Top Eigenspace, Spectral Expansion, and Positivity (`eq:spectral-expansion`) -/

section SpectralExpansion

variable {V : Type*}

/-- The top eigenspace of `H_k^(ϑ)` on `EuclideanSpace ℝ (TokenConfig V k)`. -/
noncomputable def tokenTopEigenspace [Fintype V] [DecidableEq V] (w : V → V → ℝ) (k : ℕ)
    (ϑ : ℝ) : Submodule ℝ (EuclideanSpace ℝ (TokenConfig V k)) :=
  Module.End.eigenspace (Matrix.toEuclideanLin (tokenHamiltonian w k ϑ))
    (tokenTopEigenvalue w k ϑ)

theorem tokenTopEigenspace_def [Fintype V] [DecidableEq V] (w : V → V → ℝ) (k : ℕ) (ϑ : ℝ) :
    tokenTopEigenspace w k ϑ =
      Module.End.eigenspace (Matrix.toEuclideanLin (tokenHamiltonian w k ϑ))
        (tokenTopEigenvalue w k ϑ) :=
  rfl

/-- `tokenTopEigenspace w k ϑ` admits an orthogonal projection in `EuclideanSpace`. -/
theorem hasOrthogonalProjection_tokenTopEigenspace [Fintype V] [DecidableEq V] (w : V → V → ℝ)
    (k : ℕ) (ϑ : ℝ) : (tokenTopEigenspace w k ϑ).HasOrthogonalProjection :=
  inferInstance

/-- The orthogonal projection `Π_k` onto the top eigenspace of `H_k^(ϑ)`. -/
noncomputable def tokenTopProj [Fintype V] [DecidableEq V] (w : V → V → ℝ) (k : ℕ) (ϑ : ℝ) :
    EuclideanSpace ℝ (TokenConfig V k) →L[ℝ] EuclideanSpace ℝ (TokenConfig V k) :=
  (tokenTopEigenspace w k ϑ).starProjection

theorem tokenTopProj_def [Fintype V] [DecidableEq V] (w : V → V → ℝ) (k : ℕ) (ϑ : ℝ) :
    tokenTopProj w k ϑ = (tokenTopEigenspace w k ϑ).starProjection :=
  rfl

/-- For `k ≤ Fintype.card V`, the orthogonal projection of `1_k` onto the top eigenspace of
`H_k^(ϑ)` is nonzero. -/
theorem tokenTopProj_ones_ne_zero [Fintype V] [DecidableEq V] {w : V → V → ℝ}
    (hw : IsGraphWeight w) {k : ℕ} (hk : k ≤ Fintype.card V) (ϑ : ℝ) :
    tokenTopProj w k ϑ (WithLp.toLp 2 (tokenOnes V k)) ≠ 0 := by
  obtain ⟨q, -, -, hdot, hHq⟩ := exists_nonneg_topEigenvector_tokenHamiltonian hw hk ϑ
  let qE : EuclideanSpace ℝ (TokenConfig V k) := WithLp.toLp 2 q
  let onesE : EuclideanSpace ℝ (TokenConfig V k) := WithLp.toLp 2 (tokenOnes V k)
  have hq_mem : qE ∈ tokenTopEigenspace w k ϑ := by
    rw [tokenTopEigenspace_def, Module.End.mem_eigenspace_iff]
    ext S
    simpa [qE, Matrix.toLpLin_apply] using congrFun hHq S
  have hsub_orth : onesE - tokenTopProj w k ϑ onesE ∈ (tokenTopEigenspace w k ϑ)ᗮ := by
    rw [tokenTopProj_def]
    exact (tokenTopEigenspace w k ϑ).sub_starProjection_mem_orthogonal onesE
  have hinner_zero : ⟪qE, onesE - tokenTopProj w k ϑ onesE⟫ = 0 :=
    (Submodule.mem_orthogonal _ _).mp hsub_orth qE hq_mem
  have hinner_eq : ⟪qE, tokenTopProj w k ϑ onesE⟫ = ⟪qE, onesE⟫ := by
    rw [inner_sub_right, sub_eq_zero] at hinner_zero
    exact hinner_zero.symm
  have hinner_pos : 0 < ⟪qE, onesE⟫ := by
    rw [EuclideanSpace.inner_toLp_toLp, star_trivial, dotProduct_comm]
    exact hdot
  intro hzero
  rw [hzero, inner_zero_right] at hinner_eq
  linarith

/-- Matrix exponential action on any eigenvector: `exp(t • A) *ᵥ v = exp(t * μ) • v`. -/
theorem exp_smul_mulVec_of_mulVec_eq_smul {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℝ) {v : ι → ℝ} {μ : ℝ} (hv : A *ᵥ v = μ • v) (t : ℝ) :
    NormedSpace.exp (t • A) *ᵥ v = Real.exp (t * μ) • v := by
  have hM : (t • A) *ᵥ v = (t * μ) • v := by
    rw [Matrix.smul_mulVec, hv, smul_smul]
  have hpow : ∀ m : ℕ, (t • A) ^ m *ᵥ v = (t * μ) ^ m • v := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [pow_succ', ← Matrix.mulVec_mulVec, ih, Matrix.mulVec_smul, hM, smul_smul,
        mul_comm _ (t * μ), ← pow_succ']
  ext i
  have hseries : HasSum (fun m : ℕ ↦ ((m.factorial⁻¹ : ℚ) • ((t • A) ^ m *ᵥ v) i))
      (Real.exp (t * μ) * v i) := by
    have hre := (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℚ) (t * μ)).mul_right (v i)
    rw [← Real.exp_eq_exp_ℝ] at hre
    refine hre.congr_fun fun m ↦ ?_
    rw [hpow m, Pi.smul_apply, smul_eq_mul, Rat.smul_def, Rat.smul_def]
    ring
  simpa [Pi.smul_apply, smul_eq_mul] using
    (hasSum_exp_mulVec (t • A) v i).unique hseries

/-- Exponential action on an eigenvector basis vector of a real Hermitian matrix. -/
theorem exp_smul_mulVec_eigenvectorBasis {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℝ} (hA : A.IsHermitian) (t : ℝ) (j : ι) :
    NormedSpace.exp (t • A) *ᵥ ⇑(hA.eigenvectorBasis j) =
      Real.exp (t * hA.eigenvalues j) • ⇑(hA.eigenvectorBasis j) :=
  exp_smul_mulVec_of_mulVec_eq_smul A (hA.mulVec_eigenvectorBasis j) t

/-- Spectral expansion of `exp(t • A) *ᵥ v` in the orthonormal eigenvector basis of a real
Hermitian matrix `A`. -/
theorem exp_smul_mulVec_eq_sum_eigenvectorBasis {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℝ} (hA : A.IsHermitian) (t : ℝ) (v : ι → ℝ) :
    NormedSpace.exp (t • A) *ᵥ v =
      ∑ j : ι,
        (Real.exp (t * hA.eigenvalues j) *
          hA.eigenvectorBasis.repr (WithLp.toLp 2 v) j) • ⇑(hA.eigenvectorBasis j) := by
  have hv_sum : v = ∑ j : ι,
      hA.eigenvectorBasis.repr (WithLp.toLp 2 v) j • ⇑(hA.eigenvectorBasis j) := by
    ext i
    simpa using congrArg (fun x : EuclideanSpace ℝ ι ↦ x i)
      (hA.eigenvectorBasis.sum_repr (WithLp.toLp 2 v)).symm
  conv_lhs => rw [hv_sum]
  rw [Matrix.mulVec_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Matrix.mulVec_smul, exp_smul_mulVec_eigenvectorBasis hA t j, smul_smul, mul_comm]

/-- Spectral expansion of the quadratic form `x ⬝ᵥ (exp(t • A) *ᵥ x)` for a real Hermitian
matrix `A`. -/
theorem dotProduct_exp_smul_mulVec_eq_sum_eigenvalues {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℝ} (hA : A.IsHermitian) (t : ℝ) (x : ι → ℝ) :
    x ⬝ᵥ (NormedSpace.exp (t • A) *ᵥ x) =
      ∑ j : ι,
        Real.exp (t * hA.eigenvalues j) *
          (hA.eigenvectorBasis.repr (WithLp.toLp 2 x) j) ^ 2 := by
  let b := hA.eigenvectorBasis
  let u : EuclideanSpace ℝ ι := WithLp.toLp 2 x
  have hinner : x ⬝ᵥ (NormedSpace.exp (t • A) *ᵥ x) =
      ⟪u, WithLp.toLp 2 (NormedSpace.exp (t • A) *ᵥ x)⟫ := by
    rw [EuclideanSpace.inner_toLp_toLp, star_trivial, dotProduct_comm]
  have hEx : WithLp.toLp 2 (NormedSpace.exp (t • A) *ᵥ x) =
      ∑ j : ι, (Real.exp (t * hA.eigenvalues j) * b.repr u j) • b j := by
    ext i
    simp [exp_smul_mulVec_eq_sum_eigenvectorBasis hA t x, b, u]
  rw [hinner]
  conv_lhs => rw [← b.sum_repr u, hEx]
  simp only [sum_inner, inner_sum, inner_smul_left, inner_smul_right, conj_trivial]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.sum_eq_single i]
  · simp [b.orthonormal.1 i]; ring
  · intro j _ hji
    simp [b.orthonormal.2 hji]
  · intro hi
    exact (hi (Finset.mem_univ i)).elim

/-- For every `t : ℝ`, `exp(t • H_k^(ϑ))` is symmetric positive definite. -/
theorem posDef_exp_tokenHamiltonian [Fintype V] [DecidableEq V] (w : V → V → ℝ) (k : ℕ)
    (ϑ t : ℝ) : (NormedSpace.exp (t • tokenHamiltonian w k ϑ)).PosDef := by
  let hH := isHermitian_tokenHamiltonian w k ϑ
  refine Matrix.PosDef.of_dotProduct_mulVec_pos
    ((hH.smul (IsSelfAdjoint.all t)).exp) fun x hx ↦ ?_
  rw [star_trivial, dotProduct_exp_smul_mulVec_eq_sum_eigenvalues hH t x]
  have hnorm_pos : 0 < ∑ j : TokenConfig V k,
      (hH.eigenvectorBasis.repr (WithLp.toLp 2 x) j) ^ 2 := by
    have hparseval := hH.eigenvectorBasis.sum_sq_norm_inner_right (WithLp.toLp 2 x)
    simp_rw [← hH.eigenvectorBasis.repr_apply_apply, Real.norm_eq_abs, sq_abs] at hparseval
    rw [← real_inner_self_eq_norm_sq, EuclideanSpace.inner_toLp_toLp, star_trivial] at hparseval
    rw [hparseval]
    exact (Matrix.dotProduct_self_star_pos_iff (v := x)).mpr (by simpa [star_trivial] using hx)
  obtain ⟨j₀, _, hj₀⟩ := Finset.exists_ne_zero_of_sum_ne_zero hnorm_pos.ne'
  have hj₀_pos : 0 < (hH.eigenvectorBasis.repr (WithLp.toLp 2 x) j₀) ^ 2 :=
    (sq_nonneg _).lt_of_ne' hj₀
  exact lt_of_lt_of_le (mul_pos (Real.exp_pos _) hj₀_pos)
    (Finset.single_le_sum (fun j _ ↦ mul_nonneg (Real.exp_pos _).le (sq_nonneg _))
      (Finset.mem_univ j₀))

/-- Spectral expansion of the heat content (`eq:spectral-expansion`):
`a_k^(ϑ)(t) = ∑ j, exp(t * λ_{k,j}) * ⟨1_k, v_{k,j}⟩^2`. -/
theorem tokenHeatContent_eq_sum_eigenvalues [Fintype V] [DecidableEq V] (w : V → V → ℝ) (k : ℕ)
    (ϑ t : ℝ) :
    tokenHeatContent w k ϑ t =
      ∑ j : TokenConfig V k,
        Real.exp (t * (isHermitian_tokenHamiltonian w k ϑ).eigenvalues j) *
          ((isHermitian_tokenHamiltonian w k ϑ).eigenvectorBasis.repr
            (WithLp.toLp 2 (tokenOnes V k)) j) ^ 2 := by
  rw [tokenHeatContent_eq,
    dotProduct_exp_smul_mulVec_eq_sum_eigenvalues (isHermitian_tokenHamiltonian w k ϑ) t]

/-- Strict positivity of the heat content `0 < a_k^(ϑ)(t)` for every `k ≤ Fintype.card V` and
every `t : ℝ`. -/
theorem tokenHeatContent_pos [Fintype V] (w : V → V → ℝ) {k : ℕ} (hk : k ≤ Fintype.card V)
    (ϑ t : ℝ) : 0 < tokenHeatContent w k ϑ t := by
  classical
  obtain ⟨S₀⟩ := nonempty_tokenConfig hk
  have hne : tokenOnes V k ≠ 0 :=
    Function.ne_iff.mpr ⟨S₀, by simp⟩
  rw [tokenHeatContent_eq]
  simpa [star_trivial] using
    (posDef_exp_tokenHamiltonian w k ϑ t).dotProduct_mulVec_pos hne

end SpectralExpansion

/-! ### 4. Large-Time Growth Rate (`eq:growth-rate`) and Projection Limit (`eq:projection-limit`) -/

section Asymptotics

variable {V : Type*}

/-- Every eigenvalue of `H_k^(ϑ)` is at most `tokenTopEigenvalue w k ϑ`. -/
theorem eigenvalues_tokenHamiltonian_le_topEigenvalue [Fintype V] [DecidableEq V]
    (w : V → V → ℝ) (k : ℕ) (ϑ : ℝ) (j : TokenConfig V k) :
    (isHermitian_tokenHamiltonian w k ϑ).eigenvalues j ≤ tokenTopEigenvalue w k ϑ := by
  let hH := isHermitian_tokenHamiltonian w k ϑ
  have hv0 : (⇑(hH.eigenvectorBasis j) : TokenConfig V k → ℝ) ≠ 0 := by
    intro h
    have h1 := hH.eigenvectorBasis.orthonormal.1 j
    have h0 : hH.eigenvectorBasis j = 0 := by ext S; exact congrFun h S
    simp [h0] at h1
  rw [tokenTopEigenvalue_def]
  exact ((isSymm_tokenHamiltonian w k ϑ).eigenvalue_mem_Icc_of_mulVec_eq_smul
    hv0 (hH.mulVec_eigenvectorBasis j)).2

/-- Spectral-basis expansion of the top-eigenspace orthogonal projection `tokenTopProj`. -/
theorem tokenTopProj_eq_sum_eigenvectorBasis [Fintype V] [DecidableEq V] (w : V → V → ℝ) (k : ℕ)
    (ϑ : ℝ) (v : TokenConfig V k → ℝ) :
    tokenTopProj w k ϑ (WithLp.toLp 2 v) =
      ∑ j : TokenConfig V k,
        (if (isHermitian_tokenHamiltonian w k ϑ).eigenvalues j = tokenTopEigenvalue w k ϑ
          then (isHermitian_tokenHamiltonian w k ϑ).eigenvectorBasis.repr
            (WithLp.toLp 2 v) j else 0) •
        (isHermitian_tokenHamiltonian w k ϑ).eigenvectorBasis j := by
  let hH := isHermitian_tokenHamiltonian w k ϑ
  let b := hH.eigenvectorBasis
  conv_lhs =>
    arg 2
    rw [← b.sum_repr (WithLp.toLp 2 v)]
  rw [map_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [map_smul, tokenTopProj_def]
  by_cases hj : hH.eigenvalues j = tokenTopEigenvalue w k ϑ
  · have hmem : b j ∈ tokenTopEigenspace w k ϑ := by
      rw [tokenTopEigenspace_def, Module.End.mem_eigenspace_iff,
        hH.toEuclideanLin_eigenvectorBasis, ← RCLike.real_smul_eq_coe_smul (K := ℝ), hj]
    rw [ite_eq_left_iff.mpr fun h ↦ absurd hj h,
      (tokenTopEigenspace w k ϑ).starProjection_eq_self_iff.mpr hmem]
  · have horth : b j ∈ (tokenTopEigenspace w k ϑ)ᗮ := by
      rw [Submodule.mem_orthogonal]
      intro y hy
      rw [tokenTopEigenspace_def, Module.End.mem_eigenspace_iff] at hy
      have hsymm := Matrix.isSymmetric_toEuclideanLin_iff.mpr hH (b j) y
      rw [hH.toEuclideanLin_eigenvectorBasis, ← RCLike.real_smul_eq_coe_smul (K := ℝ), hy,
        inner_smul_left, inner_smul_right, conj_trivial] at hsymm
      have hzero : (hH.eigenvalues j - tokenTopEigenvalue w k ϑ) * ⟪b j, y⟫ = 0 := by linarith
      rcases mul_eq_zero.mp hzero with hdiff | hinner
      · exact absurd (sub_eq_zero.mp hdiff) hj
      · rwa [real_inner_comm]
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h hj,
      (tokenTopEigenspace w k ϑ).starProjection_apply_eq_zero_iff.mpr horth, smul_zero, zero_smul]

/-- There exists a spectral index attaining `tokenTopEigenvalue w k ϑ` whose eigen-coordinate of
`1_k` is nonzero. -/
theorem exists_eigenvalue_eq_topEigenvalue_and_repr_ones_ne_zero [Fintype V] [DecidableEq V]
    {w : V → V → ℝ} (hw : IsGraphWeight w) {k : ℕ} (hk : k ≤ Fintype.card V) (ϑ : ℝ) :
    ∃ j₀ : TokenConfig V k,
      (isHermitian_tokenHamiltonian w k ϑ).eigenvalues j₀ = tokenTopEigenvalue w k ϑ ∧
      (isHermitian_tokenHamiltonian w k ϑ).eigenvectorBasis.repr
        (WithLp.toLp 2 (tokenOnes V k)) j₀ ≠ 0 := by
  have hne := tokenTopProj_ones_ne_zero hw hk ϑ
  rw [tokenTopProj_eq_sum_eigenvectorBasis] at hne
  obtain ⟨j₀, _, hj₀⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
  by_cases heq : (isHermitian_tokenHamiltonian w k ϑ).eigenvalues j₀ = tokenTopEigenvalue w k ϑ
  · refine ⟨j₀, heq, fun hc ↦ ?_⟩
    simp [heq, hc] at hj₀
  · simp [heq] at hj₀

/-- Large-time exponential growth rate (`eq:growth-rate`):
`lim_{t → ∞} (1 / t) * log a_k^(ϑ)(t) = h_k^(ϑ)` for every `k ≤ Fintype.card V`. -/
theorem tendsto_one_div_mul_log_tokenHeatContent [Fintype V] {w : V → V → ℝ}
    (hw : IsGraphWeight w) {k : ℕ} (hk : k ≤ Fintype.card V) (ϑ : ℝ) :
    Filter.Tendsto (fun t : ℝ ↦ (1 / t) * Real.log (tokenHeatContent w k ϑ t))
      Filter.atTop (nhds (tokenTopEigenvalue w k ϑ)) := by
  classical
  let hH := isHermitian_tokenHamiltonian w k ϑ
  let b := hH.eigenvectorBasis
  let onesE : EuclideanSpace ℝ (TokenConfig V k) := WithLp.toLp 2 (tokenOnes V k)
  let c : TokenConfig V k → ℝ := fun j ↦ b.repr onesE j
  let h := tokenTopEigenvalue w k ϑ
  obtain ⟨j₀, hj₀_eig, hj₀_c⟩ :=
    exists_eigenvalue_eq_topEigenvalue_and_repr_ones_ne_zero hw hk ϑ
  have ha_pos : 0 < c j₀ ^ 2 := sq_pos_of_ne_zero hj₀_c
  have hsum_c : ∑ j : TokenConfig V k, c j ^ 2 = ((Fintype.card V).choose k : ℝ) := by
    have hparseval := b.sum_sq_norm_inner_right onesE
    simp_rw [← b.repr_apply_apply, Real.norm_eq_abs, sq_abs] at hparseval
    rw [← real_inner_self_eq_norm_sq, EuclideanSpace.inner_toLp_toLp, star_trivial] at hparseval
    have hones : tokenOnes V k ⬝ᵥ tokenOnes V k = ((Fintype.card V).choose k : ℝ) := by
      simp only [dotProduct, tokenOnes_apply, mul_one, Finset.sum_const, Finset.card_univ,
        nsmul_eq_mul, card_tokenConfig]
    exact hparseval.trans hones
  have hb_pos : (0 : ℝ) < ((Fintype.card V).choose k : ℝ) :=
    Nat.cast_pos.mpr (Nat.choose_pos hk)
  have hlo : Filter.Tendsto (fun t : ℝ ↦ h + (1 / t) * Real.log (c j₀ ^ 2))
      Filter.atTop (nhds h) := by
    simpa only [one_div, zero_mul, add_zero] using
      (tendsto_const_nhds.add (tendsto_inv_atTop_zero.mul_const (Real.log (c j₀ ^ 2))))
  have hhi : Filter.Tendsto
      (fun t : ℝ ↦ h + (1 / t) * Real.log ((Fintype.card V).choose k : ℝ))
      Filter.atTop (nhds h) := by
    simpa only [one_div, zero_mul, add_zero] using
      (tendsto_const_nhds.add
        (tendsto_inv_atTop_zero.mul_const (Real.log ((Fintype.card V).choose k : ℝ))))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo hhi ?_ ?_
  · filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with t ht
    have hle : Real.exp (t * h) * c j₀ ^ 2 ≤ tokenHeatContent w k ϑ t := by
      rw [tokenHeatContent_eq_sum_eigenvalues]
      change Real.exp (t * h) * c j₀ ^ 2 ≤
        ∑ j : TokenConfig V k, Real.exp (t * hH.eigenvalues j) * c j ^ 2
      rw [show h = hH.eigenvalues j₀ from hj₀_eig.symm]
      exact Finset.single_le_sum
        (f := fun j : TokenConfig V k ↦ Real.exp (t * hH.eigenvalues j) * c j ^ 2)
        (fun j _ ↦ mul_nonneg (Real.exp_pos _).le (sq_nonneg _)) (Finset.mem_univ j₀)
    have hlog := Real.log_le_log (mul_pos (Real.exp_pos _) ha_pos) hle
    rw [Real.log_mul (Real.exp_pos _).ne' ha_pos.ne', Real.log_exp] at hlog
    calc h + (1 / t) * Real.log (c j₀ ^ 2)
        = (1 / t) * (t * h + Real.log (c j₀ ^ 2)) := by field_simp
      _ ≤ (1 / t) * Real.log (tokenHeatContent w k ϑ t) :=
        mul_le_mul_of_nonneg_left hlog (one_div_pos.mpr ht).le
  · filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with t ht
    have hle : tokenHeatContent w k ϑ t ≤
        Real.exp (t * h) * ((Fintype.card V).choose k : ℝ) := by
      rw [tokenHeatContent_eq_sum_eigenvalues, ← hsum_c, Finset.mul_sum]
      refine Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
      exact Real.exp_le_exp.mpr
        (mul_le_mul_of_nonneg_left (eigenvalues_tokenHamiltonian_le_topEigenvalue w k ϑ j) ht.le)
    have hlog := Real.log_le_log (tokenHeatContent_pos w hk ϑ t) hle
    rw [Real.log_mul (Real.exp_pos _).ne' hb_pos.ne', Real.log_exp] at hlog
    calc (1 / t) * Real.log (tokenHeatContent w k ϑ t)
        ≤ (1 / t) * (t * h + Real.log ((Fintype.card V).choose k : ℝ)) :=
          mul_le_mul_of_nonneg_left hlog (one_div_pos.mpr ht).le
      _ = h + (1 / t) * Real.log ((Fintype.card V).choose k : ℝ) := by field_simp

/-- General large-time projection limit: for any vector `v`,
`exp(-t * h_k^(ϑ)) • (exp(t • H_k^(ϑ)) *ᵥ v) → Π_k v` as `t → ∞`. -/
theorem tendsto_exp_neg_smul_exp_mulVec [Fintype V] [DecidableEq V] (w : V → V → ℝ) (k : ℕ)
    (ϑ : ℝ) (v : TokenConfig V k → ℝ) :
    Filter.Tendsto
      (fun t : ℝ ↦ Real.exp (-t * tokenTopEigenvalue w k ϑ) •
        (NormedSpace.exp (t • tokenHamiltonian w k ϑ) *ᵥ v))
      Filter.atTop (nhds (⇑(tokenTopProj w k ϑ (WithLp.toLp 2 v)))) := by
  let hH := isHermitian_tokenHamiltonian w k ϑ
  let b := hH.eigenvectorBasis
  let c : TokenConfig V k → ℝ := fun j ↦ b.repr (WithLp.toLp 2 v) j
  let h := tokenTopEigenvalue w k ϑ
  have hfun : (fun t : ℝ ↦ Real.exp (-t * h) •
      (NormedSpace.exp (t • tokenHamiltonian w k ϑ) *ᵥ v)) =
      fun t : ℝ ↦ ∑ j : TokenConfig V k,
        (Real.exp (t * (hH.eigenvalues j - h)) * c j) • ⇑(b j) := by
    funext t
    rw [exp_smul_mulVec_eq_sum_eigenvectorBasis hH t v, Finset.smul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [smul_smul, ← mul_assoc, ← Real.exp_add,
      show -t * h + t * hH.eigenvalues j = t * (hH.eigenvalues j - h) by ring]
  have hlim_eq : ⇑(tokenTopProj w k ϑ (WithLp.toLp 2 v)) =
      ∑ j : TokenConfig V k, (if hH.eigenvalues j = h then c j else 0) • ⇑(b j) := by
    rw [tokenTopProj_eq_sum_eigenvectorBasis]
    ext S
    simp only [WithLp.ofLp_sum, Finset.sum_apply]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    by_cases hj : hH.eigenvalues j = h <;> simp [hj, b, c, h]
  rw [hfun, hlim_eq]
  suffices hsum : ∀ s : Finset (TokenConfig V k),
      Filter.Tendsto
        (fun t : ℝ ↦ ∑ j ∈ s, (Real.exp (t * (hH.eigenvalues j - h)) * c j) • ⇑(b j))
        Filter.atTop
        (nhds (∑ j ∈ s, (if hH.eigenvalues j = h then c j else 0) • ⇑(b j))) from
    hsum Finset.univ
  intro s
  induction s using Finset.induction_on with
  | empty => simp
  | insert j s hjs ih =>
    simp only [Finset.sum_insert hjs]
    refine Filter.Tendsto.add ?_ ih
    by_cases hj : hH.eigenvalues j = h
    · simp [hj]
    · have hlt : hH.eigenvalues j - h < 0 :=
        sub_lt_zero.mpr ((eigenvalues_tokenHamiltonian_le_topEigenvalue w k ϑ j).lt_of_ne hj)
      have hexp : Filter.Tendsto (fun t : ℝ ↦ Real.exp (t * (hH.eigenvalues j - h)))
          Filter.atTop (nhds 0) :=
        Real.tendsto_exp_atBot.comp (Filter.tendsto_id.atTop_mul_const_of_neg hlt)
      have hterm : Filter.Tendsto
          (fun t : ℝ ↦ (Real.exp (t * (hH.eigenvalues j - h)) * c j) • ⇑(b j))
          Filter.atTop (nhds ((0 * c j) • ⇑(b j))) :=
        (hexp.mul_const (c j)).smul_const (⇑(b j))
      simpa [hj] using hterm

/-- Large-time top-eigenspace projection limit (`eq:projection-limit`):
`exp(-t * h_k^(ϑ)) • (exp(t • H_k^(ϑ)) *ᵥ 1_k) → Π_k 1_k` as `t → ∞`. -/
theorem tendsto_exp_neg_smul_exp_mulVec_ones [Fintype V] [DecidableEq V] (w : V → V → ℝ) (k : ℕ)
    (ϑ : ℝ) :
    Filter.Tendsto
      (fun t : ℝ ↦ Real.exp (-t * tokenTopEigenvalue w k ϑ) •
        (NormedSpace.exp (t • tokenHamiltonian w k ϑ) *ᵥ tokenOnes V k))
      Filter.atTop (nhds (⇑(tokenTopProj w k ϑ (WithLp.toLp 2 (tokenOnes V k))))) :=
  tendsto_exp_neg_smul_exp_mulVec w k ϑ (tokenOnes V k)

/-- At `ϑ = -1`, `1_k` already lies in the top (zero) eigenspace, so `Π_k 1_k = 1_k`. -/
theorem tokenTopProj_ones_neg_one [Fintype V] [DecidableEq V] {w : V → V → ℝ}
    (hw : IsGraphWeight w) {k : ℕ} (hk : k ≤ Fintype.card V) :
    tokenTopProj w k (-1) (WithLp.toLp 2 (tokenOnes V k)) = WithLp.toLp 2 (tokenOnes V k) := by
  rw [tokenTopProj_def, (tokenTopEigenspace w k (-1)).starProjection_eq_self_iff,
    tokenTopEigenspace_def, Module.End.mem_eigenspace_iff, tokenTopEigenvalue_neg_one hw hk,
    zero_smul]
  ext S
  have hmul : tokenHamiltonian w k (-1) *ᵥ tokenOnes V k = 0 := by
    rw [tokenHamiltonian_param_neg_one, Matrix.neg_mulVec, tokenLapMatrix_mulVec_ones w k, neg_zero]
  rw [Matrix.toLpLin_apply]
  exact congrFun hmul S

end Asymptotics

end Papers.arxiv_2609_25037
