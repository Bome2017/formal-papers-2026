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

public import PaperLib.LinearAlgebra.Matrix.Metzler
public import PaperLib.NumericalAnalysis.FiniteElement.StiffnessMatrix.Basic
public import Papers.arxiv_2609_25037.TokenGraph

import TauCeti.Analysis.Normed.Algebra.MatrixExponential

/-!
# Token-Graph Hamiltonians, Endpoint Identities, and Complement Symmetry

Formalizes the $\vartheta$-Hamiltonians $H_k^{(\vartheta)} = A_k + \vartheta D_k$, top eigenvalues
$h_k^{(\vartheta)}$, heat contents $a_k^{(\vartheta)}(t)$, the Laplacian endpoint $\vartheta = -1$,
and complement permutation conjugation $C_k H_k^{(\vartheta)} C_k^* = H_{n-k}^{(\vartheta)}$ from
Sections 1, 2, and 5 of `arXiv:2609.25037v1` inside `namespace Papers.arxiv_2609_25037`.

## Main declarations

- **Hamiltonians, eigenvalues, and heat contents**: `tokenHamiltonian`, `isSymm_tokenHamiltonian`,
  `isHermitian_tokenHamiltonian`, `isMetzler_tokenHamiltonian`, `tokenTopEigenvalue`, `tokenOnes`,
  `tokenHeatContent`, `hasSum_exp_mulVec`.
- **Boundary levels and $\vartheta = -1$ endpoint**: `tokenHamiltonian_zero`,
  `tokenHamiltonian_card`, `tokenTopEigenvalue_zero`, `tokenTopEigenvalue_card`,
  `tokenHeatContent_zero_level`, `tokenHeatContent_card_level`, `posSemidef_tokenLapMatrix`,
  `tokenLapMatrix_mulVec_ones`, `tokenTopEigenvalue_neg_one`,
  `exp_tokenHamiltonian_neg_one_mulVec_ones`, `tokenHeatContent_neg_one`.
- **Complement symmetry**: `tokenComplEquiv`, `tokenComplPerm`, `tokenComplPerm_mul_transpose`,
  `transpose_tokenComplPerm_mul`, `tokenComplPerm_mul_adjMatrix_mul_transpose`,
  `tokenComplPerm_mul_degMatrix_mul_transpose`, `tokenComplPerm_mulVec_ones`,
  `tokenComplPerm_mul_hamiltonian_mul_transpose`, `tokenTopEigenvalue_compl`,
  `exp_tokenHamiltonian_compl`, `tokenHeatContent_compl`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2609.25037v1`):
Section 1 (`eq:H-definition`, `eq:heat-content`, `eq:minus-one`, `eq:minus-one-heat`),
Section 2 (`eq:complement-matrices`), and Section 5 (`eq:heat-complement`).

## Formalization Notes

None.
-/

@[expose] public section

open WeightedGraph
open scoped Matrix

namespace Papers.arxiv_2609_25037

/-! ### 1. Token Hamiltonians, Top Eigenvalues, Heat Contents, and Endpoint $\vartheta = -1$ -/

section Hamiltonians

variable {V : Type*}

/-- The $\vartheta$-Hamiltonian matrix `H_k^(ϑ) = A_k + ϑ • D_k`. -/
noncomputable def tokenHamiltonian [Fintype V] (w : V → V → ℝ) (k : ℕ) (ϑ : ℝ) :
    Matrix (TokenConfig V k) (TokenConfig V k) ℝ := tokenAdjMatrix w k + ϑ • tokenDegMatrix w k

theorem tokenHamiltonian_def [Fintype V] (w : V → V → ℝ) (k : ℕ) (ϑ : ℝ) :
    tokenHamiltonian w k ϑ = tokenAdjMatrix w k + ϑ • tokenDegMatrix w k := rfl

/-- `tokenHamiltonian w k ϑ` is symmetric. -/
theorem isSymm_tokenHamiltonian [Fintype V] (w : V → V → ℝ) (k : ℕ) (ϑ : ℝ) :
    (tokenHamiltonian w k ϑ).IsSymm := by
  classical
  rw [tokenHamiltonian_def]
  exact (isSymm_tokenAdjMatrix w k).add ((Matrix.isSymm_diagonal _).smul ϑ)

/-- `tokenHamiltonian w k ϑ` is Hermitian over `ℝ`. -/
theorem isHermitian_tokenHamiltonian [Fintype V] (w : V → V → ℝ) (k : ℕ) (ϑ : ℝ) :
    (tokenHamiltonian w k ϑ).IsHermitian :=
  Matrix.isHermitian_iff_isSymm.mpr (isSymm_tokenHamiltonian w k ϑ)

/-- For a graph weight `w`, `tokenHamiltonian w k ϑ` is Metzler for every `ϑ : ℝ`. -/
theorem isMetzler_tokenHamiltonian [Fintype V] {w : V → V → ℝ} (hw : IsGraphWeight w) (k : ℕ)
    (ϑ : ℝ) : Matrix.IsMetzler (tokenHamiltonian w k ϑ) := by
  intro S T hST
  rw [tokenHamiltonian_def, Matrix.add_apply, Matrix.smul_apply, tokenDegMatrix_apply_ne w k hST,
    smul_zero, add_zero]
  exact isEntrywiseNonneg_tokenAdjMatrix hw k S T

@[simp]
theorem tokenHamiltonian_zero [Fintype V] (w : V → V → ℝ) (ϑ : ℝ) :
    tokenHamiltonian w 0 ϑ = 0 := by
  classical
  ext S T; have := subsingleton_tokenConfig_zero V; obtain rfl : S = T := Subsingleton.elim S T
  have hS0 : S.1 = ∅ := Finset.card_eq_zero.mp S.2
  have hdeg : tokenDeg w 0 S = 0 := by
    rw [tokenDeg_apply]; exact Finset.sum_eq_zero fun e _ ↦ by simp [hS0]
  simp [tokenHamiltonian_def, hdeg]

@[simp]
theorem tokenHamiltonian_card [Fintype V] (w : V → V → ℝ) (ϑ : ℝ) :
    tokenHamiltonian w (Fintype.card V) ϑ = 0 := by
  classical
  ext S T; have := subsingleton_tokenConfig_card (V := V)
  obtain rfl : S = T := Subsingleton.elim S T
  have hSu : S.1 = Finset.univ := Finset.eq_univ_of_card S.1 S.2
  have hdeg : tokenDeg w (Fintype.card V) S = 0 := by
    rw [tokenDeg_apply]; refine Finset.sum_eq_zero fun e he ↦ ?_
    simp [show (S.1 ∩ e).card = 2 by
      rw [hSu, Finset.univ_inter, (Finset.mem_powersetCard.mp he).2]]
  simp [tokenHamiltonian_def, hdeg]

@[simp]
theorem tokenHamiltonian_param_zero [Fintype V] (w : V → V → ℝ) (k : ℕ) :
    tokenHamiltonian w k 0 = tokenAdjMatrix w k := by rw [tokenHamiltonian_def, zero_smul, add_zero]

@[simp]
theorem tokenHamiltonian_param_one [Fintype V] (w : V → V → ℝ) (k : ℕ) :
    tokenHamiltonian w k 1 = tokenSignlessLapMatrix w k := by
  rw [tokenHamiltonian_def, one_smul, tokenSignlessLapMatrix_def, add_comm]

@[simp]
theorem tokenHamiltonian_param_neg_one [Fintype V] (w : V → V → ℝ) (k : ℕ) :
    tokenHamiltonian w k (-1) = -tokenLapMatrix w k := by
  ext S T; simp [tokenHamiltonian_def, tokenLapMatrix_def]; ring

/-- The largest eigenvalue `h_k^(ϑ) = λ_max(H_k^(ϑ))` of `tokenHamiltonian w k ϑ`. -/
noncomputable def tokenTopEigenvalue [Fintype V] (w : V → V → ℝ) (k : ℕ) (ϑ : ℝ) : ℝ :=
  (isSymm_tokenHamiltonian w k ϑ).maxEigenvalue

theorem tokenTopEigenvalue_def [Fintype V] (w : V → V → ℝ) (k : ℕ) (ϑ : ℝ) :
    tokenTopEigenvalue w k ϑ = (isSymm_tokenHamiltonian w k ϑ).maxEigenvalue := rfl

/-- The all-ones vector `1_k` on `TokenConfig V k`. -/
def tokenOnes (V : Type*) (k : ℕ) : TokenConfig V k → ℝ := fun _ ↦ 1

@[simp, grind =]
theorem tokenOnes_apply (V : Type*) (k : ℕ) (S : TokenConfig V k) : tokenOnes V k S = 1 := rfl

/-- The heat content `a_k^(ϑ)(t) = 1_k^* exp(t • H_k^(ϑ)) 1_k`. -/
noncomputable def tokenHeatContent [Fintype V] (w : V → V → ℝ) (k : ℕ) (ϑ t : ℝ) : ℝ := by
  classical exact tokenOnes V k ⬝ᵥ (NormedSpace.exp (t • tokenHamiltonian w k ϑ) *ᵥ tokenOnes V k)

theorem tokenHeatContent_def [Fintype V] (w : V → V → ℝ) (k : ℕ) (ϑ t : ℝ) :
    tokenHeatContent w k ϑ t = by
      classical
      exact tokenOnes V k ⬝ᵥ (NormedSpace.exp (t • tokenHamiltonian w k ϑ) *ᵥ tokenOnes V k) :=
  rfl

/-- Explicit `DecidableEq`-independent evaluation of `tokenHeatContent w k ϑ t`. -/
theorem tokenHeatContent_eq [Fintype V] [DecidableEq V] (w : V → V → ℝ) (k : ℕ) (ϑ t : ℝ) :
    tokenHeatContent w k ϑ t =
      tokenOnes V k ⬝ᵥ (NormedSpace.exp (t • tokenHamiltonian w k ϑ) *ᵥ tokenOnes V k) := by
  classical rw [tokenHeatContent_def]; convert rfl

@[simp]
theorem tokenHeatContent_zero_time [Fintype V] (w : V → V → ℝ) (k : ℕ) (ϑ : ℝ) :
    tokenHeatContent w k ϑ 0 = ((Fintype.card V).choose k : ℝ) := by
  classical
  rw [tokenHeatContent_eq, zero_smul, NormedSpace.exp_zero, Matrix.one_mulVec]
  simp only [dotProduct, tokenOnes_apply, mul_one, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul, card_tokenConfig]

private lemma maxEigenvalue_zero_of_nonempty {ι : Type*} [Fintype ι] [Nonempty ι] :
    (Matrix.isSymm_zero (n := ι) (α := ℝ)).maxEigenvalue = 0 := by
  classical
  refine le_antisymm
    ((Matrix.isSymm_zero (n := ι) (α := ℝ)).maxEigenvalue_le_of_forall_le_dotProduct fun _ ↦ by
      simp)
    (((Matrix.isSymm_zero (n := ι) (α := ℝ)).eigenvalue_mem_Icc_of_mulVec_eq_smul
      (v := fun _ ↦ (1 : ℝ)) (by simp [Function.ne_iff]) (by simp)).2)

@[simp]
theorem tokenTopEigenvalue_zero [Fintype V] (w : V → V → ℝ) (ϑ : ℝ) :
    tokenTopEigenvalue w 0 ϑ = 0 := by
  have hne : Nonempty (TokenConfig V 0) := nonempty_tokenConfig (Nat.zero_le _)
  rw [tokenTopEigenvalue_def]
  have h0 := tokenHamiltonian_zero w ϑ
  have hcongr : (isSymm_tokenHamiltonian w 0 ϑ).maxEigenvalue =
      (Matrix.isSymm_zero (n := TokenConfig V 0) (α := ℝ)).maxEigenvalue := by congr 1
  rw [hcongr, maxEigenvalue_zero_of_nonempty]

@[simp]
theorem tokenTopEigenvalue_card [Fintype V] (w : V → V → ℝ) (ϑ : ℝ) :
    tokenTopEigenvalue w (Fintype.card V) ϑ = 0 := by
  have hne : Nonempty (TokenConfig V (Fintype.card V)) := nonempty_tokenConfig le_rfl
  rw [tokenTopEigenvalue_def]
  have h0 := tokenHamiltonian_card w ϑ
  have hcongr : (isSymm_tokenHamiltonian w (Fintype.card V) ϑ).maxEigenvalue =
      (Matrix.isSymm_zero (n := TokenConfig V (Fintype.card V)) (α := ℝ)).maxEigenvalue := by
    congr 1
  rw [hcongr, maxEigenvalue_zero_of_nonempty]

@[simp]
theorem tokenHeatContent_zero_level [Fintype V] (w : V → V → ℝ) (ϑ t : ℝ) :
    tokenHeatContent w 0 ϑ t = 1 := by
  classical
  rw [tokenHeatContent_eq, tokenHamiltonian_zero, smul_zero, NormedSpace.exp_zero,
    Matrix.one_mulVec]
  simp only [dotProduct, tokenOnes_apply, mul_one, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul, card_tokenConfig, Nat.choose_zero_right, Nat.cast_one]

@[simp]
theorem tokenHeatContent_card_level [Fintype V] (w : V → V → ℝ) (ϑ t : ℝ) :
    tokenHeatContent w (Fintype.card V) ϑ t = 1 := by
  classical
  rw [tokenHeatContent_eq, tokenHamiltonian_card, smul_zero, NormedSpace.exp_zero,
    Matrix.one_mulVec]
  simp only [dotProduct, tokenOnes_apply, mul_one, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul, card_tokenConfig, Nat.choose_self, Nat.cast_one]

/-- The weighted token Laplacian `L(F_k(G)) = D_k - A_k` is positive semidefinite. -/
theorem posSemidef_tokenLapMatrix [Fintype V] {w : V → V → ℝ} (hw : IsGraphWeight w) (k : ℕ) :
    (tokenLapMatrix w k).PosSemidef := by
  classical
  have hsymm : (tokenLapMatrix w k).IsSymm := by
    rw [tokenLapMatrix_def]; exact (Matrix.isSymm_diagonal _).sub (isSymm_tokenAdjMatrix w k)
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
    (Matrix.isHermitian_iff_isSymm.mpr hsymm) fun x ↦ ?_
  rw [star_trivial, tokenLapMatrix_def, Matrix.sub_mulVec, dotProduct_sub]
  have hD : x ⬝ᵥ (tokenDegMatrix w k *ᵥ x) =
      ∑ S : TokenConfig V k, ∑ T : TokenConfig V k, tokenAdjMatrix w k S T * x S ^ 2 := by
    simp only [dotProduct, Matrix.mulVec]
    calc ∑ S : TokenConfig V k, x S * ∑ T : TokenConfig V k, tokenDegMatrix w k S T * x T
        = ∑ S : TokenConfig V k, x S * (tokenDeg w k S * x S) :=
          Finset.sum_congr rfl fun S _ ↦ by
            rw [Finset.sum_eq_single S (fun T _ h ↦ by simp [tokenDegMatrix_apply_ne _ _ h.symm])
              (fun h ↦ absurd (Finset.mem_univ S) h), tokenDegMatrix_apply_diag]
      _ = ∑ S : TokenConfig V k, ∑ T : TokenConfig V k, tokenAdjMatrix w k S T * x S ^ 2 :=
          Finset.sum_congr rfl fun S _ ↦ by
            rw [← Finset.sum_mul, sum_tokenAdjMatrix_row w k S]; ring
  have hD_swap : x ⬝ᵥ (tokenDegMatrix w k *ᵥ x) =
      ∑ S : TokenConfig V k, ∑ T : TokenConfig V k, tokenAdjMatrix w k S T * x T ^ 2 := by
    rw [hD, Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
      by rw [(isSymm_tokenAdjMatrix w k).apply]
  have hA : x ⬝ᵥ (tokenAdjMatrix w k *ᵥ x) =
      ∑ S : TokenConfig V k, ∑ T : TokenConfig V k, tokenAdjMatrix w k S T * (x S * x T) := by
    simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
  have h2 : 2 * (x ⬝ᵥ (tokenDegMatrix w k *ᵥ x) - x ⬝ᵥ (tokenAdjMatrix w k *ᵥ x)) =
      ∑ S : TokenConfig V k, ∑ T : TokenConfig V k, tokenAdjMatrix w k S T * (x S - x T) ^ 2 := by
    have hnn_eq : ∀ S T : TokenConfig V k, tokenAdjMatrix w k S T * (x S - x T) ^ 2 =
        tokenAdjMatrix w k S T * x S ^ 2 + tokenAdjMatrix w k S T * x T ^ 2 -
          2 * (tokenAdjMatrix w k S T * (x S * x T)) := fun _ _ ↦ by ring
    simp_rw [hnn_eq, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← hD,
      ← hD_swap, ← hA]; ring
  have hnn : 0 ≤ ∑ S : TokenConfig V k, ∑ T : TokenConfig V k,
      tokenAdjMatrix w k S T * (x S - x T) ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
      mul_nonneg (isEntrywiseNonneg_tokenAdjMatrix hw k _ _) (sq_nonneg _)
  linarith

/-- The all-ones vector `1_k` lies in the kernel of `tokenLapMatrix w k`. -/
theorem tokenLapMatrix_mulVec_ones [Fintype V] (w : V → V → ℝ) (k : ℕ) :
    tokenLapMatrix w k *ᵥ tokenOnes V k = 0 := by
  classical
  ext S; rw [tokenLapMatrix_def, Matrix.sub_mulVec, Pi.sub_apply, Pi.zero_apply]
  have hD : (tokenDegMatrix w k *ᵥ tokenOnes V k) S = tokenDeg w k S := by
    simp only [Matrix.mulVec, dotProduct, tokenOnes_apply, mul_one]
    rw [Finset.sum_eq_single S (fun T _ h ↦ tokenDegMatrix_apply_ne _ _ h.symm)
      (fun h ↦ absurd (Finset.mem_univ S) h), tokenDegMatrix_apply_diag]
  have hA : (tokenAdjMatrix w k *ᵥ tokenOnes V k) S = tokenDeg w k S := by
    simp [Matrix.mulVec, dotProduct, sum_tokenAdjMatrix_row w k S]
  rw [hD, hA, sub_self]

/-- At `ϑ = -1` and `k ≤ Fintype.card V`, `tokenTopEigenvalue w k (-1) = 0`. -/
theorem tokenTopEigenvalue_neg_one [Fintype V] {w : V → V → ℝ} (hw : IsGraphWeight w) {k : ℕ}
    (hk : k ≤ Fintype.card V) : tokenTopEigenvalue w k (-1) = 0 := by
  have hne : Nonempty (TokenConfig V k) := nonempty_tokenConfig hk
  rw [tokenTopEigenvalue_def]
  refine le_antisymm ?_ ?_
  · refine (isSymm_tokenHamiltonian w k (-1)).maxEigenvalue_le_of_forall_le_dotProduct fun c ↦ ?_
    have hpsd := (posSemidef_tokenLapMatrix hw k).dotProduct_mulVec_nonneg c
    rw [star_trivial] at hpsd
    rw [tokenHamiltonian_param_neg_one, Matrix.neg_mulVec, dotProduct_neg, zero_mul]; linarith
  · obtain ⟨S⟩ := hne
    have heig : tokenHamiltonian w k (-1) *ᵥ tokenOnes V k = (0 : ℝ) • tokenOnes V k := by
      rw [tokenHamiltonian_param_neg_one, Matrix.neg_mulVec, tokenLapMatrix_mulVec_ones w k,
        neg_zero, zero_smul]
    exact ((isSymm_tokenHamiltonian w k (-1)).eigenvalue_mem_Icc_of_mulVec_eq_smul
      (Function.ne_iff.mpr ⟨S, by simp⟩) heig).2

/-- Coordinatewise exponential series representation for `NormedSpace.exp M *ᵥ v`. -/
theorem hasSum_exp_mulVec {ι : Type*} [Fintype ι] [DecidableEq ι] (M : Matrix ι ι ℝ)
    (v : ι → ℝ) (i : ι) :
    HasSum (fun m : ℕ ↦ ((m.factorial⁻¹ : ℚ) • (M ^ m *ᵥ v) i))
      ((NormedSpace.exp M *ᵥ v) i) := by
  have h : ∀ j : ι, HasSum (fun m : ℕ ↦ ((m.factorial⁻¹ : ℚ) • (M ^ m) i j) * v j)
      (NormedSpace.exp M i j * v j) :=
    fun j ↦ (Matrix.exp_series_hasSum_exp_apply M i j).mul_right (v j)
  refine (hasSum_sum (s := (Finset.univ : Finset ι)) fun j _ ↦ h j).congr_fun fun m ↦ ?_
  simp only [Matrix.mulVec, dotProduct, Rat.smul_def, Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ ↦ by ring

/-- At `ϑ = -1`, `exp(t • H_k^(-1)) *ᵥ 1_k = 1_k`. -/
theorem exp_tokenHamiltonian_neg_one_mulVec_ones [Fintype V] [DecidableEq V] (w : V → V → ℝ)
    (k : ℕ) (t : ℝ) :
    NormedSpace.exp (t • tokenHamiltonian w k (-1)) *ᵥ tokenOnes V k = tokenOnes V k := by
  set M := t • tokenHamiltonian w k (-1)
  have hM_ones : M *ᵥ tokenOnes V k = 0 := by
    rw [Matrix.smul_mulVec, tokenHamiltonian_param_neg_one, Matrix.neg_mulVec,
      tokenLapMatrix_mulVec_ones w k, neg_zero, smul_zero]
  have hpow : ∀ m : ℕ, 1 ≤ m → M ^ m *ᵥ tokenOnes V k = 0 := by
    intro m hm; obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le' hm
    rw [pow_succ, ← Matrix.mulVec_mulVec, hM_ones, Matrix.mulVec_zero]
  ext S
  have hs0 : HasSum (fun m : ℕ ↦ ((m.factorial⁻¹ : ℚ) • (M ^ m *ᵥ tokenOnes V k) S))
      (tokenOnes V k S) := by
    convert hasSum_single (0 : ℕ)
      (f := fun m : ℕ ↦ ((m.factorial⁻¹ : ℚ) • (M ^ m *ᵥ tokenOnes V k) S)) fun m hm ↦ ?_ using 1
    · simp
    · rw [hpow m (Nat.pos_of_ne_zero hm), Pi.zero_apply, smul_zero]
  exact (hasSum_exp_mulVec M (tokenOnes V k) S).unique hs0

/-- At `ϑ = -1`, `tokenHeatContent w k (-1) t = (Fintype.card V).choose k`. -/
theorem tokenHeatContent_neg_one [Fintype V] (w : V → V → ℝ) (k : ℕ) (t : ℝ) :
    tokenHeatContent w k (-1) t = ((Fintype.card V).choose k : ℝ) := by
  classical
  rw [tokenHeatContent_eq, exp_tokenHamiltonian_neg_one_mulVec_ones w k t]
  simp only [dotProduct, tokenOnes_apply, mul_one, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul, card_tokenConfig]

end Hamiltonians

/-! ### 2. Complement Symmetry -/

section ComplementSymmetry

variable {V : Type*}

/-- Complement equivalence `S ↦ Finset.univ \ S` between `TokenConfig V k` and
`TokenConfig V (Fintype.card V - k)`. -/
noncomputable def tokenComplEquiv [Fintype V] {k : ℕ} (hk : k ≤ Fintype.card V) :
    TokenConfig V k ≃ TokenConfig V (Fintype.card V - k) := by
  classical
  exact
    { toFun := fun S ↦ ⟨Finset.univ \ S.1, by
        rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, S.2]⟩
      invFun := fun T ↦ ⟨Finset.univ \ T.1, by
        rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, T.2]; omega⟩
      left_inv := fun S ↦ Subtype.ext (Finset.sdiff_sdiff_eq_self (Finset.subset_univ _))
      right_inv := fun T ↦ Subtype.ext (Finset.sdiff_sdiff_eq_self (Finset.subset_univ _)) }

@[simp, grind =] theorem tokenComplEquiv_apply_val [Fintype V] [DecidableEq V] {k : ℕ}
    (hk : k ≤ Fintype.card V) (S : TokenConfig V k) :
    (tokenComplEquiv hk S).1 = Finset.univ \ S.1 := by ext x; simp [tokenComplEquiv]

@[simp, grind =] theorem tokenComplEquiv_symm_apply_val [Fintype V] [DecidableEq V] {k : ℕ}
    (hk : k ≤ Fintype.card V) (T : TokenConfig V (Fintype.card V - k)) :
    ((tokenComplEquiv hk).symm T).1 = Finset.univ \ T.1 := by ext x; simp [tokenComplEquiv]

/-- The complement permutation matrix `C_k` taking `e_S` to `e_{V \ S}`. -/
noncomputable def tokenComplPerm [Fintype V] {k : ℕ} (hk : k ≤ Fintype.card V) :
    Matrix (TokenConfig V (Fintype.card V - k)) (TokenConfig V k) ℝ := by
  classical exact Matrix.of fun T S ↦ if S = (tokenComplEquiv hk).symm T then 1 else 0

theorem tokenComplPerm_def [Fintype V] {k : ℕ} (hk : k ≤ Fintype.card V) :
    tokenComplPerm hk = by
      classical exact Matrix.of fun T S ↦ if S = (tokenComplEquiv hk).symm T then 1 else 0 := rfl

private lemma tokenComplPerm_apply [Fintype V] [DecidableEq V] {k : ℕ} (hk : k ≤ Fintype.card V)
    (T : TokenConfig V (Fintype.card V - k)) (S : TokenConfig V k) :
    tokenComplPerm hk T S = if S = (tokenComplEquiv hk).symm T then 1 else 0 := by
  classical rw [tokenComplPerm_def, Matrix.of_apply]; convert rfl

private lemma tokenComplPerm_conj [Fintype V] {k : ℕ} (hk : k ≤ Fintype.card V)
    (M : Matrix (TokenConfig V k) (TokenConfig V k) ℝ) :
    tokenComplPerm hk * M * (tokenComplPerm hk)ᵀ =
      M.submatrix (tokenComplEquiv hk).symm (tokenComplEquiv hk).symm := by
  classical
  ext T₁ T₂; simp only [Matrix.mul_apply, Matrix.transpose_apply, tokenComplPerm_apply,
    Matrix.submatrix_apply]
  have h1 : ∀ S₁ : TokenConfig V k,
      (∑ S₂ : TokenConfig V k,
        (if S₂ = (tokenComplEquiv hk).symm T₁ then (1 : ℝ) else 0) * M S₂ S₁) =
        M ((tokenComplEquiv hk).symm T₁) S₁ := fun S₁ ↦ by
    rw [Finset.sum_eq_single ((tokenComplEquiv hk).symm T₁)]
    · simp
    · intro S₂ _ hne; simp [hne]
    · intro h; exact absurd (Finset.mem_univ _) h
  simp_rw [h1]; rw [Finset.sum_eq_single ((tokenComplEquiv hk).symm T₂)]
  · simp
  · intro S₁ _ hne; simp [hne]
  · intro h; exact absurd (Finset.mem_univ _) h

private lemma symmDiff_sdiff_univ_wg [Fintype V] [DecidableEq V] (S T : Finset V) :
    symmDiff (Finset.univ \ S) (Finset.univ \ T) = symmDiff S T := by
  ext x; simp only [Finset.mem_symmDiff, Finset.mem_sdiff, Finset.mem_univ, true_and]; tauto

private lemma tokenDeg_compl [Fintype V] {k : ℕ} (hk : k ≤ Fintype.card V) (w : V → V → ℝ)
    (T : TokenConfig V (Fintype.card V - k)) :
    tokenDeg w k ((tokenComplEquiv hk).symm T) = tokenDeg w (Fintype.card V - k) T := by
  classical
  rw [tokenDeg_apply, tokenDeg_apply]; refine Finset.sum_congr rfl fun e he ↦ ?_
  have he2 : e.card = 2 := (Finset.mem_powersetCard.mp he).2
  have hinter : (((tokenComplEquiv hk).symm T).1 ∩ e).card = 1 ↔ (T.1 ∩ e).card = 1 := by
    rw [tokenComplEquiv_symm_apply_val]
    have hdiff : (Finset.univ \ T.1) ∩ e = e \ (T.1 ∩ e) := by
      ext x; simp only [Finset.mem_inter, Finset.mem_sdiff, Finset.mem_univ, true_and]; tauto
    have hle : (T.1 ∩ e).card ≤ 2 := (Finset.card_le_card Finset.inter_subset_right).trans_eq he2
    rw [hdiff, Finset.card_sdiff_of_subset Finset.inter_subset_right, he2]; omega
  simp only [hinter]

/-- `C_k * C_kᵀ = 1`. -/
theorem tokenComplPerm_mul_transpose [Fintype V] [DecidableEq V] {k : ℕ}
    (hk : k ≤ Fintype.card V) : tokenComplPerm hk * (tokenComplPerm hk)ᵀ = 1 := by
  have h1 := tokenComplPerm_conj hk (1 : Matrix (TokenConfig V k) (TokenConfig V k) ℝ)
  rw [Matrix.mul_one] at h1; rw [h1]
  ext T₁ T₂; simp [Matrix.submatrix_apply, Matrix.one_apply,
    (tokenComplEquiv hk).symm.injective.eq_iff]

/-- `C_kᵀ * C_k = 1`. -/
theorem transpose_tokenComplPerm_mul [Fintype V] [DecidableEq V] {k : ℕ}
    (hk : k ≤ Fintype.card V) : (tokenComplPerm hk)ᵀ * tokenComplPerm hk = 1 := by
  ext S₁ S₂
  simp only [Matrix.mul_apply, Matrix.transpose_apply, tokenComplPerm_apply, Matrix.one_apply]
  rw [Finset.sum_eq_single (tokenComplEquiv hk S₁)]
  · simp [eq_comm]
  · intro T _ hne
    have hne' : S₁ ≠ (tokenComplEquiv hk).symm T :=
      fun h ↦ hne ((tokenComplEquiv hk).eq_symm_apply.mp h).symm
    simp [hne']
  · intro h; exact absurd (Finset.mem_univ _) h

/-- Complement conjugation of `tokenAdjMatrix`: `C_k * A_k * C_kᵀ = A_{n - k}`. -/
theorem tokenComplPerm_mul_adjMatrix_mul_transpose [Fintype V] {k : ℕ}
    (hk : k ≤ Fintype.card V) (w : V → V → ℝ) :
    tokenComplPerm hk * tokenAdjMatrix w k * (tokenComplPerm hk)ᵀ =
      tokenAdjMatrix w (Fintype.card V - k) := by
  classical
  rw [tokenComplPerm_conj hk]; ext T₁ T₂
  rw [Matrix.submatrix_apply, tokenAdjMatrix_apply, tokenAdjMatrix_apply,
    tokenComplEquiv_symm_apply_val, tokenComplEquiv_symm_apply_val, symmDiff_sdiff_univ_wg]

/-- Complement conjugation of `tokenDegMatrix`: `C_k * D_k * C_kᵀ = D_{n - k}`. -/
theorem tokenComplPerm_mul_degMatrix_mul_transpose [Fintype V] {k : ℕ}
    (hk : k ≤ Fintype.card V) (w : V → V → ℝ) :
    tokenComplPerm hk * tokenDegMatrix w k * (tokenComplPerm hk)ᵀ =
      tokenDegMatrix w (Fintype.card V - k) := by
  classical
  rw [tokenComplPerm_conj hk]; ext T₁ T₂; rw [Matrix.submatrix_apply]
  by_cases hT : T₁ = T₂
  · subst hT; rw [tokenDegMatrix_apply_diag, tokenDegMatrix_apply_diag, tokenDeg_compl]
  · have hne : (tokenComplEquiv hk).symm T₁ ≠ (tokenComplEquiv hk).symm T₂ :=
      fun h ↦ hT ((tokenComplEquiv hk).symm.injective h)
    rw [tokenDegMatrix_apply_ne _ _ hne, tokenDegMatrix_apply_ne _ _ hT]

private lemma tokenComplPerm_mulVec_apply [Fintype V] {k : ℕ} (hk : k ≤ Fintype.card V)
    (v : TokenConfig V k → ℝ) (T : TokenConfig V (Fintype.card V - k)) :
    (tokenComplPerm hk *ᵥ v) T = v ((tokenComplEquiv hk).symm T) := by
  classical
  simp only [Matrix.mulVec, dotProduct, tokenComplPerm_apply]
  rw [Finset.sum_eq_single ((tokenComplEquiv hk).symm T)]
  · simp
  · intro S _ hne; simp [hne]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- Complement action on the all-ones vector: `C_k *ᵥ 1_k = 1_{n - k}`. -/
theorem tokenComplPerm_mulVec_ones [Fintype V] {k : ℕ} (hk : k ≤ Fintype.card V) :
    tokenComplPerm hk *ᵥ tokenOnes V k = tokenOnes V (Fintype.card V - k) := by
  ext T; rw [tokenComplPerm_mulVec_apply hk, tokenOnes_apply, tokenOnes_apply]

/-- Complement conjugation of `tokenHamiltonian`: `C_k * H_k^(ϑ) * C_kᵀ = H_{n - k}^(ϑ)`. -/
theorem tokenComplPerm_mul_hamiltonian_mul_transpose [Fintype V] {k : ℕ}
    (hk : k ≤ Fintype.card V) (w : V → V → ℝ) (ϑ : ℝ) :
    tokenComplPerm hk * tokenHamiltonian w k ϑ * (tokenComplPerm hk)ᵀ =
      tokenHamiltonian w (Fintype.card V - k) ϑ := by
  rw [tokenHamiltonian_def, tokenHamiltonian_def, Matrix.mul_add, Matrix.add_mul,
    Matrix.mul_smul, Matrix.smul_mul, tokenComplPerm_mul_adjMatrix_mul_transpose,
    tokenComplPerm_mul_degMatrix_mul_transpose]

private lemma maxEigenvalue_submatrix_equiv {α β : Type*} [Fintype α] [Fintype β] (e : β ≃ α)
    {A : Matrix α α ℝ} (hA : A.IsSymm) : (hA.submatrix e).maxEigenvalue = hA.maxEigenvalue := by
  by_cases hne : Nonempty α
  · have : Nonempty β := hne.map e.symm
    have hquad : ∀ c : β → ℝ,
        c ⬝ᵥ ((A.submatrix e e) *ᵥ c) = (c ∘ e.symm) ⬝ᵥ (A *ᵥ (c ∘ e.symm)) := fun c ↦ by
      simp only [dotProduct, Matrix.mulVec, Matrix.submatrix_apply, Function.comp_apply]
      refine Fintype.sum_equiv e _ _ fun i ↦ ?_
      rw [Finset.mul_sum, Finset.mul_sum]; exact Fintype.sum_equiv e _ _ fun j ↦ by simp
    have hnorm : ∀ c : β → ℝ, c ⬝ᵥ c = (c ∘ e.symm) ⬝ᵥ (c ∘ e.symm) := fun c ↦
      Fintype.sum_equiv e _ _ fun i ↦ by simp
    refine le_antisymm
      ((hA.submatrix e).maxEigenvalue_le_of_forall_le_dotProduct fun c ↦ by
        rw [hquad c, hnorm c]; exact hA.dotProduct_mulVec_le_maxEigenvalue_mul _)
      (hA.maxEigenvalue_le_of_forall_le_dotProduct fun d ↦ by
        have hc := (hA.submatrix e).dotProduct_mulVec_le_maxEigenvalue_mul (d ∘ e)
        rw [hquad (d ∘ e), hnorm (d ∘ e)] at hc
        simpa only [Function.comp_def, Equiv.apply_symm_apply] using hc)
  · have heα : IsEmpty α := not_nonempty_iff.mp hne; have heβ : IsEmpty β := e.isEmpty
    rw [Matrix.IsSymm.maxEigenvalue_def, Matrix.IsSymm.maxEigenvalue_def,
      @Set.range_eq_empty _ _ heα, @Set.range_eq_empty _ _ heβ]

/-- Complement symmetry of top eigenvalues: `h_{n - k}^(ϑ) = h_k^(ϑ)`. -/
theorem tokenTopEigenvalue_compl [Fintype V] (w : V → V → ℝ) {k : ℕ}
    (hk : k ≤ Fintype.card V) (ϑ : ℝ) :
    tokenTopEigenvalue w (Fintype.card V - k) ϑ = tokenTopEigenvalue w k ϑ := by
  classical
  have hmat : tokenHamiltonian w (Fintype.card V - k) ϑ =
      (tokenHamiltonian w k ϑ).submatrix (tokenComplEquiv hk).symm (tokenComplEquiv hk).symm := by
    rw [← tokenComplPerm_mul_hamiltonian_mul_transpose hk w ϑ, tokenComplPerm_conj hk]
  have hcongr : (isSymm_tokenHamiltonian w (Fintype.card V - k) ϑ).maxEigenvalue =
      ((isSymm_tokenHamiltonian w k ϑ).submatrix (tokenComplEquiv hk).symm).maxEigenvalue := by
    congr 1
  rw [tokenTopEigenvalue_def, tokenTopEigenvalue_def, hcongr, maxEigenvalue_submatrix_equiv]

private lemma submatrix_equiv_pow {α β : Type*} [Fintype α] [Fintype β] [DecidableEq α]
    [DecidableEq β] (e : β ≃ α) (A : Matrix α α ℝ) :
    ∀ m : ℕ, (A.submatrix e e) ^ m = (A ^ m).submatrix e e
  | 0 => by ext i j; simp [Matrix.one_apply, e.injective.eq_iff]
  | m + 1 => by
    rw [pow_succ, pow_succ, submatrix_equiv_pow e A m]; ext i j
    simp only [Matrix.mul_apply, Matrix.submatrix_apply]; exact Fintype.sum_equiv e _ _ fun _ ↦ rfl

/-- Complement conjugation of the Hamiltonian exponential. -/
theorem exp_tokenHamiltonian_compl [Fintype V] [DecidableEq V] (w : V → V → ℝ) {k : ℕ}
    (hk : k ≤ Fintype.card V) (ϑ t : ℝ) :
    tokenComplPerm hk * NormedSpace.exp (t • tokenHamiltonian w k ϑ) * (tokenComplPerm hk)ᵀ =
      NormedSpace.exp (t • tokenHamiltonian w (Fintype.card V - k) ϑ) := by
  have hmat : t • tokenHamiltonian w (Fintype.card V - k) ϑ =
      (t • tokenHamiltonian w k ϑ).submatrix (tokenComplEquiv hk).symm
        (tokenComplEquiv hk).symm := by
    rw [← tokenComplPerm_mul_hamiltonian_mul_transpose hk w ϑ, tokenComplPerm_conj hk]; rfl
  rw [tokenComplPerm_conj hk]; ext T₁ T₂; rw [Matrix.submatrix_apply]
  refine Matrix.exp_apply_eq_of_forall_pow_apply_eq
    (t • tokenHamiltonian w k ϑ) (t • tokenHamiltonian w (Fintype.card V - k) ϑ)
    ((tokenComplEquiv hk).symm T₁) ((tokenComplEquiv hk).symm T₂) T₁ T₂ fun m ↦ ?_
  rw [hmat, submatrix_equiv_pow, Matrix.submatrix_apply]

/-- Complement symmetry of the heat content: `a_{n - k}^(ϑ)(t) = a_k^(ϑ)(t)`. -/
theorem tokenHeatContent_compl [Fintype V] (w : V → V → ℝ) {k : ℕ} (hk : k ≤ Fintype.card V)
    (ϑ t : ℝ) : tokenHeatContent w (Fintype.card V - k) ϑ t = tokenHeatContent w k ϑ t := by
  classical
  rw [tokenHeatContent_eq, tokenHeatContent_eq, ← tokenComplPerm_mulVec_ones hk,
    ← exp_tokenHamiltonian_compl w hk ϑ t]
  have hstep : (tokenComplPerm hk * NormedSpace.exp (t • tokenHamiltonian w k ϑ) *
      (tokenComplPerm hk)ᵀ) *ᵥ (tokenComplPerm hk *ᵥ tokenOnes V k) =
      tokenComplPerm hk *ᵥ (NormedSpace.exp (t • tokenHamiltonian w k ϑ) *ᵥ tokenOnes V k) := by
    rw [← Matrix.mulVec_mulVec]; conv_lhs =>
      arg 2; rw [Matrix.mulVec_mulVec, transpose_tokenComplPerm_mul hk, Matrix.one_mulVec]
    rw [← Matrix.mulVec_mulVec]
  rw [hstep]
  refine Fintype.sum_equiv (tokenComplEquiv hk).symm _ _ fun T ↦ ?_
  rw [tokenComplPerm_mulVec_apply, tokenComplPerm_mulVec_apply]

end ComplementSymmetry

end Papers.arxiv_2609_25037
