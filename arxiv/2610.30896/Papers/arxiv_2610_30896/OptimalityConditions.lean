module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matteo Nerini, Juan Vidal Alegría, Bruno
   Clerckx, "Can Reciprocal RIS Perform as Non-Reciprocal RIS?", arXiv:2610.30896 (v1),
   https://arxiv.org/abs/2610.30896. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.LinearAlgebra.Matrix.Rank
public import Papers.arxiv_2610_30896.ScatteringMatrices

import Mathlib.LinearAlgebra.Dimension.Finrank

/-!
# Necessary and Sufficient Conditions for Reciprocal RIS Optimality

This module formalizes Section III of Matteo Nerini, Juan Vidal Alegría, and Bruno Clerckx,
*"Can Reciprocal RIS Perform as Non-Reciprocal RIS?"* (`arXiv:2610.30896v1`), including:

1. **Transmitter and receiver round-trip channels and Theorem 1**:
   - The $N_T \times N_T$ transmitter-RIS-transmitter round-trip channel
     $\mathbf{H}_T^T \mathbf{\Theta} \mathbf{H}_T$ (`roundTripChannel`, Figure 1(b)).
   - **Theorem 1**: Reciprocal RIS performs as non-reciprocal RIS if and only
     if there exists an optimal non-reciprocal RIS $\mathbf{\Theta}^\star \in \mathcal{U}$ for which
     $\mathbf{H}_T^T \mathbf{\Theta}^\star \mathbf{H}_T$ is symmetric
     (`reciprocalPerformsAsNonReciprocal_iff`).
   - The receiver-side dual characterization for metrics of the form
     $f(\mathbf{H}_R \mathbf{\Theta})$ involving $\mathbf{H}_R \mathbf{\Theta}^\star \mathbf{H}_R^T$
     (`reciprocalPerformsAsNonReciprocalRx_iff`) and the equivalence of transmitter-side and
     receiver-side criteria for end-to-end channel metrics $h(\mathbf{H}_{RT} +
     \mathbf{H}_R \mathbf{\Theta} \mathbf{H}_T)$ (`endToEnd_reciprocalPerformsAsNonReciprocal_iff`).
2. **Rank-one channels and Corollary 1**:
   - Outer-product factorization $\mathbf{H}_T = \mathbf{a} \mathbf{b}^T$ of rank-one (and
     rank-at-most-one) matrices (`exists_eq_vecMulVec_of_rank_le_one`,
     `exists_eq_vecMulVec_of_rank_eq_one`), the identity
     $\mathbf{H}_T^T \mathbf{\Theta} \mathbf{H}_T = (\mathbf{a}^T \mathbf{\Theta} \mathbf{a})
     \mathbf{b} \mathbf{b}^T$ (`vecMulVec_transpose_mul_mul_eq_smul_vecMulVec`), and unconditional
     symmetry of $\mathbf{H}_T^T \mathbf{\Theta} \mathbf{H}_T$ whenever $\mathrm{rank}(\mathbf{H}_T)
     \le 1$ (`roundTripChannel_isSymm_of_rank_le_one`, `roundTripChannel_isSymm_of_rank_eq_one`).
   - **Corollary 1**: If $\mathrm{rank}(\mathbf{H}_T) = 1$, then reciprocal
     RIS performs as non-reciprocal RIS (`reciprocalPerformsAsNonReciprocal_of_rank_eq_one`,
     `reciprocalPerformsAsNonReciprocal_of_rank_eq_one_of_continuous`,
     `image_reciprocalRIS_mul_eq_of_rank_eq_one`, and
     `sSup_image_reciprocalRIS_eq_of_rank_eq_one`), together with single-antenna ($N_T \le 1$ and
     $N_R \le 1$), receiver-side $\mathrm{rank}(\mathbf{H}_R) = 1$, and end-to-end
     $\mathrm{rank}(\mathbf{H}_T) = 1 \lor \mathrm{rank}(\mathbf{H}_R) = 1$ specializations
     covering single-user SISO, SIMO, and MISO systems.

## Main declarations

- `Papers.arxiv_2610_30896.roundTripChannel`
- `Papers.arxiv_2610_30896.reciprocalPerformsAsNonReciprocal_iff`
- `Papers.arxiv_2610_30896.ReciprocalPerformsAsNonReciprocalRx`
- `Papers.arxiv_2610_30896.reciprocalPerformsAsNonReciprocalRx_iff`
- `Papers.arxiv_2610_30896.endToEnd_reciprocalPerformsAsNonReciprocal_iff`
- `Papers.arxiv_2610_30896.vecMulVec_transpose_mul_mul_eq_smul_vecMulVec`
- `Papers.arxiv_2610_30896.roundTripChannel_isSymm_of_rank_eq_one`
- `Papers.arxiv_2610_30896.reciprocalPerformsAsNonReciprocal_of_rank_eq_one`
- `Papers.arxiv_2610_30896.reciprocalPerformsAsNonReciprocal_of_rank_eq_one_of_continuous`
- `Papers.arxiv_2610_30896.image_reciprocalRIS_mul_eq_of_rank_eq_one`
- `Papers.arxiv_2610_30896.sSup_image_reciprocalRIS_eq_of_rank_eq_one`
- `Papers.arxiv_2610_30896.reciprocalPerformsAsNonReciprocal_of_single_tx_antenna`
- `Papers.arxiv_2610_30896.reciprocalPerformsAsNonReciprocalRx_of_single_rx_antenna`
- `Papers.arxiv_2610_30896.endToEnd_reciprocalPerformsAsNonReciprocal_of_rank_eq_one_or`

## Source correspondence

Corresponds to `main.tex` (`arXiv:2610.30896v1`), Section III:
- (b): `roundTripChannel`, `roundTripChannel_def`,
  `isSymm_transpose_mul_mul_of_isSymm`, `roundTripChannel_isSymm_of_mem_reciprocalRIS`.
- : `reciprocalPerformsAsNonReciprocal_iff`,
  `reciprocalPerformsAsNonReciprocalRx_iff`,
  `endToEnd_reciprocalPerformsAsNonReciprocal_iff`.
- : `exists_eq_vecMulVec_of_rank_le_one`,
  `exists_eq_vecMulVec_of_rank_eq_one`, `vecMulVec_transpose_mul_mul_eq_smul_vecMulVec`,
  `roundTripChannel_isSymm_of_rank_le_one`, `roundTripChannel_isSymm_of_rank_eq_one`,
  `reciprocalPerformsAsNonReciprocal_of_rank_eq_one`,
  `reciprocalPerformsAsNonReciprocal_of_rank_le_one`,
  `reciprocalPerformsAsNonReciprocal_of_rank_eq_one_of_continuous`,
  `image_reciprocalRIS_mul_eq_of_rank_eq_one`,
  `sSup_image_reciprocalRIS_eq_of_rank_eq_one`,
  `reciprocalPerformsAsNonReciprocal_of_single_tx_antenna`,
  `reciprocalPerformsAsNonReciprocalRx_of_rank_le_one`,
  `reciprocalPerformsAsNonReciprocalRx_of_rank_eq_one`,
  `reciprocalPerformsAsNonReciprocalRx_of_single_rx_antenna`,
  `endToEnd_reciprocalPerformsAsNonReciprocal_of_rank_le_one_or`,
  `endToEnd_reciprocalPerformsAsNonReciprocal_of_rank_eq_one_or`,
  `endToEnd_reciprocalPerformsAsNonReciprocal_of_single_antenna_or`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2610_30896

open scoped Matrix

/-! ### Section 1: Round-Trip Channels and Theorem 1 -/

section MainTheorem

variable {M N_R N_T : ℕ}

/-- The $N_T \times N_T$ transmitter-RIS-transmitter round-trip channel matrix
$\mathbf{H}_T^T \mathbf{\Theta} \mathbf{H}_T$ (Figure 1(b)). -/
def roundTripChannel (Θ : Matrix (Fin M) (Fin M) ℂ) (H_T : Matrix (Fin M) (Fin N_T) ℂ) :
    Matrix (Fin N_T) (Fin N_T) ℂ :=
  H_Tᵀ * Θ * H_T

/-- Unfolded definition of `roundTripChannel`. -/
theorem roundTripChannel_def (Θ : Matrix (Fin M) (Fin M) ℂ) (H_T : Matrix (Fin M) (Fin N_T) ℂ) :
    roundTripChannel Θ H_T = H_Tᵀ * Θ * H_T := by
  rfl

@[simp, grind =]
theorem roundTripChannel_apply (Θ : Matrix (Fin M) (Fin M) ℂ) (H_T : Matrix (Fin M) (Fin N_T) ℂ)
    (j₁ j₂ : Fin N_T) :
    roundTripChannel Θ H_T j₁ j₂ = (H_Tᵀ * Θ * H_T) j₁ j₂ := by
  rfl

/-- Whenever $\mathbf{\Theta}$ is symmetric (in particular for any reciprocal RIS
$\mathbf{\Theta} \in \mathcal{S}$), the round-trip channel
$\mathbf{H}_T^T \mathbf{\Theta} \mathbf{H}_T$ is symmetric. -/
theorem isSymm_transpose_mul_mul_of_isSymm {Θ : Matrix (Fin M) (Fin M) ℂ} (hΘ : Θ.IsSymm)
    (H_T : Matrix (Fin M) (Fin N_T) ℂ) :
    (H_Tᵀ * Θ * H_T).IsSymm := by
  rw [Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
    hΘ.eq, Matrix.mul_assoc]

/-- For every reciprocal RIS $\mathbf{\Theta} \in \mathcal{S}$, the round-trip channel
$\mathbf{H}_T^T \mathbf{\Theta} \mathbf{H}_T$ is symmetric. -/
theorem roundTripChannel_isSymm_of_mem_reciprocalRIS {Θ : Matrix (Fin M) (Fin M) ℂ}
    (hΘ : Θ ∈ reciprocalRIS M) (H_T : Matrix (Fin M) (Fin N_T) ℂ) :
    (roundTripChannel Θ H_T).IsSymm := by
  rw [roundTripChannel_def]
  exact isSymm_transpose_mul_mul_of_isSymm (isSymm_of_mem_reciprocalRIS hΘ) H_T

/-- **Theorem 1**: Reciprocal RIS performs as non-reciprocal RIS if and only if
there exists an optimal non-reciprocal RIS $\mathbf{\Theta}^\star \in \mathcal{U}$ for which the
round-trip channel $\mathbf{H}_T^T \mathbf{\Theta}^\star \mathbf{H}_T$ is symmetric. -/
theorem reciprocalPerformsAsNonReciprocal_iff (f : Matrix (Fin M) (Fin N_T) ℂ → ℝ)
    (H_T : Matrix (Fin M) (Fin N_T) ℂ) :
    ReciprocalPerformsAsNonReciprocal f H_T ↔
      ∃ Θ_star, IsOptimalNonReciprocal f H_T Θ_star ∧ (H_Tᵀ * Θ_star * H_T).IsSymm := by
  rw [reciprocalPerformsAsNonReciprocal_iff_def]
  constructor
  · rintro ⟨Θ_star, hΘ_S, hopt⟩
    exact ⟨Θ_star, isOptimalNonReciprocal_iff _ _ _ |>.mpr
      ⟨reciprocalRIS_subset_nonReciprocalRIS hΘ_S, hopt⟩,
      isSymm_transpose_mul_mul_of_isSymm (isSymm_of_mem_reciprocalRIS hΘ_S) H_T⟩
  · rintro ⟨Θ_U, hopt_U, hsymm⟩
    obtain ⟨hΘ_U, hopt⟩ := (isOptimalNonReciprocal_iff _ _ _).mp hopt_U
    have hgram : H_Tᴴ * H_T = (Θ_U * H_T)ᴴ * (Θ_U * H_T) := by
      rw [Matrix.conjTranspose_mul, ← Matrix.mul_assoc, Matrix.mul_assoc H_Tᴴ,
        mem_nonReciprocalRIS_iff.mp hΘ_U, Matrix.mul_one]
    have hsymm' : (H_Tᵀ * (Θ_U * H_T)).IsSymm := by
      rwa [← Matrix.mul_assoc]
    obtain ⟨Θ_S, hΘ_S, hmul_eq⟩ :=
      (exists_mem_reciprocalRIS_mul_eq_iff H_T (Θ_U * H_T)).mpr ⟨hgram, hsymm'⟩
    refine ⟨Θ_S, hΘ_S, fun Θ hΘ ↦ ?_⟩
    rw [hmul_eq]
    exact hopt Θ hΘ

/-! #### Receiver-Side and End-to-End Dual Formulations (Sections II–III, lines 125–126, 345–346) -/

/-- The $N_R \times N_R$ receiver-RIS-receiver round-trip channel matrix
$\mathbf{H}_R \mathbf{\Theta} \mathbf{H}_R^T$. -/
def rxRoundTripChannel (H_R : Matrix (Fin N_R) (Fin M) ℂ) (Θ : Matrix (Fin M) (Fin M) ℂ) :
    Matrix (Fin N_R) (Fin N_R) ℂ :=
  H_R * Θ * H_Rᵀ

/-- Unfolded definition of `rxRoundTripChannel`. -/
theorem rxRoundTripChannel_def (H_R : Matrix (Fin N_R) (Fin M) ℂ) (Θ : Matrix (Fin M) (Fin M) ℂ) :
    rxRoundTripChannel H_R Θ = H_R * Θ * H_Rᵀ := by
  rfl

/-- Optimality of a non-reciprocal RIS $\mathbf{\Theta}^\star \in \mathcal{U}$ for a receiver-side
performance metric $f_{\mathrm{rx}}(\mathbf{H}_R \mathbf{\Theta})$. -/
def IsOptimalNonReciprocalRx (f_rx : Matrix (Fin N_R) (Fin M) ℂ → ℝ)
    (H_R : Matrix (Fin N_R) (Fin M) ℂ) (Θ_star : Matrix (Fin M) (Fin M) ℂ) : Prop :=
  Θ_star ∈ nonReciprocalRIS M ∧ ∀ Θ ∈ nonReciprocalRIS M, f_rx (H_R * Θ) ≤ f_rx (H_R * Θ_star)

/-- Unfolded definition of `IsOptimalNonReciprocalRx`. -/
@[simp, grind =]
theorem isOptimalNonReciprocalRx_iff (f_rx : Matrix (Fin N_R) (Fin M) ℂ → ℝ)
    (H_R : Matrix (Fin N_R) (Fin M) ℂ) (Θ_star : Matrix (Fin M) (Fin M) ℂ) :
    IsOptimalNonReciprocalRx f_rx H_R Θ_star ↔
      Θ_star ∈ nonReciprocalRIS M ∧
        ∀ Θ ∈ nonReciprocalRIS M, f_rx (H_R * Θ) ≤ f_rx (H_R * Θ_star) :=
  Iff.rfl

/-- Reciprocal RIS performs as non-reciprocal RIS for a receiver-side performance metric
$f_{\mathrm{rx}}(\mathbf{H}_R \mathbf{\Theta})$ when there exists $\mathbf{\Theta}^\star \in
\mathcal{S}$ maximizing $f_{\mathrm{rx}}(\mathbf{H}_R \mathbf{\Theta})$ over
$\mathbf{\Theta} \in \mathcal{U}$. -/
def ReciprocalPerformsAsNonReciprocalRx (f_rx : Matrix (Fin N_R) (Fin M) ℂ → ℝ)
    (H_R : Matrix (Fin N_R) (Fin M) ℂ) : Prop :=
  ∃ Θ_star ∈ reciprocalRIS M, ∀ Θ ∈ nonReciprocalRIS M, f_rx (H_R * Θ) ≤ f_rx (H_R * Θ_star)

/-- Unfolded definition of `ReciprocalPerformsAsNonReciprocalRx`. -/
@[simp, grind =]
theorem reciprocalPerformsAsNonReciprocalRx_iff_def (f_rx : Matrix (Fin N_R) (Fin M) ℂ → ℝ)
    (H_R : Matrix (Fin N_R) (Fin M) ℂ) :
    ReciprocalPerformsAsNonReciprocalRx f_rx H_R ↔
      ∃ Θ_star ∈ reciprocalRIS M, ∀ Θ ∈ nonReciprocalRIS M, f_rx (H_R * Θ) ≤ f_rx (H_R * Θ_star) :=
  Iff.rfl

/-- Duality between receiver-side metrics $f_{\mathrm{rx}}(\mathbf{H}_R \mathbf{\Theta})$ and
transmitter-side metrics $f(\mathbf{\Theta} \mathbf{H}_R^T) =
f_{\mathrm{rx}}((\mathbf{\Theta} \mathbf{H}_R^T)^T)$ (Section II, line 125). -/
theorem reciprocalPerformsAsNonReciprocalRx_iff_transpose
    (f_rx : Matrix (Fin N_R) (Fin M) ℂ → ℝ) (H_R : Matrix (Fin N_R) (Fin M) ℂ) :
    ReciprocalPerformsAsNonReciprocalRx f_rx H_R ↔
      ReciprocalPerformsAsNonReciprocal (fun Y ↦ f_rx Yᵀ) H_Rᵀ := by
  rw [reciprocalPerformsAsNonReciprocalRx_iff_def, reciprocalPerformsAsNonReciprocal_iff_def]
  constructor
  · rintro ⟨Θ_star, hΘ_S, hopt⟩
    refine ⟨Θ_starᵀ, transpose_mem_reciprocalRIS_iff.mpr hΘ_S, fun Θ hΘ ↦ ?_⟩
    simpa [Matrix.transpose_mul] using hopt Θᵀ (transpose_mem_nonReciprocalRIS_iff.mpr hΘ)
  · rintro ⟨Θ_star, hΘ_S, hopt⟩
    refine ⟨Θ_starᵀ, transpose_mem_reciprocalRIS_iff.mpr hΘ_S, fun Θ hΘ ↦ ?_⟩
    simpa [Matrix.transpose_mul] using hopt Θᵀ (transpose_mem_nonReciprocalRIS_iff.mpr hΘ)

/-- Receiver-side dual of Theorem 1 (Section III, line 345): for metrics of the form
$f_{\mathrm{rx}}(\mathbf{H}_R \mathbf{\Theta})$, reciprocal RIS performs as non-reciprocal RIS if
and only if there exists an optimal non-reciprocal RIS $\mathbf{\Theta}^\star \in \mathcal{U}$ for
which the receiver round-trip channel $\mathbf{H}_R \mathbf{\Theta}^\star \mathbf{H}_R^T$ is
symmetric. -/
theorem reciprocalPerformsAsNonReciprocalRx_iff (f_rx : Matrix (Fin N_R) (Fin M) ℂ → ℝ)
    (H_R : Matrix (Fin N_R) (Fin M) ℂ) :
    ReciprocalPerformsAsNonReciprocalRx f_rx H_R ↔
      ∃ Θ_star, IsOptimalNonReciprocalRx f_rx H_R Θ_star ∧ (H_R * Θ_star * H_Rᵀ).IsSymm := by
  rw [reciprocalPerformsAsNonReciprocalRx_iff_transpose, reciprocalPerformsAsNonReciprocal_iff]
  constructor
  · rintro ⟨Θ_star, hopt_star, hsymm⟩
    obtain ⟨hΘ_U, hopt⟩ := (isOptimalNonReciprocal_iff _ _ _).mp hopt_star
    refine ⟨Θ_starᵀ, ⟨transpose_mem_nonReciprocalRIS_iff.mpr hΘ_U, fun Θ hΘ ↦ ?_⟩, ?_⟩
    · simpa [Matrix.transpose_mul] using hopt Θᵀ (transpose_mem_nonReciprocalRIS_iff.mpr hΘ)
    · rw [Matrix.IsSymm] at hsymm ⊢
      simpa [Matrix.transpose_mul, Matrix.mul_assoc] using hsymm.symm
  · rintro ⟨Θ_star, ⟨hΘ_U, hopt⟩, hsymm⟩
    refine ⟨Θ_starᵀ, (isOptimalNonReciprocal_iff _ _ _).mpr
      ⟨transpose_mem_nonReciprocalRIS_iff.mpr hΘ_U, fun Θ hΘ ↦ ?_⟩, ?_⟩
    · simpa [Matrix.transpose_mul] using hopt Θᵀ (transpose_mem_nonReciprocalRIS_iff.mpr hΘ)
    · rw [Matrix.IsSymm] at hsymm ⊢
      simpa [Matrix.transpose_mul, Matrix.mul_assoc] using hsymm.symm

/-- For any performance metric $h(\mathbf{H}_{RT} + \mathbf{H}_R \mathbf{\Theta} \mathbf{H}_T)$
depending on the end-to-end wireless channel $\mathbf{H}$ (Section II line 126, Section III
line 346), the transmitter-side and receiver-side conditions are equivalent: reciprocal RIS performs
as non-reciprocal RIS if and only if some optimal $\mathbf{\Theta}^\star \in \mathcal{U}$ makes
$\mathbf{H}_T^T \mathbf{\Theta}^\star \mathbf{H}_T$ symmetric, if and only if some optimal
$\mathbf{\Theta}^\star \in \mathcal{U}$ makes $\mathbf{H}_R \mathbf{\Theta}^\star \mathbf{H}_R^T$
symmetric. -/
theorem endToEnd_reciprocalPerformsAsNonReciprocal_iff
    (h : Matrix (Fin N_R) (Fin N_T) ℂ → ℝ)
    (H_RT : Matrix (Fin N_R) (Fin N_T) ℂ) (H_R : Matrix (Fin N_R) (Fin M) ℂ)
    (H_T : Matrix (Fin M) (Fin N_T) ℂ) :
    (∃ Θ_star,
        IsOptimalNonReciprocal (fun Y ↦ h (H_RT + H_R * Y)) H_T Θ_star ∧
          (H_Tᵀ * Θ_star * H_T).IsSymm) ↔
      (∃ Θ_star,
        IsOptimalNonReciprocalRx (fun Z ↦ h (H_RT + Z * H_T)) H_R Θ_star ∧
          (H_R * Θ_star * H_Rᵀ).IsSymm) := by
  rw [← reciprocalPerformsAsNonReciprocal_iff, ← reciprocalPerformsAsNonReciprocalRx_iff]
  simp only [reciprocalPerformsAsNonReciprocal_iff_def,
    reciprocalPerformsAsNonReciprocalRx_iff_def, Matrix.mul_assoc]

end MainTheorem

/-! ### Section 2: Rank-One Channels and Corollary 1 -/

section RankOneCorollary

variable {M N_R N_T : ℕ}

/-- Every matrix $\mathbf{H}_T \in \mathbb{C}^{M \times N_T}$ of rank at most $1$ factors as an
outer product $\mathbf{H}_T = \mathbf{a} \mathbf{b}^T = \mathrm{vecMulVec}\, \mathbf{a}\,
\mathbf{b}$ for some vectors $\mathbf{a} \in \mathbb{C}^M$ and $\mathbf{b} \in \mathbb{C}^{N_T}$
(used in the proof of Corollary 1, line 354). -/
theorem exists_eq_vecMulVec_of_rank_le_one {H_T : Matrix (Fin M) (Fin N_T) ℂ}
    (hrank : H_T.rank ≤ 1) :
    ∃ (a : Fin M → ℂ) (b : Fin N_T → ℂ), H_T = Matrix.vecMulVec a b := by
  classical
  let R := LinearMap.range H_T.mulVecLin
  have hfin : Module.finrank ℂ R ≤ 1 := hrank
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hfin with h0 | h1
  · have hbot : R = ⊥ := Submodule.finrank_eq_zero.mp h0
    refine ⟨0, 0, ?_⟩
    ext i j
    have hmem : H_T.mulVecLin (Pi.single j 1) ∈ R := ⟨Pi.single j 1, rfl⟩
    rw [hbot, Submodule.mem_bot] at hmem
    have hij := congrFun hmem i
    simpa [Matrix.mulVec, dotProduct, Pi.single_apply, Matrix.vecMulVec_apply] using hij
  · obtain ⟨⟨a, ha_mem⟩, _, ha_span⟩ := finrank_eq_one_iff'.mp h1
    have hcol : ∀ j : Fin N_T, ∃ c : ℂ, ∀ i : Fin M, H_T i j = a i * c := by
      intro j
      obtain ⟨c, hc⟩ :=
        ha_span ⟨H_T.mulVecLin (Pi.single j 1), ⟨Pi.single j 1, rfl⟩⟩
      refine ⟨c, fun i ↦ ?_⟩
      have hi := congrFun (congrArg Subtype.val hc).symm i
      simpa [Matrix.mulVec, dotProduct, Pi.single_apply, mul_comm] using hi
    refine ⟨a, fun j ↦ (hcol j).choose, ?_⟩
    ext i j
    rw [Matrix.vecMulVec_apply, (hcol j).choose_spec i]

/-- Every matrix $\mathbf{H}_T \in \mathbb{C}^{M \times N_T}$ of rank $1$ factors as an outer
product $\mathbf{H}_T = \mathbf{a} \mathbf{b}^T = \mathrm{vecMulVec}\, \mathbf{a}\, \mathbf{b}$. -/
theorem exists_eq_vecMulVec_of_rank_eq_one {H_T : Matrix (Fin M) (Fin N_T) ℂ}
    (hrank : H_T.rank = 1) :
    ∃ (a : Fin M → ℂ) (b : Fin N_T → ℂ), H_T = Matrix.vecMulVec a b :=
  exists_eq_vecMulVec_of_rank_le_one (le_of_eq hrank)

/-- **Equation (24) (lines 357–361)**: For any outer-product matrix
$\mathbf{H}_T = \mathbf{a} \mathbf{b}^T = \mathrm{vecMulVec}\, \mathbf{a}\, \mathbf{b}$ and any
$\mathbf{\Theta} \in \mathbb{C}^{M \times M}$,
$\mathbf{H}_T^T \mathbf{\Theta} \mathbf{H}_T = (\mathbf{a}^T \mathbf{\Theta} \mathbf{a})
\mathbf{b} \mathbf{b}^T$. -/
theorem vecMulVec_transpose_mul_mul_eq_smul_vecMulVec (a : Fin M → ℂ) (b : Fin N_T → ℂ)
    (Θ : Matrix (Fin M) (Fin M) ℂ) :
    (Matrix.vecMulVec a b)ᵀ * Θ * Matrix.vecMulVec a b =
      (a ⬝ᵥ (Θ *ᵥ a)) • Matrix.vecMulVec b b := by
  ext j₁ j₂
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.vecMulVec_apply,
    Matrix.smul_apply, smul_eq_mul, dotProduct, Matrix.mulVec]
  simp_rw [Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i₁ _ ↦ Finset.sum_congr rfl fun i₂ _ ↦ ?_
  ring

/-- For any outer-product matrix $\mathbf{H}_T = \mathbf{a} \mathbf{b}^T$ and any
$\mathbf{\Theta} \in \mathbb{C}^{M \times M}$, the round-trip channel
$\mathbf{H}_T^T \mathbf{\Theta} \mathbf{H}_T$ is symmetric. -/
theorem vecMulVec_transpose_mul_mul_isSymm (a : Fin M → ℂ) (b : Fin N_T → ℂ)
    (Θ : Matrix (Fin M) (Fin M) ℂ) :
    ((Matrix.vecMulVec a b)ᵀ * Θ * Matrix.vecMulVec a b).IsSymm := by
  rw [vecMulVec_transpose_mul_mul_eq_smul_vecMulVec]
  ext j₁ j₂
  simp [Matrix.vecMulVec_apply, mul_comm (b j₁) (b j₂)]

/-- Whenever $\mathrm{rank}(\mathbf{H}_T) \le 1$, the round-trip channel
$\mathbf{H}_T^T \mathbf{\Theta} \mathbf{H}_T$ is symmetric for every matrix
$\mathbf{\Theta} \in \mathbb{C}^{M \times M}$. -/
theorem roundTripChannel_isSymm_of_rank_le_one {H_T : Matrix (Fin M) (Fin N_T) ℂ}
    (hrank : H_T.rank ≤ 1) (Θ : Matrix (Fin M) (Fin M) ℂ) :
    (H_Tᵀ * Θ * H_T).IsSymm := by
  obtain ⟨a, b, rfl⟩ := exists_eq_vecMulVec_of_rank_le_one hrank
  exact vecMulVec_transpose_mul_mul_isSymm a b Θ

/-- Whenever $\mathrm{rank}(\mathbf{H}_T) = 1$, the round-trip channel
$\mathbf{H}_T^T \mathbf{\Theta} \mathbf{H}_T$ is symmetric for every matrix
$\mathbf{\Theta} \in \mathbb{C}^{M \times M}$. -/
theorem roundTripChannel_isSymm_of_rank_eq_one {H_T : Matrix (Fin M) (Fin N_T) ℂ}
    (hrank : H_T.rank = 1) (Θ : Matrix (Fin M) (Fin M) ℂ) :
    (H_Tᵀ * Θ * H_T).IsSymm :=
  roundTripChannel_isSymm_of_rank_le_one (le_of_eq hrank) Θ

/-- **Corollary 1**: Under the standing assumption of Section II (line 131)
that the maximum of $f(\mathbf{\Theta} \mathbf{H}_T)$ over $\mathcal{U}$ is attained, if
$\mathrm{rank}(\mathbf{H}_T) = 1$, then reciprocal RIS performs as non-reciprocal RIS. -/
theorem reciprocalPerformsAsNonReciprocal_of_rank_eq_one
    {f : Matrix (Fin M) (Fin N_T) ℂ → ℝ} {H_T : Matrix (Fin M) (Fin N_T) ℂ}
    (h_att : ∃ Θ_star, IsOptimalNonReciprocal f H_T Θ_star) (hrank : H_T.rank = 1) :
    ReciprocalPerformsAsNonReciprocal f H_T := by
  rw [reciprocalPerformsAsNonReciprocal_iff]
  obtain ⟨Θ_star, hΘ_star⟩ := h_att
  exact ⟨Θ_star, hΘ_star, roundTripChannel_isSymm_of_rank_eq_one hrank Θ_star⟩

/-- Generalization of Corollary 1 to $\mathrm{rank}(\mathbf{H}_T) \le 1$. -/
theorem reciprocalPerformsAsNonReciprocal_of_rank_le_one
    {f : Matrix (Fin M) (Fin N_T) ℂ → ℝ} {H_T : Matrix (Fin M) (Fin N_T) ℂ}
    (h_att : ∃ Θ_star, IsOptimalNonReciprocal f H_T Θ_star) (hrank : H_T.rank ≤ 1) :
    ReciprocalPerformsAsNonReciprocal f H_T := by
  rw [reciprocalPerformsAsNonReciprocal_iff]
  obtain ⟨Θ_star, hΘ_star⟩ := h_att
  exact ⟨Θ_star, hΘ_star, roundTripChannel_isSymm_of_rank_le_one hrank Θ_star⟩

/-- **Corollary 1 for continuous metrics**: For any continuous performance
metric $f : \mathbb{C}^{M \times N_T} \to \mathbb{R}$, if $\mathrm{rank}(\mathbf{H}_T) = 1$, then
reciprocal RIS performs as non-reciprocal RIS. -/
theorem reciprocalPerformsAsNonReciprocal_of_rank_eq_one_of_continuous
    {f : Matrix (Fin M) (Fin N_T) ℂ → ℝ} (hf : Continuous f)
    {H_T : Matrix (Fin M) (Fin N_T) ℂ} (hrank : H_T.rank = 1) :
    ReciprocalPerformsAsNonReciprocal f H_T :=
  reciprocalPerformsAsNonReciprocal_of_rank_eq_one
    (exists_isOptimalNonReciprocal_of_continuous hf H_T) hrank

/-- When $\mathrm{rank}(\mathbf{H}_T) \le 1$, the set of effective channels
$\{\mathbf{\Theta} \mathbf{H}_T : \mathbf{\Theta} \in \mathcal{S}\}$ realizable by a reciprocal RIS
is identical to the set $\{\mathbf{\Theta} \mathbf{H}_T : \mathbf{\Theta} \in \mathcal{U}\}$
realizable by a non-reciprocal RIS. -/
theorem image_reciprocalRIS_mul_eq_of_rank_le_one {H_T : Matrix (Fin M) (Fin N_T) ℂ}
    (hrank : H_T.rank ≤ 1) :
    (fun Θ ↦ Θ * H_T) '' reciprocalRIS M = (fun Θ ↦ Θ * H_T) '' nonReciprocalRIS M := by
  ext Y
  simp only [Set.mem_image]
  constructor
  · rintro ⟨Θ, hΘ, rfl⟩
    exact ⟨Θ, reciprocalRIS_subset_nonReciprocalRIS hΘ, rfl⟩
  · rintro ⟨Θ_U, hΘ_U, rfl⟩
    have hgram : H_Tᴴ * H_T = (Θ_U * H_T)ᴴ * (Θ_U * H_T) := by
      rw [Matrix.conjTranspose_mul, ← Matrix.mul_assoc, Matrix.mul_assoc H_Tᴴ,
        mem_nonReciprocalRIS_iff.mp hΘ_U, Matrix.mul_one]
    have hsymm : (H_Tᵀ * (Θ_U * H_T)).IsSymm := by
      rw [← Matrix.mul_assoc]
      exact roundTripChannel_isSymm_of_rank_le_one hrank Θ_U
    exact (exists_mem_reciprocalRIS_mul_eq_iff H_T (Θ_U * H_T)).mpr ⟨hgram, hsymm⟩

/-- **Corollary 1 (set-equality form, )**: If $\mathrm{rank}(\mathbf{H}_T) = 1$,
then $\{\mathbf{\Theta} \mathbf{H}_T : \mathbf{\Theta} \in \mathcal{S}\} =
\{\mathbf{\Theta} \mathbf{H}_T : \mathbf{\Theta} \in \mathcal{U}\}$. -/
theorem image_reciprocalRIS_mul_eq_of_rank_eq_one {H_T : Matrix (Fin M) (Fin N_T) ℂ}
    (hrank : H_T.rank = 1) :
    (fun Θ ↦ Θ * H_T) '' reciprocalRIS M = (fun Θ ↦ Θ * H_T) '' nonReciprocalRIS M :=
  image_reciprocalRIS_mul_eq_of_rank_le_one (le_of_eq hrank)

/-- **Corollary 1 (supremum-equality form, )**: If
$\mathrm{rank}(\mathbf{H}_T) = 1$, then for every performance metric
$f : \mathbb{C}^{M \times N_T} \to \mathbb{R}$,
$\sup_{\mathbf{\Theta} \in \mathcal{S}} f(\mathbf{\Theta} \mathbf{H}_T) =
\sup_{\mathbf{\Theta} \in \mathcal{U}} f(\mathbf{\Theta} \mathbf{H}_T)$. -/
theorem sSup_image_reciprocalRIS_eq_of_rank_eq_one (f : Matrix (Fin M) (Fin N_T) ℂ → ℝ)
    {H_T : Matrix (Fin M) (Fin N_T) ℂ} (hrank : H_T.rank = 1) :
    sSup ((fun Θ ↦ f (Θ * H_T)) '' reciprocalRIS M) = maxNonReciprocalMetric f H_T := by
  have hcomp : (fun Θ : Matrix (Fin M) (Fin M) ℂ ↦ f (Θ * H_T)) = f ∘ fun Θ ↦ Θ * H_T := rfl
  rw [maxNonReciprocalMetric_def, hcomp, Set.image_comp, Set.image_comp,
    image_reciprocalRIS_mul_eq_of_rank_eq_one hrank]

/-- Single transmitting antenna specialization ($N_T \le 1$, Section III line 367, covering SISO and
SIMO systems): if $N_T \le 1$, then $\mathrm{rank}(\mathbf{H}_T) \le 1$ and reciprocal RIS performs
as non-reciprocal RIS regardless of the number of receiving antennas. -/
theorem reciprocalPerformsAsNonReciprocal_of_single_tx_antenna
    {f : Matrix (Fin M) (Fin N_T) ℂ → ℝ} {H_T : Matrix (Fin M) (Fin N_T) ℂ}
    (h_att : ∃ Θ_star, IsOptimalNonReciprocal f H_T Θ_star) (hNT : N_T ≤ 1) :
    ReciprocalPerformsAsNonReciprocal f H_T := by
  have hrank : H_T.rank ≤ 1 := (H_T.rank_le_width).trans (by simpa using hNT)
  exact reciprocalPerformsAsNonReciprocal_of_rank_le_one h_att hrank

/-- Receiver-side rank-at-most-one corollary (Section III line 369): if
$\mathrm{rank}(\mathbf{H}_R) \le 1$, then reciprocal RIS performs as non-reciprocal RIS for any
receiver-side metric $f_{\mathrm{rx}}(\mathbf{H}_R \mathbf{\Theta})$ whose maximum over
$\mathcal{U}$ is attained. -/
theorem reciprocalPerformsAsNonReciprocalRx_of_rank_le_one
    {f_rx : Matrix (Fin N_R) (Fin M) ℂ → ℝ} {H_R : Matrix (Fin N_R) (Fin M) ℂ}
    (h_att : ∃ Θ_star, IsOptimalNonReciprocalRx f_rx H_R Θ_star) (hrank : H_R.rank ≤ 1) :
    ReciprocalPerformsAsNonReciprocalRx f_rx H_R := by
  rw [reciprocalPerformsAsNonReciprocalRx_iff_transpose]
  obtain ⟨Θ_star, hΘ_U, hopt⟩ := h_att
  have h_att_T : ∃ Θ_T, IsOptimalNonReciprocal (fun Y ↦ f_rx Yᵀ) H_Rᵀ Θ_T := by
    refine ⟨Θ_starᵀ, (isOptimalNonReciprocal_iff _ _ _).mpr
      ⟨transpose_mem_nonReciprocalRIS_iff.mpr hΘ_U, fun Θ hΘ ↦ ?_⟩⟩
    simpa [Matrix.transpose_mul] using hopt Θᵀ (transpose_mem_nonReciprocalRIS_iff.mpr hΘ)
  have hrank_T : H_Rᵀ.rank ≤ 1 := by rw [Matrix.rank_transpose]; exact hrank
  exact reciprocalPerformsAsNonReciprocal_of_rank_le_one h_att_T hrank_T

/-- Receiver-side rank-one corollary (Section III line 369, covering MISO systems and single
receiving devices in LoS/far-field conditions): if $\mathrm{rank}(\mathbf{H}_R) = 1$, then
reciprocal RIS performs as non-reciprocal RIS for any receiver-side metric
$f_{\mathrm{rx}}(\mathbf{H}_R \mathbf{\Theta})$ whose maximum over $\mathcal{U}$ is attained. -/
theorem reciprocalPerformsAsNonReciprocalRx_of_rank_eq_one
    {f_rx : Matrix (Fin N_R) (Fin M) ℂ → ℝ} {H_R : Matrix (Fin N_R) (Fin M) ℂ}
    (h_att : ∃ Θ_star, IsOptimalNonReciprocalRx f_rx H_R Θ_star) (hrank : H_R.rank = 1) :
    ReciprocalPerformsAsNonReciprocalRx f_rx H_R :=
  reciprocalPerformsAsNonReciprocalRx_of_rank_le_one h_att (le_of_eq hrank)

/-- Single receiving antenna specialization ($N_R \le 1$, Section III line 369, covering SISO and
MISO systems): if $N_R \le 1$, then $\mathrm{rank}(\mathbf{H}_R) \le 1$ and reciprocal RIS performs
as non-reciprocal RIS for any receiver-side metric $f_{\mathrm{rx}}(\mathbf{H}_R \mathbf{\Theta})$
whose maximum over $\mathcal{U}$ is attained. -/
theorem reciprocalPerformsAsNonReciprocalRx_of_single_rx_antenna
    {f_rx : Matrix (Fin N_R) (Fin M) ℂ → ℝ} {H_R : Matrix (Fin N_R) (Fin M) ℂ}
    (h_att : ∃ Θ_star, IsOptimalNonReciprocalRx f_rx H_R Θ_star) (hNR : N_R ≤ 1) :
    ReciprocalPerformsAsNonReciprocalRx f_rx H_R := by
  have hrank : H_R.rank ≤ 1 := (H_R.rank_le_height).trans (by simpa using hNR)
  exact reciprocalPerformsAsNonReciprocalRx_of_rank_le_one h_att hrank

/-- End-to-end channel rank-at-most-one corollary (Section III lines 370–371): for any metric
$h(\mathbf{H}_{RT} + \mathbf{H}_R \mathbf{\Theta} \mathbf{H}_T)$ depending on the end-to-end
channel $\mathbf{H}$ whose maximum over $\mathcal{U}$ is attained, if either
$\mathrm{rank}(\mathbf{H}_T) \le 1$ or $\mathrm{rank}(\mathbf{H}_R) \le 1$, then a reciprocal RIS
achieves optimal non-reciprocal performance. -/
theorem endToEnd_reciprocalPerformsAsNonReciprocal_of_rank_le_one_or
    {h : Matrix (Fin N_R) (Fin N_T) ℂ → ℝ}
    {H_RT : Matrix (Fin N_R) (Fin N_T) ℂ} {H_R : Matrix (Fin N_R) (Fin M) ℂ}
    {H_T : Matrix (Fin M) (Fin N_T) ℂ}
    (h_att : ∃ Θ_star ∈ nonReciprocalRIS M, ∀ Θ ∈ nonReciprocalRIS M,
      h (risChannel H_RT H_R Θ H_T) ≤ h (risChannel H_RT H_R Θ_star H_T))
    (hrank : H_T.rank ≤ 1 ∨ H_R.rank ≤ 1) :
    ∃ Θ_star ∈ reciprocalRIS M, ∀ Θ ∈ nonReciprocalRIS M,
      h (risChannel H_RT H_R Θ H_T) ≤ h (risChannel H_RT H_R Θ_star H_T) := by
  rcases hrank with hT | hR
  · have h_att_T : ∃ Θ_star, IsOptimalNonReciprocal (fun Y ↦ h (H_RT + H_R * Y)) H_T Θ_star := by
      obtain ⟨Θ_star, hΘ_U, hopt⟩ := h_att
      refine ⟨Θ_star, (isOptimalNonReciprocal_iff _ _ _).mpr ⟨hΘ_U, fun Θ hΘ ↦ ?_⟩⟩
      simpa only [risChannel_def, Matrix.mul_assoc] using hopt Θ hΘ
    obtain ⟨Θ_S, hΘ_S, hopt⟩ :=
      (reciprocalPerformsAsNonReciprocal_iff_def _ _).mp
        (reciprocalPerformsAsNonReciprocal_of_rank_le_one h_att_T hT)
    refine ⟨Θ_S, hΘ_S, fun Θ hΘ ↦ ?_⟩
    simpa only [risChannel_def, Matrix.mul_assoc] using hopt Θ hΘ
  · have h_att_R : ∃ Θ_star, IsOptimalNonReciprocalRx (fun Z ↦ h (H_RT + Z * H_T)) H_R Θ_star := by
      obtain ⟨Θ_star, hΘ_U, hopt⟩ := h_att
      refine ⟨Θ_star, hΘ_U, fun Θ hΘ ↦ ?_⟩
      simpa only [risChannel_def] using hopt Θ hΘ
    obtain ⟨Θ_S, hΘ_S, hopt⟩ := reciprocalPerformsAsNonReciprocalRx_of_rank_le_one h_att_R hR
    refine ⟨Θ_S, hΘ_S, fun Θ hΘ ↦ ?_⟩
    simpa only [risChannel_def] using hopt Θ hΘ

/-- End-to-end channel rank-one corollary (Section III line 370): for any end-to-end metric
$h(\mathbf{H}_{RT} + \mathbf{H}_R \mathbf{\Theta} \mathbf{H}_T)$ whose maximum over $\mathcal{U}$
is attained, if $\mathrm{rank}(\mathbf{H}_T) = 1$ or $\mathrm{rank}(\mathbf{H}_R) = 1$, then
reciprocal RIS performs as non-reciprocal RIS. -/
theorem endToEnd_reciprocalPerformsAsNonReciprocal_of_rank_eq_one_or
    {h : Matrix (Fin N_R) (Fin N_T) ℂ → ℝ}
    {H_RT : Matrix (Fin N_R) (Fin N_T) ℂ} {H_R : Matrix (Fin N_R) (Fin M) ℂ}
    {H_T : Matrix (Fin M) (Fin N_T) ℂ}
    (h_att : ∃ Θ_star ∈ nonReciprocalRIS M, ∀ Θ ∈ nonReciprocalRIS M,
      h (risChannel H_RT H_R Θ H_T) ≤ h (risChannel H_RT H_R Θ_star H_T))
    (hrank : H_T.rank = 1 ∨ H_R.rank = 1) :
    ∃ Θ_star ∈ reciprocalRIS M, ∀ Θ ∈ nonReciprocalRIS M,
      h (risChannel H_RT H_R Θ H_T) ≤ h (risChannel H_RT H_R Θ_star H_T) :=
  endToEnd_reciprocalPerformsAsNonReciprocal_of_rank_le_one_or h_att
    (hrank.imp le_of_eq le_of_eq)

/-- Single-user SISO, SIMO, and MISO specialization (Section III line 371): for any end-to-end
channel metric $h(\mathbf{H}_{RT} + \mathbf{H}_R \mathbf{\Theta} \mathbf{H}_T)$ whose maximum over
$\mathcal{U}$ is attained, if $N_T \le 1$ or $N_R \le 1$, then reciprocal RIS performs as
non-reciprocal RIS. -/
theorem endToEnd_reciprocalPerformsAsNonReciprocal_of_single_antenna_or
    {h : Matrix (Fin N_R) (Fin N_T) ℂ → ℝ}
    {H_RT : Matrix (Fin N_R) (Fin N_T) ℂ} {H_R : Matrix (Fin N_R) (Fin M) ℂ}
    {H_T : Matrix (Fin M) (Fin N_T) ℂ}
    (h_att : ∃ Θ_star ∈ nonReciprocalRIS M, ∀ Θ ∈ nonReciprocalRIS M,
      h (risChannel H_RT H_R Θ H_T) ≤ h (risChannel H_RT H_R Θ_star H_T))
    (hsingle : N_T ≤ 1 ∨ N_R ≤ 1) :
    ∃ Θ_star ∈ reciprocalRIS M, ∀ Θ ∈ nonReciprocalRIS M,
      h (risChannel H_RT H_R Θ H_T) ≤ h (risChannel H_RT H_R Θ_star H_T) :=
  endToEnd_reciprocalPerformsAsNonReciprocal_of_rank_le_one_or h_att <|
    hsingle.imp (fun hNT ↦ (H_T.rank_le_width).trans (by simpa using hNT))
      (fun hNR ↦ (H_R.rank_le_height).trans (by simpa using hNR))

end RankOneCorollary

end Papers.arxiv_2610_30896
