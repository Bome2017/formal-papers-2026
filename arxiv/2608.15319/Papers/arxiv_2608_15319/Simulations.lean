module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lawrence Fulton, Christopher Fulton, Arvind
   Sharma, Aleksandar Tomic, "CORAL: Constrained Oblique Rotation with Anchored Loadings for
   Fidelity-Constrained Decorrelation", arXiv:2608.15319, https://arxiv.org/abs/2608.15319.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Lawrence V. Fulton, Christopher P. Fulton,
Arvind Sharma, and Aleksandar Tomić, "CORAL: Constrained Oblique Rotation with Anchored Loadings
for Fidelity-Constrained Decorrelation", arXiv:2608.15319 (v1), https://arxiv.org/abs/2608.15319.
Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See Papers/arxiv-2608.15319/README.md.
-/

public import Papers.arxiv_2608_15319.Benchmarks

/-!
# Simulation Correlation Structures and PCA Ordering Witnesses (`arXiv:2608.15319v1`)

Lean 4 formalization of the simulation correlation matrix generator (Section 4.1) and closed-form
PCA/exact-threshold separation witnesses from Lawrence V. Fulton, Christopher P. Fulton, Arvind
Sharma, and Aleksandar Tomić, *CORAL: Constrained Oblique Rotation with Anchored Loadings for
Fidelity-Constrained Decorrelation* (`arXiv:2608.15319v1`,
`sn-article.tex`).

## Main declarations

- **Simulation correlation structures (Section 4.1, `\label{sec:simulation}`)**:
  `Papers.«arxiv-2608.15319».simCovMatrix` ($M = \frac{1}{p} G G^\top + \frac{1}{2} I$),
  `Papers.«arxiv-2608.15319».simCorrMatrix` ($R = \Delta^{-1/2} M \Delta^{-1/2}$),
  `Papers.«arxiv-2608.15319».posDef_simCovMatrix`,
  `Papers.«arxiv-2608.15319».half_le_simCovMatrix_diag`,
  `Papers.«arxiv-2608.15319».posDef_simCorrMatrix`,
  `Papers.«arxiv-2608.15319».isSymm_simCorrMatrix`,
  `Papers.«arxiv-2608.15319».isStandardized_simCorrMatrix`,
  `Papers.«arxiv-2608.15319».simCorrMatrix_mem_elliptope`, and
  `Papers.«arxiv-2608.15319».abs_simCorrMatrix_apply_le_one`.
- **Non-degenerate intended-domain witnesses**:
  `Papers.«arxiv-2608.15319».simCorrMatrix_const_one_witness` (`Fin 2`),
  `Papers.«arxiv-2608.15319».coralWitnessCorr_pca_benchmark_witness` (`Fin 2`),
  `Papers.«arxiv-2608.15319».pcaSumVsRhoStarCorr` (`Fin 5`), and
  `Papers.«arxiv-2608.15319».pcaSumVsRhoStarWitness` proving
  $\rho_{\mathrm{PCA,min}} \le \rho_\star(R) \le 4/5 < \bar{\rho}_{\mathrm{PCA}}$.

## Source correspondence

- `arXiv:2608.15319v1` (`sn-article.tex`):
  - Section 4.1 (`\label{sec:simulation}`, lines 876–889):
    `Papers.«arxiv-2608.15319».simCovMatrix`, `Papers.«arxiv-2608.15319».simCorrMatrix`.
  - Sections 5 & 6 (`sn-article.tex:935, 1105`):
    `Papers.«arxiv-2608.15319».pcaSumVsRhoStarCorr`,
    `Papers.«arxiv-2608.15319».pcaSumVsRhoStarWitness`.

## Formalization notes

- `sn-article.tex:935, 1105` (prose precision note): the paper states broadly that "PCA is not
  a lower bound on $\rho_\star(R)$" and "no analogous ordering follows a priori". For the
  bottleneck PCA fidelity $\rho_{\mathrm{PCA,min}}$, the bound
  $\rho_{\mathrm{PCA,min}}(C_{\mathrm{PCA}}) \le \rho_\star(R)$ holds unconditionally for every
  positive-definite $R$
  (`Papers.«arxiv-2608.15319».pcaBottleneckFidelity_spectralPcaCorrMatrix_le_rhoStar`).
  The absence of an upper bound by $\rho_\star(R)$ holds for the sum-optimal benchmark
  $\bar{\rho}_{\mathrm{PCA}}$, as witnessed on `pcaSumVsRhoStarCorr` (`pcaSumVsRhoStarWitness`).
-/

public section

namespace Papers.arxiv_2608_15319

open Matrix
open scoped Matrix

/-! ### Section 4.1: Simulation correlation matrix generator -/

section SimulationCorrelation

/-- The simulated positive-definite covariance matrix $M = \frac{1}{p} G G^\top + \frac{1}{2} I$
from Section 4.1. -/
noncomputable def simCovMatrix {p : ℕ} (G : Matrix (Fin p) (Fin p) ℝ) :
    Matrix (Fin p) (Fin p) ℝ :=
  ((p : ℝ)⁻¹) • (G * Gᵀ) + (2⁻¹ : ℝ) • (1 : Matrix (Fin p) (Fin p) ℝ)

/-- Definitional equation for `Papers.«arxiv-2608.15319».simCovMatrix`. -/
theorem simCovMatrix_def {p : ℕ} (G : Matrix (Fin p) (Fin p) ℝ) :
    simCovMatrix G = ((p : ℝ)⁻¹) • (G * Gᵀ) + (2⁻¹ : ℝ) • (1 : Matrix (Fin p) (Fin p) ℝ) := by
  rw [simCovMatrix]

@[simp, grind =]
theorem simCovMatrix_apply {p : ℕ} (G : Matrix (Fin p) (Fin p) ℝ) (i j : Fin p) :
    simCovMatrix G i j =
      (p : ℝ)⁻¹ * (∑ k : Fin p, G i k * G j k) + (if i = j then (2⁻¹ : ℝ) else 0) := by
  rw [simCovMatrix_def]
  simp [Matrix.mul_apply, Matrix.one_apply]

/-- The simulated correlation matrix $R = \Delta^{-1/2} M \Delta^{-1/2}$ obtained by standardizing
$M = \frac{1}{p} G G^\top + \frac{1}{2} I$ by its diagonal variance matrix
$\Delta = \mathrm{diag}(M)$. -/
noncomputable def simCorrMatrix {p : ℕ} (G : Matrix (Fin p) (Fin p) ℝ) :
    Matrix (Fin p) (Fin p) ℝ :=
  covToCorr (simCovMatrix G)

/-- Definitional equation for `Papers.«arxiv-2608.15319».simCorrMatrix`. -/
theorem simCorrMatrix_def {p : ℕ} (G : Matrix (Fin p) (Fin p) ℝ) :
    simCorrMatrix G = covToCorr (simCovMatrix G) := by
  rw [simCorrMatrix]

/-- Entrywise formula for `Papers.«arxiv-2608.15319».simCorrMatrix`. -/
@[simp, grind =]
theorem simCorrMatrix_apply {p : ℕ} (G : Matrix (Fin p) (Fin p) ℝ) (i j : Fin p) :
    simCorrMatrix G i j =
      (Real.sqrt (simCovMatrix G i i))⁻¹ * simCovMatrix G i j *
        (Real.sqrt (simCovMatrix G j j))⁻¹ := by
  rw [simCorrMatrix_def, covToCorr_apply]

/-- For every matrix `G : Matrix (Fin p) (Fin p) ℝ`, `simCovMatrix G` is positive definite. -/
theorem posDef_simCovMatrix {p : ℕ} (G : Matrix (Fin p) (Fin p) ℝ) :
    (simCovMatrix G).PosDef := by
  have hGpsd : (((p : ℝ)⁻¹) • (G * Gᵀ)).PosSemidef := by
    have hGGt : (G * Gᵀ).PosSemidef := by
      simpa [conjTranspose_eq_transpose_of_trivial] using posSemidef_self_mul_conjTranspose G
    exact hGGt.smul (inv_nonneg.mpr (Nat.cast_nonneg p))
  have hIpd : ((2⁻¹ : ℝ) • (1 : Matrix (Fin p) (Fin p) ℝ)).PosDef :=
    PosDef.one.smul (by norm_num : (0 : ℝ) < 2⁻¹)
  rw [simCovMatrix_def]
  refine PosDef.of_dotProduct_mulVec_pos (hGpsd.isHermitian.add hIpd.isHermitian) fun x hx ↦ ?_
  have h1 : 0 ≤ star x ⬝ᵥ ((((p : ℝ)⁻¹) • (G * Gᵀ)) *ᵥ x) := hGpsd.dotProduct_mulVec_nonneg x
  have h2 : 0 < star x ⬝ᵥ (((2⁻¹ : ℝ) • (1 : Matrix (Fin p) (Fin p) ℝ)) *ᵥ x) :=
    hIpd.dotProduct_mulVec_pos hx
  simpa [add_mulVec, dotProduct_add] using add_pos_of_nonneg_of_pos h1 h2

/-- Every diagonal entry of `simCovMatrix G` is at least `1 / 2`. -/
theorem half_le_simCovMatrix_diag {p : ℕ} (G : Matrix (Fin p) (Fin p) ℝ) (j : Fin p) :
    (2⁻¹ : ℝ) ≤ simCovMatrix G j j := by
  rw [simCovMatrix_apply]
  have hsq : 0 ≤ (p : ℝ)⁻¹ * ∑ k : Fin p, G j k * G j k := by
    refine mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg p)) (Finset.sum_nonneg fun k _ ↦ ?_)
    exact mul_self_nonneg (G j k)
  simp [hsq]

/-- For every `G : Matrix (Fin p) (Fin p) ℝ`, `simCorrMatrix G` is positive definite. -/
theorem posDef_simCorrMatrix {p : ℕ} (G : Matrix (Fin p) (Fin p) ℝ) :
    (simCorrMatrix G).PosDef :=
  (posDef_simCovMatrix G).posDef_covToCorr

/-- For every `G : Matrix (Fin p) (Fin p) ℝ`, `simCorrMatrix G` is symmetric. -/
theorem isSymm_simCorrMatrix {p : ℕ} (G : Matrix (Fin p) (Fin p) ℝ) :
    (simCorrMatrix G).IsSymm :=
  (posDef_simCovMatrix G).isSymm_covToCorr

/-- For every `G : Matrix (Fin p) (Fin p) ℝ`, `simCorrMatrix G` has unit diagonal
(`Matrix.IsStandardized`). -/
theorem isStandardized_simCorrMatrix {p : ℕ} (G : Matrix (Fin p) (Fin p) ℝ) :
    (simCorrMatrix G).IsStandardized :=
  (posDef_simCovMatrix G).isStandardized_covToCorr

/-- For every `G : Matrix (Fin p) (Fin p) ℝ`, `simCorrMatrix G` belongs to `Matrix.elliptope p`. -/
theorem simCorrMatrix_mem_elliptope {p : ℕ} (G : Matrix (Fin p) (Fin p) ℝ) :
    simCorrMatrix G ∈ elliptope p :=
  (posDef_simCovMatrix G).covToCorr_mem_elliptope

/-- Every entry of `simCorrMatrix G` lies in `[-1, 1]`. -/
theorem abs_simCorrMatrix_apply_le_one {p : ℕ} (G : Matrix (Fin p) (Fin p) ℝ) (i j : Fin p) :
    |simCorrMatrix G i j| ≤ 1 :=
  (posDef_simCovMatrix G).abs_covToCorr_apply_le_one i j

end SimulationCorrelation

/-! ### Explicit non-degenerate intended-domain witnesses (`Fin 2` and `Fin 5`) -/

section Witness

/-- Non-trivial simulation witness on `Fin 2`: taking `G` to be the all-ones matrix produces a
strictly off-diagonal standardized correlation matrix (`simCorrMatrix G 0 1 = 2 / 3`), whereas the
unstandardized `simCovMatrix G` fails `IsStandardized` (`simCovMatrix G 0 0 = 3 / 2`). -/
theorem simCorrMatrix_const_one_witness :
    let G : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun _ _ ↦ 1
    simCorrMatrix G ∈ elliptope 2 ∧ (simCorrMatrix G).PosDef ∧
      simCorrMatrix G 0 1 = 2 / 3 ∧ ¬ (simCovMatrix G).IsStandardized := by
  let G : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun _ _ ↦ 1
  have h00 : simCovMatrix G 0 0 = 3 / 2 := by
    simp [G, simCovMatrix_apply]
    norm_num
  have h11 : simCovMatrix G 1 1 = 3 / 2 := by
    simp [G, simCovMatrix_apply]
    norm_num
  have h01 : simCovMatrix G 0 1 = 1 := by
    simp [G, simCovMatrix_apply]
  refine ⟨simCorrMatrix_mem_elliptope G, posDef_simCorrMatrix G, ?_, ?_⟩
  · have hsqrt_ne : Real.sqrt (3 / 2) ≠ 0 := by positivity
    have hsq : Real.sqrt (3 / 2) * Real.sqrt (3 / 2) = 3 / 2 := Real.mul_self_sqrt (by norm_num)
    rw [simCorrMatrix_apply, h00, h11, h01]
    field_simp [hsqrt_ne]
    linarith [hsq]
  · intro hstd
    have hdiag0 := hstd 0
    rw [h00] at hdiag0
    norm_num at hdiag0

/-- PCA eigendecomposition and benchmark separation witness on
`Papers.«arxiv-2608.15319».coralWitnessCorr`: using the orthogonal Hadamard-scaled eigenbasis `V`,
PCA attains bottleneck fidelity `1 / √5` and sum-optimal fidelity `3 / (2 √5)`, both strictly below
ZCA's diagonal fidelity `3 / √10`. -/
theorem coralWitnessCorr_pca_benchmark_witness :
    let V : Matrix (Fin 2) (Fin 2) ℝ :=
      Matrix.of fun i j ↦ if i = 1 ∧ j = 1 then -(Real.sqrt 2)⁻¹ else (Real.sqrt 2)⁻¹
    let lam : Fin 2 → ℝ := fun j ↦ if j = 0 then (8 / 5 : ℝ) else 2 / 5
    V ∈ orthogonalGroup (Fin 2) ℝ ∧
      (∀ j, 0 < lam j) ∧
      coralWitnessCorr = V * Matrix.diagonal lam * Vᵀ ∧
      pcaBottleneckFidelity (pcaCorrMatrix V lam) = (Real.sqrt 5)⁻¹ ∧
      pcaSumOptimalFidelity (pcaCorrMatrix V lam) = 3 / (2 * Real.sqrt 5) ∧
      pcaSumOptimalFidelity (pcaCorrMatrix V lam) < covSqrt coralWitnessCorr 0 0 := by
  let V : Matrix (Fin 2) (Fin 2) ℝ :=
    Matrix.of fun i j ↦ if i = 1 ∧ j = 1 then -(Real.sqrt 2)⁻¹ else (Real.sqrt 2)⁻¹
  let lam : Fin 2 → ℝ := fun j ↦ if j = 0 then (8 / 5 : ℝ) else 2 / 5
  have hsqrt2_ne : Real.sqrt 2 ≠ 0 := by positivity
  have hsq2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  have hV : V ∈ orthogonalGroup (Fin 2) ℝ := by
    rw [mem_orthogonalGroup_iff]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [V, Matrix.mul_apply, Fin.sum_univ_two] <;>
      field_simp [hsqrt2_ne] <;>
      linarith [hsq2]
  have hlam : ∀ j, 0 < lam j := fun j ↦ by fin_cases j <;> norm_num [lam]
  have hdecomp : coralWitnessCorr = V * Matrix.diagonal lam * Vᵀ := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [V, lam, coralWitnessCorr_apply, Matrix.mul_apply, Fin.sum_univ_two] <;>
      field_simp [hsqrt2_ne] <;>
      linarith [hsq2]
  have h5_pos : 0 < Real.sqrt 5 := by positivity
  have hsqrt85 : (Real.sqrt 2)⁻¹ * Real.sqrt (8 / 5) = 2 / Real.sqrt 5 := by
    have h85 : Real.sqrt (8 / 5) = 2 * Real.sqrt 2 / Real.sqrt 5 := by
      have h : (8 / 5 : ℝ) = (2 * Real.sqrt 2 / Real.sqrt 5) ^ 2 := by
        field_simp [h5_pos.ne']
        nlinarith [hsq2, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5)]
      rw [h, Real.sqrt_sq (by positivity)]
    rw [h85]; field_simp [hsqrt2_ne, h5_pos.ne']
  have hsqrt25 : (Real.sqrt 2)⁻¹ * Real.sqrt (2 / 5) = (Real.sqrt 5)⁻¹ := by
    have h25 : Real.sqrt (2 / 5) = Real.sqrt 2 / Real.sqrt 5 := by
      have h : (2 / 5 : ℝ) = (Real.sqrt 2 / Real.sqrt 5) ^ 2 := by
        field_simp [h5_pos.ne']
        nlinarith [hsq2, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5)]
      rw [h, Real.sqrt_sq (by positivity)]
    rw [h25]; field_simp [hsqrt2_ne, h5_pos.ne']
  have hc00 : |pcaCorrMatrix V lam 0 0| = 2 / Real.sqrt 5 := by
    rw [pcaCorrMatrix_apply]
    simp only [V, lam, of_apply, Fin.isValue, zero_ne_one, and_self, ↓reduceIte]
    rw [hsqrt85, abs_of_pos (by positivity)]
  have hc01 : |pcaCorrMatrix V lam 0 1| = (Real.sqrt 5)⁻¹ := by
    rw [pcaCorrMatrix_apply]
    simp only [V, lam, of_apply, Fin.isValue, zero_ne_one, one_ne_zero, false_and, ↓reduceIte]
    rw [hsqrt25, abs_of_pos (inv_pos.mpr h5_pos)]
  have hc10 : |pcaCorrMatrix V lam 1 0| = 2 / Real.sqrt 5 := by
    rw [pcaCorrMatrix_apply]
    simp only [V, lam, of_apply, Fin.isValue, zero_ne_one, true_and, ↓reduceIte]
    rw [hsqrt85, abs_of_pos (by positivity)]
  have hc11 : |pcaCorrMatrix V lam 1 1| = (Real.sqrt 5)⁻¹ := by
    rw [pcaCorrMatrix_apply]
    simp only [V, lam, of_apply, Fin.isValue, one_ne_zero, and_self, ↓reduceIte, neg_mul]
    rw [abs_neg, hsqrt25, abs_of_pos (inv_pos.mpr h5_pos)]
  have hinv5_le : (Real.sqrt 5)⁻¹ ≤ 2 / Real.sqrt 5 := by
    simpa [one_div] using div_le_div_of_nonneg_right (by norm_num : (1 : ℝ) ≤ 2) h5_pos.le
  have h2 (x : Fin 2) : x = 0 ∨ x = 1 := by fin_cases x <;> simp
  have hmatch : ∀ σ : Equiv.Perm (Fin 2),
      pcaMatchedMin (pcaCorrMatrix V lam) σ = (Real.sqrt 5)⁻¹ ∧
      pcaMatchedMean (pcaCorrMatrix V lam) σ = 3 / (2 * Real.sqrt 5) := by
    intro σ
    have hperm : σ = 1 ∨ σ = Equiv.swap 0 1 := by
      have hne : σ 1 ≠ σ 0 := σ.injective.ne (by decide)
      rcases h2 (σ 0) with h0 | h0 <;> rcases h2 (σ 1) with h1 | h1
      · exact absurd (h1.trans h0.symm) hne
      · left; ext k; fin_cases k <;> simp [h0, h1]
      · right; ext k; fin_cases k <;> simp [h0, h1]
      · exact absurd (h1.trans h0.symm) hne
    rcases hperm with rfl | rfl
    · refine ⟨le_antisymm ?_ (le_pcaMatchedMin_iff.mpr fun j ↦ ?_), ?_⟩
      · simpa only [Equiv.Perm.one_apply, hc11] using
          pcaMatchedMin_le_abs (pcaCorrMatrix V lam) 1 1
      · rcases h2 j with rfl | rfl
        · simpa only [Equiv.Perm.one_apply, hc00] using hinv5_le
        · rw [Equiv.Perm.one_apply, hc11]
      · rw [pcaMatchedMean_def, Fin.sum_univ_two]
        simp only [Equiv.Perm.one_apply, hc00, hc11, Nat.cast_ofNat]
        field_simp [h5_pos.ne']; ring
    · refine ⟨le_antisymm ?_ (le_pcaMatchedMin_iff.mpr fun j ↦ ?_), ?_⟩
      · simpa only [Equiv.swap_apply_left, hc01] using
          pcaMatchedMin_le_abs (pcaCorrMatrix V lam) (Equiv.swap 0 1) 0
      · rcases h2 j with rfl | rfl
        · rw [Equiv.swap_apply_left, hc01]
        · simpa only [Equiv.swap_apply_right, hc10] using hinv5_le
      · rw [pcaMatchedMean_def, Fin.sum_univ_two]
        simp only [Equiv.swap_apply_left, Equiv.swap_apply_right, hc01, hc10, Nat.cast_ofNat]
        field_simp [h5_pos.ne']; ring
  have hbot : pcaBottleneckFidelity (pcaCorrMatrix V lam) = (Real.sqrt 5)⁻¹ := by
    refine le_antisymm ?_ ?_
    · exact pcaBottleneckFidelity_le_iff.mpr fun σ ↦ (hmatch σ).1.le
    · simpa [(hmatch 1).1] using pcaMatchedMin_le_pcaBottleneckFidelity (pcaCorrMatrix V lam) 1
  have hsum : pcaSumOptimalFidelity (pcaCorrMatrix V lam) = 3 / (2 * Real.sqrt 5) := by
    refine le_antisymm ?_ ?_
    · rw [pcaSumOptimalFidelity_def, Nat.cast_ofNat, div_le_iff₀ (by norm_num : (0 : ℝ) < 2)]
      refine Finset.sup'_le _ _ fun σ _ ↦ ?_
      have hm := (hmatch σ).2
      rw [pcaMatchedMean_def, Nat.cast_ofNat] at hm
      have h2 := congrArg (· * (2 : ℝ)) hm
      norm_num at h2
      linarith
    · simpa [(hmatch 1).2] using pcaMatchedMean_le_pcaSumOptimalFidelity (pcaCorrMatrix V lam) 1
  refine ⟨hV, hlam, hdecomp, hbot, hsum, ?_⟩
  rw [hsum, covSqrt_coralWitnessCorr]
  simp only [Matrix.of_apply, ↓reduceIte]
  have h10_pos : 0 < Real.sqrt 10 := by positivity
  have hsq_lt : (3 / (2 * Real.sqrt 5)) ^ 2 < (3 / Real.sqrt 10) ^ 2 := by
    have hsq5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
    have hsq10 : Real.sqrt 10 ^ 2 = 10 := Real.sq_sqrt (by norm_num)
    rw [div_pow, mul_pow, hsq5, div_pow, hsq10]
    norm_num
  nlinarith [div_pos (by norm_num : (0 : ℝ) < 3) (mul_pos two_pos h5_pos),
    div_pos (by norm_num : (0 : ℝ) < 3) h10_pos]

/-- Explicit `5 × 5` positive-definite correlation matrix witnessing that sum-optimal PCA fidelity
`\bar{\rho}_{\mathrm{PCA}}` can strictly exceed the exact-decorrelation threshold `\rho_\star(R)`
(`sn-article.tex:935, 1105`). -/
noncomputable def pcaSumVsRhoStarCorr : Matrix (Fin 5) (Fin 5) ℝ :=
  Matrix.of fun i j ↦
    match i, j with
    | 0, 0 => 1 | 0, 1 => 24 / 25 | 0, 2 => 1 / 20 | 0, 3 => 1 / 20 | 0, 4 => 0
    | 1, 0 => 24 / 25 | 1, 1 => 1 | 1, 2 => 1 / 20 | 1, 3 => -1 / 20 | 1, 4 => 0
    | 2, 0 => 1 / 20 | 2, 1 => 1 / 20 | 2, 2 => 1 | 2, 3 => 0 | 2, 4 => 0
    | 3, 0 => 1 / 20 | 3, 1 => -1 / 20 | 3, 2 => 0 | 3, 3 => 1 | 3, 4 => 0
    | 4, 0 => 0 | 4, 1 => 0 | 4, 2 => 0 | 4, 3 => 0 | 4, 4 => 1

/-- Definitional equation for `pcaSumVsRhoStarCorr`. -/
theorem pcaSumVsRhoStarCorr_def :
    pcaSumVsRhoStarCorr = Matrix.of fun (i j : Fin 5) ↦
      match i, j with
      | 0, 0 => 1 | 0, 1 => 24 / 25 | 0, 2 => 1 / 20 | 0, 3 => 1 / 20 | 0, 4 => 0
      | 1, 0 => 24 / 25 | 1, 1 => 1 | 1, 2 => 1 / 20 | 1, 3 => -1 / 20 | 1, 4 => 0
      | 2, 0 => 1 / 20 | 2, 1 => 1 / 20 | 2, 2 => 1 | 2, 3 => 0 | 2, 4 => 0
      | 3, 0 => 1 / 20 | 3, 1 => -1 / 20 | 3, 2 => 0 | 3, 3 => 1 | 3, 4 => 0
      | 4, 0 => 0 | 4, 1 => 0 | 4, 2 => 0 | 4, 3 => 0 | 4, 4 => 1 := by
  rw [pcaSumVsRhoStarCorr]
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

@[simp, grind =]
theorem pcaSumVsRhoStarCorr_apply (i j : Fin 5) :
    pcaSumVsRhoStarCorr i j =
      match i, j with
      | 0, 0 => 1 | 0, 1 => 24 / 25 | 0, 2 => 1 / 20 | 0, 3 => 1 / 20 | 0, 4 => 0
      | 1, 0 => 24 / 25 | 1, 1 => 1 | 1, 2 => 1 / 20 | 1, 3 => -1 / 20 | 1, 4 => 0
      | 2, 0 => 1 / 20 | 2, 1 => 1 / 20 | 2, 2 => 1 | 2, 3 => 0 | 2, 4 => 0
      | 3, 0 => 1 / 20 | 3, 1 => -1 / 20 | 3, 2 => 0 | 3, 3 => 1 | 3, 4 => 0
      | 4, 0 => 0 | 4, 1 => 0 | 4, 2 => 0 | 4, 3 => 0 | 4, 4 => 1 := by
  rw [pcaSumVsRhoStarCorr_def, Matrix.of_apply]

/-- `pcaSumVsRhoStarCorr` is standardized (`Matrix.IsStandardized`). -/
theorem pcaSumVsRhoStarCorr_isStandardized : pcaSumVsRhoStarCorr.IsStandardized := by
  intro i
  fin_cases i <;> simp

/-- `pcaSumVsRhoStarCorr` is positive definite, witnessed by an explicit sum-of-squares
decomposition of its quadratic form. -/
theorem pcaSumVsRhoStarCorr_posDef : pcaSumVsRhoStarCorr.PosDef := by
  have hsym : pcaSumVsRhoStarCorr.IsHermitian := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  refine PosDef.of_dotProduct_mulVec_pos hsym fun x hx ↦ ?_
  let s : ℝ := x 0 + x 1
  let d : ℝ := x 0 - x 1
  have hquad : star x ⬝ᵥ (pcaSumVsRhoStarCorr *ᵥ x) =
      (x 2 + s / 20) ^ 2 + (391 / 400 : ℝ) * s ^ 2 +
        (1 / 50 : ℝ) * (d + (5 / 2 : ℝ) * x 3) ^ 2 + (7 / 8 : ℝ) * x 3 ^ 2 + x 4 ^ 2 := by
    simp only [star_trivial, dotProduct, mulVec, Fin.sum_univ_five, pcaSumVsRhoStarCorr_apply,
      s, d]
    ring
  rw [hquad]
  have hnn1 : 0 ≤ (x 2 + s / 20) ^ 2 := sq_nonneg _
  have hnn2 : 0 ≤ (391 / 400 : ℝ) * s ^ 2 := by positivity
  have hnn3 : 0 ≤ (1 / 50 : ℝ) * (d + (5 / 2 : ℝ) * x 3) ^ 2 := by positivity
  have hnn4 : 0 ≤ (7 / 8 : ℝ) * x 3 ^ 2 := by positivity
  have hnn5 : 0 ≤ x 4 ^ 2 := sq_nonneg _
  refine lt_of_le_of_ne (by linarith) fun h0 ↦ hx ?_
  have hz1 : (x 2 + s / 20) ^ 2 = 0 := by linarith
  have hz2 : (391 / 400 : ℝ) * s ^ 2 = 0 := by linarith
  have hz3 : (1 / 50 : ℝ) * (d + (5 / 2 : ℝ) * x 3) ^ 2 = 0 := by linarith
  have hz4 : (7 / 8 : ℝ) * x 3 ^ 2 = 0 := by linarith
  have hz5 : x 4 ^ 2 = 0 := by linarith
  have hx4 : x 4 = 0 := sq_eq_zero_iff.mp hz5
  have hx3 : x 3 = 0 := sq_eq_zero_iff.mp (by linarith)
  have hd : d = 0 := by
    have hd1 : d + (5 / 2 : ℝ) * x 3 = 0 := sq_eq_zero_iff.mp (by linarith)
    linarith
  have hs : s = 0 := sq_eq_zero_iff.mp (by linarith)
  have hx2 : x 2 = 0 := by
    have h2s : x 2 + s / 20 = 0 := sq_eq_zero_iff.mp hz1
    linarith
  have hx0 : x 0 = 0 := by dsimp [s, d] at hs hd; linarith
  have hx1 : x 1 = 0 := by dsimp [s, d] at hs hd; linarith
  ext i
  fin_cases i <;> simp [hx0, hx1, hx2, hx3, hx4]

private theorem rhoStar_pcaSumVsRhoStarCorr_le_four_fifths :
    rhoStar pcaSumVsRhoStarCorr ≤ 4 / 5 := by
  rw [rhoStar_le_iff]
  intro Q hQ
  have hQtQ : Qᵀ * Q = 1 := (mem_orthogonalGroup_iff' (Fin 5) ℝ).mp hQ
  let A : Matrix (Fin 5) (Fin 5) ℝ := covSqrt pcaSumVsRhoStarCorr
  have hAsym : A.IsSymm := isSymm_covSqrt pcaSumVsRhoStarCorr
  have hAsq : A * A = pcaSumVsRhoStarCorr :=
    pcaSumVsRhoStarCorr_posDef.posSemidef.covSqrt_mul_self
  let uPlus : EuclideanSpace ℝ (Fin 5) := WithLp.toLp 2 fun i : Fin 5 ↦ (A 0 i + A 1 i) / 2
  let uMinus : EuclideanSpace ℝ (Fin 5) := WithLp.toLp 2 fun i : Fin 5 ↦ (A 0 i - A 1 i) / 2
  let vPlus : EuclideanSpace ℝ (Fin 5) := WithLp.toLp 2 fun i : Fin 5 ↦ Q i 0 + Q i 1
  let vMinus : EuclideanSpace ℝ (Fin 5) := WithLp.toLp 2 fun i : Fin 5 ↦ Q i 0 - Q i 1
  have hpol : (A * Q) 0 0 + (A * Q) 1 1 = inner ℝ uPlus vPlus + inner ℝ uMinus vMinus := by
    simp only [uPlus, uMinus, vPlus, vMinus, PiLp.inner_apply, RCLike.inner_apply, conj_trivial,
      Matrix.mul_apply, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    ring
  have hAA (a b : Fin 5) : ∑ i : Fin 5, A a i * A b i = pcaSumVsRhoStarCorr a b := by
    have h := congrArg (fun M : Matrix (Fin 5) (Fin 5) ℝ ↦ M a b) hAsq
    rw [Matrix.mul_apply] at h
    simpa [hAsym.apply b] using h
  have huPlus_sq : ‖uPlus‖ ^ 2 = 49 / 50 := by
    rw [EuclideanSpace.real_norm_sq_eq]
    have hsum : ∑ i : Fin 5, ((A 0 i + A 1 i) / 2) ^ 2 =
        (∑ i : Fin 5, A 0 i * A 0 i + 2 * ∑ i : Fin 5, A 0 i * A 1 i +
          ∑ i : Fin 5, A 1 i * A 1 i) / 4 := by
      simp only [Finset.mul_sum, Finset.sum_div, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      ring
    simp only [uPlus]
    rw [hsum, hAA 0 0, hAA 0 1, hAA 1 1]
    norm_num
  have huMinus_sq : ‖uMinus‖ ^ 2 = 1 / 50 := by
    rw [EuclideanSpace.real_norm_sq_eq]
    have hsum : ∑ i : Fin 5, ((A 0 i - A 1 i) / 2) ^ 2 =
        (∑ i : Fin 5, A 0 i * A 0 i - 2 * ∑ i : Fin 5, A 0 i * A 1 i +
          ∑ i : Fin 5, A 1 i * A 1 i) / 4 := by
      simp only [Finset.mul_sum, Finset.sum_div, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      ring
    simp only [uMinus]
    rw [hsum, hAA 0 0, hAA 0 1, hAA 1 1]
    norm_num
  have hQQ (a b : Fin 5) : ∑ i : Fin 5, Q i a * Q i b = (1 : Matrix (Fin 5) (Fin 5) ℝ) a b := by
    have h := congrArg (fun M : Matrix (Fin 5) (Fin 5) ℝ ↦ M a b) hQtQ
    simpa [Matrix.mul_apply, transpose_apply] using h
  have hvPlus_sq : ‖vPlus‖ ^ 2 = 2 := by
    rw [EuclideanSpace.real_norm_sq_eq]
    have hsum : ∑ i : Fin 5, (Q i 0 + Q i 1) ^ 2 =
        ∑ i : Fin 5, Q i 0 * Q i 0 + 2 * ∑ i : Fin 5, Q i 0 * Q i 1 +
          ∑ i : Fin 5, Q i 1 * Q i 1 := by
      simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      ring
    simp only [vPlus]
    rw [hsum, hQQ 0 0, hQQ 0 1, hQQ 1 1]
    norm_num
  have hvMinus_sq : ‖vMinus‖ ^ 2 = 2 := by
    rw [EuclideanSpace.real_norm_sq_eq]
    have hsum : ∑ i : Fin 5, (Q i 0 - Q i 1) ^ 2 =
        ∑ i : Fin 5, Q i 0 * Q i 0 - 2 * ∑ i : Fin 5, Q i 0 * Q i 1 +
          ∑ i : Fin 5, Q i 1 * Q i 1 := by
      simp only [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      ring
    simp only [vMinus]
    rw [hsum, hQQ 0 0, hQQ 0 1, hQQ 1 1]
    norm_num
  have hcs1 : inner ℝ uPlus vPlus ≤ ‖uPlus‖ * ‖vPlus‖ :=
    (le_abs_self _).trans (abs_real_inner_le_norm uPlus vPlus)
  have hcs2 : inner ℝ uMinus vMinus ≤ ‖uMinus‖ * ‖vMinus‖ :=
    (le_abs_self _).trans (abs_real_inner_le_norm uMinus vMinus)
  have hp1_sq : (‖uPlus‖ * ‖vPlus‖) ^ 2 = (7 / 5 : ℝ) ^ 2 := by
    rw [mul_pow, huPlus_sq, hvPlus_sq]; norm_num
  have hp2_sq : (‖uMinus‖ * ‖vMinus‖) ^ 2 = (1 / 5 : ℝ) ^ 2 := by
    rw [mul_pow, huMinus_sq, hvMinus_sq]; norm_num
  have hp1 : ‖uPlus‖ * ‖vPlus‖ = 7 / 5 := by
    nlinarith [mul_nonneg (norm_nonneg uPlus) (norm_nonneg vPlus)]
  have hp2 : ‖uMinus‖ * ‖vMinus‖ = 1 / 5 := by
    nlinarith [mul_nonneg (norm_nonneg uMinus) (norm_nonneg vMinus)]
  have h0 : orthMinFidelity pcaSumVsRhoStarCorr Q ≤ (A * Q) 0 0 := by
    rw [orthMinFidelity_eq_inf'_mul_apply]
    exact Finset.inf'_le (fun j : Fin 5 ↦ (A * Q) j j) (Finset.mem_univ 0)
  have h1 : orthMinFidelity pcaSumVsRhoStarCorr Q ≤ (A * Q) 1 1 := by
    rw [orthMinFidelity_eq_inf'_mul_apply]
    exact Finset.inf'_le (fun j : Fin 5 ↦ (A * Q) j j) (Finset.mem_univ 1)
  linarith

private lemma pcaSum_eig_eqs (U : Matrix (Fin 5) (Fin 5) ℝ) (lam : Fin 5 → ℝ)
    (hU : U ∈ orthogonalGroup (Fin 5) ℝ)
    (hdecomp : pcaSumVsRhoStarCorr = U * Matrix.diagonal lam * Uᵀ) :
    (∀ k : Fin 5, (lam k - 49 / 25) * (U 0 k + U 1 k) = (1 / 10) * U 2 k) ∧
    (∀ k : Fin 5, (lam k - 1 / 25) * (U 0 k - U 1 k) = (1 / 10) * U 3 k) ∧
    (∀ k : Fin 5, (lam k - 1) * U 2 k = (1 / 20) * (U 0 k + U 1 k)) ∧
    (∀ k : Fin 5, (lam k - 1) * U 3 k = (1 / 20) * (U 0 k - U 1 k)) ∧
    (∀ k : Fin 5, (lam k - 1) * U 4 k = 0) ∧
    (∀ k : Fin 5,
      (U 0 k + U 1 k) ^ 2 / 2 + (U 0 k - U 1 k) ^ 2 / 2 + U 2 k ^ 2 + U 3 k ^ 2 + U 4 k ^ 2 =
        1) := by
  have hUtU : Uᵀ * U = 1 := (mem_orthogonalGroup_iff' (Fin 5) ℝ).mp hU
  have hMU : pcaSumVsRhoStarCorr * U = U * Matrix.diagonal lam := by
    calc pcaSumVsRhoStarCorr * U
      _ = U * Matrix.diagonal lam * (Uᵀ * U) := by
        rw [hdecomp, Matrix.mul_assoc, Matrix.mul_assoc]
      _ = U * Matrix.diagonal lam := by rw [hUtU, Matrix.mul_one]
  have heigvec (k i : Fin 5) : (pcaSumVsRhoStarCorr *ᵥ U.col k) i = lam k * U i k := by
    have h := congrArg (fun A : Matrix (Fin 5) (Fin 5) ℝ ↦ A i k) hMU
    rw [← col_apply (pcaSumVsRhoStarCorr * U) k i, col_mul_eq_mulVec_col, Matrix.mul_diagonal] at h
    linarith
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro k
    have h0 := heigvec k 0
    have h1 := heigvec k 1
    simp only [mulVec, dotProduct, Fin.sum_univ_five, col_apply, pcaSumVsRhoStarCorr_apply] at h0 h1
    linarith
  · intro k
    have h0 := heigvec k 0
    have h1 := heigvec k 1
    simp only [mulVec, dotProduct, Fin.sum_univ_five, col_apply, pcaSumVsRhoStarCorr_apply] at h0 h1
    linarith
  · intro k
    have h2 := heigvec k 2
    simp only [mulVec, dotProduct, Fin.sum_univ_five, col_apply, pcaSumVsRhoStarCorr_apply] at h2
    linarith
  · intro k
    have h3 := heigvec k 3
    simp only [mulVec, dotProduct, Fin.sum_univ_five, col_apply, pcaSumVsRhoStarCorr_apply] at h3
    linarith
  · intro k
    have h4 := heigvec k 4
    simp only [mulVec, dotProduct, Fin.sum_univ_five, col_apply, pcaSumVsRhoStarCorr_apply] at h4
    linarith
  · intro k
    have h := congrArg (fun A : Matrix (Fin 5) (Fin 5) ℝ ↦ A k k) hUtU
    simp only [Matrix.mul_apply, transpose_apply, Fin.sum_univ_five, one_apply_eq] at h
    linarith

private lemma pcaSum_q_even {U : Matrix (Fin 5) (Fin 5) ℝ} {lam : Fin 5 → ℝ} {k : Fin 5}
    (heq0 : (lam k - 49 / 25) * (U 0 k + U 1 k) = (1 / 10) * U 2 k)
    (heq2 : (lam k - 1) * U 2 k = (1 / 20) * (U 0 k + U 1 k))
    (hne : U 0 k + U 1 k ≠ 0 ∨ U 2 k ≠ 0) :
    (lam k - 37 / 25) ^ 2 = 1177 / 5000 := by
  have hs1 : ((lam k - 49 / 25) * (lam k - 1) - 1 / 200) * (U 0 k + U 1 k) = 0 := by
    have := congrArg ((lam k - 1) * ·) heq0
    linarith [heq2]
  have hu2 : ((lam k - 49 / 25) * (lam k - 1) - 1 / 200) * U 2 k = 0 := by
    have := congrArg ((lam k - 49 / 25) * ·) heq2
    linarith [heq0]
  have hfac : (lam k - 49 / 25) * (lam k - 1) - 1 / 200 = 0 := by
    rcases hne with h | h
    · exact (mul_eq_zero.mp hs1).resolve_right h
    · exact (mul_eq_zero.mp hu2).resolve_right h
  linarith

private lemma pcaSum_q_odd {U : Matrix (Fin 5) (Fin 5) ℝ} {lam : Fin 5 → ℝ} {k : Fin 5}
    (heq1 : (lam k - 1 / 25) * (U 0 k - U 1 k) = (1 / 10) * U 3 k)
    (heq3 : (lam k - 1) * U 3 k = (1 / 20) * (U 0 k - U 1 k))
    (hne : U 0 k - U 1 k ≠ 0 ∨ U 3 k ≠ 0) :
    (lam k - 13 / 25) ^ 2 = 1177 / 5000 := by
  have hd1 : ((lam k - 1 / 25) * (lam k - 1) - 1 / 200) * (U 0 k - U 1 k) = 0 := by
    have := congrArg ((lam k - 1) * ·) heq1
    linarith [heq3]
  have hu3 : ((lam k - 1 / 25) * (lam k - 1) - 1 / 200) * U 3 k = 0 := by
    have := congrArg ((lam k - 1 / 25) * ·) heq3
    linarith [heq1]
  have hfac : (lam k - 1 / 25) * (lam k - 1) - 1 / 200 = 0 := by
    rcases hne with h | h
    · exact (mul_eq_zero.mp hd1).resolve_right h
    · exact (mul_eq_zero.mp hu3).resolve_right h
  linarith

private lemma pcaSum_quad_tools (U : Matrix (Fin 5) (Fin 5) ℝ) (lam : Fin 5 → ℝ)
    (hU : U ∈ orthogonalGroup (Fin 5) ℝ)
    (hdecomp : pcaSumVsRhoStarCorr = U * Matrix.diagonal lam * Uᵀ) :
    (∀ x : Fin 5 → ℝ, ∑ k : Fin 5, (Uᵀ *ᵥ x) k ^ 2 = x ⬝ᵥ x) ∧
    (∀ x : Fin 5 → ℝ, ∑ k : Fin 5, lam k * (Uᵀ *ᵥ x) k ^ 2 =
      x ⬝ᵥ (pcaSumVsRhoStarCorr *ᵥ x)) ∧
    (∀ x : Fin 5 → ℝ, ∑ k : Fin 5, (lam k - 1) ^ 2 * (Uᵀ *ᵥ x) k ^ 2 =
      (pcaSumVsRhoStarCorr *ᵥ x - x) ⬝ᵥ (pcaSumVsRhoStarCorr *ᵥ x - x)) := by
  have hUU : U * Uᵀ = 1 := (mem_orthogonalGroup_iff (Fin 5) ℝ).mp hU
  have hUtU : Uᵀ * U = 1 := (mem_orthogonalGroup_iff' (Fin 5) ℝ).mp hU
  have hsym : pcaSumVsRhoStarCorrᵀ = pcaSumVsRhoStarCorr := pcaSumVsRhoStarCorr_posDef.1.isSymm
  have hnorm (x : Fin 5 → ℝ) : ∑ k : Fin 5, (Uᵀ *ᵥ x) k ^ 2 = x ⬝ᵥ x := by
    have h1 : x ⬝ᵥ (U *ᵥ (Uᵀ *ᵥ x)) = x ⬝ᵥ x := by rw [mulVec_mulVec, hUU, one_mulVec]
    have h2 : x ⬝ᵥ (U *ᵥ (Uᵀ *ᵥ x)) = (Uᵀ *ᵥ x) ⬝ᵥ (Uᵀ *ᵥ x) := by
      rw [dotProduct_mulVec, ← mulVec_transpose]
    rw [h2] at h1
    simpa only [dotProduct, sq] using h1
  have hquad (x : Fin 5 → ℝ) :
      ∑ k : Fin 5, lam k * (Uᵀ *ᵥ x) k ^ 2 = x ⬝ᵥ (pcaSumVsRhoStarCorr *ᵥ x) := by
    calc ∑ k : Fin 5, lam k * (Uᵀ *ᵥ x) k ^ 2
      _ = (Uᵀ *ᵥ x) ⬝ᵥ (Matrix.diagonal lam *ᵥ (Uᵀ *ᵥ x)) := by
        simp only [dotProduct, mulVec_diagonal]
        refine Finset.sum_congr rfl fun k _ ↦ by ring
      _ = x ⬝ᵥ (U *ᵥ (Matrix.diagonal lam *ᵥ (Uᵀ *ᵥ x))) := by
        rw [mulVec_transpose, ← dotProduct_mulVec]
      _ = x ⬝ᵥ (pcaSumVsRhoStarCorr *ᵥ x) := by
        rw [hdecomp, mulVec_mulVec, mulVec_mulVec]
  refine ⟨hnorm, hquad, fun x ↦ ?_⟩
  have hMU : Uᵀ * pcaSumVsRhoStarCorr = Matrix.diagonal lam * Uᵀ := by
    calc Uᵀ * pcaSumVsRhoStarCorr
      _ = (Uᵀ * U) * (Matrix.diagonal lam * Uᵀ) := by
        rw [hdecomp, Matrix.mul_assoc, Matrix.mul_assoc]
      _ = Matrix.diagonal lam * Uᵀ := by rw [hUtU, Matrix.one_mul]
  have hsub (k : Fin 5) :
      (Uᵀ *ᵥ (pcaSumVsRhoStarCorr *ᵥ x - x)) k = (lam k - 1) * (Uᵀ *ᵥ x) k := by
    rw [mulVec_sub, Pi.sub_apply, mulVec_mulVec, hMU, ← mulVec_mulVec, mulVec_diagonal]
    ring
  rw [← hnorm (pcaSumVsRhoStarCorr *ᵥ x - x)]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [hsub k]
  ring

private lemma pcaSum_exists_eigs (U : Matrix (Fin 5) (Fin 5) ℝ) (lam : Fin 5 → ℝ)
    (hU : U ∈ orthogonalGroup (Fin 5) ℝ)
    (hdecomp : pcaSumVsRhoStarCorr = U * Matrix.diagonal lam * Uᵀ) :
    (∃ k1 : Fin 5, (3 / 2 : ℝ) < lam k1) ∧
    (∃ k2 : Fin 5, U 2 k2 ≠ 0 ∧ 99 / 100 < lam k2 ∧ lam k2 < 1) ∧
    (∃ k3 : Fin 5, U 3 k3 ≠ 0 ∧ 1 < lam k3 ∧ lam k3 < 101 / 100) ∧
    (∃ k4 : Fin 5, U 4 k4 ≠ 0 ∧ lam k4 = 1) ∧
    (∃ k5 : Fin 5, U 0 k5 - U 1 k5 ≠ 0 ∧ lam k5 ≤ 1 / 25) := by
  obtain ⟨heq0, heq1, heq2, heq3, heq4, _⟩ := pcaSum_eig_eqs U lam hU hdecomp
  obtain ⟨hnorm, hquad, hdiff1⟩ := pcaSum_quad_tools U lam hU hdecomp
  have hq_even (k : Fin 5) (hne : U 0 k + U 1 k ≠ 0 ∨ U 2 k ≠ 0) :
      (lam k - 37 / 25) ^ 2 = 1177 / 5000 := pcaSum_q_even (heq0 k) (heq2 k) hne
  have hq_odd (k : Fin 5) (hne : U 0 k - U 1 k ≠ 0 ∨ U 3 k ≠ 0) :
      (lam k - 13 / 25) ^ 2 = 1177 / 5000 := pcaSum_q_odd (heq1 k) (heq3 k) hne
  have hk1_ex : ∃ k1 : Fin 5, (3 / 2 : ℝ) < lam k1 := by
    by_contra hno
    push Not at hno
    let x1 : Fin 5 → ℝ := ![1, 1, 0, 0, 0]
    have hn : ∑ k : Fin 5, (Uᵀ *ᵥ x1) k ^ 2 = 2 := by
      rw [hnorm]; simp [x1, dotProduct, Fin.sum_univ_five]; norm_num
    have hq : ∑ k : Fin 5, lam k * (Uᵀ *ᵥ x1) k ^ 2 = 98 / 25 := by
      rw [hquad]; simp [x1, dotProduct, mulVec, Fin.sum_univ_five]; norm_num
    have hle : ∑ k : Fin 5, lam k * (Uᵀ *ᵥ x1) k ^ 2 ≤
        ∑ k : Fin 5, (3 / 2 : ℝ) * (Uᵀ *ᵥ x1) k ^ 2 :=
      Finset.sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_right (hno k) (sq_nonneg _)
    rw [← Finset.mul_sum, hn, hq] at hle
    norm_num at hle
  have hk2_ex : ∃ k2 : Fin 5, U 2 k2 ≠ 0 ∧ 99 / 100 < lam k2 ∧ lam k2 < 1 := by
    have hlt1 : ∃ k2 : Fin 5, U 2 k2 ≠ 0 ∧ lam k2 < 1 := by
      by_contra hno
      push Not at hno
      let x2 : Fin 5 → ℝ := ![0, 0, 1, 0, 0]
      have hc2 : ∀ k, (Uᵀ *ᵥ x2) k = U 2 k := fun k ↦ by
        simp [mulVec, dotProduct, transpose_apply, x2, Fin.sum_univ_five]
      have hn : ∑ k : Fin 5, U 2 k ^ 2 = 1 := by
        simpa only [hc2] using (hnorm x2).trans (by simp [x2, dotProduct, Fin.sum_univ_five])
      have hd : ∑ k : Fin 5, (lam k - 1) ^ 2 * U 2 k ^ 2 = 1 / 200 := by
        have h := hdiff1 x2
        simp only [hc2] at h
        rw [h]
        simp [x2, dotProduct, mulVec, Fin.sum_univ_five]
        norm_num
      have hle : ∑ k : Fin 5, (144 / 625 : ℝ) * U 2 k ^ 2 ≤
          ∑ k : Fin 5, (lam k - 1) ^ 2 * U 2 k ^ 2 := by
        refine Finset.sum_le_sum fun k _ ↦ ?_
        by_cases hu : U 2 k = 0
        · simp [hu]
        · have hge1 : 1 ≤ lam k := hno k hu
          have hq := hq_even k (Or.inr hu)
          have hgt : 37 / 25 < lam k := by by_contra hle37; nlinarith
          have hgt49 : 49 / 25 < lam k := by nlinarith
          have hsq : (144 / 625 : ℝ) ≤ (lam k - 1) ^ 2 := by nlinarith
          exact mul_le_mul_of_nonneg_right hsq (sq_nonneg _)
      rw [← Finset.mul_sum, hn, hd] at hle
      norm_num at hle
    obtain ⟨k2, hk2_u, hk2_lt⟩ := hlt1
    have hq := hq_even k2 (Or.inr hk2_u)
    refine ⟨k2, hk2_u, ?_, hk2_lt⟩
    by_contra hle
    have : lam k2 ≤ 99 / 100 := not_lt.mp hle
    nlinarith
  have hk3_ex : ∃ k3 : Fin 5, U 3 k3 ≠ 0 ∧ 1 < lam k3 ∧ lam k3 < 101 / 100 := by
    have hgt1 : ∃ k3 : Fin 5, U 3 k3 ≠ 0 ∧ 1 < lam k3 := by
      by_contra hno
      push Not at hno
      let x3 : Fin 5 → ℝ := ![0, 0, 0, 1, 0]
      have hc3 : ∀ k, (Uᵀ *ᵥ x3) k = U 3 k := fun k ↦ by
        simp [mulVec, dotProduct, transpose_apply, x3, Fin.sum_univ_five]
      have hn : ∑ k : Fin 5, U 3 k ^ 2 = 1 := by
        simpa only [hc3] using (hnorm x3).trans (by simp [x3, dotProduct, Fin.sum_univ_five])
      have hq : ∑ k : Fin 5, lam k * U 3 k ^ 2 = 1 := by
        simpa only [hc3] using (hquad x3).trans (by
          simp [x3, dotProduct, mulVec, Fin.sum_univ_five])
      have hstrict : ∀ k : Fin 5, U 3 k ≠ 0 → lam k < 1 := by
        intro k hk
        have hle1 : lam k ≤ 1 := hno k hk
        have hne1 : lam k ≠ 1 := by
          intro heq1
          have hq' := hq_odd k (Or.inr hk)
          rw [heq1] at hq'
          norm_num at hq'
        exact lt_of_le_of_ne hle1 hne1
      have hex_ne : ∃ k : Fin 5, U 3 k ≠ 0 := by
        by_contra hall0
        push Not at hall0
        simp [hall0] at hn
      obtain ⟨k0, hk0⟩ := hex_ne
      have hlt_sum : ∑ k : Fin 5, lam k * U 3 k ^ 2 < ∑ k : Fin 5, U 3 k ^ 2 := by
        refine Finset.sum_lt_sum (fun k _ ↦ ?_) ⟨k0, Finset.mem_univ k0, ?_⟩
        · by_cases hu : U 3 k = 0
          · simp [hu]
          · exact mul_le_of_le_one_left (sq_nonneg _) (hstrict k hu).le
        · exact mul_lt_of_lt_one_left (sq_pos_of_ne_zero hk0) (hstrict k0 hk0)
      linarith
    obtain ⟨k3, hk3_u, hk3_gt⟩ := hgt1
    have hq := hq_odd k3 (Or.inr hk3_u)
    refine ⟨k3, hk3_u, hk3_gt, ?_⟩
    by_contra hle
    have : 101 / 100 ≤ lam k3 := not_lt.mp hle
    nlinarith
  have hk4_ex : ∃ k4 : Fin 5, U 4 k4 ≠ 0 ∧ lam k4 = 1 := by
    let x4 : Fin 5 → ℝ := ![0, 0, 0, 0, 1]
    have hc4 : ∀ k, (Uᵀ *ᵥ x4) k = U 4 k := fun k ↦ by
      simp [mulVec, dotProduct, transpose_apply, x4, Fin.sum_univ_five]
    have hn : ∑ k : Fin 5, U 4 k ^ 2 = 1 := by
      simpa only [hc4] using (hnorm x4).trans (by simp [x4, dotProduct, Fin.sum_univ_five])
    have hex_ne : ∃ k : Fin 5, U 4 k ≠ 0 := by
      by_contra hall0
      push Not at hall0
      simp [hall0] at hn
    obtain ⟨k4, hk4_u⟩ := hex_ne
    exact ⟨k4, hk4_u, sub_eq_zero.mp ((mul_eq_zero.mp (heq4 k4)).resolve_right hk4_u)⟩
  have hk5_ex : ∃ k5 : Fin 5, U 0 k5 - U 1 k5 ≠ 0 ∧ lam k5 ≤ 1 / 25 := by
    by_contra hno
    push Not at hno
    let x5 : Fin 5 → ℝ := ![1, -1, 0, 0, 0]
    have hc5 : ∀ k, (Uᵀ *ᵥ x5) k = U 0 k - U 1 k := fun k ↦ by
      simp [mulVec, dotProduct, transpose_apply, x5, Fin.sum_univ_five]; ring
    have hn : ∑ k : Fin 5, (U 0 k - U 1 k) ^ 2 = 2 := by
      simpa only [hc5] using (hnorm x5).trans (by
        simp [x5, dotProduct, Fin.sum_univ_five]; norm_num)
    have hq : ∑ k : Fin 5, lam k * (U 0 k - U 1 k) ^ 2 = 2 / 25 := by
      simpa only [hc5] using (hquad x5).trans (by
        simp [x5, dotProduct, mulVec, Fin.sum_univ_five]; norm_num)
    have hex_ne : ∃ k : Fin 5, U 0 k - U 1 k ≠ 0 := by
      by_contra hall0
      push Not at hall0
      simp [hall0] at hn
    obtain ⟨k0, hk0⟩ := hex_ne
    have hgt_sum :
        ∑ k : Fin 5, (1 / 25 : ℝ) * (U 0 k - U 1 k) ^ 2 <
          ∑ k : Fin 5, lam k * (U 0 k - U 1 k) ^ 2 := by
      refine Finset.sum_lt_sum (fun k _ ↦ ?_) ⟨k0, Finset.mem_univ k0, ?_⟩
      · by_cases hd : U 0 k - U 1 k = 0
        · simp [hd]
        · exact mul_le_mul_of_nonneg_right (hno k hd).le (sq_nonneg _)
      · exact mul_lt_mul_of_pos_right (hno k0 hk0) (sq_pos_of_ne_zero hk0)
    rw [← Finset.mul_sum, hn, hq] at hgt_sum
    norm_num at hgt_sum
  exact ⟨hk1_ex, hk2_ex, hk3_ex, hk4_ex, hk5_ex⟩

private lemma pcaSum_C0_gt {U : Matrix (Fin 5) (Fin 5) ℝ} {lam : Fin 5 → ℝ}
    (hU : U ∈ orthogonalGroup (Fin 5) ℝ) (hlam_pos : ∀ k, 0 < lam k)
    (hdecomp : pcaSumVsRhoStarCorr = U * Matrix.diagonal lam * Uᵀ)
    {k1 : Fin 5} (hk1 : (3 / 2 : ℝ) < lam k1) :
    (49 / 50 : ℝ) < |pcaCorrMatrix U lam 0 k1| := by
  obtain ⟨heq0, heq1, heq2, heq3, heq4, hcol_norm⟩ := pcaSum_eig_eqs U lam hU hdecomp
  have hu4 : U 4 k1 = 0 := (mul_eq_zero.mp (heq4 k1)).resolve_left (by linarith)
  have hd3 : U 0 k1 - U 1 k1 = 0 ∧ U 3 k1 = 0 := by
    by_contra hne
    rw [not_and_or] at hne
    have hq := pcaSum_q_odd (heq1 k1) (heq3 k1) hne
    have hsub : 98 / 100 ≤ lam k1 - 13 / 25 := by linarith
    have hsq : (98 / 100 : ℝ) ^ 2 ≤ (lam k1 - 13 / 25) ^ 2 := sq_le_sq' (by linarith) hsub
    linarith
  have hnorm1 := hcol_norm k1
  rw [hd3.1, hd3.2, hu4] at hnorm1
  have hne_s : U 0 k1 + U 1 k1 ≠ 0 ∨ U 2 k1 ≠ 0 := by
    by_contra h0
    rw [not_or, not_not, not_not] at h0
    rw [h0.1, h0.2] at hnorm1
    norm_num at hnorm1
  have hq1 := pcaSum_q_even (heq0 k1) (heq2 k1) hne_s
  have hlam_gt : 49 / 25 < lam k1 := by
    by_contra hle
    have hle49 : lam k1 ≤ 49 / 25 := not_lt.mp hle
    have hle_diff : (lam k1 - 37 / 25) ^ 2 ≤ (49 / 25 - 37 / 25 : ℝ) ^ 2 := by
      refine sq_le_sq' ?_ ?_ <;> linarith
    linarith
  have hu0_eq : U 0 k1 = (U 0 k1 + U 1 k1) / 2 := by linarith [hd3.1]
  have hu2_sq : U 2 k1 ^ 2 ≤ (U 0 k1 + U 1 k1) ^ 2 / 360 := by
    have hmul : 20 * (lam k1 - 1) * U 2 k1 = U 0 k1 + U 1 k1 := by linarith [heq2 k1]
    have h19 : (19 : ℝ) ≤ 20 * (lam k1 - 1) := by linarith
    have h360 : (360 : ℝ) ≤ (20 * (lam k1 - 1)) ^ 2 := by
      have h361 : (19 : ℝ) ^ 2 ≤ (20 * (lam k1 - 1)) ^ 2 := sq_le_sq' (by linarith) h19
      linarith
    have hle_mul : 360 * U 2 k1 ^ 2 ≤ (20 * (lam k1 - 1)) ^ 2 * U 2 k1 ^ 2 :=
      mul_le_mul_of_nonneg_right h360 (sq_nonneg _)
    have hsq_eq : (20 * (lam k1 - 1)) ^ 2 * U 2 k1 ^ 2 = (U 0 k1 + U 1 k1) ^ 2 := by
      calc (20 * (lam k1 - 1)) ^ 2 * U 2 k1 ^ 2
        _ = (20 * (lam k1 - 1) * U 2 k1) ^ 2 := by ring
        _ = (U 0 k1 + U 1 k1) ^ 2 := by rw [hmul]
    linarith
  have hu0_sq : (90 / 181 : ℝ) ≤ U 0 k1 ^ 2 := by
    have hs_sq : 360 / 181 ≤ (U 0 k1 + U 1 k1) ^ 2 := by linarith
    have hu0_sq_eq : U 0 k1 ^ 2 = (U 0 k1 + U 1 k1) ^ 2 / 4 := by
      conv_lhs => rw [hu0_eq]
      ring
    linarith
  have hC_sq : (49 / 50 : ℝ) ^ 2 < pcaCorrMatrix U lam 0 k1 ^ 2 := by
    rw [pcaCorrMatrix_apply, mul_pow, Real.sq_sqrt (hlam_pos k1).le]
    have hmul_lt : (90 / 181 : ℝ) * (49 / 25) ≤ U 0 k1 ^ 2 * lam k1 :=
      mul_le_mul hu0_sq hlam_gt.le (by norm_num) (sq_nonneg _)
    linarith
  have hsq_abs : (49 / 50 : ℝ) ^ 2 < |pcaCorrMatrix U lam 0 k1| ^ 2 := by rwa [sq_abs]
  nlinarith [abs_nonneg (pcaCorrMatrix U lam 0 k1)]

private lemma pcaSum_C1_gt {U : Matrix (Fin 5) (Fin 5) ℝ} {lam : Fin 5 → ℝ}
    (hU : U ∈ orthogonalGroup (Fin 5) ℝ) (hlam_pos : ∀ k, 0 < lam k)
    (hdecomp : pcaSumVsRhoStarCorr = U * Matrix.diagonal lam * Uᵀ)
    {k5 : Fin 5} (hk5_d : U 0 k5 - U 1 k5 ≠ 0) (hk5_le : lam k5 ≤ 1 / 25) :
    (3 / 25 : ℝ) < |pcaCorrMatrix U lam 1 k5| := by
  obtain ⟨heq0, heq1, heq2, heq3, heq4, hcol_norm⟩ := pcaSum_eig_eqs U lam hU hdecomp
  have hu4 : U 4 k5 = 0 := (mul_eq_zero.mp (heq4 k5)).resolve_left (by linarith)
  have hs2 : U 0 k5 + U 1 k5 = 0 ∧ U 2 k5 = 0 := by
    by_contra hne
    rw [not_and_or] at hne
    have hq := pcaSum_q_even (heq0 k5) (heq2 k5) hne
    have h1 : (36 / 25 : ℝ) ^ 2 ≤ (37 / 25 - lam k5) ^ 2 :=
      sq_le_sq' (by linarith [hlam_pos k5]) (by linarith)
    have hcomm : (lam k5 - 37 / 25) ^ 2 = (37 / 25 - lam k5) ^ 2 := by ring
    linarith
  have hlam_gt : 3 / 100 < lam k5 := by
    have hq5 := pcaSum_q_odd (heq1 k5) (heq3 k5) (Or.inl hk5_d)
    by_contra hle
    have hle3 : lam k5 ≤ 3 / 100 := not_lt.mp hle
    have h1 : (49 / 100 : ℝ) ^ 2 ≤ (13 / 25 - lam k5) ^ 2 :=
      sq_le_sq' (by linarith [hlam_pos k5]) (by linarith)
    have hcomm : (lam k5 - 13 / 25) ^ 2 = (13 / 25 - lam k5) ^ 2 := by ring
    linarith
  have hnorm5 := hcol_norm k5
  rw [hs2.1, hs2.2, hu4] at hnorm5
  have hu1_eq : U 1 k5 = -(U 0 k5 - U 1 k5) / 2 := by linarith [hs2.1]
  have hu3_sq : U 3 k5 ^ 2 ≤ (U 0 k5 - U 1 k5) ^ 2 / 360 := by
    have hmul : 20 * (1 - lam k5) * U 3 k5 = -(U 0 k5 - U 1 k5) := by linarith [heq3 k5]
    have h19 : (19 : ℝ) ≤ 20 * (1 - lam k5) := by linarith
    have h360 : (360 : ℝ) ≤ (20 * (1 - lam k5)) ^ 2 := by
      have h361 : (19 : ℝ) ^ 2 ≤ (20 * (1 - lam k5)) ^ 2 := sq_le_sq' (by linarith) h19
      linarith
    have hle_mul : 360 * U 3 k5 ^ 2 ≤ (20 * (1 - lam k5)) ^ 2 * U 3 k5 ^ 2 :=
      mul_le_mul_of_nonneg_right h360 (sq_nonneg _)
    have hsq_eq : (20 * (1 - lam k5)) ^ 2 * U 3 k5 ^ 2 = (U 0 k5 - U 1 k5) ^ 2 := by
      calc (20 * (1 - lam k5)) ^ 2 * U 3 k5 ^ 2
        _ = (20 * (1 - lam k5) * U 3 k5) ^ 2 := by ring
        _ = (-(U 0 k5 - U 1 k5)) ^ 2 := by rw [hmul]
        _ = (U 0 k5 - U 1 k5) ^ 2 := by ring
    linarith
  have hu1_sq : (90 / 181 : ℝ) ≤ U 1 k5 ^ 2 := by
    have hd_sq : 360 / 181 ≤ (U 0 k5 - U 1 k5) ^ 2 := by linarith
    have hu1_sq_eq : U 1 k5 ^ 2 = (U 0 k5 - U 1 k5) ^ 2 / 4 := by
      conv_lhs => rw [hu1_eq]
      ring
    linarith
  have hC_sq : (3 / 25 : ℝ) ^ 2 < pcaCorrMatrix U lam 1 k5 ^ 2 := by
    rw [pcaCorrMatrix_apply, mul_pow, Real.sq_sqrt (hlam_pos k5).le]
    have hmul_lt : (90 / 181 : ℝ) * (3 / 100) ≤ U 1 k5 ^ 2 * lam k5 :=
      mul_le_mul hu1_sq hlam_gt.le (by norm_num) (sq_nonneg _)
    linarith
  have hsq_abs : (3 / 25 : ℝ) ^ 2 < |pcaCorrMatrix U lam 1 k5| ^ 2 := by rwa [sq_abs]
  nlinarith [abs_nonneg (pcaCorrMatrix U lam 1 k5)]

private lemma pcaSum_C2_gt {U : Matrix (Fin 5) (Fin 5) ℝ} {lam : Fin 5 → ℝ}
    (hU : U ∈ orthogonalGroup (Fin 5) ℝ) (hlam_pos : ∀ k, 0 < lam k)
    (hdecomp : pcaSumVsRhoStarCorr = U * Matrix.diagonal lam * Uᵀ)
    {k2 : Fin 5} (hk2_lo : 99 / 100 < lam k2) (hk2_hi : lam k2 < 1) :
    (49 / 50 : ℝ) < |pcaCorrMatrix U lam 2 k2| := by
  obtain ⟨_, heq1, heq2, heq3, heq4, hcol_norm⟩ := pcaSum_eig_eqs U lam hU hdecomp
  have hd3 : U 0 k2 - U 1 k2 = 0 ∧ U 3 k2 = 0 := by
    by_contra hne
    rw [not_and_or] at hne
    have hq := pcaSum_q_odd (heq1 k2) (heq3 k2) hne
    have hle_diff : (lam k2 - 13 / 25) ^ 2 ≤ (48 / 100 : ℝ) ^ 2 :=
      sq_le_sq' (by linarith) (by linarith)
    linarith
  have hu4 : U 4 k2 = 0 := (mul_eq_zero.mp (heq4 k2)).resolve_left (by linarith)
  have hnorm2 := hcol_norm k2
  rw [hd3.1, hd3.2, hu4] at hnorm2
  have hs_sq : (U 0 k2 + U 1 k2) ^ 2 / 2 ≤ U 2 k2 ^ 2 / 50 := by
    have hmul : U 0 k2 + U 1 k2 = 20 * (lam k2 - 1) * U 2 k2 := by linarith [heq2 k2]
    have hbd : (20 * (lam k2 - 1)) ^ 2 ≤ (20 * (1 / 100 : ℝ)) ^ 2 := by
      refine sq_le_sq' ?_ ?_ <;> linarith
    have hsq : (U 0 k2 + U 1 k2) ^ 2 = (20 * (lam k2 - 1)) ^ 2 * U 2 k2 ^ 2 := by rw [hmul]; ring
    have hle_mul : (20 * (lam k2 - 1)) ^ 2 * U 2 k2 ^ 2 ≤
        (20 * (1 / 100 : ℝ)) ^ 2 * U 2 k2 ^ 2 := mul_le_mul_of_nonneg_right hbd (sq_nonneg _)
    linarith
  have hu2_sq : 50 / 51 ≤ U 2 k2 ^ 2 := by linarith
  have hC_sq : (49 / 50 : ℝ) ^ 2 < pcaCorrMatrix U lam 2 k2 ^ 2 := by
    rw [pcaCorrMatrix_apply, mul_pow, Real.sq_sqrt (hlam_pos k2).le]
    have hmul_lt : (50 / 51 : ℝ) * (99 / 100) ≤ U 2 k2 ^ 2 * lam k2 :=
      mul_le_mul hu2_sq hk2_lo.le (by norm_num) (sq_nonneg _)
    linarith
  have hsq_abs : (49 / 50 : ℝ) ^ 2 < |pcaCorrMatrix U lam 2 k2| ^ 2 := by rwa [sq_abs]
  nlinarith [abs_nonneg (pcaCorrMatrix U lam 2 k2)]

private lemma pcaSum_C3_gt {U : Matrix (Fin 5) (Fin 5) ℝ} {lam : Fin 5 → ℝ}
    (hU : U ∈ orthogonalGroup (Fin 5) ℝ) (hlam_pos : ∀ k, 0 < lam k)
    (hdecomp : pcaSumVsRhoStarCorr = U * Matrix.diagonal lam * Uᵀ)
    {k3 : Fin 5} (hk3_lo : 1 < lam k3) (hk3_hi : lam k3 < 101 / 100) :
    (49 / 50 : ℝ) < |pcaCorrMatrix U lam 3 k3| := by
  obtain ⟨heq0, _, heq2, heq3, heq4, hcol_norm⟩ := pcaSum_eig_eqs U lam hU hdecomp
  have hs2 : U 0 k3 + U 1 k3 = 0 ∧ U 2 k3 = 0 := by
    by_contra hne
    rw [not_and_or] at hne
    have hq := pcaSum_q_even (heq0 k3) (heq2 k3) hne
    have hle_diff : (lam k3 - 37 / 25) ^ 2 ≤ (48 / 100 : ℝ) ^ 2 := by
      refine sq_le_sq' ?_ ?_ <;> linarith
    linarith
  have hu4 : U 4 k3 = 0 := (mul_eq_zero.mp (heq4 k3)).resolve_left (by linarith)
  have hnorm3 := hcol_norm k3
  rw [hs2.1, hs2.2, hu4] at hnorm3
  have hd_sq : (U 0 k3 - U 1 k3) ^ 2 / 2 ≤ U 3 k3 ^ 2 / 50 := by
    have hmul : U 0 k3 - U 1 k3 = 20 * (lam k3 - 1) * U 3 k3 := by linarith [heq3 k3]
    have hbd : (20 * (lam k3 - 1)) ^ 2 ≤ (20 * (1 / 100 : ℝ)) ^ 2 := by
      refine sq_le_sq' ?_ ?_ <;> linarith
    have hsq : (U 0 k3 - U 1 k3) ^ 2 = (20 * (lam k3 - 1)) ^ 2 * U 3 k3 ^ 2 := by rw [hmul]; ring
    have hle_mul : (20 * (lam k3 - 1)) ^ 2 * U 3 k3 ^ 2 ≤
        (20 * (1 / 100 : ℝ)) ^ 2 * U 3 k3 ^ 2 := mul_le_mul_of_nonneg_right hbd (sq_nonneg _)
    linarith
  have hu3_sq : 50 / 51 ≤ U 3 k3 ^ 2 := by linarith
  have hC_sq : (49 / 50 : ℝ) ^ 2 < pcaCorrMatrix U lam 3 k3 ^ 2 := by
    rw [pcaCorrMatrix_apply, mul_pow, Real.sq_sqrt (hlam_pos k3).le]
    have hmul_lt : (50 / 51 : ℝ) * 1 ≤ U 3 k3 ^ 2 * lam k3 :=
      mul_le_mul hu3_sq hk3_lo.le (by norm_num) (sq_nonneg _)
    linarith
  have hsq_abs : (49 / 50 : ℝ) ^ 2 < |pcaCorrMatrix U lam 3 k3| ^ 2 := by rwa [sq_abs]
  nlinarith [abs_nonneg (pcaCorrMatrix U lam 3 k3)]

private lemma pcaSum_C4_eq {U : Matrix (Fin 5) (Fin 5) ℝ} {lam : Fin 5 → ℝ}
    (hU : U ∈ orthogonalGroup (Fin 5) ℝ)
    (hdecomp : pcaSumVsRhoStarCorr = U * Matrix.diagonal lam * Uᵀ)
    {k4 : Fin 5} (hk4 : lam k4 = 1) :
    |pcaCorrMatrix U lam 4 k4| = 1 := by
  obtain ⟨heq0, heq1, heq2, heq3, _, hcol_norm⟩ := pcaSum_eig_eqs U lam hU hdecomp
  have hs2 : U 0 k4 + U 1 k4 = 0 ∧ U 2 k4 = 0 := by
    by_contra hne
    rw [not_and_or] at hne
    have hq := pcaSum_q_even (heq0 k4) (heq2 k4) hne
    rw [hk4] at hq
    norm_num at hq
  have hd3 : U 0 k4 - U 1 k4 = 0 ∧ U 3 k4 = 0 := by
    by_contra hne
    rw [not_and_or] at hne
    have hq := pcaSum_q_odd (heq1 k4) (heq3 k4) hne
    rw [hk4] at hq
    norm_num at hq
  have hnorm4 := hcol_norm k4
  rw [hs2.1, hs2.2, hd3.1, hd3.2] at hnorm4
  rw [pcaCorrMatrix_apply, hk4, Real.sqrt_one, mul_one]
  have hsq : |U 4 k4| ^ 2 = 1 := by
    rw [sq_abs]
    linarith [hnorm4]
  nlinarith [abs_nonneg (U 4 k4)]

private theorem pcaSumOptimalFidelity_pcaSumVsRhoStarCorr_gt_aux
    (U : Matrix (Fin 5) (Fin 5) ℝ) (lam : Fin 5 → ℝ)
    (hU : U ∈ orthogonalGroup (Fin 5) ℝ) (hlam_pos : ∀ k : Fin 5, 0 < lam k)
    (hdecomp : pcaSumVsRhoStarCorr = U * Matrix.diagonal lam * Uᵀ) :
    (4 / 5 : ℝ) < pcaSumOptimalFidelity (pcaCorrMatrix U lam) := by
  obtain ⟨⟨k1, hk1⟩, ⟨k2, _, hk2_lo, hk2_hi⟩, ⟨k3, _, hk3_lo, hk3_hi⟩,
    ⟨k4, _, hk4_eq⟩, ⟨k5, hk5_d, hk5_le⟩⟩ := pcaSum_exists_eigs U lam hU hdecomp
  have hord : lam k5 < lam k2 ∧ lam k2 < lam k4 ∧ lam k4 < lam k3 ∧ lam k3 < lam k1 :=
    ⟨by linarith, by linarith, by linarith, by linarith⟩
  let f : Fin 5 → Fin 5 := ![k1, k5, k2, k3, k4]
  have hf_inj : Function.Injective f := by
    intro a b hab
    fin_cases a <;> fin_cases b <;> dsimp [f] at hab
    all_goals first
      | rfl
      | exact absurd (congrArg lam hab) (by linarith [hord.1, hord.2.1, hord.2.2.1, hord.2.2.2])
  let σ : Equiv.Perm (Fin 5) :=
    Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr ⟨hf_inj, rfl⟩)
  have hC0 := pcaSum_C0_gt hU hlam_pos hdecomp hk1
  have hC1 := pcaSum_C1_gt hU hlam_pos hdecomp hk5_d hk5_le
  have hC2 := pcaSum_C2_gt hU hlam_pos hdecomp hk2_lo hk2_hi
  have hC3 := pcaSum_C3_gt hU hlam_pos hdecomp hk3_lo hk3_hi
  have hC4 := pcaSum_C4_eq hU hdecomp hk4_eq
  have hmean_gt : (4 / 5 : ℝ) < pcaMatchedMean (pcaCorrMatrix U lam) σ := by
    rw [pcaMatchedMean_def, Fin.sum_univ_five, Nat.cast_ofNat]
    have hσ0 : σ 0 = k1 := rfl
    have hσ1 : σ 1 = k5 := rfl
    have hσ2 : σ 2 = k2 := rfl
    have hσ3 : σ 3 = k3 := rfl
    have hσ4 : σ 4 = k4 := rfl
    rw [hσ0, hσ1, hσ2, hσ3, hσ4]
    linarith
  exact lt_of_lt_of_le hmean_gt (pcaMatchedMean_le_pcaSumOptimalFidelity (pcaCorrMatrix U lam) σ)

private theorem pcaSumOptimalFidelity_pcaSumVsRhoStarCorr_gt :
    (4 / 5 : ℝ) <
      pcaSumOptimalFidelity (spectralPcaCorrMatrix pcaSumVsRhoStarCorr_posDef) := by
  rw [spectralPcaCorrMatrix_def]
  exact pcaSumOptimalFidelity_pcaSumVsRhoStarCorr_gt_aux
    (pcaSumVsRhoStarCorr_posDef.1.eigenvectorUnitary : Matrix (Fin 5) (Fin 5) ℝ)
    pcaSumVsRhoStarCorr_posDef.1.eigenvalues
    (eigenvectorUnitary_mem_orthogonalGroup pcaSumVsRhoStarCorr_posDef.1)
    pcaSumVsRhoStarCorr_posDef.eigenvalues_pos
    (spectral_theorem_real pcaSumVsRhoStarCorr_posDef.1)

/-- Ordering separation witness for `sn-article.tex:935, 1105` on `pcaSumVsRhoStarCorr`
(`Fin 5`): `pcaBottleneckFidelity (spectralPcaCorrMatrix _) ≤ rhoStar pcaSumVsRhoStarCorr`, whereas
`rhoStar pcaSumVsRhoStarCorr < pcaSumOptimalFidelity (spectralPcaCorrMatrix _)`. -/
theorem pcaSumVsRhoStarWitness :
    let hM := pcaSumVsRhoStarCorr_posDef
    pcaSumVsRhoStarCorr.PosDef ∧
      pcaSumVsRhoStarCorr.IsStandardized ∧
      pcaBottleneckFidelity (spectralPcaCorrMatrix hM) ≤ rhoStar pcaSumVsRhoStarCorr ∧
      rhoStar pcaSumVsRhoStarCorr ≤ 4 / 5 ∧
      4 / 5 < pcaSumOptimalFidelity (spectralPcaCorrMatrix hM) ∧
      rhoStar pcaSumVsRhoStarCorr < pcaSumOptimalFidelity (spectralPcaCorrMatrix hM) := by
  refine ⟨pcaSumVsRhoStarCorr_posDef, pcaSumVsRhoStarCorr_isStandardized,
    pcaBottleneckFidelity_spectralPcaCorrMatrix_le_rhoStar pcaSumVsRhoStarCorr_posDef,
    rhoStar_pcaSumVsRhoStarCorr_le_four_fifths,
    pcaSumOptimalFidelity_pcaSumVsRhoStarCorr_gt,
    lt_of_le_of_lt rhoStar_pcaSumVsRhoStarCorr_le_four_fifths
      pcaSumOptimalFidelity_pcaSumVsRhoStarCorr_gt⟩

end Witness

end Papers.arxiv_2608_15319
