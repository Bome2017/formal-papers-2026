module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jiamian Li, Bing-Zhao Li, "Manifold
   Fractional Harmonic Transform for 3D Point Clouds", arXiv:2605.00042 (v1),
   https://arxiv.org/abs/2605.00042v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_00042.Transform

/-!
# Point Cloud Manifold Fractional Convolution and Cross-Correlation

This module formalizes Section 3.2 (`Optimal-Design-layout.tex:951-1351`, `arXiv:2605.00042v1`)
under standard Lean axioms: generalized fractional translation on irregular 3D point cloud
manifolds, manifold fractional convolution and its spectral product theorem, generalized spectral
translation and dual fractional convolution, and manifold fractional cross-correlation together
with its spectral conjugate-product and auto-correlation power-density identities.

## Main declarations

- Generalized translation (`Papers.arxiv_2605_00042`): `impulseVec`, `pmfhtCol`,
  `massMatrixSqrtC_mulVec_impulseVec`, `pmfhtForward_impulseVec`, `pmfhtTranslate`,
  `pmfhtTranslate_eq_mulVec`, `pmfhtForward_pmfhtTranslate`, `pmfhtTranslate_apply`,
  `pmfhtTranslate_apply_expanded`.
- Manifold fractional convolution (`Papers.arxiv_2605_00042`): `pmfhtForward_add`,
  `pmfhtForward_smul`, `pmfhtForward_sum`, `pmfhtForward_eq_sum_pmfhtCol`, `pmfhtConv`,
  `pmfhtForward_pmfhtConv`, `impulseVec_pmfhtConv`, `pmfhtConv_impulseVec`,
  `pmfhtConv_eq_pmfhtInverse`, `eq_pmfhtConv_iff`, `pmfhtConv_comm`, `pmfhtConv_assoc`,
  `pmfhtConv_add`, `add_pmfhtConv`, `pmfhtForward_pmfhtConv_one_ofRealVec`.
- Spectral translation & dual convolution (`Papers.arxiv_2605_00042`):
  `massMatrixInvSqrtC_mulVec_pmfhtCol`, `massMatrixInvSqrtC_mulVec_mul`,
  `pmfhtForward_invBasis_mul`, `pmfhtSpectralTranslate`, `pmfhtSpectralTranslate_pmfhtForward`,
  `pmfhtSpectralConv`, `mul_eq_massMatrixInvSqrtC_sum_pmfhtCol`, `pmfhtSpectralConv_pmfhtForward`,
  `pmfhtSpectralConv_eq_pmfhtForward_mul`, `pmfhtSpectralConv_comm`.
- Manifold fractional cross-correlation (`Papers.arxiv_2605_00042`): `pmfhtConjTranslate`,
  `star_pmfhtForward_impulseVec`, `pmfhtConjTranslate_eq`, `pmfhtForward_pmfhtConjTranslate`,
  `pmfhtCrossCorr`, `star_pmfhtForward_eq_sum_pmfhtCol`, `pmfhtForward_pmfhtCrossCorr`,
  `pmfhtCrossCorr_eq_pmfhtInverse`, `pmfhtForward_pmfhtCrossCorr_self`.
- Concrete 3D point cloud witness (`Papers.arxiv_2605_00042`): `convWitnessCloud`,
  `convWitnessWeights`, `convWitnessMatrix`, `convWitness_theorems`.

## Source correspondence

From `Optimal-Design-layout.tex` (`arXiv:2605.00042v1`,
L951-1351):
- Definition (Generalized translation, L965-1003, tags 38–42): `impulseVec`, `pmfhtCol`,
  `pmfhtForward_impulseVec`, `pmfhtTranslate`, `pmfhtTranslate_eq_mulVec`,
  `pmfhtForward_pmfhtTranslate`, `pmfhtTranslate_apply`, `pmfhtTranslate_apply_expanded`,
  `pmfhtConv_impulseVec`, `impulseVec_pmfhtConv`.
- Definition (`\label{def:conv}`, L1004-1013, tag 43): `pmfhtConv`.
- Theorem (`\label{thm:conv}`, L1018-1061, tags 44–48): `pmfhtForward_eq_sum_pmfhtCol`,
  `pmfhtForward_pmfhtConv`.
- Remark (L1099-1106): `pmfhtConv_eq_pmfhtInverse`, `eq_pmfhtConv_iff`, `pmfhtConv_comm`,
  `pmfhtConv_assoc`, `pmfhtConv_add`, `add_pmfhtConv`, `pmfhtForward_pmfhtConv_one_ofRealVec`.
- Spectral modulation & Definition (`\label{def:spectral_trans}`, L1215-1237, tags 49–51):
  `massMatrixInvSqrtC_mulVec_pmfhtCol`, `pmfhtForward_invBasis_mul`, `pmfhtSpectralTranslate`,
  `pmfhtSpectralTranslate_pmfhtForward`.
- Definition (`\label{def:dual_conv}`, L1238-1247, tag 52) & Theorem (`\label{thm:dual_conv}`,
  L1249-1280, tags 53–56): `pmfhtSpectralConv`, `mul_eq_massMatrixInvSqrtC_sum_pmfhtCol`,
  `pmfhtSpectralConv_pmfhtForward`, `pmfhtSpectralConv_eq_pmfhtForward_mul`,
  `pmfhtSpectralConv_comm`.
- Definition (`\label{def:corr}`, L1295-1305, tag 57) & Theorem (`\label{thm:corr}`, L1307-1351,
  tags 58–62, with conjugate translation `T_{-i}^{(α)} g` in L1322): `pmfhtConjTranslate`,
  `star_pmfhtForward_impulseVec`, `pmfhtConjTranslate_eq`, `pmfhtCrossCorr`,
  `star_pmfhtForward_eq_sum_pmfhtCol`, `pmfhtForward_pmfhtCrossCorr`,
  `pmfhtCrossCorr_eq_pmfhtInverse`, `pmfhtForward_pmfhtCrossCorr_self`.

## Formalization Notes

None for Section 3.2.
-/

public section
noncomputable section

open Matrix
open scoped ComplexConjugate

namespace Papers.arxiv_2605_00042

/-! ### 1. Generalized Fractional Translation -/

section GeneralizedTranslation

/-- Unit impulse vector localized at vertex `i` on an `N`-point cloud. -/
def impulseVec {N : ℕ} (i : Fin N) : Fin N → ℂ :=
  Pi.single i 1

theorem impulseVec_def {N : ℕ} (i : Fin N) :
    impulseVec i = Pi.single i 1 :=
  impulseVec.eq_1 i

@[simp]
theorem impulseVec_apply {N : ℕ} (i j : Fin N) :
    impulseVec i j = if j = i then 1 else 0 := by
  rw [impulseVec_def, Pi.single_apply]

/-- Lifting a real unit impulse vector to `ℂ^N` recovers `impulseVec`. -/
theorem impulseVec_eq_ofRealVec {N : ℕ} (i : Fin N) :
    ofRealVec (Pi.single i (1 : ℝ)) = impulseVec i := by
  ext j
  simp only [ofRealVec_apply, Pi.single_apply, impulseVec_apply]
  split_ifs <;> simp

/-- Column `i` of the fractional harmonic matrix `F_M^{(α)}`. -/
def pmfhtCol {N : ℕ} (H : Matrix (Fin N) (Fin N) ℝ) (b : Fin N → ℝ)
    (hb : ∀ j, 0 < b j) (hH : Hᵀ * massMatrix b * H = 1) (α : ℝ) (i : Fin N) :
    Fin N → ℂ :=
  fun ℓ ↦ pmfhtMatrix H b hb hH α ℓ i

theorem pmfhtCol_def {N : ℕ} (H : Matrix (Fin N) (Fin N) ℝ) (b : Fin N → ℝ)
    (hb : ∀ j, 0 < b j) (hH : Hᵀ * massMatrix b * H = 1) (α : ℝ) (i : Fin N) :
    pmfhtCol H b hb hH α i = fun ℓ ↦ pmfhtMatrix H b hb hH α ℓ i := by
  ext ℓ
  exact pmfhtCol.eq_1 H b hb hH α i ℓ

@[simp]
theorem pmfhtCol_apply {N : ℕ} (H : Matrix (Fin N) (Fin N) ℝ) (b : Fin N → ℝ)
    (hb : ∀ j, 0 < b j) (hH : Hᵀ * massMatrix b * H = 1) (α : ℝ) (i ℓ : Fin N) :
    pmfhtCol H b hb hH α i ℓ = pmfhtMatrix H b hb hH α ℓ i :=
  pmfhtCol.eq_1 H b hb hH α i ℓ

/-- Action of the square-root mass matrix `B^{1/2}` on a unit impulse vector. -/
theorem massMatrixSqrtC_mulVec_impulseVec {N : ℕ} (b : Fin N → ℝ) (i : Fin N) :
    massMatrixSqrtC b *ᵥ impulseVec i = (Real.sqrt (b i) : ℂ) • impulseVec i := by
  ext j
  simp only [Matrix.mulVec, dotProduct, massMatrixSqrtC_apply, impulseVec_apply, Pi.smul_apply,
    smul_eq_mul]
  rw [Finset.sum_eq_single i]
  · by_cases hji : j = i
    · subst hji; simp
    · simp [hji]
  · intro k _ hki; simp [hki]
  · intro hi; exact absurd (Finset.mem_univ i) hi

/-- Fractional harmonic spectrum of the unit impulse at vertex `i`:
`\hat{δ}_i^{(α)} = √(b_i) F_{M, i}^{(α)}`. -/
theorem pmfhtForward_impulseVec {N : ℕ} {H : Matrix (Fin N) (Fin N) ℝ} {b : Fin N → ℝ}
    (hb : ∀ j, 0 < b j) (hH : Hᵀ * massMatrix b * H = 1) (α : ℝ) (i : Fin N) :
    pmfhtForward H b hb hH α (impulseVec i) =
      (Real.sqrt (b i) : ℂ) • pmfhtCol H b hb hH α i := by
  rw [pmfhtForward_def, massMatrixSqrtC_mulVec_impulseVec, Matrix.mulVec_smul]
  congr 1
  ext ℓ
  simp only [Matrix.mulVec, dotProduct, impulseVec_apply, pmfhtCol_apply]
  rw [Finset.sum_eq_single i]
  · simp
  · intro k _ hki; simp [hki]
  · intro hi; exact absurd (Finset.mem_univ i) hi

/-- Generalized fractional translation `T_i^{(α)} f` of a signal `f` toward vertex `i` via
inverse fractional harmonic synthesis of the impulse-modulated spectrum. -/
def pmfhtTranslate {N : ℕ} (H : Matrix (Fin N) (Fin N) ℝ) (b : Fin N → ℝ)
    (hb : ∀ j, 0 < b j) (hH : Hᵀ * massMatrix b * H = 1) (α : ℝ) (i : Fin N)
    (f : Fin N → ℂ) : Fin N → ℂ :=
  pmfhtInverse H b hb hH α
    (pmfhtForward H b hb hH α f * pmfhtForward H b hb hH α (impulseVec i))

theorem pmfhtTranslate_def {N : ℕ} (H : Matrix (Fin N) (Fin N) ℝ) (b : Fin N → ℝ)
    (hb : ∀ j, 0 < b j) (hH : Hᵀ * massMatrix b * H = 1) (α : ℝ) (i : Fin N)
    (f : Fin N → ℂ) :
    pmfhtTranslate H b hb hH α i f =
      pmfhtInverse H b hb hH α
        (pmfhtForward H b hb hH α f * pmfhtForward H b hb hH α (impulseVec i)) :=
  pmfhtTranslate.eq_1 H b hb hH α i f

/-- Compact matrix-vector form
`T_i^{(α)} f = (B^{-1/2} F_M^{(-α)}) (\hat{f}^{(α)} ⊙ \hat{δ}_i^{(α)})`. -/
theorem pmfhtTranslate_eq_mulVec {N : ℕ} {H : Matrix (Fin N) (Fin N) ℝ} {b : Fin N → ℝ}
    (hb : ∀ j, 0 < b j) (hH : Hᵀ * massMatrix b * H = 1) (α : ℝ) (i : Fin N)
    (f : Fin N → ℂ) :
    pmfhtTranslate H b hb hH α i f =
      (massMatrixInvSqrtC b * pmfhtMatrix H b hb hH (-α)) *ᵥ
        (pmfhtForward H b hb hH α f * pmfhtForward H b hb hH α (impulseVec i)) := by
  rw [pmfhtTranslate_def, pmfhtInverse_def, Matrix.mulVec_mulVec]

/-- Forward fractional harmonic transform of a generalized translation equals the pointwise
product of the signal spectrum and the impulse spectrum. -/
@[simp]
theorem pmfhtForward_pmfhtTranslate {N : ℕ} {H : Matrix (Fin N) (Fin N) ℝ} {b : Fin N → ℝ}
    (hb : ∀ j, 0 < b j) (hH : Hᵀ * massMatrix b * H = 1) (α : ℝ) (i : Fin N)
    (f : Fin N → ℂ) :
    pmfhtForward H b hb hH α (pmfhtTranslate H b hb hH α i f) =
      pmfhtForward H b hb hH α f * pmfhtForward H b hb hH α (impulseVec i) := by
  rw [pmfhtTranslate_def, pmfhtForward_pmfhtInverse]

/-- Pointwise evaluation of generalized fractional translation as a sum over fractional
frequencies weighted by the impulse spectrum. -/
theorem pmfhtTranslate_apply {N : ℕ} {H : Matrix (Fin N) (Fin N) ℝ} {b : Fin N → ℝ}
    (hb : ∀ j, 0 < b j) (hH : Hᵀ * massMatrix b * H = 1) (α : ℝ) (i : Fin N)
    (f : Fin N → ℂ) (n : Fin N) :
    pmfhtTranslate H b hb hH α i f n =
      ∑ ℓ : Fin N,
        pmfhtForward H b hb hH α f ℓ * pmfhtForward H b hb hH α (impulseVec i) ℓ *
          (massMatrixInvSqrtC b * pmfhtMatrix H b hb hH (-α)) n ℓ := by
  rw [pmfhtTranslate_eq_mulVec]
  simp only [Matrix.mulVec, dotProduct, Pi.mul_apply]
  refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
  ring

/-- Pointwise frequency-sum expansion of generalized fractional translation in terms of the
`i`-th column of the fractional harmonic matrix. -/
theorem pmfhtTranslate_apply_expanded {N : ℕ} {H : Matrix (Fin N) (Fin N) ℝ} {b : Fin N → ℝ}
    (hb : ∀ j, 0 < b j) (hH : Hᵀ * massMatrix b * H = 1) (α : ℝ) (i : Fin N)
    (f : Fin N → ℂ) (n : Fin N) :
    pmfhtTranslate H b hb hH α i f n =
      ∑ ℓ : Fin N,
        (pmfhtForward H b hb hH α f ℓ * (Real.sqrt (b i) : ℂ) *
            pmfhtMatrix H b hb hH α ℓ i) *
          (massMatrixInvSqrtC b * pmfhtMatrix H b hb hH (-α)) n ℓ := by
  rw [pmfhtTranslate_apply, pmfhtForward_impulseVec]
  refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
  simp only [Pi.smul_apply, smul_eq_mul, pmfhtCol_apply]
  ring

end GeneralizedTranslation

/-! ### 2. Manifold Fractional Convolution and Spectral Product Identity -/

section ManifoldConvolution

/-- Additivity of the forward fractional harmonic transform. -/
theorem pmfhtForward_add {N : ℕ} {H : Matrix (Fin N) (Fin N) ℝ} {b : Fin N → ℝ}
    (hb : ∀ j, 0 < b j) (hH : Hᵀ * massMatrix b * H = 1) (α : ℝ) (f g : Fin N → ℂ) :
    pmfhtForward H b hb hH α (f + g) =
      pmfhtForward H b hb hH α f + pmfhtForward H b hb hH α g := by
  rw [pmfhtForward_def, pmfhtForward_def, pmfhtForward_def, Matrix.mulVec_add, Matrix.mulVec_add]

/-- Complex-scalar homogeneity of the forward fractional harmonic transform. -/
theorem pmfhtForward_smul {N : ℕ} {H : Matrix (Fin N) (Fin N) ℝ} {b : Fin N → ℝ}
    (hb : ∀ j, 0 < b j) (hH : Hᵀ * massMatrix b * H = 1) (α : ℝ) (c : ℂ) (f : Fin N → ℂ) :
    pmfhtForward H b hb hH α (c • f) = c • pmfhtForward H b hb hH α f := by
  rw [pmfhtForward_def, pmfhtForward_def, Matrix.mulVec_smul, Matrix.mulVec_smul]

/-- Finite-sum linearity of the forward fractional harmonic transform. -/
theorem pmfhtForward_sum {N : ℕ} {ι : Type*} {H : Matrix (Fin N) (Fin N) ℝ} {b : Fin N → ℝ}
    (hb : ∀ j, 0 < b j) (hH : Hᵀ * massMatrix b * H = 1) (α : ℝ) (s : Finset ι)
    (u : ι → Fin N → ℂ) :
    pmfhtForward H b hb hH α (∑ i ∈ s, u i) =
      ∑ i ∈ s, pmfhtForward H b hb hH α (u i) := by
  rw [pmfhtForward_def, Matrix.mulVec_sum, Matrix.mulVec_sum]
  simp only [pmfhtForward_def]

/-- Column expansion of the forward fractional harmonic transform:
`\hat{f}^{(α)} = ∑_i f(i) √(b_i) F_{M, i}^{(α)}`. -/
theorem pmfhtForward_eq_sum_pmfhtCol {N : ℕ} {H : Matrix (Fin N) (Fin N) ℝ} {b : Fin N → ℝ}
    (hb : ∀ j, 0 < b j) (hH : Hᵀ * massMatrix b * H = 1) (α : ℝ) (f : Fin N → ℂ) :
    ∑ i : Fin N, f i • ((Real.sqrt (b i) : ℂ) • pmfhtCol H b hb hH α i) =
      pmfhtForward H b hb hH α f := by
  rw [pmfhtForward_def]
  ext ℓ
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, pmfhtCol_apply, Matrix.mulVec,
    dotProduct, massMatrixSqrtC_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hBi : (∑ k : Fin N, (if i = k then (Real.sqrt (b i) : ℂ) else 0) * f k) =
      (Real.sqrt (b i) : ℂ) * f i := by
    rw [Finset.sum_eq_single i]
    · simp
    · intro k _ hki; simp [Ne.symm hki]
    · intro hi; exact absurd (Finset.mem_univ i) hi
  rw [hBi]
  ring

/-- Manifold fractional convolution `f ⊛_α g` defined spatially as the linear combination of
generalized translations `∑_i f(i) (T_i^{(α)} g)`. -/
def pmfhtConv {N : ℕ} (H : Matrix (Fin N) (Fin N) ℝ) (b : Fin N → ℝ)
    (hb : ∀ j, 0 < b j) (hH : Hᵀ * massMatrix b * H = 1) (α : ℝ)
    (f g : Fin N → ℂ) : Fin N → ℂ :=
  ∑ i : Fin N, f i • pmfhtTranslate H b hb hH α i g

theorem pmfhtConv_def {N : ℕ} (H : Matrix (Fin N) (Fin N) ℝ) (b : Fin N → ℝ)
    (hb : ∀ j, 0 < b j) (hH : Hᵀ * massMatrix b * H = 1) (α : ℝ)
    (f g : Fin N → ℂ) :
    pmfhtConv H b hb hH α f g = ∑ i : Fin N, f i • pmfhtTranslate H b hb hH α i g :=
  pmfhtConv.eq_1 H b hb hH α f g

/-- Fractional harmonic transform of the manifold fractional convolution equals the Hadamard
product of the individual fractional spectra. -/
theorem pmfhtForward_pmfhtConv {N : ℕ} {H : Matrix (Fin N) (Fin N) ℝ} {b : Fin N → ℝ}
    (hb : ∀ j, 0 < b j) (hH : Hᵀ * massMatrix b * H = 1) (α : ℝ) (f g : Fin N → ℂ) :
    pmfhtForward H b hb hH α (pmfhtConv H b hb hH α f g) =
      pmfhtForward H b hb hH α f * pmfhtForward H b hb hH α g := by
  calc pmfhtForward H b hb hH α (pmfhtConv H b hb hH α f g)
      = ∑ i : Fin N,
          f i • (pmfhtForward H b hb hH α g *
            ((Real.sqrt (b i) : ℂ) • pmfhtCol H b hb hH α i)) := by
          rw [pmfhtConv_def, pmfhtForward_sum]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [pmfhtForward_smul, pmfhtForward_pmfhtTranslate, pmfhtForward_impulseVec]
    _ = pmfhtForward H b hb hH α g *
          ∑ i : Fin N, f i • ((Real.sqrt (b i) : ℂ) • pmfhtCol H b hb hH α i) := by
          ext ℓ
          simp only [Finset.sum_apply, Pi.smul_apply, Pi.mul_apply, smul_eq_mul, Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          ring
    _ = pmfhtForward H b hb hH α g * pmfhtForward H b hb hH α f := by
          rw [pmfhtForward_eq_sum_pmfhtCol]
    _ = pmfhtForward H b hb hH α f * pmfhtForward H b hb hH α g :=
          mul_comm _ _

/-- Convolving a unit impulse on the left with `f` recovers the generalized translation
`T_i^{(α)} f`. -/
@[simp]
theorem impulseVec_pmfhtConv {N : ℕ} {H : Matrix (Fin N) (Fin N) ℝ} {b : Fin N → ℝ}
    (hb : ∀ j, 0 < b j) (hH : Hᵀ * massMatrix b * H = 1) (α : ℝ) (i : Fin N)
    (f : Fin N → ℂ) :
    pmfhtConv H b hb hH α (impulseVec i) f = pmfhtTranslate H b hb hH α i f := by
  rw [pmfhtConv_def, Finset.sum_eq_single i]
  · simp
  · intro j _ hji; simp [hji]
  · intro hi; exact absurd (Finset.mem_univ i) hi

/-- Convolving `f` on the right with a unit impulse at `i` equals the generalized translation
`T_i^{(α)} f`. -/
@[simp]
theorem pmfhtConv_impulseVec {N : ℕ} {H : Matrix (Fin N) (Fin N) ℝ} {b : Fin N → ℝ}
    (hb : ∀ j, 0 < b j) (hH : Hᵀ * massMatrix b * H = 1) (α : ℝ) (f : Fin N → ℂ)
    (i : Fin N) :
    pmfhtConv H b hb hH α f (impulseVec i) = pmfhtTranslate H b hb hH α i f := by
  rw [← pmfhtInverse_pmfhtForward hb hH α (pmfhtConv H b hb hH α f (impulseVec i)),
    pmfhtForward_pmfhtConv, ← pmfhtTranslate_def]

/-- Inverse-transform representation of manifold fractional convolution. -/
theorem pmfhtConv_eq_pmfhtInverse {N : ℕ} {H : Matrix (Fin N) (Fin N) ℝ} {b : Fin N → ℝ}
    (hb : ∀ j, 0 < b j) (hH : Hᵀ * massMatrix b * H = 1) (α : ℝ) (f g : Fin N → ℂ) :
    pmfhtConv H b hb hH α f g =
      pmfhtInverse H b hb hH α (pmfhtForward H b hb hH α f * pmfhtForward H b hb hH α g) := by
  rw [← pmfhtInverse_pmfhtForward hb hH α (pmfhtConv H b hb hH α f g), pmfhtForward_pmfhtConv]

/-- Uniqueness characterization: `f ⊛_α g` is the unique signal whose fractional spectrum equals
the pointwise product of the individual spectra. -/
theorem eq_pmfhtConv_iff {N : ℕ} {H : Matrix (Fin N) (Fin N) ℝ} {b : Fin N → ℝ}
    (hb : ∀ j, 0 < b j) (hH : Hᵀ * massMatrix b * H = 1) (α : ℝ) (f g h : Fin N → ℂ) :
    h = pmfhtConv H b hb hH α f g ↔
      pmfhtForward H b hb hH α h =
        pmfhtForward H b hb hH α f * pmfhtForward H b hb hH α g := by
  constructor
  · rintro rfl
    exact pmfhtForward_pmfhtConv hb hH α f g
  · intro hh
    rw [← pmfhtInverse_pmfhtForward hb hH α h, hh, ← pmfhtConv_eq_pmfhtInverse]

/-- Commutativity of manifold fractional convolution. -/
theorem pmfhtConv_comm {N : ℕ} {H : Matrix (Fin N) (Fin N) ℝ} {b : Fin N → ℝ}
    (hb : ∀ j, 0 < b j) (hH : Hᵀ * massMatrix b * H = 1) (α : ℝ) (f g : Fin N → ℂ) :
    pmfhtConv H b hb hH α f g = pmfhtConv H b hb hH α g f := by
  rw [eq_pmfhtConv_iff hb hH, pmfhtForward_pmfhtConv, mul_comm]

/-- Associativity of manifold fractional convolution. -/
theorem pmfhtConv_assoc {N : ℕ} {H : Matrix (Fin N) (Fin N) ℝ} {b : Fin N → ℝ}
    (hb : ∀ j, 0 < b j) (hH : Hᵀ * massMatrix b * H = 1) (α : ℝ) (f g h : Fin N → ℂ) :
    pmfhtConv H b hb hH α (pmfhtConv H b hb hH α f g) h =
      pmfhtConv H b hb hH α f (pmfhtConv H b hb hH α g h) := by
  rw [eq_pmfhtConv_iff hb hH, pmfhtForward_pmfhtConv, pmfhtForward_pmfhtConv,
    pmfhtForward_pmfhtConv, mul_assoc]

/-- Left distributivity of manifold fractional convolution over signal addition. -/
theorem pmfhtConv_add {N : ℕ} {H : Matrix (Fin N) (Fin N) ℝ} {b : Fin N → ℝ}
    (hb : ∀ j, 0 < b j) (hH : Hᵀ * massMatrix b * H = 1) (α : ℝ) (f g h : Fin N → ℂ) :
    pmfhtConv H b hb hH α f (g + h) =
      pmfhtConv H b hb hH α f g + pmfhtConv H b hb hH α f h := by
  symm
  rw [eq_pmfhtConv_iff hb hH, pmfhtForward_add, pmfhtForward_pmfhtConv, pmfhtForward_pmfhtConv,
    pmfhtForward_add, mul_add]

/-- Right distributivity of manifold fractional convolution over signal addition. -/
theorem add_pmfhtConv {N : ℕ} {H : Matrix (Fin N) (Fin N) ℝ} {b : Fin N → ℝ}
    (hb : ∀ j, 0 < b j) (hH : Hᵀ * massMatrix b * H = 1) (α : ℝ) (f g h : Fin N → ℂ) :
    pmfhtConv H b hb hH α (f + g) h =
      pmfhtConv H b hb hH α f h + pmfhtConv H b hb hH α g h := by
  rw [pmfhtConv_comm hb hH α (f + g) h, pmfhtConv_add, pmfhtConv_comm hb hH α h f,
    pmfhtConv_comm hb hH α h g]

/-- At order `α = 1`, manifold fractional convolution of real signals reduces in the spectral
domain to the pointwise product of their standard manifold harmonic coefficients. -/
theorem pmfhtForward_pmfhtConv_one_ofRealVec {N : ℕ} {H : Matrix (Fin N) (Fin N) ℝ}
    {b : Fin N → ℝ} (hb : ∀ j, 0 < b j) (hH : Hᵀ * massMatrix b * H = 1) (f g : Fin N → ℝ) :
    pmfhtForward H b hb hH 1 (pmfhtConv H b hb hH 1 (ofRealVec f) (ofRealVec g)) =
      ofRealVec (pmhtCoeffs H b f * pmhtCoeffs H b g) := by
  rw [pmfhtForward_pmfhtConv, pmfhtForward_one hb hH f, pmfhtForward_one hb hH g]
  ext ℓ
  simp

end ManifoldConvolution

/-! ### 3. Generalized Spectral Translation and Dual Convolution -/

section DualConvolution

/-- Equivalence between matrix-column indexing of `B^{-1/2} F_M^{(-α)}` and applying `B^{-1/2}`
to the `k`-th column `F_{M, k}^{(-α)}`. -/
theorem massMatrixInvSqrtC_mulVec_pmfhtCol {N : ℕ} {H : Matrix (Fin N) (Fin N) ℝ}
    {b : Fin N → ℝ} (hb : ∀ j, 0 < b j) (hH : Hᵀ * massMatrix b * H = 1) (α : ℝ)
    (k : Fin N) :
    massMatrixInvSqrtC b *ᵥ pmfhtCol H b hb hH (-α) k =
      fun n ↦ (massMatrixInvSqrtC b * pmfhtMatrix H b hb hH (-α)) n k := by
  ext n
  simp [Matrix.mulVec, dotProduct, Matrix.mul_apply]

/-- Multiplying a spatial vector by the diagonal matrix `B^{-1/2}` commutes with Hadamard
multiplication by any signal `g`. -/
theorem massMatrixInvSqrtC_mulVec_mul {N : ℕ} (b : Fin N → ℝ) (u g : Fin N → ℂ) :
    (massMatrixInvSqrtC b *ᵥ u) * g = massMatrixInvSqrtC b *ᵥ (u * g) := by
  ext n
  simp only [Pi.mul_apply, Matrix.mulVec, dotProduct, massMatrixInvSqrtC_apply]
  rw [Finset.sum_eq_single n, Finset.sum_eq_single n]
  · simp [mul_assoc]
  · intro j _ hjn; simp [Ne.symm hjn]
  · intro hn; exact absurd (Finset.mem_univ n) hn
  · intro j _ hjn; simp [Ne.symm hjn]
  · intro hn; exact absurd (Finset.mem_univ n) hn

private theorem pmfhtMatrix_mulVec_eq_sum_pmfhtCol {N : ℕ} {H : Matrix (Fin N) (Fin N) ℝ}
    {b : Fin N → ℝ} (hb : ∀ j, 0 < b j) (hH : Hᵀ * massMatrix b * H = 1) (α : ℝ)
    (u : Fin N → ℂ) :
    pmfhtMatrix H b hb hH α *ᵥ u = ∑ k : Fin N, u k • pmfhtCol H b hb hH α k := by
  ext n
  simp only [Matrix.mulVec, dotProduct, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
    pmfhtCol_apply]
  exact Finset.sum_congr rfl fun k _ ↦ mul_comm _ _

/-- Diagonal mass-matrix cancellation when modulating a spatial signal `g` by the `k`-th inverse
fractional harmonic basis vector `B^{-1/2} F_{M, k}^{(-α)}`. -/
theorem pmfhtForward_invBasis_mul {N : ℕ} {H : Matrix (Fin N) (Fin N) ℝ} {b : Fin N → ℝ}
    (hb : ∀ j, 0 < b j) (hH : Hᵀ * massMatrix b * H = 1) (α : ℝ) (k : Fin N)
    (g : Fin N → ℂ) :
    pmfhtForward H b hb hH α
        ((fun n ↦ (massMatrixInvSqrtC b * pmfhtMatrix H b hb hH (-α)) n k) * g) =
      pmfhtMatrix H b hb hH α *ᵥ (pmfhtCol H b hb hH (-α) k * g) := by
  rw [← massMatrixInvSqrtC_mulVec_pmfhtCol, massMatrixInvSqrtC_mulVec_mul, pmfhtForward_def,
    Matrix.mulVec_mulVec (pmfhtCol H b hb hH (-α) k * g),
    massMatrixSqrtC_mul_massMatrixInvSqrtC hb, Matrix.one_mulVec]

/-- Generalized fractional spectral translation `S_k^{(α)} \hat{g}` by frequency index `k`. -/
def pmfhtSpectralTranslate {N : ℕ} (H : Matrix (Fin N) (Fin N) ℝ) (b : Fin N → ℝ)
    (hb : ∀ j, 0 < b j) (hH : Hᵀ * massMatrix b * H = 1) (α : ℝ) (k : Fin N)
    (ghat : Fin N → ℂ) : Fin N → ℂ :=
  pmfhtMatrix H b hb hH α *ᵥ
    (pmfhtCol H b hb hH (-α) k * pmfhtInverse H b hb hH α ghat)

theorem pmfhtSpectralTranslate_def {N : ℕ} (H : Matrix (Fin N) (Fin N) ℝ) (b : Fin N → ℝ)
    (hb : ∀ j, 0 < b j) (hH : Hᵀ * massMatrix b * H = 1) (α : ℝ) (k : Fin N)
    (ghat : Fin N → ℂ) :
    pmfhtSpectralTranslate H b hb hH α k ghat =
      pmfhtMatrix H b hb hH α *ᵥ
        (pmfhtCol H b hb hH (-α) k * pmfhtInverse H b hb hH α ghat) :=
  pmfhtSpectralTranslate.eq_1 H b hb hH α k ghat

/-- On the spectrum `\hat{g}^{(α)}` of a spatial signal `g`, generalized spectral translation
evaluates to `F_M^{(α)} (F_{M, k}^{(-α)} ⊙ g)`. -/
@[simp]
theorem pmfhtSpectralTranslate_pmfhtForward {N : ℕ} {H : Matrix (Fin N) (Fin N) ℝ}
    {b : Fin N → ℝ} (hb : ∀ j, 0 < b j) (hH : Hᵀ * massMatrix b * H = 1) (α : ℝ) (k : Fin N)
    (g : Fin N → ℂ) :
    pmfhtSpectralTranslate H b hb hH α k (pmfhtForward H b hb hH α g) =
      pmfhtMatrix H b hb hH α *ᵥ (pmfhtCol H b hb hH (-α) k * g) := by
  rw [pmfhtSpectralTranslate_def, pmfhtInverse_pmfhtForward]

/-- Spectral fractional convolution `\hat{f} ⊛_α^* \hat{g}` defined as the spectral linear
combination of translated spectra `∑_k \hat{f}(k) (S_k^{(α)} \hat{g})`. -/
def pmfhtSpectralConv {N : ℕ} (H : Matrix (Fin N) (Fin N) ℝ) (b : Fin N → ℝ)
    (hb : ∀ j, 0 < b j) (hH : Hᵀ * massMatrix b * H = 1) (α : ℝ)
    (fhat ghat : Fin N → ℂ) : Fin N → ℂ :=
  ∑ k : Fin N, fhat k • pmfhtSpectralTranslate H b hb hH α k ghat

theorem pmfhtSpectralConv_def {N : ℕ} (H : Matrix (Fin N) (Fin N) ℝ) (b : Fin N → ℝ)
    (hb : ∀ j, 0 < b j) (hH : Hᵀ * massMatrix b * H = 1) (α : ℝ)
    (fhat ghat : Fin N → ℂ) :
    pmfhtSpectralConv H b hb hH α fhat ghat =
      ∑ k : Fin N, fhat k • pmfhtSpectralTranslate H b hb hH α k ghat :=
  pmfhtSpectralConv.eq_1 H b hb hH α fhat ghat

/-- Inverse-basis decomposition of the pointwise spatial product `f ⊙ g`:
`f * g = B^{-1/2} ∑_k \hat{f}^{(α)}(k) (F_{M, k}^{(-α)} ⊙ g)`. -/
theorem mul_eq_massMatrixInvSqrtC_sum_pmfhtCol {N : ℕ} {H : Matrix (Fin N) (Fin N) ℝ}
    {b : Fin N → ℝ} (hb : ∀ j, 0 < b j) (hH : Hᵀ * massMatrix b * H = 1) (α : ℝ)
    (f g : Fin N → ℂ) :
    f * g =
      massMatrixInvSqrtC b *ᵥ
        ∑ k : Fin N, pmfhtForward H b hb hH α f k • (pmfhtCol H b hb hH (-α) k * g) := by
  conv_lhs => rw [← pmfhtInverse_pmfhtForward hb hH α f]
  rw [pmfhtInverse_def, pmfhtMatrix_mulVec_eq_sum_pmfhtCol, massMatrixInvSqrtC_mulVec_mul]
  congr 1
  ext n
  simp only [Pi.mul_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_mul]
  exact Finset.sum_congr rfl fun k _ ↦ mul_assoc _ _ _

/-- Spectral fractional convolution of `\hat{f}^{(α)}` and `\hat{g}^{(α)}` equals the forward
fractional harmonic transform of the pointwise spatial product `f ⊙ g`. -/
theorem pmfhtSpectralConv_pmfhtForward {N : ℕ} {H : Matrix (Fin N) (Fin N) ℝ}
    {b : Fin N → ℝ} (hb : ∀ j, 0 < b j) (hH : Hᵀ * massMatrix b * H = 1) (α : ℝ)
    (f g : Fin N → ℂ) :
    pmfhtSpectralConv H b hb hH α
        (pmfhtForward H b hb hH α f) (pmfhtForward H b hb hH α g) =
      pmfhtForward H b hb hH α (f * g) := by
  symm
  calc pmfhtForward H b hb hH α (f * g)
      = pmfhtMatrix H b hb hH α *ᵥ
          (massMatrixSqrtC b *ᵥ
            (massMatrixInvSqrtC b *ᵥ
              ∑ k : Fin N,
                pmfhtForward H b hb hH α f k • (pmfhtCol H b hb hH (-α) k * g))) := by
          rw [pmfhtForward_def, mul_eq_massMatrixInvSqrtC_sum_pmfhtCol hb hH α f g]
    _ = pmfhtMatrix H b hb hH α *ᵥ
          ∑ k : Fin N,
            pmfhtForward H b hb hH α f k • (pmfhtCol H b hb hH (-α) k * g) := by
          rw [Matrix.mulVec_mulVec
            (∑ k : Fin N, pmfhtForward H b hb hH α f k • (pmfhtCol H b hb hH (-α) k * g)),
            massMatrixSqrtC_mul_massMatrixInvSqrtC hb, Matrix.one_mulVec]
    _ = ∑ k : Fin N,
          pmfhtForward H b hb hH α f k •
            (pmfhtMatrix H b hb hH α *ᵥ (pmfhtCol H b hb hH (-α) k * g)) := by
          rw [Matrix.mulVec_sum]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [Matrix.mulVec_smul]
    _ = pmfhtSpectralConv H b hb hH α
          (pmfhtForward H b hb hH α f) (pmfhtForward H b hb hH α g) := by
          rw [pmfhtSpectralConv_def]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [pmfhtSpectralTranslate_pmfhtForward]

/-- Closed-form representation of spectral fractional convolution on arbitrary spectra via spatial
pointwise multiplication of their inverse transforms. -/
theorem pmfhtSpectralConv_eq_pmfhtForward_mul {N : ℕ} {H : Matrix (Fin N) (Fin N) ℝ}
    {b : Fin N → ℝ} (hb : ∀ j, 0 < b j) (hH : Hᵀ * massMatrix b * H = 1) (α : ℝ)
    (fhat ghat : Fin N → ℂ) :
    pmfhtSpectralConv H b hb hH α fhat ghat =
      pmfhtForward H b hb hH α
        (pmfhtInverse H b hb hH α fhat * pmfhtInverse H b hb hH α ghat) := by
  conv_lhs =>
    rw [← pmfhtForward_pmfhtInverse hb hH α fhat, ← pmfhtForward_pmfhtInverse hb hH α ghat]
  exact pmfhtSpectralConv_pmfhtForward hb hH α _ _

/-- Commutativity of spectral fractional convolution. -/
theorem pmfhtSpectralConv_comm {N : ℕ} {H : Matrix (Fin N) (Fin N) ℝ} {b : Fin N → ℝ}
    (hb : ∀ j, 0 < b j) (hH : Hᵀ * massMatrix b * H = 1) (α : ℝ) (fhat ghat : Fin N → ℂ) :
    pmfhtSpectralConv H b hb hH α fhat ghat =
      pmfhtSpectralConv H b hb hH α ghat fhat := by
  rw [pmfhtSpectralConv_eq_pmfhtForward_mul, pmfhtSpectralConv_eq_pmfhtForward_mul, mul_comm]

end DualConvolution

/-! ### 4. Manifold Fractional Cross-Correlation and Power Spectral Density -/

section CrossCorrelation

/-- Conjugate generalized fractional translation `T_{-i}^{(α)} g` modulating the spectrum of `g`
by the complex conjugate of the `i`-th impulse spectrum. -/
def pmfhtConjTranslate {N : ℕ} (H : Matrix (Fin N) (Fin N) ℝ) (b : Fin N → ℝ)
    (hb : ∀ j, 0 < b j) (hH : Hᵀ * massMatrix b * H = 1) (α : ℝ) (i : Fin N)
    (g : Fin N → ℂ) : Fin N → ℂ :=
  pmfhtInverse H b hb hH α
    (pmfhtForward H b hb hH α g * star (pmfhtForward H b hb hH α (impulseVec i)))

theorem pmfhtConjTranslate_def {N : ℕ} (H : Matrix (Fin N) (Fin N) ℝ) (b : Fin N → ℝ)
    (hb : ∀ j, 0 < b j) (hH : Hᵀ * massMatrix b * H = 1) (α : ℝ) (i : Fin N)
    (g : Fin N → ℂ) :
    pmfhtConjTranslate H b hb hH α i g =
      pmfhtInverse H b hb hH α
        (pmfhtForward H b hb hH α g * star (pmfhtForward H b hb hH α (impulseVec i))) :=
  pmfhtConjTranslate.eq_1 H b hb hH α i g

/-- Complex conjugate of the unit impulse spectrum:
`\overline{\hat{δ}_i^{(α)}} = \overline{√(b_i)} \overline{F_{M, i}^{(α)}}`. -/
theorem star_pmfhtForward_impulseVec {N : ℕ} {H : Matrix (Fin N) (Fin N) ℝ} {b : Fin N → ℝ}
    (hb : ∀ j, 0 < b j) (hH : Hᵀ * massMatrix b * H = 1) (α : ℝ) (i : Fin N) :
    star (pmfhtForward H b hb hH α (impulseVec i)) =
      star (Real.sqrt (b i) : ℂ) • star (pmfhtCol H b hb hH α i) := by
  rw [pmfhtForward_impulseVec, star_smul]

/-- Explicit conjugated-column representation of `pmfhtConjTranslate`. -/
theorem pmfhtConjTranslate_eq {N : ℕ} {H : Matrix (Fin N) (Fin N) ℝ} {b : Fin N → ℝ}
    (hb : ∀ j, 0 < b j) (hH : Hᵀ * massMatrix b * H = 1) (α : ℝ) (i : Fin N)
    (g : Fin N → ℂ) :
    pmfhtConjTranslate H b hb hH α i g =
      pmfhtInverse H b hb hH α
        (pmfhtForward H b hb hH α g *
          (star (Real.sqrt (b i) : ℂ) • star (pmfhtCol H b hb hH α i))) := by
  rw [pmfhtConjTranslate_def, star_pmfhtForward_impulseVec]

/-- Forward fractional harmonic transform of a conjugate generalized translation. -/
@[simp]
theorem pmfhtForward_pmfhtConjTranslate {N : ℕ} {H : Matrix (Fin N) (Fin N) ℝ} {b : Fin N → ℝ}
    (hb : ∀ j, 0 < b j) (hH : Hᵀ * massMatrix b * H = 1) (α : ℝ) (i : Fin N)
    (g : Fin N → ℂ) :
    pmfhtForward H b hb hH α (pmfhtConjTranslate H b hb hH α i g) =
      pmfhtForward H b hb hH α g * star (pmfhtForward H b hb hH α (impulseVec i)) := by
  rw [pmfhtConjTranslate_def, pmfhtForward_pmfhtInverse]

/-- Manifold fractional cross-correlation `f ⋆_α g` defined spatially as the conjugate-weighted
linear combination `∑_i \overline{f(i)} (T_{-i}^{(α)} g)`. -/
def pmfhtCrossCorr {N : ℕ} (H : Matrix (Fin N) (Fin N) ℝ) (b : Fin N → ℝ)
    (hb : ∀ j, 0 < b j) (hH : Hᵀ * massMatrix b * H = 1) (α : ℝ)
    (f g : Fin N → ℂ) : Fin N → ℂ :=
  ∑ i : Fin N, star (f i) • pmfhtConjTranslate H b hb hH α i g

theorem pmfhtCrossCorr_def {N : ℕ} (H : Matrix (Fin N) (Fin N) ℝ) (b : Fin N → ℝ)
    (hb : ∀ j, 0 < b j) (hH : Hᵀ * massMatrix b * H = 1) (α : ℝ)
    (f g : Fin N → ℂ) :
    pmfhtCrossCorr H b hb hH α f g =
      ∑ i : Fin N, star (f i) • pmfhtConjTranslate H b hb hH α i g :=
  pmfhtCrossCorr.eq_1 H b hb hH α f g

/-- Conjugated column expansion of the forward fractional harmonic transform:
`\overline{\hat{f}^{(α)}} = ∑_i \overline{f(i)} \overline{√(b_i)} \overline{F_{M, i}^{(α)}}`. -/
theorem star_pmfhtForward_eq_sum_pmfhtCol {N : ℕ} {H : Matrix (Fin N) (Fin N) ℝ} {b : Fin N → ℝ}
    (hb : ∀ j, 0 < b j) (hH : Hᵀ * massMatrix b * H = 1) (α : ℝ) (f : Fin N → ℂ) :
    ∑ i : Fin N,
        star (f i) • (star (Real.sqrt (b i) : ℂ) • star (pmfhtCol H b hb hH α i)) =
      star (pmfhtForward H b hb hH α f) := by
  rw [← pmfhtForward_eq_sum_pmfhtCol hb hH α f, star_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [star_smul, star_smul]

/-- Fractional harmonic transform of the manifold cross-correlation equals the Hadamard product
of the conjugated spectrum `\overline{\hat{f}^{(α)}}` and `\hat{g}^{(α)}`. -/
theorem pmfhtForward_pmfhtCrossCorr {N : ℕ} {H : Matrix (Fin N) (Fin N) ℝ} {b : Fin N → ℝ}
    (hb : ∀ j, 0 < b j) (hH : Hᵀ * massMatrix b * H = 1) (α : ℝ) (f g : Fin N → ℂ) :
    pmfhtForward H b hb hH α (pmfhtCrossCorr H b hb hH α f g) =
      star (pmfhtForward H b hb hH α f) * pmfhtForward H b hb hH α g := by
  calc pmfhtForward H b hb hH α (pmfhtCrossCorr H b hb hH α f g)
      = ∑ i : Fin N,
          star (f i) • (pmfhtForward H b hb hH α g *
            (star (Real.sqrt (b i) : ℂ) • star (pmfhtCol H b hb hH α i))) := by
          rw [pmfhtCrossCorr_def, pmfhtForward_sum]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [pmfhtForward_smul, pmfhtForward_pmfhtConjTranslate, star_pmfhtForward_impulseVec]
    _ = pmfhtForward H b hb hH α g *
          ∑ i : Fin N,
            star (f i) • (star (Real.sqrt (b i) : ℂ) • star (pmfhtCol H b hb hH α i)) := by
          ext ℓ
          simp only [Finset.sum_apply, Pi.smul_apply, Pi.mul_apply, smul_eq_mul, Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          ring
    _ = pmfhtForward H b hb hH α g * star (pmfhtForward H b hb hH α f) := by
          rw [star_pmfhtForward_eq_sum_pmfhtCol]
    _ = star (pmfhtForward H b hb hH α f) * pmfhtForward H b hb hH α g :=
          mul_comm _ _

/-- Inverse-transform representation of manifold fractional cross-correlation. -/
theorem pmfhtCrossCorr_eq_pmfhtInverse {N : ℕ} {H : Matrix (Fin N) (Fin N) ℝ} {b : Fin N → ℝ}
    (hb : ∀ j, 0 < b j) (hH : Hᵀ * massMatrix b * H = 1) (α : ℝ) (f g : Fin N → ℂ) :
    pmfhtCrossCorr H b hb hH α f g =
      pmfhtInverse H b hb hH α
        (star (pmfhtForward H b hb hH α f) * pmfhtForward H b hb hH α g) := by
  rw [← pmfhtInverse_pmfhtForward hb hH α (pmfhtCrossCorr H b hb hH α f g),
    pmfhtForward_pmfhtCrossCorr]

/-- Fractional harmonic spectrum of the manifold auto-correlation `f ⋆_α f` equals the spectral
power density `‖\hat{f}^{(α)}(ℓ)‖²` at every frequency `ℓ`. -/
theorem pmfhtForward_pmfhtCrossCorr_self {N : ℕ} {H : Matrix (Fin N) (Fin N) ℝ} {b : Fin N → ℝ}
    (hb : ∀ j, 0 < b j) (hH : Hᵀ * massMatrix b * H = 1) (α : ℝ) (f : Fin N → ℂ)
    (ℓ : Fin N) :
    pmfhtForward H b hb hH α (pmfhtCrossCorr H b hb hH α f f) ℓ =
      ((‖pmfhtForward H b hb hH α f ℓ‖ ^ 2 : ℝ) : ℂ) := by
  rw [pmfhtForward_pmfhtCrossCorr, Pi.mul_apply, Pi.star_apply, mul_comm, Complex.star_def,
    Complex.mul_conj, Complex.normSq_eq_norm_sq]

end CrossCorrelation

/-! ### 5. Non-Degenerate 3D Point Cloud Witness -/

section ConcreteWitness

/-- Non-degenerate 3-point cloud in `ℝ³` with pairwise distinct, non-collinear vertices
`(0, 0, 0)`, `(1, 0, 0)`, and `(0, 1, 1)`. -/
def convWitnessCloud : Fin 3 → EuclideanSpace ℝ (Fin 3) :=
  ![WithLp.toLp 2 ![0, 0, 0], WithLp.toLp 2 ![1, 0, 0], WithLp.toLp 2 ![0, 1, 1]]

/-- Non-uniform positive Voronoi mass weights `(1, 2, 3)` on the 3-point cloud witness. -/
def convWitnessWeights : Fin 3 → ℝ :=
  ![1, 2, 3]

theorem convWitnessWeights_pos : ∀ i : Fin 3, 0 < convWitnessWeights i := by
  intro i
  fin_cases i <;> norm_num [convWitnessWeights]

/-- Pairwise distinctness of the three 3D points in `convWitnessCloud`. -/
theorem convWitnessCloud_injective : Function.Injective convWitnessCloud := by
  intro i j hij
  have h0 := congrFun (congrArg WithLp.ofLp hij) 0
  have h1 := congrFun (congrArg WithLp.ofLp hij) 1
  fin_cases i <;> fin_cases j <;>
    solve | rfl | (exfalso; norm_num [convWitnessCloud] at h0) |
      (exfalso; norm_num [convWitnessCloud] at h1)

/-- Manifold harmonic basis matrix `H = pmhbMatrix P b 1` on the concrete 3D point cloud. -/
def convWitnessMatrix : Matrix (Fin 3) (Fin 3) ℝ :=
  pmhbMatrix convWitnessCloud convWitnessWeights 1

theorem convWitnessMatrix_orth :
    convWitnessMatrixᵀ * massMatrix convWitnessWeights * convWitnessMatrix = 1 :=
  pmhbMatrix_orthogonality convWitnessCloud convWitnessWeights_pos 1

/-- Joint instantiation of manifold fractional convolution, spectral fractional convolution, and
manifold fractional cross-correlation on the non-degenerate 3D point cloud witness. -/
theorem convWitness_theorems (α : ℝ) (f g : Fin 3 → ℂ) :
    let F := pmfhtForward convWitnessMatrix convWitnessWeights convWitnessWeights_pos
      convWitnessMatrix_orth α
    F (pmfhtConv convWitnessMatrix convWitnessWeights convWitnessWeights_pos
        convWitnessMatrix_orth α f g) = F f * F g ∧
    pmfhtSpectralConv convWitnessMatrix convWitnessWeights convWitnessWeights_pos
        convWitnessMatrix_orth α (F f) (F g) = F (f * g) ∧
    F (pmfhtCrossCorr convWitnessMatrix convWitnessWeights convWitnessWeights_pos
        convWitnessMatrix_orth α f g) = star (F f) * F g :=
  ⟨pmfhtForward_pmfhtConv convWitnessWeights_pos convWitnessMatrix_orth α f g,
   pmfhtSpectralConv_pmfhtForward convWitnessWeights_pos convWitnessMatrix_orth α f g,
   pmfhtForward_pmfhtCrossCorr convWitnessWeights_pos convWitnessMatrix_orth α f g⟩

end ConcreteWitness

end Papers.arxiv_2605_00042
