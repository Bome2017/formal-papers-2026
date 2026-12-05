module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shubin Fu, "A Fully Matrix-Free Three-Grid
   Preconditioner for the Time-Harmonic Maxwell Equations at Extreme Scale", arXiv:2608.22903
   (v1), https://arxiv.org/abs/2608.22903v1. Original paper copyright (c) 2026 Shubin Fu, licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.LinearAlgebra.Preconditioning
public import Papers.arxiv_2608_22903.HarmonicTransferLFA

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Gauss Galerkin Identity, Blended Non-Galerkin Proof, and Idealized Two-Grid Symbol

This module continues Section 4.2 of Shubin Fu's paper
(`arXiv:2608.22903v1`) under standard Lean axioms, building on `HarmonicTransferLFA`:

1. **Exact Gauss Galerkin identity**: At standard
   two-point Gauss quadrature ($\tau = 0$),
   $\widehat{\bm R}_h \widehat{\bm M}_h \widehat{\bm P}_h = \widehat M_{2h}(2\bm\theta)$,
   $\widehat{\bm R}_h \widehat{\bm C}_h \widehat{\bm P}_h = \widehat C_{2h}(2\bm\theta)$, and
   $\widehat{\bm R}_h \widehat{\bm A}_h^\sigma \widehat{\bm P}_h =
   \widehat A_{2h}^\sigma(2\bm\theta)$ for every shift $\sigma \in \mathbb{R}$.
2. **Non-Galerkin blended rediscretization**: At optimal blending ($\tau = 1/2$) and
   $\bm\theta = (\pi/2, 0, 0)$, the Galerkin product differs strictly from the rediscretized
   blended coarse operator $\widehat A_{2h}(2\bm\theta)$ for all $h \ne 0$, $k_0 \ne 0$.
3. **Idealized two-grid error symbol**: Stationary two-grid
   preconditioner symbol `harmonicTwoGridPrecondInvSymbol`, error symbol
   `harmonicTwoGridErrorSymbol`, factorization
   $\widehat{\mathcal{E}}_h^{\mathrm{TG}} = I_{24} - \widehat\Phi_h^{-1} \widehat{\bm A}_h$,
   left/right preconditioned spectrum equality, global Fourier-basis action
   $\Phi_h^{-1} F = F \widehat\Phi_h^{-1}$, and an intended-domain $4^3 \leftarrow 2^3$ witness.

## Main declarations

- `gauss_galerkin_mass_symbol`, `gauss_galerkin_curlCurl_symbol`, `gauss_galerkin_maxwell_symbol`,
  `blended_half_galerkin_ne_rediscretized`
- `harmonicJacobiSweepSymbol`, `harmonicJacobiApproxInvSymbol`, `harmonicTwoGridErrorSymbol`,
  `harmonicTwoGridPrecondInvSymbol`, `one_sub_harmonicTwoGridPrecondInvSymbol_mul`,
  `spectrum_harmonicTwoGridPrecondInv_eq`, `stationaryTwoGridPrecondInv_mul_edgeHarmonicBasisMat`,
  `exists_twoGridSymbolLFA_witness`

## Source correspondence

- `maxwell3g.tex` (`arXiv:2608.22903v1`), Section 4.2
  (`\label{sec:lfa-harmonic-correction}`, lines 763--817: `\label{eq:lfa-gauss-galerkin-identity}`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2608_22903

open Complex Matrix Electromagnetism
open scoped Matrix

/-! ### 1. Exact Gauss Galerkin Identity ($\tau = 0$) and Blended Counterexample ($\tau = 1/2$) -/

section GaussGalerkin

private lemma sum_copyFactor_sq (t : ℝ) : (∑ a : Fin 2, copyFactor1D t a ^ 2) = 1 := by
  rw [Fin.sum_univ_two, copyFactor1D_zero, copyFactor1D_one]
  exact Real.cos_sq_add_sin_sq (t / 2)

private lemma gauss_interp_mass_sum (t : ℝ) :
    (∑ a : Fin 2, interpFactor1D t a ^ 2 * oneDimMassSymbol 0 (t + Real.pi * (a.val : ℝ))) =
      oneDimMassSymbol 0 (2 * t) := by
  rw [Fin.sum_univ_two]
  simp only [interpFactor1D_zero, interpFactor1D_one, Fin.val_zero, Fin.val_one, Nat.cast_zero,
    Nat.cast_one, mul_zero, add_zero, mul_one, oneDimMassSymbol_def, blendCoeffA_zero,
    blendCoeffB_zero, Real.cos_add_pi]
  have hc2 : Real.cos t = 2 * Real.cos (t / 2) ^ 2 - 1 := by
    have h := Real.cos_two_mul (t / 2); rwa [show 2 * (t / 2) = t by ring] at h
  have hs2 : Real.sin (t / 2) ^ 2 = 1 - Real.cos (t / 2) ^ 2 := by
    linarith [Real.cos_sq_add_sin_sq (t / 2)]
  have hc2t : Real.cos (2 * t) = 2 * Real.cos t ^ 2 - 1 := Real.cos_two_mul t
  rw [hs2, hc2t, hc2]; ring

private lemma sum_alias_real_factor (g₀ g₁ g₂ : Fin 2 → ℝ) :
    (∑ α : AliasIdx, g₀ α.1 * g₁ α.2.1 * g₂ α.2.2) =
      (∑ a₀ : Fin 2, g₀ a₀) * (∑ a₁ : Fin 2, g₁ a₁) * (∑ a₂ : Fin 2, g₂ a₂) := by
  simp only [Fintype.sum_prod_type, Fin.sum_univ_two]; ring

private lemma harmonicRestriction_mul_blockDiag_mul_prolongation (θ : Fin 3 → ℝ)
    (S : AliasIdx → Mat3C) (r s : Fin 3) :
    (harmonicRestrictionSymbol θ * harmonicBlockDiag S * harmonicProlongationSymbol θ) r s =
      (8 : ℂ) * ∑ α : AliasIdx,
        (edgeTransferEntry θ α r : ℂ) * S α r s * (edgeTransferEntry θ α s : ℂ) := by
  rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.mul_sum]
  refine Finset.sum_congr rfl fun α _ ↦ ?_
  rw [Finset.sum_eq_single s]
  · rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_eq_single α]
    · rw [Finset.sum_eq_single r]
      · simp [harmonicRestrictionSymbol_apply, harmonicBlockDiag_apply,
          harmonicProlongationSymbol_apply]; ring
      · intro u _ hur; simp [harmonicRestrictionSymbol_apply, hur]
      · intro hm; exact (hm (Finset.mem_univ r)).elim
    · intro β _ hβα
      exact Finset.sum_eq_zero fun u _ ↦ by simp [harmonicBlockDiag_apply, hβα]
    · intro hm; exact (hm (Finset.mem_univ α)).elim
  · intro t _ hts; simp [harmonicProlongationSymbol_apply, hts]
  · intro hm; exact (hm (Finset.mem_univ s)).elim

/-- Exact Gauss mass Galerkin identity at $\tau = 0$:
$\widehat{\bm R}_h(\bm\theta) \widehat{\bm M}_h(\bm\theta) \widehat{\bm P}_h(\bm\theta) =
\widehat M_{2h}(2\bm\theta)$. -/
theorem gauss_galerkin_mass_symbol (h : ℝ) (θ : Fin 3 → ℝ) :
    harmonicRestrictionSymbol θ * harmonicMassSymbol 0 h θ * harmonicProlongationSymbol θ =
      edgeMassSymbol 0 (2 * h) (doubleFreq θ) := by
  ext r s
  rw [harmonicMassSymbol_def, harmonicRestriction_mul_blockDiag_mul_prolongation]
  by_cases hrs : r = s
  · subst hrs
    have hr : r = 0 ∨ r = 1 ∨ r = 2 := by fin_cases r <;> simp
    rcases hr with rfl | rfl | rfl
    · have hsum : (∑ α : AliasIdx, (edgeTransferEntry θ α 0 : ℂ) *
            edgeMassSymbol 0 h (aliasFreq θ α) 0 0 * (edgeTransferEntry θ α 0 : ℂ)) =
          (h ^ 3 : ℂ) * ((∑ α : AliasIdx,
            (copyFactor1D (θ 0) α.1 ^ 2) *
              (interpFactor1D (θ 1) α.2.1 ^ 2 *
                oneDimMassSymbol 0 (θ 1 + Real.pi * (α.2.1.val : ℝ))) *
              (interpFactor1D (θ 2) α.2.2 ^ 2 *
                oneDimMassSymbol 0 (θ 2 + Real.pi * (α.2.2.val : ℝ))) : ℝ) : ℂ) := by
        rw [Complex.ofReal_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun α _ ↦ ?_
        simp only [edgeTransferEntry_zero, edgeMassSymbol_def, edgeMassSymbolDiag_def,
          Matrix.smul_apply, smul_eq_mul, Matrix.diagonal_apply_eq, aliasFreq_def, aliasBit_one,
          aliasBit_two, Matrix.cons_val_zero]
        push_cast; ring
      have hfac := sum_alias_real_factor
        (fun a ↦ copyFactor1D (θ 0) a ^ 2)
        (fun a ↦ interpFactor1D (θ 1) a ^ 2 * oneDimMassSymbol 0 (θ 1 + Real.pi * (a.val : ℝ)))
        (fun a ↦ interpFactor1D (θ 2) a ^ 2 * oneDimMassSymbol 0 (θ 2 + Real.pi * (a.val : ℝ)))
      rw [hsum, hfac, sum_copyFactor_sq, gauss_interp_mass_sum, gauss_interp_mass_sum]
      simp only [edgeMassSymbol_def, edgeMassSymbolDiag_def, Matrix.smul_apply, smul_eq_mul,
        Matrix.diagonal_apply_eq, doubleFreq_def, Matrix.cons_val_zero]
      push_cast; ring
    · have hsum : (∑ α : AliasIdx, (edgeTransferEntry θ α 1 : ℂ) *
            edgeMassSymbol 0 h (aliasFreq θ α) 1 1 * (edgeTransferEntry θ α 1 : ℂ)) =
          (h ^ 3 : ℂ) * ((∑ α : AliasIdx,
            (interpFactor1D (θ 0) α.1 ^ 2 *
                oneDimMassSymbol 0 (θ 0 + Real.pi * (α.1.val : ℝ))) *
              (copyFactor1D (θ 1) α.2.1 ^ 2) *
              (interpFactor1D (θ 2) α.2.2 ^ 2 *
                oneDimMassSymbol 0 (θ 2 + Real.pi * (α.2.2.val : ℝ))) : ℝ) : ℂ) := by
        rw [Complex.ofReal_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun α _ ↦ ?_
        simp only [edgeTransferEntry_one, edgeMassSymbol_def, edgeMassSymbolDiag_def,
          Matrix.smul_apply, smul_eq_mul, Matrix.diagonal_apply_eq, aliasFreq_def, aliasBit_zero,
          aliasBit_two, Matrix.cons_val_one, Matrix.cons_val_zero]
        push_cast; ring
      have hfac := sum_alias_real_factor
        (fun a ↦ interpFactor1D (θ 0) a ^ 2 * oneDimMassSymbol 0 (θ 0 + Real.pi * (a.val : ℝ)))
        (fun a ↦ copyFactor1D (θ 1) a ^ 2)
        (fun a ↦ interpFactor1D (θ 2) a ^ 2 * oneDimMassSymbol 0 (θ 2 + Real.pi * (a.val : ℝ)))
      rw [hsum, hfac, gauss_interp_mass_sum, sum_copyFactor_sq, gauss_interp_mass_sum]
      simp only [edgeMassSymbol_def, edgeMassSymbolDiag_def, Matrix.smul_apply, smul_eq_mul,
        Matrix.diagonal_apply_eq, doubleFreq_def, Matrix.cons_val_one, Matrix.cons_val_zero]
      push_cast; ring
    · have hsum : (∑ α : AliasIdx, (edgeTransferEntry θ α 2 : ℂ) *
            edgeMassSymbol 0 h (aliasFreq θ α) 2 2 * (edgeTransferEntry θ α 2 : ℂ)) =
          (h ^ 3 : ℂ) * ((∑ α : AliasIdx,
            (interpFactor1D (θ 0) α.1 ^ 2 *
                oneDimMassSymbol 0 (θ 0 + Real.pi * (α.1.val : ℝ))) *
              (interpFactor1D (θ 1) α.2.1 ^ 2 *
                oneDimMassSymbol 0 (θ 1 + Real.pi * (α.2.1.val : ℝ))) *
              (copyFactor1D (θ 2) α.2.2 ^ 2) : ℝ) : ℂ) := by
        rw [Complex.ofReal_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun α _ ↦ ?_
        simp only [edgeTransferEntry_two, edgeMassSymbol_def, edgeMassSymbolDiag_def,
          Matrix.smul_apply, smul_eq_mul, Matrix.diagonal_apply_eq, aliasFreq_def, aliasBit_zero,
          aliasBit_one, Matrix.cons_val]
        push_cast; ring
      have hfac := sum_alias_real_factor
        (fun a ↦ interpFactor1D (θ 0) a ^ 2 * oneDimMassSymbol 0 (θ 0 + Real.pi * (a.val : ℝ)))
        (fun a ↦ interpFactor1D (θ 1) a ^ 2 * oneDimMassSymbol 0 (θ 1 + Real.pi * (a.val : ℝ)))
        (fun a ↦ copyFactor1D (θ 2) a ^ 2)
      rw [hsum, hfac, gauss_interp_mass_sum, gauss_interp_mass_sum, sum_copyFactor_sq]
      simp only [edgeMassSymbol_def, edgeMassSymbolDiag_def, Matrix.smul_apply, smul_eq_mul,
        Matrix.diagonal_apply_eq, doubleFreq_def, Matrix.cons_val]
      push_cast; ring
  · have hzero : (∑ α : AliasIdx, (edgeTransferEntry θ α r : ℂ) *
        edgeMassSymbol 0 h (aliasFreq θ α) r s * (edgeTransferEntry θ α s : ℂ)) = 0 :=
      Finset.sum_eq_zero fun α _ ↦ by
        simp [edgeMassSymbol_def, edgeMassSymbolDiag_def, Matrix.diagonal_apply_ne _ hrs]
    rw [hzero, mul_zero]
    simp [edgeMassSymbol_def, edgeMassSymbolDiag_def, Matrix.diagonal_apply_ne _ hrs]

private lemma curlSymbol_alias_mul_interp (t : ℝ) (a : Fin 2) :
    curlSymbol (t + Real.pi * (a.val : ℝ)) * (interpFactor1D t a : ℂ) =
      (1 / 2 : ℂ) * curlSymbol (2 * t) * (copyFactor1D t a : ℂ) := by
  have hsin_double : Real.sin t = 2 * Real.sin (t / 2) * Real.cos (t / 2) := by
    have h := Real.sin_two_mul (t / 2); rwa [show 2 * (t / 2) = t by ring] at h
  have hdiv : 2 * t / 2 = t := by ring
  have ha : a = 0 ∨ a = 1 := by fin_cases a <;> simp
  rcases ha with rfl | rfl
  · simp only [Fin.val_zero, Nat.cast_zero, mul_zero, add_zero, interpFactor1D_zero,
      copyFactor1D_zero, curlSymbol_def, hdiv, hsin_double]
    push_cast; ring
  · simp only [Fin.val_one, Nat.cast_one, mul_one, interpFactor1D_one, copyFactor1D_one,
      curlSymbol_def, hdiv, hsin_double]
    have hsp : Real.sin ((t + Real.pi) / 2) = Real.cos (t / 2) := by
      rw [show (t + Real.pi) / 2 = t / 2 + Real.pi / 2 by ring, Real.sin_add_pi_div_two]
    rw [hsp]; push_cast; ring

/-- Unsigned face-transfer weight $f_d^{\bm\alpha}(\bm\theta)$ commuting the discrete curl symbol
across harmonic prolongation. -/
private noncomputable def faceTransferFactor (θ : Fin 3 → ℝ) (α : AliasIdx) (d : Fin 3) : ℝ :=
  if d = 0 then
    interpFactor1D (θ 0) α.1 * copyFactor1D (θ 1) α.2.1 * copyFactor1D (θ 2) α.2.2
  else if d = 1 then
    copyFactor1D (θ 0) α.1 * interpFactor1D (θ 1) α.2.1 * copyFactor1D (θ 2) α.2.2
  else
    copyFactor1D (θ 0) α.1 * copyFactor1D (θ 1) α.2.1 * interpFactor1D (θ 2) α.2.2

private lemma curlSymbolMatrix_alias_entry (θ : Fin 3 → ℝ) (α : AliasIdx) (d s : Fin 3) :
    curlSymbolMatrix (aliasFreq θ α) d s * (edgeTransferEntry θ α s : ℂ) =
      (1 / 2 : ℂ) * (faceTransferFactor θ α d : ℂ) * curlSymbolMatrix (doubleFreq θ) d s := by
  have h1 := curlSymbol_alias_mul_interp (θ 0) α.1
  have h2 := curlSymbol_alias_mul_interp (θ 1) α.2.1
  have h3 := curlSymbol_alias_mul_interp (θ 2) α.2.2
  have hd : d = 0 ∨ d = 1 ∨ d = 2 := by fin_cases d <;> simp
  have hsd : s = 0 ∨ s = 1 ∨ s = 2 := by fin_cases s <;> simp
  rcases hd with rfl | rfl | rfl <;> rcases hsd with rfl | rfl | rfl
  · simp [curlSymbolMatrix_def]
  · simp only [curlSymbolMatrix_def, edgeTransferEntry_one, faceTransferFactor, aliasFreq_def,
      aliasBit_two, doubleFreq_def, Matrix.cons_val_zero, Matrix.cons_val_one, ↓reduceIte,
      neg_mul, mul_neg]
    push_cast
    linear_combination -(interpFactor1D (θ 0) α.1 : ℂ) * (copyFactor1D (θ 1) α.2.1 : ℂ) * h3
  · simp only [curlSymbolMatrix_def, edgeTransferEntry_two, faceTransferFactor, aliasFreq_def,
      aliasBit_one, doubleFreq_def, Matrix.cons_val_zero, Matrix.cons_val, ↓reduceIte]
    push_cast
    linear_combination (interpFactor1D (θ 0) α.1 : ℂ) * (copyFactor1D (θ 2) α.2.2 : ℂ) * h2
  · simp only [curlSymbolMatrix_def, edgeTransferEntry_zero, faceTransferFactor, aliasFreq_def,
      aliasBit_two, doubleFreq_def, Matrix.cons_val_zero, Matrix.cons_val_one,
      show (1 : Fin 3) ≠ 0 by decide, ↓reduceIte]
    push_cast
    linear_combination (copyFactor1D (θ 0) α.1 : ℂ) * (interpFactor1D (θ 1) α.2.1 : ℂ) * h3
  · simp [curlSymbolMatrix_def]
  · simp only [curlSymbolMatrix_def, edgeTransferEntry_two, faceTransferFactor, aliasFreq_def,
      aliasBit_zero, doubleFreq_def, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      show (1 : Fin 3) ≠ 0 by decide, ↓reduceIte, neg_mul, mul_neg]
    push_cast
    linear_combination -(interpFactor1D (θ 1) α.2.1 : ℂ) * (copyFactor1D (θ 2) α.2.2 : ℂ) * h1
  · simp only [curlSymbolMatrix_def, edgeTransferEntry_zero, faceTransferFactor, aliasFreq_def,
      aliasBit_one, doubleFreq_def, Matrix.cons_val_zero, Matrix.cons_val,
      show (2 : Fin 3) ≠ 0 by decide, show (2 : Fin 3) ≠ 1 by decide, ↓reduceIte, neg_mul, mul_neg]
    push_cast
    linear_combination -(copyFactor1D (θ 0) α.1 : ℂ) * (interpFactor1D (θ 2) α.2.2 : ℂ) * h2
  · simp only [curlSymbolMatrix_def, edgeTransferEntry_one, faceTransferFactor, aliasFreq_def,
      aliasBit_zero, doubleFreq_def, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      show (2 : Fin 3) ≠ 0 by decide, show (2 : Fin 3) ≠ 1 by decide, ↓reduceIte]
    push_cast
    linear_combination (copyFactor1D (θ 1) α.2.1 : ℂ) * (interpFactor1D (θ 2) α.2.2 : ℂ) * h1
  · simp [curlSymbolMatrix_def]

/-- Exact Gauss curl--curl Galerkin identity at $\tau = 0$:
$\widehat{\bm R}_h(\bm\theta) \widehat{\bm C}_h(\bm\theta) \widehat{\bm P}_h(\bm\theta) =
\widehat C_{2h}(2\bm\theta)$. -/
theorem gauss_galerkin_curlCurl_symbol (h : ℝ) (θ : Fin 3 → ℝ) :
    harmonicRestrictionSymbol θ * harmonicCurlCurlSymbol 0 h θ * harmonicProlongationSymbol θ =
      edgeCurlCurlSymbol 0 (2 * h) (doubleFreq θ) := by
  ext r s
  rw [harmonicCurlCurlSymbol_def, harmonicRestriction_mul_blockDiag_mul_prolongation]
  have hRHS : edgeCurlCurlSymbol 0 (2 * h) (doubleFreq θ) r s =
      ((2 * h : ℝ) : ℂ) * ∑ d : Fin 3,
        (curlSymbolMatrix (doubleFreq θ))ᴴ r d * (oneDimMassSymbol 0 (2 * θ d) : ℂ) *
          curlSymbolMatrix (doubleFreq θ) d s := by
    rw [edgeCurlCurlSymbol_def, Matrix.smul_apply, smul_eq_mul, Matrix.mul_assoc, Matrix.mul_apply]
    congr 1; refine Finset.sum_congr rfl fun d _ ↦ ?_
    rw [faceMassSymbol_def, Matrix.diagonal_mul, doubleFreq_def]; ring
  have hterm : ∀ α : AliasIdx,
      (edgeTransferEntry θ α r : ℂ) * edgeCurlCurlSymbol 0 h (aliasFreq θ α) r s *
        (edgeTransferEntry θ α s : ℂ) =
      (h : ℂ) * (1 / 4 : ℂ) * ∑ d : Fin 3,
        ((faceTransferFactor θ α d ^ 2 * oneDimMassSymbol 0 (aliasFreq θ α d) : ℝ) : ℂ) *
          ((curlSymbolMatrix (doubleFreq θ))ᴴ r d * curlSymbolMatrix (doubleFreq θ) d s) := by
    intro α
    rw [edgeCurlCurlSymbol_def, Matrix.smul_apply, smul_eq_mul, Matrix.mul_assoc, Matrix.mul_apply,
      Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun d _ ↦ ?_
    rw [faceMassSymbol_def, Matrix.diagonal_mul]
    have hc_s := curlSymbolMatrix_alias_entry θ α d s
    have hc_r : (edgeTransferEntry θ α r : ℂ) * (curlSymbolMatrix (aliasFreq θ α))ᴴ r d =
        (1 / 2 : ℂ) * (faceTransferFactor θ α d : ℂ) *
          (curlSymbolMatrix (doubleFreq θ))ᴴ r d := by
      have hstar := congrArg star (curlSymbolMatrix_alias_entry θ α d r)
      simp only [star_mul', Complex.star_def, Complex.conj_ofReal, star_div₀, star_one,
        star_ofNat] at hstar
      rw [Matrix.conjTranspose_apply, Matrix.conjTranspose_apply]
      simpa [mul_comm, mul_left_comm, mul_assoc] using hstar
    calc (edgeTransferEntry θ α r : ℂ) *
            ((h : ℂ) * ((curlSymbolMatrix (aliasFreq θ α))ᴴ r d *
              ((oneDimMassSymbol 0 (aliasFreq θ α d) : ℂ) *
                curlSymbolMatrix (aliasFreq θ α) d s))) *
            (edgeTransferEntry θ α s : ℂ)
        = (h : ℂ) * (oneDimMassSymbol 0 (aliasFreq θ α d) : ℂ) *
            ((edgeTransferEntry θ α r : ℂ) * (curlSymbolMatrix (aliasFreq θ α))ᴴ r d) *
            (curlSymbolMatrix (aliasFreq θ α) d s * (edgeTransferEntry θ α s : ℂ)) := by ring
      _ = (h : ℂ) * (oneDimMassSymbol 0 (aliasFreq θ α d) : ℂ) *
            ((1 / 2 : ℂ) * (faceTransferFactor θ α d : ℂ) *
              (curlSymbolMatrix (doubleFreq θ))ᴴ r d) *
            ((1 / 2 : ℂ) * (faceTransferFactor θ α d : ℂ) *
              curlSymbolMatrix (doubleFreq θ) d s) := by rw [hc_r, hc_s]
      _ = (h : ℂ) * (1 / 4 : ℂ) *
            (((faceTransferFactor θ α d ^ 2 * oneDimMassSymbol 0 (aliasFreq θ α d) : ℝ) : ℂ) *
              ((curlSymbolMatrix (doubleFreq θ))ᴴ r d * curlSymbolMatrix (doubleFreq θ) d s)) := by
          push_cast; ring
  have hface_sum : ∀ d : Fin 3,
      (∑ α : AliasIdx,
        ((faceTransferFactor θ α d ^ 2 * oneDimMassSymbol 0 (aliasFreq θ α d) : ℝ) : ℂ)) =
        (oneDimMassSymbol 0 (2 * θ d) : ℂ) := by
    intro d
    rw [← Complex.ofReal_sum]; congr 1
    have hd : d = 0 ∨ d = 1 ∨ d = 2 := by fin_cases d <;> simp
    rcases hd with rfl | rfl | rfl
    · have heq : (∑ α : AliasIdx, faceTransferFactor θ α 0 ^ 2 *
            oneDimMassSymbol 0 (aliasFreq θ α 0)) =
          ∑ α : AliasIdx,
            (interpFactor1D (θ 0) α.1 ^ 2 * oneDimMassSymbol 0 (θ 0 + Real.pi * (α.1.val : ℝ))) *
              (copyFactor1D (θ 1) α.2.1 ^ 2) * (copyFactor1D (θ 2) α.2.2 ^ 2) := by
        refine Finset.sum_congr rfl fun α _ ↦ ?_
        simp only [faceTransferFactor, aliasFreq_def, aliasBit_zero, ↓reduceIte]; ring
      have hfac := sum_alias_real_factor
        (fun a ↦ interpFactor1D (θ 0) a ^ 2 * oneDimMassSymbol 0 (θ 0 + Real.pi * (a.val : ℝ)))
        (fun a ↦ copyFactor1D (θ 1) a ^ 2) (fun a ↦ copyFactor1D (θ 2) a ^ 2)
      rw [heq, hfac, gauss_interp_mass_sum, sum_copyFactor_sq, sum_copyFactor_sq]; ring
    · have heq : (∑ α : AliasIdx, faceTransferFactor θ α 1 ^ 2 *
            oneDimMassSymbol 0 (aliasFreq θ α 1)) =
          ∑ α : AliasIdx,
            (copyFactor1D (θ 0) α.1 ^ 2) *
              (interpFactor1D (θ 1) α.2.1 ^ 2 *
                oneDimMassSymbol 0 (θ 1 + Real.pi * (α.2.1.val : ℝ))) *
              (copyFactor1D (θ 2) α.2.2 ^ 2) := by
        refine Finset.sum_congr rfl fun α _ ↦ ?_
        simp only [faceTransferFactor, aliasFreq_def, aliasBit_one, show (1 : Fin 3) ≠ 0 by decide,
          ↓reduceIte]; ring
      have hfac := sum_alias_real_factor
        (fun a ↦ copyFactor1D (θ 0) a ^ 2)
        (fun a ↦ interpFactor1D (θ 1) a ^ 2 * oneDimMassSymbol 0 (θ 1 + Real.pi * (a.val : ℝ)))
        (fun a ↦ copyFactor1D (θ 2) a ^ 2)
      rw [heq, hfac, sum_copyFactor_sq, gauss_interp_mass_sum, sum_copyFactor_sq]; ring
    · have heq : (∑ α : AliasIdx, faceTransferFactor θ α 2 ^ 2 *
            oneDimMassSymbol 0 (aliasFreq θ α 2)) =
          ∑ α : AliasIdx,
            (copyFactor1D (θ 0) α.1 ^ 2) * (copyFactor1D (θ 1) α.2.1 ^ 2) *
              (interpFactor1D (θ 2) α.2.2 ^ 2 *
                oneDimMassSymbol 0 (θ 2 + Real.pi * (α.2.2.val : ℝ))) := by
        refine Finset.sum_congr rfl fun α _ ↦ ?_
        simp only [faceTransferFactor, aliasFreq_def, aliasBit_two, show (2 : Fin 3) ≠ 0 by decide,
          show (2 : Fin 3) ≠ 1 by decide, ↓reduceIte]; ring
      have hfac := sum_alias_real_factor
        (fun a ↦ copyFactor1D (θ 0) a ^ 2) (fun a ↦ copyFactor1D (θ 1) a ^ 2)
        (fun a ↦ interpFactor1D (θ 2) a ^ 2 * oneDimMassSymbol 0 (θ 2 + Real.pi * (a.val : ℝ)))
      rw [heq, hfac, sum_copyFactor_sq, sum_copyFactor_sq, gauss_interp_mass_sum]; ring
  rw [hRHS]
  simp_rw [hterm, ← Finset.mul_sum]
  rw [Finset.sum_comm]
  simp_rw [← Finset.sum_mul, hface_sum]
  rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun d _ ↦ ?_
  push_cast; ring

/-- **Exact Gauss Galerkin identity**:
for standard Gauss quadrature ($\tau = 0$) and every shift $\sigma \in \mathbb{R}$,
$\widehat{\bm R}_h(\bm\theta) \widehat{\bm A}_h^\sigma(\bm\theta) \widehat{\bm P}_h(\bm\theta) =
\widehat A_{2h}^\sigma(2\bm\theta)$. -/
theorem gauss_galerkin_maxwell_symbol (h k₀ σ : ℝ) (θ : Fin 3 → ℝ) :
    harmonicRestrictionSymbol θ * harmonicMaxwellSymbol 0 h k₀ σ θ *
        harmonicProlongationSymbol θ =
      edgeMaxwellSymbol 0 (2 * h) k₀ σ (doubleFreq θ) := by
  rw [harmonicMaxwellSymbol_eq, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul,
    gauss_galerkin_curlCurl_symbol h θ, gauss_galerkin_mass_symbol h θ, edgeMaxwellSymbol_def]

/-- **Blended rediscretization is not Galerkin**: at optimal blending $\tau = 1/2$ and frequency
$\bm\theta = (\pi/2, 0, 0)$, the Galerkin product
$\widehat{\bm R}_h \widehat{\bm A}_h \widehat{\bm P}_h$ differs from the rediscretized coarse
operator $\widehat A_{2h}(2\bm\theta)$ whenever $h \ne 0$ and $k_0 \ne 0$. -/
theorem blended_half_galerkin_ne_rediscretized {h k₀ : ℝ} (hh : h ≠ 0) (hk₀ : k₀ ≠ 0) :
    let θ : Fin 3 → ℝ := ![Real.pi / 2, 0, 0]
    harmonicRestrictionSymbol θ * harmonicMaxwellSymbol (1 / 2) h k₀ 0 θ *
        harmonicProlongationSymbol θ ≠
      edgeMaxwellSymbol (1 / 2) (2 * h) k₀ 0 (doubleFreq θ) := by
  intro θ heq
  have hc0 : Real.cos (θ 0 / 2) ^ 2 = 1 / 2 := by
    rw [show θ 0 / 2 = Real.pi / 4 by simp [θ]; ring, Real.cos_pi_div_four, div_pow,
      Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]; norm_num
  have hs0 : Real.sin (θ 0 / 2) ^ 2 = 1 / 2 := by
    rw [show θ 0 / 2 = Real.pi / 4 by simp [θ]; ring, Real.sin_pi_div_four, div_pow,
      Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]; norm_num
  have hq0_0 : oneDimMassSymbol (1 / 2) (θ 0) = 5 / 6 := by
    rw [oneDimMassSymbol_half, show θ 0 = Real.pi / 2 from rfl, Real.cos_pi_div_two]; norm_num
  have hq0_1 : oneDimMassSymbol (1 / 2) (θ 0 + Real.pi) = 5 / 6 := by
    rw [oneDimMassSymbol_half, Real.cos_add_pi, show θ 0 = Real.pi / 2 from rfl,
      Real.cos_pi_div_two]; norm_num
  have hq2_0 : oneDimMassSymbol (1 / 2) (2 * θ 0) = 2 / 3 := by
    rw [oneDimMassSymbol_half, show 2 * θ 0 = Real.pi by simp [θ]; ring, Real.cos_pi]; norm_num
  have hq_zero : oneDimMassSymbol (1 / 2) 0 = 1 := by
    rw [oneDimMassSymbol_half, Real.cos_zero]; norm_num
  have hmass_11 : (harmonicRestrictionSymbol θ * harmonicMassSymbol (1 / 2) h θ *
        harmonicProlongationSymbol θ) 1 1 = ((10 / 3 : ℝ) : ℂ) * (h ^ 3 : ℂ) := by
    rw [harmonicMassSymbol_def, harmonicRestriction_mul_blockDiag_mul_prolongation]
    have hsum : (∑ α : AliasIdx, (edgeTransferEntry θ α 1 : ℂ) *
          edgeMassSymbol (1 / 2) h (aliasFreq θ α) 1 1 * (edgeTransferEntry θ α 1 : ℂ)) =
        (h ^ 3 : ℂ) * ((∑ α : AliasIdx,
          (interpFactor1D (θ 0) α.1 ^ 2 *
              oneDimMassSymbol (1 / 2) (θ 0 + Real.pi * (α.1.val : ℝ))) *
            (copyFactor1D (θ 1) α.2.1 ^ 2) *
            (interpFactor1D (θ 2) α.2.2 ^ 2 *
              oneDimMassSymbol (1 / 2) (θ 2 + Real.pi * (α.2.2.val : ℝ))) : ℝ) : ℂ) := by
      rw [Complex.ofReal_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun α _ ↦ ?_
      simp only [edgeTransferEntry_one, edgeMassSymbol_def, edgeMassSymbolDiag_def,
        Matrix.smul_apply, smul_eq_mul, Matrix.diagonal_apply_eq, Matrix.cons_val_one,
        Matrix.cons_val_zero, aliasFreq_def, aliasBit_zero, aliasBit_two]
      push_cast; ring
    have hfac := sum_alias_real_factor
      (fun a ↦ interpFactor1D (θ 0) a ^ 2 *
        oneDimMassSymbol (1 / 2) (θ 0 + Real.pi * (a.val : ℝ)))
      (fun a ↦ copyFactor1D (θ 1) a ^ 2)
      (fun a ↦ interpFactor1D (θ 2) a ^ 2 *
        oneDimMassSymbol (1 / 2) (θ 2 + Real.pi * (a.val : ℝ)))
    rw [hsum, hfac, sum_copyFactor_sq]
    have hs1 : (∑ a : Fin 2, interpFactor1D (θ 0) a ^ 2 *
        oneDimMassSymbol (1 / 2) (θ 0 + Real.pi * (a.val : ℝ))) = 5 / 12 := by
      rw [Fin.sum_univ_two]
      simp only [interpFactor1D_zero, interpFactor1D_one, Fin.val_zero, Fin.val_one, Nat.cast_zero,
        Nat.cast_one, mul_zero, add_zero, mul_one, hq0_0, hq0_1, hc0, hs0]
      norm_num
    have hs3 : (∑ a : Fin 2, interpFactor1D (θ 2) a ^ 2 *
        oneDimMassSymbol (1 / 2) (θ 2 + Real.pi * (a.val : ℝ))) = 1 := by
      rw [Fin.sum_univ_two]
      simp only [interpFactor1D_zero, interpFactor1D_one, Fin.val_zero, Fin.val_one, Nat.cast_zero,
        Nat.cast_one, mul_zero, add_zero, mul_one, show θ 2 = 0 from rfl, zero_div, Real.cos_zero,
        Real.sin_zero, hq_zero]
      norm_num
    rw [hs1, hs3]; push_cast; ring
  have hcurl_11 : (harmonicRestrictionSymbol θ * harmonicCurlCurlSymbol (1 / 2) h θ *
        harmonicProlongationSymbol θ) 1 1 =
      edgeCurlCurlSymbol (1 / 2) (2 * h) (doubleFreq θ) 1 1 := by
    rw [harmonicCurlCurlSymbol_def, harmonicRestriction_mul_blockDiag_mul_prolongation]
    have hcc : ∀ (τ h' : ℝ) (φ : Fin 3 → ℝ),
        edgeCurlCurlSymbol τ h' φ 1 1 =
          (h' : ℂ) * (-curlSymbol (φ 2) * (oneDimMassSymbol τ (φ 0) : ℂ) * curlSymbol (φ 2) +
            -curlSymbol (φ 0) * (oneDimMassSymbol τ (φ 2) : ℂ) * curlSymbol (φ 0)) := by
      intro τ h' φ
      rw [edgeCurlCurlSymbol_def, Matrix.smul_apply, smul_eq_mul, Matrix.mul_assoc,
        Matrix.mul_apply, Fin.sum_univ_three]
      congr 1
      simp only [faceMassSymbol_def, Matrix.diagonal_mul, Matrix.conjTranspose_apply]
      simp only [curlSymbolMatrix_def, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val, star_curlSymbol, star_neg, star_zero, neg_neg, mul_zero, add_zero]
      ring
    have hsq2 : ((Real.sqrt 2 / 2 : ℝ) : ℂ) ^ 2 = (1 / 2 : ℂ) := by
      have hr : (Real.sqrt 2 / 2) ^ 2 = (1 / 2 : ℝ) := by
        rw [div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]; norm_num
      have hC := congrArg (Complex.ofReal) hr
      simpa using hC
    have hcs0 : curlSymbol (θ 0) ^ 2 = (-2 : ℂ) := by
      rw [curlSymbol_def, show θ 0 / 2 = Real.pi / 4 by simp [θ]; ring, Real.sin_pi_div_four]
      calc ((2 : ℂ) * Complex.I * ((Real.sqrt 2 / 2 : ℝ) : ℂ)) ^ 2
          = (4 : ℂ) * Complex.I ^ 2 * ((Real.sqrt 2 / 2 : ℝ) : ℂ) ^ 2 := by ring
        _ = (-2 : ℂ) := by rw [Complex.I_sq, hsq2]; norm_num
    have hcs1 : curlSymbol (θ 0 + Real.pi) ^ 2 = (-2 : ℂ) := by
      rw [curlSymbol_def, show (θ 0 + Real.pi) / 2 = Real.pi / 4 + Real.pi / 2 by simp [θ]; ring,
        Real.sin_add_pi_div_two, Real.cos_pi_div_four]
      calc ((2 : ℂ) * Complex.I * ((Real.sqrt 2 / 2 : ℝ) : ℂ)) ^ 2
          = (4 : ℂ) * Complex.I ^ 2 * ((Real.sqrt 2 / 2 : ℝ) : ℂ) ^ 2 := by ring
        _ = (-2 : ℂ) := by rw [Complex.I_sq, hsq2]; norm_num
    have hRHS_val : edgeCurlCurlSymbol (1 / 2) (2 * h) (doubleFreq θ) 1 1 = (8 : ℂ) * (h : ℂ) := by
      rw [hcc, show doubleFreq θ 2 = 0 by simp [doubleFreq_def, θ],
        show doubleFreq θ 0 = Real.pi by simp [doubleFreq_def, θ]; ring,
        curlSymbol_zero, curlSymbol_def, Real.sin_pi_div_two, hq_zero]
      have hsqI : ((2 : ℂ) * Complex.I * (1 : ℂ)) * ((2 : ℂ) * Complex.I * (1 : ℂ)) = -4 := by
        calc ((2 : ℂ) * Complex.I * (1 : ℂ)) * ((2 : ℂ) * Complex.I * (1 : ℂ))
            = (4 : ℂ) * Complex.I ^ 2 := by ring
          _ = -4 := by rw [Complex.I_sq]; norm_num
      push_cast; linear_combination -((2 : ℂ) * (h : ℂ)) * hsqI
    have hLHS_sum : (∑ α : AliasIdx, (edgeTransferEntry θ α 1 : ℂ) *
          edgeCurlCurlSymbol (1 / 2) h (aliasFreq θ α) 1 1 * (edgeTransferEntry θ α 1 : ℂ)) =
        (h : ℂ) := by
      have hterm_eq : ∀ α : AliasIdx,
          (edgeTransferEntry θ α 1 : ℂ) * edgeCurlCurlSymbol (1 / 2) h (aliasFreq θ α) 1 1 *
              (edgeTransferEntry θ α 1 : ℂ) =
            if α.2.1 = 0 ∧ α.2.2 = 0 then (h : ℂ) * (1 / 2 : ℂ) else 0 := by
        intro ⟨a₀, a₁, a₂⟩
        have ha₁ : a₁ = 0 ∨ a₁ = 1 := by fin_cases a₁ <;> simp
        have ha₂ : a₂ = 0 ∨ a₂ = 1 := by fin_cases a₂ <;> simp
        rcases ha₁ with rfl | rfl <;> rcases ha₂ with rfl | rfl
        · simp only [↓reduceIte, and_self, hcc, edgeTransferEntry_one, copyFactor1D_zero,
            interpFactor1D_zero, aliasFreq_def, aliasBit_zero, aliasBit_two, Fin.val_zero,
            Nat.cast_zero, mul_zero, add_zero, show θ 1 = 0 from rfl, show θ 2 = 0 from rfl,
            zero_div, Real.cos_zero, curlSymbol_zero, hq_zero]
          have ha₀ : a₀ = 0 ∨ a₀ = 1 := by fin_cases a₀ <;> simp
          rcases ha₀ with rfl | rfl
          · simp only [interpFactor1D_zero, Fin.val_zero, Nat.cast_zero, mul_zero, add_zero,
              hc0, one_pow, mul_one]
            have hsq : -curlSymbol (θ 0) * (1 : ℂ) * curlSymbol (θ 0) = 2 := by
              linear_combination -hcs0
            push_cast; linear_combination (1 / 4 : ℂ) * (h : ℂ) * hsq
          · simp only [interpFactor1D_one, Fin.val_one, Nat.cast_one, mul_one, hs0, one_pow]
            have hsq : -curlSymbol (θ 0 + Real.pi) * (1 : ℂ) * curlSymbol (θ 0 + Real.pi) = 2 := by
              linear_combination -hcs1
            push_cast; linear_combination (1 / 4 : ℂ) * (h : ℂ) * hsq
        · simp [edgeTransferEntry_one, interpFactor1D_one, show θ 2 = 0 from rfl]
        · simp [edgeTransferEntry_one, copyFactor1D_one, show θ 1 = 0 from rfl]
        · simp [edgeTransferEntry_one, copyFactor1D_one, show θ 1 = 0 from rfl]
      simp_rw [hterm_eq, Fintype.sum_prod_type, Fin.sum_univ_two]
      norm_num; ring
    rw [hLHS_sum, hRHS_val]
  have hmass_2h_11 : edgeMassSymbol (1 / 2) (2 * h) (doubleFreq θ) 1 1 =
      ((16 / 3 : ℝ) : ℂ) * (h ^ 3 : ℂ) := by
    simp only [edgeMassSymbol_def, edgeMassSymbolDiag_def, Matrix.smul_apply, smul_eq_mul,
      Matrix.diagonal_apply_eq, Matrix.cons_val_one, Matrix.cons_val_zero, doubleFreq_def, hq2_0,
      show 2 * θ 2 = 0 by simp [θ], hq_zero]
    push_cast; ring
  have h11 := congrFun (congrFun heq 1) 1
  rw [harmonicMaxwellSymbol_eq, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul,
    Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, edgeMaxwellSymbol_zero_shift,
    Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul] at h11
  simp only [Complex.ofReal_zero, mul_zero, add_zero, one_mul] at h11
  rw [hcurl_11, hmass_11, hmass_2h_11] at h11
  have hdiff : ((k₀ ^ 2 : ℂ) * (h ^ 3 : ℂ)) * (2 : ℂ) = 0 := by
    push_cast at h11; linear_combination h11
  have hne : ((k₀ ^ 2 : ℂ) * (h ^ 3 : ℂ)) * (2 : ℂ) ≠ 0 := by
    refine mul_ne_zero (mul_ne_zero ?_ ?_) (by norm_num)
    · exact pow_ne_zero 2 (Complex.ofReal_ne_zero.mpr hk₀)
    · exact pow_ne_zero 3 (Complex.ofReal_ne_zero.mpr hh)
  exact hne hdiff

end GaussGalerkin

/-! ### 2. Idealized Two-Grid Error Symbol (`eq:lfa-fine-two-grid`) and Spectral Equivalence -/

section IdealizedTwoGrid

/-- $24 \times 24$ block-diagonal fine-grid Jacobi sweep symbol
$\widehat{\bm J}_h^{\mathrm{pre}} = \widehat{\bm J}_h^{\mathrm{post}}$. -/
noncomputable def harmonicJacobiSweepSymbol (τ h k₀ ωJ : ℝ) (ν : ℕ) (θ : Fin 3 → ℝ) :
    Matrix HarmonicEdgeIdx HarmonicEdgeIdx ℂ :=
  harmonicBlockDiag fun α ↦ jacobiSweepSymbol τ h k₀ 0 ωJ (aliasFreq θ α) ^ ν

lemma harmonicJacobiSweepSymbol_def (τ h k₀ ωJ : ℝ) (ν : ℕ) (θ : Fin 3 → ℝ) :
    harmonicJacobiSweepSymbol τ h k₀ ωJ ν θ =
      harmonicBlockDiag fun α ↦ jacobiSweepSymbol τ h k₀ 0 ωJ (aliasFreq θ α) ^ ν := by rfl

/-- $24 \times 24$ block-diagonal $\nu$-sweep Jacobi approximate inverse symbol
$\widehat{\bm{\mathcal{J}}}_{h,\nu}^{-1}$. -/
noncomputable def harmonicJacobiApproxInvSymbol (τ h k₀ ωJ : ℝ) (ν : ℕ) (θ : Fin 3 → ℝ) :
    Matrix HarmonicEdgeIdx HarmonicEdgeIdx ℂ :=
  harmonicBlockDiag fun α ↦ jacobiApproxInvSymbol τ h k₀ 0 ωJ ν (aliasFreq θ α)

lemma harmonicJacobiApproxInvSymbol_def (τ h k₀ ωJ : ℝ) (ν : ℕ) (θ : Fin 3 → ℝ) :
    harmonicJacobiApproxInvSymbol τ h k₀ ωJ ν θ =
      harmonicBlockDiag fun α ↦ jacobiApproxInvSymbol τ h k₀ 0 ωJ ν (aliasFreq θ α) := by rfl

/-- Idealized unshifted two-grid error symbol:
$\widehat{\mathcal{E}}_h^{\mathrm{TG}} =
\widehat{\bm J}_h^{\mathrm{post}} [I_{24} - \widehat{\bm P}_h \widehat A_{2h}(2\bm\theta)^{-1}
\widehat{\bm R}_h \widehat{\bm A}_h] \widehat{\bm J}_h^{\mathrm{pre}}$. -/
noncomputable def harmonicTwoGridErrorSymbol (τ h k₀ ωJ : ℝ) (ν : ℕ) (θ : Fin 3 → ℝ) :
    Matrix HarmonicEdgeIdx HarmonicEdgeIdx ℂ :=
  let J := harmonicJacobiSweepSymbol τ h k₀ ωJ ν θ
  J * (1 - harmonicProlongationSymbol θ * (edgeMaxwellSymbol τ (2 * h) k₀ 0 (doubleFreq θ))⁻¹ *
      harmonicRestrictionSymbol θ * harmonicMaxwellSymbol τ h k₀ 0 θ) * J

lemma harmonicTwoGridErrorSymbol_def (τ h k₀ ωJ : ℝ) (ν : ℕ) (θ : Fin 3 → ℝ) :
    harmonicTwoGridErrorSymbol τ h k₀ ωJ ν θ =
      let J := harmonicJacobiSweepSymbol τ h k₀ ωJ ν θ
      J * (1 - harmonicProlongationSymbol θ * (edgeMaxwellSymbol τ (2 * h) k₀ 0 (doubleFreq θ))⁻¹ *
          harmonicRestrictionSymbol θ * harmonicMaxwellSymbol τ h k₀ 0 θ) * J := by rfl

/-- Idealized two-grid preconditioner symbol $\widehat\Phi_h^{-1}$ associated with
$\widehat{\mathcal{E}}_h^{\mathrm{TG}} = I_{24} - \widehat\Phi_h^{-1} \widehat{\bm A}_h$. -/
noncomputable def harmonicTwoGridPrecondInvSymbol (τ h k₀ ωJ : ℝ) (ν : ℕ) (θ : Fin 3 → ℝ) :
    Matrix HarmonicEdgeIdx HarmonicEdgeIdx ℂ :=
  let S := harmonicJacobiApproxInvSymbol τ h k₀ ωJ ν θ
  let A := harmonicMaxwellSymbol τ h k₀ 0 θ
  let K := harmonicProlongationSymbol θ * (edgeMaxwellSymbol τ (2 * h) k₀ 0 (doubleFreq θ))⁻¹ *
    harmonicRestrictionSymbol θ
  let C_pre := S + K * (1 - A * S)
  C_pre + S * (1 - A * C_pre)

lemma harmonicTwoGridPrecondInvSymbol_def (τ h k₀ ωJ : ℝ) (ν : ℕ) (θ : Fin 3 → ℝ) :
    harmonicTwoGridPrecondInvSymbol τ h k₀ ωJ ν θ =
      let S := harmonicJacobiApproxInvSymbol τ h k₀ ωJ ν θ
      let A := harmonicMaxwellSymbol τ h k₀ 0 θ
      let K := harmonicProlongationSymbol θ * (edgeMaxwellSymbol τ (2 * h) k₀ 0 (doubleFreq θ))⁻¹ *
        harmonicRestrictionSymbol θ
      let C_pre := S + K * (1 - A * S)
      C_pre + S * (1 - A * C_pre) := by rfl

/-- Exact factorization $\widehat{\mathcal{E}}_h^{\mathrm{TG}} =
I_{24} - \widehat\Phi_h^{-1} \widehat{\bm A}_h$. -/
theorem one_sub_harmonicTwoGridPrecondInvSymbol_mul (τ h k₀ ωJ : ℝ) (ν : ℕ) (θ : Fin 3 → ℝ) :
    1 - harmonicTwoGridPrecondInvSymbol τ h k₀ ωJ ν θ * harmonicMaxwellSymbol τ h k₀ 0 θ =
      harmonicTwoGridErrorSymbol τ h k₀ ωJ ν θ := by
  let S := harmonicJacobiApproxInvSymbol τ h k₀ ωJ ν θ
  let A := harmonicMaxwellSymbol τ h k₀ 0 θ
  let J := harmonicJacobiSweepSymbol τ h k₀ ωJ ν θ
  let K := harmonicProlongationSymbol θ * (edgeMaxwellSymbol τ (2 * h) k₀ 0 (doubleFreq θ))⁻¹ *
    harmonicRestrictionSymbol θ
  let C_pre := S + K * (1 - A * S)
  have hAS : A * S = 1 - J := by
    change harmonicMaxwellSymbol τ h k₀ 0 θ * harmonicJacobiApproxInvSymbol τ h k₀ ωJ ν θ =
      1 - harmonicJacobiSweepSymbol τ h k₀ ωJ ν θ
    rw [harmonicMaxwellSymbol_def, harmonicJacobiApproxInvSymbol_def, ← harmonicBlockDiag_mul,
      harmonicJacobiSweepSymbol_def, ← harmonicBlockDiag_one, ← harmonicBlockDiag_sub]
    congr 1; funext α
    exact edgeMaxwellSymbol_mul_jacobiApproxInvSymbol τ h k₀ 0 ωJ ν (aliasFreq θ α)
  have hSA : S * A = 1 - J := by
    have hcomm : S * A = A * S := by
      have hS_eq : S = harmonicBlockDiag fun α ↦
          jacobiApproxInvSymbol τ h k₀ 0 ωJ ν (aliasFreq θ α) :=
        harmonicJacobiApproxInvSymbol_def τ h k₀ ωJ ν θ
      have hA_eq : A = harmonicBlockDiag fun α ↦
          edgeMaxwellSymbol τ h k₀ 0 (aliasFreq θ α) :=
        harmonicMaxwellSymbol_def τ h k₀ 0 θ
      rw [hS_eq, hA_eq, ← harmonicBlockDiag_mul, ← harmonicBlockDiag_mul]
      congr 1; funext α
      set Aα := edgeMaxwellSymbol τ h k₀ 0 (aliasFreq θ α)
      set Jα := jacobiSweepSymbol τ h k₀ 0 ωJ (aliasFreq θ α)
      have h1 : Jα * Aα = Aα * Jα := by
        simp only [Jα, Aα, jacobiSweepSymbol_def, Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul,
          Matrix.mul_one, Matrix.smul_mul, Matrix.mul_smul]
      rw [jacobiApproxInvSymbol_def, Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      rw [Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, Matrix.mul_smul,
        (Commute.pow_left h1 r).eq]
    rw [hcomm, hAS]
  have h1SA : 1 - S * A = J := by rw [hSA, sub_sub_cancel]
  have hinter : ∀ M : Matrix HarmonicEdgeIdx HarmonicEdgeIdx ℂ,
      (1 - A * M) * A = A * (1 - M * A) := fun M ↦ by
    simp [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_assoc]
  have hCpre : 1 - C_pre * A = (1 - K * A) * (1 - S * A) := by
    change 1 - (S + K * (1 - A * S)) * A = (1 - K * A) * (1 - S * A)
    rw [Matrix.add_mul, Matrix.mul_assoc K (1 - A * S) A, hinter S, ← Matrix.mul_assoc K A,
      Matrix.sub_mul, Matrix.one_mul, sub_add_eq_sub_sub]
  calc 1 - harmonicTwoGridPrecondInvSymbol τ h k₀ ωJ ν θ * A
      = (1 - C_pre * A) - S * ((1 - A * C_pre) * A) := by
        change 1 - (C_pre + S * (1 - A * C_pre)) * A =
          (1 - C_pre * A) - S * ((1 - A * C_pre) * A)
        rw [Matrix.add_mul, Matrix.mul_assoc S, sub_add_eq_sub_sub]
    _ = (1 - S * A) * ((1 - K * A) * (1 - S * A)) := by
        rw [hinter C_pre, ← Matrix.mul_assoc, Matrix.sub_mul, Matrix.one_mul, hCpre]
    _ = harmonicTwoGridErrorSymbol τ h k₀ ωJ ν θ := by
        rw [h1SA, harmonicTwoGridErrorSymbol_def, ← Matrix.mul_assoc]

/-- Left/right preconditioned spectrum equality:
$\sigma(\widehat\Phi_h^{-1} \widehat{\bm A}_h) = \sigma(\widehat{\bm A}_h \widehat\Phi_h^{-1})$
whenever $\widehat\Phi_h^{-1}$ is nonsingular. -/
theorem spectrum_harmonicTwoGridPrecondInv_eq (τ h k₀ ωJ : ℝ) (ν : ℕ) (θ : Fin 3 → ℝ)
    (hΦ : IsUnit (harmonicTwoGridPrecondInvSymbol τ h k₀ ωJ ν θ)) :
    spectrum ℂ (harmonicTwoGridPrecondInvSymbol τ h k₀ ωJ ν θ * harmonicMaxwellSymbol τ h k₀ 0 θ) =
      spectrum ℂ
        (harmonicMaxwellSymbol τ h k₀ 0 θ * harmonicTwoGridPrecondInvSymbol τ h k₀ ωJ ν θ) := by
  let Φ_inv := harmonicTwoGridPrecondInvSymbol τ h k₀ ωJ ν θ
  simpa [Φ_inv, Matrix.nonsing_inv_nonsing_inv Φ_inv (Φ_inv.isUnit_iff_isUnit_det.mp hΦ)] using
    Matrix.spectrum_leftPrecond_eq_rightPrecond
      (A := harmonicMaxwellSymbol τ h k₀ 0 θ) (Matrix.isUnit_nonsing_inv_iff.mpr hΦ)

/-- **Global-to-symbol action of the idealized stationary two-grid preconditioner**:
for an invertible coarse periodic operator $A_{2h}$, `stationaryTwoGridPrecondInv` acts on the
24-column Fourier basis $F$ via `harmonicTwoGridPrecondInvSymbol`. -/
theorem stationaryTwoGridPrecondInv_mul_edgeHarmonicBasisMat (N₁ N₂ N₃ : ℕ)
    [NeZero N₁] [NeZero N₂] [NeZero N₃] (hN₁ : 2 ≤ N₁) (hN₂ : 2 ≤ N₂) (hN₃ : 2 ≤ N₃)
    {τ h : ℝ} (hτ : τ ∈ Set.Icc (0 : ℝ) 1) (hh : 0 < h) (k₀ ωJ : ℝ) (ν : ℕ)
    {θ : Fin 3 → ℝ} (hθ : IsPeriodicGridFreq N₁ N₂ N₃ (doubleFreq θ))
    (hA2 : IsUnit (periodicPhysicalMatrix N₁ N₂ N₃ τ (2 * h) k₀))
    (hA2s : IsUnit (edgeMaxwellSymbol τ (2 * h) k₀ 0 (doubleFreq θ))) :
    stationaryTwoGridPrecondInv
        (periodicPhysicalMatrix (2 * N₁) (2 * N₂) (2 * N₃) τ h k₀)
        (periodicPhysicalMatrix N₁ N₂ N₃ τ (2 * h) k₀)
        (edgeProlongation N₁ N₂ N₃) ωJ ν *
      edgeHarmonicBasisMat N₁ N₂ N₃ θ =
      edgeHarmonicBasisMat N₁ N₂ N₃ θ *
        harmonicTwoGridPrecondInvSymbol τ h k₀ ωJ ν θ := by
  set A_h := periodicPhysicalMatrix (2 * N₁) (2 * N₂) (2 * N₃) τ h k₀
  set A_2h := periodicPhysicalMatrix N₁ N₂ N₃ τ (2 * h) k₀
  set P_h := edgeProlongation N₁ N₂ N₃
  set F := edgeHarmonicBasisMat N₁ N₂ N₃ θ
  set G := coarseFourierBasisMat N₁ N₂ N₃ θ
  set A_hat := harmonicMaxwellSymbol τ h k₀ 0 θ
  set A2_hat := edgeMaxwellSymbol τ (2 * h) k₀ 0 (doubleFreq θ)
  set P_hat := harmonicProlongationSymbol θ
  set R_hat := harmonicRestrictionSymbol θ
  set S_g := dampedJacobiApproxInv A_h ωJ ν
  set S_hat := harmonicJacobiApproxInvSymbol τ h k₀ ωJ ν θ
  have hA_eq : A_h = periodicShiftedMatrix (2 * N₁) (2 * N₂) (2 * N₃) τ h k₀ 0 := by
    ext p q; simp [A_h, periodicPhysicalMatrix_def, periodicShiftedMatrix_def]
  have hA2_eq : A_2h = periodicShiftedMatrix N₁ N₂ N₃ τ (2 * h) k₀ 0 := by
    ext p q; simp [A_2h, periodicPhysicalMatrix_def, periodicShiftedMatrix_def]
  have hAF : A_h * F = F * A_hat := by
    rw [hA_eq]; exact periodicShiftedMatrix_mul_edgeHarmonicBasisMat N₁ N₂ N₃ hτ hh k₀ 0 hθ
  have hSF : S_g * F = F * S_hat := by
    have hSg_eq : S_g =
        dampedJacobiApproxInv (periodicShiftedMatrix (2 * N₁) (2 * N₂) (2 * N₃) τ h k₀ 0)
          ωJ ν := by rw [← hA_eq]
    rw [hSg_eq, show S_hat = harmonicBlockDiag fun α ↦
        jacobiApproxInvSymbol τ h k₀ 0 ωJ ν (aliasFreq θ α) from
      harmonicJacobiApproxInvSymbol_def τ h k₀ ωJ ν θ]
    exact mul_edgeHarmonicBasisMat_of_mode_action N₁ N₂ N₃ _ θ _ fun α U ↦
      dampedJacobiApproxInv_periodicShiftedMatrix_mulVec_edgeFourierMode
        (N₁ := 2 * N₁) (N₂ := 2 * N₂) (N₃ := 2 * N₃)
        (by omega) (by omega) (by omega) hτ hh k₀ 0 ωJ ν
        (isPeriodicGridFreq_aliasFreq hθ α) U
  have hPF : P_h * G = F * P_hat := edgeProlongation_mul_coarseFourierBasisMat N₁ N₂ N₃ hθ
  have hRF : P_hᴴ * F = G * R_hat := by
    simpa [P_h, edgeRestriction_def] using
      edgeRestriction_mul_edgeHarmonicBasisMat N₁ N₂ N₃ hθ
  have hA2G : A_2h * G = G * A2_hat := by
    rw [hA2_eq]; exact (prop_lfa_edge_harmonics N₁ N₂ N₃ hτ hh k₀ 0 hθ).2.2.2.1
  have hA2invG : A_2h⁻¹ * G = G * A2_hat⁻¹ := by
    have hdetA2 : IsUnit A_2h.det := A_2h.isUnit_iff_isUnit_det.mp hA2
    have hdetA2s : IsUnit A2_hat.det := A2_hat.isUnit_iff_isUnit_det.mp hA2s
    calc A_2h⁻¹ * G = A_2h⁻¹ * (G * (A2_hat * A2_hat⁻¹)) := by
          rw [Matrix.mul_nonsing_inv A2_hat hdetA2s, Matrix.mul_one]
      _ = A_2h⁻¹ * ((G * A2_hat) * A2_hat⁻¹) := by rw [Matrix.mul_assoc]
      _ = A_2h⁻¹ * ((A_2h * G) * A2_hat⁻¹) := by rw [← hA2G]
      _ = (A_2h⁻¹ * A_2h) * (G * A2_hat⁻¹) := by simp [Matrix.mul_assoc]
      _ = G * A2_hat⁻¹ := by rw [Matrix.nonsing_inv_mul A_2h hdetA2, Matrix.one_mul]
  have hKF : (P_h * A_2h⁻¹ * P_hᴴ) * F = F * (P_hat * A2_hat⁻¹ * R_hat) := by
    calc (P_h * A_2h⁻¹ * P_hᴴ) * F = P_h * (A_2h⁻¹ * (P_hᴴ * F)) := by simp [Matrix.mul_assoc]
      _ = P_h * (A_2h⁻¹ * (G * R_hat)) := by rw [hRF]
      _ = P_h * ((A_2h⁻¹ * G) * R_hat) := by rw [Matrix.mul_assoc]
      _ = (P_h * G) * (A2_hat⁻¹ * R_hat) := by rw [hA2invG]; simp [Matrix.mul_assoc]
      _ = F * (P_hat * A2_hat⁻¹ * R_hat) := by rw [hPF]; simp [Matrix.mul_assoc]
  have h1AS : (1 - A_h * S_g) * F = F * (1 - A_hat * S_hat) := by
    calc (1 - A_h * S_g) * F = F - A_h * (S_g * F) := by
          rw [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_assoc]
      _ = F - (A_h * F) * S_hat := by rw [hSF, ← Matrix.mul_assoc]
      _ = F * (1 : Matrix HarmonicEdgeIdx HarmonicEdgeIdx ℂ) - F * (A_hat * S_hat) := by
          rw [hAF, Matrix.mul_one, Matrix.mul_assoc]
      _ = F * (1 - A_hat * S_hat) := by rw [← Matrix.mul_sub]
  have hCpreF : (S_g + P_h * A_2h⁻¹ * P_hᴴ * (1 - A_h * S_g)) * F =
      F * (S_hat + P_hat * A2_hat⁻¹ * R_hat * (1 - A_hat * S_hat)) := by
    calc (S_g + P_h * A_2h⁻¹ * P_hᴴ * (1 - A_h * S_g)) * F
        = S_g * F + (P_h * A_2h⁻¹ * P_hᴴ) * ((1 - A_h * S_g) * F) := by
          rw [Matrix.add_mul, Matrix.mul_assoc]
      _ = F * S_hat + ((P_h * A_2h⁻¹ * P_hᴴ) * F) * (1 - A_hat * S_hat) := by
          rw [hSF, h1AS, ← Matrix.mul_assoc]
      _ = F * S_hat + F * (P_hat * A2_hat⁻¹ * R_hat * (1 - A_hat * S_hat)) := by
          rw [hKF, Matrix.mul_assoc]
      _ = F * (S_hat + P_hat * A2_hat⁻¹ * R_hat * (1 - A_hat * S_hat)) := by rw [← Matrix.mul_add]
  rw [stationaryTwoGridPrecondInv_def, harmonicTwoGridPrecondInvSymbol_def]
  dsimp only
  let Cg := S_g + P_h * A_2h⁻¹ * P_hᴴ * (1 - A_h * S_g)
  let Chat := S_hat + P_hat * A2_hat⁻¹ * R_hat * (1 - A_hat * S_hat)
  change (Cg + S_g * (1 - A_h * Cg)) * F = F * (Chat + S_hat * (1 - A_hat * Chat))
  have h1AC : (1 - A_h * Cg) * F = F * (1 - A_hat * Chat) := by
    calc (1 - A_h * Cg) * F = F - A_h * (Cg * F) := by
          rw [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_assoc]
      _ = F - (A_h * F) * Chat := by rw [hCpreF, ← Matrix.mul_assoc]
      _ = F * (1 : Matrix HarmonicEdgeIdx HarmonicEdgeIdx ℂ) - F * (A_hat * Chat) := by
          rw [hAF, Matrix.mul_one, Matrix.mul_assoc]
      _ = F * (1 - A_hat * Chat) := by rw [← Matrix.mul_sub]
  calc (Cg + S_g * (1 - A_h * Cg)) * F
      = Cg * F + S_g * ((1 - A_h * Cg) * F) := by rw [Matrix.add_mul, Matrix.mul_assoc]
    _ = F * Chat + (S_g * F) * (1 - A_hat * Chat) := by rw [hCpreF, h1AC, ← Matrix.mul_assoc]
    _ = F * Chat + F * (S_hat * (1 - A_hat * Chat)) := by rw [hSF, Matrix.mul_assoc]
    _ = F * (Chat + S_hat * (1 - A_hat * Chat)) := by rw [← Matrix.mul_add]

end IdealizedTwoGrid

/-! ### 3. Concrete Intended-Domain Non-Vacuity Witness -/

section NonVacuity

/-- Intended-domain witness on a $4^3 \leftarrow 2^3$ periodic mesh ($192 \leftarrow 24$ edges) at
$\bm\theta = (\pi/2, 0, 0)$ verifying 24-dimensional edge-harmonic transfer closure, exact Gauss
Galerkin ($\tau = 0$), non-Galerkin blended rediscretization ($\tau = 1/2$), and the idealized
two-grid error identity. -/
theorem exists_twoGridSymbolLFA_witness :
    let θ : Fin 3 → ℝ := ![Real.pi / 2, 0, 0]
    let k₀ : ℝ := 2 * Real.pi / 8
    (edgeHarmonicBasisMat 2 2 2 θ)ᴴ * edgeHarmonicBasisMat 2 2 2 θ =
        (64 : ℂ) • (1 : Matrix HarmonicEdgeIdx HarmonicEdgeIdx ℂ) ∧
      edgeProlongation 2 2 2 * coarseFourierBasisMat 2 2 2 θ =
        edgeHarmonicBasisMat 2 2 2 θ * harmonicProlongationSymbol θ ∧
      edgeRestriction 2 2 2 * edgeHarmonicBasisMat 2 2 2 θ =
        coarseFourierBasisMat 2 2 2 θ * harmonicRestrictionSymbol θ ∧
      harmonicRestrictionSymbol θ * harmonicMaxwellSymbol 0 1 k₀ 0.4 θ *
          harmonicProlongationSymbol θ =
        edgeMaxwellSymbol 0 2 k₀ 0.4 (doubleFreq θ) ∧
      harmonicRestrictionSymbol θ * harmonicMaxwellSymbol (1 / 2) 1 k₀ 0 θ *
          harmonicProlongationSymbol θ ≠
        edgeMaxwellSymbol (1 / 2) 2 k₀ 0 (doubleFreq θ) ∧
      1 - harmonicTwoGridPrecondInvSymbol (1 / 2) 1 k₀ 0.55 2 θ *
          harmonicMaxwellSymbol (1 / 2) 1 k₀ 0 θ =
        harmonicTwoGridErrorSymbol (1 / 2) 1 k₀ 0.55 2 θ := by
  let θ : Fin 3 → ℝ := ![Real.pi / 2, 0, 0]
  let k₀ : ℝ := 2 * Real.pi / 8
  have hθ_fn : doubleFreq θ = fun k ↦ match k with
      | 0 => 2 * Real.pi * ((1 : ℤ) : ℝ) / ((2 : ℕ) : ℝ)
      | 1 => 2 * Real.pi * ((0 : ℤ) : ℝ) / ((2 : ℕ) : ℝ)
      | 2 => 2 * Real.pi * ((0 : ℤ) : ℝ) / ((2 : ℕ) : ℝ) := by
    ext k; fin_cases k <;> simp [doubleFreq_def, θ]; ring
  have hθ : IsPeriodicGridFreq 2 2 2 (doubleFreq θ) := by
    rw [hθ_fn]; exact isPeriodicGridFreq_of_int_mul 1 0 0
  have hk₀ : k₀ ≠ 0 := by positivity
  refine ⟨by simpa using edgeHarmonicBasisMat_conjTranspose_mul 2 2 2 θ,
    edgeProlongation_mul_coarseFourierBasisMat 2 2 2 hθ,
    edgeRestriction_mul_edgeHarmonicBasisMat 2 2 2 hθ,
    by simpa using gauss_galerkin_maxwell_symbol 1 k₀ 0.4 θ,
    ?_,
    one_sub_harmonicTwoGridPrecondInvSymbol_mul (1 / 2) 1 k₀ 0.55 2 θ⟩
  have hne := blended_half_galerkin_ne_rediscretized (h := 1) (k₀ := k₀) one_ne_zero hk₀
  rw [mul_one] at hne
  exact hne

end NonVacuity

end Papers.arxiv_2608_22903
