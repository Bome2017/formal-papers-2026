module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tigran Hakobyan, "Dynamical symmetries of
   the Calogero-Coulomb model", arXiv:2603.21325 (v2), https://arxiv.org/abs/2603.21325, DOI:
   https://doi.org/10.1016/j.nuclphysb.2026.117522. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2603_21325.CoulombReduction
public import Papers.arxiv_2603_21325.MeasureHermiticity
public import Papers.arxiv_2603_21325.RotatedSymmetry
public import Papers.arxiv_2603_21325.WaveFunctionLadder

import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Free-Coupling Limits, Rotated Dynamical Hermiticity, and Ladder Generation

Formalizes the remaining free-coupling limits (`S_{ij}` and `A^\gamma_i` at `g = 0`), the
potential expansion of `\Theta_E` (repairing the spurious `1/2` in `\eqref{Theta}`), standard-`L^2`
Hermiticity of `r^{-1} K_\alpha` and `r^{-1} \Gamma_i` (`dynCoul-archiv-final.tex:711`),
test-space preservation and modified-measure Hermiticity/adjointness of `\bar A_{1i}`,
`\bar A_{2i}`, `\bar A_{\pm i}` on `𝓓(regDomainOpens N, ℂ)`, iterated `\bar K_+` ladder
generation, irreducibility weight positivity, and unconstrained `H_\gamma` and `\tilde H_\gamma`
eigenstate equations for `2 ≤ N`, `0 ≤ g` from `dynCoul-archiv-final.tex` (`arXiv:2603.21325v2`).

## Main declarations

- `exchangeMatOp_free_limit`, `lrlVecOp_free_limit`: Free-coupling (`g = 0`) limits.
- `equidistHam_eq_potential`, `equidistHam_apply_of_bosonic`, `equidistHam_apply_of_fermionic`:
  Potential expansion of `\Theta_E` and bosonic/fermionic reductions (repaired `\eqref{Theta}`).
- `stdInner_radInvOp_confGen_hermitian`, `stdInner_radInvOp_dynGamma_hermitian`,
  `preservesTestFun_rotDynVec1`, `preservesTestFun_rotDynVec2`, `preservesTestFun_rotDynPlus`,
  `preservesTestFun_rotDynMinus`, `modInner_rotDynVec1_hermitian`,
  `modInner_rotDynVec2_hermitian`, `modInner_rotDynVec_hermitian`,
  `modInner_rotDynPlus_adjoint_rotDynMinus`, `modInner_rotDynMinus_adjoint_rotDynPlus`:
  Test-space preservation on `𝓓(regDomainOpens N, ℂ)` and standard/rotated dynamical Hermiticity.
- `waveFun_eq_iterated_rotConfPlus`, `symWaveFun_eq_iterated_rotConfPlus`, `alphaQuantum_nonneg`,
  `two_mul_alphaQuantum_add_pos`, `coulombHam_waveFun_of_two_le`,
  `stdCoulombHam_symWaveFun_of_two_le`: Iterated `\bar K_+` ladder generation and positivity.

## Formalization notes

- `\eqref{Theta}` (`dynCoul-archiv-final.tex:540`): printed
  `\frac{g(g - s_{ij}) r}{2(x_i - x_j)^2}` includes a spurious factor of `1/2`; repaired
  `equidistHam_eq_potential` removes `/2`.
-/

namespace Papers.arxiv_2603_21325
public section
open scoped Distributions
open MeasureTheory

/-! ### Free-Coupling Limits and Equidistant Potential Form `\eqref{Theta}` -/

/-- Free-coupling (`g = 0`) limit `S_{ij} = \delta_{ij}` (`dynCoul-archiv-final.tex:201`). -/
theorem exchangeMatOp_free_limit {N : ℕ} (i j : Fin N) :
    exchangeMatOp (N := N) 0 i j = if i = j then 1 else 0 := by
  rw [exchangeMatOp_def]; split_ifs <;> simp

/-- Free-coupling (`g = 0`) limit of the LRL vector `A^\gamma_i`
(`dynCoul-archiv-final.tex:285`). -/
theorem lrlVecOp_free_limit {N : ℕ} (γ : ℝ) (i : Fin N) :
    lrlVecOp (N := N) 0 γ i =
      (1 / 2 : ℂ) • ∑ j : Fin N, anticommOp
        ((-Complex.I) • (coordOp i * pderivOp j - coordOp j * pderivOp i))
        ((-Complex.I) • pderivOp j) -
        (γ : ℂ) • (coordOp i * radInvOp N) := by
  simp only [lrlVecOp_def, dunklAngMomOp_free_limit, dunklMomOp_def, dunklOp_def,
    Complex.ofReal_zero, zero_smul, sub_zero, exchangeSumOp_def, neg_zero, commOp_def, mul_zero,
    zero_mul, sub_self, smul_zero, add_zero]

/-- Potential expansion of `\Theta_E = r p^2/2 + \sum_{i<j} g(g-s_{ij}) r / (x_i-x_j)^2 - Er`
(repaired `\eqref{Theta}`, `dynCoul-archiv-final.tex:540`, removing the spurious `1/2`). -/
theorem equidistHam_eq_potential (N : ℕ) (g E : ℝ) :
    equidistHam N g E = (1 / 2 : ℂ) • (radOp N * stdMomSqOp N) +
      (g : ℂ) • ∑ i : Fin N, ∑ j ∈ Finset.univ.filter (fun j : Fin N ↦ i < j),
        ((g : ℂ) • (1 : Op N) - swapOp i j) * (radOp N * (invDiffOp i j * invDiffOp i j)) -
      (E : ℂ) • radOp N := by
  have hcomm (i j : Fin N) :
      radOp N * (((g : ℂ) • (1 : Op N) - swapOp i j) * (invDiffOp i j * invDiffOp i j)) =
        ((g : ℂ) • (1 : Op N) - swapOp i j) * (radOp N * (invDiffOp i j * invDiffOp i j)) := by
    simp only [← mul_assoc, mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc, one_mul]
    rw [swapOp_def, permOp_radOp]
  rw [equidistHam_def, momSqOp_eq_stdMomSqOp_add, mul_add, mul_smul_comm, smul_add, smul_smul,
    show (1 / 2 : ℂ) * (2 * (g : ℂ)) = (g : ℂ) by ring, Finset.mul_sum]
  congr 1; congr 1; congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ hcomm i j

/-- Reduction of `\Theta_E` on bosonic (symmetric) wavefunctions (`s_{ij} f = f`). -/
theorem equidistHam_apply_of_bosonic {N : ℕ} (g E : ℝ) {f : RegFun N}
    (hbos : ∀ i j : Fin N, i < j → swapOp i j f = f) :
    equidistHam N g E f = ((1 / 2 : ℂ) • (radOp N * stdMomSqOp N) +
      ((g * (g - 1) : ℝ) : ℂ) • ∑ i : Fin N,
        ∑ j ∈ Finset.univ.filter (fun j : Fin N ↦ i < j),
          (radOp N * (invDiffOp i j * invDiffOp i j)) - (E : ℂ) • radOp N) f := by
  rw [equidistHam_eq_potential]
  simp only [LinearMap.sub_apply, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.sum_apply,
    Finset.smul_sum]
  congr 1; congr 1
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j hj ↦ ?_
  have hij : i < j := (Finset.mem_filter.mp hj).2
  have hcomm : swapOp i j * (radOp N * (invDiffOp i j * invDiffOp i j)) =
      (radOp N * (invDiffOp i j * invDiffOp i j)) * swapOp i j := by
    rw [← mul_assoc, swapOp_def, permOp_radOp, mul_assoc, ← swapOp_def]
    rw [← mul_assoc (swapOp i j), swapOp_invDiffOp, Equiv.swap_apply_left,
      Equiv.swap_apply_right, mul_assoc (invDiffOp j i), swapOp_invDiffOp, Equiv.swap_apply_left,
      Equiv.swap_apply_right, invDiffOp_swap_indices j i]
    simp only [mul_neg, neg_mul, neg_neg, mul_assoc]
  rw [mul_apply_eq_comp, LinearMap.sub_apply, LinearMap.smul_apply, one_apply_eq_self]
  have hsw : swapOp i j ((radOp N * (invDiffOp i j * invDiffOp i j)) f) =
      (radOp N * (invDiffOp i j * invDiffOp i j)) f := by
    rw [← mul_apply_eq_comp, hcomm, mul_apply_eq_comp, hbos i j hij]
  rw [hsw, smul_sub, smul_smul, Complex.ofReal_mul, Complex.ofReal_sub, Complex.ofReal_one,
    mul_sub (g : ℂ) (g : ℂ) 1, mul_one, sub_smul]

/-- Reduction of `\Theta_E` on fermionic (antisymmetric) wavefunctions (`s_{ij} f = -f`). -/
theorem equidistHam_apply_of_fermionic {N : ℕ} (g E : ℝ) {f : RegFun N}
    (hferm : ∀ i j : Fin N, i < j → swapOp i j f = -f) :
    equidistHam N g E f = ((1 / 2 : ℂ) • (radOp N * stdMomSqOp N) +
      ((g * (g + 1) : ℝ) : ℂ) • ∑ i : Fin N,
        ∑ j ∈ Finset.univ.filter (fun j : Fin N ↦ i < j),
          (radOp N * (invDiffOp i j * invDiffOp i j)) - (E : ℂ) • radOp N) f := by
  rw [equidistHam_eq_potential]
  simp only [LinearMap.sub_apply, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.sum_apply,
    Finset.smul_sum]
  congr 1; congr 1
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j hj ↦ ?_
  have hij : i < j := (Finset.mem_filter.mp hj).2
  have hcomm : swapOp i j * (radOp N * (invDiffOp i j * invDiffOp i j)) =
      (radOp N * (invDiffOp i j * invDiffOp i j)) * swapOp i j := by
    rw [← mul_assoc, swapOp_def, permOp_radOp, mul_assoc, ← swapOp_def]
    rw [← mul_assoc (swapOp i j), swapOp_invDiffOp, Equiv.swap_apply_left,
      Equiv.swap_apply_right, mul_assoc (invDiffOp j i), swapOp_invDiffOp, Equiv.swap_apply_left,
      Equiv.swap_apply_right, invDiffOp_swap_indices j i]
    simp only [mul_neg, neg_mul, neg_neg, mul_assoc]
  rw [mul_apply_eq_comp, LinearMap.sub_apply, LinearMap.smul_apply, one_apply_eq_self]
  have hsw : swapOp i j ((radOp N * (invDiffOp i j * invDiffOp i j)) f) =
      -((radOp N * (invDiffOp i j * invDiffOp i j)) f) := by
    rw [← mul_apply_eq_comp, hcomm, mul_apply_eq_comp, hferm i j hij, map_neg]
  rw [hsw, sub_neg_eq_add, smul_add, smul_smul, Complex.ofReal_mul, Complex.ofReal_add,
    Complex.ofReal_one, mul_add (g : ℂ) (g : ℂ) 1, mul_one, add_smul]

/-! ### Additional Standard-`L^2` and Rotated Dynamical Hermiticity
(`dynCoul-archiv-final.tex:711`, §4.2) -/

private lemma modInner_neg_I_commOp_hermitian {N : ℕ} {A B : Op N}
    (hpA : PreservesTestFun A) (hpB : PreservesTestFun B)
    (hA : ∀ f₁ f₂ : 𝓓(regDomainOpens N, ℂ),
      modInner N (A (testFunToRegFun f₁)) (testFunToRegFun f₂) =
        modInner N (testFunToRegFun f₁) (A (testFunToRegFun f₂)))
    (hB : ∀ f₁ f₂ : 𝓓(regDomainOpens N, ℂ),
      modInner N (B (testFunToRegFun f₁)) (testFunToRegFun f₂) =
        modInner N (testFunToRegFun f₁) (B (testFunToRegFun f₂)))
    (f₁ f₂ : 𝓓(regDomainOpens N, ℂ)) :
    modInner N (((-Complex.I) • commOp A B) (testFunToRegFun f₁)) (testFunToRegFun f₂) =
      modInner N (testFunToRegFun f₁) (((-Complex.I) • commOp A B) (testFunToRegFun f₂)) := by
  have hsub (u v w : 𝓓(regDomainOpens N, ℂ)) :
      modInner N (testFunToRegFun u - testFunToRegFun v) (testFunToRegFun w) =
        modInner N (testFunToRegFun u) (testFunToRegFun w) -
          modInner N (testFunToRegFun v) (testFunToRegFun w) := by
    have ha := modInner_add_left (testFunToRegFun u) (testFunToRegFun (-v)) (testFunToRegFun w)
      (by simpa only [testFunToRegFun_extend] using testFun_integrable_modInner u w)
      (by simpa only [testFunToRegFun_extend] using testFun_integrable_modInner (-v) w)
    rw [testFunToRegFun_neg, show testFunToRegFun u + -testFunToRegFun v =
        testFunToRegFun u - testFunToRegFun v by abel,
      show -testFunToRegFun v = (-1 : ℂ) • testFunToRegFun v by simp,
      modInner_smul_left] at ha
    simpa [sub_eq_add_neg] using ha
  have hsubR (u v w : 𝓓(regDomainOpens N, ℂ)) :
      modInner N (testFunToRegFun u) (testFunToRegFun v - testFunToRegFun w) =
        modInner N (testFunToRegFun u) (testFunToRegFun v) -
          modInner N (testFunToRegFun u) (testFunToRegFun w) := by
    have ha := modInner_add_right (testFunToRegFun u) (testFunToRegFun v) (testFunToRegFun (-w))
      (by simpa only [testFunToRegFun_extend] using testFun_integrable_modInner u v)
      (by simpa only [testFunToRegFun_extend] using testFun_integrable_modInner u (-w))
    rw [testFunToRegFun_neg, show testFunToRegFun v + -testFunToRegFun w =
        testFunToRegFun v - testFunToRegFun w by abel,
      show -testFunToRegFun w = (-1 : ℂ) • testFunToRegFun w by simp,
      modInner_smul_right] at ha
    simpa [sub_eq_add_neg] using ha
  rw [LinearMap.smul_apply, LinearMap.smul_apply, modInner_smul_left, modInner_smul_right,
    commOp_def]
  have hAB1 := hsub (testFunApplyOp hpA (testFunApplyOp hpB f₁))
    (testFunApplyOp hpB (testFunApplyOp hpA f₁)) f₂
  have hAB2 := hsubR f₁ (testFunApplyOp hpA (testFunApplyOp hpB f₂))
    (testFunApplyOp hpB (testFunApplyOp hpA f₂))
  have h1 := hA (testFunApplyOp hpB f₁) f₂
  have h2 := hB f₁ (testFunApplyOp hpA f₂)
  have h3 := hB (testFunApplyOp hpA f₁) f₂
  have h4 := hA f₁ (testFunApplyOp hpB f₂)
  simp only [testFunToRegFun_applyOp, ← mul_apply_eq_comp] at hAB1 hAB2
  simp only [testFunToRegFun_applyOp] at h1 h2 h3 h4
  simp only [LinearMap.sub_apply, mul_apply_eq_comp] at hAB1 hAB2 h1 h2 h3 h4 ⊢
  rw [hAB1, hAB2, h1, h2, h3, h4]
  simp only [star_neg, Complex.star_def, Complex.conj_I, neg_neg]
  ring

private lemma radInvOp_herm_of_mod {N : ℕ} (hN : 1 ≤ N) (A : Op N)
    (hA : ∀ f₁ f₂ : 𝓓(regDomainOpens N, ℂ),
      modInner N (A (testFunToRegFun f₁)) (testFunToRegFun f₂) =
        modInner N (testFunToRegFun f₁) (A (testFunToRegFun f₂)))
    (f₁ f₂ : 𝓓(regDomainOpens N, ℂ)) :
    stdInner N ((radInvOp N * A) (testFunToRegFun f₁)) (testFunToRegFun f₂) =
      stdInner N (testFunToRegFun f₁) ((radInvOp N * A) (testFunToRegFun f₂)) := by
  rw [mul_apply_eq_comp, mul_apply_eq_comp, ← modInner_eq_stdInner_radInvOp_left hN,
    ← modInner_eq_stdInner_radInvOp_right hN, hA f₁ f₂]

/-- Hermiticity of `r^{-1} K_\alpha` under `stdInner` (`dynCoul-archiv-final.tex:711`). -/
theorem stdInner_radInvOp_confGen_hermitian {N : ℕ} (hN : 1 ≤ N) (g : ℝ) (α : Fin 3)
    (f₁ f₂ : 𝓓(regDomainOpens N, ℂ)) :
    stdInner N ((radInvOp N * confGen N g α) (testFunToRegFun f₁)) (testFunToRegFun f₂) =
      stdInner N (testFunToRegFun f₁) ((radInvOp N * confGen N g α) (testFunToRegFun f₂)) :=
  radInvOp_herm_of_mod hN (confGen N g α) (modInner_confGen_hermitian hN g α) f₁ f₂

/-- Hermiticity of `r^{-1} \Gamma_i` under `stdInner` (`dynCoul-archiv-final.tex:711`). -/
theorem stdInner_radInvOp_dynGamma_hermitian {N : ℕ} (hN : 1 ≤ N) (g : ℝ) (i : Fin N)
    (f₁ f₂ : 𝓓(regDomainOpens N, ℂ)) :
    stdInner N ((radInvOp N * dynGamma g i) (testFunToRegFun f₁)) (testFunToRegFun f₂) =
      stdInner N (testFunToRegFun f₁) ((radInvOp N * dynGamma g i) (testFunToRegFun f₂)) :=
  radInvOp_herm_of_mod hN (dynGamma g i) (modInner_dynGamma_hermitian hN g i) f₁ f₂

/-- Rotated dynamical vector `\bar A_{1i}` preserves `𝓓(regDomainOpens N, ℂ)`. -/
theorem preservesTestFun_rotDynVec1 {N : ℕ} (g E : ℝ) (i : Fin N) :
    PreservesTestFun (rotDynVec1 (N := N) g E i) := by
  rw [rotDynVec1_def]
  exact ((preservesTestFun_dilationOp _).mul (preservesTestFun_dynVec1 g i)).mul
    (preservesTestFun_dilationOp _)

/-- Rotated dynamical vector `\bar A_{2i}` preserves `𝓓(regDomainOpens N, ℂ)`. -/
theorem preservesTestFun_rotDynVec2 {N : ℕ} (g E : ℝ) (i : Fin N) :
    PreservesTestFun (rotDynVec2 (N := N) g E i) := by
  rw [rotDynVec2_def]
  exact ((preservesTestFun_dilationOp _).mul (preservesTestFun_dynVec2 g i)).mul
    (preservesTestFun_dilationOp _)

/-- Rotated raising operator `\bar A_{+i}` preserves `𝓓(regDomainOpens N, ℂ)`. -/
theorem preservesTestFun_rotDynPlus {N : ℕ} (g E : ℝ) (i : Fin N) :
    PreservesTestFun (rotDynPlus (N := N) g E i) := by
  rw [rotDynPlus_def]
  exact (preservesTestFun_rotDynVec2 g E i).add
    ((preservesTestFun_dynGamma g i).neg.smul _)

/-- Rotated lowering operator `\bar A_{-i}` preserves `𝓓(regDomainOpens N, ℂ)`. -/
theorem preservesTestFun_rotDynMinus {N : ℕ} (g E : ℝ) (i : Fin N) :
    PreservesTestFun (rotDynMinus (N := N) g E i) := by
  rw [rotDynMinus_def]
  exact (preservesTestFun_rotDynVec2 g E i).sub
    ((preservesTestFun_dynGamma g i).neg.smul _)

private lemma rotDynVec1_eq_neg_I_commOp {N : ℕ} (g E : ℝ) (i : Fin N) :
    rotDynVec1 N g E i = (-Complex.I) • commOp (rotConfGen2 N g E) (dynGamma g i) := by
  have hc : commOp (rotConfGen2 N g E) (dynGamma g i) = Complex.I • rotDynVec1 N g E i := by
    rw [rotConfGen2_def, ← dilationOp_conj_dynGamma N (betaAngle E) g i]
    have hconj : commOp (dilationOp N (-betaAngle E) * confGen2 N g * dilationOp N (betaAngle E))
        (dilationOp N (-betaAngle E) * dynGamma g i * dilationOp N (betaAngle E)) =
        dilationOp N (-betaAngle E) * commOp (confGen2 N g) (dynGamma g i) *
          dilationOp N (betaAngle E) := by
      simp only [commOp_def, mul_assoc]
      have hmid : ∀ A B : Op N,
          dilationOp N (-betaAngle E) * (A * (dilationOp N (betaAngle E) *
            (dilationOp N (-betaAngle E) * (B * dilationOp N (betaAngle E))))) =
            dilationOp N (-betaAngle E) * (A * B * dilationOp N (betaAngle E)) := by
        intro A B
        rw [← mul_assoc (dilationOp N (betaAngle E)), dilationOp_mul_neg, one_mul, mul_assoc]
      rw [hmid, hmid, ← mul_sub, ← sub_mul]
    rw [hconj, commOp_confGen2_dynGamma, mul_smul_comm, smul_mul_assoc, ← rotDynVec1_def]
  rw [hc, smul_smul, neg_mul, Complex.I_mul_I, neg_neg, one_smul]

private lemma rotDynVec2_eq_neg_I_commOp {N : ℕ} (g E : ℝ) (i : Fin N) :
    rotDynVec2 N g E i = (-Complex.I) • commOp (rotConfGen1 N g E) (dynGamma g i) := by
  have hc : commOp (rotConfGen1 N g E) (dynGamma g i) = Complex.I • rotDynVec2 N g E i := by
    rw [rotConfGen1_def, ← dilationOp_conj_dynGamma N (betaAngle E) g i]
    have hconj : commOp (dilationOp N (-betaAngle E) * confGen1 N g * dilationOp N (betaAngle E))
        (dilationOp N (-betaAngle E) * dynGamma g i * dilationOp N (betaAngle E)) =
        dilationOp N (-betaAngle E) * commOp (confGen1 N g) (dynGamma g i) *
          dilationOp N (betaAngle E) := by
      simp only [commOp_def, mul_assoc]
      have hmid : ∀ A B : Op N,
          dilationOp N (-betaAngle E) * (A * (dilationOp N (betaAngle E) *
            (dilationOp N (-betaAngle E) * (B * dilationOp N (betaAngle E))))) =
            dilationOp N (-betaAngle E) * (A * B * dilationOp N (betaAngle E)) := by
        intro A B
        rw [← mul_assoc (dilationOp N (betaAngle E)), dilationOp_mul_neg, one_mul, mul_assoc]
      rw [hmid, hmid, ← mul_sub, ← sub_mul]
    rw [hconj, commOp_confGen1_dynGamma, mul_smul_comm, smul_mul_assoc, ← rotDynVec2_def]
  rw [hc, smul_smul, neg_mul, Complex.I_mul_I, neg_neg, one_smul]

/-- Hermiticity of `\bar A_{1i}` under `modInner` for `E < 0` (`\eqref{bA}`). -/
theorem modInner_rotDynVec1_hermitian {N : ℕ} (hN : 1 ≤ N) (g : ℝ) {E : ℝ} (hE : E < 0)
    (i : Fin N) (f₁ f₂ : 𝓓(regDomainOpens N, ℂ)) :
    modInner N (rotDynVec1 N g E i (testFunToRegFun f₁)) (testFunToRegFun f₂) =
      modInner N (testFunToRegFun f₁) (rotDynVec1 N g E i (testFunToRegFun f₂)) := by
  rw [rotDynVec1_eq_neg_I_commOp]
  exact modInner_neg_I_commOp_hermitian (preservesTestFun_rotConfGen2 g E)
    (preservesTestFun_dynGamma g i) (modInner_rotConfGen2_hermitian hN g hE)
    (modInner_dynGamma_hermitian hN g i) f₁ f₂

/-- Hermiticity of `\bar A_{2i}` under `modInner` for `E < 0` (`\eqref{bA}`). -/
theorem modInner_rotDynVec2_hermitian {N : ℕ} (hN : 1 ≤ N) (g : ℝ) {E : ℝ} (hE : E < 0)
    (i : Fin N) (f₁ f₂ : 𝓓(regDomainOpens N, ℂ)) :
    modInner N (rotDynVec2 N g E i (testFunToRegFun f₁)) (testFunToRegFun f₂) =
      modInner N (testFunToRegFun f₁) (rotDynVec2 N g E i (testFunToRegFun f₂)) := by
  rw [rotDynVec2_eq_neg_I_commOp]
  exact modInner_neg_I_commOp_hermitian (preservesTestFun_rotConfGen1 g E)
    (preservesTestFun_dynGamma g i) (modInner_rotConfGen1_hermitian hN g hE)
    (modInner_dynGamma_hermitian hN g i) f₁ f₂

/-- Hermiticity of `\bar A_{\alpha i}` under `modInner` for `E < 0` (`\eqref{bgenL}`). -/
theorem modInner_rotDynVec_hermitian {N : ℕ} (hN : 1 ≤ N) (g : ℝ) {E : ℝ} (hE : E < 0)
    (α : Fin 3) (i : Fin N) (f₁ f₂ : 𝓓(regDomainOpens N, ℂ)) :
    modInner N (rotDynVec N g E α i (testFunToRegFun f₁)) (testFunToRegFun f₂) =
      modInner N (testFunToRegFun f₁) (rotDynVec N g E α i (testFunToRegFun f₂)) := by
  rcases (by omega : α = 0 ∨ α = 1 ∨ α = 2) with rfl | rfl | rfl
  · simpa using modInner_rotDynVec1_hermitian hN g hE i f₁ f₂
  · simpa using modInner_rotDynVec2_hermitian hN g hE i f₁ f₂
  · simpa [rotDynGamma_def, modInner_def, integral_neg] using
      modInner_dynGamma_hermitian hN g i f₁ f₂

/-- Adjointness `\bar A_{+i}^\dag = \bar A_{-i}` under `modInner` for `E < 0`
(`\eqref{Apm'}`). -/
theorem modInner_rotDynPlus_adjoint_rotDynMinus {N : ℕ} (hN : 1 ≤ N) (g : ℝ) {E : ℝ}
    (hE : E < 0) (i : Fin N) (f₁ f₂ : 𝓓(regDomainOpens N, ℂ)) :
    modInner N (rotDynPlus N g E i (testFunToRegFun f₁)) (testFunToRegFun f₂) =
      modInner N (testFunToRegFun f₁) (rotDynMinus N g E i (testFunToRegFun f₂)) := by
  have hp2 := preservesTestFun_rotDynVec2 g E i
  have hpg := preservesTestFun_dynGamma g i
  have hsubL : modInner N (rotDynVec2 N g E i (testFunToRegFun f₁) +
      Complex.I • (-dynGamma g i (testFunToRegFun f₁))) (testFunToRegFun f₂) =
      modInner N (rotDynVec2 N g E i (testFunToRegFun f₁)) (testFunToRegFun f₂) +
        modInner N (Complex.I • (-dynGamma g i (testFunToRegFun f₁))) (testFunToRegFun f₂) := by
    have ha := modInner_add_left (testFunToRegFun (testFunApplyOp hp2 f₁))
      (testFunToRegFun (testFunApplyOp (hpg.neg.smul Complex.I) f₁)) (testFunToRegFun f₂)
      (by simpa only [testFunToRegFun_extend] using
        testFun_integrable_modInner (testFunApplyOp hp2 f₁) f₂)
      (by simpa only [testFunToRegFun_extend] using
        testFun_integrable_modInner (testFunApplyOp (hpg.neg.smul Complex.I) f₁) f₂)
    simpa only [testFunToRegFun_applyOp, LinearMap.smul_apply, LinearMap.neg_apply] using ha
  have hsubR : modInner N (testFunToRegFun f₁) (rotDynVec2 N g E i (testFunToRegFun f₂) -
      Complex.I • (-dynGamma g i (testFunToRegFun f₂))) =
      modInner N (testFunToRegFun f₁) (rotDynVec2 N g E i (testFunToRegFun f₂)) -
        modInner N (testFunToRegFun f₁) (Complex.I • (-dynGamma g i (testFunToRegFun f₂))) := by
    have ha := modInner_add_right (testFunToRegFun f₁)
      (testFunToRegFun (testFunApplyOp hp2 f₂))
      (testFunToRegFun (-testFunApplyOp (hpg.neg.smul Complex.I) f₂))
      (by simpa only [testFunToRegFun_extend] using
        testFun_integrable_modInner f₁ (testFunApplyOp hp2 f₂))
      (by simpa only [testFunToRegFun_extend] using
        testFun_integrable_modInner f₁ (-testFunApplyOp (hpg.neg.smul Complex.I) f₂))
    rw [testFunToRegFun_neg, testFunToRegFun_applyOp, testFunToRegFun_applyOp,
      LinearMap.smul_apply, LinearMap.neg_apply,
      show rotDynVec2 N g E i (testFunToRegFun f₂) +
        -(Complex.I • (-dynGamma g i (testFunToRegFun f₂))) =
        rotDynVec2 N g E i (testFunToRegFun f₂) -
        Complex.I • (-dynGamma g i (testFunToRegFun f₂)) by abel,
      show -(Complex.I • (-dynGamma g i (testFunToRegFun f₂))) =
        (-1 : ℂ) • (Complex.I • (-dynGamma g i (testFunToRegFun f₂))) by simp,
      modInner_smul_right] at ha
    simpa [sub_eq_add_neg] using ha
  rw [rotDynPlus_def, rotDynMinus_def, LinearMap.add_apply, LinearMap.sub_apply,
    LinearMap.smul_apply, LinearMap.smul_apply, LinearMap.neg_apply, LinearMap.neg_apply,
    hsubL, hsubR, modInner_rotDynVec2_hermitian hN g hE i f₁ f₂, modInner_smul_left,
    modInner_smul_right,
    show -dynGamma g i (testFunToRegFun f₁) = (-1 : ℂ) • dynGamma g i (testFunToRegFun f₁) by
      simp,
    show -dynGamma g i (testFunToRegFun f₂) = (-1 : ℂ) • dynGamma g i (testFunToRegFun f₂) by
      simp,
    modInner_smul_left, modInner_smul_right, modInner_dynGamma_hermitian hN g i f₁ f₂]
  simp only [star_neg, star_one, Complex.star_def, Complex.conj_I]
  ring

/-- Adjointness `\bar A_{-i}^\dag = \bar A_{+i}` under `modInner` for `E < 0`
(`\eqref{Apm'}`). -/
theorem modInner_rotDynMinus_adjoint_rotDynPlus {N : ℕ} (hN : 1 ≤ N) (g : ℝ) {E : ℝ}
    (hE : E < 0) (i : Fin N) (f₁ f₂ : 𝓓(regDomainOpens N, ℂ)) :
    modInner N (rotDynMinus N g E i (testFunToRegFun f₁)) (testFunToRegFun f₂) =
      modInner N (testFunToRegFun f₁) (rotDynPlus N g E i (testFunToRegFun f₂)) := by
  have h := congrArg star (modInner_rotDynPlus_adjoint_rotDynMinus hN g hE i f₂ f₁)
  rw [modInner_conj_symm, modInner_conj_symm] at h; exact h.symm

/-! ### Ladder Generation, Spectral Positivity, and Irreducibility Weights -/

/-- Iterated `\bar K_+` generation `(k!) \Psi_{m,k} = \bar K_+^k \Psi_{m,0}`
(`dynCoul-archiv-final.tex:1209--1226`). -/
theorem waveFun_eq_iterated_rotConfPlus (N : ℕ) (g : ℝ) {E : ℝ} (hE : E < 0)
    (m : Fin N → ℕ) (k : ℕ) :
    (rotConfPlus N g E ^ k) (waveFun N g E m 0) = (Nat.factorial k : ℂ) • waveFun N g E m k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', mul_apply_eq_comp, ih, map_smul, rotConfPlus_waveFun N g hE m k, smul_smul,
      Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one,
      mul_comm (Nat.factorial k : ℂ)]

/-- Iterated `\bar K_+` generation for bosonic states `(k_r!) \Psi^{\mathrm{sym}}_{k_r; k} =
\bar K_+^{k_r} \Psi^{\mathrm{sym}}_{0; k}` (`dynCoul-archiv-final.tex:1301`). -/
theorem symWaveFun_eq_iterated_rotConfPlus (N : ℕ) (g : ℝ) {E : ℝ} (hE : E < 0)
    (k_r : ℕ) (k : Fin N → ℕ) :
    (rotConfPlus N g E ^ k_r) (symWaveFun N g E 0 k) =
      (Nat.factorial k_r : ℂ) • symWaveFun N g E k_r k := by
  induction k_r with
  | zero => simp
  | succ k_r ih =>
    rw [pow_succ', mul_apply_eq_comp, ih, map_smul, rotConfPlus_symWaveFun N g hE k_r k,
      smul_smul, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one,
      mul_comm (Nat.factorial k_r : ℂ)]

/-- Non-negativity `0 ≤ \alpha_l` for `2 ≤ N`, `0 ≤ g`. -/
theorem alphaQuantum_nonneg {N : ℕ} (hN : 2 ≤ N) {g : ℝ} (hg : 0 ≤ g) (l : ℕ) :
    0 ≤ alphaQuantum N g l := by
  rw [alphaQuantum_def, calogeroCoupling_def]
  have hN1 : (1 : ℝ) ≤ (N : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    linarith
  have hcg : 0 ≤ (1 / 2 : ℝ) * g * (N : ℝ) * ((N : ℝ) - 1) := by positivity
  have hN2 : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hl : (0 : ℝ) ≤ (l : ℝ) := Nat.cast_nonneg l
  linarith

/-- Strict positivity of the `\bar K_-` lowering coefficient `2 \alpha_l + k > 0` for
`2 ≤ N`, `0 ≤ g`, `1 ≤ k` (`\eqref{K-psi}`, ensuring irreducible lowest-weight multiplets). -/
theorem two_mul_alphaQuantum_add_pos {N : ℕ} (hN : 2 ≤ N) {g : ℝ} (hg : 0 ≤ g) (l : ℕ)
    {k : ℕ} (hk : 1 ≤ k) : 0 < 2 * alphaQuantum N g l + (k : ℝ) := by
  have ha := alphaQuantum_nonneg hN hg l
  have hk' : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  linarith

/-- Strict positivity of the energy-level denominator for `2 ≤ N`, `0 ≤ g`. -/
theorem calogeroCoupling_add_principalQuantum_pos {N : ℕ} (hN : 2 ≤ N) {g : ℝ} (hg : 0 ≤ g)
    (l k : ℕ) : 0 < calogeroCoupling N g + (principalQuantum l k : ℝ) + ((N : ℝ) - 3) / 2 := by
  have ha := alphaQuantum_nonneg hN hg l
  rw [alphaQuantum_def] at ha
  rw [principalQuantum_def]; push_cast
  linarith [Nat.cast_nonneg (α := ℝ) k]

/-- Unconstrained Schrödinger equation `H_\gamma \Psi_{m,k} = E_n \Psi_{m,k}` for `2 ≤ N`,
`0 ≤ g`, `0 < \gamma` (`\eqref{Hpsik}`). -/
theorem coulombHam_waveFun_of_two_le {N : ℕ} (hN : 2 ≤ N) {g : ℝ} (hg : 0 ≤ g) {γ : ℝ}
    (hγ : 0 < γ) (m : Fin N → ℕ) (k : ℕ) :
    let n := principalQuantum (∑ i : Fin N, m i) k
    let E := energyLevel N g γ n
    coulombHam N g γ (waveFun N g E m k) = (E : ℂ) • waveFun N g E m k :=
  coulombHam_waveFun g hγ m k (calogeroCoupling_add_principalQuantum_pos hN hg _ k)

/-- Unconstrained bosonic Schrödinger equation `\tilde H_\gamma \Psi^{\mathrm{sym}} =
E_n \Psi^{\mathrm{sym}}` for `2 ≤ N`, `0 ≤ g`, `0 < \gamma` (`\eqref{Hpsiksym}`). -/
theorem stdCoulombHam_symWaveFun_of_two_le {N : ℕ} (hN : 2 ≤ N) {g : ℝ} (hg : 0 ≤ g) {γ : ℝ}
    (hγ : 0 < γ) (k_r : ℕ) (k : Fin N → ℕ) :
    let n := principalQuantum (symOrbitalDeg k) k_r
    let E := energyLevel N g γ n
    stdCoulombHam N g γ 1 (symWaveFun N g E k_r k) = (E : ℂ) • symWaveFun N g E k_r k :=
  stdCoulombHam_symWaveFun g hγ k_r k (calogeroCoupling_add_principalQuantum_pos hN hg _ k_r)

end
end Papers.arxiv_2603_21325

