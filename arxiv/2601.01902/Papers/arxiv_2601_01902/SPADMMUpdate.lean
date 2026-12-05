module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Victory C. Obieke, Ameh Emmanuel Sunday,
   "An Energy Stable Approach for Learning Derivative Operators from Noisy Data for Maxwells
   Equations", arXiv:2601.01902 (v7), https://arxiv.org/abs/2601.01902. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2601_01902.SPADMMParam

import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv

/-!
# Structure-Preserving ADMM (SP-ADMM) Algorithm 1 and Energy Stability

Formalization of the over-relaxed structure-preserving ADMM algorithm (`\eqref{eq:sp-a-update}`–
`\eqref{eq:sp-u-update}`, Algorithm 1 ) in Section 3.3 of Victory C. Obieke
and Ameh Emmanuel Sunday, *An Energy-Stable Approach for Learning Derivative Operators from Noisy
Data for Maxwell's Equations* (`arXiv:2601.01902v7`), under standard Lean axioms. The QP
equivalence bridge to `\eqref{eq:full-qP}` and uniqueness identification are formalized in
`Papers.arxiv_2601_01902.SPADMM`, and finite-grid witnesses in
`Papers.arxiv_2601_01902.SPADMMWitness`.

## Main definitions

* `spSysMatrix`, `spPrimalUpdate`, `spAugLag`, `spRelax`, `spProjBox`, `spAdmmStep`, `spAdmmIter`,
  `spAdmmOutput`: over-relaxed SP-ADMM updates (`\eqref{eq:sp-a-update}`–`\eqref{eq:sp-u-update}`)
  and Algorithm 1.

## Main results

* SP-ADMM primal optimality (`isMinOn_spAugLag_iff_eq_spPrimalUpdate`), by-construction energy
  stability (`discreteEnergy_eq_const_spAdmmOutput`, `energy_stability_spAdmmOutput`), and
  fixed-point optimality (`spAdmmStep_fixedPoint_isMinOn`).

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2601_01902

open Set
open scoped BigOperators Matrix

/-! ### Private Euclidean Helpers -/

section PrivateHelpers

private lemma dotProduct_self_nonneg {ι : Type*} [Fintype ι] (v : ι → ℝ) : 0 ≤ v ⬝ᵥ v :=
  Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _

private lemma dotProduct_self_eq_zero_iff {ι : Type*} [Fintype ι] (v : ι → ℝ) :
    v ⬝ᵥ v = 0 ↔ v = 0 := by
  refine ⟨fun h ↦ funext fun i ↦ mul_self_eq_zero.mp ((Finset.sum_eq_zero_iff_of_nonneg
    (fun j _ ↦ mul_self_nonneg (v j))).mp h i (Finset.mem_univ i)), by rintro rfl; simp⟩

private lemma dotProduct_transpose_mulVec {m n : Type*} [Fintype m] [Fintype n]
    (A : Matrix m n ℝ) (u : m → ℝ) (v : n → ℝ) : (Aᵀ *ᵥ u) ⬝ᵥ v = u ⬝ᵥ (A *ᵥ v) := by
  rw [Matrix.mulVec_transpose, Matrix.dotProduct_mulVec]

private lemma dotProduct_add_self_expand {ι : Type*} [Fintype ι] (a b : ι → ℝ) :
    (a + b) ⬝ᵥ (a + b) = a ⬝ᵥ a + 2 * (a ⬝ᵥ b) + b ⬝ᵥ b := by
  simp only [dotProduct, Pi.add_apply, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

end PrivateHelpers

/-! ### Over-Relaxed SP-ADMM Updates and Algorithm 1 -/

section SPADMMBox

variable {R : ℕ}

/-- Over-relaxation map `\widehat{a} = α a + (1 - α) z` (`\eqref{eq:sp-relax}`). -/
def spRelax (alpha : ℝ) (a z : Fin R → ℝ) : Fin R → ℝ := alpha • a + (1 - alpha) • z

/-- Pointwise evaluation of `spRelax`. -/
@[simp, grind =] theorem spRelax_apply (alpha : ℝ) (a z : Fin R → ℝ) (j : Fin R) :
    spRelax alpha a z j = alpha * a j + (1 - alpha) * z j := by rfl

/-- Componentwise box projection `\Pi_{[-M, M]^R}` (`\eqref{eq:sp-z-update}`). -/
def spProjBox (M : ℝ) (v : Fin R → ℝ) : Fin R → ℝ := fun j ↦ max (-M) (min M (v j))

/-- Pointwise evaluation of `spProjBox`. -/
@[simp, grind =] theorem spProjBox_apply (M : ℝ) (v : Fin R → ℝ) (j : Fin R) :
    spProjBox M v j = max (-M) (min M (v j)) := by rfl

/-- When `0 ≤ M`, `spProjBox M v` belongs to `spBoxSet R M`. -/
theorem spProjBox_mem_spBoxSet {M : ℝ} (hM : 0 ≤ M) (v : Fin R → ℝ) :
    spProjBox M v ∈ spBoxSet R M := mem_spBoxSet.mpr fun j ↦ by
  rw [spProjBox_apply]; exact ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩

/-- Any vector already in `spBoxSet R M` is fixed by `spProjBox M`. -/
theorem spProjBox_eq_self_of_mem_spBoxSet {M : ℝ} {v : Fin R → ℝ} (hv : v ∈ spBoxSet R M) :
    spProjBox M v = v := funext fun j ↦ by
  have hj := mem_spBoxSet.mp hv j; rw [spProjBox_apply, min_eq_right hj.2, max_eq_right hj.1]

/-- Variational inequality characterizing `spProjBox M v` on `spBoxSet R M`. -/
theorem sub_spProjBox_dotProduct_le_zero {M : ℝ} (v : Fin R → ℝ) {a : Fin R → ℝ}
    (ha : a ∈ spBoxSet R M) : (v - spProjBox M v) ⬝ᵥ (a - spProjBox M v) ≤ 0 := by
  rw [dotProduct]; refine Finset.sum_nonpos fun j _ ↦ ?_
  have hj := mem_spBoxSet.mp ha j; simp only [Pi.sub_apply, spProjBox_apply]
  rcases le_or_gt (v j) (-M) with hlo | hlo
  · rw [min_eq_right (hlo.trans (hj.1.trans hj.2)), max_eq_left hlo]
    exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hlo) (sub_nonneg.mpr hj.1)
  · rcases le_or_gt (v j) M with hhi | hhi
    · rw [min_eq_right hhi, max_eq_right hlo.le, sub_self, zero_mul]
    · rw [min_eq_left hhi.le, max_eq_right (hj.1.trans hj.2)]
      exact mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hhi.le) (sub_nonpos.mpr hj.2)

end SPADMMBox

section SPADMMAlgorithm

variable {m : Type*} [Fintype m] {R : ℕ} (A : Matrix m (StencilIdx R) ℝ)

/-- Reduced SP-ADMM normal-equation system matrix `A_Sᵀ A_S + (λ + ρ) I`
(`\eqref{eq:sp-a-update}`). -/
def spSysMatrix (lam rho : ℝ) : Matrix (Fin R) (Fin R) ℝ :=
  (spDesignMatrix A)ᵀ * spDesignMatrix A + (lam + rho) • (1 : Matrix (Fin R) (Fin R) ℝ)

/-- Definitional formula for `spSysMatrix`. -/
theorem spSysMatrix_def (lam rho : ℝ) :
    spSysMatrix A lam rho =
      (spDesignMatrix A)ᵀ * spDesignMatrix A + (lam + rho) • (1 : Matrix (Fin R) (Fin R) ℝ) :=
  by rfl

/-- Invertibility of `spSysMatrix A lam rho` whenever `0 < lam + rho`. -/
theorem isUnit_det_spSysMatrix {lam rho : ℝ} (hpos : 0 < lam + rho) :
    IsUnit (spSysMatrix A lam rho).det := by
  rw [isUnit_iff_ne_zero]; intro hdet
  obtain ⟨v, hv_ne, hv_mul⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
  have hdot := congrArg (· ⬝ᵥ v) hv_mul
  rw [spSysMatrix_def, zero_dotProduct, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
    add_dotProduct, smul_dotProduct, smul_eq_mul, ← Matrix.mulVec_mulVec,
    dotProduct_transpose_mulVec] at hdot
  have h1 := dotProduct_self_nonneg (spDesignMatrix A *ᵥ v)
  have h2 := dotProduct_self_nonneg v
  exact hv_ne ((dotProduct_self_eq_zero_iff v).mp (by nlinarith))

variable (b : m → ℝ)

/-- SP-ADMM primal `a`-update (`\eqref{eq:sp-a-update}`):
`a^{k+1} = ((AS)ᵀ(AS) + (λ + ρ)I)⁻¹ ((AS)ᵀ b + ρ(z^k - u^k))`. -/
noncomputable def spPrimalUpdate (lam rho : ℝ) (z u : Fin R → ℝ) : Fin R → ℝ :=
  (spSysMatrix A lam rho)⁻¹ *ᵥ ((spDesignMatrix A)ᵀ *ᵥ b + rho • (z - u))

/-- Definitional formula for `spPrimalUpdate`. -/
theorem spPrimalUpdate_def (lam rho : ℝ) (z u : Fin R → ℝ) :
    spPrimalUpdate A b lam rho z u =
      (spSysMatrix A lam rho)⁻¹ *ᵥ ((spDesignMatrix A)ᵀ *ᵥ b + rho • (z - u)) := by rfl

/-- Pointwise evaluation of `spPrimalUpdate`. -/
@[simp, grind =] theorem spPrimalUpdate_apply (lam rho : ℝ) (z u : Fin R → ℝ) (j : Fin R) :
    spPrimalUpdate A b lam rho z u j =
      ((spSysMatrix A lam rho)⁻¹ *ᵥ ((spDesignMatrix A)ᵀ *ᵥ b + rho • (z - u))) j := by rfl

/-- Stationarity equation satisfied by `spPrimalUpdate`: `∇ f_S(a') + ρ (a' - z + u) = 0`. -/
theorem spPrimalUpdate_stationarity {lam rho : ℝ} (hpos : 0 < lam + rho) (z u : Fin R → ℝ) :
    spGrad A b lam (spPrimalUpdate A b lam rho z u) +
        rho • (spPrimalUpdate A b lam rho z u - z + u) = 0 := by
  have hsys : spSysMatrix A lam rho *ᵥ spPrimalUpdate A b lam rho z u =
      (spDesignMatrix A)ᵀ *ᵥ b + rho • (z - u) := by
    rw [spPrimalUpdate_def, Matrix.mulVec_mulVec,
      Matrix.mul_nonsing_inv _ (isUnit_det_spSysMatrix A hpos), Matrix.one_mulVec]
  ext j; have hj := congrFun hsys j
  rw [spSysMatrix_def, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
    ← Matrix.mulVec_mulVec] at hj
  simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul] at hj
  simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, Pi.zero_apply, smul_eq_mul, spGrad_apply]
  have hlin : ((spDesignMatrix A)ᵀ *ᵥ (spDesignMatrix A *ᵥ spPrimalUpdate A b lam rho z u - b)) j =
      ((spDesignMatrix A)ᵀ *ᵥ (spDesignMatrix A *ᵥ spPrimalUpdate A b lam rho z u)) j -
        ((spDesignMatrix A)ᵀ *ᵥ b) j := by rw [Matrix.mulVec_sub]; rfl
  rw [hlin]; linarith

/-- Scaled augmented Lagrangian subproblem objective for the SP-ADMM `a`-update. -/
noncomputable def spAugLag (lam rho : ℝ) (z u a : Fin R → ℝ) : ℝ :=
  spObj A b lam a + (rho / 2 : ℝ) * ((a - z + u) ⬝ᵥ (a - z + u))

/-- Pointwise evaluation of `spAugLag`. -/
@[simp, grind =] theorem spAugLag_apply (lam rho : ℝ) (z u a : Fin R → ℝ) :
    spAugLag A b lam rho z u a =
      spObj A b lam a + (rho / 2 : ℝ) * ((a - z + u) ⬝ᵥ (a - z + u)) := by rfl

private theorem spAugLag_eq_spPrimalUpdate_add {lam rho : ℝ} (hpos : 0 < lam + rho)
    (z u a : Fin R → ℝ) :
    spAugLag A b lam rho z u a = spAugLag A b lam rho z u (spPrimalUpdate A b lam rho z u) +
      (1 / 2 : ℝ) * ((spDesignMatrix A *ᵥ (a - spPrimalUpdate A b lam rho z u)) ⬝ᵥ
        (spDesignMatrix A *ᵥ (a - spPrimalUpdate A b lam rho z u))) +
      ((lam + rho) / 2 : ℝ) * ((a - spPrimalUpdate A b lam rho z u) ⬝ᵥ
        (a - spPrimalUpdate A b lam rho z u)) := by
  let a' := spPrimalUpdate A b lam rho z u; let v := a - a'
  have hsum : a' + v = a := by ext j; simp [v]
  have hsplit : (a' + v) - z + u = (a' - z + u) + v := by ext j; simp; ring
  have hgrad_dot : (spGrad A b lam a' + rho • (a' - z + u)) ⬝ᵥ v =
      spGrad A b lam a' ⬝ᵥ v + rho * ((a' - z + u) ⬝ᵥ v) := by
    rw [add_dotProduct, smul_dotProduct, smul_eq_mul]
  have hstat : spGrad A b lam a' ⬝ᵥ v + rho * ((a' - z + u) ⬝ᵥ v) = 0 := by
    rw [← hgrad_dot, spPrimalUpdate_stationarity A b hpos z u, zero_dotProduct]
  have hquad := dotProduct_add_self_expand (a' - z + u) v
  change spAugLag A b lam rho z u a = spAugLag A b lam rho z u a' +
    (1 / 2 : ℝ) * ((spDesignMatrix A *ᵥ v) ⬝ᵥ (spDesignMatrix A *ᵥ v)) +
    ((lam + rho) / 2 : ℝ) * (v ⬝ᵥ v)
  rw [← hsum, spAugLag_apply, spAugLag_apply, spObj_add_eq, hsplit, hquad]; linarith

/-- `spPrimalUpdate` is the unique global minimizer of `spAugLag A b lam rho z u` whenever
`0 < lam + rho`. -/
theorem isMinOn_spAugLag_iff_eq_spPrimalUpdate {lam rho : ℝ} (hpos : 0 < lam + rho)
    (z u a : Fin R → ℝ) :
    IsMinOn (spAugLag A b lam rho z u) Set.univ a ↔ a = spPrimalUpdate A b lam rho z u := by
  constructor
  · intro hmin
    have hle : spAugLag A b lam rho z u a ≤
        spAugLag A b lam rho z u (spPrimalUpdate A b lam rho z u) := hmin (mem_univ _)
    rw [spAugLag_eq_spPrimalUpdate_add A b hpos z u a] at hle
    have h1 := mul_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (dotProduct_self_nonneg (spDesignMatrix A *ᵥ (a - spPrimalUpdate A b lam rho z u)))
    have h2 := dotProduct_self_nonneg (a - spPrimalUpdate A b lam rho z u)
    have hpos2 : 0 < (lam + rho) / 2 := half_pos hpos
    exact sub_eq_zero.mp ((dotProduct_self_eq_zero_iff _).mp (le_antisymm (by nlinarith) h2))
  · rintro rfl v _
    change spAugLag A b lam rho z u (spPrimalUpdate A b lam rho z u) ≤ spAugLag A b lam rho z u v
    rw [spAugLag_eq_spPrimalUpdate_add A b hpos z u v]
    have h1 := mul_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (dotProduct_self_nonneg (spDesignMatrix A *ᵥ (v - spPrimalUpdate A b lam rho z u)))
    have h2 := mul_nonneg (by linarith : (0 : ℝ) ≤ (lam + rho) / 2)
      (dotProduct_self_nonneg (v - spPrimalUpdate A b lam rho z u)); linarith

/-- One over-relaxed SP-ADMM iteration `(a, z, u) ↦ (a', z', u')`
(`\eqref{eq:sp-a-update}`–`\eqref{eq:sp-u-update}`). -/
noncomputable def spAdmmStep (lam rho alpha M : ℝ)
    (state : (Fin R → ℝ) × (Fin R → ℝ) × (Fin R → ℝ)) :
    (Fin R → ℝ) × (Fin R → ℝ) × (Fin R → ℝ) :=
  let a' := spPrimalUpdate A b lam rho state.2.1 state.2.2
  let aHat := spRelax alpha a' state.2.1
  let z' := spProjBox M (aHat + state.2.2)
  (a', z', state.2.2 + aHat - z')

/-- Definitional formula for `spAdmmStep`. -/
theorem spAdmmStep_def (lam rho alpha M : ℝ) (a z u : Fin R → ℝ) :
    spAdmmStep A b lam rho alpha M (a, z, u) =
      let a' := spPrimalUpdate A b lam rho z u
      let aHat := spRelax alpha a' z
      let z' := spProjBox M (aHat + u)
      (a', z', u + aHat - z') := by rfl

/-- First component of `spAdmmStep` equals `spPrimalUpdate`. -/
@[simp, grind =] theorem spAdmmStep_fst (lam rho alpha M : ℝ)
    (state : (Fin R → ℝ) × (Fin R → ℝ) × (Fin R → ℝ)) :
    (spAdmmStep A b lam rho alpha M state).1 =
      spPrimalUpdate A b lam rho state.2.1 state.2.2 := by rfl

/-- Second component of `spAdmmStep` equals the box projection of `\widehat{a}' + u`. -/
@[simp, grind =] theorem spAdmmStep_snd_fst (lam rho alpha M : ℝ)
    (state : (Fin R → ℝ) × (Fin R → ℝ) × (Fin R → ℝ)) :
    (spAdmmStep A b lam rho alpha M state).2.1 = spProjBox M
      (spRelax alpha (spPrimalUpdate A b lam rho state.2.1 state.2.2) state.2.1 + state.2.2) :=
  by rfl

/-- Third component of `spAdmmStep` equals `u + \widehat{a}' - z'`. -/
@[simp, grind =] theorem spAdmmStep_snd_snd (lam rho alpha M : ℝ)
    (state : (Fin R → ℝ) × (Fin R → ℝ) × (Fin R → ℝ)) :
    (spAdmmStep A b lam rho alpha M state).2.2 =
      state.2.2 + spRelax alpha (spPrimalUpdate A b lam rho state.2.1 state.2.2) state.2.1 -
        spProjBox M (spRelax alpha (spPrimalUpdate A b lam rho state.2.1 state.2.2) state.2.1 +
          state.2.2) := by rfl

end SPADMMAlgorithm

section SPADMMIter

/-- Algorithm 1 iterate sequence `(a^k, z^k, u^k)` supporting an optional
adaptive penalty schedule `rhoSeq : ℕ → ℝ` (Step 8 of Algorithm 1). -/
noncomputable def spAdmmIter {m : Type*} [Fintype m] {R : ℕ}
    (A : Matrix m (StencilIdx R) ℝ) (b : m → ℝ) (lam : ℝ) (rhoSeq : ℕ → ℝ)
    (alpha M : ℝ) (z0 u0 : Fin R → ℝ) :
    ℕ → (Fin R → ℝ) × (Fin R → ℝ) × (Fin R → ℝ)
  | 0 => (z0, z0, u0)
  | k + 1 => spAdmmStep A b lam (rhoSeq k) alpha M (spAdmmIter A b lam rhoSeq alpha M z0 u0 k)

variable {m : Type*} [Fintype m] {R : ℕ} (A : Matrix m (StencilIdx R) ℝ) (b : m → ℝ)

/-- Zero-step evaluation of `spAdmmIter`. -/
@[simp, grind =] theorem spAdmmIter_zero (lam : ℝ) (rhoSeq : ℕ → ℝ) (alpha M : ℝ)
    (z0 u0 : Fin R → ℝ) : spAdmmIter A b lam rhoSeq alpha M z0 u0 0 = (z0, z0, u0) := by rfl

/-- Successor step of `spAdmmIter`. -/
@[simp, grind =] theorem spAdmmIter_succ (lam : ℝ) (rhoSeq : ℕ → ℝ) (alpha M : ℝ)
    (z0 u0 : Fin R → ℝ) (k : ℕ) :
    spAdmmIter A b lam rhoSeq alpha M z0 u0 (k + 1) =
      spAdmmStep A b lam (rhoSeq k) alpha M (spAdmmIter A b lam rhoSeq alpha M z0 u0 k) := by rfl

/-- Final skew stencil `w_{\mathrm{SP}} = S z^K` returned by Algorithm 1. -/
noncomputable def spAdmmOutput (lam : ℝ) (rhoSeq : ℕ → ℝ) (alpha M : ℝ) (z0 u0 : Fin R → ℝ)
    (K : ℕ) : StencilIdx R → ℝ :=
  skewParamMat R *ᵥ (spAdmmIter A b lam rhoSeq alpha M z0 u0 K).2.1

/-- Definitional formula for `spAdmmOutput`. -/
theorem spAdmmOutput_def (lam : ℝ) (rhoSeq : ℕ → ℝ) (alpha M : ℝ) (z0 u0 : Fin R → ℝ) (K : ℕ) :
    spAdmmOutput A b lam rhoSeq alpha M z0 u0 K =
      skewParamMat R *ᵥ (spAdmmIter A b lam rhoSeq alpha M z0 u0 K).2.1 := by rfl

/-- Every Algorithm 1 output `w_{\mathrm{SP}} = S z^K` is skew-symmetric by construction. -/
theorem isSkewStencil_spAdmmOutput (lam : ℝ) (rhoSeq : ℕ → ℝ) (alpha M : ℝ) (z0 u0 : Fin R → ℝ)
    (K : ℕ) : IsSkewStencil (spAdmmOutput A b lam rhoSeq alpha M z0 u0 K) :=
  isSkewStencil_skewParamMat_mulVec R _

/-- Every Algorithm 1 output satisfies `constraintMatrix R *ᵥ w_{\mathrm{SP}} = 0`. -/
theorem constraintMatrix_mulVec_spAdmmOutput (lam : ℝ) (rhoSeq : ℕ → ℝ) (alpha M : ℝ)
    (z0 u0 : Fin R → ℝ) (K : ℕ) :
    constraintMatrix R *ᵥ spAdmmOutput A b lam rhoSeq alpha M z0 u0 K = 0 :=
  constraintMatrix_mulVec_skewParamMat_mulVec R _

/-- Every Algorithm 1 output produces a skew-symmetric convolution matrix `Dᵀ = -D`. -/
theorem transpose_convMatrix_spAdmmOutput {N : ℕ} (lam : ℝ) (rhoSeq : ℕ → ℝ) (alpha M : ℝ)
    (z0 u0 : Fin R → ℝ) (K : ℕ) :
    (convMatrix (N := N) (spAdmmOutput A b lam rhoSeq alpha M z0 u0 K))ᵀ =
      -convMatrix (N := N) (spAdmmOutput A b lam rhoSeq alpha M z0 u0 K) :=
  transpose_convMatrix_skewParamMat_mulVec _

/-- Exact discrete electromagnetic energy conservation for any semi-discrete Maxwell solution
driven by the SP-ADMM output stencil at any iteration `K`. -/
theorem discreteEnergy_eq_const_spAdmmOutput {N : ℕ} [NeZero N] (dx : ℝ) (lam : ℝ)
    (rhoSeq : ℕ → ℝ) (alpha M : ℝ) (z0 u0 : Fin R → ℝ) (K : ℕ) {E H : ℝ → ZMod N → ℝ}
    (hsol : IsSemiDiscreteMaxwell (convOp (spAdmmOutput A b lam rhoSeq alpha M z0 u0 K)) E H)
    (t t₀ : ℝ) : discreteEnergy dx (E t) (H t) = discreteEnergy dx (E t₀) (H t₀) :=
  discreteEnergy_eq_const_of_isSkewAdjoint
    (isSkewAdjointWrt_convOp_skewParamMat_mulVec dx _) hsol t t₀

/-- Structural energy stability (`‖E(t)‖² + ‖H(t)‖² = ‖E(0)‖² + ‖H(0)‖²`) for any semi-discrete
Maxwell solution with the SP-ADMM stencil `spAdmmOutput ... K` (Section 3.3). -/
theorem energy_stability_spAdmmOutput {N : ℕ} [NeZero N] (dx : ℝ) (lam : ℝ) (rhoSeq : ℕ → ℝ)
    (alpha M : ℝ) (z0 u0 : Fin R → ℝ) (K : ℕ) {E H : ℝ → ZMod N → ℝ}
    (hsol : IsSemiDiscreteMaxwell (convOp (spAdmmOutput A b lam rhoSeq alpha M z0 u0 K)) E H)
    (t : ℝ) :
    discreteL2NormSq dx (E t) + discreteL2NormSq dx (H t) =
      discreteL2NormSq dx (E 0) + discreteL2NormSq dx (H 0) := by
  have h := discreteEnergy_eq_const_spAdmmOutput A b dx lam rhoSeq alpha M z0 u0 K hsol t 0
  rw [discreteEnergy_def, discreteEnergy_def] at h; linarith

/-- Fixed-point optimality theorem for over-relaxed SP-ADMM (`0 ≤ lam`, `0 < rho`, `alpha ≠ 0`,
`0 ≤ M`, covering over-relaxation `alpha ∈ (1, 2)`). -/
theorem spAdmmStep_fixedPoint_isMinOn {lam rho alpha M : ℝ} (hlam : 0 ≤ lam) (hrho : 0 < rho)
    (halpha : alpha ≠ 0) (hM : 0 ≤ M) {a z u : Fin R → ℝ}
    (hfix : spAdmmStep A b lam rho alpha M (a, z, u) = (a, z, u)) :
    a = z ∧ a ∈ spBoxSet R M ∧ IsMinOn (spObj A b lam) (spBoxSet R M) a ∧
      IsSkewStencil (skewParamMat R *ᵥ a) := by
  have ha_eq : spPrimalUpdate A b lam rho z u = a := by simpa using congrArg Prod.fst hfix
  have hz_eq : spProjBox M (spRelax alpha (spPrimalUpdate A b lam rho z u) z + u) = z := by
    simpa using congrArg (Prod.fst ∘ Prod.snd) hfix
  have hu_eq : u + spRelax alpha (spPrimalUpdate A b lam rho z u) z -
      spProjBox M (spRelax alpha (spPrimalUpdate A b lam rho z u) z + u) = u := by
    simpa using congrArg (Prod.snd ∘ Prod.snd) hfix
  rw [ha_eq] at hz_eq hu_eq; rw [hz_eq] at hu_eq
  have hrel_eq : spRelax alpha a z = z := funext fun j ↦ by
    have hj := congrFun hu_eq j; simp only [Pi.sub_apply, Pi.add_apply] at hj; linarith
  have haz : a = z := funext fun j ↦ by
    have hj := congrFun hrel_eq j; rw [spRelax_apply] at hj
    exact sub_eq_zero.mp ((mul_eq_zero.mp (by linarith : alpha * (a j - z j) = 0)).resolve_left
      halpha)
  have hz_a : spProjBox M (a + u) = a := by
    rw [hrel_eq.trans haz.symm] at hz_eq; exact hz_eq.trans haz.symm
  refine ⟨haz, hz_a ▸ spProjBox_mem_spBoxSet hM (a + u), fun v hv ↦ ?_,
    isSkewStencil_skewParamMat_mulVec R a⟩
  have hstat := spPrimalUpdate_stationarity A b (by linarith : 0 < lam + rho) z u
  rw [ha_eq, show a - z + u = u by rw [← haz, sub_self, zero_add]] at hstat
  have hgrad_eq : spGrad A b lam a = -(rho • u) := eq_neg_of_add_eq_zero_left hstat
  have hvi := sub_spProjBox_dotProduct_le_zero (a + u) hv
  rw [hz_a, add_sub_cancel_left] at hvi
  have hgrad_nn : 0 ≤ spGrad A b lam a ⬝ᵥ (v - a) := by
    rw [hgrad_eq, neg_dotProduct, smul_dotProduct, smul_eq_mul]; nlinarith [hrho.le]
  have hexp := spObj_add_eq A b lam a (v - a); rw [show a + (v - a) = v by ext j; simp] at hexp
  have hnn1 := mul_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (dotProduct_self_nonneg (spDesignMatrix A *ᵥ (v - a)))
  have hnn2 := mul_nonneg (by positivity : (0 : ℝ) ≤ lam / 2) (dotProduct_self_nonneg (v - a))
  change spObj A b lam a ≤ spObj A b lam v; linarith

end SPADMMIter

end Papers.arxiv_2601_01902
