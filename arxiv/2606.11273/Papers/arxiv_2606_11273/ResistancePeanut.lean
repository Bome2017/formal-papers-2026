module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anna Broms, Anna-Karin Tornberg, and Alex H.
   Barnett, "Preconditioning for near-contacts in large 2D Stokes flows: a locally compressed
   method of fundamental solutions", arXiv:2606.11273v1, https://arxiv.org/abs/2606.11273v1.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Mathlib.Data.Matrix.ColumnRowPartitioned
public import Papers.arxiv_2606_11273.MobiusAndPeanut
public import Papers.arxiv_2606_11273.ResistanceMFS

/-!
# Resistance Peanut Compression, Force/Torque Extraction, and Full Algorithms 2--3

This module formalizes Sections 3.3, 3.4, 3.5, and the Section 5 "Combining fine sources" remark of
`arXiv:2606.11273v1` under standard Lean axioms:

1. **Resistance peanut compression** (Section 3.3, `\eqref{peanut}`, `\eqref{Amat}`,
   `\eqref{correction}`, `\eqref{total_corr}`): coarse and fine peanut evaluation matrices
   `resCMatrix` and `resDMatrix`, end-to-end coarse-to-coarse compression matrix `resAMatrix`, its
   backward-stable compact SVD factorization, TSVD least-squares characterization
   `peanut_res_leastSquares`, total coarse source accumulation `resTotalCoarseStrengths`, and
   exterior homogeneous Stokes PDE satisfaction of the compressed coarse flow.
2. **Combining coincident fine proxy sources** (Section 5 Remark "Combining fine sources",
   `main.tex:2561--2565`): exact additive reduction of non-rotating fine proxy Stokeslet sums
   across multiple contacts on each particle.
3. **Force and torque extraction** (Section 3.4, `\eqref{force_eq}`, `\eqref{force_syst}`,
   `\eqref{two_force}`, `\eqref{force_ext}`, Remark "Fine sources are needed"): individual-body
   force/torque summation `resBodyForceTorqueFromSources`, exact connection to hydrodynamic
   traction via 2D Stokes Gauss's law (`resBodyForceTorque_eq_neg_hydrodynamic`), repaired pair
   extraction matrix `resEftMatrix`, and total pair force preservation under far-field matching
   (`total_pair_force_preserved_of_farField`).
4. **Full resistance algorithm and fast matrix-vector apply** (Section 3.5, Algorithms 2 and 3,
   Remark "Fast pair corrections"): `resPeanutMatvec`
   and both precomputed sparse matrices (`resPairCoarseLiftMatrix` and `resPairFlowCorrMatrix`),
   exact isolated-pair identity reduction `resPeanutMatvec_fin_two_eq_id`, and
   `resPeanutPostprocess` force/torque and `flowEval` strength recovery
   (`resPeanutPostprocess_fin_two_forces_eq`).

## Main declarations

All declarations live in `Papers.arxiv_2606_11273`:

* `resCMatrix`, `resCMatrix_mulVec`, `resDMatrix`, `resDMatrix_mulVec`, `resAMatrix`,
  `resAMatrix_mulVec_elim_eq_of_svd`, `peanut_res_leastSquares`,
  `resCorrectedPairCoarseStrengths`, `resTotalCoarseStrengths`, `mfsPeanutCoarseVel`,
  `mfsPeanutCoarsePress`, `isHomogeneousStokesOn_mfsPeanutCoarseFlow`.
* `combinedFineProxyStrengths`, `stokesletSumVel_combineFineProxyStrengths`,
  `stokesletSumPress_combineFineProxyStrengths`, `stokesletSumVel_combineFineProxyAndEllipse`.
* `resBodyForceFromSources`, `resBodyTorqueFromSources`, `resBodyForceTorqueFromSources`,
  `resBodyForceTorqueFromSources_eq_coords`, `resBodyForceTorque_eq_neg_hydrodynamic`,
  `resEftMatrix`, `resEftMatrixNoSign`, `resEftMatrix_mulVec_eq`,
  `resTwoBodyForceTorque_eq_add_resEftMatrix`, `total_pair_force_preserved_of_farField`.
* `resPeanutMatvec`, `resPairCoarseLiftMatrix`, `resPairFlowCorrMatrix`,
  `resPeanutMatvec_eq_global_plus_local`, `resPeanutMatvec_fin_two_eq_id`, `ResPeanutOutput`,
  `resPeanutPostprocess`, `resPeanutPostprocess_betaPairs_eq_of_svd`,
  `resPeanutPostprocess_fin_two_forces_eq`.

## Source correspondence

* `\label{sec:peanut}`,
  `\label{Amat}` (Section 3.3, `main.tex:1607`, `1613--1635`, `1640--1653`, `1754--1787`,
  `1860--1868`): `resCMatrix`, `resDMatrix`, `resAMatrix`, `peanut_res_leastSquares`,
  `resCorrectedPairCoarseStrengths`, `resTotalCoarseStrengths`, `mfsPeanutCoarseVel`,
  `isHomogeneousStokesOn_mfsPeanutCoarseFlow`.
* Section 5 Remark "Combining fine sources" (`main.tex:2561--2565`):
  `combinedFineProxyStrengths`, `stokesletSumVel_combineFineProxyStrengths`,
  `stokesletSumPress_combineFineProxyStrengths`, `stokesletSumVel_combineFineProxyAndEllipse`.
* `\label{force_eq}`, Remark
  "Fine sources are needed" (Section 3.4, `main.tex:1888--1904`, `1906--1920`, `1923--1925`):
  `resBodyForceTorqueFromSources`, `resBodyForceTorque_eq_neg_hydrodynamic`, `resEftMatrix`,
  `resEftMatrix_mulVec_eq`, `resTwoBodyForceTorque_eq_add_resEftMatrix`,
  `total_pair_force_preserved_of_farField`.
* `\label{sec:res_solve}`, Remark "Fast pair
  corrections" (Section 3.5, `main.tex:1934--1940`, `1952--1956`, `1974--1976`, `2008--2010`,
  `2064--2068`): `resPeanutMatvec`, `resPairCoarseLiftMatrix`, `resPairFlowCorrMatrix`,
  `resPeanutMatvec_fin_two_eq_id`, `resPeanutPostprocess`, `resPeanutPostprocess_fin_two_forces_eq`.

## Formalization Notes

* In Section 3.4 (`\eqref{two_force}`, `\eqref{force_ext}`, `main.tex:1907--1920`) and
  Algorithm 2 (`main.tex:2045--2046`), `arXiv:2606.11273v1`:
  1. `\eqref{two_force}` and `\eqref{force_ext}` write un-transposed $\mathbf{K}$ (`2N_c \times
     3`) and $\boldsymbol{\mathcal{K}}^{(1,2)}, \boldsymbol{\mathcal{K}}^{(2,1)}$ (`2N_f \times
     3`) instead of their transposes (`3 \times 2N_c` and `3 \times 2N_f`), conflicting with
     `\eqref{force_syst}` and `E_{ft}^{(1,k)} \in \mathbb{R}^{6 \times 4N_c}`;
  2. `\eqref{force_ext}` and Algorithm 2 omit the leading minus sign on
     $-(F^{(1\text{-}2)})^+ \begin{bmatrix} 0 & Q^{(2,1)} \\ Q^{(1,2)} & 0 \end{bmatrix}$ from
     `\eqref{bfm}` and `\eqref{Amat}`. `resEftMatrix` and `resPeanutPostprocess` formalize the
     corrected transposed and negated formulas (concrete counterexamples appear in
     `Papers.arxiv_2606_11273.ResistanceWitnesses`).
* Note on Algorithm 3 Step 2b (`main.tex:2099`): `H^{(k,i)}` in Step 2b denotes evaluation of the
  one-body basis at the *coarse* collocation nodes `X^{(i)}` (`resHMatrix μ (X i) (X k) (Y k)`),
  rather than the `2M_f \times 2M_c` fine-node matrix from Section 3.2.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2606_11273

open Asymptotics Filter Matrix Set TauCeti.PDE

section Helpers

private lemma nodalVecEquiv_symm_eq_rp {N : ℕ} (v : Fin N × Fin 2 → ℝ) :
    nodalVecEquiv.symm v = fun n ↦ WithLp.toLp 2 fun b ↦ v (n, b) := by
  ext n b
  rw [nodalVecEquiv_symm_apply]

private lemma stokesletSumVel_add_lam_rp {ι : Type*} [Fintype ι] (μ : ℝ)
    (y lam₁ lam₂ : ι → EuclideanSpace ℝ (Fin 2)) (x : EuclideanSpace ℝ (Fin 2)) :
    stokesletSumVel μ y (lam₁ + lam₂) x =
      stokesletSumVel μ y lam₁ x + stokesletSumVel μ y lam₂ x := by
  simp only [stokesletSumVel_def, Pi.add_apply, planarStokesletVel_add_force,
    Finset.sum_add_distrib]

private lemma stokesletSumPress_add_lam_rp {ι : Type*} [Fintype ι]
    (y lam₁ lam₂ : ι → EuclideanSpace ℝ (Fin 2)) (x : EuclideanSpace ℝ (Fin 2)) :
    stokesletSumPress y (lam₁ + lam₂) x =
      stokesletSumPress y lam₁ x + stokesletSumPress y lam₂ x := by
  simp only [stokesletSumPress_def, Pi.add_apply, stokesletPress_add_force,
    Finset.sum_add_distrib]

private lemma isHomogeneousStokesOn_sum_rp {ι : Type*}
    {Ω : Set (EuclideanSpace ℝ (Fin 2))} (hΩ : IsOpen Ω) {ν : ℝ} (s : Finset ι)
    {u : ι → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    {p : ι → EuclideanSpace ℝ (Fin 2) → ℝ}
    (hs : ∀ i ∈ s, IsHomogeneousStokesOn Ω ν (u i) (p i)) :
    IsHomogeneousStokesOn Ω ν (fun x ↦ ∑ i ∈ s, u i x) (fun x ↦ ∑ i ∈ s, p i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using isHomogeneousStokesOn_const Ω ν (0 : EuclideanSpace ℝ (Fin 2)) 0
  | @insert a s ha ih =>
    have ha_sol := isHomogeneousStokesOn_iff.mp (hs a (Finset.mem_insert_self a s))
    have hs_sol := isHomogeneousStokesOn_iff.mp
      (ih fun i hi ↦ hs i (Finset.mem_insert_of_mem hi))
    have hsum := ha_sol.add hΩ hs_sol
    rw [add_zero] at hsum
    rw [isHomogeneousStokesOn_iff]
    convert hsum using 1 <;> ext x <;> simp [Finset.sum_insert ha]

end Helpers

/-! ### Section 3.3: Resistance peanut compression and total coarse strengths -/

section ResistancePeanutCompression

/-- Coarse peanut evaluation matrix $C^{(1\text{-}2)} = \mathbb{S}(z, Y^{(1\text{-}2)}) \in
\mathbb{R}^{2M_p \times 2(N_1 + N_2)}$ (`\eqref{peanut}`, `main.tex:1765`). -/
def resCMatrix {Mp N₁ N₂ : ℕ} (μ : ℝ)
    (z : Fin Mp → EuclideanSpace ℝ (Fin 2))
    (Y₁ : Fin N₁ → EuclideanSpace ℝ (Fin 2))
    (Y₂ : Fin N₂ → EuclideanSpace ℝ (Fin 2)) :
    Matrix (Fin Mp × Fin 2) ((Fin N₁ × Fin 2) ⊕ (Fin N₂ × Fin 2)) ℝ :=
  Matrix.fromCols (mfsBlockMatrix μ z Y₁) (mfsBlockMatrix μ z Y₂)

/-- Definitional unfolding of `resCMatrix`. -/
theorem resCMatrix_def {Mp N₁ N₂ : ℕ} (μ : ℝ)
    (z : Fin Mp → EuclideanSpace ℝ (Fin 2))
    (Y₁ : Fin N₁ → EuclideanSpace ℝ (Fin 2))
    (Y₂ : Fin N₂ → EuclideanSpace ℝ (Fin 2)) :
    resCMatrix μ z Y₁ Y₂ = Matrix.fromCols (mfsBlockMatrix μ z Y₁) (mfsBlockMatrix μ z Y₂) := rfl

/-- Applying `resCMatrix` to compressed coarse pair strengths `lamTilde` evaluates
`mfsResPairCorrVel` at the peanut separation nodes `z`. -/
@[simp, grind =]
theorem resCMatrix_mulVec {Mp N₁ N₂ : ℕ} (μ : ℝ)
    (z : Fin Mp → EuclideanSpace ℝ (Fin 2))
    (Y₁ : Fin N₁ → EuclideanSpace ℝ (Fin 2))
    (Y₂ : Fin N₂ → EuclideanSpace ℝ (Fin 2))
    (lamTilde : (Fin N₁ × Fin 2) ⊕ (Fin N₂ × Fin 2) → ℝ) :
    resCMatrix μ z Y₁ Y₂ *ᵥ lamTilde =
      sampleNodalVel z (mfsResPairCorrVel μ Y₁ Y₂ lamTilde) := by
  have hsplit : lamTilde = Sum.elim (lamTilde ∘ Sum.inl) (lamTilde ∘ Sum.inr) := by
    ext (q | q) <;> rfl
  rw [resCMatrix_def]
  conv_lhs => rw [hsplit, Matrix.fromCols_mulVec_sumElim]
  ext ⟨p, a⟩
  rw [Pi.add_apply, sampleNodalVel_apply, mfsResPairCorrVel_def, stokesletSumVel_sum_elim,
    PiLp.add_apply, mfsBlockMatrix_mulVec, mfsBlockMatrix_mulVec, nodalVecEquiv_symm_eq_rp,
    nodalVecEquiv_symm_eq_rp]

/-- Fine peanut evaluation matrix $D^{(1\text{-}2)} = \mathbb{S}(z, \mathcal{Y}^{(1\text{-}2)})
\in \mathbb{R}^{2M_p \times 2(N_{f,1} + N_{f,2})}$ (`\eqref{peanut}`, `main.tex:1765`). -/
def resDMatrix {Mp Nf₁ Nf₂ : ℕ} (μ : ℝ)
    (z : Fin Mp → EuclideanSpace ℝ (Fin 2))
    (Yf₁ : Fin Nf₁ → EuclideanSpace ℝ (Fin 2))
    (Yf₂ : Fin Nf₂ → EuclideanSpace ℝ (Fin 2)) :
    Matrix (Fin Mp × Fin 2) ((Fin Nf₁ × Fin 2) ⊕ (Fin Nf₂ × Fin 2)) ℝ :=
  Matrix.fromCols (mfsBlockMatrix μ z Yf₁) (mfsBlockMatrix μ z Yf₂)

/-- Definitional unfolding of `resDMatrix`. -/
theorem resDMatrix_def {Mp Nf₁ Nf₂ : ℕ} (μ : ℝ)
    (z : Fin Mp → EuclideanSpace ℝ (Fin 2))
    (Yf₁ : Fin Nf₁ → EuclideanSpace ℝ (Fin 2))
    (Yf₂ : Fin Nf₂ → EuclideanSpace ℝ (Fin 2)) :
    resDMatrix μ z Yf₁ Yf₂ =
      Matrix.fromCols (mfsBlockMatrix μ z Yf₁) (mfsBlockMatrix μ z Yf₂) := rfl

/-- Applying `resDMatrix` to fine strengths `beta` evaluates `mfsResPairCorrVel` at the peanut
separation nodes `z`. -/
@[simp, grind =]
theorem resDMatrix_mulVec {Mp Nf₁ Nf₂ : ℕ} (μ : ℝ)
    (z : Fin Mp → EuclideanSpace ℝ (Fin 2))
    (Yf₁ : Fin Nf₁ → EuclideanSpace ℝ (Fin 2))
    (Yf₂ : Fin Nf₂ → EuclideanSpace ℝ (Fin 2))
    (beta : (Fin Nf₁ × Fin 2) ⊕ (Fin Nf₂ × Fin 2) → ℝ) :
    resDMatrix μ z Yf₁ Yf₂ *ᵥ beta =
      sampleNodalVel z (mfsResPairCorrVel μ Yf₁ Yf₂ beta) := by
  have hsplit : beta = Sum.elim (beta ∘ Sum.inl) (beta ∘ Sum.inr) := by
    ext (q | q) <;> rfl
  rw [resDMatrix_def]
  conv_lhs => rw [hsplit, Matrix.fromCols_mulVec_sumElim]
  ext ⟨p, a⟩
  rw [Pi.add_apply, sampleNodalVel_apply, mfsResPairCorrVel_def, stokesletSumVel_sum_elim,
    PiLp.add_apply, mfsBlockMatrix_mulVec, mfsBlockMatrix_mulVec, nodalVecEquiv_symm_eq_rp,
    nodalVecEquiv_symm_eq_rp]

/-- End-to-end resistance peanut coarse-to-coarse compression matrix
$A^{(1\text{-}2)} = -(C^{(1\text{-}2)})^+ D^{(1\text{-}2)} (F^{(1\text{-}2)})^+
\begin{bmatrix} 0 & Q^{(2,1)} \\ Q^{(1,2)} & 0 \end{bmatrix}$ (`\eqref{Amat}`, `main.tex:1862`). -/
def resAMatrix {Mf₁ Mf₂ Nf₁ Nf₂ Mp N₁ N₂ : ℕ} (μ : ℝ)
    (z : Fin Mp → EuclideanSpace ℝ (Fin 2))
    (Xf₁ : Fin Mf₁ → EuclideanSpace ℝ (Fin 2))
    (Xf₂ : Fin Mf₂ → EuclideanSpace ℝ (Fin 2))
    (Yf₁ : Fin Nf₁ → EuclideanSpace ℝ (Fin 2))
    (Yf₂ : Fin Nf₂ → EuclideanSpace ℝ (Fin 2))
    (Y₁ : Fin N₁ → EuclideanSpace ℝ (Fin 2))
    (Y₂ : Fin N₂ → EuclideanSpace ℝ (Fin 2))
    (tol_c tol_f : ℝ) :
    Matrix ((Fin N₁ × Fin 2) ⊕ (Fin N₂ × Fin 2))
      ((Fin N₁ × Fin 2) ⊕ (Fin N₂ × Fin 2)) ℝ :=
  -((resCMatrix μ z Y₁ Y₂).truncSvdPinv tol_c *
    resDMatrix μ z Yf₁ Yf₂ *
    (resFMatrix μ Xf₁ Xf₂ Yf₁ Yf₂).truncSvdPinv tol_f *
    Matrix.fromBlocks 0 (resQMatrix μ Xf₁ Y₂) (resQMatrix μ Xf₂ Y₁) 0)

/-- Definitional unfolding of `resAMatrix`. -/
theorem resAMatrix_def {Mf₁ Mf₂ Nf₁ Nf₂ Mp N₁ N₂ : ℕ} (μ : ℝ)
    (z : Fin Mp → EuclideanSpace ℝ (Fin 2))
    (Xf₁ : Fin Mf₁ → EuclideanSpace ℝ (Fin 2))
    (Xf₂ : Fin Mf₂ → EuclideanSpace ℝ (Fin 2))
    (Yf₁ : Fin Nf₁ → EuclideanSpace ℝ (Fin 2))
    (Yf₂ : Fin Nf₂ → EuclideanSpace ℝ (Fin 2))
    (Y₁ : Fin N₁ → EuclideanSpace ℝ (Fin 2))
    (Y₂ : Fin N₂ → EuclideanSpace ℝ (Fin 2))
    (tol_c tol_f : ℝ) :
    resAMatrix μ z Xf₁ Xf₂ Yf₁ Yf₂ Y₁ Y₂ tol_c tol_f =
      -((resCMatrix μ z Y₁ Y₂).truncSvdPinv tol_c *
        resDMatrix μ z Yf₁ Yf₂ *
        (resFMatrix μ Xf₁ Xf₂ Yf₁ Yf₂).truncSvdPinv tol_f *
        Matrix.fromBlocks 0 (resQMatrix μ Xf₁ Y₂) (resQMatrix μ Xf₂ Y₁) 0) := rfl

/-- **Backward-stable SVD apply through the peanut compression stack (`main.tex:1775--1784`).**
Given compact SVDs $C = U_c \Sigma_c V_c^T$ and $F = U_f \Sigma_f V_f^T$, applying `resAMatrix` to
`Sum.elim lamBar₁ lamBar₂` factors through `(V_c * Σ_c⁺)` applied to `(U_cᵀ * D) *ᵥ beta`, where
`beta = -((V_f * Σ_f⁺) *ᵥ (U_fᵀ *ᵥ Sum.elim (Q₂₁ *ᵥ lamBar₂) (Q₁₂ *ᵥ lamBar₁)))`. -/
theorem resAMatrix_mulVec_elim_eq_of_svd {Mf₁ Mf₂ Nf₁ Nf₂ Mp N₁ N₂ : ℕ}
    {rc rf : Type*} [Fintype rc] [DecidableEq rc] [Fintype rf] [DecidableEq rf]
    (μ : ℝ)
    (z : Fin Mp → EuclideanSpace ℝ (Fin 2))
    (Xf₁ : Fin Mf₁ → EuclideanSpace ℝ (Fin 2))
    (Xf₂ : Fin Mf₂ → EuclideanSpace ℝ (Fin 2))
    (Yf₁ : Fin Nf₁ → EuclideanSpace ℝ (Fin 2))
    (Yf₂ : Fin Nf₂ → EuclideanSpace ℝ (Fin 2))
    (Y₁ : Fin N₁ → EuclideanSpace ℝ (Fin 2))
    (Y₂ : Fin N₂ → EuclideanSpace ℝ (Fin 2))
    (tol_c tol_f : ℝ) (lamBar₁ : Fin N₁ × Fin 2 → ℝ) (lamBar₂ : Fin N₂ × Fin 2 → ℝ)
    {Uc : Matrix (Fin Mp × Fin 2) rc ℝ}
    {Vc : Matrix ((Fin N₁ × Fin 2) ⊕ (Fin N₂ × Fin 2)) rc ℝ} {σc : rc → ℝ}
    (hC : resCMatrix μ z Y₁ Y₂ = Uc * Matrix.diagonal σc * Vcᵀ)
    (hUc : Ucᵀ * Uc = 1) (hVc : Vcᵀ * Vc = 1) (hσc : ∀ k, 0 ≤ σc k)
    {Uf : Matrix ((Fin Mf₁ × Fin 2) ⊕ (Fin Mf₂ × Fin 2)) rf ℝ}
    {Vf : Matrix ((Fin Nf₁ × Fin 2) ⊕ (Fin Nf₂ × Fin 2)) rf ℝ} {σf : rf → ℝ}
    (hF : resFMatrix μ Xf₁ Xf₂ Yf₁ Yf₂ = Uf * Matrix.diagonal σf * Vfᵀ)
    (hUf : Ufᵀ * Uf = 1) (hVf : Vfᵀ * Vf = 1) (hσf : ∀ k, 0 ≤ σf k) :
    let scPinv : rc → ℝ := fun k ↦ if 0 < σc k ∧ tol_c ≤ σc k then (σc k)⁻¹ else 0
    let sfPinv : rf → ℝ := fun k ↦ if 0 < σf k ∧ tol_f ≤ σf k then (σf k)⁻¹ else 0
    let rhs := Sum.elim (resQMatrix μ Xf₁ Y₂ *ᵥ lamBar₂) (resQMatrix μ Xf₂ Y₁ *ᵥ lamBar₁)
    let beta := -((Vf * Matrix.diagonal sfPinv) *ᵥ (Ufᵀ *ᵥ rhs))
    resAMatrix μ z Xf₁ Xf₂ Yf₁ Yf₂ Y₁ Y₂ tol_c tol_f *ᵥ Sum.elim lamBar₁ lamBar₂ =
      (Vc * Matrix.diagonal scPinv) *ᵥ ((Ucᵀ * resDMatrix μ z Yf₁ Yf₂) *ᵥ beta) := by
  intro scPinv sfPinv rhs beta
  have hblk : Matrix.fromBlocks 0 (resQMatrix μ Xf₁ Y₂) (resQMatrix μ Xf₂ Y₁) 0 *ᵥ
      Sum.elim lamBar₁ lamBar₂ = rhs := by
    rw [Matrix.fromBlocks_mulVec]; simp [rhs]
  have hbeta : -((resFMatrix μ Xf₁ Xf₂ Yf₁ Yf₂).truncSvdPinv tol_f *ᵥ rhs) = beta := by
    rw [truncSvdPinv_mulVec_of_svd hF hUf hVf hσf tol_f rhs, Matrix.mulVec_mulVec]
  rw [resAMatrix_def, Matrix.neg_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
    ← Matrix.mulVec_mulVec, hblk, ← Matrix.mulVec_neg, ← Matrix.mulVec_neg, hbeta,
    truncSvdPinv_mulVec_of_svd hC hUc hVc hσc tol_c]
  conv_rhs => rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]

/-- **Least-squares characterization of resistance peanut compression (`\eqref{peanut}`).** Applying
`resAMatrix` to `(lamBar₁, lamBar₂)` yields the TSVD least-squares minimizer `lamTilde` matching
`resCMatrix *ᵥ lamTilde` against `resDMatrix *ᵥ beta` at the peanut separation nodes `z` (and for
`tol_c ≤ 0`, the exact Moore–Penrose least-squares minimizer of `resCMatrix`). -/
theorem peanut_res_leastSquares {Mf₁ Mf₂ Nf₁ Nf₂ Mp N₁ N₂ : ℕ} (μ : ℝ)
    (z : Fin Mp → EuclideanSpace ℝ (Fin 2))
    (Xf₁ : Fin Mf₁ → EuclideanSpace ℝ (Fin 2))
    (Xf₂ : Fin Mf₂ → EuclideanSpace ℝ (Fin 2))
    (Yf₁ : Fin Nf₁ → EuclideanSpace ℝ (Fin 2))
    (Yf₂ : Fin Nf₂ → EuclideanSpace ℝ (Fin 2))
    (Y₁ : Fin N₁ → EuclideanSpace ℝ (Fin 2))
    (Y₂ : Fin N₂ → EuclideanSpace ℝ (Fin 2))
    (tol_c tol_f : ℝ) (lamBar₁ : Fin N₁ × Fin 2 → ℝ) (lamBar₂ : Fin N₂ × Fin 2 → ℝ) :
    let C := resCMatrix μ z Y₁ Y₂
    let beta := -((resFMatrix μ Xf₁ Xf₂ Yf₁ Yf₂).truncSvdPinv tol_f *ᵥ
      Sum.elim (resQMatrix μ Xf₁ Y₂ *ᵥ lamBar₂) (resQMatrix μ Xf₂ Y₁ *ᵥ lamBar₁))
    let b := WithLp.toLp 2 (sampleNodalVel z (mfsResPairCorrVel μ Yf₁ Yf₂ beta))
    let lamTilde := resAMatrix μ z Xf₁ Xf₂ Yf₁ Yf₂ Y₁ Y₂ tol_c tol_f *ᵥ
      Sum.elim lamBar₁ lamBar₂
    (C.truncSvdTol tol_c).IsLeastSquaresSol b (WithLp.toLp 2 lamTilde) ∧
      (tol_c ≤ 0 → C.IsLeastSquaresSol b (WithLp.toLp 2 lamTilde)) := by
  intro C beta b lamTilde
  have hblk : Matrix.fromBlocks 0 (resQMatrix μ Xf₁ Y₂) (resQMatrix μ Xf₂ Y₁) 0 *ᵥ
      Sum.elim lamBar₁ lamBar₂ =
      Sum.elim (resQMatrix μ Xf₁ Y₂ *ᵥ lamBar₂) (resQMatrix μ Xf₂ Y₁ *ᵥ lamBar₁) := by
    rw [Matrix.fromBlocks_mulVec]; simp
  have hlam : lamTilde = C.truncSvdPinv tol_c *ᵥ b.ofLp := by
    have hb_eq : b.ofLp = resDMatrix μ z Yf₁ Yf₂ *ᵥ beta :=
      (resDMatrix_mulVec μ z Yf₁ Yf₂ beta).symm
    dsimp [lamTilde]
    rw [resAMatrix_def, Matrix.neg_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
      ← Matrix.mulVec_mulVec, hblk, ← Matrix.mulVec_neg, ← Matrix.mulVec_neg]
    change C.truncSvdPinv tol_c *ᵥ (resDMatrix μ z Yf₁ Yf₂ *ᵥ beta) =
      C.truncSvdPinv tol_c *ᵥ b.ofLp
    rw [← hb_eq]
  have hlin : (C.truncSvdTol tol_c).IsLeastSquaresSol b (WithLp.toLp 2 lamTilde) ↔
      (C.truncSvdTol tol_c).IsLeastSquaresSol b ((C.truncSvdPinv tol_c).toEuclideanLin b) := by
    have hvec : WithLp.toLp 2 lamTilde = (C.truncSvdPinv tol_c).toEuclideanLin b := by
      ext i; rw [hlam]; rfl
    rw [hvec]
  have htsvd := hlin.mpr (Matrix.isLeastSquaresSol_truncSvdPinv C tol_c b)
  refine ⟨htsvd, fun htol ↦ ?_⟩
  rwa [Matrix.truncSvdTol_eq_self_of_nonpos C htol] at htsvd

/-- Pairwise coarse correction strength vector $\tilde{\lambda}^{(1\text{-}2)} = A^{(1\text{-}2)}
[\bar{\lambda}^{(1)}; \bar{\lambda}^{(2)}]$ (`\eqref{correction}`, `main.tex:1628--1634`). -/
def resCorrectedPairCoarseStrengths {Mf₁ Mf₂ Nf₁ Nf₂ Mp N₁ N₂ : ℕ} (μ : ℝ)
    (z : Fin Mp → EuclideanSpace ℝ (Fin 2))
    (Xf₁ : Fin Mf₁ → EuclideanSpace ℝ (Fin 2))
    (Xf₂ : Fin Mf₂ → EuclideanSpace ℝ (Fin 2))
    (Yf₁ : Fin Nf₁ → EuclideanSpace ℝ (Fin 2))
    (Yf₂ : Fin Nf₂ → EuclideanSpace ℝ (Fin 2))
    (Y₁ : Fin N₁ → EuclideanSpace ℝ (Fin 2))
    (Y₂ : Fin N₂ → EuclideanSpace ℝ (Fin 2))
    (tol_c tol_f : ℝ) (lamBar₁ : Fin N₁ × Fin 2 → ℝ) (lamBar₂ : Fin N₂ × Fin 2 → ℝ) :
    (Fin N₁ × Fin 2) ⊕ (Fin N₂ × Fin 2) → ℝ :=
  resAMatrix μ z Xf₁ Xf₂ Yf₁ Yf₂ Y₁ Y₂ tol_c tol_f *ᵥ Sum.elim lamBar₁ lamBar₂

/-- Splitting `resCorrectedPairCoarseStrengths` as the sum
$\tilde{\lambda}^{(1,2)} + \tilde{\lambda}^{(2,1)}$ of the two directional compressed solves
(`main.tex:1619--1624`). -/
theorem resCorrectedPairCoarseStrengths_eq_add {Mf₁ Mf₂ Nf₁ Nf₂ Mp N₁ N₂ : ℕ} (μ : ℝ)
    (z : Fin Mp → EuclideanSpace ℝ (Fin 2))
    (Xf₁ : Fin Mf₁ → EuclideanSpace ℝ (Fin 2))
    (Xf₂ : Fin Mf₂ → EuclideanSpace ℝ (Fin 2))
    (Yf₁ : Fin Nf₁ → EuclideanSpace ℝ (Fin 2))
    (Yf₂ : Fin Nf₂ → EuclideanSpace ℝ (Fin 2))
    (Y₁ : Fin N₁ → EuclideanSpace ℝ (Fin 2))
    (Y₂ : Fin N₂ → EuclideanSpace ℝ (Fin 2))
    (tol_c tol_f : ℝ) (lamBar₁ : Fin N₁ × Fin 2 → ℝ) (lamBar₂ : Fin N₂ × Fin 2 → ℝ) :
    let F := resFMatrix μ Xf₁ Xf₂ Yf₁ Yf₂
    let C := resCMatrix μ z Y₁ Y₂
    let D := resDMatrix μ z Yf₁ Yf₂
    let lam₁₂ := C.truncSvdPinv tol_c *ᵥ (D *ᵥ (F.truncSvdPinv tol_f *ᵥ
      Sum.elim (0 : Fin Mf₁ × Fin 2 → ℝ) (-(resQMatrix μ Xf₂ Y₁ *ᵥ lamBar₁))))
    let lam₂₁ := C.truncSvdPinv tol_c *ᵥ (D *ᵥ (F.truncSvdPinv tol_f *ᵥ
      Sum.elim (-(resQMatrix μ Xf₁ Y₂ *ᵥ lamBar₂)) (0 : Fin Mf₂ × Fin 2 → ℝ)))
    resCorrectedPairCoarseStrengths μ z Xf₁ Xf₂ Yf₁ Yf₂ Y₁ Y₂ tol_c tol_f lamBar₁ lamBar₂ =
      lam₁₂ + lam₂₁ := by
  intro F C D lam₁₂ lam₂₁
  have hsum_rhs :
      Sum.elim (0 : Fin Mf₁ × Fin 2 → ℝ) (-(resQMatrix μ Xf₂ Y₁ *ᵥ lamBar₁)) +
        Sum.elim (-(resQMatrix μ Xf₁ Y₂ *ᵥ lamBar₂)) (0 : Fin Mf₂ × Fin 2 → ℝ) =
      -(Matrix.fromBlocks 0 (resQMatrix μ Xf₁ Y₂) (resQMatrix μ Xf₂ Y₁) 0 *ᵥ
        Sum.elim lamBar₁ lamBar₂) := by
    rw [Matrix.fromBlocks_mulVec]
    ext (q | q) <;> simp
  dsimp [lam₁₂, lam₂₁]
  rw [← Matrix.mulVec_add, ← Matrix.mulVec_add, ← Matrix.mulVec_add, hsum_rhs,
    resCorrectedPairCoarseStrengths, resAMatrix_def, Matrix.neg_mulVec,
    ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
    ← Matrix.mulVec_neg, ← Matrix.mulVec_neg, ← Matrix.mulVec_neg]

/-- Total corrected coarse source strength vector (`\eqref{total_corr}`, `main.tex:1644--1650`)
accumulating every contact pair `(i, k) ∈ pairs` onto `lamBar r`: `c.1` receives `lamTilde c.1
c.2 ∘ Sum.inl` and `c.2` receives `lamTilde c.1 c.2 ∘ Sum.inr`. -/
def resTotalCoarseStrengths {P N : ℕ} (pairs : Finset (Fin P × Fin P))
    (lamBar : Fin P → Fin N × Fin 2 → ℝ)
    (lamTilde : Fin P → Fin P → (Fin N × Fin 2) ⊕ (Fin N × Fin 2) → ℝ)
    (r : Fin P) : Fin N × Fin 2 → ℝ :=
  lamBar r + ∑ c ∈ pairs,
    ((if r = c.1 then (lamTilde c.1 c.2) ∘ Sum.inl else 0) +
      (if r = c.2 then (lamTilde c.1 c.2) ∘ Sum.inr else 0))

/-- Specialization of `resTotalCoarseStrengths` on body `0` for `{(0, 1)}`. -/
@[simp, grind =]
theorem resTotalCoarseStrengths_pair_fin_two_zero {N : ℕ}
    (lamBar : Fin 2 → Fin N × Fin 2 → ℝ)
    (lamTilde : Fin 2 → Fin 2 → (Fin N × Fin 2) ⊕ (Fin N × Fin 2) → ℝ) :
    resTotalCoarseStrengths ({(0, 1)} : Finset (Fin 2 × Fin 2)) lamBar lamTilde 0 =
      lamBar 0 + (lamTilde 0 1) ∘ Sum.inl := by
  simp [resTotalCoarseStrengths]

/-- Specialization of `resTotalCoarseStrengths` on body `1` for `{(0, 1)}`. -/
@[simp, grind =]
theorem resTotalCoarseStrengths_pair_fin_two_one {N : ℕ}
    (lamBar : Fin 2 → Fin N × Fin 2 → ℝ)
    (lamTilde : Fin 2 → Fin 2 → (Fin N × Fin 2) ⊕ (Fin N × Fin 2) → ℝ) :
    resTotalCoarseStrengths ({(0, 1)} : Finset (Fin 2 × Fin 2)) lamBar lamTilde 1 =
      lamBar 1 + (lamTilde 0 1) ∘ Sum.inr := by
  simp [resTotalCoarseStrengths]

/-- Total peanut-compressed coarse Stokeslet velocity field (`\eqref{total_corr}`,
`main.tex:1651--1653`): evaluates only the $P N_c$ coarse Stokeslet sources with corrected
strengths `resTotalCoarseStrengths`. -/
def mfsPeanutCoarseVel {P N : ℕ} (μ : ℝ)
    (Y : Fin P → Fin N → EuclideanSpace ℝ (Fin 2))
    (pairs : Finset (Fin P × Fin P))
    (lamBar : Fin P → Fin N × Fin 2 → ℝ)
    (lamTilde : Fin P → Fin P → (Fin N × Fin 2) ⊕ (Fin N × Fin 2) → ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  ∑ i : Fin P,
    stokesletSumVel μ (Y i)
      (nodalVecEquiv.symm (resTotalCoarseStrengths pairs lamBar lamTilde i)) x

/-- Associated pressure field of `mfsPeanutCoarseVel`. -/
def mfsPeanutCoarsePress {P N : ℕ}
    (Y : Fin P → Fin N → EuclideanSpace ℝ (Fin 2))
    (pairs : Finset (Fin P × Fin P))
    (lamBar : Fin P → Fin N × Fin 2 → ℝ)
    (lamTilde : Fin P → Fin P → (Fin N × Fin 2) ⊕ (Fin N × Fin 2) → ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  ∑ i : Fin P,
    stokesletSumPress (Y i)
      (nodalVecEquiv.symm (resTotalCoarseStrengths pairs lamBar lamTilde i)) x

/-- **Exterior Stokes PDE satisfaction of peanut-compressed flow (`\eqref{total_corr}`).**
Whenever $\mu > 0$ and all coarse source points `Y i j` lie in `particleClosureUnion c R`,
`(mfsPeanutCoarseVel ..., mfsPeanutCoarsePress ...)` solves the homogeneous classical Stokes
equations on `fluidDomain c R`. -/
theorem isHomogeneousStokesOn_mfsPeanutCoarseFlow {P N : ℕ} {μ : ℝ} (hμ : 0 < μ)
    (c : Fin P → EuclideanSpace ℝ (Fin 2)) (R : Fin P → ℝ)
    {Y : Fin P → Fin N → EuclideanSpace ℝ (Fin 2)}
    (hY : ∀ i j, Y i j ∈ particleClosureUnion c R)
    (pairs : Finset (Fin P × Fin P))
    (lamBar : Fin P → Fin N × Fin 2 → ℝ)
    (lamTilde : Fin P → Fin P → (Fin N × Fin 2) ⊕ (Fin N × Fin 2) → ℝ) :
    IsHomogeneousStokesOn (fluidDomain c R) μ
      (mfsPeanutCoarseVel μ Y pairs lamBar lamTilde)
      (mfsPeanutCoarsePress Y pairs lamBar lamTilde) :=
  isHomogeneousStokesOn_sum_rp (isOpen_fluidDomain c R) Finset.univ fun i _ ↦
    isHomogeneousStokesOn_stokesletSum_fluidDomain hμ c R (Y i) _ (hY i)

end ResistancePeanutCompression

/-! ### Section 5 Remark ("Combining fine sources"): coincident proxy grid reduction -/

section CombineFineSources

/-- Combined fine proxy source strengths on a particle across all near contacts $k \in \mathcal{C}$
sharing a common non-rotating proxy grid (`main.tex:2561--2565`). -/
def combinedFineProxyStrengths {P Nfp : ℕ} (contacts : Finset (Fin P))
    (beta_fp : Fin P → Fin Nfp → EuclideanSpace ℝ (Fin 2)) :
    Fin Nfp → EuclideanSpace ℝ (Fin 2) :=
  ∑ k ∈ contacts, beta_fp k

/-- Summing Stokeslet velocities over coincident fine proxy grids for each contact $k \in
\mathcal{C}$ equals a single Stokeslet sum with `combinedFineProxyStrengths`. -/
theorem stokesletSumVel_combineFineProxyStrengths {P Nfp : ℕ} (μ : ℝ)
    (Yfp : Fin Nfp → EuclideanSpace ℝ (Fin 2)) (contacts : Finset (Fin P))
    (beta_fp : Fin P → Fin Nfp → EuclideanSpace ℝ (Fin 2))
    (x : EuclideanSpace ℝ (Fin 2)) :
    (∑ k ∈ contacts, stokesletSumVel μ Yfp (beta_fp k) x) =
      stokesletSumVel μ Yfp (combinedFineProxyStrengths contacts beta_fp) x := by
  classical
  induction contacts using Finset.induction_on with
  | empty => simp [combinedFineProxyStrengths]
  | @insert k s hk ih =>
    have hsum : combinedFineProxyStrengths (insert k s) beta_fp =
        beta_fp k + combinedFineProxyStrengths s beta_fp := by
      simpa [combinedFineProxyStrengths] using Finset.sum_insert hk
    rw [Finset.sum_insert hk, ih, hsum, stokesletSumVel_add_lam_rp]

/-- Pressure analog of `stokesletSumVel_combineFineProxyStrengths`. -/
theorem stokesletSumPress_combineFineProxyStrengths {P Nfp : ℕ}
    (Yfp : Fin Nfp → EuclideanSpace ℝ (Fin 2)) (contacts : Finset (Fin P))
    (beta_fp : Fin P → Fin Nfp → EuclideanSpace ℝ (Fin 2))
    (x : EuclideanSpace ℝ (Fin 2)) :
    (∑ k ∈ contacts, stokesletSumPress Yfp (beta_fp k) x) =
      stokesletSumPress Yfp (combinedFineProxyStrengths contacts beta_fp) x := by
  classical
  induction contacts using Finset.induction_on with
  | empty => simp [combinedFineProxyStrengths]
  | @insert k s hk ih =>
    have hsum : combinedFineProxyStrengths (insert k s) beta_fp =
        beta_fp k + combinedFineProxyStrengths s beta_fp := by
      simpa [combinedFineProxyStrengths] using Finset.sum_insert hk
    rw [Finset.sum_insert hk, ih, hsum, stokesletSumPress_add_lam_rp]

/-- **Full fine-grid flow decomposition (`main.tex:2561--2565`).** When each contact $k \in
\mathcal{C}$ uses coincident fine proxy points `Yfp` plus contact-dependent ellipse points
`Yenh k`, the summed fine velocity reduces to a single Stokeslet evaluation on `Yfp` with
`combinedFineProxyStrengths`, plus the per-contact ellipse Stokeslet evaluations. -/
theorem stokesletSumVel_combineFineProxyAndEllipse {P Nfp : ℕ} (μ : ℝ)
    (Yfp : Fin Nfp → EuclideanSpace ℝ (Fin 2))
    {Nenh : Fin P → ℕ}
    (Yenh : ∀ k : Fin P, Fin (Nenh k) → EuclideanSpace ℝ (Fin 2))
    (contacts : Finset (Fin P))
    (beta_fp : Fin P → Fin Nfp → EuclideanSpace ℝ (Fin 2))
    (beta_enh : ∀ k : Fin P, Fin (Nenh k) → EuclideanSpace ℝ (Fin 2))
    (x : EuclideanSpace ℝ (Fin 2)) :
    (∑ k ∈ contacts,
        stokesletSumVel μ (Sum.elim Yfp (Yenh k)) (Sum.elim (beta_fp k) (beta_enh k)) x) =
      stokesletSumVel μ Yfp (combinedFineProxyStrengths contacts beta_fp) x +
        ∑ k ∈ contacts, stokesletSumVel μ (Yenh k) (beta_enh k) x := by
  simp_rw [stokesletSumVel_sum_elim, Finset.sum_add_distrib,
    stokesletSumVel_combineFineProxyStrengths]

end CombineFineSources

/-! ### Section 3.4: Extracting forces and torques (`\eqref{force_eq}`--`\eqref{force_ext}`) -/

section ForceTorqueExtraction

/-- Coordinate net force sum `\eqref{force_eq}` (`main.tex:1892`) from coarse strengths `lamBar`
and per-neighbor fine strengths `beta_self k`. -/
def resBodyForceFromSources {P Nc Nf : ℕ} (C_i : Finset (Fin P))
    (lamBar : Fin Nc × Fin 2 → ℝ) (beta_self : Fin P → Fin Nf × Fin 2 → ℝ) :
    EuclideanSpace ℝ (Fin 2) :=
  (∑ j : Fin Nc, (nodalVecEquiv.symm lamBar) j) +
    ∑ k ∈ C_i, ∑ j : Fin Nf, (nodalVecEquiv.symm (beta_self k)) j

/-- Coordinate net torque sum `\eqref{force_eq}` (`main.tex:1892`) around center `c` from coarse
strengths `lamBar` at `Y_c` and per-neighbor fine strengths `beta_self k` at `Yf_self k`. -/
def resBodyTorqueFromSources {P Nc Nf : ℕ}
    (Y_c : Fin Nc → EuclideanSpace ℝ (Fin 2)) (c : EuclideanSpace ℝ (Fin 2))
    (C_i : Finset (Fin P))
    (Yf_self : Fin P → Fin Nf → EuclideanSpace ℝ (Fin 2))
    (lamBar : Fin Nc × Fin 2 → ℝ) (beta_self : Fin P → Fin Nf × Fin 2 → ℝ) : ℝ :=
  (∑ j : Fin Nc, inner ℝ ((nodalVecEquiv.symm lamBar) j) (planarPerp (Y_c j - c))) +
    ∑ k ∈ C_i, ∑ j : Fin Nf,
      inner ℝ ((nodalVecEquiv.symm (beta_self k)) j) (planarPerp (Yf_self k j - c))

/-- Matrix-transpose net force and torque vector `\eqref{force_syst}` (`main.tex:1896`):
$\mathbf{K}^T \bar{\lambda} + \sum_{k \in \mathcal{C}} (\mathcal{K}^{(i,k)})^T \beta^{(i,k)}$. -/
def resBodyForceTorqueFromSources {P Nc Nf : ℕ}
    (Y_c : Fin Nc → EuclideanSpace ℝ (Fin 2)) (c : EuclideanSpace ℝ (Fin 2))
    (C_i : Finset (Fin P))
    (Yf_self : Fin P → Fin Nf → EuclideanSpace ℝ (Fin 2))
    (lamBar : Fin Nc × Fin 2 → ℝ) (beta_self : Fin P → Fin Nf × Fin 2 → ℝ) :
    Fin 3 → ℝ :=
  (rigidBodyMatrix Y_c c)ᵀ *ᵥ lamBar +
    ∑ k ∈ C_i, (rigidBodyMatrix (Yf_self k) c)ᵀ *ᵥ beta_self k

/-- **Equivalence between `\eqref{force_eq}` and `\eqref{force_syst}` (`main.tex:1892--1896`).**
`resBodyForceTorqueFromSources` equals `[f_0, f_1, t]` computed by `resBodyForceFromSources` and
`resBodyTorqueFromSources`. -/
theorem resBodyForceTorqueFromSources_eq_coords {P Nc Nf : ℕ}
    (Y_c : Fin Nc → EuclideanSpace ℝ (Fin 2)) (c : EuclideanSpace ℝ (Fin 2))
    (C_i : Finset (Fin P))
    (Yf_self : Fin P → Fin Nf → EuclideanSpace ℝ (Fin 2))
    (lamBar : Fin Nc × Fin 2 → ℝ) (beta_self : Fin P → Fin Nf × Fin 2 → ℝ) :
    let f := resBodyForceFromSources C_i lamBar beta_self
    let t := resBodyTorqueFromSources Y_c c C_i Yf_self lamBar beta_self
    resBodyForceTorqueFromSources Y_c c C_i Yf_self lamBar beta_self = ![f 0, f 1, t] := by
  intro f t
  have hvec_eq : ∀ {M : ℕ} (v : Fin M × Fin 2 → ℝ) (j : Fin M),
      WithLp.toLp 2 ![v (j, 0), v (j, 1)] = nodalVecEquiv.symm v j := fun v j ↦ by
    ext b; fin_cases b <;> rfl
  rw [resBodyForceTorqueFromSources, rigidBodyMatrix_transpose_mulVec]
  simp_rw [hvec_eq]
  have hK_eq : ∀ k : Fin P, (rigidBodyMatrix (Yf_self k) c)ᵀ *ᵥ beta_self k =
      ![∑ j : Fin Nf, (nodalVecEquiv.symm (beta_self k)) j 0,
        ∑ j : Fin Nf, (nodalVecEquiv.symm (beta_self k)) j 1,
        ∑ j : Fin Nf,
          inner ℝ ((nodalVecEquiv.symm (beta_self k)) j) (planarPerp (Yf_self k j - c))] :=
    fun k ↦ by
      rw [rigidBodyMatrix_transpose_mulVec]
      simp_rw [hvec_eq]
      rfl
  ext a
  fin_cases a
  · simp [hK_eq, f, resBodyForceFromSources, Finset.sum_apply, nodalVecEquiv_symm_apply]
  · simp [hK_eq, f, resBodyForceFromSources, Finset.sum_apply, nodalVecEquiv_symm_apply]
  · simp [hK_eq, t, resBodyTorqueFromSources, Finset.sum_apply]

/-- **Stokes Gauss's law justification of `\eqref{force_eq}`--`\eqref{force_syst}`.** Given any
collection of disks `c, R`, when body `i`'s coarse sources `Y_c i` and close-pair self fine
sources `Yf_self k` lie strictly inside disk `i`, while all other bodies' coarse sources
(`j ≠ i`) and fine sources (`Yf_ext`) lie strictly outside closed disk `i`,
`resBodyForceTorqueFromSources` equals minus the outward-normal hydrodynamic traction integrals
`(diskHydrodynamicForce, diskHydrodynamicTorque)` of the full multi-body flow (representing the
force and torque exerted by particle `i` on the fluid). -/
theorem resBodyForceTorque_eq_neg_hydrodynamic {P Nc Nf Next : ℕ} {μ : ℝ} (hμ : 0 < μ)
    (c : Fin P → EuclideanSpace ℝ (Fin 2)) (R : Fin P → ℝ) (i : Fin P) (hR : 0 < R i)
    (Y_c : Fin P → Fin Nc → EuclideanSpace ℝ (Fin 2))
    (C_i : Finset (Fin P))
    (Yf_self : Fin P → Fin Nf → EuclideanSpace ℝ (Fin 2))
    (Yf_ext : Fin Next → EuclideanSpace ℝ (Fin 2))
    (hY_in : ∀ j, ‖Y_c i j - c i‖ < R i)
    (hY_out : ∀ k : Fin P, k ≠ i → ∀ j, R i < ‖Y_c k j - c i‖)
    (hYf_in : ∀ k ∈ C_i, ∀ j, ‖Yf_self k j - c i‖ < R i)
    (hYf_ext : ∀ j, R i < ‖Yf_ext j - c i‖)
    (lamBar : Fin P → Fin Nc × Fin 2 → ℝ)
    (beta_self : Fin P → Fin Nf × Fin 2 → ℝ)
    (beta_ext : Fin Next × Fin 2 → ℝ) :
    let u : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := fun x ↦
      (∑ k : Fin P, stokesletSumVel μ (Y_c k) (nodalVecEquiv.symm (lamBar k)) x) +
      (∑ k ∈ C_i, stokesletSumVel μ (Yf_self k) (nodalVecEquiv.symm (beta_self k)) x) +
      stokesletSumVel μ Yf_ext (nodalVecEquiv.symm beta_ext) x
    let p : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦
      (∑ k : Fin P, stokesletSumPress (Y_c k) (nodalVecEquiv.symm (lamBar k)) x) +
      (∑ k ∈ C_i, stokesletSumPress (Yf_self k) (nodalVecEquiv.symm (beta_self k)) x) +
      stokesletSumPress Yf_ext (nodalVecEquiv.symm beta_ext) x
    resBodyForceTorqueFromSources (Y_c i) (c i) C_i Yf_self (lamBar i) beta_self =
      -![diskHydrodynamicForce μ u p c R i 0,
         diskHydrodynamicForce μ u p c R i 1,
         diskHydrodynamicTorque μ u p c R i] := by
  intro u p
  let idx := (Fin P × Fin Nc) ⊕ ((C_i × Fin Nf) ⊕ Fin Next)
  let pts : idx → EuclideanSpace ℝ (Fin 2) := fun
    | Sum.inl ⟨k, j⟩ => Y_c k j
    | Sum.inr (Sum.inl ⟨⟨k, _⟩, j⟩) => Yf_self k j
    | Sum.inr (Sum.inr j) => Yf_ext j
  let lam : idx → EuclideanSpace ℝ (Fin 2) := fun
    | Sum.inl ⟨k, j⟩ => nodalVecEquiv.symm (lamBar k) j
    | Sum.inr (Sum.inl ⟨⟨k, _⟩, j⟩) => nodalVecEquiv.symm (beta_self k) j
    | Sum.inr (Sum.inr j) => nodalVecEquiv.symm beta_ext j
  have hu_eq : u = stokesletSumVel μ pts lam := by
    funext x
    dsimp only [u]
    conv_rhs =>
      rw [stokesletSumVel_def, Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_prod_type]
    have h1 : (∑ k : Fin P, stokesletSumVel μ (Y_c k) (nodalVecEquiv.symm (lamBar k)) x) =
        ∑ k : Fin P, ∑ j : Fin Nc,
          planarStokesletVel μ (lam (Sum.inl (k, j))) (x - pts (Sum.inl (k, j))) :=
      Finset.sum_congr rfl fun k _ ↦ stokesletSumVel_def μ (Y_c k) _ x
    have h2 : (∑ k ∈ C_i, stokesletSumVel μ (Yf_self k) (nodalVecEquiv.symm (beta_self k)) x) =
        ∑ kj : C_i × Fin Nf,
          planarStokesletVel μ (lam (Sum.inr (Sum.inl kj))) (x - pts (Sum.inr (Sum.inl kj))) := by
      rw [Fintype.sum_prod_type]
      simp_rw [← stokesletSumVel_def]
      exact (Finset.sum_coe_sort C_i (fun k ↦
        stokesletSumVel μ (Yf_self k) (nodalVecEquiv.symm (beta_self k)) x)).symm
    have h3 : stokesletSumVel μ Yf_ext (nodalVecEquiv.symm beta_ext) x =
        ∑ j : Fin Next, planarStokesletVel μ (lam (Sum.inr (Sum.inr j)))
          (x - pts (Sum.inr (Sum.inr j))) :=
      stokesletSumVel_def μ Yf_ext _ x
    rw [h1, h2, h3, add_assoc]
  have hp_eq : p = stokesletSumPress pts lam := by
    funext x
    dsimp only [p]
    conv_rhs =>
      rw [stokesletSumPress_def, Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_prod_type]
    have h1 : (∑ k : Fin P, stokesletSumPress (Y_c k) (nodalVecEquiv.symm (lamBar k)) x) =
        ∑ k : Fin P, ∑ j : Fin Nc,
          stokesletPress 2 (lam (Sum.inl (k, j))) (x - pts (Sum.inl (k, j))) :=
      Finset.sum_congr rfl fun k _ ↦ stokesletSumPress_def (Y_c k) _ x
    have h2 : (∑ k ∈ C_i, stokesletSumPress (Yf_self k) (nodalVecEquiv.symm (beta_self k)) x) =
        ∑ kj : C_i × Fin Nf,
          stokesletPress 2 (lam (Sum.inr (Sum.inl kj))) (x - pts (Sum.inr (Sum.inl kj))) := by
      rw [Fintype.sum_prod_type]
      simp_rw [← stokesletSumPress_def]
      exact (Finset.sum_coe_sort C_i (fun k ↦
        stokesletSumPress (Yf_self k) (nodalVecEquiv.symm (beta_self k)) x)).symm
    have h3 : stokesletSumPress Yf_ext (nodalVecEquiv.symm beta_ext) x =
        ∑ j : Fin Next, stokesletPress 2 (lam (Sum.inr (Sum.inr j)))
          (x - pts (Sum.inr (Sum.inr j))) :=
      stokesletSumPress_def Yf_ext _ x
    rw [h1, h2, h3, add_assoc]
  have hne : ∀ q : idx, ‖pts q - c i‖ ≠ R i := by
    rintro (⟨k, j⟩ | ⟨⟨k, hk⟩, j⟩ | j)
    · by_cases hki : k = i
      · subst hki; exact (hY_in j).ne
      · exact (hY_out k hki j).ne'
    · exact (hYf_in k hk j).ne
    · exact (hYf_ext j).ne'
  have hsum_lam : ∀ {E : Type} [AddCommMonoid E] (g : idx → E),
      (∑ q ∈ Finset.univ.filter (fun q : idx ↦ ‖pts q - c i‖ < R i), g q) =
      (∑ j : Fin Nc, g (Sum.inl ⟨i, j⟩)) +
        ∑ k : C_i, ∑ j : Fin Nf, g (Sum.inr (Sum.inl ⟨k, j⟩)) := by
    intro E _ g
    rw [Finset.sum_filter, Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_prod_type,
      Fintype.sum_prod_type]
    have hA : (∑ k : Fin P, ∑ j : Fin Nc,
        if ‖pts (Sum.inl (k, j)) - c i‖ < R i then g (Sum.inl (k, j)) else 0) =
        ∑ j : Fin Nc, g (Sum.inl (i, j)) := by
      rw [Finset.sum_eq_single i]
      · refine Finset.sum_congr rfl fun j _ ↦ ?_
        simp [pts, hY_in j]
      · intro k _ hki
        exact Finset.sum_eq_zero fun j _ ↦ by simp [pts, not_lt.mpr (hY_out k hki j).le]
      · intro hi; exact absurd (Finset.mem_univ i) hi
    have hB : (∑ x : C_i, ∑ y : Fin Nf,
        if ‖pts (Sum.inr (Sum.inl (x, y))) - c i‖ < R i then
          g (Sum.inr (Sum.inl (x, y))) else 0) =
        ∑ k : C_i, ∑ j : Fin Nf, g (Sum.inr (Sum.inl (k, j))) := by
      refine Finset.sum_congr rfl fun ⟨k, hk⟩ _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      simp [pts, hYf_in k hk j]
    have hC : (∑ x : Fin Next,
        if ‖pts (Sum.inr (Sum.inr x)) - c i‖ < R i then g (Sum.inr (Sum.inr x)) else 0) = 0 :=
      Finset.sum_eq_zero fun j _ ↦ by simp [pts, not_lt.mpr (hYf_ext j).le]
    rw [hA, hB, hC, add_zero]
  rw [hu_eq, hp_eq,
    diskHydrodynamicForce_stokesletSum hμ c R i hR pts lam hne,
    diskHydrodynamicTorque_stokesletSum hμ c R i hR pts lam hne]
  have hf_eq : -∑ q ∈ Finset.univ.filter (fun q : idx ↦ ‖pts q - c i‖ < R i), lam q =
      -resBodyForceFromSources C_i (lamBar i) beta_self := by
    have hs := hsum_lam lam
    simp only [lam] at hs
    rw [hs, Finset.sum_coe_sort C_i (fun k ↦ ∑ j : Fin Nf, nodalVecEquiv.symm (beta_self k) j)]
    rfl
  have ht_eq : -∑ q ∈ Finset.univ.filter (fun q : idx ↦ ‖pts q - c i‖ < R i),
        inner ℝ (lam q) (planarPerp (pts q - c i)) =
      -resBodyTorqueFromSources (Y_c i) (c i) C_i Yf_self (lamBar i) beta_self := by
    have hs := hsum_lam (fun q ↦ inner ℝ (lam q) (planarPerp (pts q - c i)))
    simp only [lam, pts] at hs
    rw [hs, Finset.sum_coe_sort C_i (fun k ↦ ∑ j : Fin Nf,
      inner ℝ (nodalVecEquiv.symm (beta_self k) j) (planarPerp (Yf_self k j - c i)))]
    rfl
  rw [hf_eq, ht_eq, resBodyForceTorqueFromSources_eq_coords]
  ext a
  fin_cases a <;> simp

/-- **Repaired fine force/torque extraction matrix (`\eqref{force_ext}`, `main.tex:1918--1919`).**
Correction relative to the preprint display: uses the $3 \times 2N_f$ transposed matrices
$(\mathcal{K}^{(1,2)})^T, (\mathcal{K}^{(2,1)})^T$ and includes the leading minus sign from
$\beta^{(1\text{-}2)} = -(F^{(1\text{-}2)})^+ \begin{bmatrix} 0 & Q^{(2,1)} \\ Q^{(1,2)} & 0
\end{bmatrix} [\bar{\lambda}^{(1)}; \bar{\lambda}^{(2)}]$:
$E_{ft}^{(1\text{-}2)} = -\begin{bmatrix} (\mathcal{K}^{(1,2)})^T & 0 \\ 0 &
(\mathcal{K}^{(2,1)})^T \end{bmatrix} (F^{(1\text{-}2)})^+ \begin{bmatrix} 0 & Q^{(2,1)} \\
Q^{(1,2)} & 0 \end{bmatrix} \in \mathbb{R}^{6 \times 2(N_1 + N_2)}$. -/
def resEftMatrix {Mf₁ Mf₂ Nf₁ Nf₂ N₁ N₂ : ℕ} (μ : ℝ)
    (Xf₁ : Fin Mf₁ → EuclideanSpace ℝ (Fin 2))
    (Xf₂ : Fin Mf₂ → EuclideanSpace ℝ (Fin 2))
    (Yf₁ : Fin Nf₁ → EuclideanSpace ℝ (Fin 2)) (c₁ : EuclideanSpace ℝ (Fin 2))
    (Yf₂ : Fin Nf₂ → EuclideanSpace ℝ (Fin 2)) (c₂ : EuclideanSpace ℝ (Fin 2))
    (Y₁ : Fin N₁ → EuclideanSpace ℝ (Fin 2))
    (Y₂ : Fin N₂ → EuclideanSpace ℝ (Fin 2)) (tol_f : ℝ) :
    Matrix (Fin 3 ⊕ Fin 3) ((Fin N₁ × Fin 2) ⊕ (Fin N₂ × Fin 2)) ℝ :=
  -(Matrix.fromBlocks (rigidBodyMatrix Yf₁ c₁)ᵀ 0 0 (rigidBodyMatrix Yf₂ c₂)ᵀ *
    (resFMatrix μ Xf₁ Xf₂ Yf₁ Yf₂).truncSvdPinv tol_f *
    Matrix.fromBlocks 0 (resQMatrix μ Xf₁ Y₂) (resQMatrix μ Xf₂ Y₁) 0)

/-- Definitional unfolding of `resEftMatrix`. -/
theorem resEftMatrix_def {Mf₁ Mf₂ Nf₁ Nf₂ N₁ N₂ : ℕ} (μ : ℝ)
    (Xf₁ : Fin Mf₁ → EuclideanSpace ℝ (Fin 2))
    (Xf₂ : Fin Mf₂ → EuclideanSpace ℝ (Fin 2))
    (Yf₁ : Fin Nf₁ → EuclideanSpace ℝ (Fin 2)) (c₁ : EuclideanSpace ℝ (Fin 2))
    (Yf₂ : Fin Nf₂ → EuclideanSpace ℝ (Fin 2)) (c₂ : EuclideanSpace ℝ (Fin 2))
    (Y₁ : Fin N₁ → EuclideanSpace ℝ (Fin 2))
    (Y₂ : Fin N₂ → EuclideanSpace ℝ (Fin 2)) (tol_f : ℝ) :
    resEftMatrix μ Xf₁ Xf₂ Yf₁ c₁ Yf₂ c₂ Y₁ Y₂ tol_f =
      -(Matrix.fromBlocks (rigidBodyMatrix Yf₁ c₁)ᵀ 0 0 (rigidBodyMatrix Yf₂ c₂)ᵀ *
        (resFMatrix μ Xf₁ Xf₂ Yf₁ Yf₂).truncSvdPinv tol_f *
        Matrix.fromBlocks 0 (resQMatrix μ Xf₁ Y₂) (resQMatrix μ Xf₂ Y₁) 0) := rfl

/-- Un-negated variant of the transposed `E_{ft}^{(1\text{-}2)}` formula matching the omitted minus
sign in `\eqref{force_ext}` (`main.tex:1918`) and Algorithm 2 (`main.tex:2045--2046`). -/
def resEftMatrixNoSign {Mf₁ Mf₂ Nf₁ Nf₂ N₁ N₂ : ℕ} (μ : ℝ)
    (Xf₁ : Fin Mf₁ → EuclideanSpace ℝ (Fin 2))
    (Xf₂ : Fin Mf₂ → EuclideanSpace ℝ (Fin 2))
    (Yf₁ : Fin Nf₁ → EuclideanSpace ℝ (Fin 2)) (c₁ : EuclideanSpace ℝ (Fin 2))
    (Yf₂ : Fin Nf₂ → EuclideanSpace ℝ (Fin 2)) (c₂ : EuclideanSpace ℝ (Fin 2))
    (Y₁ : Fin N₁ → EuclideanSpace ℝ (Fin 2))
    (Y₂ : Fin N₂ → EuclideanSpace ℝ (Fin 2)) (tol_f : ℝ) :
    Matrix (Fin 3 ⊕ Fin 3) ((Fin N₁ × Fin 2) ⊕ (Fin N₂ × Fin 2)) ℝ :=
  Matrix.fromBlocks (rigidBodyMatrix Yf₁ c₁)ᵀ 0 0 (rigidBodyMatrix Yf₂ c₂)ᵀ *
    (resFMatrix μ Xf₁ Xf₂ Yf₁ Yf₂).truncSvdPinv tol_f *
    Matrix.fromBlocks 0 (resQMatrix μ Xf₁ Y₂) (resQMatrix μ Xf₂ Y₁) 0

/-- `resEftMatrixNoSign = -resEftMatrix`. -/
theorem resEftMatrixNoSign_eq_neg {Mf₁ Mf₂ Nf₁ Nf₂ N₁ N₂ : ℕ} (μ : ℝ)
    (Xf₁ : Fin Mf₁ → EuclideanSpace ℝ (Fin 2))
    (Xf₂ : Fin Mf₂ → EuclideanSpace ℝ (Fin 2))
    (Yf₁ : Fin Nf₁ → EuclideanSpace ℝ (Fin 2)) (c₁ : EuclideanSpace ℝ (Fin 2))
    (Yf₂ : Fin Nf₂ → EuclideanSpace ℝ (Fin 2)) (c₂ : EuclideanSpace ℝ (Fin 2))
    (Y₁ : Fin N₁ → EuclideanSpace ℝ (Fin 2))
    (Y₂ : Fin N₂ → EuclideanSpace ℝ (Fin 2)) (tol_f : ℝ) :
    resEftMatrixNoSign μ Xf₁ Xf₂ Yf₁ c₁ Yf₂ c₂ Y₁ Y₂ tol_f =
      -resEftMatrix μ Xf₁ Xf₂ Yf₁ c₁ Yf₂ c₂ Y₁ Y₂ tol_f := by
  rw [resEftMatrixNoSign, resEftMatrix_def, neg_neg]

/-- Action of `resEftMatrix` on coarse pair strengths `(lamBar₁, lamBar₂)`: recovers the exact
fine-source force/torque corrections $\begin{bmatrix} (\mathcal{K}^{(1,2)})^T & 0 \\ 0 &
(\mathcal{K}^{(2,1)})^T \end{bmatrix} \beta^{(1\text{-}2)}$ for the symmetrized fine strengths
$\beta^{(1\text{-}2)} = -(F^{(1\text{-}2)})^+ [Q^{(2,1)} \bar{\lambda}^{(2)}; Q^{(1,2)}
\bar{\lambda}^{(1)}]$. -/
theorem resEftMatrix_mulVec_eq {Mf₁ Mf₂ Nf₁ Nf₂ N₁ N₂ : ℕ} (μ : ℝ)
    (Xf₁ : Fin Mf₁ → EuclideanSpace ℝ (Fin 2))
    (Xf₂ : Fin Mf₂ → EuclideanSpace ℝ (Fin 2))
    (Yf₁ : Fin Nf₁ → EuclideanSpace ℝ (Fin 2)) (c₁ : EuclideanSpace ℝ (Fin 2))
    (Yf₂ : Fin Nf₂ → EuclideanSpace ℝ (Fin 2)) (c₂ : EuclideanSpace ℝ (Fin 2))
    (Y₁ : Fin N₁ → EuclideanSpace ℝ (Fin 2))
    (Y₂ : Fin N₂ → EuclideanSpace ℝ (Fin 2))
    (tol_f : ℝ) (lamBar₁ : Fin N₁ × Fin 2 → ℝ) (lamBar₂ : Fin N₂ × Fin 2 → ℝ) :
    let beta := -((resFMatrix μ Xf₁ Xf₂ Yf₁ Yf₂).truncSvdPinv tol_f *ᵥ
      Sum.elim (resQMatrix μ Xf₁ Y₂ *ᵥ lamBar₂) (resQMatrix μ Xf₂ Y₁ *ᵥ lamBar₁))
    resEftMatrix μ Xf₁ Xf₂ Yf₁ c₁ Yf₂ c₂ Y₁ Y₂ tol_f *ᵥ Sum.elim lamBar₁ lamBar₂ =
      Sum.elim ((rigidBodyMatrix Yf₁ c₁)ᵀ *ᵥ (beta ∘ Sum.inl))
        ((rigidBodyMatrix Yf₂ c₂)ᵀ *ᵥ (beta ∘ Sum.inr)) := by
  intro beta
  have hblk : Matrix.fromBlocks 0 (resQMatrix μ Xf₁ Y₂) (resQMatrix μ Xf₂ Y₁) 0 *ᵥ
      Sum.elim lamBar₁ lamBar₂ =
      Sum.elim (resQMatrix μ Xf₁ Y₂ *ᵥ lamBar₂) (resQMatrix μ Xf₂ Y₁ *ᵥ lamBar₁) := by
    rw [Matrix.fromBlocks_mulVec]; simp
  rw [resEftMatrix_def, Matrix.neg_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
    hblk, ← Matrix.mulVec_neg]
  change Matrix.fromBlocks (rigidBodyMatrix Yf₁ c₁)ᵀ 0 0 (rigidBodyMatrix Yf₂ c₂)ᵀ *ᵥ beta = _
  have hsplit : beta = Sum.elim (beta ∘ Sum.inl) (beta ∘ Sum.inr) := by
    ext (q | q) <;> rfl
  conv_lhs => rw [hsplit, Matrix.fromBlocks_mulVec]
  simp

/-- **Repaired two-body force/torque extraction identity (`\eqref{two_force}`,
`main.tex:1907--1915`).** Adding `diag(K₁ᵀ, K₂ᵀ) *ᵥ Sum.elim lamBar₁ lamBar₂` and `resEftMatrix *ᵥ
Sum.elim lamBar₁ lamBar₂` recovers `resBodyForceTorqueFromSources` on both isolated near-contact
particles `0` and `1` simultaneously. -/
theorem resTwoBodyForceTorque_eq_add_resEftMatrix {Mf₁ Mf₂ Nf₁ Nf₂ N₁ N₂ : ℕ} (μ : ℝ)
    (Xf₁ : Fin Mf₁ → EuclideanSpace ℝ (Fin 2))
    (Xf₂ : Fin Mf₂ → EuclideanSpace ℝ (Fin 2))
    (Yf₁ : Fin Nf₁ → EuclideanSpace ℝ (Fin 2)) (c₁ : EuclideanSpace ℝ (Fin 2))
    (Yf₂ : Fin Nf₂ → EuclideanSpace ℝ (Fin 2)) (c₂ : EuclideanSpace ℝ (Fin 2))
    (Y₁ : Fin N₁ → EuclideanSpace ℝ (Fin 2))
    (Y₂ : Fin N₂ → EuclideanSpace ℝ (Fin 2))
    (tol_f : ℝ) (lamBar₁ : Fin N₁ × Fin 2 → ℝ) (lamBar₂ : Fin N₂ × Fin 2 → ℝ) :
    let beta := -((resFMatrix μ Xf₁ Xf₂ Yf₁ Yf₂).truncSvdPinv tol_f *ᵥ
      Sum.elim (resQMatrix μ Xf₁ Y₂ *ᵥ lamBar₂) (resQMatrix μ Xf₂ Y₁ *ᵥ lamBar₁))
    Matrix.fromBlocks (rigidBodyMatrix Y₁ c₁)ᵀ 0 0 (rigidBodyMatrix Y₂ c₂)ᵀ *ᵥ
          Sum.elim lamBar₁ lamBar₂ +
        resEftMatrix μ Xf₁ Xf₂ Yf₁ c₁ Yf₂ c₂ Y₁ Y₂ tol_f *ᵥ Sum.elim lamBar₁ lamBar₂ =
      Sum.elim
        ((rigidBodyMatrix Y₁ c₁)ᵀ *ᵥ lamBar₁ +
          (rigidBodyMatrix Yf₁ c₁)ᵀ *ᵥ (beta ∘ Sum.inl))
        ((rigidBodyMatrix Y₂ c₂)ᵀ *ᵥ lamBar₂ +
          (rigidBodyMatrix Yf₂ c₂)ᵀ *ᵥ (beta ∘ Sum.inr)) := by
  intro beta
  rw [Matrix.fromBlocks_mulVec, resEftMatrix_mulVec_eq]
  ext (i | i)
  · simp only [Sum.elim_inl, Matrix.zero_mulVec, add_zero, Pi.add_apply]; rfl
  · simp only [Sum.elim_inr, Matrix.zero_mulVec, zero_add, Pi.add_apply]; rfl

/-- **Total pair force preservation under far-field matching (Remark "Fine sources are needed",
`main.tex:1923--1925`).** For $\mu > 0$, whenever a coarse pair Stokeslet flow
`stokesletSumVel μ (Sum.elim Y₁ Y₂) (Sum.elim lam₁ lam₂)` matches a fine pair Stokeslet flow
`stokesletSumVel μ (Sum.elim Yf₁ Yf₂) (Sum.elim beta₁ beta₂)` in the far field up to
$\mathcal{O}(1)$ as $\|x\| \to \infty$, their total pair forces agree identically:
$\sum_j \lambda_{1,j} + \sum_j \lambda_{2,j} = \sum_q \beta_{1,q} + \sum_q \beta_{2,q}$.
Conversely, `exists_two_disk_same_farField_diff_individual_force_and_torque` (`ResistanceWitnesses`)
shows that individual per-disk forces and torques are *not* uniquely determined by the far field
and total pair force alone. -/
theorem total_pair_force_preserved_of_farField {N₁ N₂ Nf₁ Nf₂ : ℕ} {μ : ℝ} (hμ : 0 < μ)
    (Y₁ : Fin N₁ → EuclideanSpace ℝ (Fin 2)) (Y₂ : Fin N₂ → EuclideanSpace ℝ (Fin 2))
    (Yf₁ : Fin Nf₁ → EuclideanSpace ℝ (Fin 2)) (Yf₂ : Fin Nf₂ → EuclideanSpace ℝ (Fin 2))
    (lam₁ : Fin N₁ → EuclideanSpace ℝ (Fin 2)) (lam₂ : Fin N₂ → EuclideanSpace ℝ (Fin 2))
    (beta₁ : Fin Nf₁ → EuclideanSpace ℝ (Fin 2)) (beta₂ : Fin Nf₂ → EuclideanSpace ℝ (Fin 2))
    (hfar : (fun x ↦ stokesletSumVel μ (Sum.elim Y₁ Y₂) (Sum.elim lam₁ lam₂) x -
        stokesletSumVel μ (Sum.elim Yf₁ Yf₂) (Sum.elim beta₁ beta₂) x)
      =O[Filter.cocompact (EuclideanSpace ℝ (Fin 2))]
      (fun _ : EuclideanSpace ℝ (Fin 2) ↦ (1 : ℝ))) :
    (∑ j, lam₁ j) + (∑ j, lam₂ j) = (∑ q, beta₁ q) + (∑ q, beta₂ q) := by
  let u_c := stokesletSumVel μ (Sum.elim Y₁ Y₂) (Sum.elim lam₁ lam₂)
  let u_f := stokesletSumVel μ (Sum.elim Yf₁ Yf₂) (Sum.elim beta₁ beta₂)
  have hsum_lam : (∑ q : Fin N₁ ⊕ Fin N₂, Sum.elim lam₁ lam₂ q) =
      (∑ j, lam₁ j) + (∑ j, lam₂ j) := by
    rw [Fintype.sum_sum_type]; rfl
  have hsum_beta : (∑ q : Fin Nf₁ ⊕ Fin Nf₂, Sum.elim beta₁ beta₂ q) =
      (∑ q, beta₁ q) + (∑ q, beta₂ q) := by
    rw [Fintype.sum_sum_type]; rfl
  have h1 : (fun x ↦ u_f x - planarStokesletVel μ ((∑ j, lam₁ j) + (∑ j, lam₂ j)) x)
      =O[Filter.cocompact (EuclideanSpace ℝ (Fin 2))] (fun _ ↦ (1 : ℝ)) := by
    have hc := (isLittleO_stokesletSumVel_sub_planarStokesletVel μ
      (Sum.elim Y₁ Y₂) (Sum.elim lam₁ lam₂)).isBigO
    rw [hsum_lam] at hc
    exact (hc.sub hfar).congr'
      (Eventually.of_forall fun _ ↦ by dsimp only [u_c, u_f]; abel) EventuallyEq.rfl
  have h2 : (fun x ↦ u_f x - planarStokesletVel μ ((∑ q, beta₁ q) + (∑ q, beta₂ q)) x)
      =O[Filter.cocompact (EuclideanSpace ℝ (Fin 2))] (fun _ ↦ (1 : ℝ)) := by
    have hf := (isLittleO_stokesletSumVel_sub_planarStokesletVel μ
      (Sum.elim Yf₁ Yf₂) (Sum.elim beta₁ beta₂)).isBigO
    rwa [hsum_beta] at hf
  exact eq_of_isBigO_sub_planarStokesletVel hμ h1 h2

end ForceTorqueExtraction

/-! ### Section 3.5: Full resistance algorithm and peanut MATVEC (`Algorithms 2 and 3`) -/

section ResistanceAlgorithms

/-- **Algorithm 3 matrix-vector apply (`\label{alg:matvec}`, `main.tex:2064--2068`, `2070--2087`,
`2092--2093`, `2095--2103`, `2105--2113`).**
1. Step 1a computes one-body coarse strengths `lamBar i = P_i^+ mu i`.
2. Step 1b applies `A_pair` on all contact pairs `(i, k) ∈ pairs` to form `lamTilde` and
   accumulates `lam = resTotalCoarseStrengths pairs lamBar lamTilde`.
3. Step 2a evaluates the global bare MFS matrix `globalMfsMatrix` (`FMM_evaluate`) on `lam`.
4. Step 2b cancels, for every contact `(i, k) ∈ pairs`, both the local coarse-compressed pair
   contribution and the cross-body one-body evaluation `resHMatrix μ (X r) (X other) (Y other)`.
5. Step 2c cancels each body's diagonal `P_i *ᵥ lamBar i` and adds back `mu i`. -/
def resPeanutMatvec {P M N : ℕ} (μ : ℝ)
    (X : Fin P → Fin M → EuclideanSpace ℝ (Fin 2))
    (Y : Fin P → Fin N → EuclideanSpace ℝ (Fin 2)) (tol : ℝ)
    (pairs : Finset (Fin P × Fin P))
    (A_pair : Fin P → Fin P →
      Matrix ((Fin N × Fin 2) ⊕ (Fin N × Fin 2)) ((Fin N × Fin 2) ⊕ (Fin N × Fin 2)) ℝ)
    (mu : Fin P → Fin M × Fin 2 → ℝ) (r : Fin P) : Fin M × Fin 2 → ℝ :=
  let lamBar : Fin P → Fin N × Fin 2 → ℝ :=
    fun i ↦ (mfsBlockMatrix μ (X i) (Y i)).truncSvdPinv tol *ᵥ mu i
  let lamTilde : Fin P → Fin P → (Fin N × Fin 2) ⊕ (Fin N × Fin 2) → ℝ :=
    fun i k ↦ A_pair i k *ᵥ Sum.elim (lamBar i) (lamBar k)
  let lam := resTotalCoarseStrengths pairs lamBar lamTilde
  let uAll : Fin M × Fin 2 → ℝ := ∑ j : Fin P, mfsBlockMatrix μ (X r) (Y j) *ᵥ lam j
  let pairCorr : Fin M × Fin 2 → ℝ := ∑ c ∈ pairs,
    ((if r = c.1 then
        mfsBlockMatrix μ (X c.1) (Y c.1) *ᵥ ((lamTilde c.1 c.2) ∘ Sum.inl) +
          mfsBlockMatrix μ (X c.1) (Y c.2) *ᵥ ((lamTilde c.1 c.2) ∘ Sum.inr) +
          resHMatrix μ (X c.1) (X c.2) (Y c.2) tol *ᵥ mu c.2
      else 0) +
     (if r = c.2 then
        mfsBlockMatrix μ (X c.2) (Y c.1) *ᵥ ((lamTilde c.1 c.2) ∘ Sum.inl) +
          mfsBlockMatrix μ (X c.2) (Y c.2) *ᵥ ((lamTilde c.1 c.2) ∘ Sum.inr) +
          resHMatrix μ (X c.2) (X c.1) (Y c.1) tol *ᵥ mu c.1
      else 0))
  uAll - pairCorr - mfsBlockMatrix μ (X r) (Y r) *ᵥ lamBar r + mu r

/-- Pairwise block scatter matrix mapping per-body vectors `Fin P → C → ℝ` into
`Fin P × R → ℝ` by summing each contact pair `(i, k) ∈ pairs` via its 2-by-2 block matrix
`B i k : Matrix (R ⊕ R) (C ⊕ C) ℝ`. -/
def pairScatterMatrix {P : ℕ} {R C : Type*}
    (pairs : Finset (Fin P × Fin P))
    (B : Fin P → Fin P → Matrix (R ⊕ R) (C ⊕ C) ℝ) :
    Matrix (Fin P × R) (Fin P × C) ℝ :=
  Matrix.of fun rma jnb ↦
    ∑ c ∈ pairs,
      ((if rma.1 = c.1 ∧ jnb.1 = c.1 then B c.1 c.2 (Sum.inl rma.2) (Sum.inl jnb.2) else 0) +
       (if rma.1 = c.1 ∧ jnb.1 = c.2 then B c.1 c.2 (Sum.inl rma.2) (Sum.inr jnb.2) else 0) +
       (if rma.1 = c.2 ∧ jnb.1 = c.1 then B c.1 c.2 (Sum.inr rma.2) (Sum.inl jnb.2) else 0) +
       (if rma.1 = c.2 ∧ jnb.1 = c.2 then B c.1 c.2 (Sum.inr rma.2) (Sum.inr jnb.2) else 0))

/-- Definitional unfolding of `pairScatterMatrix`. -/
theorem pairScatterMatrix_def {P : ℕ} {R C : Type*}
    (pairs : Finset (Fin P × Fin P))
    (B : Fin P → Fin P → Matrix (R ⊕ R) (C ⊕ C) ℝ) :
    pairScatterMatrix pairs B =
      Matrix.of fun rma jnb ↦
        ∑ c ∈ pairs,
          ((if rma.1 = c.1 ∧ jnb.1 = c.1 then B c.1 c.2 (Sum.inl rma.2) (Sum.inl jnb.2) else 0) +
           (if rma.1 = c.1 ∧ jnb.1 = c.2 then B c.1 c.2 (Sum.inl rma.2) (Sum.inr jnb.2) else 0) +
           (if rma.1 = c.2 ∧ jnb.1 = c.1 then B c.1 c.2 (Sum.inr rma.2) (Sum.inl jnb.2) else 0) +
           (if rma.1 = c.2 ∧ jnb.1 = c.2 then
             B c.1 c.2 (Sum.inr rma.2) (Sum.inr jnb.2) else 0)) := rfl

/-- Entry sparsity of `pairScatterMatrix`: any entry whose row or column body does not appear in
`pairs` is identically `0`. -/
theorem pairScatterMatrix_apply_eq_zero_of_not_pair {P : ℕ} {R C : Type*}
    (pairs : Finset (Fin P × Fin P))
    (B : Fin P → Fin P → Matrix (R ⊕ R) (C ⊕ C) ℝ) {r j : Fin P}
    (hrj : (∀ c ∈ pairs, r ≠ c.1 ∧ r ≠ c.2) ∨ (∀ c ∈ pairs, j ≠ c.1 ∧ j ≠ c.2))
    (a : R) (b : C) :
    pairScatterMatrix pairs B (r, a) (j, b) = 0 := by
  rw [pairScatterMatrix_def, Matrix.of_apply]
  refine Finset.sum_eq_zero fun c hc ↦ ?_
  rcases hrj with hr | hj
  · obtain ⟨h1, h2⟩ := hr c hc
    simp [h1, h2]
  · obtain ⟨h1, h2⟩ := hj c hc
    simp [h1, h2]

/-- Matrix-vector multiplication by `pairScatterMatrix` reduces to the finite contact-pair sum of
local 2-by-2 block matrix-vector products. -/
theorem pairScatterMatrix_mulVec {P : ℕ} {R C : Type*} [Fintype C]
    (pairs : Finset (Fin P × Fin P))
    (B : Fin P → Fin P → Matrix (R ⊕ R) (C ⊕ C) ℝ)
    (x : Fin P → C → ℝ) (r : Fin P) (a : R) :
    (pairScatterMatrix pairs B *ᵥ fun jnb ↦ x jnb.1 jnb.2) (r, a) =
      ∑ c ∈ pairs,
        ((if r = c.1 then (B c.1 c.2 *ᵥ Sum.elim (x c.1) (x c.2)) (Sum.inl a) else 0) +
         (if r = c.2 then (B c.1 c.2 *ᵥ Sum.elim (x c.1) (x c.2)) (Sum.inr a) else 0)) := by
  rw [pairScatterMatrix_def, Matrix.mulVec, dotProduct, Fintype.sum_prod_type]
  simp only [Matrix.of_apply, Finset.sum_mul]
  rw [Finset.sum_congr rfl fun j _ ↦ Finset.sum_comm]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  have hexpand : ∀ j : Fin P,
      (∑ nb : C,
        ((if r = c.1 ∧ j = c.1 then B c.1 c.2 (Sum.inl a) (Sum.inl nb) else 0) * x j nb +
         (if r = c.1 ∧ j = c.2 then B c.1 c.2 (Sum.inl a) (Sum.inr nb) else 0) * x j nb +
         (if r = c.2 ∧ j = c.1 then B c.1 c.2 (Sum.inr a) (Sum.inl nb) else 0) * x j nb +
         (if r = c.2 ∧ j = c.2 then B c.1 c.2 (Sum.inr a) (Sum.inr nb) else 0) * x j nb)) =
      ((if j = c.1 then
          (if r = c.1 then ∑ nb, B c.1 c.2 (Sum.inl a) (Sum.inl nb) * x c.1 nb else 0) else 0) +
       (if j = c.2 then
          (if r = c.1 then ∑ nb, B c.1 c.2 (Sum.inl a) (Sum.inr nb) * x c.2 nb else 0) else 0)) +
      ((if j = c.1 then
          (if r = c.2 then ∑ nb, B c.1 c.2 (Sum.inr a) (Sum.inl nb) * x c.1 nb else 0) else 0) +
       (if j = c.2 then
          (if r = c.2 then ∑ nb, B c.1 c.2 (Sum.inr a) (Sum.inr nb) * x c.2 nb else 0)
        else 0)) := fun j ↦ by
    simp_rw [Finset.sum_add_distrib]
    rcases eq_or_ne c.1 c.2 with h12 | h12
    · by_cases hj1 : j = c.1 <;> by_cases hr1 : r = c.1
      · simp [hj1, hr1, h12]; ring
      · have hr2 : r ≠ c.2 := fun h ↦ hr1 (h.trans h12.symm)
        simp [hj1, hr1, hr2]
      · have hj2 : j ≠ c.2 := fun h ↦ hj1 (h.trans h12.symm)
        simp [hj1, hj2, hr1]
      · have hj2 : j ≠ c.2 := fun h ↦ hj1 (h.trans h12.symm)
        have hr2 : r ≠ c.2 := fun h ↦ hr1 (h.trans h12.symm)
        simp [hj1, hj2, hr1, hr2]
    · have h21 : c.2 ≠ c.1 := h12.symm
      by_cases hj1 : j = c.1 <;> by_cases hj2 : j = c.2 <;>
        by_cases hr1 : r = c.1 <;> by_cases hr2 : r = c.2 <;>
        simp [hj1, hj2, hr1, hr2, h12, h21]
  have hsum_step : ∀ j : Fin P,
      (∑ nb : C,
        ((if r = c.1 ∧ j = c.1 then B c.1 c.2 (Sum.inl a) (Sum.inl nb) else 0) +
         (if r = c.1 ∧ j = c.2 then B c.1 c.2 (Sum.inl a) (Sum.inr nb) else 0) +
         (if r = c.2 ∧ j = c.1 then B c.1 c.2 (Sum.inr a) (Sum.inl nb) else 0) +
         (if r = c.2 ∧ j = c.2 then B c.1 c.2 (Sum.inr a) (Sum.inr nb) else 0)) * x j nb) =
      ((if j = c.1 then
          (if r = c.1 then ∑ nb, B c.1 c.2 (Sum.inl a) (Sum.inl nb) * x c.1 nb else 0) else 0) +
       (if j = c.2 then
          (if r = c.1 then ∑ nb, B c.1 c.2 (Sum.inl a) (Sum.inr nb) * x c.2 nb else 0) else 0)) +
      ((if j = c.1 then
          (if r = c.2 then ∑ nb, B c.1 c.2 (Sum.inr a) (Sum.inl nb) * x c.1 nb else 0) else 0) +
       (if j = c.2 then
          (if r = c.2 then ∑ nb, B c.1 c.2 (Sum.inr a) (Sum.inr nb) * x c.2 nb else 0)
        else 0)) := fun j ↦ by
    simp_rw [add_mul]
    exact hexpand j
  simp only [hsum_step, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  have hL : (B c.1 c.2 *ᵥ Sum.elim (x c.1) (x c.2)) (Sum.inl a) =
      (∑ nb, B c.1 c.2 (Sum.inl a) (Sum.inl nb) * x c.1 nb) +
        (∑ nb, B c.1 c.2 (Sum.inl a) (Sum.inr nb) * x c.2 nb) := by
    rw [Matrix.mulVec, dotProduct, Fintype.sum_sum_type]; rfl
  have hR : (B c.1 c.2 *ᵥ Sum.elim (x c.1) (x c.2)) (Sum.inr a) =
      (∑ nb, B c.1 c.2 (Sum.inr a) (Sum.inl nb) * x c.1 nb) +
        (∑ nb, B c.1 c.2 (Sum.inr a) (Sum.inr nb) * x c.2 nb) := by
    rw [Matrix.mulVec, dotProduct, Fintype.sum_sum_type]; rfl
  rw [hL, hR]
  rcases eq_or_ne c.1 c.2 with h12 | h12
  · by_cases hr1 : r = c.1
    · simp [hr1, h12]
    · have hr2 : r ≠ c.2 := fun h ↦ hr1 (h.trans h12.symm)
      simp [hr1, hr2]
  · have h21 : c.2 ≠ c.1 := h12.symm
    by_cases hr1 : r = c.1 <;> by_cases hr2 : r = c.2 <;> simp [hr1, hr2, h12, h21]

/-- First precomputed sparse matrix for Remark "Fast pair corrections" (`main.tex:1974--1976`):
maps stacked one-body coarse source strengths `lamBar` to corrected coarse source strengths `lam`
(`I +` pair scatter of `A_pair`, Step 1b of Algorithm 3). -/
def resPairCoarseLiftMatrix {P N : ℕ} (pairs : Finset (Fin P × Fin P))
    (A_pair : Fin P → Fin P →
      Matrix ((Fin N × Fin 2) ⊕ (Fin N × Fin 2)) ((Fin N × Fin 2) ⊕ (Fin N × Fin 2)) ℝ) :
    Matrix (Fin P × (Fin N × Fin 2)) (Fin P × (Fin N × Fin 2)) ℝ :=
  (1 : Matrix (Fin P × (Fin N × Fin 2)) (Fin P × (Fin N × Fin 2)) ℝ) +
    pairScatterMatrix pairs A_pair

/-- Definitional unfolding of `resPairCoarseLiftMatrix`. -/
theorem resPairCoarseLiftMatrix_def {P N : ℕ} (pairs : Finset (Fin P × Fin P))
    (A_pair : Fin P → Fin P →
      Matrix ((Fin N × Fin 2) ⊕ (Fin N × Fin 2)) ((Fin N × Fin 2) ⊕ (Fin N × Fin 2)) ℝ) :
    resPairCoarseLiftMatrix pairs A_pair =
      (1 : Matrix (Fin P × (Fin N × Fin 2)) (Fin P × (Fin N × Fin 2)) ℝ) +
        pairScatterMatrix pairs A_pair := rfl

/-- Applying `resPairCoarseLiftMatrix` to stacked `lamBar` reproduces `resTotalCoarseStrengths`
identically (Remark "Fast pair corrections", `main.tex:1975`). -/
theorem resPairCoarseLiftMatrix_mulVec {P N : ℕ} (pairs : Finset (Fin P × Fin P))
    (A_pair : Fin P → Fin P →
      Matrix ((Fin N × Fin 2) ⊕ (Fin N × Fin 2)) ((Fin N × Fin 2) ⊕ (Fin N × Fin 2)) ℝ)
    (lamBar : Fin P → Fin N × Fin 2 → ℝ) (r : Fin P) (na : Fin N × Fin 2) :
    (resPairCoarseLiftMatrix pairs A_pair *ᵥ stackBodyVecs lamBar) (r, na) =
      resTotalCoarseStrengths pairs lamBar
        (fun i k ↦ A_pair i k *ᵥ Sum.elim (lamBar i) (lamBar k)) r na := by
  rw [resPairCoarseLiftMatrix_def, Matrix.add_mulVec, Matrix.one_mulVec, Pi.add_apply,
    stackBodyVecs_apply]
  change lamBar r na + (pairScatterMatrix pairs A_pair *ᵥ fun jnb ↦ lamBar jnb.1 jnb.2) (r, na) =
    _
  rw [pairScatterMatrix_mulVec]
  simp only [resTotalCoarseStrengths, Finset.sum_apply, Pi.add_apply]
  congr 1
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  rcases eq_or_ne c.1 c.2 with h12 | h12
  · by_cases h1 : r = c.1
    · simp [h1, h12]
    · have h2 : r ≠ c.2 := fun h ↦ h1 (h.trans h12.symm)
      simp [h1, h2]
  · have h21 : c.2 ≠ c.1 := h12.symm
    by_cases h1 : r = c.1 <;> by_cases h2 : r = c.2 <;> simp [h1, h2, h12, h21]

/-- Off-diagonal sparsity of `resPairCoarseLiftMatrix`: any entry whose row or column body never
appears in `pairs` equals that of the identity matrix `1`. -/
theorem resPairCoarseLiftMatrix_apply_eq_one_of_not_pair {P N : ℕ}
    (pairs : Finset (Fin P × Fin P))
    (A_pair : Fin P → Fin P →
      Matrix ((Fin N × Fin 2) ⊕ (Fin N × Fin 2)) ((Fin N × Fin 2) ⊕ (Fin N × Fin 2)) ℝ)
    {r j : Fin P}
    (hrj : (∀ c ∈ pairs, r ≠ c.1 ∧ r ≠ c.2) ∨ (∀ c ∈ pairs, j ≠ c.1 ∧ j ≠ c.2))
    (na nb : Fin N × Fin 2) :
    resPairCoarseLiftMatrix pairs A_pair (r, na) (j, nb) =
      (1 : Matrix (Fin P × (Fin N × Fin 2)) (Fin P × (Fin N × Fin 2)) ℝ) (r, na) (j, nb) := by
  rw [resPairCoarseLiftMatrix_def, Matrix.add_apply,
    pairScatterMatrix_apply_eq_zero_of_not_pair pairs A_pair hrj na nb, add_zero]

/-- Second precomputed sparse matrix for Remark "Fast pair corrections" (`main.tex:1975--1976`):
maps stacked one-body coarse source strengths `lamBar` to the Step 2b local flow correction
(`mfsPairBlockMatrix * A_pair + [0, Q^{(k,i)}; Q^{(i,k)}, 0]`), with nonzero entries supported
only on close pairs in `pairs`. -/
def resPairFlowCorrMatrix {P M N : ℕ} (μ : ℝ)
    (X : Fin P → Fin M → EuclideanSpace ℝ (Fin 2))
    (Y : Fin P → Fin N → EuclideanSpace ℝ (Fin 2))
    (pairs : Finset (Fin P × Fin P))
    (A_pair : Fin P → Fin P →
      Matrix ((Fin N × Fin 2) ⊕ (Fin N × Fin 2)) ((Fin N × Fin 2) ⊕ (Fin N × Fin 2)) ℝ) :
    Matrix (Fin P × (Fin M × Fin 2)) (Fin P × (Fin N × Fin 2)) ℝ :=
  pairScatterMatrix pairs fun i k ↦
    mfsPairBlockMatrix μ (X i) (X k) (Y i) (Y k) * A_pair i k +
      Matrix.fromBlocks 0 (resQMatrix μ (X i) (Y k)) (resQMatrix μ (X k) (Y i)) 0

/-- Definitional unfolding of `resPairFlowCorrMatrix`. -/
theorem resPairFlowCorrMatrix_def {P M N : ℕ} (μ : ℝ)
    (X : Fin P → Fin M → EuclideanSpace ℝ (Fin 2))
    (Y : Fin P → Fin N → EuclideanSpace ℝ (Fin 2))
    (pairs : Finset (Fin P × Fin P))
    (A_pair : Fin P → Fin P →
      Matrix ((Fin N × Fin 2) ⊕ (Fin N × Fin 2)) ((Fin N × Fin 2) ⊕ (Fin N × Fin 2)) ℝ) :
    resPairFlowCorrMatrix μ X Y pairs A_pair =
      pairScatterMatrix pairs fun i k ↦
        mfsPairBlockMatrix μ (X i) (X k) (Y i) (Y k) * A_pair i k +
          Matrix.fromBlocks 0 (resQMatrix μ (X i) (Y k)) (resQMatrix μ (X k) (Y i)) 0 := rfl

/-- Sparsity of `resPairFlowCorrMatrix`: entries involving any body not appearing in `pairs` are
identically `0`. -/
theorem resPairFlowCorrMatrix_apply_eq_zero_of_not_pair {P M N : ℕ} (μ : ℝ)
    (X : Fin P → Fin M → EuclideanSpace ℝ (Fin 2))
    (Y : Fin P → Fin N → EuclideanSpace ℝ (Fin 2))
    (pairs : Finset (Fin P × Fin P))
    (A_pair : Fin P → Fin P →
      Matrix ((Fin N × Fin 2) ⊕ (Fin N × Fin 2)) ((Fin N × Fin 2) ⊕ (Fin N × Fin 2)) ℝ)
    {r j : Fin P}
    (hrj : (∀ c ∈ pairs, r ≠ c.1 ∧ r ≠ c.2) ∨ (∀ c ∈ pairs, j ≠ c.1 ∧ j ≠ c.2))
    (ma : Fin M × Fin 2) (nb : Fin N × Fin 2) :
    resPairFlowCorrMatrix μ X Y pairs A_pair (r, ma) (j, nb) = 0 := by
  rw [resPairFlowCorrMatrix_def]
  exact pairScatterMatrix_apply_eq_zero_of_not_pair pairs _ hrj ma nb

/-- Applying `resPairFlowCorrMatrix` to stacked `lamBar` with `lamBar i = P_i⁺ *ᵥ mu i` equals
the exact Step 2b pair flow correction loop `pairCorr` in Algorithm 3 (`resPeanutMatvec`). -/
theorem resPairFlowCorrMatrix_mulVec {P M N : ℕ} (μ : ℝ)
    (X : Fin P → Fin M → EuclideanSpace ℝ (Fin 2))
    (Y : Fin P → Fin N → EuclideanSpace ℝ (Fin 2)) (tol : ℝ)
    (pairs : Finset (Fin P × Fin P))
    (A_pair : Fin P → Fin P →
      Matrix ((Fin N × Fin 2) ⊕ (Fin N × Fin 2)) ((Fin N × Fin 2) ⊕ (Fin N × Fin 2)) ℝ)
    (mu : Fin P → Fin M × Fin 2 → ℝ) (r : Fin P) (ma : Fin M × Fin 2) :
    let lamBar : Fin P → Fin N × Fin 2 → ℝ :=
      fun i ↦ (mfsBlockMatrix μ (X i) (Y i)).truncSvdPinv tol *ᵥ mu i
    let lamTilde : Fin P → Fin P → (Fin N × Fin 2) ⊕ (Fin N × Fin 2) → ℝ :=
      fun i k ↦ A_pair i k *ᵥ Sum.elim (lamBar i) (lamBar k)
    (resPairFlowCorrMatrix μ X Y pairs A_pair *ᵥ stackBodyVecs lamBar) (r, ma) =
      (∑ c ∈ pairs,
        ((if r = c.1 then
            mfsBlockMatrix μ (X c.1) (Y c.1) *ᵥ ((lamTilde c.1 c.2) ∘ Sum.inl) +
              mfsBlockMatrix μ (X c.1) (Y c.2) *ᵥ ((lamTilde c.1 c.2) ∘ Sum.inr) +
              resHMatrix μ (X c.1) (X c.2) (Y c.2) tol *ᵥ mu c.2
          else 0) +
         (if r = c.2 then
            mfsBlockMatrix μ (X c.2) (Y c.1) *ᵥ ((lamTilde c.1 c.2) ∘ Sum.inl) +
              mfsBlockMatrix μ (X c.2) (Y c.2) *ᵥ ((lamTilde c.1 c.2) ∘ Sum.inr) +
              resHMatrix μ (X c.2) (X c.1) (Y c.1) tol *ᵥ mu c.1
          else 0))) ma := by
  intro lamBar lamTilde
  rw [resPairFlowCorrMatrix_def]
  change (pairScatterMatrix pairs _ *ᵥ fun jnb ↦ lamBar jnb.1 jnb.2) (r, ma) = _
  rw [pairScatterMatrix_mulVec, Finset.sum_apply]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  have hmul :
      ((mfsPairBlockMatrix μ (X c.1) (X c.2) (Y c.1) (Y c.2) * A_pair c.1 c.2 +
          Matrix.fromBlocks 0 (resQMatrix μ (X c.1) (Y c.2))
            (resQMatrix μ (X c.2) (Y c.1)) 0) *ᵥ
        Sum.elim (lamBar c.1) (lamBar c.2)) =
      Sum.elim
        (mfsBlockMatrix μ (X c.1) (Y c.1) *ᵥ ((lamTilde c.1 c.2) ∘ Sum.inl) +
          mfsBlockMatrix μ (X c.1) (Y c.2) *ᵥ ((lamTilde c.1 c.2) ∘ Sum.inr) +
          resHMatrix μ (X c.1) (X c.2) (Y c.2) tol *ᵥ mu c.2)
        (mfsBlockMatrix μ (X c.2) (Y c.1) *ᵥ ((lamTilde c.1 c.2) ∘ Sum.inl) +
          mfsBlockMatrix μ (X c.2) (Y c.2) *ᵥ ((lamTilde c.1 c.2) ∘ Sum.inr) +
          resHMatrix μ (X c.2) (X c.1) (Y c.1) tol *ᵥ mu c.1) := by
    have hsplit : lamTilde c.1 c.2 =
        Sum.elim ((lamTilde c.1 c.2) ∘ Sum.inl) ((lamTilde c.1 c.2) ∘ Sum.inr) := by
      ext (q | q) <;> rfl
    rw [Matrix.add_mulVec, ← Matrix.mulVec_mulVec]
    change mfsPairBlockMatrix μ (X c.1) (X c.2) (Y c.1) (Y c.2) *ᵥ lamTilde c.1 c.2 +
        Matrix.fromBlocks 0 (resQMatrix μ (X c.1) (Y c.2))
          (resQMatrix μ (X c.2) (Y c.1)) 0 *ᵥ Sum.elim (lamBar c.1) (lamBar c.2) = _
    conv_lhs => rw [hsplit, mfsPairBlockMatrix_mulVec, Matrix.fromBlocks_mulVec]
    have hH₁ : resHMatrix μ (X c.1) (X c.2) (Y c.2) tol *ᵥ mu c.2 =
        resQMatrix μ (X c.1) (Y c.2) *ᵥ lamBar c.2 := by
      rw [resHMatrix_def, ← Matrix.mulVec_mulVec]
    have hH₂ : resHMatrix μ (X c.2) (X c.1) (Y c.1) tol *ᵥ mu c.1 =
        resQMatrix μ (X c.2) (Y c.1) *ᵥ lamBar c.1 := by
      rw [resHMatrix_def, ← Matrix.mulVec_mulVec]
    rw [hH₁, hH₂]
    ext (q | q) <;> simp [Pi.add_apply]
  rw [hmul]
  rcases eq_or_ne c.1 c.2 with h12 | h12
  · by_cases h1 : r = c.1
    · simp [h1, h12]
    · have h2 : r ≠ c.2 := fun h ↦ h1 (h.trans h12.symm)
      simp [h1, h2]
  · have h21 : c.2 ≠ c.1 := h12.symm
    by_cases h1 : r = c.1 <;> by_cases h2 : r = c.2 <;> simp [h1, h2, h12, h21]

/-- **Two-sparse-matrix global-plus-local decomposition of Algorithm 3 (Remark "Fast pair
corrections", `main.tex:1974--1976`, `2092--2093`, `2095--2103`, `2105--2112`).**
With `lamVec = resBlockDiagPinvMatrix μ X Y tol *ᵥ stackBodyVecs mu` (`= stackBodyVecs lamBar`),
Step 2a equals `(globalMfsMatrix μ X Y * resPairCoarseLiftMatrix pairs A_pair) *ᵥ lamVec` and
Step 2b equals `resPairFlowCorrMatrix μ X Y pairs A_pair *ᵥ lamVec`, followed by Step 2c's
diagonal subtraction and identity restoration. -/
theorem resPeanutMatvec_eq_global_plus_local {P M N : ℕ} (μ : ℝ)
    (X : Fin P → Fin M → EuclideanSpace ℝ (Fin 2))
    (Y : Fin P → Fin N → EuclideanSpace ℝ (Fin 2)) (tol : ℝ)
    (pairs : Finset (Fin P × Fin P))
    (A_pair : Fin P → Fin P →
      Matrix ((Fin N × Fin 2) ⊕ (Fin N × Fin 2)) ((Fin N × Fin 2) ⊕ (Fin N × Fin 2)) ℝ)
    (mu : Fin P → Fin M × Fin 2 → ℝ) (r : Fin P) (ma : Fin M × Fin 2) :
    let lamBar : Fin P → Fin N × Fin 2 → ℝ :=
      fun i ↦ (mfsBlockMatrix μ (X i) (Y i)).truncSvdPinv tol *ᵥ mu i
    let lamVec := resBlockDiagPinvMatrix μ X Y tol *ᵥ stackBodyVecs mu
    let uGlobal :=
      ((globalMfsMatrix μ X Y * resPairCoarseLiftMatrix pairs A_pair) *ᵥ lamVec) (r, ma)
    let flowCorr := (resPairFlowCorrMatrix μ X Y pairs A_pair *ᵥ lamVec) (r, ma)
    resPeanutMatvec μ X Y tol pairs A_pair mu r ma =
      uGlobal - flowCorr - (mfsBlockMatrix μ (X r) (Y r) *ᵥ lamBar r) ma + mu r ma := by
  intro lamBar lamVec uGlobal flowCorr
  have hPinv : lamVec = stackBodyVecs lamBar := by
    ext ⟨i, nb⟩
    dsimp [lamVec]
    rw [Matrix.mulVec, dotProduct, Fintype.sum_prod_type]
    simp only [stackBodyVecs_apply]
    have hterm : ∀ k : Fin P,
        (∑ qa : Fin M × Fin 2,
          resBlockDiagPinvMatrix μ X Y tol (i, nb) (k, qa) * mu k qa) =
        if i = k then lamBar i nb else 0 := fun k ↦ by
      by_cases hik : i = k
      · subst hik
        simp only [resBlockDiagPinvMatrix_apply, ↓reduceIte, lamBar, Matrix.mulVec, dotProduct]
      · simp only [resBlockDiagPinvMatrix_apply, hik, ↓reduceIte, zero_mul, Finset.sum_const_zero]
    rw [Finset.sum_congr rfl fun k _ ↦ hterm k]
    simp
  have hu : uGlobal =
      (∑ j : Fin P, mfsBlockMatrix μ (X r) (Y j) *ᵥ
        resTotalCoarseStrengths pairs lamBar
          (fun i k ↦ A_pair i k *ᵥ Sum.elim (lamBar i) (lamBar k)) j) ma := by
    dsimp [uGlobal]
    rw [← Matrix.mulVec_mulVec, hPinv, Matrix.mulVec, dotProduct, Fintype.sum_prod_type,
      Finset.sum_apply]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    conv_rhs => rw [Matrix.mulVec, dotProduct]
    refine Finset.sum_congr rfl fun nb _ ↦ ?_
    rw [globalMfsMatrix_apply, resPairCoarseLiftMatrix_mulVec]
  have hflow := (resPairFlowCorrMatrix_mulVec μ X Y tol pairs A_pair mu r ma).symm
  dsimp only at hflow
  rw [← hPinv] at hflow
  dsimp only [resPeanutMatvec]
  simp only [Pi.add_apply, Pi.sub_apply]
  change _ = uGlobal - flowCorr - (mfsBlockMatrix μ (X r) (Y r) *ᵥ lamBar r) ma + mu r ma
  rw [← hu, hflow]

/-- **Exact isolated-pair identity theorem for Algorithm 3 (`main.tex:1952--1953`, `2096--2111`).**
For an isolated contact pair `P = 2` with `pairs = {(0, 1)}`, regardless of `tol` and `A_pair`,
the pair and one-body subtractions in Algorithm 3 Step 2b--2c cancel all off-diagonal, compressed
pair, and diagonal MFS contributions identically, yielding `resPeanutMatvec = mu`. -/
theorem resPeanutMatvec_fin_two_eq_id {M N : ℕ} (μ : ℝ)
    (X : Fin 2 → Fin M → EuclideanSpace ℝ (Fin 2))
    (Y : Fin 2 → Fin N → EuclideanSpace ℝ (Fin 2)) (tol : ℝ)
    (A_pair : Fin 2 → Fin 2 →
      Matrix ((Fin N × Fin 2) ⊕ (Fin N × Fin 2)) ((Fin N × Fin 2) ⊕ (Fin N × Fin 2)) ℝ)
    (mu : Fin 2 → Fin M × Fin 2 → ℝ) :
    resPeanutMatvec μ X Y tol {(0, 1)} A_pair mu = mu := by
  ext r ma
  dsimp only [resPeanutMatvec]
  have hH0 : resHMatrix μ (X 0) (X 1) (Y 1) tol *ᵥ mu 1 =
      mfsBlockMatrix μ (X 0) (Y 1) *ᵥ
        ((mfsBlockMatrix μ (X 1) (Y 1)).truncSvdPinv tol *ᵥ mu 1) := by
    rw [resHMatrix_def, resQMatrix_def, ← Matrix.mulVec_mulVec]
  have hH1 : resHMatrix μ (X 1) (X 0) (Y 0) tol *ᵥ mu 0 =
      mfsBlockMatrix μ (X 1) (Y 0) *ᵥ
        ((mfsBlockMatrix μ (X 0) (Y 0)).truncSvdPinv tol *ᵥ mu 0) := by
    rw [resHMatrix_def, resQMatrix_def, ← Matrix.mulVec_mulVec]
  fin_cases r
  · simp only [Fin.zero_eta, Finset.sum_singleton, ↓reduceIte, Fin.isValue, zero_ne_one,
      Fin.sum_univ_two, resTotalCoarseStrengths_pair_fin_two_zero,
      resTotalCoarseStrengths_pair_fin_two_one, hH0, Matrix.mulVec_add, Pi.add_apply, Pi.sub_apply,
      Pi.zero_apply]
    ring
  · simp only [Fin.mk_one, Finset.sum_singleton, Fin.isValue, one_ne_zero, ↓reduceIte,
      Fin.sum_univ_two, resTotalCoarseStrengths_pair_fin_two_zero,
      resTotalCoarseStrengths_pair_fin_two_one, hH1, Matrix.mulVec_add, Pi.add_apply, Pi.sub_apply,
      Pi.zero_apply]
    ring

/-- Output record of Algorithm 2 (`\label{alg:peanut}`, `main.tex:2008--2010`, `2012--2053`):
per-body net forces and torques `{f^{(i)}, t^{(i)}}_{i=1}^P`, together with the optional
`flowEval` strength vectors `lam`, `lamBar`, and fine pair strengths `betaPairs`
(`\eqref{source_types}`). -/
structure ResPeanutOutput (P Nc Nf : ℕ) where
  /-- Recovered per-body net force vectors `{f^{(i)}}_{i=1}^P`. -/
  forces : Fin P → EuclideanSpace ℝ (Fin 2)
  /-- Recovered per-body net scalar torques `{t^{(i)}}_{i=1}^P`. -/
  torques : Fin P → ℝ
  /-- Total peanut-compressed coarse Stokeslet strengths `lam` on each body. -/
  lam : Fin P → Fin Nc × Fin 2 → ℝ
  /-- One-body coarse Stokeslet strengths `lamBar` on each body. -/
  lamBar : Fin P → Fin Nc × Fin 2 → ℝ
  /-- Pairwise fine Stokeslet correction strengths `betaPairs` for each pair `(i, k)`. -/
  betaPairs : Fin P → Fin P → (Fin Nf × Fin 2) ⊕ (Fin Nf × Fin 2) → ℝ

/-- **Algorithm 2 post-processing (`\label{alg:peanut}`, `main.tex:2030--2053`).** Given a solved
coarse boundary vector `mu : Fin P → Fin M × Fin 2 → ℝ`, recovers `lamBar`, accumulates the coarse
`Kᵀ lamBar` and fine `E_{ft} [lamBar_i; lamBar_k]` net forces and torques across all close pairs,
and (when `flowEval = true`, always stored in the output fields here) reconstructs `lam` and the
corrected-sign fine strengths `betaPairs` (`\eqref{bfm}`, `\eqref{source_types}`). -/
def resPeanutPostprocess {P M Nc Mf Nf : ℕ} (μ : ℝ)
    (X : Fin P → Fin M → EuclideanSpace ℝ (Fin 2))
    (Y : Fin P → Fin Nc → EuclideanSpace ℝ (Fin 2))
    (c_pos : Fin P → EuclideanSpace ℝ (Fin 2)) (tol_c tol_f : ℝ)
    (pairs : Finset (Fin P × Fin P))
    (Xf_pair : Fin P → Fin P →
      (Fin Mf → EuclideanSpace ℝ (Fin 2)) × (Fin Mf → EuclideanSpace ℝ (Fin 2)))
    (Yf_pair : Fin P → Fin P →
      (Fin Nf → EuclideanSpace ℝ (Fin 2)) × (Fin Nf → EuclideanSpace ℝ (Fin 2)))
    (A_pair : Fin P → Fin P →
      Matrix ((Fin Nc × Fin 2) ⊕ (Fin Nc × Fin 2)) ((Fin Nc × Fin 2) ⊕ (Fin Nc × Fin 2)) ℝ)
    (mu : Fin P → Fin M × Fin 2 → ℝ) : ResPeanutOutput P Nc Nf :=
  let lamBar : Fin P → Fin Nc × Fin 2 → ℝ :=
    fun i ↦ (mfsBlockMatrix μ (X i) (Y i)).truncSvdPinv tol_c *ᵥ mu i
  let ft_raw : Fin P → Fin 3 → ℝ := fun r ↦
    (rigidBodyMatrix (Y r) (c_pos r))ᵀ *ᵥ lamBar r +
      ∑ c ∈ pairs,
        let eft := resEftMatrix μ (Xf_pair c.1 c.2).1 (Xf_pair c.1 c.2).2
          (Yf_pair c.1 c.2).1 (c_pos c.1) (Yf_pair c.1 c.2).2 (c_pos c.2)
          (Y c.1) (Y c.2) tol_f *ᵥ Sum.elim (lamBar c.1) (lamBar c.2)
        ((if r = c.1 then eft ∘ Sum.inl else 0) +
         (if r = c.2 then eft ∘ Sum.inr else 0))
  let betaPairs : Fin P → Fin P → (Fin Nf × Fin 2) ⊕ (Fin Nf × Fin 2) → ℝ := fun i k ↦
    -((resFMatrix μ (Xf_pair i k).1 (Xf_pair i k).2 (Yf_pair i k).1 (Yf_pair i k).2).truncSvdPinv
        tol_f *ᵥ
      Sum.elim (resQMatrix μ (Xf_pair i k).1 (Y k) *ᵥ lamBar k)
        (resQMatrix μ (Xf_pair i k).2 (Y i) *ᵥ lamBar i))
  let lam := resTotalCoarseStrengths pairs lamBar
    (fun i k ↦ A_pair i k *ᵥ Sum.elim (lamBar i) (lamBar k))
  { forces := fun r ↦ WithLp.toLp 2 ![ft_raw r 0, ft_raw r 1]
    torques := fun r ↦ ft_raw r 2
    lam := lam
    lamBar := lamBar
    betaPairs := betaPairs }

/-- Backward-stable SVD apply form of the recovered fine pair strengths `betaPairs` in Algorithm 2
(`main.tex:2045--2046`, with corrected leading minus sign matching `\eqref{bfm}`). -/
theorem resPeanutPostprocess_betaPairs_eq_of_svd {P M Nc Mf Nf : ℕ}
    {rf : Type*} [Fintype rf] [DecidableEq rf] (μ : ℝ)
    (X : Fin P → Fin M → EuclideanSpace ℝ (Fin 2))
    (Y : Fin P → Fin Nc → EuclideanSpace ℝ (Fin 2))
    (c_pos : Fin P → EuclideanSpace ℝ (Fin 2)) (tol_c tol_f : ℝ)
    (pairs : Finset (Fin P × Fin P))
    (Xf_pair : Fin P → Fin P →
      (Fin Mf → EuclideanSpace ℝ (Fin 2)) × (Fin Mf → EuclideanSpace ℝ (Fin 2)))
    (Yf_pair : Fin P → Fin P →
      (Fin Nf → EuclideanSpace ℝ (Fin 2)) × (Fin Nf → EuclideanSpace ℝ (Fin 2)))
    (A_pair : Fin P → Fin P →
      Matrix ((Fin Nc × Fin 2) ⊕ (Fin Nc × Fin 2)) ((Fin Nc × Fin 2) ⊕ (Fin Nc × Fin 2)) ℝ)
    (mu : Fin P → Fin M × Fin 2 → ℝ) (i k : Fin P)
    {U : Matrix ((Fin Mf × Fin 2) ⊕ (Fin Mf × Fin 2)) rf ℝ}
    {V : Matrix ((Fin Nf × Fin 2) ⊕ (Fin Nf × Fin 2)) rf ℝ} {σ : rf → ℝ}
    (hF : resFMatrix μ (Xf_pair i k).1 (Xf_pair i k).2 (Yf_pair i k).1 (Yf_pair i k).2 =
      U * Matrix.diagonal σ * Vᵀ)
    (hU : Uᵀ * U = 1) (hV : Vᵀ * V = 1) (hσ : ∀ q, 0 ≤ σ q) :
    let out := resPeanutPostprocess μ X Y c_pos tol_c tol_f pairs Xf_pair Yf_pair A_pair mu
    out.betaPairs i k =
      -((V * Matrix.diagonal (fun q ↦ if 0 < σ q ∧ tol_f ≤ σ q then (σ q)⁻¹ else 0)) *ᵥ
        (Uᵀ *ᵥ (Matrix.fromBlocks 0 (resQMatrix μ (Xf_pair i k).1 (Y k))
          (resQMatrix μ (Xf_pair i k).2 (Y i)) 0 *ᵥ Sum.elim (out.lamBar i) (out.lamBar k)))) := by
  intro out
  have hblk : Matrix.fromBlocks 0 (resQMatrix μ (Xf_pair i k).1 (Y k))
      (resQMatrix μ (Xf_pair i k).2 (Y i)) 0 *ᵥ Sum.elim (out.lamBar i) (out.lamBar k) =
      Sum.elim (resQMatrix μ (Xf_pair i k).1 (Y k) *ᵥ out.lamBar k)
        (resQMatrix μ (Xf_pair i k).2 (Y i) *ᵥ out.lamBar i) := by
    rw [Matrix.fromBlocks_mulVec]; simp
  rw [hblk]
  dsimp [out, resPeanutPostprocess]
  rw [truncSvdPinv_mulVec_of_svd hF hU hV hσ tol_f]
  conv_rhs => rw [← Matrix.mulVec_mulVec]

/-- **Exact isolated-pair Algorithm 2 force and torque recovery (`\label{alg:peanut}`,
`main.tex:2037--2043`).** For `P = 2` and `pairs = {(0, 1)}`, the output `(forces, torques)` of
`resPeanutPostprocess` coincides with `resBodyForceTorqueFromSources` using `lamBar` and
`out.betaPairs 0 1` (and hence with minus the outward-normal hydrodynamic traction integrals of the
uncompressed two-body MFS flow by `resBodyForceTorque_eq_neg_hydrodynamic`). -/
theorem resPeanutPostprocess_fin_two_forces_eq {M Nc Mf Nf : ℕ} (μ : ℝ)
    (X : Fin 2 → Fin M → EuclideanSpace ℝ (Fin 2))
    (Y : Fin 2 → Fin Nc → EuclideanSpace ℝ (Fin 2))
    (c_pos : Fin 2 → EuclideanSpace ℝ (Fin 2)) (tol_c tol_f : ℝ)
    (Xf_pair : Fin 2 → Fin 2 →
      (Fin Mf → EuclideanSpace ℝ (Fin 2)) × (Fin Mf → EuclideanSpace ℝ (Fin 2)))
    (Yf_pair : Fin 2 → Fin 2 →
      (Fin Nf → EuclideanSpace ℝ (Fin 2)) × (Fin Nf → EuclideanSpace ℝ (Fin 2)))
    (A_pair : Fin 2 → Fin 2 →
      Matrix ((Fin Nc × Fin 2) ⊕ (Fin Nc × Fin 2)) ((Fin Nc × Fin 2) ⊕ (Fin Nc × Fin 2)) ℝ)
    (mu : Fin 2 → Fin M × Fin 2 → ℝ) :
    let out := resPeanutPostprocess μ X Y c_pos tol_c tol_f {(0, 1)} Xf_pair Yf_pair A_pair mu
    let ft0 := resBodyForceTorqueFromSources (Y 0) (c_pos 0) ({1} : Finset (Fin 2))
      (fun _ ↦ (Yf_pair 0 1).1) (out.lamBar 0) (fun _ ↦ out.betaPairs 0 1 ∘ Sum.inl)
    let ft1 := resBodyForceTorqueFromSources (Y 1) (c_pos 1) ({0} : Finset (Fin 2))
      (fun _ ↦ (Yf_pair 0 1).2) (out.lamBar 1) (fun _ ↦ out.betaPairs 0 1 ∘ Sum.inr)
    out.forces 0 = WithLp.toLp 2 ![ft0 0, ft0 1] ∧ out.torques 0 = ft0 2 ∧
      out.forces 1 = WithLp.toLp 2 ![ft1 0, ft1 1] ∧ out.torques 1 = ft1 2 := by
  intro out ft0 ft1
  have htwo := resTwoBodyForceTorque_eq_add_resEftMatrix μ
    (Xf_pair 0 1).1 (Xf_pair 0 1).2 (Yf_pair 0 1).1 (c_pos 0) (Yf_pair 0 1).2 (c_pos 1)
    (Y 0) (Y 1) tol_f (out.lamBar 0) (out.lamBar 1)
  have h0_eq :
      (rigidBodyMatrix (Y 0) (c_pos 0))ᵀ *ᵥ out.lamBar 0 +
        (resEftMatrix μ (Xf_pair 0 1).1 (Xf_pair 0 1).2 (Yf_pair 0 1).1 (c_pos 0)
          (Yf_pair 0 1).2 (c_pos 1) (Y 0) (Y 1) tol_f *ᵥ
          Sum.elim (out.lamBar 0) (out.lamBar 1)) ∘ Sum.inl = ft0 := by
    have hpt := congrArg (· ∘ Sum.inl) htwo
    rw [Matrix.fromBlocks_mulVec] at hpt
    simp only [Matrix.zero_mulVec, add_zero, zero_add] at hpt
    dsimp only [ft0, resBodyForceTorqueFromSources]
    rw [Finset.sum_singleton]
    exact hpt
  have h1_eq :
      (rigidBodyMatrix (Y 1) (c_pos 1))ᵀ *ᵥ out.lamBar 1 +
        (resEftMatrix μ (Xf_pair 0 1).1 (Xf_pair 0 1).2 (Yf_pair 0 1).1 (c_pos 0)
          (Yf_pair 0 1).2 (c_pos 1) (Y 0) (Y 1) tol_f *ᵥ
          Sum.elim (out.lamBar 0) (out.lamBar 1)) ∘ Sum.inr = ft1 := by
    have hpt := congrArg (· ∘ Sum.inr) htwo
    rw [Matrix.fromBlocks_mulVec] at hpt
    simp only [Matrix.zero_mulVec, add_zero, zero_add] at hpt
    dsimp only [ft1, resBodyForceTorqueFromSources]
    rw [Finset.sum_singleton]
    exact hpt
  let ft_raw : Fin 2 → Fin 3 → ℝ := fun r ↦
    (rigidBodyMatrix (Y r) (c_pos r))ᵀ *ᵥ out.lamBar r +
      ∑ c ∈ ({(0, 1)} : Finset (Fin 2 × Fin 2)),
        let eft := resEftMatrix μ (Xf_pair c.1 c.2).1 (Xf_pair c.1 c.2).2
          (Yf_pair c.1 c.2).1 (c_pos c.1) (Yf_pair c.1 c.2).2 (c_pos c.2)
          (Y c.1) (Y c.2) tol_f *ᵥ Sum.elim (out.lamBar c.1) (out.lamBar c.2)
        ((if r = c.1 then eft ∘ Sum.inl else 0) +
         (if r = c.2 then eft ∘ Sum.inr else 0))
  have hraw0 : ft_raw 0 = ft0 := by simpa [ft_raw, Finset.sum_singleton] using h0_eq
  have hraw1 : ft_raw 1 = ft1 := by simpa [ft_raw, Finset.sum_singleton] using h1_eq
  refine ⟨?_, ?_, ?_, ?_⟩
  · change WithLp.toLp 2 ![ft_raw 0 0, ft_raw 0 1] = _; rw [hraw0]
  · change ft_raw 0 2 = _; rw [hraw0]
  · change WithLp.toLp 2 ![ft_raw 1 0, ft_raw 1 1] = _; rw [hraw1]
  · change ft_raw 1 2 = _; rw [hraw1]

end ResistanceAlgorithms

end Papers.arxiv_2606_11273

end
