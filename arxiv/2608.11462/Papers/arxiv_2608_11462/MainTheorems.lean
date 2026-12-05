module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christopher J. Geoga, Michael O'Neil,
   "Linear-cost Polyharmonic Spline Interpolation of Arbitrary Degree", arXiv:2608.11462,
   https://arxiv.org/abs/2608.11462. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_11462.ConditionNumberBounds
public import Papers.arxiv_2608_11462.HadamardFmmReduction
public import Papers.arxiv_2608_11462.MaternAndVecchiaCholesky
public import Papers.arxiv_2608_11462.ScaleAndQRReduction

import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog

/-!
# End-to-End Polyharmonic Spline QR Interpolation, FMM Translations, Log-Likelihood, and
Conditioning

This module completes the end-to-end formalization of the algorithmic and analytical results in
Geoga and O'Neil (2026), *Linear-cost Polyharmonic Spline Interpolation of Arbitrary Degree*
(`arXiv:2608.11462`), synthesizing the QR null-space reduction, 2D FMM translation operators,
Vecchia Gaussian log-likelihood decomposition, and small-$\alpha$ projected preconditioner
convergence:

1. **End-to-end sequential QR interpolation & Householder partition**:
   `isUnit_projectedPhsKernelMatrix`, `existsUnique_sequentialQR`,
   `sequentialQR_eq_phsCoeffs_and_interpolant`, `tps_sequentialQR_weights_smul`,
   `isThinQRComplement_orthogonal_partition`, and `householderProduct_isThinQRComplement`.
2. **2D Fast Multipole translation operators (M2M, L2L, M2L)**:
   `outgoingTranslateCoeff`, `outgoingTranslateCoeff_eq`, `incomingTranslateConst`,
   `incomingTranslateCoeff`, `incomingExpansion_translate_eq`, `outgoingToIncomingConst`,
   `outgoingToIncomingCoeff`, and `hasSum_outgoingToIncoming`.
3. **Gaussian log-determinant, negative log-likelihood, and KL divergence**:
   `gaussianNegLogLik`, `vecchiaNegLogLik`, `log_det_eq_sum_log_condVariance`,
   `neg_log_det_vecchiaPrecision_eq_sum`, `gaussianNegLogLik_eq_sum`, `vecchiaNegLogLik_eq_sum`,
   `log_det_le_neg_log_det_vecchiaPrecision`, and `vecchia_klDivergence_nonneg`.
4. **Small-$\alpha$ projected preconditioner condition-number convergence & Schur gap**:
   `pcgCondNumber_projected_maternOne_exact_le`, `tendsto_pcgCondNumber_projected_maternOne_exact`,
   and `projected_inv_ne_inv_projected`.

## Main declarations

* `isUnit_projectedPhsKernelMatrix`, `existsUnique_sequentialQR`,
  `sequentialQR_eq_phsCoeffs_and_interpolant`, `tps_sequentialQR_weights_smul`,
  `isThinQRComplement_orthogonal_partition`, `householderProduct_isThinQRComplement`.
* `outgoingTranslateCoeff`, `outgoingTranslateCoeff_eq`, `incomingTranslateConst`,
  `incomingTranslateCoeff`, `incomingExpansion_translate_eq`, `outgoingToIncomingConst`,
  `outgoingToIncomingCoeff`, `hasSum_outgoingToIncoming`.
* `gaussianNegLogLik`, `vecchiaNegLogLik`, `log_det_eq_sum_log_condVariance`,
  `neg_log_det_vecchiaPrecision_eq_sum`, `gaussianNegLogLik_eq_sum`, `vecchiaNegLogLik_eq_sum`,
  `log_det_le_neg_log_det_vecchiaPrecision`, `vecchia_klDivergence_nonneg`.
* `pcgCondNumber_projected_maternOne_exact_le`, `tendsto_pcgCondNumber_projected_maternOne_exact`,
  `projected_inv_ne_inv_projected`.

## Source correspondence

* Section 1: `\eqref{eq:phs_interp}` and `\eqref{eq:phs_linsys}`.
* Section 2: `\eqref{eq:phs_linsys_solve}`, `\eqref{eq:M_rho}`, and
  Householder reflector representation $\bm{H} = \prod_{j=1}^S (\bm{I} - 2 \bm{v}_j \bm{v}_j^\top)$.
* Subsection 2.1: FMM Steps 3–5 (M2M, M2L, and L2L translation operators).
* Subsection 2.2: `\eqref{eq:vecchia_sumform}` Gaussian log-likelihood,
  $(\bm{Q}_\perp^\top \bm{M} \bm{Q}_\perp)^{-1} \neq
  \bm{Q}_\perp^\top \bm{M}^{-1} \bm{Q}_\perp$, and small-$\alpha$ convergence of
  $\kappa(\bm{M}_\perp \bm{P}_{\mathrm{exact}})$.

## Formalization Notes

None in this module (source-errata witnesses are isolated in `ErrataAndWitnesses`).
-/

@[expose] public section

open Matrix Filter
open scoped InnerProductSpace Matrix MatrixOrder Topology

namespace Papers.arxiv_2608_11462

/-! ### 1. End-to-End Sequential QR Interpolation & Householder Block Partition -/

section EndToEndSequentialQR

private lemma isUnit_of_posDef_neg_one_pow_smul {K : ℕ} (m : ℕ)
    {A : Matrix (Fin K) (Fin K) ℝ} (hA : ((-1 : ℝ) ^ m • A).PosDef) :
    IsUnit A := by
  have hunit : IsUnit ((-1 : ℝ) ^ m • A) := hA.isUnit
  have hinv : IsUnit ((-1 : ℝ) ^ m) :=
    (neg_one_pow_eq_or ℝ m).elim
      (fun h ↦ by rw [h]; exact isUnit_one)
      (fun h ↦ by rw [h]; exact isUnit_one.neg)
  have hsmul : ((-1 : ℝ) ^ m)⁻¹ • ((-1 : ℝ) ^ m • A) = A := by
    rw [smul_smul, inv_mul_cancel₀ (neg_one_pow_ne_zero m), one_smul]
  rw [← hsmul, Algebra.smul_def]
  exact IsUnit.mul (by simpa using hinv.inv.map (algebraMap ℝ (Matrix (Fin K) (Fin K) ℝ))) hunit

/-- Invertibility of the projected PHS matrix `Q_perpᵀ * phsKernelMatrix ℓ x * Q_perp` under
`0 < ℓ`, `ℓ / 2 ≤ deg`, distinct nodes `x`, full row rank of `Q_perpᵀ`, and polynomial
orthogonality `Q_perpᵀ * polyEvalMatrix d deg x = 0`. -/
theorem isUnit_projectedPhsKernelMatrix {n K d ℓ deg : ℕ}
    (hℓ : 0 < ℓ) (hdeg : ℓ / 2 ≤ deg)
    {x : Fin n → EuclideanSpace ℝ (Fin d)} (hx : Function.Injective x)
    {Q_perp : Matrix (Fin n) (Fin K) ℝ} (hQp : Q_perpᵀ.HasFullRowRank)
    (hperp : Q_perpᵀ * RadialBasis.polyEvalMatrix d deg x = 0) :
    IsUnit (Q_perpᵀ * RadialBasis.phsKernelMatrix ℓ x * Q_perp) :=
  isUnit_of_posDef_neg_one_pow_smul (ℓ / 2 + 1)
    (posDef_projectedSignedPhsMatrix hℓ hdeg hx hQp hperp)

/-- **Existence and uniqueness of the sequential QR saddle-point solution**: for distinct nodes `x`,
`0 < ℓ`, `ℓ / 2 ≤ deg`, and any thin QR complement `(Q, R, Q_perp)` of a column reindexing of
`polyEvalMatrix d deg x`, the sequential QR system `\eqref{eq:phs_linsys_solve}` admits a unique
solution `(w, β)` for every data vector `f : Fin n → ℝ`. -/
theorem existsUnique_sequentialQR {n d ℓ deg S K : ℕ}
    (hℓ : 0 < ℓ) (hdeg : ℓ / 2 ≤ deg)
    (e : Fin S ≃ MvPolynomial.PrincipalLattice d deg)
    {x : Fin n → EuclideanSpace ℝ (Fin d)} (hx : Function.Injective x)
    {Q : Matrix (Fin n) (Fin S) ℝ} {R : Matrix (Fin S) (Fin S) ℝ}
    {Q_perp : Matrix (Fin n) (Fin K) ℝ}
    (hqr : IsThinQRComplement ((RadialBasis.polyEvalMatrix d deg x).submatrix id e) Q R Q_perp)
    (f : Fin n → ℝ) :
    ∃! wb : (Fin n → ℝ) × (Fin S → ℝ),
      ∃ u : Fin K → ℝ,
        wb.1 = Q_perp *ᵥ u ∧
        (Q_perpᵀ * RadialBasis.phsKernelMatrix ℓ x * Q_perp) *ᵥ u = Q_perpᵀ *ᵥ f ∧
        R *ᵥ wb.2 = Qᵀ *ᵥ (f - RadialBasis.phsKernelMatrix ℓ x *ᵥ wb.1) := by
  let M := RadialBasis.phsKernelMatrix ℓ x
  have hM_unit : IsUnit (Q_perpᵀ * M * Q_perp) :=
    isUnit_projectedPhsKernelMatrix hℓ hdeg hx hqr.hasFullRowRank_q_perp_transpose
      (q_perp_transpose_mul_polyEvalMatrix_eq_zero e hqr)
  have hR_unit : IsUnit R := hqr.isUnit_r
  obtain ⟨uM, huM⟩ := hM_unit
  obtain ⟨uR, huR⟩ := hR_unit
  let u₀ : Fin K → ℝ := (↑uM⁻¹ : Matrix (Fin K) (Fin K) ℝ) *ᵥ (Q_perpᵀ *ᵥ f)
  let w₀ : Fin n → ℝ := Q_perp *ᵥ u₀
  let β₀ : Fin S → ℝ := (↑uR⁻¹ : Matrix (Fin S) (Fin S) ℝ) *ᵥ (Qᵀ *ᵥ (f - M *ᵥ w₀))
  refine ⟨(w₀, β₀), ⟨u₀, rfl, ?_, ?_⟩, ?_⟩
  · change (Q_perpᵀ * M * Q_perp) *ᵥ u₀ = Q_perpᵀ *ᵥ f
    dsimp only [u₀]
    rw [Matrix.mulVec_mulVec, ← huM, Units.mul_inv, Matrix.one_mulVec]
  · change R *ᵥ β₀ = Qᵀ *ᵥ (f - M *ᵥ w₀)
    dsimp only [β₀]
    rw [Matrix.mulVec_mulVec, ← huR, Units.mul_inv, Matrix.one_mulVec]
  · rintro ⟨w, β⟩ ⟨u, rfl, hu, hβ⟩
    have hu_eq : u = u₀ := by
      have hinj := (Matrix.mulVec_injective_iff_isUnit (A := Q_perpᵀ * M * Q_perp)).mpr
        ⟨uM, huM⟩
      refine hinj (hu.trans ?_)
      change Q_perpᵀ *ᵥ f = (Q_perpᵀ * M * Q_perp) *ᵥ u₀
      dsimp only [u₀]
      rw [Matrix.mulVec_mulVec, ← huM, Units.mul_inv, Matrix.one_mulVec]
    subst hu_eq
    have hβ_eq : β = β₀ := by
      have hinj := (Matrix.mulVec_injective_iff_isUnit (A := R)).mpr ⟨uR, huR⟩
      refine hinj (hβ.trans ?_)
      change Qᵀ *ᵥ (f - M *ᵥ w₀) = R *ᵥ β₀
      dsimp only [β₀]
      rw [← huR]
      simp only [Matrix.mulVec_mulVec, ← Matrix.mul_assoc, Units.mul_inv, Matrix.one_mul]
    rw [hβ_eq]

private lemma saddle_reindex_mulVec_iff {n d ℓ deg S : ℕ}
    (e : Fin S ≃ MvPolynomial.PrincipalLattice d deg)
    (x : Fin n → EuclideanSpace ℝ (Fin d))
    (w : Fin n → ℝ) (β : Fin S → ℝ) (f : Fin n → ℝ) :
    let B := (RadialBasis.polyEvalMatrix d deg x).submatrix id e
    Matrix.fromBlocks (RadialBasis.phsKernelMatrix ℓ x) B Bᵀ 0 *ᵥ Sum.elim w β = Sum.elim f 0 ↔
      RadialBasis.phsSaddleMatrix d ℓ deg x *ᵥ Sum.elim w (fun α ↦ β (e.symm α)) =
        Sum.elim f 0 := by
  intro B
  have hBβ : B *ᵥ β = RadialBasis.polyEvalMatrix d deg x *ᵥ (fun α ↦ β (e.symm α)) := by
    ext i
    simp only [B, Matrix.mulVec, dotProduct, Matrix.submatrix_apply, id_eq]
    rw [← Equiv.sum_comp e]
    exact Finset.sum_congr rfl fun s _ ↦ by rw [Equiv.symm_apply_apply]
  have hBTw : (Bᵀ *ᵥ w = 0) ↔ ((RadialBasis.polyEvalMatrix d deg x)ᵀ *ᵥ w = 0) := by
    constructor
    · intro h
      ext α
      have hs := congrFun h (e.symm α)
      simpa [B, Matrix.mulVec, dotProduct] using hs
    · intro h
      ext s
      have hs := congrFun h (e s)
      simpa [B, Matrix.mulVec, dotProduct] using hs
  rw [Matrix.fromBlocks_mulVec, RadialBasis.phsSaddleMatrix_def, Matrix.fromBlocks_mulVec]
  simp only [Matrix.zero_mulVec, add_zero]
  change Sum.elim (RadialBasis.phsKernelMatrix ℓ x *ᵥ w + B *ᵥ β) (Bᵀ *ᵥ w) = Sum.elim f 0 ↔
    Sum.elim (RadialBasis.phsKernelMatrix ℓ x *ᵥ w +
      RadialBasis.polyEvalMatrix d deg x *ᵥ fun α ↦ β (e.symm α))
      ((RadialBasis.polyEvalMatrix d deg x)ᵀ *ᵥ w) = Sum.elim f 0
  have helim : ∀ (a : Fin n → ℝ) (b : Fin S → ℝ),
      Sum.elim a b = Sum.elim f 0 ↔ a = f ∧ b = 0 := fun a b ↦
    ⟨fun h ↦ ⟨funext fun i ↦ congrFun h (Sum.inl i), funext fun s ↦ congrFun h (Sum.inr s)⟩,
      fun ⟨ha, hb⟩ ↦ by ext k; cases k <;> simp [ha, hb]⟩
  have helim' : ∀ (a : Fin n → ℝ) (b : MvPolynomial.PrincipalLattice d deg → ℝ),
      Sum.elim a b = Sum.elim f 0 ↔ a = f ∧ b = 0 := fun a b ↦
    ⟨fun h ↦ ⟨funext fun i ↦ congrFun h (Sum.inl i), funext fun α ↦ congrFun h (Sum.inr α)⟩,
      fun ⟨ha, hb⟩ ↦ by ext k; cases k <;> simp [ha, hb]⟩
  rw [helim, helim', hBβ, hBTw]

/-- **End-to-end equivalence between sequential QR solution and polyharmonic spline interpolation**:
when `0 < ℓ`, `ℓ / 2 ≤ deg`, `x` is injective and unisolvent for `euclideanPolySubspace d deg`,
and `(w, β)` solves the sequential QR system `\eqref{eq:phs_linsys_solve}` for a thin QR complement
`(Q, R, Q_perp)` of `(polyEvalMatrix d deg x).submatrix id e` with right-hand side
`fun i ↦ f (x i)`:
1. `w` and `β` agree with `RadialBasis.phsCoeffs d ℓ deg x f`,
2. the sequential QR interpolant `\eqref{eq:phs_interp}` equals
   `RadialBasis.polyharmonicInterpolant d ℓ deg x f`,
3. nodal interpolation holds at every `x i`, and
4. the spline weights annihilate every polynomial in `euclideanPolySubspace d deg`. -/
theorem sequentialQR_eq_phsCoeffs_and_interpolant {n d ℓ deg S K : ℕ}
    (hℓ : 0 < ℓ) (hdeg : ℓ / 2 ≤ deg)
    (e : Fin S ≃ MvPolynomial.PrincipalLattice d deg)
    {x : Fin n → EuclideanSpace ℝ (Fin d)} (hx : Function.Injective x)
    (huni : RadialBasis.IsPolyUnisolventOn d deg x)
    {Q : Matrix (Fin n) (Fin S) ℝ} {R : Matrix (Fin S) (Fin S) ℝ}
    {Q_perp : Matrix (Fin n) (Fin K) ℝ}
    (hqr : IsThinQRComplement ((RadialBasis.polyEvalMatrix d deg x).submatrix id e) Q R Q_perp)
    (f : EuclideanSpace ℝ (Fin d) → ℝ) {w : Fin n → ℝ} {β : Fin S → ℝ}
    (hseq : ∃ u : Fin K → ℝ,
      w = Q_perp *ᵥ u ∧
      (Q_perpᵀ * RadialBasis.phsKernelMatrix ℓ x * Q_perp) *ᵥ u = Q_perpᵀ *ᵥ (fun i ↦ f (x i)) ∧
      R *ᵥ β = Qᵀ *ᵥ ((fun i ↦ f (x i)) - RadialBasis.phsKernelMatrix ℓ x *ᵥ w)) :
    (∀ j, w j = RadialBasis.phsCoeffs d ℓ deg x f (Sum.inl j)) ∧
      (∀ s, β s = RadialBasis.phsCoeffs d ℓ deg x f (Sum.inr (e s))) ∧
      (∀ z : EuclideanSpace ℝ (Fin d),
        ∑ s : Fin S, β s * RadialBasis.euclideanMonomial d (e s).1 z +
          ∑ j : Fin n, w j * RadialBasis.polyharmonicKernel ℓ (x j) z =
        RadialBasis.polyharmonicInterpolant d ℓ deg x f z) ∧
      (∀ i : Fin n,
        ∑ s : Fin S, β s * RadialBasis.euclideanMonomial d (e s).1 (x i) +
          ∑ j : Fin n, w j * RadialBasis.polyharmonicKernel ℓ (x j) (x i) = f (x i)) ∧
      (∀ p ∈ RadialBasis.euclideanPolySubspace d deg, ∑ j : Fin n, w j * p (x j) = 0) := by
  have hsad_re : Matrix.fromBlocks (RadialBasis.phsKernelMatrix ℓ x)
      ((RadialBasis.polyEvalMatrix d deg x).submatrix id e)
      ((RadialBasis.polyEvalMatrix d deg x).submatrix id e)ᵀ 0 *ᵥ Sum.elim w β =
      Sum.elim (fun i ↦ f (x i)) 0 :=
    (saddleSystem_eq_sequential_iff hqr w β (fun i ↦ f (x i))).mpr hseq
  have hsad : RadialBasis.phsSaddleMatrix d ℓ deg x *ᵥ
      Sum.elim w (fun α ↦ β (e.symm α)) = Sum.elim (fun i ↦ f (x i)) 0 :=
    (saddle_reindex_mulVec_iff e x w β (fun i ↦ f (x i))).mp hsad_re
  have hunit : IsUnit (RadialBasis.phsSaddleMatrix d ℓ deg x) :=
    (RadialBasis.isUnit_phsSaddleMatrix_iff_isPolyUnisolventOn hℓ hdeg hx).mpr huni
  have hcoeff_eq : Sum.elim w (fun α ↦ β (e.symm α)) =
      RadialBasis.phsCoeffs d ℓ deg x f := by
    refine (Matrix.mulVec_injective_iff_isUnit (A := RadialBasis.phsSaddleMatrix d ℓ deg x)).mpr
      hunit ?_
    rw [hsad, RadialBasis.phsSaddleMatrix_mulVec_phsCoeffs hunit f]
  have hw : ∀ j, w j = RadialBasis.phsCoeffs d ℓ deg x f (Sum.inl j) := fun j ↦
    congrFun hcoeff_eq (Sum.inl j)
  have hβ : ∀ s, β s = RadialBasis.phsCoeffs d ℓ deg x f (Sum.inr (e s)) := fun s ↦ by
    have h := congrFun hcoeff_eq (Sum.inr (e s))
    simpa only [Sum.elim_inr, Equiv.symm_apply_apply] using h
  have hinterp : ∀ z : EuclideanSpace ℝ (Fin d),
      ∑ s : Fin S, β s * RadialBasis.euclideanMonomial d (e s).1 z +
        ∑ j : Fin n, w j * RadialBasis.polyharmonicKernel ℓ (x j) z =
      RadialBasis.polyharmonicInterpolant d ℓ deg x f z := by
    intro z
    have hsum1 :
        (∑ s : Fin S, β s * RadialBasis.euclideanMonomial d (e s).1 z) =
        ∑ α : MvPolynomial.PrincipalLattice d deg,
          RadialBasis.phsCoeffs d ℓ deg x f (Sum.inr α) *
            RadialBasis.euclideanMonomial d α.1 z := by
      rw [← Equiv.sum_comp e]
      exact Finset.sum_congr rfl fun s _ ↦ by rw [hβ s]
    have hsum2 :
        (∑ j : Fin n, w j * RadialBasis.polyharmonicKernel ℓ (x j) z) =
        ∑ i : Fin n,
          RadialBasis.phsCoeffs d ℓ deg x f (Sum.inl i) *
            RadialBasis.polyharmonicKernel ℓ z (x i) :=
      Finset.sum_congr rfl fun j _ ↦ by rw [hw j, RadialBasis.polyharmonicKernel_symm]
    rw [RadialBasis.polyharmonicInterpolant_def, add_comm, hsum1, hsum2]
  refine ⟨hw, hβ, hinterp, fun i ↦ ?_, fun p hp ↦ ?_⟩
  · rw [hinterp (x i)]
    exact RadialBasis.polyharmonicInterpolant_node hunit f i
  · let c : MvPolynomial.PrincipalLattice d deg → ℝ :=
      (RadialBasis.euclideanPolyBasis d deg).repr ⟨p, hp⟩
    have hp_eq : ∀ z, p z = ∑ α : MvPolynomial.PrincipalLattice d deg,
        c α * RadialBasis.euclideanMonomial d α.1 z := fun z ↦ by
      have h := congrFun
        (congrArg (Submodule.subtype (RadialBasis.euclideanPolySubspace d deg))
          ((RadialBasis.euclideanPolyBasis d deg).sum_repr ⟨p, hp⟩)) z
      rw [map_sum, Finset.sum_apply, Submodule.coe_subtype] at h
      simp only [SetLike.val_smul, Pi.smul_apply, smul_eq_mul,
        RadialBasis.coe_euclideanPolyBasis] at h
      exact h.symm
    simp_rw [hw, hp_eq, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun α _ ↦ ?_
    have hmon := RadialBasis.sum_phsCoeffs_mul_monomial_eq_zero hunit f α
    calc ∑ j : Fin n, RadialBasis.phsCoeffs d ℓ deg x f (Sum.inl j) *
            (c α * RadialBasis.euclideanMonomial d α.1 (x j))
        = c α * ∑ j : Fin n, RadialBasis.phsCoeffs d ℓ deg x f (Sum.inl j) *
            RadialBasis.euclideanMonomial d α.1 (x j) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ ↦ by ring
      _ = 0 := by rw [hmon, mul_zero]

/-- **Scale invariance of sequential QR thin-plate spline weights (`\eqref{eq:M_rho}`)**:
for TPS ($\ell = 2$) with polynomial degree `1 ≤ deg` and rescaling factor `0 < ρ`, replacing
nodes `x j` by `ρ • x j` rescales the sequential QR weights strictly by `w_scaled = (ρ ^ 2)⁻¹ • w`.
-/
theorem tps_sequentialQR_weights_smul {n d deg S K : ℕ} (hdeg : 1 ≤ deg)
    (e : Fin S ≃ MvPolynomial.PrincipalLattice d deg)
    {x : Fin n → EuclideanSpace ℝ (Fin d)} (hx : Function.Injective x)
    {Q : Matrix (Fin n) (Fin S) ℝ} {R : Matrix (Fin S) (Fin S) ℝ}
    {Q_perp : Matrix (Fin n) (Fin K) ℝ}
    (hqr : IsThinQRComplement ((RadialBasis.polyEvalMatrix d deg x).submatrix id e) Q R Q_perp)
    {ρ : ℝ} (hρ : 0 < ρ) (f : Fin n → ℝ)
    {u u_scaled : Fin K → ℝ} {w w_scaled : Fin n → ℝ}
    (hw : w = Q_perp *ᵥ u)
    (hu : (Q_perpᵀ * RadialBasis.phsKernelMatrix 2 x * Q_perp) *ᵥ u = Q_perpᵀ *ᵥ f)
    (hw_scaled : w_scaled = Q_perp *ᵥ u_scaled)
    (hu_scaled :
      (Q_perpᵀ * RadialBasis.phsKernelMatrix 2 (fun j ↦ ρ • x j) * Q_perp) *ᵥ u_scaled =
        Q_perpᵀ *ᵥ f) :
    w_scaled = (ρ ^ 2)⁻¹ • w := by
  have hperp : Q_perpᵀ * RadialBasis.polyEvalMatrix d deg x = 0 :=
    q_perp_transpose_mul_polyEvalMatrix_eq_zero e hqr
  have hM_unit : IsUnit (Q_perpᵀ * RadialBasis.phsKernelMatrix 2 x * Q_perp) :=
    isUnit_projectedPhsKernelMatrix (by decide : 0 < 2) hdeg hx
      hqr.hasFullRowRank_q_perp_transpose hperp
  have hscale :
      Q_perpᵀ * RadialBasis.phsKernelMatrix 2 (fun j ↦ ρ • x j) * Q_perp =
        ρ ^ 2 • (Q_perpᵀ * RadialBasis.phsKernelMatrix 2 x * Q_perp) :=
    projectedPhsKernelMatrix_smul (by decide : 0 < 2) hdeg hperp hρ
  have hu_eq : u_scaled = (ρ ^ 2)⁻¹ • u := by
    refine (Matrix.mulVec_injective_iff_isUnit
      (A := Q_perpᵀ * RadialBasis.phsKernelMatrix 2 x * Q_perp)).mpr hM_unit ?_
    have h1 : (Q_perpᵀ * RadialBasis.phsKernelMatrix 2 x * Q_perp) *ᵥ ((ρ ^ 2)⁻¹ • u) =
        (ρ ^ 2)⁻¹ • (Q_perpᵀ *ᵥ f) := by
      rw [Matrix.mulVec_smul, hu]
    have h2 : ρ ^ 2 • ((Q_perpᵀ * RadialBasis.phsKernelMatrix 2 x * Q_perp) *ᵥ u_scaled) =
        Q_perpᵀ *ᵥ f := by
      rw [← Matrix.smul_mulVec, ← hscale, hu_scaled]
    have h3 : (Q_perpᵀ * RadialBasis.phsKernelMatrix 2 x * Q_perp) *ᵥ u_scaled =
        (ρ ^ 2)⁻¹ • (Q_perpᵀ *ᵥ f) := by
      rw [← h2, smul_smul, inv_mul_cancel₀ (pow_pos hρ 2).ne', one_smul]
    exact h3.trans h1.symm
  rw [hw_scaled, hw, hu_eq, Matrix.mulVec_smul]

private lemma castAdd_ne_natAdd {S K : ℕ} (s : Fin S) (k : Fin K) :
    Fin.castAdd K s ≠ Fin.natAdd S k := by
  intro h
  have hv := congrArg Fin.val h
  simp only [Fin.val_castAdd, Fin.val_natAdd] at hv
  omega

/-- **Orthogonal block-partition equivalence (`main.tex:298-309`)**: given a thin QR complement
`IsThinQRComplement B Q R Q_perp` with `n = S + K`, the stacked orthogonal matrix
`H = (Matrix.fromRows Qᵀ Q_perpᵀ).reindex finSumFinEquiv (Equiv.refl (Fin (S + K)))` satisfies
`Hᵀ * H = 1`, `H * Hᵀ = 1`, upper-triangular block reduction of `B`, and
`H *ᵥ u` splits into `Qᵀ *ᵥ u` and `Q_perpᵀ *ᵥ u` for every vector `u`. -/
theorem isThinQRComplement_orthogonal_partition {S K : ℕ}
    {B : Matrix (Fin (S + K)) (Fin S) ℝ}
    {Q : Matrix (Fin (S + K)) (Fin S) ℝ} {R : Matrix (Fin S) (Fin S) ℝ}
    {Q_perp : Matrix (Fin (S + K)) (Fin K) ℝ}
    (hqr : IsThinQRComplement B Q R Q_perp) :
    let H : Matrix (Fin (S + K)) (Fin (S + K)) ℝ :=
      (Matrix.fromRows Qᵀ Q_perpᵀ).reindex finSumFinEquiv (Equiv.refl (Fin (S + K)))
    Hᵀ * H = 1 ∧ H * Hᵀ = 1 ∧
      (∀ u : Fin (S + K) → ℝ,
        (∀ s : Fin S, (H *ᵥ u) (Fin.castAdd K s) = (Qᵀ *ᵥ u) s) ∧
        (∀ k : Fin K, (H *ᵥ u) (Fin.natAdd S k) = (Q_perpᵀ *ᵥ u) k)) ∧
      (∀ s s' : Fin S, (H * B) (Fin.castAdd K s) s' = R s s') ∧
      (∀ (k : Fin K) (s' : Fin S), (H * B) (Fin.natAdd S k) s' = 0) := by
  intro H
  rcases hqr with ⟨hB, -, -, hQQ, hQpQp, hQQp, hcomp⟩
  have hQpQ : Q_perpᵀ * Q = 0 := by
    rw [← Matrix.transpose_transpose Q, ← Matrix.transpose_mul, hQQp, Matrix.transpose_zero]
  have hH_cast : ∀ s j, H (Fin.castAdd K s) j = Qᵀ s j := fun s j ↦ by
    simp [H]
  have hH_nat : ∀ k j, H (Fin.natAdd S k) j = Q_perpᵀ k j := fun k j ↦ by
    simp [H]
  have hHTH : Hᵀ * H = 1 := by
    ext i j
    have h1 : (∑ s : Fin S, Q i s * Q j s) = (Q * Qᵀ) i j := by
      simp [Matrix.mul_apply]
    have h2 : (∑ k : Fin K, Q_perp i k * Q_perp j k) = (Q_perp * Q_perpᵀ) i j := by
      simp [Matrix.mul_apply]
    calc (Hᵀ * H) i j
        = ∑ a : Fin (S + K), H a i * H a j := by simp [Matrix.mul_apply]
      _ = ∑ a : Fin S ⊕ Fin K, H (finSumFinEquiv a) i * H (finSumFinEquiv a) j :=
          (Equiv.sum_comp finSumFinEquiv _).symm
      _ = (∑ s : Fin S, Q i s * Q j s) + (∑ k : Fin K, Q_perp i k * Q_perp j k) := by
          rw [Fintype.sum_sum_type]
          simp [H]
      _ = (Q * Qᵀ + Q_perp * Q_perpᵀ) i j := by rw [h1, h2, Matrix.add_apply]
      _ = (1 : Matrix (Fin (S + K)) (Fin (S + K)) ℝ) i j := by rw [hcomp]
  have hHHT : H * Hᵀ = 1 := by
    ext a b
    refine Fin.addCases (fun s₁ ↦ Fin.addCases (fun s₂ ↦ ?_) (fun k₂ ↦ ?_) b)
      (fun k₁ ↦ Fin.addCases (fun s₂ ↦ ?_) (fun k₂ ↦ ?_) b) a
    · calc (H * Hᵀ) (Fin.castAdd K s₁) (Fin.castAdd K s₂)
          = (Qᵀ * Q) s₁ s₂ := by simp [Matrix.mul_apply, hH_cast]
        _ = (1 : Matrix (Fin (S + K)) (Fin (S + K)) ℝ) (Fin.castAdd K s₁) (Fin.castAdd K s₂) := by
            rw [hQQ]; simp [Matrix.one_apply, Fin.castAdd_inj]
    · calc (H * Hᵀ) (Fin.castAdd K s₁) (Fin.natAdd S k₂)
          = (Qᵀ * Q_perp) s₁ k₂ := by simp [Matrix.mul_apply, hH_cast, hH_nat]
        _ = (1 : Matrix (Fin (S + K)) (Fin (S + K)) ℝ) (Fin.castAdd K s₁) (Fin.natAdd S k₂) := by
            rw [hQQp]; simp [castAdd_ne_natAdd]
    · calc (H * Hᵀ) (Fin.natAdd S k₁) (Fin.castAdd K s₂)
          = (Q_perpᵀ * Q) k₁ s₂ := by simp [Matrix.mul_apply, hH_nat, hH_cast]
        _ = (1 : Matrix (Fin (S + K)) (Fin (S + K)) ℝ) (Fin.natAdd S k₁) (Fin.castAdd K s₂) := by
            rw [hQpQ]; simp [(castAdd_ne_natAdd s₂ k₁).symm]
    · calc (H * Hᵀ) (Fin.natAdd S k₁) (Fin.natAdd S k₂)
          = (Q_perpᵀ * Q_perp) k₁ k₂ := by simp [Matrix.mul_apply, hH_nat]
        _ = (1 : Matrix (Fin (S + K)) (Fin (S + K)) ℝ) (Fin.natAdd S k₁) (Fin.natAdd S k₂) := by
            rw [hQpQp]; simp [Matrix.one_apply, Fin.natAdd_inj]
  refine ⟨hHTH, hHHT, fun u ↦ ⟨fun s ↦ ?_, fun k ↦ ?_⟩, fun s s' ↦ ?_, fun k s' ↦ ?_⟩
  · simp only [Matrix.mulVec, dotProduct, hH_cast]
  · simp only [Matrix.mulVec, dotProduct, hH_nat]
  · calc (H * B) (Fin.castAdd K s) s'
        = (Qᵀ * B) s s' := by simp [Matrix.mul_apply, hH_cast]
      _ = R s s' := by rw [hB, ← Matrix.mul_assoc, hQQ, Matrix.one_mul]
  · calc (H * B) (Fin.natAdd S k) s'
        = (Q_perpᵀ * B) k s' := by simp [Matrix.mul_apply, hH_nat]
      _ = 0 := by rw [hB, ← Matrix.mul_assoc, hQpQ, Matrix.zero_mul, Matrix.zero_apply]

/-- **Householder reflector product to `IsThinQRComplement` (`main.tex:298-309`)**:
if `H = (vs.map householderReflector).prod` is a product of unit-vector Householder reflectors that
transforms `B : Matrix (Fin (S + K)) (Fin S) ℝ` into upper-triangular block form
`[Rᵀ, 0]ᵀ` with positive diagonal entries `0 < R s s`, then partitioning `Hᵀ` into its first `S`
and last `K` columns yields an `IsThinQRComplement B Q R Q_perp`. -/
theorem householderProduct_isThinQRComplement {S K : ℕ}
    (vs : List (Fin (S + K) → ℝ)) (hvs : ∀ v ∈ vs, v ⬝ᵥ v = 1)
    {B : Matrix (Fin (S + K)) (Fin S) ℝ} {R : Matrix (Fin S) (Fin S) ℝ}
    (hR_tri : R.IsUpperTriangular) (hR_pos : ∀ s : Fin S, 0 < R s s)
    (hHB_top : ∀ s s' : Fin S,
      ((vs.map householderReflector).prod * B) (Fin.castAdd K s) s' = R s s')
    (hHB_bot : ∀ (k : Fin K) (s' : Fin S),
      ((vs.map householderReflector).prod * B) (Fin.natAdd S k) s' = 0) :
    let H := (vs.map householderReflector).prod
    let Q : Matrix (Fin (S + K)) (Fin S) ℝ := Matrix.of fun i s ↦ H (Fin.castAdd K s) i
    let Q_perp : Matrix (Fin (S + K)) (Fin K) ℝ := Matrix.of fun i k ↦ H (Fin.natAdd S k) i
    IsThinQRComplement B Q R Q_perp := by
  intro H Q Q_perp
  obtain ⟨hHTH, hHHT⟩ := isOrthogonal_listProd_householderReflector vs hvs
  refine ⟨?_, hR_tri, hR_pos, ?_, ?_, ?_, ?_⟩
  · ext i s'
    have htop' : ∀ s : Fin S, (H * B) (Fin.castAdd K s) s' = R s s' := fun s ↦ hHB_top s s'
    have hbot' : ∀ k : Fin K, (H * B) (Fin.natAdd S k) s' = 0 := fun k ↦ hHB_bot k s'
    calc B i s'
        = (Hᵀ * (H * B)) i s' := by rw [← Matrix.mul_assoc, hHTH, Matrix.one_mul]
      _ = ∑ a : Fin (S + K), H a i * (H * B) a s' := by simp [Matrix.mul_apply]
      _ = ∑ a : Fin S ⊕ Fin K, H (finSumFinEquiv a) i * (H * B) (finSumFinEquiv a) s' :=
          (Equiv.sum_comp finSumFinEquiv _).symm
      _ = (Q * R) i s' := by
          rw [Fintype.sum_sum_type]
          simp [Q, htop', hbot', Matrix.mul_apply]
  · ext s₁ s₂
    have h := congrFun (congrFun hHHT (Fin.castAdd K s₁)) (Fin.castAdd K s₂)
    simpa [H, Matrix.mul_apply, Q, Matrix.one_apply, Fin.castAdd_inj] using h
  · ext k₁ k₂
    have h := congrFun (congrFun hHHT (Fin.natAdd S k₁)) (Fin.natAdd S k₂)
    simpa [H, Matrix.mul_apply, Q_perp, Matrix.one_apply, Fin.natAdd_inj] using h
  · ext s k
    have h := congrFun (congrFun hHHT (Fin.castAdd K s)) (Fin.natAdd S k)
    simpa [H, Matrix.mul_apply, Q, Q_perp, Matrix.one_apply, castAdd_ne_natAdd] using h
  · ext i j
    have h := congrFun (congrFun hHTH i) j
    rw [Matrix.mul_apply, ← Equiv.sum_comp finSumFinEquiv, Fintype.sum_sum_type] at h
    simpa [H, Matrix.add_apply, Matrix.mul_apply, Q, Q_perp] using h

end EndToEndSequentialQR

/-! ### 2. 2D Fast Multipole Translation Operators (M2M, L2L, M2L) -/

section FmmTranslations

/-- Outgoing-to-outgoing (M2M) translation operator mapping `(Q, a)` centered at a child center
with offset `c = z_child - z_parent` to the `k`-th parent multipole coefficient. -/
noncomputable def outgoingTranslateCoeff (Q : ℂ) (a : ℕ → ℂ) (c : ℂ) (k : ℕ) : ℂ :=
  Q * c ^ (k + 1) / ((k + 1 : ℕ) : ℂ) +
    ∑ m ∈ Finset.range (k + 1),
      ((Nat.choose k m : ℕ) : ℂ) * a m * c ^ (k - m)

/-- Definitional formula for `outgoingTranslateCoeff`. -/
theorem outgoingTranslateCoeff_def (Q : ℂ) (a : ℕ → ℂ) (c : ℂ) (k : ℕ) :
    outgoingTranslateCoeff Q a c k =
      Q * c ^ (k + 1) / ((k + 1 : ℕ) : ℂ) +
        ∑ m ∈ Finset.range (k + 1),
          ((Nat.choose k m : ℕ) : ℂ) * a m * c ^ (k - m) :=
  rfl

private lemma div_succ_mul_choose_eq (k m : ℕ) :
    ((Nat.choose (k + 1) (m + 1) : ℕ) : ℂ) / ((k + 1 : ℕ) : ℂ) =
      ((Nat.choose k m : ℕ) : ℂ) / ((m + 1 : ℕ) : ℂ) := by
  have hmul : (m + 1) * Nat.choose (k + 1) (m + 1) = (k + 1) * Nat.choose k m := by
    linarith [Nat.add_one_mul_choose_eq k m]
  have hmulC : ((m + 1 : ℕ) : ℂ) * ((Nat.choose (k + 1) (m + 1) : ℕ) : ℂ) =
      ((k + 1 : ℕ) : ℂ) * ((Nat.choose k m : ℕ) : ℂ) := by
    exact_mod_cast hmul
  have hm0 : ((m + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m)
  have hk0 : ((k + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k)
  rw [div_eq_div_iff hk0 hm0]
  linear_combination hmulC

/-- **Exact outgoing-to-outgoing (M2M) translation theorem**: shifting source coordinates
`z j ↦ z j + c` transforms `outgoingMultipoleCoeff` via `outgoingTranslateCoeff` identically for
every order `k : ℕ`. -/
theorem outgoingTranslateCoeff_eq {N : ℕ} (q z : Fin N → ℂ) (c : ℂ) (k : ℕ) :
    outgoingMultipoleCoeff q (fun j ↦ z j + c) k =
      outgoingTranslateCoeff (outgoingTotalCharge q) (outgoingMultipoleCoeff q z) c k := by
  rw [outgoingMultipoleCoeff_def, outgoingTranslateCoeff_def, outgoingTotalCharge_def]
  have hpow : ∀ u : ℂ, (u + c) ^ (k + 1) / ((k + 1 : ℕ) : ℂ) =
      c ^ (k + 1) / ((k + 1 : ℕ) : ℂ) +
        ∑ m ∈ Finset.range (k + 1),
          ((Nat.choose k m : ℕ) : ℂ) * (u ^ (m + 1) / ((m + 1 : ℕ) : ℂ)) * c ^ (k - m) := by
    intro u
    rw [add_pow u c (k + 1), Finset.sum_range_succ']
    simp only [Nat.choose_zero_right, Nat.cast_one, mul_one, pow_zero, Nat.sub_zero,
      Nat.succ_sub_succ_eq_sub, add_div]
    rw [add_comm _ (1 * c ^ (k + 1) / ((k + 1 : ℕ) : ℂ)), one_mul]
    congr 1
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    have hch := div_succ_mul_choose_eq k m
    calc u ^ (m + 1) * c ^ (k - m) * ((Nat.choose (k + 1) (m + 1) : ℕ) : ℂ) /
          ((k + 1 : ℕ) : ℂ)
        = (((Nat.choose (k + 1) (m + 1) : ℕ) : ℂ) / ((k + 1 : ℕ) : ℂ)) *
            u ^ (m + 1) * c ^ (k - m) := by ring
      _ = (((Nat.choose k m : ℕ) : ℂ) / ((m + 1 : ℕ) : ℂ)) *
            u ^ (m + 1) * c ^ (k - m) := by rw [hch]
      _ = ((Nat.choose k m : ℕ) : ℂ) * (u ^ (m + 1) / ((m + 1 : ℕ) : ℂ)) * c ^ (k - m) := by
          ring
  simp_rw [hpow, mul_add, Finset.sum_add_distrib]
  congr 1
  · rw [← Finset.sum_mul, mul_div_assoc]
  · simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [outgoingMultipoleCoeff_def, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ ↦ by ring

/-- Incoming-to-incoming (L2L) constant-term shift `b₀ - ∑ m < p, b m * c ^ (m + 1)`. -/
def incomingTranslateConst (b₀ : ℂ) (b : ℕ → ℂ) (c : ℂ) (p : ℕ) : ℂ :=
  b₀ - ∑ m ∈ Finset.range p, b m * c ^ (m + 1)

/-- Incoming-to-incoming (L2L) coefficient shift mapping `(b₀, ..., b_{p-1})` centered at a
parent box to child coefficients at offset `c = z_child - z_parent`. -/
def incomingTranslateCoeff (b : ℕ → ℂ) (c : ℂ) (p k : ℕ) : ℂ :=
  ∑ m ∈ Finset.Ico k p, ((Nat.choose (m + 1) (k + 1) : ℕ) : ℂ) * b m * c ^ (m - k)

/-- **Exact incoming-to-incoming (L2L) translation theorem**: shifting evaluation coordinate
`z ↦ ζ + c` in `incomingExpansion q w p` produces `incomingTranslateConst` and
`incomingTranslateCoeff` identically for every truncation order `p` and `ζ : ℂ`. -/
theorem incomingExpansion_translate_eq {M : ℕ} (q w : Fin M → ℂ) (p : ℕ) (c ζ : ℂ) :
    incomingExpansion q w p (ζ + c) =
      incomingTranslateConst (incomingLocalConst q w) (incomingLocalCoeff q w) c p -
        ∑ k ∈ Finset.range p,
          incomingTranslateCoeff (incomingLocalCoeff q w) c p k * ζ ^ (k + 1) := by
  let b := incomingLocalCoeff q w
  rw [incomingExpansion_def, incomingTranslateConst]
  change incomingLocalConst q w - ∑ m ∈ Finset.range p, b m * (ζ + c) ^ (m + 1) =
    (incomingLocalConst q w - ∑ m ∈ Finset.range p, b m * c ^ (m + 1)) -
      ∑ k ∈ Finset.range p, incomingTranslateCoeff b c p k * ζ ^ (k + 1)
  have hexp : ∑ m ∈ Finset.range p, b m * (ζ + c) ^ (m + 1) =
      (∑ m ∈ Finset.range p, b m * c ^ (m + 1)) +
        ∑ k ∈ Finset.range p, incomingTranslateCoeff b c p k * ζ ^ (k + 1) := by
    have hterm : ∀ m : ℕ, b m * (ζ + c) ^ (m + 1) =
        b m * c ^ (m + 1) +
          ∑ k ∈ Finset.range (m + 1),
            ((Nat.choose (m + 1) (k + 1) : ℕ) : ℂ) * b m * c ^ (m - k) * ζ ^ (k + 1) := by
      intro m
      rw [add_pow ζ c (m + 1), Finset.sum_range_succ']
      simp only [Nat.choose_zero_right, Nat.cast_one, one_mul, mul_one, pow_zero, Nat.sub_zero,
        Nat.succ_sub_succ_eq_sub, mul_add, Finset.mul_sum]
      rw [add_comm]
      congr 1
      refine Finset.sum_congr rfl fun k _ ↦ by ring
    simp_rw [hterm, Finset.sum_add_distrib]
    congr 1
    have hswap :
        (∑ m ∈ Finset.range p, ∑ k ∈ Finset.range (m + 1),
          ((Nat.choose (m + 1) (k + 1) : ℕ) : ℂ) * b m * c ^ (m - k) * ζ ^ (k + 1)) =
        ∑ k ∈ Finset.range p, ∑ m ∈ Finset.Ico k p,
          ((Nat.choose (m + 1) (k + 1) : ℕ) : ℂ) * b m * c ^ (m - k) * ζ ^ (k + 1) := by
      let f : ℕ → ℕ → ℂ := fun m k ↦
        ((Nat.choose (m + 1) (k + 1) : ℕ) : ℂ) * b m * c ^ (m - k) * ζ ^ (k + 1)
      have h1 : (∑ m ∈ Finset.range p, ∑ k ∈ Finset.range (m + 1), f m k) =
          ∑ m ∈ Finset.range p, ∑ k ∈ Finset.range p, if k ≤ m then f m k else 0 := by
        refine Finset.sum_congr rfl fun m hm ↦ ?_
        have hsub : Finset.range (m + 1) ⊆ Finset.range p :=
          Finset.range_mono (Nat.succ_le_of_lt (Finset.mem_range.mp hm))
        rw [← Finset.sum_subset hsub]
        · refine Finset.sum_congr rfl fun k hk ↦ ?_
          simp [Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)]
        · intro k _ hk
          have hnot : ¬ k ≤ m := fun hle ↦ hk (Finset.mem_range.mpr (Nat.lt_succ_of_le hle))
          simp [hnot]
      have h2 : (∑ k ∈ Finset.range p, ∑ m ∈ Finset.Ico k p, f m k) =
          ∑ k ∈ Finset.range p, ∑ m ∈ Finset.range p, if k ≤ m then f m k else 0 := by
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        have hsub : Finset.Ico k p ⊆ Finset.range p := fun m hm ↦
          Finset.mem_range.mpr (Finset.mem_Ico.mp hm).2
        rw [← Finset.sum_subset hsub]
        · refine Finset.sum_congr rfl fun m hm ↦ ?_
          simp [(Finset.mem_Ico.mp hm).1]
        · intro m hm hnot
          have hm_lt : m < p := Finset.mem_range.mp hm
          have hnot_le : ¬ k ≤ m := fun hle ↦ hnot (Finset.mem_Ico.mpr ⟨hle, hm_lt⟩)
          simp [hnot_le]
      rw [h1, h2, Finset.sum_comm]
    rw [hswap]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [incomingTranslateCoeff, Finset.sum_mul]
  rw [hexp]; ring

/-- Outgoing-to-incoming (M2L) constant term mapping a `p`-term outgoing expansion `(Q, a)` at
separation vector `w₀ = z_target - z_source` to the incoming constant term. -/
noncomputable def outgoingToIncomingConst (Q : ℂ) (a : ℕ → ℂ) (p : ℕ) (w₀ : ℂ) : ℂ :=
  Q * Complex.log w₀ - ∑ m ∈ Finset.range p, a m / w₀ ^ (m + 1)

/-- Outgoing-to-incoming (M2L) local expansion coefficient mapping a `p`-term outgoing expansion
`(Q, a)` at separation vector `w₀ = z_target - z_source` to the `(k + 1)`-st incoming
coefficient. -/
noncomputable def outgoingToIncomingCoeff (Q : ℂ) (a : ℕ → ℂ) (p : ℕ) (w₀ : ℂ) (k : ℕ) : ℂ :=
  (-1 : ℂ) ^ (k + 1) *
    (Q / (((k + 1 : ℕ) : ℂ) * w₀ ^ (k + 1)) +
      ∑ m ∈ Finset.range p,
        ((Nat.choose (m + k + 1) (k + 1) : ℕ) : ℂ) * a m / w₀ ^ (m + k + 2))

private lemma sum_range_choose_add (m k : ℕ) :
    ∑ i ∈ Finset.range (k + 1), Nat.choose (m + i) m = Nat.choose (m + k + 1) (m + 1) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, ih, show m + (k + 1) = m + k + 1 by ring,
      Nat.choose_succ_succ (m + k + 1) m, add_comm]

private lemma sum_range_choose_mul_comm {R : Type*} [CommRing R] (m k : ℕ) (x : R) :
    (∑ i ∈ Finset.range (k + 1),
      ((Nat.choose (m + i) i : ℕ) : R) * x ^ i * x ^ (k - i)) =
    ((Nat.choose (m + 1 + k) k : ℕ) : R) * x ^ k := by
  have hterm : ∀ i ∈ Finset.range (k + 1),
      ((Nat.choose (m + i) i : ℕ) : R) * x ^ i * x ^ (k - i) =
        ((Nat.choose (m + i) m : ℕ) : R) * x ^ k := fun i hi ↦ by
    have hik : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    rw [mul_assoc, ← pow_add, Nat.add_sub_cancel' hik, Nat.choose_symm_add]
  rw [Finset.sum_congr rfl hterm, ← Finset.sum_mul]
  congr 1
  have hsym : Nat.choose (m + 1 + k) k = Nat.choose (m + k + 1) (m + 1) := by
    rw [show m + 1 + k = k + (m + 1) by ring, Nat.choose_symm_add,
      show k + (m + 1) = m + k + 1 by ring]
  have hnat : ∑ i ∈ Finset.range (k + 1), (m + i).choose m = (m + 1 + k).choose k :=
    (sum_range_choose_add m k).trans hsym.symm
  rw [← Nat.cast_sum, hnat]

private lemma summable_choose_mul_pow_real {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (m : ℕ) :
    Summable fun k : ℕ ↦ ((Nat.choose (m + k) k : ℕ) : ℝ) * r ^ k := by
  induction m with
  | zero =>
    simpa using summable_geometric_of_lt_one hr0 hr1
  | succ m ih =>
    have hprod := ih.mul_of_nonneg (summable_geometric_of_lt_one hr0 hr1)
      (fun _ ↦ by positivity) (fun _ ↦ by positivity)
    have hsum_eq :
        (fun k : ℕ ↦ ∑ i ∈ Finset.range (k + 1),
          ((Nat.choose (m + i) i : ℕ) : ℝ) * r ^ i * r ^ (k - i)) =
        (fun k : ℕ ↦ ((Nat.choose (m + 1 + k) k : ℕ) : ℝ) * r ^ k) :=
      funext fun k ↦ sum_range_choose_mul_comm m k r
    exact hsum_eq ▸ summable_sum_mul_range_of_summable_mul hprod

private lemma hasSum_inv_one_add_pow {u : ℂ} (hu : ‖u‖ < 1) :
    ∀ m : ℕ,
      HasSum (fun k : ℕ ↦ ((Nat.choose (m + k) k : ℕ) : ℂ) * (-u) ^ k)
        ((1 + u)⁻¹ ^ (m + 1)) := by
  intro m
  have hnu : ‖-u‖ < 1 := by simpa using hu
  induction m with
  | zero =>
    simpa [sub_neg_eq_add] using hasSum_geometric_of_norm_lt_one hnu
  | succ m ih =>
    have hnorm1 : Summable fun i : ℕ ↦ ‖((Nat.choose (m + i) i : ℕ) : ℂ) * (-u) ^ i‖ := by
      simpa [Complex.norm_natCast] using
        summable_choose_mul_pow_real (norm_nonneg (-u)) hnu m
    have hmul := hasSum_sum_range_mul_of_summable_norm hnorm1
      (summable_geometric_of_norm_lt_one hnu).norm
    have hlim :
        (∑' n : ℕ, ((Nat.choose (m + n) n : ℕ) : ℂ) * (-u) ^ n) * (∑' n : ℕ, (-u) ^ n) =
        (1 + u)⁻¹ ^ (m + 1 + 1) := by
      rw [ih.tsum_eq, (hasSum_geometric_of_norm_lt_one hnu).tsum_eq, sub_neg_eq_add]
      ring
    have hsum_eq :
        (fun k : ℕ ↦ ∑ i ∈ Finset.range (k + 1),
          (((Nat.choose (m + i) i : ℕ) : ℂ) * (-u) ^ i) * (-u) ^ (k - i)) =
        (fun k : ℕ ↦ ((Nat.choose (m + 1 + k) k : ℕ) : ℂ) * (-u) ^ k) :=
      funext fun k ↦ sum_range_choose_mul_comm m k (-u)
    rw [hlim, hsum_eq] at hmul
    exact hmul

private lemma hasSum_inv_add_pow_shift {w₀ ζ : ℂ} (hw₀ : w₀ ≠ 0) (hζ : ‖ζ‖ < ‖w₀‖) (m : ℕ) :
    HasSum (fun k : ℕ ↦
        (-1 : ℂ) ^ (k + 1) * ((Nat.choose (m + k + 1) (k + 1) : ℕ) : ℂ) /
          w₀ ^ (m + k + 2) * ζ ^ (k + 1))
      (1 / (w₀ + ζ) ^ (m + 1) - 1 / w₀ ^ (m + 1)) := by
  have hu : ‖ζ / w₀‖ < 1 := by
    rw [norm_div, div_lt_one (norm_pos_iff.mpr hw₀)]
    exact hζ
  have hwζ0 : w₀ + ζ ≠ 0 := by
    intro h0
    have heq : ζ = -w₀ := by linear_combination h0
    have hn : ‖ζ‖ = ‖w₀‖ := by rw [heq, norm_neg]
    exact hζ.ne hn
  have hbase := (hasSum_inv_one_add_pow hu m).mul_left (1 / w₀ ^ (m + 1))
  have hlim : (1 / w₀ ^ (m + 1)) * (1 + ζ / w₀)⁻¹ ^ (m + 1) = 1 / (w₀ + ζ) ^ (m + 1) := by
    have h1 : 1 + ζ / w₀ = (w₀ + ζ) / w₀ := by field_simp [hw₀]
    rw [h1, inv_div]
    simp only [div_pow]
    field_simp [hw₀, hwζ0]
  rw [hlim] at hbase
  have hsub : HasSum
      (fun i : ℕ ↦ (1 / w₀ ^ (m + 1)) * (((Nat.choose (m + i) i : ℕ) : ℂ) * (-(ζ / w₀)) ^ i))
      ((1 / (w₀ + ζ) ^ (m + 1) - 1 / w₀ ^ (m + 1)) +
        ∑ i ∈ Finset.range 1,
          (1 / w₀ ^ (m + 1)) * (((Nat.choose (m + i) i : ℕ) : ℂ) * (-(ζ / w₀)) ^ i)) := by
    simpa only [Finset.sum_range_one, Nat.add_zero, Nat.choose_zero_right, Nat.cast_one,
      pow_zero, mul_one, sub_add_cancel] using hbase
  have hsplit := (hasSum_nat_add_iff 1).mpr hsub
  refine hsplit.congr_fun fun k ↦ ?_
  have hpow_neg : (-(ζ / w₀)) ^ (k + 1) = (-1 : ℂ) ^ (k + 1) * ζ ^ (k + 1) / w₀ ^ (k + 1) := by
    rw [neg_pow, div_pow, mul_div_assoc]
  rw [show m + (k + 1) = m + k + 1 by ring, hpow_neg]
  field_simp [hw₀]
  rw [show m + k + 2 = (m + 1) + (k + 1) by ring, pow_add]
  ring

private lemma hasSum_outgoingToIncoming_sub_one_div (Q : ℂ) (a : ℕ → ℂ) (p : ℕ)
    {w₀ ζ : ℂ} (hw₀ : w₀ ≠ 0) (hζ : ‖ζ‖ < ‖w₀‖) :
    HasSum (fun k : ℕ ↦ outgoingToIncomingCoeff Q a p w₀ k * ζ ^ (k + 1))
      ((-Q * Complex.log (1 + ζ / w₀)) +
        ∑ m ∈ Finset.range p, (a m / (w₀ + ζ) ^ (m + 1) - a m / w₀ ^ (m + 1))) := by
  have hlog_series :
      HasSum (fun k : ℕ ↦ (-1 : ℂ) ^ (k + 1) *
          (Q / (((k + 1 : ℕ) : ℂ) * w₀ ^ (k + 1))) * ζ ^ (k + 1))
        (-Q * Complex.log (1 + ζ / w₀)) := by
    have h0 := (hasSum_multipoleSeriesTerm (w := w₀) (z := -ζ) (by simpa using hζ)).mul_left Q
    rw [mul_neg] at h0
    rw [show -Q * Complex.log (1 + ζ / w₀) = -(Q * Complex.log (1 - (-ζ) / w₀)) by
      rw [show 1 - (-ζ) / w₀ = 1 + ζ / w₀ by ring]; ring]
    refine h0.congr_fun fun k ↦ ?_
    have hpow_neg : (-(ζ / w₀)) ^ (k + 1) = (-1 : ℂ) ^ (k + 1) * ζ ^ (k + 1) / w₀ ^ (k + 1) := by
      rw [neg_pow, div_pow, mul_div_assoc]
    rw [multipoleSeriesTerm_def, neg_div, hpow_neg]
    ring
  have hm_series : ∀ m : ℕ,
      HasSum (fun k : ℕ ↦
          (-1 : ℂ) ^ (k + 1) *
            (((Nat.choose (m + k + 1) (k + 1) : ℕ) : ℂ) * a m / w₀ ^ (m + k + 2)) *
            ζ ^ (k + 1))
        (a m / (w₀ + ζ) ^ (m + 1) - a m / w₀ ^ (m + 1)) := fun m ↦ by
    have h := (hasSum_inv_add_pow_shift hw₀ hζ m).mul_left (a m)
    have hlim_m : a m * (1 / (w₀ + ζ) ^ (m + 1) - 1 / w₀ ^ (m + 1)) =
        a m / (w₀ + ζ) ^ (m + 1) - a m / w₀ ^ (m + 1) := by ring
    rw [hlim_m] at h
    exact h.congr_fun fun k ↦ by ring
  have hsum_m := hasSum_sum fun m (_ : m ∈ Finset.range p) ↦ hm_series m
  refine (hlog_series.add hsum_m).congr_fun fun k ↦ ?_
  simp only [outgoingToIncomingCoeff, add_mul, mul_add, Finset.sum_mul, Finset.mul_sum]

/-- **Convergent complex outgoing-to-incoming (M2L) translation theorem**: for any separation vector
`w₀ = z_target - z_source ≠ 0` and local target offset `ζ` with `‖ζ‖ < ‖w₀‖` satisfying the
principal-logarithm branch condition `Complex.arg w₀ + Complex.arg (1 + ζ / w₀) ∈ Ioc (-π) π`,
the infinite series with M2L coefficients `outgoingToIncomingCoeff Q a p w₀ k` converges to
`outgoingToIncomingConst Q a p w₀ - (Q * log (w₀ + ζ) - ∑ m < p, a m / (w₀ + ζ) ^ (m + 1))`. -/
theorem hasSum_outgoingToIncoming (Q : ℂ) (a : ℕ → ℂ) (p : ℕ) {w₀ ζ : ℂ}
    (hw₀ : w₀ ≠ 0) (hζ : ‖ζ‖ < ‖w₀‖)
    (harg : Complex.arg w₀ + Complex.arg (1 + ζ / w₀) ∈ Set.Ioc (-Real.pi) Real.pi) :
    HasSum (fun k : ℕ ↦ outgoingToIncomingCoeff Q a p w₀ k * ζ ^ (k + 1))
      (outgoingToIncomingConst Q a p w₀ -
        (Q * Complex.log (w₀ + ζ) - ∑ m ∈ Finset.range p, a m / (w₀ + ζ) ^ (m + 1))) := by
  have h1z0 : 1 + ζ / w₀ ≠ 0 := by
    intro h0
    have heq : -(ζ / w₀) = 1 := by linear_combination -h0
    have hnorm : ‖-(ζ / w₀)‖ = 1 := by rw [heq, norm_one]
    rw [norm_neg, norm_div, div_eq_one_iff_eq (norm_ne_zero_iff.mpr hw₀)] at hnorm
    exact hζ.ne hnorm
  have hlog : Complex.log (w₀ + ζ) = Complex.log w₀ + Complex.log (1 + ζ / w₀) := by
    have hmul : w₀ * (1 + ζ / w₀) = w₀ + ζ := by field_simp [hw₀]
    rw [← hmul]
    exact (Complex.log_mul_eq_add_log_iff hw₀ h1z0).mpr harg
  have hlim :
      (-Q * Complex.log (1 + ζ / w₀)) +
        ∑ m ∈ Finset.range p, (a m / (w₀ + ζ) ^ (m + 1) - a m / w₀ ^ (m + 1)) =
      outgoingToIncomingConst Q a p w₀ -
        (Q * Complex.log (w₀ + ζ) - ∑ m ∈ Finset.range p, a m / (w₀ + ζ) ^ (m + 1)) := by
    rw [outgoingToIncomingConst, hlog, Finset.sum_sub_distrib, mul_add, neg_mul]
    abel
  exact hlim ▸ hasSum_outgoingToIncoming_sub_one_div Q a p hw₀ hζ

/-- **Unconditional real-part M2L translation theorem for 2D logarithmic potentials**: for any real
total charge `q : ℝ`, separation vector `w₀ ≠ 0`, and local target offset `ζ` with `‖ζ‖ < ‖w₀‖`
(with no branch-cut restriction on `arg w₀`), the real part of the M2L series converges to
`(outgoingToIncomingConst q a p w₀).re -
  (q * Real.log ‖w₀ + ζ‖ - Re ∑ m < p, a m / (w₀ + ζ)^(m+1))`. -/
theorem hasSum_re_outgoingToIncoming (q : ℝ) (a : ℕ → ℂ) (p : ℕ) {w₀ ζ : ℂ}
    (hw₀ : w₀ ≠ 0) (hζ : ‖ζ‖ < ‖w₀‖) :
    HasSum (fun k : ℕ ↦ (outgoingToIncomingCoeff (q : ℂ) a p w₀ k * ζ ^ (k + 1)).re)
      ((outgoingToIncomingConst (q : ℂ) a p w₀).re -
        (q * Real.log ‖w₀ + ζ‖ -
          (∑ m ∈ Finset.range p, a m / (w₀ + ζ) ^ (m + 1)).re)) := by
  have h1z0 : 1 + ζ / w₀ ≠ 0 := by
    intro h0
    have heq : -(ζ / w₀) = 1 := by linear_combination -h0
    have hnorm : ‖-(ζ / w₀)‖ = 1 := by rw [heq, norm_one]
    rw [norm_neg, norm_div, div_eq_one_iff_eq (norm_ne_zero_iff.mpr hw₀)] at hnorm
    exact hζ.ne hnorm
  have hwζ0 : w₀ + ζ ≠ 0 := by
    intro h0
    apply h1z0
    have hmul : w₀ * (1 + ζ / w₀) = w₀ + ζ := by field_simp [hw₀]
    rw [h0, mul_eq_zero] at hmul
    exact hmul.resolve_left hw₀
  have hcomplex := hasSum_outgoingToIncoming_sub_one_div (q : ℂ) a p hw₀ hζ
  have hreal := Complex.reCLM.hasSum hcomplex
  simp only [Complex.reCLM_apply, Complex.add_re] at hreal
  have hlog_re : (-(q : ℂ) * Complex.log (1 + ζ / w₀)).re =
      q * Real.log ‖w₀‖ - q * Real.log ‖w₀ + ζ‖ := by
    have hmul :
        (-(q : ℂ) * Complex.log (1 + ζ / w₀)).re = -q * (Complex.log (1 + ζ / w₀)).re := by
      simp [Complex.mul_re]
    rw [hmul, Complex.log_re, show 1 + ζ / w₀ = (w₀ + ζ) / w₀ by field_simp [hw₀],
      norm_div, Real.log_div (norm_ne_zero_iff.mpr hwζ0) (norm_ne_zero_iff.mpr hw₀)]
    ring
  have hconst_re : (outgoingToIncomingConst (q : ℂ) a p w₀).re =
      q * Real.log ‖w₀‖ - (∑ m ∈ Finset.range p, a m / w₀ ^ (m + 1)).re := by
    rw [outgoingToIncomingConst, Complex.sub_re,
      show ((q : ℂ) * Complex.log w₀).re = q * (Complex.log w₀).re by simp [Complex.mul_re],
      Complex.log_re]
  have hsum_re :
      (∑ m ∈ Finset.range p, (a m / (w₀ + ζ) ^ (m + 1) - a m / w₀ ^ (m + 1))).re =
      (∑ m ∈ Finset.range p, a m / (w₀ + ζ) ^ (m + 1)).re -
        (∑ m ∈ Finset.range p, a m / w₀ ^ (m + 1)).re := by
    rw [Finset.sum_sub_distrib, Complex.sub_re]
  have hlim_re :
      (-(q : ℂ) * Complex.log (1 + ζ / w₀)).re +
        (∑ m ∈ Finset.range p, (a m / (w₀ + ζ) ^ (m + 1) - a m / w₀ ^ (m + 1))).re =
      (outgoingToIncomingConst (q : ℂ) a p w₀).re -
        (q * Real.log ‖w₀ + ζ‖ -
          (∑ m ∈ Finset.range p, a m / (w₀ + ζ) ^ (m + 1)).re) := by
    rw [hlog_re, hsum_re, hconst_re]
    abel
  exact hlim_re ▸ hreal

end FmmTranslations

/-! ### 3. Gaussian Log-Determinant, Negative Log-Likelihood, and KL Divergence -/

section GaussianLogLikelihood

/-- Exact unnormalized Gaussian negative log-likelihood
$\ell(\Sigma, y) = \frac{1}{2}(\log \det \Sigma + y^\top \Sigma^{-1} y)$. -/
noncomputable def gaussianNegLogLik {n : ℕ} (Sigma : Matrix (Fin n) (Fin n) ℝ)
    (y : Fin n → ℝ) : ℝ :=
  (Real.log Sigma.det + dotProduct y (Sigma⁻¹ *ᵥ y)) / 2

/-- Definitional formula for `gaussianNegLogLik`. -/
theorem gaussianNegLogLik_def {n : ℕ} (Sigma : Matrix (Fin n) (Fin n) ℝ) (y : Fin n → ℝ) :
    gaussianNegLogLik Sigma y = (Real.log Sigma.det + dotProduct y (Sigma⁻¹ *ᵥ y)) / 2 :=
  rfl

/-- Vecchia approximate unnormalized Gaussian negative log-likelihood
$\ell_{\mathrm{Vecchia}}(\Sigma, \sigma, y) =
\frac{1}{2}(-\log \det(\tilde{U} \tilde{U}^\top) + y^\top (\tilde{U} \tilde{U}^\top) y)$. -/
noncomputable def vecchiaNegLogLik {n : ℕ} (Sigma : Matrix (Fin n) (Fin n) ℝ)
    (σ : Fin n → Finset (Fin n)) (y : Fin n → ℝ) : ℝ :=
  let U := vecchiaInvCholesky Sigma σ
  (-Real.log (U * Uᵀ).det + dotProduct y ((U * Uᵀ) *ᵥ y)) / 2

/-- Definitional formula for `vecchiaNegLogLik`. -/
theorem vecchiaNegLogLik_def {n : ℕ} (Sigma : Matrix (Fin n) (Fin n) ℝ)
    (σ : Fin n → Finset (Fin n)) (y : Fin n → ℝ) :
    vecchiaNegLogLik Sigma σ y =
      let U := vecchiaInvCholesky Sigma σ
      (-Real.log (U * Uᵀ).det + dotProduct y ((U * Uᵀ) *ᵥ y)) / 2 :=
  rfl

/-- **Log-determinant decomposition of the Vecchia precision matrix**: for `Sigma.PosDef` and
`∀ j, ∀ i ∈ σ j, i < j`,
$-\log \det(\tilde{U} \tilde{U}^\top) = \sum_{j=0}^{n-1} \log \tilde{\sigma}_j^2$. -/
theorem neg_log_det_vecchiaPrecision_eq_sum {n : ℕ} {Sigma : Matrix (Fin n) (Fin n) ℝ}
    (hSigma : Sigma.PosDef) {σ : Fin n → Finset (Fin n)}
    (hσ : ∀ j, ∀ i ∈ σ j, i < j) :
    -Real.log (vecchiaInvCholesky Sigma σ * (vecchiaInvCholesky Sigma σ)ᵀ).det =
      ∑ j : Fin n, Real.log (vecchiaCondVariance Sigma σ j) := by
  let U := vecchiaInvCholesky Sigma σ
  have hdet_U : U.det = ∏ j : Fin n, (Real.sqrt (vecchiaCondVariance Sigma σ j))⁻¹ := by
    rw [Matrix.det_of_isUpperTriangular (isUpperTriangular_vecchiaInvCholesky Sigma σ)]
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    rw [vecchiaInvCholesky_def, Matrix.of_apply, ite_eq_left rfl]
  have hdet_UU : (U * Uᵀ).det = ∏ j : Fin n, (vecchiaCondVariance Sigma σ j)⁻¹ := by
    rw [Matrix.det_mul, Matrix.det_transpose, hdet_U, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    rw [← mul_inv, Real.mul_self_sqrt (vecchiaCondVariance_pos hSigma (hσ j)).le]
  rw [hdet_UU, Real.log_prod fun j _ ↦
    inv_ne_zero (vecchiaCondVariance_pos hSigma (hσ j)).ne', ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Real.log_inv, neg_neg]

/-- **Log-determinant decomposition of `Sigma`**: for `Sigma.PosDef`,
$\log \det \Sigma = \sum_{j=0}^{n-1} \log \sigma_j^2$. -/
theorem log_det_eq_sum_log_condVariance {n : ℕ} {Sigma : Matrix (Fin n) (Fin n) ℝ}
    (hSigma : Sigma.PosDef) :
    Real.log Sigma.det = ∑ j : Fin n, Real.log (condVariance Sigma j) := by
  have hinv_eq := inv_eq_exactInvCholesky_mul_transpose hSigma
  have hdet_inv : Sigma⁻¹.det = (Sigma.det)⁻¹ := by
    rw [Matrix.det_nonsing_inv, Ring.inverse_eq_inv']
  have hlog : Real.log Sigma.det = -Real.log Sigma⁻¹.det := by
    rw [hdet_inv, Real.log_inv, neg_neg]
  rw [hlog, hinv_eq, ← vecchiaInvCholesky_prefixIndices_eq Sigma]
  exact neg_log_det_vecchiaPrecision_eq_sum hSigma
    (fun j i hi ↦ (mem_prefixIndices j i).mp hi)

/-- **Additive conditional decomposition of the exact Gaussian negative log-likelihood
(`\eqref{eq:vecchia_sumform}`)**: for `Sigma.PosDef` and `y : Fin n → ℝ`,
$$\ell(\Sigma, y) =
  \sum_{j=0}^{n-1} \frac{1}{2}
    \left(\log \sigma_j^2 + \frac{(y_j - \bm{\lambda}_j^\top y_{<j})^2}{\sigma_j^2}\right).$$ -/
theorem gaussianNegLogLik_eq_sum {n : ℕ} {Sigma : Matrix (Fin n) (Fin n) ℝ}
    (hSigma : Sigma.PosDef) (y : Fin n → ℝ) :
    gaussianNegLogLik Sigma y =
      ∑ j : Fin n,
        (Real.log (condVariance Sigma j) +
          (y j - dotProduct (krigingWeights Sigma j) (fun i : prefixIndices j ↦ y i.1)) ^ 2 /
            condVariance Sigma j) / 2 := by
  rw [gaussianNegLogLik_def, log_det_eq_sum_log_condVariance hSigma,
    quadForm_inv_eq_sum_condVariance hSigma y, ← Finset.sum_add_distrib, Finset.sum_div]

/-- **Additive conditional decomposition of the Vecchia negative log-likelihood
(`\eqref{eq:vecchia_sumform}`)**: for `Sigma.PosDef`, `∀ j, ∀ i ∈ σ j, i < j`, and
`y : Fin n → ℝ`,
$$\ell_{\mathrm{Vecchia}}(\Sigma, \sigma, y) =
  \sum_{j=0}^{n-1} \frac{1}{2}
    \left(\log \tilde{\sigma}_j^2 +
      \frac{(y_j - \tilde{\bm{\lambda}}_j^\top y_{\sigma(j)})^2}{\tilde{\sigma}_j^2}\right).$$ -/
theorem vecchiaNegLogLik_eq_sum {n : ℕ} {Sigma : Matrix (Fin n) (Fin n) ℝ}
    (hSigma : Sigma.PosDef) {σ : Fin n → Finset (Fin n)}
    (hσ : ∀ j, ∀ i ∈ σ j, i < j) (y : Fin n → ℝ) :
    vecchiaNegLogLik Sigma σ y =
      ∑ j : Fin n,
        (Real.log (vecchiaCondVariance Sigma σ j) +
          (y j - dotProduct (vecchiaWeights Sigma σ j) (fun i : σ j ↦ y i.1)) ^ 2 /
            vecchiaCondVariance Sigma σ j) / 2 := by
  rw [vecchiaNegLogLik_def]
  dsimp only
  rw [neg_log_det_vecchiaPrecision_eq_sum hSigma hσ,
    quadForm_vecchiaPrecision_eq_sum hSigma hσ y, ← Finset.sum_add_distrib, Finset.sum_div]

/-- **Log-determinant dominance under Vecchia screening**: for `Sigma.PosDef` and
`∀ j, ∀ i ∈ σ j, i < j`,
$\log \det \Sigma \le -\log \det(\tilde{U} \tilde{U}^\top)$. -/
theorem log_det_le_neg_log_det_vecchiaPrecision {n : ℕ} {Sigma : Matrix (Fin n) (Fin n) ℝ}
    (hSigma : Sigma.PosDef) {σ : Fin n → Finset (Fin n)}
    (hσ : ∀ j, ∀ i ∈ σ j, i < j) :
    Real.log Sigma.det ≤
      -Real.log (vecchiaInvCholesky Sigma σ * (vecchiaInvCholesky Sigma σ)ᵀ).det := by
  rw [log_det_eq_sum_log_condVariance hSigma, neg_log_det_vecchiaPrecision_eq_sum hSigma hσ]
  exact Finset.sum_le_sum fun j _ ↦
    Real.log_le_log (condVariance_pos hSigma j) (condVariance_le_vecchiaCondVariance hSigma (hσ j))

/-- **Kullback--Leibler divergence identity and nonnegativity for the Vecchia approximation**:
for `Sigma.PosDef` and `∀ j, ∀ i ∈ σ j, i < j`,
$$\frac{1}{2}\left(\mathrm{tr}(\tilde{U}^\top \Sigma \tilde{U}) - n -
  \log \det(\tilde{U}^\top \Sigma \tilde{U})\right) =
  \frac{1}{2} \sum_{j=0}^{n-1} \log\!\left(\frac{\tilde{\sigma}_j^2}{\sigma_j^2}\right) \ge 0.$$ -/
theorem vecchia_klDivergence_nonneg {n : ℕ} {Sigma : Matrix (Fin n) (Fin n) ℝ}
    (hSigma : Sigma.PosDef) {σ : Fin n → Finset (Fin n)}
    (hσ : ∀ j, ∀ i ∈ σ j, i < j) :
    let U := vecchiaInvCholesky Sigma σ
    ((Uᵀ * Sigma * U).trace - (n : ℝ) - Real.log (Uᵀ * Sigma * U).det) / 2 =
        (∑ j : Fin n, Real.log (vecchiaCondVariance Sigma σ j / condVariance Sigma j)) / 2 ∧
      0 ≤ ((Uᵀ * Sigma * U).trace - (n : ℝ) - Real.log (Uᵀ * Sigma * U).det) / 2 := by
  intro U
  have htr : (Uᵀ * Sigma * U).trace = (n : ℝ) :=
    trace_vecchiaInvCholesky_transpose_mul_mul hSigma hσ
  have hdet_eq : (Uᵀ * Sigma * U).det = Sigma.det * (U * Uᵀ).det := by
    rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose]
    ring
  have hlog_det : -Real.log (Uᵀ * Sigma * U).det =
      ∑ j : Fin n, Real.log (vecchiaCondVariance Sigma σ j / condVariance Sigma j) := by
    have hUUt_pos : 0 < (U * Uᵀ).det := (posDef_vecchiaPrecision hSigma hσ).det_pos
    rw [hdet_eq, Real.log_mul hSigma.det_pos.ne' hUUt_pos.ne', neg_add,
      log_det_eq_sum_log_condVariance hSigma, neg_log_det_vecchiaPrecision_eq_sum hSigma hσ,
      add_comm, ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Real.log_div (vecchiaCondVariance_pos hSigma (hσ j)).ne'
      (condVariance_pos hSigma j).ne', sub_eq_add_neg, add_comm]
  have hid : ((Uᵀ * Sigma * U).trace - (n : ℝ) - Real.log (Uᵀ * Sigma * U).det) / 2 =
      (∑ j : Fin n, Real.log (vecchiaCondVariance Sigma σ j / condVariance Sigma j)) / 2 := by
    rw [htr, sub_self, zero_sub, hlog_det]
  refine ⟨hid, hid ▸ div_nonneg (Finset.sum_nonneg fun j _ ↦ Real.log_nonneg ?_) zero_le_two⟩
  exact (one_le_div (condVariance_pos hSigma j)).mpr
    (condVariance_le_vecchiaCondVariance hSigma (hσ j))

end GaussianLogLikelihood

/-! ### 4. Small-$\alpha$ Projected Preconditioner Convergence & Schur Complement Gap -/

section SmallAlphaConditioning

open scoped Matrix.Norms.L2Operator

private lemma cfcSqrt_transpose_eq {K : ℕ} (A : Matrix (Fin K) (Fin K) ℝ) :
    (CFC.sqrt A)ᵀ = CFC.sqrt A := by
  rw [← Matrix.conjTranspose_eq_transpose_of_trivial]
  exact (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg A)).isHermitian.eq

private lemma cfcSqrt_inv_mul_self_inv {K : ℕ} {A : Matrix (Fin K) (Fin K) ℝ}
    (hA : A.PosDef) :
    (CFC.sqrt A)⁻¹ * A * (CFC.sqrt A)⁻¹ = 1 := by
  have hS : IsUnit (CFC.sqrt A) := hA.isStrictlyPositive.isUnit_cfcSqrt A
  have hdet : IsUnit (CFC.sqrt A).det := (Matrix.isUnit_iff_isUnit_det _).mp hS
  calc (CFC.sqrt A)⁻¹ * A * (CFC.sqrt A)⁻¹
      = (CFC.sqrt A)⁻¹ * (CFC.sqrt A * CFC.sqrt A) * (CFC.sqrt A)⁻¹ := by
        rw [CFC.sqrt_mul_sqrt_self A hA.posSemidef.nonneg]
    _ = ((CFC.sqrt A)⁻¹ * CFC.sqrt A) * (CFC.sqrt A * (CFC.sqrt A)⁻¹) := by
        simp only [Matrix.mul_assoc]
    _ = 1 := by rw [Matrix.nonsing_inv_mul _ hdet, Matrix.mul_nonsing_inv _ hdet, Matrix.one_mul]

private lemma quadForm_mulVec_eq {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (B : Matrix (Fin m) (Fin m) ℝ) (v : Fin n → ℝ) :
    dotProduct (A *ᵥ v) (B *ᵥ (A *ᵥ v)) = dotProduct v ((Aᵀ * B * A) *ᵥ v) := by
  calc dotProduct (A *ᵥ v) (B *ᵥ (A *ᵥ v))
      = dotProduct (v ᵥ* Aᵀ) (B *ᵥ (A *ᵥ v)) := by rw [Matrix.vecMul_transpose]
    _ = dotProduct v (Aᵀ *ᵥ (B *ᵥ (A *ᵥ v))) := (Matrix.dotProduct_mulVec v Aᵀ _).symm
    _ = dotProduct v ((Aᵀ * B * A) *ᵥ v) := by simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc]

private lemma abs_dotProduct_mulVec_le_l2_opNorm {K : ℕ}
    (E : Matrix (Fin K) (Fin K) ℝ) (v : Fin K → ℝ) :
    |dotProduct v (E *ᵥ v)| ≤ ‖E‖ * dotProduct v v := by
  let x : EuclideanSpace ℝ (Fin K) := WithLp.toLp 2 v
  have hx_dot : dotProduct v v = ‖x‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    simp [x, dotProduct, Real.norm_eq_abs, sq]
  have hinner : dotProduct v (E *ᵥ v) = ⟪x, Matrix.toEuclideanLin E x⟫_ℝ := by
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    simp [x, dotProduct_comm]
  rw [hinner, hx_dot]
  calc |⟪x, Matrix.toEuclideanLin E x⟫_ℝ|
      = ‖⟪x, Matrix.toEuclideanLin E x⟫_ℝ‖ := (Real.norm_eq_abs _).symm
    _ ≤ ‖x‖ * ‖Matrix.toEuclideanLin E x‖ := norm_inner_le_norm x _
    _ ≤ ‖x‖ * (‖E‖ * ‖x‖) :=
        mul_le_mul_of_nonneg_left (E.l2_opNorm_mulVec x) (norm_nonneg x)
    _ = ‖E‖ * ‖x‖ ^ 2 := by ring

/-- **Small-$\alpha$ projected Matérn-1 inverse condition-number bound (`main.tex:880-890`)**:
there exists a universal constant `C > 0` such that for `1 ≤ deg`, distinct nodes `x`,
`Q_perp` with `Q_perpᵀ * polyEvalMatrix d deg x = 0` and `Q_perpᵀ * Q_perp = 1`, pairwise diameter
bound `‖x i - x j‖ ≤ R`, and `0 < α` with `α * R ≤ 1`, letting
`δ = 2 * C * n * α ^ 2 * R ^ 4 * (1 + |log(α * R)|) / λ_min(M_perp)`, whenever `δ < 1`:
1. `(Q_perpᵀ * maternOneMatrix α x * Q_perp)⁻¹` is strictly positive definite, and
2. `pcgCondNumber M_perp (Q_perpᵀ * maternOneMatrix α x * Q_perp)⁻¹ ≤ (1 + δ) / (1 - δ)`. -/
theorem pcgCondNumber_projected_maternOne_exact_le :
    ∃ C > 0, ∀ {n K d deg : ℕ} [NeZero K] {α R : ℝ} (hdeg : 1 ≤ deg), 0 < α → α * R ≤ 1 →
      ∀ (x : Fin n → EuclideanSpace ℝ (Fin d)) (hx : Function.Injective x)
        (Q_perp : Matrix (Fin n) (Fin K) ℝ)
        (hperp : Q_perpᵀ * RadialBasis.polyEvalMatrix d deg x = 0)
        (hQp : Q_perpᵀ * Q_perp = 1),
        (∀ i j, ‖x i - x j‖ ≤ R) →
        let M_perp := Q_perpᵀ * RadialBasis.phsKernelMatrix 2 x * Q_perp
        have hM_perp : M_perp.PosDef := posDef_projectedTpsMatrix hdeg hx
          (Matrix.hasFullRowRank_iff_surjective_mulVec.mpr fun y ↦
            ⟨Q_perp *ᵥ y, by rw [Matrix.mulVec_mulVec, hQp, Matrix.one_mulVec]⟩) hperp
        let δ := 2 * C * (n : ℝ) * α ^ 2 * R ^ 4 * (1 + |Real.log (α * R)|) /
          hM_perp.isHermitian.isSymm.minEigenvalue
        δ < 1 →
          let P_schur := (Q_perpᵀ * maternOneMatrix α x * Q_perp)⁻¹
          P_schur.PosDef ∧ pcgCondNumber M_perp P_schur ≤ (1 + δ) / (1 - δ) := by
  obtain ⟨C, hC_pos, hProj⟩ := l2_opNorm_projected_maternOne_sub_le
  refine ⟨C, hC_pos, fun {n K d deg} _ {α R} hdeg hα hαR x hx Q_perp hperp hQp hR ↦ ?_⟩
  dsimp only
  have hQp_rank : Q_perpᵀ.HasFullRowRank :=
    Matrix.hasFullRowRank_iff_surjective_mulVec.mpr fun y ↦
      ⟨Q_perp *ᵥ y, by rw [Matrix.mulVec_mulVec, hQp, Matrix.one_mulVec]⟩
  let M_perp := Q_perpᵀ * RadialBasis.phsKernelMatrix 2 x * Q_perp
  have hM_perp : M_perp.PosDef := posDef_projectedTpsMatrix hdeg hx hQp_rank hperp
  let lam₀ := hM_perp.isHermitian.isSymm.minEigenvalue
  have hlam₀_pos : 0 < lam₀ := hM_perp.isSymm_minEigenvalue_pos
  let δ := 2 * C * (n : ℝ) * α ^ 2 * R ^ 4 * (1 + |Real.log (α * R)|) / lam₀
  intro hδ_lt
  have hδ_nonneg : 0 ≤ δ := by positivity
  let K_perp := Q_perpᵀ * maternOneMatrix α x * Q_perp
  let B := (2 / α ^ 2) • K_perp
  let E := B - M_perp
  have hE_eq : E = (2 / α ^ 2) • (K_perp - (α ^ 2 / 2) • M_perp) := by
    simp only [E, B, smul_sub, smul_smul]
    rw [show (2 / α ^ 2) * (α ^ 2 / 2) = (1 : ℝ) by field_simp [hα.ne'], one_smul]
  have hE_norm : ‖E‖ ≤ δ * lam₀ := by
    rw [hE_eq, norm_smul, Real.norm_of_nonneg (by positivity : 0 ≤ 2 / α ^ 2)]
    have hp := hProj hdeg hα hαR x Q_perp hperp hQp hR
    calc (2 / α ^ 2) * ‖K_perp - (α ^ 2 / 2) • M_perp‖
        ≤ (2 / α ^ 2) * (C * (n : ℝ) * (α * R) ^ 4 * (1 + |Real.log (α * R)|)) :=
          mul_le_mul_of_nonneg_left hp (by positivity)
      _ = 2 * C * (n : ℝ) * α ^ 2 * R ^ 4 * (1 + |Real.log (α * R)|) := by
          field_simp [hα.ne']
      _ = δ * lam₀ := (div_mul_cancel₀ _ hlam₀_pos.ne').symm
  let S := CFC.sqrt M_perp
  have hS_symm : Sᵀ = S := cfcSqrt_transpose_eq M_perp
  have hS_unit : IsUnit S := hM_perp.isStrictlyPositive.isUnit_cfcSqrt M_perp
  have hSinv_symm : (S⁻¹)ᵀ = S⁻¹ := by rw [Matrix.transpose_nonsing_inv, hS_symm]
  let H := S⁻¹ * B * S⁻¹
  have hB_symm : B.IsSymm := by
    have hK_symm : K_perp.IsSymm := by
      have hM1 := (posDef_maternOneMatrix hα hx).isHermitian.isSymm
      rw [Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
        hM1.eq, ← Matrix.mul_assoc]
    exact hK_symm.smul (2 / α ^ 2)
  have hH_symm : H.IsSymm := by
    rw [Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_mul, hSinv_symm, hB_symm.eq,
      ← Matrix.mul_assoc]
  have hray : ∀ w : Fin K → ℝ,
      (1 - δ) * dotProduct w w ≤ dotProduct w (H *ᵥ w) ∧
        dotProduct w (H *ᵥ w) ≤ (1 + δ) * dotProduct w w := by
    intro w
    let v := S⁻¹ *ᵥ w
    have hww : dotProduct w w = dotProduct v (M_perp *ᵥ v) := by
      calc dotProduct w w
          = dotProduct w ((S⁻¹ * M_perp * S⁻¹) *ᵥ w) := by
            rw [cfcSqrt_inv_mul_self_inv hM_perp, Matrix.one_mulVec]
        _ = dotProduct w ((S⁻¹ᵀ * M_perp * S⁻¹) *ᵥ w) := by rw [hSinv_symm]
        _ = dotProduct v (M_perp *ᵥ v) := (quadForm_mulVec_eq S⁻¹ M_perp w).symm
    have hwHw : dotProduct w (H *ᵥ w) = dotProduct v (M_perp *ᵥ v) + dotProduct v (E *ᵥ v) := by
      have hquad : dotProduct w (H *ᵥ w) = dotProduct v (B *ᵥ v) := by
        calc dotProduct w (H *ᵥ w)
            = dotProduct w ((S⁻¹ᵀ * B * S⁻¹) *ᵥ w) := by rw [hSinv_symm]
          _ = dotProduct v (B *ᵥ v) := (quadForm_mulVec_eq S⁻¹ B w).symm
      have hBME : B = M_perp + E := by
        dsimp only [E]
        abel
      rw [hquad, hBME, Matrix.add_mulVec, dotProduct_add]
    have hE_bound : |dotProduct v (E *ᵥ v)| ≤ δ * dotProduct v (M_perp *ᵥ v) := by
      have hmin := hM_perp.isHermitian.isSymm.minEigenvalue_mul_dotProduct_le v
      have hvv_nonneg : 0 ≤ dotProduct v v := Finset.sum_nonneg fun i _ ↦ mul_self_nonneg (v i)
      calc |dotProduct v (E *ᵥ v)|
          ≤ ‖E‖ * dotProduct v v := abs_dotProduct_mulVec_le_l2_opNorm E v
        _ ≤ (δ * lam₀) * dotProduct v v := mul_le_mul_of_nonneg_right hE_norm hvv_nonneg
        _ = δ * (lam₀ * dotProduct v v) := by ring
        _ ≤ δ * dotProduct v (M_perp *ᵥ v) := mul_le_mul_of_nonneg_left hmin hδ_nonneg
    obtain ⟨hEl, hEr⟩ := abs_le.mp hE_bound
    rw [hww, hwHw]
    exact ⟨by linarith, by linarith⟩
  have h1δ_pos : 0 < 1 - δ := sub_pos.mpr hδ_lt
  have hH_pd : H.PosDef := Matrix.PosDef.of_dotProduct_mulVec_pos hH_symm fun w hw ↦ by
    have hww : 0 < dotProduct w w := by
      obtain ⟨k, hk⟩ := Function.ne_iff.mp hw
      exact Finset.sum_pos' (fun i _ ↦ mul_self_nonneg _)
        ⟨k, Finset.mem_univ k, mul_self_pos.mpr hk⟩
    exact (mul_pos h1δ_pos hww).trans_le (hray w).1
  have hB_eq : B = Sᵀ * H * S := by
    have hdet := (Matrix.isUnit_iff_isUnit_det _).mp hS_unit
    rw [hS_symm]
    calc B = (S * S⁻¹) * B * (S⁻¹ * S) := by
          rw [Matrix.mul_nonsing_inv _ hdet, Matrix.nonsing_inv_mul _ hdet,
            Matrix.one_mul, Matrix.mul_one]
      _ = S * (S⁻¹ * B * S⁻¹) * S := by simp only [Matrix.mul_assoc]
  have hB_pd : B.PosDef :=
    hB_eq ▸ hH_pd.conjTranspose_mul_mul_same
      ((Matrix.mulVec_injective_iff_isUnit (A := S)).mpr hS_unit)
  have hK_pd : K_perp.PosDef := by
    rw [show K_perp = (α ^ 2 / 2) • B from by
      simp only [B, smul_smul]
      rw [show (α ^ 2 / 2) * (2 / α ^ 2) = 1 by field_simp [hα.ne'], one_smul]]
    exact hB_pd.smul (by positivity)
  have hP_pd : K_perp⁻¹.PosDef := hK_pd.inv
  refine ⟨hP_pd, ?_⟩
  have hspec_H : hH_pd.spectralCond ≤ (1 + δ) / (1 - δ) :=
    hH_pd.spectralCond_le_of_rayleigh_bounds h1δ_pos (fun w ↦ (hray w).1) (fun w ↦ (hray w).2)
  have hP_symm_eq : (α ^ 2 / 2) • symmPrecondOp K_perp⁻¹ M_perp = H⁻¹ := by
    have hS_det := (Matrix.isUnit_iff_isUnit_det _).mp hS_unit
    have hB_det := (Matrix.isUnit_iff_isUnit_det _).mp hB_pd.isUnit
    have hK_inv : K_perp⁻¹ = (α ^ 2 / 2)⁻¹ • B⁻¹ := by
      rw [show K_perp = (α ^ 2 / 2) • B from by
        simp only [B, smul_smul]
        rw [show (α ^ 2 / 2) * (2 / α ^ 2) = 1 by field_simp [hα.ne'], one_smul]]
      refine Matrix.inv_eq_left_inv ?_
      rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul,
        inv_mul_cancel₀ (by positivity : α ^ 2 / 2 ≠ 0), one_smul,
        Matrix.nonsing_inv_mul _ hB_det]
    rw [symmPrecondOp_def]
    change (α ^ 2 / 2) • (S * K_perp⁻¹ * S) = H⁻¹
    rw [hK_inv, Matrix.mul_smul, Matrix.smul_mul, smul_smul,
      mul_inv_cancel₀ (by positivity : α ^ 2 / 2 ≠ 0), one_smul]
    dsimp only [H]
    rw [Matrix.mul_inv_rev, Matrix.mul_inv_rev, Matrix.nonsing_inv_nonsing_inv _ hS_det,
      Matrix.mul_assoc]
  have hpcg_eq : pcgCondNumber M_perp K_perp⁻¹ = hH_pd.spectralCond := by
    rw [pcgCondNumber_comm, pcgCondNumber_eq_l2CondNumber hP_pd hM_perp,
      ← Matrix.l2CondNumber_smul_of_ne_zero _ (by positivity : (α ^ 2 / 2) ≠ 0),
      hP_symm_eq, Matrix.l2CondNumber_inv, ← PosDef.spectralCond_eq_l2CondNumber hH_pd]
  exact hpcg_eq ▸ hspec_H

/-- **Asymptotic convergence of the Schur-complement-exact projected Matérn-1 inverse as
`α → 0⁺` (`main.tex:883-886`)**: for `1 ≤ deg`, distinct nodes `x`, `0 < K`, and `Q_perp` with
`Q_perpᵀ * polyEvalMatrix d deg x = 0` and `Q_perpᵀ * Q_perp = 1`,
`pcgCondNumber M_perp (Q_perpᵀ * maternOneMatrix α x * Q_perp)⁻¹ → 1` as `α → 0⁺`. -/
theorem tendsto_pcgCondNumber_projected_maternOne_exact {n K d deg : ℕ} [NeZero K]
    (hdeg : 1 ≤ deg) {x : Fin n → EuclideanSpace ℝ (Fin d)} (hx : Function.Injective x)
    {Q_perp : Matrix (Fin n) (Fin K) ℝ}
    (hperp : Q_perpᵀ * RadialBasis.polyEvalMatrix d deg x = 0)
    (hQp : Q_perpᵀ * Q_perp = 1) :
    Tendsto
      (fun α : ℝ ↦ pcgCondNumber
        (Q_perpᵀ * RadialBasis.phsKernelMatrix 2 x * Q_perp)
        (Q_perpᵀ * maternOneMatrix α x * Q_perp)⁻¹)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 1) := by
  obtain ⟨C, hC_pos, hbound⟩ := pcgCondNumber_projected_maternOne_exact_le
  have hQp_rank : Q_perpᵀ.HasFullRowRank :=
    Matrix.hasFullRowRank_iff_surjective_mulVec.mpr fun y ↦
      ⟨Q_perp *ᵥ y, by rw [Matrix.mulVec_mulVec, hQp, Matrix.one_mulVec]⟩
  let M_perp := Q_perpᵀ * RadialBasis.phsKernelMatrix 2 x * Q_perp
  have hM_perp : M_perp.PosDef := posDef_projectedTpsMatrix hdeg hx hQp_rank hperp
  let lam₀ := hM_perp.isHermitian.isSymm.minEigenvalue
  have hlam₀_pos : 0 < lam₀ := hM_perp.isSymm_minEigenvalue_pos
  have hn_pos : 0 < n := Nat.pos_of_ne_zero fun hn ↦ by
    subst hn
    obtain ⟨v, hv⟩ := (Matrix.hasFullRowRank_iff_surjective_mulVec.mp hQp_rank) (fun _ ↦ 1)
    have h0 := congrFun hv 0; simp at h0
  let huniv : (Finset.univ : Finset (Fin n × Fin n)).Nonempty :=
    ⟨(⟨0, hn_pos⟩, ⟨0, hn_pos⟩), Finset.mem_univ _⟩
  let S_dist : ℝ := Finset.univ.sup' huniv (fun p : Fin n × Fin n ↦ ‖x p.1 - x p.2‖)
  let R : ℝ := 1 + S_dist
  have hS_nonneg : 0 ≤ S_dist :=
    (norm_nonneg _).trans (Finset.le_sup' (fun p : Fin n × Fin n ↦ ‖x p.1 - x p.2‖)
      (Finset.mem_univ (⟨0, hn_pos⟩, ⟨0, hn_pos⟩)))
  have hR_pos : 0 < R := lt_add_of_pos_of_le zero_lt_one hS_nonneg
  have hR : ∀ i j, ‖x i - x j‖ ≤ R := fun i j ↦
    le_add_of_nonneg_of_le zero_le_one
      (Finset.le_sup' (fun p : Fin n × Fin n ↦ ‖x p.1 - x p.2‖) (Finset.mem_univ (i, j)))
  let δ : ℝ → ℝ := fun α ↦ 2 * C * (n : ℝ) * α ^ 2 * R ^ 4 * (1 + |Real.log (α * R)|) / lam₀
  have hmul_tendsto : Tendsto (fun α : ℝ ↦ α * R) (nhdsWithin 0 (Set.Ioi 0))
      (nhdsWithin 0 (Set.Ioi 0)) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, ?_⟩
    · have h0 : Tendsto (fun α : ℝ ↦ α * R) (nhdsWithin 0 (Set.Ioi 0)) (nhds (0 * R)) :=
        (tendsto_nhdsWithin_of_tendsto_nhds (continuous_id.continuousAt (x := (0 : ℝ)))).mul_const R
      rwa [zero_mul] at h0
    · filter_upwards [self_mem_nhdsWithin] with α (hα : 0 < α)
      exact mul_pos hα hR_pos
  have hδ_tendsto : Tendsto δ (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
    have hlog_tendsto : Tendsto (fun y : ℝ ↦ y ^ 2 * (1 + |Real.log y|))
        (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
      have h1 : Tendsto (fun y : ℝ ↦ y ^ 2) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
        have h1' : Tendsto (fun y : ℝ ↦ y ^ 2) (nhdsWithin 0 (Set.Ioi 0)) (nhds ((0 : ℝ) ^ 2)) :=
          tendsto_nhdsWithin_of_tendsto_nhds ((continuous_pow 2).continuousAt (x := (0 : ℝ)))
        rwa [zero_pow (by decide : 2 ≠ 0)] at h1'
      have h2 : Tendsto (fun y : ℝ ↦ y ^ 2 * |Real.log y|) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
        have hmul_log : Tendsto (fun y : ℝ ↦ y * (y * |Real.log y|))
            (nhdsWithin 0 (Set.Ioi 0)) (nhds (0 * 0)) := by
          refine (tendsto_nhdsWithin_of_tendsto_nhds
            (continuous_id.continuousAt (x := (0 : ℝ)))).mul ?_
          have hnorm : Tendsto (fun y : ℝ ↦ ‖y * Real.log y‖)
              (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
            simpa using (tendsto_nhdsWithin_of_tendsto_nhds
              (Real.continuous_mul_log.continuousAt (x := (0 : ℝ)))).norm
          refine hnorm.congr' ?_
          filter_upwards [self_mem_nhdsWithin] with y (hy : 0 < y)
          rw [Real.norm_eq_abs, abs_mul, abs_of_pos hy]
        rw [zero_mul] at hmul_log
        exact hmul_log.congr (fun y ↦ by ring)
      have h12 := h1.add h2
      rw [add_zero] at h12
      exact h12.congr (fun y ↦ by ring)
    have hcomp := hlog_tendsto.comp hmul_tendsto
    have hδ_eq : δ = fun α ↦ (2 * C * (n : ℝ) * R ^ 2 / lam₀) *
        ((α * R) ^ 2 * (1 + |Real.log (α * R)|)) := by
      ext α
      dsimp only [δ]
      field_simp [hR_pos.ne']
    rw [hδ_eq]
    have hmulc := hcomp.const_mul (2 * C * (n : ℝ) * R ^ 2 / lam₀)
    rwa [mul_zero] at hmulc
  have hratio_tendsto : Tendsto (fun α : ℝ ↦ (1 + δ α) / (1 - δ α))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 1) := by
    have hnum : Tendsto (fun α : ℝ ↦ 1 + δ α) (nhdsWithin 0 (Set.Ioi 0)) (nhds (1 + 0)) :=
      tendsto_const_nhds.add hδ_tendsto
    have hden : Tendsto (fun α : ℝ ↦ 1 - δ α) (nhdsWithin 0 (Set.Ioi 0)) (nhds (1 - 0)) :=
      tendsto_const_nhds.sub hδ_tendsto
    have hdiv := hnum.div hden (by norm_num)
    rwa [add_zero, sub_zero, div_one] at hdiv
  have hev_αR : ∀ᶠ α in nhdsWithin 0 (Set.Ioi 0), α * R ≤ 1 :=
    (tendsto_nhdsWithin_iff.mp hmul_tendsto).1.eventually_le_const (by norm_num : (0 : ℝ) < 1)
  have hev_δ : ∀ᶠ α in nhdsWithin 0 (Set.Ioi 0), δ α < 1 :=
    hδ_tendsto.eventually_lt_const (by norm_num : (0 : ℝ) < 1)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hratio_tendsto ?_ ?_
  · filter_upwards [self_mem_nhdsWithin, hev_αR, hev_δ] with α (hα : 0 < α) hαR hδ1
    exact one_le_pcgCondNumber hM_perp (hbound hdeg hα hαR x hx Q_perp hperp hQp hR hδ1).1
  · filter_upwards [self_mem_nhdsWithin, hev_αR, hev_δ] with α (hα : 0 < α) hαR hδ1
    exact (hbound hdeg hα hαR x hx Q_perp hperp hQp hR hδ1).2

/-- **Non-commutativity of inversion and subspace projection (`main.tex:675`)**:
`(Q_perpᵀ * M * Q_perp)⁻¹ ≠ Q_perpᵀ * M⁻¹ * Q_perp` in general, even when `M` is symmetric
positive definite and `Q_perpᵀ * Q_perp = 1`. -/
theorem projected_inv_ne_inv_projected :
    ∃ (M : Matrix (Fin 2) (Fin 2) ℝ) (Q_perp : Matrix (Fin 2) (Fin 1) ℝ),
      M.PosDef ∧ Q_perpᵀ * Q_perp = 1 ∧ (Q_perpᵀ * M * Q_perp)⁻¹ ≠ Q_perpᵀ * M⁻¹ * Q_perp := by
  let M : Matrix (Fin 2) (Fin 2) ℝ := !![2, 1; 1, 2]
  let Q_perp : Matrix (Fin 2) (Fin 1) ℝ := !![1; 0]
  have hM_pd : M.PosDef := by
    rw [Matrix.posDef_iff_dotProduct_mulVec]
    refine ⟨by ext i j; fin_cases i <;> fin_cases j <;> simp [M], fun v hv ↦ ?_⟩
    have hquad : star v ⬝ᵥ (M *ᵥ v) = (v 0 + v 1) ^ 2 + (v 0) ^ 2 + (v 1) ^ 2 := by
      simp [dotProduct, Matrix.mulVec, Fin.sum_univ_two, M]; ring
    rw [hquad]
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hv
    fin_cases i
    · have hp : 0 < (v 0) ^ 2 := sq_pos_of_ne_zero hi
      linarith [sq_nonneg (v 0 + v 1), sq_nonneg (v 1)]
    · have hp : 0 < (v 1) ^ 2 := sq_pos_of_ne_zero hi
      linarith [sq_nonneg (v 0 + v 1), sq_nonneg (v 0)]
  have hQp : Q_perpᵀ * Q_perp = 1 := by
    ext i j; fin_cases i; fin_cases j
    simp [Matrix.mul_apply, Q_perp]
  refine ⟨M, Q_perp, hM_pd, hQp, fun heq ↦ ?_⟩
  have hMinv : M⁻¹ = !![(2 / 3 : ℝ), -1 / 3; -1 / 3, 2 / 3] := by
    refine Matrix.inv_eq_left_inv ?_
    ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, M] <;> norm_num
  have hL : (Q_perpᵀ * M * Q_perp)⁻¹ 0 0 = 1 / 2 := by
    have hsub : Q_perpᵀ * M * Q_perp = !![(2 : ℝ)] := by
      ext i j; fin_cases i; fin_cases j
      simp [Matrix.mul_apply, M, Q_perp]
    rw [hsub]
    have hinv1 : (!![(2 : ℝ)] : Matrix (Fin 1) (Fin 1) ℝ)⁻¹ = !![(1 / 2 : ℝ)] := by
      refine Matrix.inv_eq_left_inv ?_
      ext i j
      have hi : i = 0 := Fin.eq_zero i
      have hj : j = 0 := Fin.eq_zero j
      subst hi; subst hj
      norm_num
    simp [hinv1]
  have hR : (Q_perpᵀ * M⁻¹ * Q_perp) 0 0 = 2 / 3 := by
    rw [hMinv]
    simp [Matrix.mul_apply, Q_perp]
  have h00 := congrFun (congrFun heq 0) 0
  linarith

end SmallAlphaConditioning

end Papers.arxiv_2608_11462
