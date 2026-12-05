module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shaohua Yue, Siyu Miao, Shuhao Zeng,
   Fenghan Lin, Boya Di, "Achievable Degrees of Freedom Analysis and Optimization in Massive
   MIMO via Characteristic Mode Analysis", arXiv:2601.10576 (v1),
   https://arxiv.org/abs/2601.10576. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2601_10576.SystemModel
public import Mathlib.Data.Matrix.Block

import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Conventional MIMO Specialization of CMA-Modeled MIMO

This module formalizes Section III-C ("Relationship between CMA-Aware MIMO and Conventional MIMO",
Lemmas 2 & 3 and Proposition 3, Eqs. (27)–(32)) of `arXiv:2601.10576v1` under standard Lean
axioms.

## Main declarations

- `elementColVec`, `convTxBlockMatrix`: block-diagonal transmit array operator
  `blkdiag(j_hat, ..., j_hat)` for an `L_T`-element identical-element conventional array without
  mutual coupling (Eq. (28)).
- `lemma2_convTxMapping`, `lemma2_convTxMapping_of_cmaElements`, `lemma2_convTxMapping_linear`:
  **Lemma 2**, characterizing `U_T` in product-indexed, element-wise CMA,
  and linear-indexed forms.
- `convRxElementMatrix`, `convRxBlockMatrix`, `convMeshEquiv`: block-diagonal receive element
  operator, its Moore–Penrose pseudoinverse `U_R = blkdiag(e_hat, ..., e_hat)†` (Eq. (29)), and
  the element-to-global mesh index equivalence `Fin (3 * N_e) × Fin L ≃ Fin (3 * (N_e * L))`.
- `lemma3_convRxMapping`, `lemma3_convRxMapping_of_cmaElements`,
  `lemma3_convRxMapping_mulVec_of_modalField`, `lemma3_convRxBlockMatrix_mulVec_of_ne_zero`,
  `lemma3_multiMode_matrix_counterexample`: **Lemma 3**, proving the exact
  CMA matrix conversion in the single-mode element regime (`n_{e,R} = 1`), exact port-signal
  agreement on port-consistent modal fields for arbitrary `n_{e,R}`, explicit matched-filter action
  for `e_hat ≠ 0`, and a `2`-mode counterexample showing that the unconditioned multi-mode matrix
  identity fails when `n_{e,R} ≥ 2`.
- `convPointSourceTxMapping`, `convPointSourceRxMapping`, `prop3_convPointSource_specialization`,
  `eq31_pointSource_pinv_counterexample`, `prop3_convMIMO_signalModel`,
  `prop3_convMIMO_signalModel_of_blockMatrices`, `prop3_cmaSignalModel_pointSource`,
  `prop3_convMIMO_rank_eq`: **Proposition 3** (`\label{equ::MIMOsm}`, Eqs. (30)–(32)),
  specializing to point-source element gains, connecting `convTxBlockMatrix`, `convRxBlockMatrix`,
  and `cmaSignalModel` end-to-end to the conventional MIMO signal model, refuting the uninverted
  scalar pseudoinverse reduction in Eq. (31), and proving rank preservation.

## Source correspondence

- Section III-C (Eqs. (27)–(28)):
  `elementColVec`, `convTxBlockMatrix`, `convTxBlockMatrix_mulVec`, `lemma2_convTxMapping`,
  `lemma2_convTxMapping_of_cmaElements`, `lemma2_convTxMapping_linear`.
- Section III-C (Eq. (29)):
  `convRxElementMatrix`, `convRxBlockMatrix`, `convMeshEquiv`, `lemma3_convRxMapping`,
  `lemma3_convRxMapping_of_cmaElements`, `lemma3_convRxMapping_mulVec_of_modalField`,
  `lemma3_convRxBlockMatrix_mulVec_of_ne_zero`, `lemma3_multiMode_matrix_counterexample`.
- Section III-C (Eqs. (30)–(32)): `convPointSourceTxMapping`, `convPointSourceRxMapping`,
  `prop3_convPointSource_specialization`, `eq31_pointSource_pinv_counterexample`,
  `prop3_convMIMO_signalModel`, `prop3_convMIMO_signalModel_of_blockMatrices`,
  `prop3_cmaSignalModel_pointSource`, `prop3_convMIMO_rank_eq`.

## Formalization Notes

- In Lemma 3 (`\label{lem::rxu}`, Eq. (29)), converting `U_R = V_R† diag(m_R)⁻¹ Ē_R†` to
  `blkdiag(e_hat, ..., e_hat)†` with `e_hat = E_{e,R} diag(m_{e,R}) v_{e,R}` holds as a matrix
  identity in the single-mode element regime (`n_{e,R} = 1`, `v_{e,R} ≠ 0`,
  `lemma3_convRxMapping_of_cmaElements`) and as a port-signal identity on modal electric fields
  `e_R = Ē_R diag(m_R) V_R s_R + e_res` with `Ē_Rᴴ e_res = 0`
  (`lemma3_convRxMapping_mulVec_of_modalField`), whereas the unconditioned matrix identity fails
  for `n_{e,R} ≥ 2` because the Moore–Penrose reverse-order law does not hold on rectangular mode
  factors (`lemma3_multiMode_matrix_counterexample`).
- In Eqs. (31)–(32), reducing the unit-port receive
  element electric field `e_hat` in `U_R = blkdiag(e_hat, ..., e_hat)†` directly to a nonzero
  complex scalar `ρ_R` yields `(ρ_R I_{L_R})† = ρ_R⁻¹ I_{L_R}` rather than `ρ_R I_{L_R}`
  (`prop3_convPointSource_specialization`, `eq31_pointSource_pinv_counterexample`), giving
  `s_R = ρ_T ρ_R⁻¹ G̃ s_T + n` (`prop3_convMIMO_signalModel_of_blockMatrices`,
  `prop3_cmaSignalModel_pointSource`); Eqs. (31)–(32) hold as written when `ρ_R` denotes the
  inverse scalar `e_hat⁻¹` (the receive field-to-port conversion gain).
-/

public section

namespace Papers.arxiv_2601_10576

open Matrix
open scoped ComplexOrder

/-! ### Transmit block-diagonal operator and Lemma 2 -/

/-- Single-element column matrix `v ∈ ℂ^{M_e × 1}` representing the normalized surface current
or electric field of one antenna element in a conventional discrete MIMO array (Eqs. (28)–(29)). -/
def elementColVec {M_e : ℕ} (v : Fin M_e → ℂ) : Matrix (Fin M_e) (Fin 1) ℂ :=
  Matrix.of fun k _ ↦ v k

/-- Definitional unfolding of `elementColVec`. -/
theorem elementColVec_def {M_e : ℕ} (v : Fin M_e → ℂ) :
    elementColVec v = Matrix.of fun k _ ↦ v k := by
  rfl

/-- Entrywise evaluation of `elementColVec`. -/
@[simp, grind =]
theorem elementColVec_apply {M_e : ℕ} (v : Fin M_e → ℂ) (k : Fin M_e) (j : Fin 1) :
    elementColVec v k j = v k := by
  rfl

/-- Block-diagonal conventional MIMO transmit array operator
`U_T = blkdiag(j_hat, ..., j_hat) ∈ ℂ^{(M_e × L_T) × L_T}` for an `L_T`-element array of
identical uncoupled elements with normalized element current `j_hat` (Eq. (28)). -/
def convTxBlockMatrix {M_e L_T : ℕ} (j_hat : Fin M_e → ℂ) :
    Matrix (Fin M_e × Fin L_T) (Fin L_T) ℂ :=
  (Matrix.blockDiagonal (fun _ : Fin L_T ↦ elementColVec j_hat)).submatrix id (fun l ↦ (0, l))

/-- Definitional unfolding of `convTxBlockMatrix`. -/
theorem convTxBlockMatrix_def {M_e L_T : ℕ} (j_hat : Fin M_e → ℂ) :
    convTxBlockMatrix j_hat =
      (Matrix.blockDiagonal (fun _ : Fin L_T ↦ elementColVec j_hat)).submatrix id
        (fun l ↦ (0, l)) := by
  rfl

/-- Entrywise evaluation of `convTxBlockMatrix`: entry `((k, l), l')` equals `j_hat k` when
`l = l'` and `0` otherwise. -/
@[simp, grind =]
theorem convTxBlockMatrix_apply {M_e L_T : ℕ} (j_hat : Fin M_e → ℂ)
    (k : Fin M_e) (l l' : Fin L_T) :
    convTxBlockMatrix j_hat (k, l) l' = if l = l' then j_hat k else 0 := by
  simp [convTxBlockMatrix, Matrix.blockDiagonal_apply]

/-- Action of `convTxBlockMatrix j_hat` on a transmit port signal vector `s_T`: element `l`
carries surface current `s_T l • j_hat` (Eq. (30)). -/
theorem convTxBlockMatrix_mulVec {M_e L_T : ℕ} (j_hat : Fin M_e → ℂ)
    (s_T : Fin L_T → ℂ) (k : Fin M_e) (l : Fin L_T) :
    (convTxBlockMatrix j_hat *ᵥ s_T) (k, l) = s_T l * j_hat k := by
  simp [Matrix.mulVec, dotProduct, mul_comm]

/-- **Lemma 2** (`\label{lem::txu}`, Eq. (28)): if a transmit mapping
`U_T : Matrix (Fin M_e × Fin L_T) (Fin L_T) ℂ` models an `L_T`-element identical-element
conventional array without mutual coupling—each port `l` independently excites element `l` with
normalized surface current `j_hat` (`(U_T *ᵥ s_T) (k, l) = s_T l * j_hat k`, Eq. (30))—then
`U_T = convTxBlockMatrix j_hat`. -/
theorem lemma2_convTxMapping {M_e L_T : ℕ}
    (U_T : Matrix (Fin M_e × Fin L_T) (Fin L_T) ℂ)
    (j_hat : Fin M_e → ℂ)
    (hU : ∀ (s_T : Fin L_T → ℂ) (k : Fin M_e) (l : Fin L_T),
      (U_T *ᵥ s_T) (k, l) = s_T l * j_hat k) :
    U_T = convTxBlockMatrix j_hat := by
  ext ⟨k, l⟩ l'
  have h := hU (Pi.single l' 1) k l
  simp only [Matrix.mulVec, dotProduct, Pi.single_apply, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, ite_mul, one_mul, zero_mul] at h
  rw [h, convTxBlockMatrix_apply]

/-- Element-wise CMA derivation of **Lemma 2** (`\label{lem::txu}`, Eqs. (28)–(30)): when each
uncoupled element `l` has single-port CMA decomposition
`j_{e,T,l} = (J_{T,l} * diagonal (m_{T,l}) * v_{T,l}) * s_{T,l}` and all elements share the same
unit-input normalized surface current `j_hat`, the assembled transmit operator `U_T` equals
`convTxBlockMatrix j_hat`. -/
theorem lemma2_convTxMapping_of_cmaElements {M_e n_e L_T : ℕ}
    (U_T : Matrix (Fin M_e × Fin L_T) (Fin L_T) ℂ)
    (J_elem : Fin L_T → Matrix (Fin M_e) (Fin n_e) ℂ)
    (lam_elem : Fin L_T → Fin n_e → ℝ)
    (v_elem : Fin L_T → Fin n_e → ℂ)
    (j_hat : Fin M_e → ℂ)
    (hcma : ∀ (s_T : Fin L_T → ℂ) (l : Fin L_T),
      (fun k ↦ (U_T *ᵥ s_T) (k, l)) =
        s_T l • ((J_elem l * Matrix.diagonal (modalSignificanceVec (lam_elem l))) *ᵥ v_elem l))
    (hident : ∀ l : Fin L_T,
      (J_elem l * Matrix.diagonal (modalSignificanceVec (lam_elem l))) *ᵥ v_elem l = j_hat) :
    U_T = convTxBlockMatrix j_hat := by
  refine lemma2_convTxMapping U_T j_hat fun s_T k l ↦ ?_
  have hl := congrFun (hcma s_T l) k
  rw [hl, hident l, Pi.smul_apply, smul_eq_mul]

/-- Linear-indexed form of **Lemma 2** (`\label{lem::txu}`, Eqs. (27)–(28)) on
`Fin (L_T * M_e)` via `finProdFinEquiv`, stacking the `L_T` antenna elements vertically as
`[j_{e,T,1}; ...; j_{e,T,L_T}]`. -/
theorem lemma2_convTxMapping_linear {M_e L_T : ℕ}
    (U_T : Matrix (Fin (L_T * M_e)) (Fin L_T) ℂ)
    (j_hat : Fin M_e → ℂ)
    (hU : ∀ (s_T : Fin L_T → ℂ) (k : Fin M_e) (l : Fin L_T),
      (U_T *ᵥ s_T) (finProdFinEquiv (l, k)) = s_T l * j_hat k) :
    U_T =
      Matrix.reindex ((Equiv.prodComm (Fin M_e) (Fin L_T)).trans finProdFinEquiv)
        (Equiv.refl (Fin L_T)) (convTxBlockMatrix j_hat) := by
  let e : Fin M_e × Fin L_T ≃ Fin (L_T * M_e) :=
    (Equiv.prodComm (Fin M_e) (Fin L_T)).trans finProdFinEquiv
  ext idx l'
  obtain ⟨⟨k, l⟩, rfl⟩ := e.surjective idx
  have h := hU (Pi.single l' 1) k l
  simp only [Matrix.mulVec, dotProduct, Pi.single_apply, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, ite_mul, one_mul, zero_mul] at h
  simp only [e, Equiv.trans_apply, Equiv.prodComm_apply, Prod.swap_prod_mk] at h ⊢
  simp [Matrix.reindex_apply, Matrix.submatrix_apply, h, convTxBlockMatrix_apply]

/-! ### Receive block-diagonal operator and Lemma 3 -/

/-- Block-diagonal conventional MIMO receive element forward operator
`blkdiag(e_hat, ..., e_hat) ∈ ℂ^{(M_e × L_R) × L_R}` mapping receive port signals to element
electric fields when each port is connected to an identical uncoupled antenna element with
normalized electric field `e_hat` (Eq. (29)). -/
def convRxElementMatrix {M_e L_R : ℕ} (e_hat : Fin M_e → ℂ) :
    Matrix (Fin M_e × Fin L_R) (Fin L_R) ℂ :=
  convTxBlockMatrix e_hat

/-- Definitional unfolding of `convRxElementMatrix`. -/
theorem convRxElementMatrix_def {M_e L_R : ℕ} (e_hat : Fin M_e → ℂ) :
    convRxElementMatrix (L_R := L_R) e_hat = convTxBlockMatrix (L_T := L_R) e_hat := by
  rfl

/-- Entrywise evaluation of `convRxElementMatrix`. -/
@[simp, grind =]
theorem convRxElementMatrix_apply {M_e L_R : ℕ} (e_hat : Fin M_e → ℂ)
    (k : Fin M_e) (l l' : Fin L_R) :
    convRxElementMatrix e_hat (k, l) l' = if l = l' then e_hat k else 0 :=
  convTxBlockMatrix_apply e_hat k l l'

/-- Block-diagonal conventional MIMO receive mapping operator
`U_R = blkdiag(e_hat, ..., e_hat)† ∈ ℂ^{L_R × (M_e × L_R)}` (Eq. (29)). -/
noncomputable def convRxBlockMatrix {M_e L_R : ℕ} (e_hat : Fin M_e → ℂ) :
    Matrix (Fin L_R) (Fin M_e × Fin L_R) ℂ :=
  (convRxElementMatrix e_hat).pinv

/-- Definitional unfolding of `convRxBlockMatrix`. -/
theorem convRxBlockMatrix_def {M_e L_R : ℕ} (e_hat : Fin M_e → ℂ) :
    convRxBlockMatrix (L_R := L_R) e_hat = (convRxElementMatrix (L_R := L_R) e_hat).pinv := by
  rfl

/-- **Lemma 3** (`\label{lem::rxu}`, Eq. (29)): if a forward receive element operator
`E_fwd : Matrix (Fin M_e × Fin L_R) (Fin L_R) ℂ` maps receive port signals `s_R` to element
electric fields via `(E_fwd *ᵥ s_R) (k, l) = s_R l * e_hat k` for all `s_R`, `k`, `l`, then its
Moore–Penrose receive mapping `E_fwd.pinv` equals `convRxBlockMatrix e_hat`. -/
theorem lemma3_convRxMapping {M_e L_R : ℕ}
    (E_fwd : Matrix (Fin M_e × Fin L_R) (Fin L_R) ℂ)
    (e_hat : Fin M_e → ℂ)
    (hE : ∀ (s_R : Fin L_R → ℂ) (k : Fin M_e) (l : Fin L_R),
      (E_fwd *ᵥ s_R) (k, l) = s_R l * e_hat k) :
    E_fwd.pinv = convRxBlockMatrix e_hat := by
  rw [convRxBlockMatrix_def, convRxElementMatrix_def, lemma2_convTxMapping E_fwd e_hat hE]

/-- Gram matrix identity `(convRxElementMatrix e_hat)ᴴ * convRxElementMatrix e_hat =
(∑ k, star (e_hat k) * e_hat k) • 1`. -/
theorem conjTranspose_mul_convRxElementMatrix {M_e L_R : ℕ} (e_hat : Fin M_e → ℂ) :
    (convRxElementMatrix e_hat)ᴴ * convRxElementMatrix e_hat =
      (∑ k : Fin M_e, star (e_hat k) * e_hat k) • (1 : Matrix (Fin L_R) (Fin L_R) ℂ) := by
  ext l l'
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, convRxElementMatrix_apply,
    Fintype.sum_prod_type, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
  by_cases hll' : l = l'
  · subst hll'
    simp
  · simp [hll', Ne.symm hll']

/-- For any nonzero vector `e_hat : Fin M_e → ℂ`, the squared Euclidean norm
`∑ k, star (e_hat k) * e_hat k` is nonzero. -/
private theorem sum_star_mul_self_ne_zero {M_e : ℕ} {e_hat : Fin M_e → ℂ} (he : e_hat ≠ 0) :
    (∑ k : Fin M_e, star (e_hat k) * e_hat k) ≠ 0 := by
  have hex : ∃ k₀ : Fin M_e, e_hat k₀ ≠ 0 := Function.ne_iff.mp he
  obtain ⟨k₀, hk₀⟩ := hex
  have hreal :
      (∑ k : Fin M_e, star (e_hat k) * e_hat k) =
        ((∑ k : Fin M_e, ‖e_hat k‖ ^ 2 : ℝ) : ℂ) := by
    push_cast
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    exact Complex.conj_mul' (e_hat k)
  rw [hreal, Complex.ofReal_ne_zero]
  have hpos : 0 < ∑ k : Fin M_e, ‖e_hat k‖ ^ 2 :=
    Finset.sum_pos' (fun k _ ↦ sq_nonneg _)
      ⟨k₀, Finset.mem_univ k₀, sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hk₀)⟩
  exact ne_of_gt hpos

/-- When `e_hat ≠ 0`, `convRxElementMatrix e_hat` has full column rank (`mulVec` is injective). -/
theorem convRxElementMatrix_mulVec_injective {M_e L_R : ℕ} {e_hat : Fin M_e → ℂ}
    (he : e_hat ≠ 0) :
    Function.Injective (convRxElementMatrix (L_R := L_R) e_hat).mulVec := by
  refine (Matrix.isUnit_conjTranspose_mul_self_iff_mulVec_injective _).mp ?_
  rw [conjTranspose_mul_convRxElementMatrix]
  set c : ℂ := ∑ k : Fin M_e, star (e_hat k) * e_hat k
  have hc : c ≠ 0 := sum_star_mul_self_ne_zero he
  exact ⟨⟨c • 1, c⁻¹ • 1, by simp [smul_smul, hc], by simp [smul_smul, hc]⟩, rfl⟩

/-- Explicit left-inverse formula and element-wise matched-filter action of
`convRxBlockMatrix e_hat` when `e_hat ≠ 0` (Lemma 3, Eq. (29)). -/
theorem lemma3_convRxBlockMatrix_mulVec_of_ne_zero {M_e L_R : ℕ} {e_hat : Fin M_e → ℂ}
    (he : e_hat ≠ 0) :
    Function.Injective (convRxElementMatrix (L_R := L_R) e_hat).mulVec ∧
      convRxBlockMatrix (L_R := L_R) e_hat =
        ((convRxElementMatrix (L_R := L_R) e_hat)ᴴ *
          convRxElementMatrix (L_R := L_R) e_hat)⁻¹ *
          (convRxElementMatrix (L_R := L_R) e_hat)ᴴ ∧
      ∀ (e_R : Fin M_e × Fin L_R → ℂ) (l : Fin L_R),
        (convRxBlockMatrix (L_R := L_R) e_hat *ᵥ e_R) l =
          (∑ k : Fin M_e, star (e_hat k) * e_R (k, l)) /
            (∑ k : Fin M_e, star (e_hat k) * e_hat k) := by
  have hinj : Function.Injective (convRxElementMatrix (L_R := L_R) e_hat).mulVec :=
    convRxElementMatrix_mulVec_injective he
  have hpinv :
      convRxBlockMatrix (L_R := L_R) e_hat =
        ((convRxElementMatrix (L_R := L_R) e_hat)ᴴ *
          convRxElementMatrix (L_R := L_R) e_hat)⁻¹ *
          (convRxElementMatrix (L_R := L_R) e_hat)ᴴ :=
    Matrix.pinv_eq_of_mulVec_injective hinj
  refine ⟨hinj, hpinv, fun e_R l ↦ ?_⟩
  set c : ℂ := ∑ k : Fin M_e, star (e_hat k) * e_hat k
  have hc : c ≠ 0 := sum_star_mul_self_ne_zero he
  have hgram :
      (convRxElementMatrix (L_R := L_R) e_hat)ᴴ *
        convRxElementMatrix (L_R := L_R) e_hat =
          c • (1 : Matrix (Fin L_R) (Fin L_R) ℂ) :=
    conjTranspose_mul_convRxElementMatrix e_hat
  have hinv :
      ((convRxElementMatrix (L_R := L_R) e_hat)ᴴ *
        convRxElementMatrix (L_R := L_R) e_hat)⁻¹ =
          c⁻¹ • (1 : Matrix (Fin L_R) (Fin L_R) ℂ) := by
    rw [hgram]
    refine Matrix.inv_eq_right_inv ?_
    simp [smul_smul, hc]
  rw [hpinv, hinv, Matrix.smul_mul, Matrix.one_mul, Matrix.smul_mulVec, Pi.smul_apply,
    smul_eq_mul, inv_mul_eq_div]
  congr 1
  simp only [Matrix.mulVec, dotProduct, Matrix.conjTranspose_apply, convRxElementMatrix_apply,
    Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Finset.sum_eq_single l]
  · simp
  · intro m _ hm
    simp [hm]
  · intro hl
    exact absurd (Finset.mem_univ l) hl

/-- Canonical mesh index equivalence `(k, l) ↦ finProdFinEquiv (l, k)` (with `L * (3 * N_e) =
3 * (N_e * L)`) identifying element-local polarization-mesh coordinates `Fin (3 * N_e) × Fin L`
with the global CMA mesh index `Fin (3 * (N_e * L))` when an `L`-element discrete array has `N_e`
surface mesh cells per element (`N = N_e * L`, Section III-C). -/
def convMeshEquiv (N_e L : ℕ) : Fin (3 * N_e) × Fin L ≃ Fin (3 * (N_e * L)) :=
  ((Equiv.prodComm (Fin (3 * N_e)) (Fin L)).trans finProdFinEquiv).trans
    (finCongr (by ring))

/-- Definitional unfolding of `convMeshEquiv`. -/
theorem convMeshEquiv_def (N_e L : ℕ) :
    convMeshEquiv N_e L =
      ((Equiv.prodComm (Fin (3 * N_e)) (Fin L)).trans finProdFinEquiv).trans
        (finCongr (by ring)) := by
  rfl

private theorem pinv_smul_of_ne_zero {m n : Type*} [Fintype m] [Fintype n]
    {c : ℂ} (hc : c ≠ 0) (A : Matrix m n ℂ) :
    (c • A).pinv = c⁻¹ • A.pinv := by
  refine Matrix.pinv_eq_iff_isMoorePenroseInverse.mpr
    (Matrix.isMoorePenroseInverse_iff.mpr ?_)
  have hAG : (c • A) * (c⁻¹ • A.pinv) = A * A.pinv := by
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_inv_cancel₀ hc, one_smul]
  have hGA : (c⁻¹ • A.pinv) * (c • A) = A.pinv * A := by
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, inv_mul_cancel₀ hc, one_smul]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hAG, Matrix.mul_smul, Matrix.mul_pinv_mul_self]
  · rw [hGA, Matrix.mul_smul, Matrix.pinv_mul_self_mul_pinv]
  · rw [hAG]
    exact Matrix.isHermitian_mul_pinv A
  · rw [hGA]
    exact Matrix.isHermitian_pinv_mul A

private theorem isHermitian_reindex {m m' : Type*} (e : m ≃ m') {M : Matrix m m ℂ}
    (hM : M.IsHermitian) :
    (Matrix.reindex e e M).IsHermitian := by
  ext i j
  simp only [Matrix.conjTranspose_apply, Matrix.reindex_apply, Matrix.submatrix_apply]
  exact congrArg (fun X : Matrix m m ℂ ↦ X (e.symm i) (e.symm j)) hM.eq

private theorem reindex_mul_reindex {m m' p p' n n' : Type*} [Fintype p] [Fintype p']
    (e₁ : m ≃ m') (e₂ : p ≃ p') (e₃ : n ≃ n') (A : Matrix m p ℂ) (B : Matrix p n ℂ) :
    Matrix.reindex e₁ e₂ A * Matrix.reindex e₂ e₃ B = Matrix.reindex e₁ e₃ (A * B) := by
  ext i j
  simp only [Matrix.mul_apply, Matrix.reindex_apply, Matrix.submatrix_apply]
  exact e₂.symm.sum_comp (fun k ↦ A (e₁.symm i) k * B k (e₃.symm j))

private theorem pinv_reindex {m m' n n' : Type*} [Fintype m] [Fintype m']
    [Fintype n] [Fintype n'] (e₁ : m ≃ m') (e₂ : n ≃ n') (A : Matrix m n ℂ) :
    (Matrix.reindex e₁ e₂ A).pinv = Matrix.reindex e₂ e₁ A.pinv := by
  refine Matrix.pinv_eq_iff_isMoorePenroseInverse.mpr
    (Matrix.isMoorePenroseInverse_iff.mpr ?_)
  have hAG : Matrix.reindex e₁ e₂ A * Matrix.reindex e₂ e₁ A.pinv =
      Matrix.reindex e₁ e₁ (A * A.pinv) :=
    reindex_mul_reindex e₁ e₂ e₁ A A.pinv
  have hGA : Matrix.reindex e₂ e₁ A.pinv * Matrix.reindex e₁ e₂ A =
      Matrix.reindex e₂ e₂ (A.pinv * A) :=
    reindex_mul_reindex e₂ e₁ e₂ A.pinv A
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hAG, reindex_mul_reindex e₁ e₁ e₂, Matrix.mul_pinv_mul_self]
  · rw [hGA, reindex_mul_reindex e₂ e₂ e₁, Matrix.pinv_mul_self_mul_pinv]
  · rw [hAG]
    exact isHermitian_reindex e₁ (Matrix.isHermitian_mul_pinv A)
  · rw [hGA]
    exact isHermitian_reindex e₂ (Matrix.isHermitian_pinv_mul A)

/-- Element-wise CMA derivation of **Lemma 3** (`\label{lem::rxu}`, Eq. (29)) in the single-mode
element regime (`n_{e,R} = 1`): when each uncoupled receive element `l : Fin L_R` has a single
effective characteristic mode (`E_elem : Matrix (Fin (3 * N_e)) (Fin 1) ℂ`, eigenvalue
`lam_elem : Fin 1 → ℝ`, nonzero port excitation `v_elem 0 ≠ 0`) with unit-input element electric
field `e_hat = (E_elem * diagonal (modalSignificanceVec lam_elem)) *ᵥ v_elem`, the CMA receive
operator `rxMapping E_R lam_R V_R` equals `convRxBlockMatrix e_hat` reindexed along `e_mesh`. -/
theorem lemma3_convRxMapping_of_cmaElements {N_R N_e L_R : ℕ}
    (E_R : Matrix (Fin (3 * N_R)) (Fin L_R) ℂ)
    (lam_R : Fin L_R → ℝ)
    (V_R : Matrix (Fin L_R) (Fin L_R) ℂ)
    (e_mesh : Fin (3 * N_e) × Fin L_R ≃ Fin (3 * N_R))
    (E_elem : Matrix (Fin (3 * N_e)) (Fin 1) ℂ)
    (lam_elem : Fin 1 → ℝ)
    (v_elem : Fin 1 → ℂ)
    (e_hat : Fin (3 * N_e) → ℂ)
    (hv : v_elem 0 ≠ 0)
    (hE : ∀ (k : Fin (3 * N_e)) (l l' : Fin L_R),
      E_R (e_mesh (k, l)) l' = if l = l' then E_elem k 0 else 0)
    (hlam : ∀ l : Fin L_R, lam_R l = lam_elem 0)
    (hV : ∀ l l' : Fin L_R, V_R l l' = if l = l' then v_elem 0 else 0)
    (hident : (E_elem * Matrix.diagonal (modalSignificanceVec lam_elem)) *ᵥ v_elem = e_hat) :
    rxMapping E_R lam_R V_R =
      Matrix.reindex (Equiv.refl (Fin L_R)) e_mesh (convRxBlockMatrix e_hat) := by
  let e₀ : Fin (3 * N_e) → ℂ := fun k ↦ E_elem k 0
  let m₀ : ℂ := modalSignificance (lam_elem 0)
  let v₀ : ℂ := v_elem 0
  have hm₀ : m₀ ≠ 0 := modalSignificance_ne_zero (lam_elem 0)
  have he_hat : e_hat = (m₀ * v₀) • e₀ := by
    ext k
    have hk := congrFun hident k
    rw [← hk]
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_one, Matrix.mul_apply,
      Matrix.diagonal_apply, ↓reduceIte, modalSignificanceVec_apply, Pi.smul_apply, smul_eq_mul,
      e₀, m₀, v₀]
    ring
  have hER : E_R = Matrix.reindex e_mesh (Equiv.refl (Fin L_R)) (convRxElementMatrix e₀) := by
    ext idx l'
    obtain ⟨⟨k, l⟩, rfl⟩ := e_mesh.surjective idx
    simp [Matrix.reindex_apply, Matrix.submatrix_apply, convRxElementMatrix_apply, hE k l l', e₀]
  have hVR : V_R = v₀ • (1 : Matrix (Fin L_R) (Fin L_R) ℂ) := by
    ext l l'
    simp [hV l l', Matrix.one_apply, v₀]
  have hdiag : Matrix.diagonal (modalSignificanceVec lam_R) =
      m₀ • (1 : Matrix (Fin L_R) (Fin L_R) ℂ) := by
    ext l l'
    by_cases hll' : l = l'
    · subst hll'
      simp [modalSignificanceVec_apply, hlam l, m₀]
    · simp [hll']
  have hdiag_inv : (Matrix.diagonal (modalSignificanceVec lam_R))⁻¹ =
      m₀⁻¹ • (1 : Matrix (Fin L_R) (Fin L_R) ℂ) := by
    rw [hdiag]
    refine Matrix.inv_eq_right_inv ?_
    rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, smul_smul, mul_inv_cancel₀ hm₀, one_smul]
  have hVR_pinv : V_R.pinv = v₀⁻¹ • (1 : Matrix (Fin L_R) (Fin L_R) ℂ) := by
    rw [hVR, pinv_smul_of_ne_zero hv, Matrix.pinv_one]
  have hER_pinv : E_R.pinv =
      Matrix.reindex (Equiv.refl (Fin L_R)) e_mesh (convRxElementMatrix e₀).pinv := by
    rw [hER, pinv_reindex]
  have hElem_smul :
      convRxElementMatrix (L_R := L_R) e_hat =
        (m₀ * v₀) • convRxElementMatrix (L_R := L_R) e₀ := by
    ext ⟨k, l⟩ l'
    simp [he_hat, convRxElementMatrix_apply]
  have hBlock :
      convRxBlockMatrix (L_R := L_R) e_hat =
        (v₀⁻¹ * m₀⁻¹) • (convRxElementMatrix (L_R := L_R) e₀).pinv := by
    rw [convRxBlockMatrix_def, hElem_smul, pinv_smul_of_ne_zero (mul_ne_zero hm₀ hv),
      _root_.mul_inv_rev]
  rw [rxMapping_def, hVR_pinv, hdiag_inv, hER_pinv, hBlock]
  ext l idx
  simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, smul_smul, Matrix.reindex_apply,
    Matrix.submatrix_apply, Matrix.smul_apply, smul_eq_mul]
  ring

/-- Modal-subspace port-signal form of **Lemma 3** (`\label{lem::rxu}`, Eq. (29)) for arbitrary
multi-mode elements: when `E_R` and `V_R` have full column rank and the forward port-to-field
operator `E_R * diagonal (modalSignificanceVec lam_R) * V_R` acts element-wise as `s_R l * e_hat k`
along `e_mesh`, both `rxMapping E_R lam_R V_R` and `convRxBlockMatrix e_hat` recover the exact
port signal `s_R` on every impinged modal electric field
`e_R = E_R *ᵥ (diagonal (modalSignificanceVec lam_R) *ᵥ (V_R *ᵥ s_R)) + e_res` with
`E_Rᴴ *ᵥ e_res = 0`. -/
theorem lemma3_convRxMapping_mulVec_of_modalField {N_R N_e n_R L_R : ℕ}
    (E_R : Matrix (Fin (3 * N_R)) (Fin n_R) ℂ)
    (lam_R : Fin n_R → ℝ)
    (V_R : Matrix (Fin n_R) (Fin L_R) ℂ)
    (e_mesh : Fin (3 * N_e) × Fin L_R ≃ Fin (3 * N_R))
    (e_hat : Fin (3 * N_e) → ℂ)
    (s_R : Fin L_R → ℂ)
    (e_R e_res : Fin (3 * N_R) → ℂ)
    (hE : Function.Injective E_R.mulVec)
    (hV : Function.Injective V_R.mulVec)
    (hcma : ∀ (s : Fin L_R → ℂ) (k : Fin (3 * N_e)) (l : Fin L_R),
      ((E_R * Matrix.diagonal (modalSignificanceVec lam_R) * V_R) *ᵥ s) (e_mesh (k, l)) =
        s l * e_hat k)
    (hdecomp : e_R = E_R *ᵥ (Matrix.diagonal (modalSignificanceVec lam_R) *ᵥ (V_R *ᵥ s_R)) + e_res)
    (horth : E_Rᴴ *ᵥ e_res = 0) :
    rxMapping E_R lam_R V_R *ᵥ e_R =
        Matrix.reindex (Equiv.refl (Fin L_R)) e_mesh (convRxBlockMatrix e_hat) *ᵥ e_R ∧
      Matrix.reindex (Equiv.refl (Fin L_R)) e_mesh (convRxBlockMatrix e_hat) *ᵥ e_R = s_R := by
  have hrx : rxMapping E_R lam_R V_R *ᵥ e_R = s_R :=
    rxMapping_mulVec_of_modalExcitation E_R lam_R V_R s_R e_R e_res hE hV hdecomp horth
  set E_fwd : Matrix (Fin (3 * N_R)) (Fin L_R) ℂ :=
    E_R * Matrix.diagonal (modalSignificanceVec lam_R) * V_R
  have hEfwd_re :
      E_fwd = Matrix.reindex e_mesh (Equiv.refl (Fin L_R)) (convRxElementMatrix e_hat) := by
    let E_loc : Matrix (Fin (3 * N_e) × Fin L_R) (Fin L_R) ℂ :=
      Matrix.reindex e_mesh.symm (Equiv.refl (Fin L_R)) E_fwd
    have hloc : E_loc = convTxBlockMatrix e_hat := by
      refine lemma2_convTxMapping E_loc e_hat fun s k l ↦ ?_
      have hs := hcma s k l
      simpa only [E_loc, Matrix.mulVec, dotProduct, Matrix.reindex_apply,
        Matrix.submatrix_apply, Equiv.symm_symm, Equiv.refl_symm, Equiv.refl_apply] using hs
    ext idx l'
    obtain ⟨⟨k, l⟩, rfl⟩ := e_mesh.surjective idx
    have hkl := congrArg (fun M : Matrix (Fin (3 * N_e) × Fin L_R) (Fin L_R) ℂ ↦ M (k, l) l')
      hloc
    simpa [E_loc, Matrix.reindex_apply, Matrix.submatrix_apply, convRxElementMatrix_def] using hkl
  have hD_inj : Function.Injective (Matrix.diagonal (modalSignificanceVec lam_R)).mulVec := by
    intro x y hxy
    ext i
    have hi := congrFun hxy i
    simp only [Matrix.mulVec_diagonal, modalSignificanceVec_apply] at hi
    exact mul_left_cancel₀ (modalSignificance_ne_zero (lam_R i)) hi
  have hEfwd_inj : Function.Injective E_fwd.mulVec := by
    intro x y hxy
    apply hV
    apply hD_inj
    apply hE
    simpa only [E_fwd, Matrix.mul_assoc, ← Matrix.mulVec_mulVec] using hxy
  have hBlock_re :
      Matrix.reindex (Equiv.refl (Fin L_R)) e_mesh (convRxBlockMatrix e_hat) = E_fwd.pinv := by
    rw [hEfwd_re, pinv_reindex, convRxBlockMatrix_def]
  have hEfwd_orth : E_fwdᴴ *ᵥ e_res = 0 := by
    have hct : E_fwdᴴ =
        V_Rᴴ * (Matrix.diagonal (modalSignificanceVec lam_R))ᴴ * E_Rᴴ := by
      simp only [E_fwd, Matrix.conjTranspose_mul, Matrix.mul_assoc]
    rw [hct, Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, horth,
      Matrix.mulVec_zero, Matrix.mulVec_zero]
  have hunit : IsUnit (E_fwdᴴ * E_fwd) :=
    (Matrix.isUnit_conjTranspose_mul_self_iff_mulVec_injective E_fwd).mpr hEfwd_inj
  have hdet : IsUnit (E_fwdᴴ * E_fwd).det := (Matrix.isUnit_iff_isUnit_det _).mp hunit
  have hinv : (E_fwdᴴ * E_fwd)⁻¹ * (E_fwdᴴ * E_fwd) = 1 :=
    Matrix.nonsing_inv_mul _ hdet
  have heR_fwd : e_R = E_fwd *ᵥ s_R + e_res := by
    simpa only [E_fwd, Matrix.mul_assoc, ← Matrix.mulVec_mulVec] using hdecomp
  have hres0 : ((E_fwdᴴ * E_fwd)⁻¹ * E_fwdᴴ) *ᵥ e_res = 0 := by
    rw [← Matrix.mulVec_mulVec, hEfwd_orth, Matrix.mulVec_zero]
  have hconv :
      Matrix.reindex (Equiv.refl (Fin L_R)) e_mesh (convRxBlockMatrix e_hat) *ᵥ e_R = s_R := by
    rw [hBlock_re, Matrix.pinv_eq_of_mulVec_injective hEfwd_inj, heR_fwd, Matrix.mulVec_add,
      hres0, add_zero, Matrix.mulVec_mulVec, Matrix.mul_assoc, hinv, Matrix.one_mulVec]
  exact ⟨hrx.trans hconv.symm, hconv⟩

/-- Counterexample to the unconditioned multi-mode matrix identity in **Lemma 3**
(`\label{lem::rxu}`, Eq. (29)): for a single-element (`L_R = 1`, `N_R = 1`) receive antenna with
`n_R = 2` orthonormal characteristic modes `E_R = ![![1, 0], ![0, 1], ![0, 0]]`, eigenvalues
`lam_R = ![0, 1]`, and full-column-rank port excitation `V_R = ![![1], ![1]]`, all CMA hypotheses
hold (`IsCharacteristicMode`, `IsTransposeOrthonormalModes`, injective `E_R.mulVec` and
`V_R.mulVec`, and forward element action `s_R 0 * e_hat k`), yet entry `(0, 0)` of
`rxMapping E_R lam_R V_R` equals `1 / 2` whereas entry `(0, 0)` of `convRxBlockMatrix e_hat`
equals `2 / 3`. -/
theorem lemma3_multiMode_matrix_counterexample :
    let R_R : Matrix (Fin (3 * 1)) (Fin (3 * 1)) ℂ := 1
    let X_R : Matrix (Fin (3 * 1)) (Fin (3 * 1)) ℂ := Matrix.diagonal ![0, 1, 0]
    let E_R : Matrix (Fin (3 * 1)) (Fin 2) ℂ := Matrix.of ![![1, 0], ![0, 1], ![0, 0]]
    let lam_R : Fin 2 → ℝ := ![0, 1]
    let V_R : Matrix (Fin 2) (Fin 1) ℂ := Matrix.of ![![1], ![1]]
    let e_hat : Fin (3 * 1) → ℂ :=
      (E_R * Matrix.diagonal (modalSignificanceVec lam_R) * V_R) *ᵥ ![1]
    (∀ i : Fin 2, IsCharacteristicMode R_R X_R (lam_R i) (fun k ↦ E_R k i)) ∧
      IsTransposeOrthonormalModes E_R ∧
      Function.Injective E_R.mulVec ∧
      Function.Injective V_R.mulVec ∧
      (∀ (s_R : Fin 1 → ℂ) (k : Fin (3 * 1)) (l : Fin 1),
        ((E_R * Matrix.diagonal (modalSignificanceVec lam_R) * V_R) *ᵥ s_R)
          (convMeshEquiv 1 1 (k, l)) = s_R l * e_hat k) ∧
      rxMapping E_R lam_R V_R 0 0 = 1 / 2 ∧
      Matrix.reindex (Equiv.refl (Fin 1)) (convMeshEquiv 1 1)
          (convRxBlockMatrix (L_R := 1) e_hat) 0 0 = 2 / 3 ∧
      rxMapping E_R lam_R V_R ≠
        Matrix.reindex (Equiv.refl (Fin 1)) (convMeshEquiv 1 1)
          (convRxBlockMatrix (L_R := 1) e_hat) := by
  intro R_R X_R E_R lam_R V_R e_hat
  have hmode : ∀ i : Fin 2, IsCharacteristicMode R_R X_R (lam_R i) (fun k ↦ E_R k i) := by
    intro i
    rw [isCharacteristicMode_iff]
    ext k
    fin_cases i <;> fin_cases k <;>
      simp [R_R, X_R, E_R, lam_R, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  have horth : IsTransposeOrthonormalModes E_R := by
    rw [isTransposeOrthonormalModes_iff]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [E_R, Matrix.mul_apply, Fin.sum_univ_three]
  have hE_inj : Function.Injective E_R.mulVec := by
    intro x y hxy
    ext i
    fin_cases i
    · have h0 := congrFun hxy 0
      simpa [E_R, Matrix.mulVec, dotProduct, Fin.sum_univ_two] using h0
    · have h1 := congrFun hxy 1
      simpa [E_R, Matrix.mulVec, dotProduct, Fin.sum_univ_two] using h1
  have hV_inj : Function.Injective V_R.mulVec := by
    intro x y hxy
    ext j
    fin_cases j
    have h0 := congrFun hxy 0
    simpa [V_R, Matrix.mulVec, dotProduct, Fin.sum_univ_one] using h0
  have he_hat_vals : e_hat 0 = 1 ∧ e_hat 1 = 1 / (1 + Complex.I) ∧ e_hat 2 = 0 := by
    dsimp only [e_hat]
    refine ⟨?_, ?_, ?_⟩ <;>
      simp [E_R, V_R, lam_R, Matrix.mulVec, dotProduct, Matrix.vecMul_apply, Fin.sum_univ_two,
        modalSignificance_def]
  have hcma : ∀ (s_R : Fin 1 → ℂ) (k : Fin (3 * 1)) (l : Fin 1),
      ((E_R * Matrix.diagonal (modalSignificanceVec lam_R) * V_R) *ᵥ s_R)
        (convMeshEquiv 1 1 (k, l)) = s_R l * e_hat k := by
    intro s_R k l
    obtain rfl : l = 0 := Subsingleton.elim l 0
    have hmesh : convMeshEquiv 1 1 (k, 0) = k := by
      fin_cases k <;> decide
    rw [hmesh]
    have hs : s_R = s_R 0 • (![1] : Fin 1 → ℂ) := by
      ext j
      obtain rfl : j = 0 := Subsingleton.elim j 0
      simp
    conv_lhs => rw [hs, Matrix.mulVec_smul]
    rfl
  have hER_gram : E_Rᴴ * E_R = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [E_R, Matrix.mul_apply, Fin.sum_univ_three]
  have hVR_gram : V_Rᴴ * V_R = (2 : ℂ) • (1 : Matrix (Fin 1) (Fin 1) ℂ) := by
    ext i j
    fin_cases i; fin_cases j
    simp [V_R, Matrix.mul_apply, Fin.sum_univ_two]
    norm_num
  have hVR_inv : (V_Rᴴ * V_R)⁻¹ = (1 / 2 : ℂ) • (1 : Matrix (Fin 1) (Fin 1) ℂ) := by
    rw [hVR_gram]
    refine Matrix.inv_eq_right_inv ?_
    ext i j
    fin_cases i; fin_cases j
    simp only [Matrix.mul_apply, Fin.sum_univ_one, Matrix.smul_apply, Matrix.one_apply, ↓reduceIte,
      smul_eq_mul]
    norm_num
  have h1I_ne : (1 : ℂ) + Complex.I ≠ 0 := by
    simpa using one_add_I_mul_ofReal_ne_zero 1
  have hdiag_inv :
      (Matrix.diagonal (modalSignificanceVec lam_R))⁻¹ =
        Matrix.diagonal ![1, 1 + Complex.I] := by
    refine Matrix.inv_eq_right_inv ?_
    ext i j
    fin_cases i <;> fin_cases j
    · simp [lam_R, modalSignificance_def]
    · simp
    · simp
    · simp only [Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply, ↓reduceIte,
        modalSignificanceVec_apply, lam_R, Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_fin_one,
        modalSignificance_def, Complex.ofReal_one, mul_one, one_div, Matrix.one_apply]
      exact inv_mul_cancel₀ h1I_ne
  have hrx00 : rxMapping E_R lam_R V_R 0 0 = 1 / 2 := by
    rw [rxMapping_def, Matrix.pinv_eq_of_mulVec_injective hV_inj,
      Matrix.pinv_eq_of_mulVec_injective hE_inj, hVR_inv, hER_gram, inv_one, Matrix.one_mul,
      hdiag_inv]
    simp [V_R, E_R, Matrix.mul_apply, Fin.sum_univ_two]
  have he_ne : e_hat ≠ 0 := by
    intro h0
    have h00 := congrFun h0 0
    rw [he_hat_vals.1] at h00
    exact one_ne_zero h00
  have hconv00 :
      Matrix.reindex (Equiv.refl (Fin 1)) (convMeshEquiv 1 1)
          (convRxBlockMatrix (L_R := 1) e_hat) 0 0 = 2 / 3 := by
    obtain ⟨_, _, hmul⟩ := lemma3_convRxBlockMatrix_mulVec_of_ne_zero (L_R := 1) he_ne
    have hmesh0 : (convMeshEquiv 1 1).symm 0 = ((0 : Fin 3), (0 : Fin 1)) := by decide
    let e00 : Fin 3 × Fin 1 → ℂ := Pi.single ((0 : Fin 3), (0 : Fin 1)) 1
    have happly :
        Matrix.reindex (Equiv.refl (Fin 1)) (convMeshEquiv 1 1)
            (convRxBlockMatrix (L_R := 1) e_hat) 0 0 =
          (convRxBlockMatrix (L_R := 1) e_hat *ᵥ e00) 0 := by
      simp [e00, Matrix.reindex_apply, Matrix.submatrix_apply, hmesh0, Matrix.mulVec, dotProduct,
        Pi.single_apply]
    rw [happly, hmul]
    have hnum : (∑ k : Fin 3, star (e_hat k) * e00 (k, 0)) = 1 := by
      rw [Fin.sum_univ_three]
      simp [e00, Prod.mk.injEq, he_hat_vals.1]
    have hprod_I : ((1 : ℂ) - Complex.I) * (1 + Complex.I) = 2 := by
      calc ((1 : ℂ) - Complex.I) * (1 + Complex.I)
          = 1 - Complex.I ^ 2 := by ring
        _ = 2 := by rw [Complex.I_sq]; norm_num
    have hstar_half :
        star ((1 : ℂ) / (1 + Complex.I)) * (1 / (1 + Complex.I)) = 1 / 2 := by
      have hs : star ((1 : ℂ) / (1 + Complex.I)) = 1 / (1 - Complex.I) := by
        simp [sub_eq_add_neg]
      rw [hs, div_mul_div_comm, mul_one, hprod_I]
    have hden : (∑ k : Fin 3, star (e_hat k) * e_hat k) = 3 / 2 := by
      rw [Fin.sum_univ_three, he_hat_vals.1, he_hat_vals.2.1, he_hat_vals.2.2, hstar_half]
      simp only [star_one, mul_one, mul_zero, add_zero]
      norm_num
    rw [hnum, hden]
    norm_num
  have hne_mat :
      rxMapping E_R lam_R V_R ≠
        Matrix.reindex (Equiv.refl (Fin 1)) (convMeshEquiv 1 1)
          (convRxBlockMatrix (L_R := 1) e_hat) := by
    intro heq
    have h00 := congrArg (fun M : Matrix (Fin 1) (Fin 3) ℂ ↦ M 0 0) heq
    rw [hrx00, hconv00] at h00
    norm_num at h00
  exact ⟨hmode, horth, hE_inj, hV_inj, hcma, hrx00, hconv00, hne_mat⟩

/-! ### Point-source specialization and Proposition 3 -/

/-- Point-source conventional MIMO transmit mapping `U_T = ρ_T I_{L_T}` with complex element
gain `ρ_T` (Eq. (30)). -/
def convPointSourceTxMapping {L_T : ℕ} (rho_T : ℂ) :
    Matrix (Fin L_T) (Fin L_T) ℂ :=
  rho_T • (1 : Matrix (Fin L_T) (Fin L_T) ℂ)

/-- Definitional unfolding of `convPointSourceTxMapping`. -/
theorem convPointSourceTxMapping_def {L_T : ℕ} (rho_T : ℂ) :
    convPointSourceTxMapping rho_T = rho_T • (1 : Matrix (Fin L_T) (Fin L_T) ℂ) := by
  rfl

/-- Entrywise evaluation of `convPointSourceTxMapping`. -/
@[simp, grind =]
theorem convPointSourceTxMapping_apply {L_T : ℕ} (rho_T : ℂ) (i j : Fin L_T) :
    convPointSourceTxMapping rho_T i j = if i = j then rho_T else 0 := by
  simp [convPointSourceTxMapping, Matrix.one_apply]

/-- Point-source conventional MIMO receive mapping `U_R = ρ_R I_{L_R}` with complex element
gain `ρ_R` (Eq. (31)). -/
def convPointSourceRxMapping {L_R : ℕ} (rho_R : ℂ) :
    Matrix (Fin L_R) (Fin L_R) ℂ :=
  rho_R • (1 : Matrix (Fin L_R) (Fin L_R) ℂ)

/-- Definitional unfolding of `convPointSourceRxMapping`. -/
theorem convPointSourceRxMapping_def {L_R : ℕ} (rho_R : ℂ) :
    convPointSourceRxMapping rho_R = rho_R • (1 : Matrix (Fin L_R) (Fin L_R) ℂ) := by
  rfl

/-- Entrywise evaluation of `convPointSourceRxMapping`. -/
@[simp, grind =]
theorem convPointSourceRxMapping_apply {L_R : ℕ} (rho_R : ℂ) (i j : Fin L_R) :
    convPointSourceRxMapping rho_R i j = if i = j then rho_R else 0 := by
  simp [convPointSourceRxMapping, Matrix.one_apply]

/-- **Proposition 3 (point-source operator specialization)** (Eqs. (30)–(31)): in the
point-source limit `M_e = 1`, reindexing `convTxBlockMatrix (fun _ : Fin 1 ↦ rho_T)` along
`Equiv.uniqueProd (Fin 1)` yields `convPointSourceTxMapping rho_T`, and for `rho_R ≠ 0`,
reindexing `convRxBlockMatrix (fun _ : Fin 1 ↦ rho_R)` along `Equiv.uniqueProd (Fin 1)`
yields `convPointSourceRxMapping rho_R⁻¹`. -/
theorem prop3_convPointSource_specialization {L_T L_R : ℕ} (rho_T rho_R : ℂ)
    (hR : rho_R ≠ 0) :
    Matrix.reindex (Equiv.uniqueProd (Fin 1) (α := Fin L_T)) (Equiv.refl (Fin L_T))
        (convTxBlockMatrix (fun _ : Fin 1 ↦ rho_T)) =
      convPointSourceTxMapping rho_T ∧
    Matrix.reindex (Equiv.refl (Fin L_R)) (Equiv.uniqueProd (Fin 1) (α := Fin L_R))
        (convRxBlockMatrix (fun _ : Fin 1 ↦ rho_R)) =
      convPointSourceRxMapping rho_R⁻¹ := by
  refine ⟨?_, ?_⟩
  · ext l l'
    simp [Matrix.reindex_apply, Matrix.submatrix_apply, convPointSourceTxMapping_apply]
  · have he : (fun _ : Fin 1 ↦ rho_R) ≠ 0 := fun h0 ↦ hR (congrFun h0 0)
    obtain ⟨_, hpinv, _⟩ := lemma3_convRxBlockMatrix_mulVec_of_ne_zero (L_R := L_R) he
    have hgram :
        (convRxElementMatrix (L_R := L_R) (fun _ : Fin 1 ↦ rho_R))ᴴ *
          convRxElementMatrix (L_R := L_R) (fun _ : Fin 1 ↦ rho_R) =
            (star rho_R * rho_R) • (1 : Matrix (Fin L_R) (Fin L_R) ℂ) := by
      simpa using conjTranspose_mul_convRxElementMatrix (L_R := L_R) (fun _ : Fin 1 ↦ rho_R)
    have hsr : star rho_R * rho_R ≠ 0 := mul_ne_zero (star_ne_zero.mpr hR) hR
    have hinv :
        ((convRxElementMatrix (L_R := L_R) (fun _ : Fin 1 ↦ rho_R))ᴴ *
          convRxElementMatrix (L_R := L_R) (fun _ : Fin 1 ↦ rho_R))⁻¹ =
            (star rho_R * rho_R)⁻¹ • (1 : Matrix (Fin L_R) (Fin L_R) ℂ) := by
      rw [hgram]
      refine Matrix.inv_eq_right_inv ?_
      rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, smul_smul, mul_inv_cancel₀ hsr,
        one_smul]
    ext l l'
    rw [Matrix.reindex_apply, Matrix.submatrix_apply, hpinv, hinv]
    simp only [Equiv.refl_symm, Equiv.refl_apply, Equiv.uniqueProd_symm_apply, Matrix.smul_mul,
      Matrix.one_mul, Matrix.smul_apply, Matrix.conjTranspose_apply, convRxElementMatrix_apply,
      smul_eq_mul, convPointSourceRxMapping_apply]
    by_cases hll' : l = l'
    · subst hll'
      simp only [↓reduceIte, _root_.mul_inv_rev, inv_mul_cancel_right₀ (star_ne_zero.mpr hR)]
    · simp [hll', Ne.symm hll']

/-- Counterexample to reducing `(ρ_R I_{L_R})†` directly to `ρ_R I_{L_R}` in Eq. (31): for `L_R
= 1` and nonzero scalar element electric field `rho_R = 2`,
reindexing `convRxBlockMatrix (fun _ : Fin 1 ↦ rho_R)` yields `convPointSourceRxMapping (1 / 2)`
and is not equal to `convPointSourceRxMapping rho_R`. -/
theorem eq31_pointSource_pinv_counterexample :
    let rho_R : ℂ := 2
    rho_R ≠ 0 ∧
      Matrix.reindex (Equiv.refl (Fin 1)) (Equiv.uniqueProd (Fin 1) (α := Fin 1))
          (convRxBlockMatrix (L_R := 1) (fun _ : Fin 1 ↦ rho_R)) =
        convPointSourceRxMapping (L_R := 1) (1 / 2) ∧
      Matrix.reindex (Equiv.refl (Fin 1)) (Equiv.uniqueProd (Fin 1) (α := Fin 1))
          (convRxBlockMatrix (L_R := 1) (fun _ : Fin 1 ↦ rho_R)) ≠
        convPointSourceRxMapping (L_R := 1) rho_R := by
  intro rho_R
  have hne : rho_R ≠ 0 := by norm_num [rho_R]
  have hspec := (prop3_convPointSource_specialization (L_T := 1) (L_R := 1) 1 rho_R hne).2
  have hhalf :
      Matrix.reindex (Equiv.refl (Fin 1)) (Equiv.uniqueProd (Fin 1) (α := Fin 1))
          (convRxBlockMatrix (L_R := 1) (fun _ : Fin 1 ↦ rho_R)) =
        convPointSourceRxMapping (L_R := 1) (1 / 2) := by
    rw [hspec]
    congr 1
    norm_num [rho_R]
  refine ⟨hne, hhalf, ?_⟩
  rw [hhalf]
  intro heq
  have h00 := congrArg (fun M : Matrix (Fin 1) (Fin 1) ℂ ↦ M 0 0) heq
  simp only [convPointSourceRxMapping_apply, ↓reduceIte, rho_R] at h00
  norm_num at h00

/-- **Proposition 3** (`\label{equ::MIMOsm}`, Eq. (32)): substituting the point-source transmit
and receive mappings `U_T = convPointSourceTxMapping rho_T` and
`U_R = convPointSourceRxMapping rho_R` together with the point-to-point channel matrix
`G_tilde : Matrix (Fin L_R) (Fin L_T) ℂ` into `(U_R * G_tilde * U_T) *ᵥ s_T + n` yields the
conventional MIMO signal model `(rho_T * rho_R) • (G_tilde *ᵥ s_T) + n`. -/
theorem prop3_convMIMO_signalModel {L_T L_R : ℕ} (rho_T rho_R : ℂ)
    (G_tilde : Matrix (Fin L_R) (Fin L_T) ℂ) (s_T : Fin L_T → ℂ) (n : Fin L_R → ℂ) :
    (convPointSourceRxMapping (L_R := L_R) rho_R * G_tilde *
        convPointSourceTxMapping (L_T := L_T) rho_T) *ᵥ s_T + n =
      (rho_T * rho_R) • (G_tilde *ᵥ s_T) + n := by
  rw [convPointSourceRxMapping_def, convPointSourceTxMapping_def, Matrix.smul_mul,
    Matrix.one_mul, Matrix.mul_smul, Matrix.mul_one, smul_smul, Matrix.smul_mulVec]

/-- End-to-end **Proposition 3** from `convTxBlockMatrix` and `convRxBlockMatrix` (Eqs. (28)–(32)):
in the `M_e = 1` point-source array model with unit-port transmit scalar current `rho_T` and
nonzero unit-port receive scalar electric field `e_R_scalar`, composing `convRxBlockMatrix`, the
element-indexed channel `G_elem`, and `convTxBlockMatrix` yields
`(rho_T * e_R_scalar⁻¹) • (G_tilde *ᵥ s_T) + n` (recovering `(rho_T * rho_R) • (G_tilde *ᵥ s_T) + n`
when `rho_R = e_R_scalar⁻¹`). -/
theorem prop3_convMIMO_signalModel_of_blockMatrices {L_T L_R : ℕ}
    (rho_T e_R_scalar : ℂ) (he : e_R_scalar ≠ 0)
    (G_tilde : Matrix (Fin L_R) (Fin L_T) ℂ)
    (s_T : Fin L_T → ℂ) (n : Fin L_R → ℂ) :
    let eT := Equiv.uniqueProd (Fin 1) (α := Fin L_T)
    let eR := Equiv.uniqueProd (Fin 1) (α := Fin L_R)
    let G_elem : Matrix (Fin 1 × Fin L_R) (Fin 1 × Fin L_T) ℂ :=
      Matrix.reindex eR.symm eT.symm G_tilde
    (convRxBlockMatrix (L_R := L_R) (fun _ : Fin 1 ↦ e_R_scalar) * G_elem *
        convTxBlockMatrix (L_T := L_T) (fun _ : Fin 1 ↦ rho_T)) *ᵥ s_T + n =
      (rho_T * e_R_scalar⁻¹) • (G_tilde *ᵥ s_T) + n := by
  intro eT eR G_elem
  obtain ⟨hT_spec, hR_spec⟩ := prop3_convPointSource_specialization (L_T := L_T) (L_R := L_R)
    rho_T e_R_scalar he
  have hTx :
      convTxBlockMatrix (L_T := L_T) (fun _ : Fin 1 ↦ rho_T) =
        Matrix.reindex eT.symm (Equiv.refl (Fin L_T)) (convPointSourceTxMapping rho_T) := by
    rw [← hT_spec]
    ext ⟨k, l⟩ l'
    obtain rfl : k = 0 := Subsingleton.elim k 0
    simp [eT, Matrix.reindex_apply, Matrix.submatrix_apply]
  have hRx :
      convRxBlockMatrix (L_R := L_R) (fun _ : Fin 1 ↦ e_R_scalar) =
        Matrix.reindex (Equiv.refl (Fin L_R)) eR.symm (convPointSourceRxMapping e_R_scalar⁻¹) := by
    rw [← hR_spec]
    ext l ⟨k, l'⟩
    obtain rfl : k = 0 := Subsingleton.elim k 0
    simp [eR, Matrix.reindex_apply, Matrix.submatrix_apply]
  have hprod :
      convRxBlockMatrix (L_R := L_R) (fun _ : Fin 1 ↦ e_R_scalar) * G_elem *
          convTxBlockMatrix (L_T := L_T) (fun _ : Fin 1 ↦ rho_T) =
        convPointSourceRxMapping (L_R := L_R) e_R_scalar⁻¹ * G_tilde *
          convPointSourceTxMapping (L_T := L_T) rho_T := by
    rw [hRx, hTx, reindex_mul_reindex (Equiv.refl (Fin L_R)) eR.symm eT.symm,
      reindex_mul_reindex (Equiv.refl (Fin L_R)) eT.symm (Equiv.refl (Fin L_T))]
    ext i j
    simp [Matrix.reindex_apply, Matrix.submatrix_apply]
  rw [hprod]
  exact prop3_convMIMO_signalModel rho_T e_R_scalar⁻¹ G_tilde s_T n

/-- End-to-end **Proposition 3** directly from `cmaSignalModel` (Eqs. (15) and (28)–(32)): for
single-mode uncoupled CMA transmit and receive arrays with unit-norm receive polarization profile
`u_R` (`∑ k, star (u_R k) * u_R k = 1`), transmit scalar gain `rho_T` (`j_hat = rho_T • u_T`),
nonzero receive scalar field `e_R_scalar` (`e_hat = e_R_scalar • u_R`), and element-to-element
coupling `G_tilde i j = ∑ k, ∑ k', star (u_R k) * G (e_mesh_R (k, i)) (e_mesh_T (k', j)) * u_T k'`,
`cmaSignalModel G J_T lam_T V_T E_R lam_R V_R s_T n` reduces to
`(rho_T * e_R_scalar⁻¹) • (G_tilde *ᵥ s_T) + n`. -/
theorem prop3_cmaSignalModel_pointSource {N_T N_R N_eT N_eR n_T L_T L_R : ℕ}
    (G : Matrix (Fin (3 * N_R)) (Fin (3 * N_T)) ℂ)
    (J_T : Matrix (Fin (3 * N_T)) (Fin n_T) ℂ)
    (lam_T : Fin n_T → ℝ)
    (V_T : Matrix (Fin n_T) (Fin L_T) ℂ)
    (E_R : Matrix (Fin (3 * N_R)) (Fin L_R) ℂ)
    (lam_R : Fin L_R → ℝ)
    (V_R : Matrix (Fin L_R) (Fin L_R) ℂ)
    (e_mesh_T : Fin (3 * N_eT) × Fin L_T ≃ Fin (3 * N_T))
    (e_mesh_R : Fin (3 * N_eR) × Fin L_R ≃ Fin (3 * N_R))
    (E_elem : Matrix (Fin (3 * N_eR)) (Fin 1) ℂ)
    (lam_elem : Fin 1 → ℝ)
    (v_elem : Fin 1 → ℂ)
    (u_T : Fin (3 * N_eT) → ℂ)
    (u_R : Fin (3 * N_eR) → ℂ)
    (rho_T e_R_scalar : ℂ)
    (G_tilde : Matrix (Fin L_R) (Fin L_T) ℂ)
    (s_T : Fin L_T → ℂ) (n : Fin L_R → ℂ)
    (hv : v_elem 0 ≠ 0)
    (he : e_R_scalar ≠ 0)
    (hu_R : ∑ k : Fin (3 * N_eR), star (u_R k) * u_R k = 1)
    (hTx : ∀ (s : Fin L_T → ℂ) (k : Fin (3 * N_eT)) (j : Fin L_T),
      (txMapping J_T lam_T V_T *ᵥ s) (e_mesh_T (k, j)) = s j * (rho_T * u_T k))
    (hE : ∀ (k : Fin (3 * N_eR)) (l l' : Fin L_R),
      E_R (e_mesh_R (k, l)) l' = if l = l' then E_elem k 0 else 0)
    (hlam : ∀ l : Fin L_R, lam_R l = lam_elem 0)
    (hV : ∀ l l' : Fin L_R, V_R l l' = if l = l' then v_elem 0 else 0)
    (hident_R :
      (E_elem * Matrix.diagonal (modalSignificanceVec lam_elem)) *ᵥ v_elem = e_R_scalar • u_R)
    (hG_tilde : ∀ (i : Fin L_R) (j : Fin L_T),
      G_tilde i j =
        ∑ k : Fin (3 * N_eR), ∑ k' : Fin (3 * N_eT),
          star (u_R k) * G (e_mesh_R (k, i)) (e_mesh_T (k', j)) * u_T k') :
    cmaSignalModel G J_T lam_T V_T E_R lam_R V_R s_T n =
      (rho_T * e_R_scalar⁻¹) • (G_tilde *ᵥ s_T) + n := by
  have hRx_eq := lemma3_convRxMapping_of_cmaElements E_R lam_R V_R e_mesh_R E_elem lam_elem
    v_elem (e_R_scalar • u_R) hv hE hlam hV hident_R
  have he_hat_norm :
      ∑ k : Fin (3 * N_eR), star ((e_R_scalar • u_R) k) * (e_R_scalar • u_R) k =
        star e_R_scalar * e_R_scalar := by
    have hterm : ∀ k : Fin (3 * N_eR),
        star ((e_R_scalar • u_R) k) * (e_R_scalar • u_R) k =
          (star e_R_scalar * e_R_scalar) * (star (u_R k) * u_R k) := by
      intro k
      simp only [Pi.smul_apply, smul_eq_mul, star_mul']
      ring
    simp_rw [hterm, ← Finset.mul_sum, hu_R, mul_one]
  have he_hat_ne : e_R_scalar • u_R ≠ 0 := by
    intro h0
    have hnorm := he_hat_norm
    rw [h0] at hnorm
    simp only [Pi.zero_apply, star_zero, zero_mul, Finset.sum_const_zero] at hnorm
    exact mul_ne_zero (star_ne_zero.mpr he) he hnorm.symm
  obtain ⟨_, _, hmul⟩ :=
    lemma3_convRxBlockMatrix_mulVec_of_ne_zero (L_R := L_R) he_hat_ne
  rw [cmaSignalModel_eq_rxMapping_channel_txMapping, hRx_eq]
  congr 1
  ext i
  set e_imp : Fin (3 * N_R) → ℂ := G *ᵥ (txMapping J_T lam_T V_T *ᵥ s_T)
  have hre_mul :
      (Matrix.reindex (Equiv.refl (Fin L_R)) e_mesh_R
          (convRxBlockMatrix (e_R_scalar • u_R)) *ᵥ e_imp) i =
        (convRxBlockMatrix (L_R := L_R) (e_R_scalar • u_R) *ᵥ (e_imp ∘ e_mesh_R)) i := by
    simp only [Matrix.mulVec, dotProduct, Matrix.reindex_apply, Matrix.submatrix_apply,
      Equiv.refl_symm, Equiv.refl_apply, Function.comp_apply]
    refine (e_mesh_R.sum_comp (fun idx ↦
      convRxBlockMatrix (e_R_scalar • u_R) i (e_mesh_R.symm idx) * e_imp idx)).symm.trans ?_
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [e_mesh_R.symm_apply_apply]
  rw [hre_mul, hmul, he_hat_norm]
  have he_imp_loc : ∀ k : Fin (3 * N_eR),
      e_imp (e_mesh_R (k, i)) =
        ∑ j : Fin L_T, ∑ k' : Fin (3 * N_eT),
          rho_T * G (e_mesh_R (k, i)) (e_mesh_T (k', j)) * u_T k' * s_T j := by
    intro k
    have hsum : e_imp (e_mesh_R (k, i)) =
        ∑ p : Fin (3 * N_eT) × Fin L_T,
          G (e_mesh_R (k, i)) (e_mesh_T p) *
            (txMapping J_T lam_T V_T *ᵥ s_T) (e_mesh_T p) := by
      simp only [e_imp, Matrix.mulVec, dotProduct]
      exact (e_mesh_T.sum_comp (fun idx ↦
        G (e_mesh_R (k, i)) idx * (txMapping J_T lam_T V_T *ᵥ s_T) idx)).symm
    rw [hsum, Fintype.sum_prod_type, Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    refine Finset.sum_congr rfl fun k' _ ↦ ?_
    rw [hTx s_T k' j]
    ring
  have hnum :
      (∑ k : Fin (3 * N_eR), star ((e_R_scalar • u_R) k) * (e_imp ∘ e_mesh_R) (k, i)) =
        star e_R_scalar * rho_T * (G_tilde *ᵥ s_T) i := by
    calc (∑ k : Fin (3 * N_eR), star ((e_R_scalar • u_R) k) * (e_imp ∘ e_mesh_R) (k, i))
        = ∑ k : Fin (3 * N_eR),
            ∑ j : Fin L_T, ∑ k' : Fin (3 * N_eT),
              (star e_R_scalar * rho_T) *
                (star (u_R k) * G (e_mesh_R (k, i)) (e_mesh_T (k', j)) * u_T k' * s_T j) := by
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          simp only [Function.comp_apply, Pi.smul_apply, smul_eq_mul, star_mul', he_imp_loc k,
            Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          refine Finset.sum_congr rfl fun k' _ ↦ ?_
          ring
      _ = (star e_R_scalar * rho_T) *
            ∑ j : Fin L_T,
              (∑ k : Fin (3 * N_eR), ∑ k' : Fin (3 * N_eT),
                star (u_R k) * G (e_mesh_R (k, i)) (e_mesh_T (k', j)) * u_T k') * s_T j := by
          rw [Finset.mul_sum, Finset.sum_comm]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          conv_rhs => rw [Finset.sum_mul, Finset.mul_sum]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          conv_rhs => rw [Finset.sum_mul, Finset.mul_sum]
      _ = star e_R_scalar * rho_T * (G_tilde *ᵥ s_T) i := by
          congr 1
          simp only [Matrix.mulVec, dotProduct]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [hG_tilde i j]
  rw [hnum]
  simp only [Pi.smul_apply, smul_eq_mul]
  have hstar_ne : star e_R_scalar ≠ 0 := star_ne_zero.mpr he
  field_simp [he, hstar_ne]

/-- **Proposition 3 (rank / DoF preservation)** (Section III-C): when both point-source element
gains `rho_T` and `rho_R` are nonzero, the conventional MIMO equivalent channel
`convPointSourceRxMapping rho_R * G_tilde * convPointSourceTxMapping rho_T` preserves the rank
of the point-to-point channel matrix `G_tilde`. -/
theorem prop3_convMIMO_rank_eq {L_T L_R : ℕ} (rho_T rho_R : ℂ)
    (hT : rho_T ≠ 0) (hR : rho_R ≠ 0)
    (G_tilde : Matrix (Fin L_R) (Fin L_T) ℂ) :
    (convPointSourceRxMapping (L_R := L_R) rho_R * G_tilde *
        convPointSourceTxMapping (L_T := L_T) rho_T).rank =
      G_tilde.rank := by
  set c : ℂ := rho_T * rho_R
  have hc : c ≠ 0 := mul_ne_zero hT hR
  have hmat :
      convPointSourceRxMapping (L_R := L_R) rho_R * G_tilde *
          convPointSourceTxMapping (L_T := L_T) rho_T =
        c • G_tilde := by
    rw [convPointSourceRxMapping_def, convPointSourceTxMapping_def, Matrix.smul_mul,
      Matrix.one_mul, Matrix.mul_smul, Matrix.mul_one, smul_smul]
  rw [hmat]
  refine le_antisymm ?_ ?_
  · have h1 : c • G_tilde = (c • (1 : Matrix (Fin L_R) (Fin L_R) ℂ)) * G_tilde := by
      rw [Matrix.smul_mul, Matrix.one_mul]
    rw [h1]
    exact Matrix.rank_mul_le_right _ _
  · have h2 : G_tilde = (c⁻¹ • (1 : Matrix (Fin L_R) (Fin L_R) ℂ)) * (c • G_tilde) := by
      rw [Matrix.smul_mul, Matrix.one_mul, smul_smul, inv_mul_cancel₀ hc, one_smul]
    conv_lhs => rw [h2]
    exact Matrix.rank_mul_le_right _ _

end Papers.arxiv_2601_10576
