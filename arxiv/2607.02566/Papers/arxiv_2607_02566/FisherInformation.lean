module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chakshu Baweja, "Earth-baseline VLBI
   restores the observability of a lunar surface station in joint orbit-and-clock
   determination", arXiv:2607.02566 (v1), https://arxiv.org/abs/2607.02566. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.Loewner.Basic
public import PaperLib.Analysis.Matrix.PseudoinverseOrder
public import TauCeti.LinearAlgebra.Matrix.PosSemidef

import TauCeti.LinearAlgebra.Matrix.Rank
import TauCeti.Topology.Instances.Matrix

/-!
# Gaussian Fisher Information, Observability, and Restore-vs-Sharpen CRLB Monotonicity

This module formalizes the Fisher information matrix, additive rank-one decomposition,
null-space observability criterion, linear unbiased Cramér–Rao bound, and Loewner monotonicity
under observation augmentation from Section 3 (`sections/02b-theory.tex`) of `arXiv:2607.02566v1`.

## Main declarations

* `Papers.«arxiv-2607.02566».fisherMatrix`: Gaussian Fisher information matrix
  `M = Hᵀ * diagonal w * H`, with `fisherMatrix_eq_sum_rankOne` expressing the additive
  rank-one outer-product decomposition `∑ i, w i • vecMulVec (H i) (H i)`.
* `Papers.«arxiv-2607.02566».posSemidef_fisherMatrix`,
  `Papers.«arxiv-2607.02566».ker_fisherMatrix_eq_ker`: positive semidefiniteness for nonnegative
  weights and kernel identity `ker M = ker H` for strictly positive weights.
* `Papers.«arxiv-2607.02566».IsObservableDir`, `Papers.«arxiv-2607.02566».IsBlockObservable`:
  observability of a linear functional or coordinate block (`c ⊥ ker M`, equivalently
  `c ∈ range M`), together with `exists_linearUnbiased_iff_isObservableDir`, the Gauss–Markov /
  Cramér–Rao lower bound `crlb_le_variance_of_linearUnbiased`, and exact weighted-least-squares
  attainment `crlb_attained_by_weightedLeastSquares`.
* `Papers.«arxiv-2607.02566».fisherMatrix_append`,
  `Papers.«arxiv-2607.02566».isObservableDir_restore_of_append`,
  `Papers.«arxiv-2607.02566».crlb_sharpen_of_posSemidef_le`,
  `Papers.«arxiv-2607.02566».inv_le_inv_of_append_posDef`: the restore-versus-sharpen
  observability dichotomy under adding new measurement blocks.

## Source correspondence

* `sections/02b-theory.tex`, Eq. `\eqref{eq:fim}` (`\label{eq:fim}`): `fisherMatrix`,
  `fisherMatrix_eq_sum_rankOne`, `posSemidef_fisherMatrix`, `ker_fisherMatrix_eq_ker`.
* `sections/02b-theory.tex`, §3.1 & §3.5 (`\label{sec:theory}`): `IsObservableDir`,
  `isObservableDir_iff_mem_range`, `exists_linearUnbiased_iff_isObservableDir`,
  `crlb_le_variance_of_linearUnbiased`, `crlb_attained_by_weightedLeastSquares`,
  `IsBlockObservable`.
* `sections/02b-theory.tex`, §3.3 & Table 1 (`\label{tab:restore}`): `fisherMatrix_append`,
  `ker_add_of_posSemidef`, `isObservableDir_restore_of_append`,
  `crlb_sharpen_of_posSemidef_le`, `pinv_le_pinv_of_append_ker_eq`,
  `inv_le_inv_of_append_posDef`.
* `sections/02-methodology.tex`, §2.3 & `sections/04-results.tex`, §4.2 (information vs.
  observation count): `fisherMatrix_le_of_le`, `crlb_antitone_of_weights`,
  `crlb_append_weight_ge_div`, `tendsto_crlb_append_weight_atTop`,
  `tendsto_crlb_append_weight_posDef`.
-/

@[expose] public section

noncomputable section

open Matrix
open scoped MatrixOrder Topology

namespace Papers.arxiv_2607_02566

/-! ### 1. Gaussian Fisher Information Matrix and Rank-One Additivity -/

section FisherMatrix

variable {ι σ : Type*} [Fintype ι]

/-- The Gaussian Fisher information matrix `M = Hᵀ * W * H` for Jacobian `H : Matrix ι σ ℝ`
and diagonal observation weights `w : ι → ℝ` (`w i = σᵢ⁻²`). -/
def fisherMatrix (H : Matrix ι σ ℝ) (w : ι → ℝ) : Matrix σ σ ℝ :=
  Matrix.of fun j k ↦ ∑ i : ι, w i * H i j * H i k

/-- Matrix-product form `fisherMatrix H w = Hᵀ * diagonal w * H`. -/
theorem fisherMatrix_def [DecidableEq ι] (H : Matrix ι σ ℝ) (w : ι → ℝ) :
    fisherMatrix H w = Hᵀ * Matrix.diagonal w * H := by
  ext j k
  rw [fisherMatrix, Matrix.of_apply, Matrix.mul_assoc, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Matrix.transpose_apply, Matrix.diagonal_mul]
  ring

/-- Entrywise expansion of `fisherMatrix H w`. -/
@[simp, grind =]
theorem fisherMatrix_apply (H : Matrix ι σ ℝ) (w : ι → ℝ) (j k : σ) :
    fisherMatrix H w j k = ∑ i : ι, w i * H i j * H i k := rfl

/-- Additive outer-product decomposition of the Fisher information matrix:
`M = ∑ i, w i • vecMulVec (H i) (H i)`. -/
theorem fisherMatrix_eq_sum_rankOne (H : Matrix ι σ ℝ) (w : ι → ℝ) :
    fisherMatrix H w = ∑ i : ι, w i • Matrix.vecMulVec (H i) (H i) := by
  ext j k
  rw [fisherMatrix_apply, Matrix.sum_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [Matrix.smul_apply, Matrix.vecMulVec_apply, smul_eq_mul]
  ring

/-- The Fisher information matrix is symmetric (`IsHermitian` over `ℝ`). -/
theorem isHermitian_fisherMatrix (H : Matrix ι σ ℝ) (w : ι → ℝ) :
    (fisherMatrix H w).IsHermitian := by
  refine Matrix.IsHermitian.ext fun j k ↦ ?_
  simp only [star_trivial, fisherMatrix_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  ring

/-- For nonnegative weights `∀ i, 0 ≤ w i`, `fisherMatrix H w` is positive semidefinite. -/
theorem posSemidef_fisherMatrix (H : Matrix ι σ ℝ) {w : ι → ℝ}
    (hw : ∀ i, 0 ≤ w i) : (fisherMatrix H w).PosSemidef := by
  rw [fisherMatrix_eq_sum_rankOne]
  refine Finset.sum_induction (fun i ↦ w i • Matrix.vecMulVec (H i) (H i))
    Matrix.PosSemidef (fun _ _ hA hB ↦ hA.add hB) Matrix.PosSemidef.zero fun i _ ↦ ?_
  have hrank (i : ι) : (Matrix.vecMulVec (H i) (H i)).PosSemidef := by
    have heq : Matrix.vecMulVec (H i) (H i) = fun a b ↦ star (H i a) * H i b := by
      ext a b
      simp [Matrix.vecMulVec_apply]
    rw [heq]
    exact TauCeti.posSemidef_rankOne (R := ℝ) (H i)
  exact (hrank i).smul (hw i)

/-- Stacking two measurement blocks `(H₁, w₁)` and `(H₂, w₂)` adds their Fisher information
matrices. -/
theorem fisherMatrix_append {ι₂ : Type*} [Fintype ι₂]
    (H₁ : Matrix ι σ ℝ) (w₁ : ι → ℝ) (H₂ : Matrix ι₂ σ ℝ) (w₂ : ι₂ → ℝ) :
    fisherMatrix (Matrix.fromRows H₁ H₂) (Sum.elim w₁ w₂) =
      fisherMatrix H₁ w₁ + fisherMatrix H₂ w₂ := by
  ext j k
  simp only [fisherMatrix_apply, Matrix.add_apply, Fintype.sum_sum_type, Matrix.fromRows_apply_inl,
    Matrix.fromRows_apply_inr, Sum.elim_inl, Sum.elim_inr]

/-- Monotonicity of the Fisher information matrix in the weights at fixed Jacobian `H`:
if `∀ i, w₁ i ≤ w₂ i`, then `fisherMatrix H w₁ ≤ fisherMatrix H w₂` in Loewner order. -/
theorem fisherMatrix_le_of_le (H : Matrix ι σ ℝ) {w₁ w₂ : ι → ℝ} (hle : ∀ i, w₁ i ≤ w₂ i) :
    fisherMatrix H w₁ ≤ fisherMatrix H w₂ := by
  rw [Matrix.le_iff]
  have hsub : fisherMatrix H w₂ - fisherMatrix H w₁ = fisherMatrix H (fun i ↦ w₂ i - w₁ i) := by
    ext j k
    simp only [Matrix.sub_apply, fisherMatrix_apply, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    ring
  rw [hsub]
  exact posSemidef_fisherMatrix H fun i ↦ sub_nonneg.mpr (hle i)

section Square

variable [Fintype σ]

/-- The quadratic form `v ⬝ᵥ fisherMatrix H w *ᵥ v` equals `∑ i, w i * (H *ᵥ v) i ^ 2`. -/
theorem dotProduct_mulVec_fisherMatrix (H : Matrix ι σ ℝ) (w : ι → ℝ)
    (v : σ → ℝ) :
    v ⬝ᵥ (fisherMatrix H w *ᵥ v) = ∑ i : ι, w i * (H *ᵥ v) i ^ 2 := by
  classical
  calc v ⬝ᵥ (fisherMatrix H w *ᵥ v)
      = v ⬝ᵥ ((Hᵀ * (Matrix.diagonal w * H)) *ᵥ v) := by
          rw [fisherMatrix_def, Matrix.mul_assoc]
    _ = v ⬝ᵥ (Hᵀ *ᵥ (Matrix.diagonal w *ᵥ (H *ᵥ v))) := by
          rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
    _ = (H *ᵥ v) ⬝ᵥ (Matrix.diagonal w *ᵥ (H *ᵥ v)) := by
          rw [Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
    _ = ∑ i : ι, w i * (H *ᵥ v) i ^ 2 := by
          simp only [dotProduct, Matrix.mulVec_diagonal]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          ring

/-- Under strictly positive weights `∀ i, 0 < w i`, a vector `v` lies in `ker M` iff
`H *ᵥ v = 0`. -/
theorem fisherMatrix_mulVec_eq_zero_iff (H : Matrix ι σ ℝ) {w : ι → ℝ}
    (hw : ∀ i, 0 < w i) (v : σ → ℝ) :
    fisherMatrix H w *ᵥ v = 0 ↔ H *ᵥ v = 0 := by
  classical
  constructor
  · intro hv
    have hq : ∑ i : ι, w i * (H *ᵥ v) i ^ 2 = 0 := by
      rw [← dotProduct_mulVec_fisherMatrix, hv, dotProduct_zero]
    have hterm : ∀ i ∈ Finset.univ, w i * (H *ᵥ v) i ^ 2 = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦ mul_nonneg (hw i).le (sq_nonneg _)).mp hq
    ext i
    have hi : w i * (H *ᵥ v) i ^ 2 = 0 := hterm i (Finset.mem_univ i)
    rcases mul_eq_zero.mp hi with hw0 | hsq0
    · exact absurd hw0 (hw i).ne'
    · exact sq_eq_zero_iff.mp hsq0
  · intro hv
    rw [fisherMatrix_def, Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hv,
      Matrix.mulVec_zero, Matrix.mulVec_zero]

/-- Under strictly positive weights `∀ i, 0 < w i`, `ker (fisherMatrix H w) = ker H`. -/
theorem ker_fisherMatrix_eq_ker (H : Matrix ι σ ℝ) {w : ι → ℝ}
    (hw : ∀ i, 0 < w i) :
    LinearMap.ker (fisherMatrix H w).mulVecLin = LinearMap.ker H.mulVecLin := by
  ext v
  simp only [LinearMap.mem_ker, Matrix.mulVecLin_apply]
  exact fisherMatrix_mulVec_eq_zero_iff H hw v

end Square

end FisherMatrix

/-! ### 2. Observability, Linear Unbiased CRLB, and Restore-vs-Sharpen Monotonicity -/

section Observability

variable {σ : Type*} [Fintype σ]

/-- A linear functional `c : σ → ℝ` is observable with respect to an information matrix
`M : Matrix σ σ ℝ` when `c` is orthogonal to `ker M`. -/
def IsObservableDir (M : Matrix σ σ ℝ) (c : σ → ℝ) : Prop :=
  ∀ v : σ → ℝ, M *ᵥ v = 0 → c ⬝ᵥ v = 0

/-- Definitional unfolding of `IsObservableDir`. -/
theorem isObservableDir_def (M : Matrix σ σ ℝ) (c : σ → ℝ) :
    IsObservableDir M c = (∀ v : σ → ℝ, M *ᵥ v = 0 → c ⬝ᵥ v = 0) := rfl

/-- Characterization of `IsObservableDir M c`. -/
@[simp, grind =]
theorem isObservableDir_iff (M : Matrix σ σ ℝ) (c : σ → ℝ) :
    IsObservableDir M c ↔ ∀ v : σ → ℝ, M *ᵥ v = 0 → c ⬝ᵥ v = 0 := Iff.rfl

/-- Negation characterization: `c` is unobservable iff `ker M` contains a vector `v` with
`c ⬝ᵥ v ≠ 0`. -/
theorem not_isObservableDir_iff_exists_ker (M : Matrix σ σ ℝ) (c : σ → ℝ) :
    ¬ IsObservableDir M c ↔ ∃ v : σ → ℝ, M *ᵥ v = 0 ∧ c ⬝ᵥ v ≠ 0 := by
  simp only [isObservableDir_iff, not_forall, exists_prop]

/-- A symmetric information matrix `M` observes `c` iff `c` lies in the range of `M`. -/
theorem isObservableDir_iff_mem_range {M : Matrix σ σ ℝ} (hM : M.IsHermitian) (c : σ → ℝ) :
    IsObservableDir M c ↔ c ∈ LinearMap.range M.mulVecLin := by
  classical
  have hcompl := M.isCompl_ker_mulVecLin_range_mulVecLin_conjTranspose
  have hM' : Mᴴ = M := hM.eq
  have hMT : Mᵀ = M := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using hM'
  rw [hM'] at hcompl
  constructor
  · intro hobs
    have hsum : c ∈ LinearMap.ker M.mulVecLin ⊔ LinearMap.range M.mulVecLin := by
      rw [hcompl.sup_eq_top]; exact Submodule.mem_top
    rcases Submodule.mem_sup.mp hsum with ⟨k, hk, r, hr, hkr⟩
    have hkc : k ⬝ᵥ c = 0 := by
      rw [dotProduct_comm]
      exact hobs k (by simpa [LinearMap.mem_ker] using hk)
    obtain ⟨y, hy⟩ := hr
    have hk_zero : M *ᵥ k = 0 := by simpa [LinearMap.mem_ker] using hk
    have hkr_dot : k ⬝ᵥ r = 0 := by
      rw [← hy, Matrix.mulVecLin_apply, dotProduct_mulVec,
        show k ᵥ* M = M *ᵥ k from by rw [← Matrix.mulVec_transpose, hMT],
        hk_zero, zero_dotProduct]
    have hkk : k ⬝ᵥ k = 0 := by
      have hk1 : k ⬝ᵥ (k + r) = k ⬝ᵥ c := by rw [hkr]
      rw [dotProduct_add, hkr_dot, add_zero, hkc] at hk1
      exact hk1
    have hk0 : k = 0 := by
      ext i
      have hterm := (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ mul_self_nonneg (k j)).mp hkk
        i (Finset.mem_univ i)
      exact mul_self_eq_zero.mp hterm
    rw [← hkr, hk0, zero_add]
    exact ⟨y, hy⟩
  · rintro ⟨y, hy⟩ v hv
    rw [← hy, Matrix.mulVecLin_apply, dotProduct_comm, dotProduct_mulVec,
      show v ᵥ* M = M *ᵥ v from by rw [← Matrix.mulVec_transpose, hMT],
      hv, zero_dotProduct]

/-- When `M.PosDef`, every linear functional `c : σ → ℝ` is observable. -/
theorem isObservableDir_of_posDef {M : Matrix σ σ ℝ} (hM : M.PosDef) (c : σ → ℝ) :
    IsObservableDir M c := by
  intro v hv
  have hv0 : v = 0 := by
    by_contra hne
    have hpos := hM.dotProduct_mulVec_pos hne
    rw [hv, dotProduct_zero] at hpos
    exact lt_irrefl 0 hpos
  rw [hv0, dotProduct_zero]

/-- Every linear functional `c = Hᵀ *ᵥ a` lies in `IsObservableDir (fisherMatrix H w) c` when
weights are positive; conversely, for a linear model `y = H x + n`, a linear unbiased estimator
`L : ι → ℝ` (`Hᵀ *ᵥ L = c`) exists iff `c` is observable under `M = Hᵀ * W * H` (`∀ i, 0 < w i`). -/
theorem exists_linearUnbiased_iff_isObservableDir {ι : Type*} [Fintype ι]
    (H : Matrix ι σ ℝ) {w : ι → ℝ} (hw : ∀ i, 0 < w i) (c : σ → ℝ) :
    (∃ L : ι → ℝ, Hᵀ *ᵥ L = c) ↔ IsObservableDir (fisherMatrix H w) c := by
  have hcompl := H.isCompl_ker_mulVecLin_range_mulVecLin_conjTranspose
  have hH' : Hᴴ = Hᵀ := by ext i j; simp
  rw [hH'] at hcompl
  constructor
  · rintro ⟨L, rfl⟩ v hv
    have hHv : H *ᵥ v = 0 := (fisherMatrix_mulVec_eq_zero_iff H hw v).mp hv
    rw [dotProduct_comm, dotProduct_mulVec, vecMul_transpose, hHv, zero_dotProduct]
  · intro hobs
    have hsum : c ∈ LinearMap.ker H.mulVecLin ⊔ LinearMap.range Hᵀ.mulVecLin := by
      rw [hcompl.sup_eq_top]; exact Submodule.mem_top
    rcases Submodule.mem_sup.mp hsum with ⟨k, hk, r, hr, hkr⟩
    have hMk : fisherMatrix H w *ᵥ k = 0 :=
      (fisherMatrix_mulVec_eq_zero_iff H hw k).mpr (LinearMap.mem_ker.mp hk)
    have hkc : k ⬝ᵥ c = 0 := by rw [dotProduct_comm]; exact hobs k hMk
    obtain ⟨L, hL⟩ := hr
    have hk_zero : H *ᵥ k = 0 := by simpa [LinearMap.mem_ker] using hk
    have hkr_dot : k ⬝ᵥ r = 0 := by
      rw [← hL, mulVecLin_apply, dotProduct_mulVec, vecMul_transpose, hk_zero, zero_dotProduct]
    have hkk : k ⬝ᵥ k = 0 := by
      have hk1 : k ⬝ᵥ (k + r) = k ⬝ᵥ c := by rw [hkr]
      rw [dotProduct_add, hkr_dot, add_zero, hkc] at hk1
      exact hk1
    have hk0 : k = 0 := by
      ext i
      have hterm := (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ mul_self_nonneg (k j)).mp hkk
        i (Finset.mem_univ i)
      exact mul_self_eq_zero.mp hterm
    refine ⟨L, ?_⟩
    rw [← hkr, hk0, zero_add]
    exact hL

/-- **Linear Cramér–Rao / Gauss–Markov inequality**: for positive weights `w i = (σᵢ²)⁻¹`
(`∀ i, 0 < w i`) and any linear unbiased estimator `L : ι → ℝ` (`Hᵀ *ᵥ L = c`) of `c`,
the estimator variance `∑ i, (w i)⁻¹ * (L i) ^ 2` is bounded below by `c ⬝ᵥ (M.pinv *ᵥ c)`
where `M = fisherMatrix H w`. -/
theorem crlb_le_variance_of_linearUnbiased {ι : Type*} [Fintype ι]
    (H : Matrix ι σ ℝ) {w : ι → ℝ} (hw : ∀ i, 0 < w i) {c : σ → ℝ} {L : ι → ℝ}
    (hunbiased : Hᵀ *ᵥ L = c) :
    c ⬝ᵥ ((fisherMatrix H w).pinv *ᵥ c) ≤ ∑ i : ι, (w i)⁻¹ * L i ^ 2 := by
  classical
  let M := fisherMatrix H w
  have hM_herm : M.IsHermitian := isHermitian_fisherMatrix H w
  have hobs : IsObservableDir M c :=
    (exists_linearUnbiased_iff_isObservableDir H hw c).mp ⟨L, hunbiased⟩
  obtain ⟨z, hz⟩ := (isObservableDir_iff_mem_range hM_herm c).mp hobs
  have hMz : M *ᵥ z = c := hz
  have hx : M *ᵥ (M.pinv *ᵥ c) = c := by
    rw [← hMz, mulVec_mulVec, mulVec_mulVec, Matrix.mul_pinv_mul_self M]
  let x := M.pinv *ᵥ c
  let r : ι → ℝ := fun i ↦ (w i)⁻¹ * L i - (H *ᵥ x) i
  have hdot_r : ∑ i : ι, w i * (r i) ^ 2 ≥ 0 :=
    Finset.sum_nonneg fun i _ ↦ mul_nonneg (hw i).le (sq_nonneg _)
  have hcross : ∑ i : ι, L i * (H *ᵥ x) i = c ⬝ᵥ x := by
    calc ∑ i : ι, L i * (H *ᵥ x) i
        = L ⬝ᵥ (H *ᵥ x) := rfl
      _ = (L ᵥ* H) ⬝ᵥ x := by rw [Matrix.dotProduct_mulVec]
      _ = (Hᵀ *ᵥ L) ⬝ᵥ x := by rw [← Matrix.mulVec_transpose]
      _ = c ⬝ᵥ x := by rw [hunbiased]
  have hxMx : x ⬝ᵥ (M *ᵥ x) = c ⬝ᵥ x := by
    rw [hx, dotProduct_comm]
  have hexpand : ∑ i : ι, w i * (r i) ^ 2 =
      ∑ i : ι, (w i)⁻¹ * L i ^ 2 - c ⬝ᵥ x := by
    have hterm : ∀ i : ι, w i * r i ^ 2 =
        (w i)⁻¹ * L i ^ 2 - 2 * (L i * (H *ᵥ x) i) + w i * (H *ᵥ x) i ^ 2 := by
      intro i
      dsimp only [r]
      have hne : w i ≠ 0 := (hw i).ne'
      field_simp [hne]
      ring
    simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
    have hquad : ∑ i : ι, w i * (H *ᵥ x) i ^ 2 = c ⬝ᵥ x := by
      rw [← dotProduct_mulVec_fisherMatrix, hxMx]
    rw [hcross, hquad]
    ring
  linarith

/-- **Weighted-least-squares CRLB attainment**: for positive weights `∀ i, 0 < w i` and any
observable linear functional `c` (`IsObservableDir (fisherMatrix H w) c`), the weighted
least-squares estimator weights `L i = w i * (H *ᵥ ((fisherMatrix H w).pinv *ᵥ c)) i` are
unbiased (`Hᵀ *ᵥ L = c`) and attain the Cramér–Rao variance lower bound with equality. -/
theorem crlb_attained_by_weightedLeastSquares {ι : Type*} [Fintype ι]
    (H : Matrix ι σ ℝ) {w : ι → ℝ} (hw : ∀ i, 0 < w i) {c : σ → ℝ}
    (hobs : IsObservableDir (fisherMatrix H w) c) :
    let x : σ → ℝ := (fisherMatrix H w).pinv *ᵥ c
    let L : ι → ℝ := fun i ↦ w i * (H *ᵥ x) i
    Hᵀ *ᵥ L = c ∧
      ∑ i : ι, (w i)⁻¹ * L i ^ 2 = c ⬝ᵥ ((fisherMatrix H w).pinv *ᵥ c) := by
  classical
  let M := fisherMatrix H w
  let x : σ → ℝ := M.pinv *ᵥ c
  let L : ι → ℝ := fun i ↦ w i * (H *ᵥ x) i
  obtain ⟨z, hz⟩ := (isObservableDir_iff_mem_range (isHermitian_fisherMatrix H w) c).mp hobs
  have hMx : M *ᵥ x = c := by
    dsimp only [x, M]
    rw [← hz, mulVecLin_apply, mulVec_mulVec, mulVec_mulVec, Matrix.mul_pinv_mul_self]
  have hL_eq : L = Matrix.diagonal w *ᵥ (H *ᵥ x) := by
    ext i; simp [L, Matrix.mulVec_diagonal]
  have hunb : Hᵀ *ᵥ L = c := by
    calc Hᵀ *ᵥ L
        = Hᵀ *ᵥ (Matrix.diagonal w *ᵥ (H *ᵥ x)) := by rw [hL_eq]
      _ = (Hᵀ * (Matrix.diagonal w * H)) *ᵥ x := by rw [← mulVec_mulVec, ← mulVec_mulVec]
      _ = M *ᵥ x := by rw [← Matrix.mul_assoc, ← fisherMatrix_def]
      _ = c := hMx
  refine ⟨hunb, ?_⟩
  have hvar : ∑ i : ι, (w i)⁻¹ * L i ^ 2 = ∑ i : ι, w i * (H *ᵥ x) i ^ 2 := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    dsimp only [L]
    have hne : w i ≠ 0 := (hw i).ne'
    field_simp [hne]
  rw [hvar, ← dotProduct_mulVec_fisherMatrix]
  change x ⬝ᵥ (M *ᵥ x) = c ⬝ᵥ x
  rw [hMx, dotProduct_comm]

/-- A coordinate block embedded via `ιB → σ` is observable under `M` when every vector in
`ker M` vanishes on the block (equivalently, every coordinate direction of the block is
observable). -/
def IsBlockObservable {ιB : Type*} (embed : ιB → σ) (M : Matrix σ σ ℝ) : Prop :=
  ∀ v : σ → ℝ, M *ᵥ v = 0 → ∀ i : ιB, v (embed i) = 0

/-- Definitional unfolding of `IsBlockObservable`. -/
theorem isBlockObservable_def {ιB : Type*} (embed : ιB → σ) (M : Matrix σ σ ℝ) :
    IsBlockObservable embed M = (∀ v : σ → ℝ, M *ᵥ v = 0 → ∀ i : ιB, v (embed i) = 0) := rfl

/-- Characterization of `IsBlockObservable`. -/
@[simp, grind =]
theorem isBlockObservable_iff {ιB : Type*} (embed : ιB → σ) (M : Matrix σ σ ℝ) :
    IsBlockObservable embed M ↔ ∀ v : σ → ℝ, M *ᵥ v = 0 → ∀ i : ιB, v (embed i) = 0 := Iff.rfl

/-- An injective coordinate block is observable iff every basis direction `Pi.single (embed i) 1`
is observable. -/
theorem isBlockObservable_iff_forall_single [DecidableEq σ] {ιB : Type*} (embed : ιB → σ)
    (M : Matrix σ σ ℝ) :
    IsBlockObservable embed M ↔ ∀ i : ιB, IsObservableDir M (Pi.single (embed i) 1) := by
  have hsingle (a : σ) (v : σ → ℝ) : Pi.single a (1 : ℝ) ⬝ᵥ v = v a := by
    simp [dotProduct, Pi.single_apply]
  constructor
  · intro h i v hv
    rw [hsingle]
    exact h v hv i
  · intro h v hv i
    have hi := h i v hv
    rwa [hsingle] at hi

/-- **Null-space reduction & restoration under observation augmentation**: adding a PSD information
block `M₂` shrinks the kernel (`ker (M₁ + M₂) = ker M₁ ⊓ ker M₂`) and restores observability of
any direction `c` that `ker M₁ ⊓ ker M₂` annihilates. -/
theorem ker_add_of_posSemidef {M₁ M₂ : Matrix σ σ ℝ} (h₁ : M₁.PosSemidef) (h₂ : M₂.PosSemidef) :
    LinearMap.ker (M₁ + M₂).mulVecLin =
      LinearMap.ker M₁.mulVecLin ⊓ LinearMap.ker M₂.mulVecLin := by
  ext v
  simp only [LinearMap.mem_ker, Submodule.mem_inf, Matrix.mulVecLin_apply, Matrix.add_mulVec]
  constructor
  · intro hadd
    have hsub₂ : ((M₁ + M₂) - M₁).PosSemidef := by
      simpa only [add_sub_cancel_left] using h₂
    have hv₁ : M₁ *ᵥ v = 0 :=
      h₁.mulVec_eq_zero_of_posSemidef_sub hsub₂ (by simpa only [Matrix.add_mulVec] using hadd)
    have hv₂ : M₂ *ᵥ v = 0 := by simpa [hv₁] using hadd
    exact ⟨hv₁, hv₂⟩
  · rintro ⟨hv₁, hv₂⟩
    rw [hv₁, hv₂, add_zero]

/-- **Observability restoration**: if adding `M₂` (e.g. Earth-baseline VLBI) eliminates all
directions in `ker M₁` along which `c` has nonzero component, then `c` is observable under
`M₁ + M₂`. -/
theorem isObservableDir_restore_of_append {M₁ M₂ : Matrix σ σ ℝ} (h₁ : M₁.PosSemidef)
    (h₂ : M₂.PosSemidef) {c : σ → ℝ}
    (hkill : ∀ v : σ → ℝ, M₁ *ᵥ v = 0 → M₂ *ᵥ v = 0 → c ⬝ᵥ v = 0) :
    IsObservableDir (M₁ + M₂) c := by
  intro v hv
  have hmem : v ∈ LinearMap.ker (M₁ + M₂).mulVecLin := by
    simpa only [LinearMap.mem_ker, Matrix.mulVecLin_apply] using hv
  rw [ker_add_of_posSemidef h₁ h₂, Submodule.mem_inf, LinearMap.mem_ker, LinearMap.mem_ker,
    Matrix.mulVecLin_apply, Matrix.mulVecLin_apply] at hmem
  exact hkill v hmem.1 hmem.2

/-- **Block observability restoration**: adding `M₂` makes block `embed` observable whenever no
common null vector of `M₁` and `M₂` is supported on `embed`. -/
theorem isBlockObservable_restore_of_append {ιB : Type*} (embed : ιB → σ)
    {M₁ M₂ : Matrix σ σ ℝ} (h₁ : M₁.PosSemidef) (h₂ : M₂.PosSemidef)
    (hkill : ∀ v : σ → ℝ, M₁ *ᵥ v = 0 → M₂ *ᵥ v = 0 → ∀ i : ιB, v (embed i) = 0) :
    IsBlockObservable embed (M₁ + M₂) := by
  intro v hv i
  have hmem : v ∈ LinearMap.ker (M₁ + M₂).mulVecLin := by
    simpa only [LinearMap.mem_ker, Matrix.mulVecLin_apply] using hv
  rw [ker_add_of_posSemidef h₁ h₂, Submodule.mem_inf, LinearMap.mem_ker, LinearMap.mem_ker,
    Matrix.mulVecLin_apply, Matrix.mulVecLin_apply] at hmem
  exact hkill v hmem.1 hmem.2 i

/-- **General CRLB sharpening**: if `0 ≤ C ≤ D` in the Loewner order and `c` is observable under
`C` (`IsObservableDir C c`), then `c` remains observable under `D` and the Cramér–Rao variance
bound can only sharpen (`c ⬝ᵥ D.pinv *ᵥ c ≤ c ⬝ᵥ C.pinv *ᵥ c`), even when `D` also reduces
`ker D ⊊ ker C`. -/
theorem crlb_sharpen_of_posSemidef_le {C D : Matrix σ σ ℝ} (hC : C.PosSemidef)
    (hCD : C ≤ D) {c : σ → ℝ} (hobs : IsObservableDir C c) :
    IsObservableDir D c ∧ c ⬝ᵥ (D.pinv *ᵥ c) ≤ c ⬝ᵥ (C.pinv *ᵥ c) := by
  classical
  have hsub : (D - C).PosSemidef := Matrix.le_iff.mp hCD
  have hD : D.PosSemidef := by
    have hEq : C + (D - C) = D := add_sub_cancel C D
    rw [← hEq]
    exact hC.add hsub
  have hobsD : IsObservableDir D c := fun v hvD ↦
    hobs v (hC.mulVec_eq_zero_of_posSemidef_sub hsub hvD)
  refine ⟨hobsD, ?_⟩
  obtain ⟨zC, hzC⟩ := (isObservableDir_iff_mem_range hC.isHermitian c).mp hobs
  obtain ⟨zD, hzD⟩ := (isObservableDir_iff_mem_range hD.isHermitian c).mp hobsD
  let x : σ → ℝ := C.pinv *ᵥ c
  let y : σ → ℝ := D.pinv *ᵥ c
  have hCx : C *ᵥ x = c := by
    dsimp only [x]
    rw [← hzC, mulVecLin_apply, mulVec_mulVec, mulVec_mulVec, Matrix.mul_pinv_mul_self C]
  have hDy : D *ᵥ y = c := by
    dsimp only [y]
    rw [← hzD, mulVecLin_apply, mulVec_mulVec, mulVec_mulVec, Matrix.mul_pinv_mul_self D]
  have hy_le : y ⬝ᵥ (C *ᵥ y) ≤ y ⬝ᵥ (D *ᵥ y) := by
    have hnonneg : 0 ≤ y ⬝ᵥ ((D - C) *ᵥ y) :=
      (Matrix.posSemidef_iff_dotProduct_mulVec.mp hsub).2 y
    rw [Matrix.sub_mulVec, dotProduct_sub] at hnonneg
    linarith
  have hxy_nonneg : 0 ≤ (x - y) ⬝ᵥ (C *ᵥ (x - y)) :=
    (Matrix.posSemidef_iff_dotProduct_mulVec.mp hC).2 (x - y)
  have hCT : Cᵀ = C := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using hC.isHermitian.eq
  have hxCx : x ⬝ᵥ (C *ᵥ x) = c ⬝ᵥ x := by rw [hCx, dotProduct_comm]
  have hxCy : x ⬝ᵥ (C *ᵥ y) = c ⬝ᵥ y := by
    rw [dotProduct_mulVec, ← hCT, Matrix.vecMul_transpose, hCx]
  have hyCx : y ⬝ᵥ (C *ᵥ x) = c ⬝ᵥ y := by rw [hCx, dotProduct_comm]
  have hyDy : y ⬝ᵥ (D *ᵥ y) = c ⬝ᵥ y := by rw [hDy, dotProduct_comm]
  have hexp : (x - y) ⬝ᵥ (C *ᵥ (x - y)) =
      c ⬝ᵥ x - 2 * (c ⬝ᵥ y) + y ⬝ᵥ (C *ᵥ y) := by
    rw [Matrix.mulVec_sub, dotProduct_sub, sub_dotProduct, sub_dotProduct, hxCx, hxCy, hyCx]
    ring
  linarith

/-- **Information-monotone CRLB at fixed observation set**: holding the Jacobian `H` fixed,
increasing weights `0 ≤ w₁ ≤ w₂` preserves observability and can only tighten the Cramér–Rao
bound. -/
theorem crlb_antitone_of_weights {ι : Type*} [Fintype ι] (H : Matrix ι σ ℝ)
    {w₁ w₂ : ι → ℝ} (hw₁ : ∀ i, 0 ≤ w₁ i) (hle : ∀ i, w₁ i ≤ w₂ i) {c : σ → ℝ}
    (hobs : IsObservableDir (fisherMatrix H w₁) c) :
    IsObservableDir (fisherMatrix H w₂) c ∧
      c ⬝ᵥ ((fisherMatrix H w₂).pinv *ᵥ c) ≤ c ⬝ᵥ ((fisherMatrix H w₁).pinv *ᵥ c) :=
  crlb_sharpen_of_posSemidef_le (posSemidef_fisherMatrix H hw₁) (fisherMatrix_le_of_le H hle) hobs

/-- **Weight-degradation lower bound**: if `v ∈ ker M₁` carries nonzero energy on `c`
(`c ⬝ᵥ v ≠ 0`) and positive energy on `M₂` (`0 < v ⬝ᵥ M₂ *ᵥ v`), then for every `w > 0` making
`c` observable under `M₁ + w • M₂`, the Cramér–Rao variance satisfies
`(c ⬝ᵥ v) ^ 2 / (w * (v ⬝ᵥ M₂ *ᵥ v)) ≤ c ⬝ᵥ ((M₁ + w • M₂).pinv *ᵥ c)`. -/
theorem crlb_append_weight_ge_div {M₁ M₂ : Matrix σ σ ℝ} (h₁ : M₁.PosSemidef)
    (h₂ : M₂.PosSemidef) {c v : σ → ℝ} (hv₁ : M₁ *ᵥ v = 0)
    (hv₂ : 0 < v ⬝ᵥ (M₂ *ᵥ v)) {w : ℝ} (hw : 0 < w) (hobs : IsObservableDir (M₁ + w • M₂) c) :
    (c ⬝ᵥ v) ^ 2 / (w * (v ⬝ᵥ (M₂ *ᵥ v))) ≤ c ⬝ᵥ ((M₁ + w • M₂).pinv *ᵥ c) := by
  classical
  let M : Matrix σ σ ℝ := M₁ + w • M₂
  have hM : M.PosSemidef := h₁.add (h₂.smul hw.le)
  obtain ⟨z, hz⟩ := (isObservableDir_iff_mem_range hM.isHermitian c).mp hobs
  let x : σ → ℝ := M.pinv *ᵥ c
  have hMx : M *ᵥ x = c := by
    dsimp only [x]
    rw [← hz, mulVecLin_apply, mulVec_mulVec, mulVec_mulVec, Matrix.mul_pinv_mul_self M]
  have hM₁T : M₁ᵀ = M₁ := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using h₁.isHermitian.eq
  have hvMx : v ⬝ᵥ (M *ᵥ x) = w * (v ⬝ᵥ (M₂ *ᵥ x)) := by
    have hvM₁x : v ⬝ᵥ (M₁ *ᵥ x) = 0 := by
      rw [dotProduct_mulVec, ← hM₁T, Matrix.vecMul_transpose, hv₁, zero_dotProduct]
    simp only [M, Matrix.add_mulVec, Matrix.smul_mulVec, dotProduct_add, dotProduct_smul,
      smul_eq_mul, hvM₁x, zero_add]
  have hcv : c ⬝ᵥ v = w * (v ⬝ᵥ (M₂ *ᵥ x)) := by
    rw [dotProduct_comm, ← hMx, hvMx]
  let a : ℝ := v ⬝ᵥ (M₂ *ᵥ x)
  let b : ℝ := v ⬝ᵥ (M₂ *ᵥ v)
  have hM₂T : M₂ᵀ = M₂ := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using h₂.isHermitian.eq
  have hxM₂v : x ⬝ᵥ (M₂ *ᵥ v) = a := by
    calc x ⬝ᵥ (M₂ *ᵥ v)
        = (x ᵥ* M₂) ⬝ᵥ v := Matrix.dotProduct_mulVec x M₂ v
      _ = (M₂ᵀ *ᵥ x) ⬝ᵥ v := by rw [Matrix.mulVec_transpose]
      _ = (M₂ *ᵥ x) ⬝ᵥ v := by rw [hM₂T]
      _ = v ⬝ᵥ (M₂ *ᵥ x) := dotProduct_comm _ _
  have hcs : a ^ 2 ≤ b * (x ⬝ᵥ (M₂ *ᵥ x)) := by
    have hnn : 0 ≤ (a • v - b • x) ⬝ᵥ (M₂ *ᵥ (a • v - b • x)) := by
      simpa only [star_trivial] using h₂.dotProduct_mulVec_nonneg (a • v - b • x)
    have hexp : (a • v - b • x) ⬝ᵥ (M₂ *ᵥ (a • v - b • x)) =
        b * (b * (x ⬝ᵥ (M₂ *ᵥ x)) - a ^ 2) := by
      simp only [Matrix.mulVec_sub, Matrix.mulVec_smul, dotProduct_sub, sub_dotProduct,
        smul_dotProduct, dotProduct_smul, smul_eq_mul, hxM₂v]
      dsimp only [a, b]
      ring
    rw [hexp] at hnn
    have hdiff : 0 ≤ b * (x ⬝ᵥ (M₂ *ᵥ x)) - a ^ 2 :=
      nonneg_of_mul_nonneg_right hnn hv₂
    linarith
  have hxM₁x : 0 ≤ x ⬝ᵥ (M₁ *ᵥ x) := by
    simpa only [star_trivial] using h₁.dotProduct_mulVec_nonneg x
  have hcx_ge : w * (x ⬝ᵥ (M₂ *ᵥ x)) ≤ c ⬝ᵥ x := by
    have h_eq : c ⬝ᵥ x = x ⬝ᵥ (M₁ *ᵥ x) + w * (x ⬝ᵥ (M₂ *ᵥ x)) := by
      rw [← hMx, dotProduct_comm]
      simp only [M, Matrix.add_mulVec, Matrix.smul_mulVec, dotProduct_add, dotProduct_smul,
        smul_eq_mul]
    linarith
  have hmul : (c ⬝ᵥ v) ^ 2 ≤ (w * b) * (c ⬝ᵥ x) := by
    calc (c ⬝ᵥ v) ^ 2 = w ^ 2 * a ^ 2 := by rw [hcv]; ring
      _ ≤ w ^ 2 * (b * (x ⬝ᵥ (M₂ *ᵥ x))) := mul_le_mul_of_nonneg_left hcs (sq_nonneg w)
      _ = w * b * (w * (x ⬝ᵥ (M₂ *ᵥ x))) := by ring
      _ ≤ w * b * (c ⬝ᵥ x) := mul_le_mul_of_nonneg_left hcx_ge (mul_nonneg hw.le hv₂.le)
  exact (div_le_iff₀ (mul_pos hw hv₂)).mpr (by linarith)

/-- **Vanishing-information divergence**: when `c` is unobservable under `M₁`
(`¬ IsObservableDir M₁ c`) and restored by `M₂` (`IsObservableDir (M₁ + M₂) c`), holding the
observation matrices fixed and sending the weight `w` of `M₂` to `0⁺` drives the Cramér–Rao
bound `c ⬝ᵥ ((M₁ + w • M₂).pinv *ᵥ c)` to `+∞`. -/
theorem tendsto_crlb_append_weight_atTop {M₁ M₂ : Matrix σ σ ℝ} (h₁ : M₁.PosSemidef)
    (h₂ : M₂.PosSemidef) {c : σ → ℝ} (hunobs : ¬ IsObservableDir M₁ c)
    (hrest : IsObservableDir (M₁ + M₂) c) :
    Filter.Tendsto (fun w : ℝ ↦ c ⬝ᵥ ((M₁ + w • M₂).pinv *ᵥ c)) (𝓝[>] 0) Filter.atTop := by
  obtain ⟨v, hv₁, hcv⟩ := (not_isObservableDir_iff_exists_ker M₁ c).mp hunobs
  have hv₂_ne : M₂ *ᵥ v ≠ 0 := by
    intro hv₂0
    have hadd : (M₁ + M₂) *ᵥ v = 0 := by rw [Matrix.add_mulVec, hv₁, hv₂0, add_zero]
    exact hcv (hrest v hadd)
  have hv₂_pos : 0 < v ⬝ᵥ (M₂ *ᵥ v) := by
    have hnn : 0 ≤ v ⬝ᵥ (M₂ *ᵥ v) := by
      simpa only [star_trivial] using h₂.dotProduct_mulVec_nonneg v
    have hne0 : v ⬝ᵥ (M₂ *ᵥ v) ≠ 0 := by
      intro hz
      have h0 : star v ⬝ᵥ (M₂ *ᵥ v) = 0 := by simpa only [star_trivial] using hz
      exact hv₂_ne ((h₂.dotProduct_mulVec_zero_iff).mp h0)
    exact lt_of_le_of_ne hnn hne0.symm
  have hobs_w : ∀ w : ℝ, 0 < w → IsObservableDir (M₁ + w • M₂) c := by
    intro w hw u hu
    have hmem : u ∈ LinearMap.ker (M₁ + w • M₂).mulVecLin := by
      simpa only [LinearMap.mem_ker, Matrix.mulVecLin_apply] using hu
    rw [ker_add_of_posSemidef h₁ (h₂.smul hw.le), Submodule.mem_inf, LinearMap.mem_ker,
      LinearMap.mem_ker, Matrix.mulVecLin_apply, Matrix.mulVecLin_apply] at hmem
    have hu₂ : M₂ *ᵥ u = 0 := by
      have hsm := hmem.2
      rw [Matrix.smul_mulVec, smul_eq_zero] at hsm
      exact hsm.resolve_left hw.ne'
    exact hrest u (by rw [Matrix.add_mulVec, hmem.1, hu₂, add_zero])
  have hC : 0 < (c ⬝ᵥ v) ^ 2 / (v ⬝ᵥ (M₂ *ᵥ v)) :=
    div_pos (sq_pos_of_ne_zero hcv) hv₂_pos
  have hlim_div : Filter.Tendsto (fun w : ℝ ↦ (c ⬝ᵥ v) ^ 2 / (w * (v ⬝ᵥ (M₂ *ᵥ v))))
      (𝓝[>] 0) Filter.atTop := by
    have hrew : (fun w : ℝ ↦ (c ⬝ᵥ v) ^ 2 / (w * (v ⬝ᵥ (M₂ *ᵥ v)))) =
        fun w ↦ ((c ⬝ᵥ v) ^ 2 / (v ⬝ᵥ (M₂ *ᵥ v))) * w⁻¹ := by
      ext w; ring
    rw [hrew]
    exact Filter.Tendsto.const_mul_atTop hC tendsto_inv_nhdsGT_zero
  refine Filter.tendsto_atTop_mono' (𝓝[>] 0) ?_ hlim_div
  filter_upwards [self_mem_nhdsWithin] with w hw
  exact crlb_append_weight_ge_div h₁ h₂ hv₁ hv₂_pos hw (hobs_w w hw)

private lemma continuousAt_finset_sum_zero {α : Type*} (s : Finset α) (f : α → ℝ → ℝ)
    (hf : ∀ a ∈ s, ContinuousAt (f a) 0) :
    ContinuousAt (fun w ↦ ∑ a ∈ s, f a w) 0 := by
  induction s using Finset.cons_induction with
  | empty => simpa only [Finset.sum_empty] using continuousAt_const
  | cons a s has ih =>
      have hstep : (fun w ↦ ∑ b ∈ Finset.cons a s has, f b w) =
          fun w ↦ f a w + ∑ b ∈ s, f b w := by
        ext w; exact Finset.sum_cons has
      rw [hstep]
      exact (hf a (Finset.mem_cons_self a s)).add
        (ih fun b hb ↦ hf b (Finset.mem_cons_of_mem hb))

/-- **Vanishing-weight continuity in the already-observable regime**: when `M₁.PosDef`, as the
weight `w` of `M₂` tends to `0`, the Cramér–Rao bound `c ⬝ᵥ (M₁ + w • M₂)⁻¹ *ᵥ c` converges
continuously back to `c ⬝ᵥ M₁⁻¹ *ᵥ c`. -/
theorem tendsto_crlb_append_weight_posDef [DecidableEq σ] {M₁ M₂ : Matrix σ σ ℝ}
    (h₁ : M₁.PosDef) (c : σ → ℝ) :
    Filter.Tendsto (fun w : ℝ ↦ c ⬝ᵥ ((M₁ + w • M₂)⁻¹ *ᵥ c)) (𝓝 0)
      (𝓝 (c ⬝ᵥ (M₁⁻¹ *ᵥ c))) := by
  have hcont_add : ContinuousAt (fun w : ℝ ↦ M₁ + w • M₂) 0 :=
    continuousAt_const.add (continuousAt_id.smul continuousAt_const)
  have hdet_ne : (M₁ + (0 : ℝ) • M₂).det ≠ 0 := by
    rw [zero_smul, add_zero]
    obtain ⟨u, hu⟩ := h₁.isUnit
    exact left_ne_zero_of_mul_eq_one (b := (↑u⁻¹ : Matrix σ σ ℝ).det)
      (by rw [← Matrix.det_mul, ← hu, Units.mul_inv, Matrix.det_one])
  have hcont_val : ContinuousAt (fun w : ℝ ↦ c ⬝ᵥ ((M₁ + w • M₂)⁻¹ *ᵥ c)) 0 := by
    have hmul : ContinuousAt (fun w : ℝ ↦ (M₁ + w • M₂)⁻¹ *ᵥ c) 0 := by
      refine continuousAt_pi.mpr fun i ↦ ?_
      change ContinuousAt (fun w : ℝ ↦ ∑ j : σ, (M₁ + w • M₂)⁻¹ i j * c j) 0
      exact continuousAt_finset_sum_zero Finset.univ (fun j w ↦ (M₁ + w • M₂)⁻¹ i j * c j)
        fun j _ ↦ (hcont_add.matrix_inv_apply hdet_ne i j).mul_const (c j)
    change ContinuousAt (fun w : ℝ ↦ ∑ i : σ, c i * ((M₁ + w • M₂)⁻¹ *ᵥ c) i) 0
    exact continuousAt_finset_sum_zero Finset.univ
      (fun i w ↦ c i * ((M₁ + w • M₂)⁻¹ *ᵥ c) i) fun i _ ↦
        ((continuousAt_apply i _).comp hmul).const_mul (c i)
  simpa only [zero_smul, add_zero] using hcont_val.tendsto

/-- **Constant-rank pseudoinverse Loewner sharpening**: when `M₁` and `M₂` are positive
semidefinite and `ker (M₁ + M₂) = ker M₁`, `(M₁ + M₂).pinv ≤ M₁.pinv` in Loewner order. -/
theorem pinv_le_pinv_of_append_ker_eq {M₁ M₂ : Matrix σ σ ℝ} (h₁ : M₁.PosSemidef)
    (h₂ : M₂.PosSemidef) (hker : LinearMap.ker M₁.mulVecLin = LinearMap.ker (M₁ + M₂).mulVecLin) :
    (M₁ + M₂).pinv ≤ M₁.pinv := by
  classical
  exact h₁.pinv_le_pinv_iff_ker_eq (by rw [Matrix.le_iff, add_sub_cancel_left]; exact h₂) |>.mpr
    hker

/-- **Full-rank inverse Loewner sharpening**: when `M₁.PosDef` (all directions already
observable) and `M₂.PosSemidef`, adding `M₂` strictly stays positive definite and sharpens the
covariance lower bound: `(M₁ + M₂)⁻¹ ≤ M₁⁻¹`. -/
theorem inv_le_inv_of_append_posDef [DecidableEq σ] {M₁ M₂ : Matrix σ σ ℝ} (h₁ : M₁.PosDef)
    (h₂ : M₂.PosSemidef) : (M₁ + M₂)⁻¹ ≤ M₁⁻¹ :=
  h₁.inv_le_inv (by rw [Matrix.le_iff, add_sub_cancel_left]; exact h₂)

end Observability

end Papers.arxiv_2607_02566
