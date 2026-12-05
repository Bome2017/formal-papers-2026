module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Peter Semrl, "Order embeddings of real
   matrix domains", arXiv:2606.20126, https://arxiv.org/abs/2606.20126. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_20126.Defs
public import TauCeti.Analysis.InnerProductSpace.MoorePenrose

import PaperLib.Analysis.Matrix.Loewner.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Order.Monotone
import TauCeti.Analysis.InnerProductSpace.Symmetric.Range

/-!
# Operator Norm Bounds, Continuity on Scalar Rays, and the Extremal Function `α(A, P; B)`

Formalization of Section 2 (preliminary results on operator norm vs. Loewner order, countable
discontinuity of order embeddings along scalar rays, range inclusion under Loewner order, the
Busch–Gudder formula for `α(A, P; B)`, and monotonicity and continuity properties of `α`).

## Main declarations

* `norm_le_trace_of_nonneg`, `norm_sub_le_of_Icc_bound`, `norm_sub_le_iff_Icc_smul_one`,
  `mem_openMatrixInterval_smul_one_iff`: L2 operator norm bounds on Loewner intervals.
* `lemma_automcont`: an order embedding on `(0, I)` is continuous at `t • I` for all `t ∈ (0, 1)`
  outside a countable set.
* `lemma_trvtrv`: `0 ≤ A ≤ B` in `S_n` implies `Im A ⊆ Im B` and `rank A ≤ rank B`.
* `exists_rankOneProjOfUnitVec`, `le_alpha_iff`, `symmMPInv`, `lemma_sformula_mem_range`,
  `lemma_sformula_not_mem_range`: unit-vector representation of `P ∈ P_n^1` and the
  Busch–Gudder Moore–Penrose formula for `α(A, P; B)`.
* `corollary_picnar`, `corollary_trvdva`, `corollary_trvtriv`: rank-one boundary rank drop,
  strict monotonicity of `α(0, P; ·)` on positive-definite matrices, and intermediate values on
  `S_2`.
* `lemma_less`, `corollary_equal1`, `lemma_jztzavr`, `remark_jztzavr_counterexample`,
  `corollary_equal`, `lemma_jztzb`, `remark_jztzb_counterexample`: Loewner order characterization
  via `α`, continuity in `P` and `B` when `A < B`, and counterexamples when `A ≤ B` fails `A < B`.

## Source correspondence

Citing `orderembedreal.tex` (`arXiv:2606.20126`, Section 2):
* Lines 152, 174–196: `norm_le_trace_of_nonneg`, `norm_sub_le_of_Icc_bound`,
  `norm_sub_le_iff_Icc_smul_one`, `mem_openMatrixInterval_smul_one_iff`.
* Lemma `\ref{automcont}` (lines 156–197): `lemma_automcont`.
* Lemma `\ref{trvtrv}` (lines 201–204): `lemma_trvtrv`.
* Lemma `\ref{sformula}` (`\ref{uzuz}`, lines 207–258): `exists_rankOneProjOfUnitVec`,
  `le_alpha_iff`, `symmMPInv`, `lemma_sformula_mem_range`, `lemma_sformula_not_mem_range`.
* Corollary `\ref{picnar}` (lines 260–267): `corollary_picnar`.
* Corollary `\ref{trvdva}` (`\ref{kkjjhh}`, lines 269–288): `corollary_trvdva`,
  `corollary_trvdva_exists_between`.
* Corollary `\ref{trvtriv}` (`\ref{porse}`, lines 291–304): `corollary_trvtriv`.
* Lemma `\ref{less}` (lines 308–322) and Corollary `\ref{equal1}` (lines 324–330): `lemma_less`,
  `corollary_equal1`.
* Lemma `\ref{jztzavr}` (lines 332–345) and Remark (lines 347–353): `lemma_jztzavr`,
  `remark_jztzavr_counterexample`.
* Corollary `\ref{equal}` (lines 355–365): `corollary_equal`.
* Lemma `\ref{jztzb}` (lines 367–381) and Remark (lines 383–405): `lemma_jztzb`,
  `remark_jztzb_counterexample`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2606_20126

open scoped Matrix MatrixOrder Matrix.Norms.L2Operator InnerProductSpace

section OperatorNormAndOrder

private lemma l2_opNorm_unitary_conj {n : ℕ} (U : Matrix.unitaryGroup (Fin n) ℝ)
    (D : Matrix (Fin n) (Fin n) ℝ) :
    ‖(Unitary.conjStarAlgAut ℝ (Matrix (Fin n) (Fin n) ℝ) U D : Matrix (Fin n) (Fin n) ℝ)‖ =
      ‖D‖ := by
  have hleft : ∀ X : Matrix (Fin n) (Fin n) ℝ, ‖(U : Matrix (Fin n) (Fin n) ℝ) * X‖ = ‖X‖ := by
    intro X
    have hsq : ‖(U : Matrix (Fin n) (Fin n) ℝ) * X‖ * ‖(U : Matrix (Fin n) (Fin n) ℝ) * X‖ =
        ‖X‖ * ‖X‖ := by
      rw [← Matrix.l2_opNorm_conjTranspose_mul_self, Matrix.conjTranspose_mul, ← Matrix.mul_assoc,
        Matrix.mul_assoc (Xᴴ), ← Matrix.star_eq_conjTranspose (U : Matrix (Fin n) (Fin n) ℝ),
        Unitary.coe_star_mul_self, Matrix.mul_one, Matrix.l2_opNorm_conjTranspose_mul_self]
    nlinarith [norm_nonneg ((U : Matrix (Fin n) (Fin n) ℝ) * X), norm_nonneg X]
  have hright : ∀ X : Matrix (Fin n) (Fin n) ℝ,
      ‖X * (star U : Matrix (Fin n) (Fin n) ℝ)‖ = ‖X‖ := by
    intro X
    rw [← Matrix.l2_opNorm_conjTranspose, Matrix.conjTranspose_mul,
      ← Matrix.star_eq_conjTranspose, star_star, hleft, Matrix.l2_opNorm_conjTranspose]
  rw [Unitary.conjStarAlgAut_apply, hright, hleft]

private lemma inner_toEuclideanLin_eq_dotProduct {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ)
    (x y : EuclideanSpace ℝ (Fin n)) :
    ⟪x, M.toEuclideanLin y⟫_ℝ = x.ofLp ⬝ᵥ M *ᵥ y.ofLp :=
  Matrix.inner_toEuclideanCLM M x y

private lemma symm_le_iff_dotProduct {n : ℕ} {A B : SymmetricMatrix n} :
    A ≤ B ↔ ∀ v : Fin n → ℝ,
      v ⬝ᵥ (A : Matrix (Fin n) (Fin n) ℝ) *ᵥ v ≤ v ⬝ᵥ (B : Matrix (Fin n) (Fin n) ℝ) *ᵥ v := by
  rw [symm_le_iff]
  have hH : ((B : Matrix (Fin n) (Fin n) ℝ) - A).IsHermitian :=
    (symm_isHermitian B).sub (symm_isHermitian A)
  refine ⟨fun hP v ↦ ?_, fun hv ↦ Matrix.PosSemidef.of_dotProduct_mulVec_nonneg hH fun v ↦ ?_⟩
  · have hq := hP.dotProduct_mulVec_nonneg v
    simp only [star_trivial, Matrix.sub_mulVec, dotProduct_sub] at hq
    linarith
  · simp only [star_trivial, Matrix.sub_mulVec, dotProduct_sub]
    linarith [hv v]

private lemma euclidean_norm_sq_eq_dotProduct {n : ℕ} (v : Fin n → ℝ) :
    ‖WithLp.toLp 2 v‖ ^ 2 = v ⬝ᵥ v := by
  have h1 : ⟪WithLp.toLp 2 v, WithLp.toLp 2 v⟫_ℝ = ‖WithLp.toLp 2 v‖ ^ 2 :=
    real_inner_self_eq_norm_sq _
  rw [EuclideanSpace.inner_eq_star_dotProduct] at h1
  simpa using h1.symm

private lemma unitVec_dotProduct_self {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) (hx : ‖x‖ = 1) :
    x.ofLp ⬝ᵥ x.ofLp = 1 := by
  have h := euclidean_norm_sq_eq_dotProduct x.ofLp
  rw [WithLp.toLp_ofLp, hx, one_pow] at h
  exact h.symm

private lemma l2_opNorm_hermitian_eq_pi_norm {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ}
    (hM : M.IsHermitian) : ‖M‖ = ‖hM.eigenvalues‖ := by
  have hdiag : (Matrix.diagonal (RCLike.ofReal ∘ hM.eigenvalues) :
      Matrix (Fin n) (Fin n) ℝ) = Matrix.diagonal hM.eigenvalues := by ext i j; simp
  conv_lhs => rw [hM.spectral_theorem, l2_opNorm_unitary_conj, hdiag, Matrix.l2_opNorm_diagonal]

private lemma hermitian_norm_le_iff {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ}
    (hM : M.IsHermitian) {r : ℝ} (hr : 0 ≤ r) :
    ‖M‖ ≤ r ↔ ∀ x : EuclideanSpace ℝ (Fin n), ‖x‖ = 1 → |⟪x, M.toEuclideanLin x⟫_ℝ| ≤ r := by
  refine ⟨fun hMr x hx ↦ ?_, fun hquad ↦ ?_⟩
  · calc |⟪x, M.toEuclideanLin x⟫_ℝ|
      _ ≤ ‖x‖ * ‖M.toEuclideanLin x‖ := abs_real_inner_le_norm x (M.toEuclideanLin x)
      _ = ‖M.toEuclideanLin x‖ := by rw [hx, one_mul]
      _ ≤ ‖M‖ * ‖x‖ := (Matrix.toEuclideanCLM (𝕜 := ℝ) M).le_opNorm x
      _ = ‖M‖ := by rw [hx, mul_one]
      _ ≤ r := hMr
  · rw [l2_opNorm_hermitian_eq_pi_norm hM, pi_norm_le_iff_of_nonneg hr]
    intro i
    let v : EuclideanSpace ℝ (Fin n) := hM.eigenvectorBasis i
    have hv1 : ‖v‖ = 1 := hM.eigenvectorBasis.orthonormal.1 i
    have heig : M.toEuclideanLin v = hM.eigenvalues i • v := PiLp.ext fun j ↦ by
      simpa [v, Matrix.toLpLin_apply] using congr_fun (hM.mulVec_eigenvectorBasis i) j
    have hinner : ⟪v, M.toEuclideanLin v⟫_ℝ = hM.eigenvalues i := by
      rw [heig, inner_smul_right, real_inner_self_eq_norm_sq, hv1, one_pow, mul_one]
    rw [Real.norm_eq_abs, ← hinner]
    exact hquad v hv1

/-- For a positive semidefinite real symmetric matrix `0 ≤ C`, its L2 operator norm is bounded
above by its trace: `‖C‖ ≤ tr C`. -/
theorem norm_le_trace_of_nonneg {n : ℕ} {C : SymmetricMatrix n} (hC : 0 ≤ C) :
    ‖(C : Matrix (Fin n) (Fin n) ℝ)‖ ≤ (C : Matrix (Fin n) (Fin n) ℝ).trace := by
  have hH : (C : Matrix (Fin n) (Fin n) ℝ).IsHermitian := symm_isHermitian C
  have hP : (C : Matrix (Fin n) (Fin n) ℝ).PosSemidef := by
    simpa using symm_le_iff.mp hC
  have htr : (C : Matrix (Fin n) (Fin n) ℝ).trace = ∑ i : Fin n, hH.eigenvalues i := by
    simpa using hH.trace_eq_sum_eigenvalues
  have htr_nonneg : 0 ≤ (C : Matrix (Fin n) (Fin n) ℝ).trace := by
    rw [htr]; exact Finset.sum_nonneg fun i _ ↦ hP.eigenvalues_nonneg i
  rw [l2_opNorm_hermitian_eq_pi_norm hH, pi_norm_le_iff_of_nonneg htr_nonneg]
  intro i
  rw [Real.norm_eq_abs, abs_of_nonneg (hP.eigenvalues_nonneg i), htr]
  exact Finset.single_le_sum (fun j _ ↦ hP.eigenvalues_nonneg j) (Finset.mem_univ i)

/-- If `A ≤ C, D ≤ B` in `S_n` and `‖B - A‖ ≤ 2 * ε`, then `‖C - D‖ ≤ 2 * ε`. -/
theorem norm_sub_le_of_Icc_bound {n : ℕ} {A B C D : SymmetricMatrix n} {ε : ℝ}
    (hAC : A ≤ C) (hAD : A ≤ D) (hCB : C ≤ B) (hDB : D ≤ B)
    (hBA : ‖(B : Matrix (Fin n) (Fin n) ℝ) - (A : Matrix (Fin n) (Fin n) ℝ)‖ ≤ 2 * ε) :
    ‖(C : Matrix (Fin n) (Fin n) ℝ) - (D : Matrix (Fin n) (Fin n) ℝ)‖ ≤ 2 * ε := by
  have h2ε : 0 ≤ 2 * ε := (norm_nonneg _).trans hBA
  have hCD_herm : ((C : Matrix (Fin n) (Fin n) ℝ) - (D : Matrix (Fin n) (Fin n) ℝ)).IsHermitian :=
    (symm_isHermitian C).sub (symm_isHermitian D)
  have hBA_herm : ((B : Matrix (Fin n) (Fin n) ℝ) - (A : Matrix (Fin n) (Fin n) ℝ)).IsHermitian :=
    (symm_isHermitian B).sub (symm_isHermitian A)
  rw [hermitian_norm_le_iff hCD_herm h2ε]
  intro x hx
  have hBA_quad := (hermitian_norm_le_iff hBA_herm h2ε).mp hBA x hx
  have h1 :
      ⟪x, ((C : Matrix (Fin n) (Fin n) ℝ) - (D : Matrix (Fin n) (Fin n) ℝ)).toEuclideanLin x⟫_ℝ ≤
        ⟪x, ((B : Matrix (Fin n) (Fin n) ℝ) -
          (A : Matrix (Fin n) (Fin n) ℝ)).toEuclideanLin x⟫_ℝ := by
    rw [inner_toEuclideanLin_eq_dotProduct, inner_toEuclideanLin_eq_dotProduct]
    exact symm_le_iff_dotProduct.mp (sub_le_sub hCB hAD) x.ofLp
  have h2 :
      ⟪x, ((D : Matrix (Fin n) (Fin n) ℝ) - (C : Matrix (Fin n) (Fin n) ℝ)).toEuclideanLin x⟫_ℝ ≤
        ⟪x, ((B : Matrix (Fin n) (Fin n) ℝ) -
          (A : Matrix (Fin n) (Fin n) ℝ)).toEuclideanLin x⟫_ℝ := by
    rw [inner_toEuclideanLin_eq_dotProduct, inner_toEuclideanLin_eq_dotProduct]
    exact symm_le_iff_dotProduct.mp (sub_le_sub hDB hAC) x.ofLp
  have hneg :
      ⟪x, ((D : Matrix (Fin n) (Fin n) ℝ) - (C : Matrix (Fin n) (Fin n) ℝ)).toEuclideanLin x⟫_ℝ =
        -⟪x, ((C : Matrix (Fin n) (Fin n) ℝ) -
          (D : Matrix (Fin n) (Fin n) ℝ)).toEuclideanLin x⟫_ℝ := by
    rw [← neg_sub, map_neg, LinearMap.neg_apply, inner_neg_right]
  rw [abs_le] at hBA_quad ⊢
  exact ⟨by linarith [hBA_quad.2, h2, hneg], by linarith [hBA_quad.2, h1]⟩

private lemma scale_unit_quad {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ)
    {v : Fin n → ℝ} (hv : v ≠ 0) :
    ∃ (u : EuclideanSpace ℝ (Fin n)), ‖u‖ = 1 ∧
      ‖WithLp.toLp 2 v‖ ^ 2 * ⟪u, M.toEuclideanLin u⟫_ℝ = v ⬝ᵥ M *ᵥ v := by
  have hv_ne : WithLp.toLp 2 v ≠ 0 := (WithLp.toLp_eq_zero 2).ne.mpr hv
  have hnorm_ne : ‖WithLp.toLp 2 v‖ ≠ 0 := norm_ne_zero_iff.mpr hv_ne
  let u : EuclideanSpace ℝ (Fin n) := ‖WithLp.toLp 2 v‖⁻¹ • WithLp.toLp 2 v
  refine ⟨u, by simp [u, norm_smul, inv_mul_cancel₀ hnorm_ne], ?_⟩
  rw [inner_toEuclideanLin_eq_dotProduct]
  have hscale : u.ofLp ⬝ᵥ M *ᵥ u.ofLp = ‖WithLp.toLp 2 v‖⁻¹ ^ 2 * (v ⬝ᵥ M *ᵥ v) := by
    simp only [u, WithLp.ofLp_smul, Matrix.mulVec_smul, smul_dotProduct, dotProduct_smul,
      smul_eq_mul]
    ring
  rw [hscale, ← mul_assoc, ← mul_pow, mul_inv_cancel₀ hnorm_ne, one_pow, one_mul]

/-- For `X, A ∈ S_n` and `δ ≥ 0`, `‖X - A‖ ≤ δ` if and only if `A - δ • 1 ≤ X ≤ A + δ • 1`. -/
theorem norm_sub_le_iff_Icc_smul_one {n : ℕ} {X A : SymmetricMatrix n} {δ : ℝ} (hδ : 0 ≤ δ) :
    ‖(X : Matrix (Fin n) (Fin n) ℝ) - (A : Matrix (Fin n) (Fin n) ℝ)‖ ≤ δ ↔
      A - δ • 1 ≤ X ∧ X ≤ A + δ • 1 := by
  have hXA_herm : ((X : Matrix (Fin n) (Fin n) ℝ) - (A : Matrix (Fin n) (Fin n) ℝ)).IsHermitian :=
    (symm_isHermitian X).sub (symm_isHermitian A)
  rw [hermitian_norm_le_iff hXA_herm hδ, symm_le_iff_dotProduct, symm_le_iff_dotProduct]
  refine ⟨fun hquad ↦ ⟨fun v ↦ ?_, fun v ↦ ?_⟩, fun ⟨hlo, hhi⟩ x hx ↦ ?_⟩
  · by_cases hv : v = 0
    · simp [hv]
    · obtain ⟨u, hu1, hsc⟩ :=
        scale_unit_quad ((X : Matrix (Fin n) (Fin n) ℝ) - (A : Matrix (Fin n) (Fin n) ℝ)) hv
      have hmul := mul_le_mul_of_nonneg_left (abs_le.mp (hquad u hu1)).1
        (sq_nonneg ‖WithLp.toLp 2 v‖)
      rw [mul_neg, hsc, euclidean_norm_sq_eq_dotProduct] at hmul
      simp only [coe_sub_symm, coe_smul_symm, coe_one_symm, Matrix.sub_mulVec,
        Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_sub, dotProduct_smul,
        smul_eq_mul] at hmul ⊢
      nlinarith [mul_comm δ (v ⬝ᵥ v)]
  · by_cases hv : v = 0
    · simp [hv]
    · obtain ⟨u, hu1, hsc⟩ :=
        scale_unit_quad ((X : Matrix (Fin n) (Fin n) ℝ) - (A : Matrix (Fin n) (Fin n) ℝ)) hv
      have hmul := mul_le_mul_of_nonneg_left (abs_le.mp (hquad u hu1)).2
        (sq_nonneg ‖WithLp.toLp 2 v‖)
      rw [hsc, euclidean_norm_sq_eq_dotProduct] at hmul
      simp only [coe_add_symm, coe_smul_symm, coe_one_symm, Matrix.add_mulVec,
        Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_add, dotProduct_sub,
        dotProduct_smul, smul_eq_mul] at hmul ⊢
      nlinarith [mul_comm δ (v ⬝ᵥ v)]
  · have h1 := hlo x.ofLp
    have h2 := hhi x.ofLp
    simp only [coe_sub_symm, coe_add_symm, coe_smul_symm, coe_one_symm, Matrix.sub_mulVec,
      Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_sub, dotProduct_add,
      dotProduct_smul, smul_eq_mul, unitVec_dotProduct_self x hx, mul_one] at h1 h2
    rw [inner_toEuclideanLin_eq_dotProduct, Matrix.sub_mulVec, dotProduct_sub, abs_le]
    exact ⟨by linarith, by linarith⟩

/-- For `A, C ∈ S_n` and `ε > 0`, `C` lies in the open matrix interval `(A - ε • 1, A + ε • 1)`
if and only if `‖C - A‖ < ε`. -/
theorem mem_openMatrixInterval_smul_one_iff {n : ℕ} {A C : SymmetricMatrix n} {ε : ℝ}
    (hε : 0 < ε) :
    C ∈ OpenMatrixInterval (A - ε • 1) (A + ε • 1) ↔
      ‖(C : Matrix (Fin n) (Fin n) ℝ) - (A : Matrix (Fin n) (Fin n) ℝ)‖ < ε := by
  rw [mem_openMatrixInterval_iff, strictlyLoewnerLT_iff, strictlyLoewnerLT_iff]
  refine ⟨fun ⟨hlo, hhi⟩ ↦ ?_, fun hlt ↦ ?_⟩
  · have hle : ‖(C : Matrix (Fin n) (Fin n) ℝ) - (A : Matrix (Fin n) (Fin n) ℝ)‖ ≤ ε :=
      (norm_sub_le_iff_Icc_smul_one hε.le).mpr ⟨hlo.posSemidef, hhi.posSemidef⟩
    refine lt_of_le_of_ne hle fun heq ↦ ?_
    have hCA_herm : ((C : Matrix (Fin n) (Fin n) ℝ) - (A : Matrix (Fin n) (Fin n) ℝ)).IsHermitian :=
      (symm_isHermitian C).sub (symm_isHermitian A)
    have hdiag : (Matrix.diagonal (RCLike.ofReal ∘ hCA_herm.eigenvalues) :
        Matrix (Fin n) (Fin n) ℝ) = Matrix.diagonal hCA_herm.eigenvalues := by
      ext i j; simp
    have hnorm_ev : ‖hCA_herm.eigenvalues‖ = ε := by
      rw [← Matrix.l2_opNorm_diagonal, ← hdiag,
        ← l2_opNorm_unitary_conj hCA_herm.eigenvectorUnitary, ← hCA_herm.spectral_theorem, heq]
    have hne_n : Nonempty (Fin n) := by
      by_contra hempty
      have : IsEmpty (Fin n) := not_nonempty_iff.mp hempty
      have h0 : hCA_herm.eigenvalues = 0 := Subsingleton.elim _ _
      rw [h0, norm_zero] at hnorm_ev
      linarith
    have hex : ∃ i : Fin n, ε ≤ ‖hCA_herm.eigenvalues i‖ := by
      by_contra hall; push Not at hall
      linarith [(pi_norm_lt_iff hε).mpr hall]
    obtain ⟨i, hi_ge⟩ := hex
    have hi : |hCA_herm.eigenvalues i| = ε :=
      le_antisymm (by rw [← hnorm_ev]; exact norm_le_pi_norm hCA_herm.eigenvalues i) hi_ge
    let v : EuclideanSpace ℝ (Fin n) := hCA_herm.eigenvectorBasis i
    have hv_ne : v.ofLp ≠ 0 :=
      (WithLp.ofLp_eq_zero 2).ne.mpr (hCA_herm.eigenvectorBasis.orthonormal.ne_zero i)
    have hvv : v.ofLp ⬝ᵥ v.ofLp = 1 :=
      unitVec_dotProduct_self v (hCA_herm.eigenvectorBasis.orthonormal.1 i)
    have hmv : ((C : Matrix (Fin n) (Fin n) ℝ) - (A : Matrix (Fin n) (Fin n) ℝ)) *ᵥ v.ofLp =
        hCA_herm.eigenvalues i • v.ofLp :=
      hCA_herm.mulVec_eigenvectorBasis i
    rcases (abs_eq hε.le).mp hi with hpos | hneg
    · have hq := hhi.dotProduct_mulVec_pos hv_ne
      have hmat : (((A + ε • 1 : SymmetricMatrix n) : Matrix (Fin n) (Fin n) ℝ) - C) =
          ε • 1 - ((C : Matrix (Fin n) (Fin n) ℝ) - A) := by ext r c; simp; ring
      simp only [hmat, star_trivial, Matrix.sub_mulVec, hmv, hpos, Matrix.smul_mulVec,
        Matrix.one_mulVec, sub_self, dotProduct_zero] at hq
      exact lt_irrefl (0 : ℝ) hq
    · have hq := hlo.dotProduct_mulVec_pos hv_ne
      have hmat : ((C : Matrix (Fin n) (Fin n) ℝ) -
          ((A - ε • 1 : SymmetricMatrix n) : Matrix (Fin n) (Fin n) ℝ)) =
          ((C : Matrix (Fin n) (Fin n) ℝ) - A) + ε • 1 := by ext r c; simp; ring
      simp only [hmat, star_trivial, Matrix.add_mulVec, hmv, hneg, Matrix.smul_mulVec,
        Matrix.one_mulVec] at hq
      rw [neg_smul, neg_add_cancel, dotProduct_zero] at hq
      exact lt_irrefl (0 : ℝ) hq
  · let δ : ℝ := (‖(C : Matrix (Fin n) (Fin n) ℝ) - (A : Matrix (Fin n) (Fin n) ℝ)‖ + ε) / 2
    have hδ0 : 0 ≤ δ := by
      dsimp only [δ]
      positivity [norm_nonneg ((C : Matrix (Fin n) (Fin n) ℝ) - (A : Matrix (Fin n) (Fin n) ℝ))]
    have hCδ : ‖(C : Matrix (Fin n) (Fin n) ℝ) - (A : Matrix (Fin n) (Fin n) ℝ)‖ ≤ δ := by
      dsimp only [δ]; linarith
    have hδε : 0 < ε - δ := by dsimp only [δ]; linarith
    obtain ⟨hlo, hhi⟩ := (norm_sub_le_iff_Icc_smul_one hδ0).mp hCδ
    refine ⟨?_, ?_⟩
    · have hmat : ((C : Matrix (Fin n) (Fin n) ℝ) -
          ((A - ε • 1 : SymmetricMatrix n) : Matrix (Fin n) (Fin n) ℝ)) =
          ((C : Matrix (Fin n) (Fin n) ℝ) - ((A - δ • 1 : SymmetricMatrix n) :
            Matrix (Fin n) (Fin n) ℝ)) + (ε - δ) • 1 := by
        simp only [coe_sub_symm, coe_smul_symm, coe_one_symm]; ext i j; simp; ring
      rw [hmat]; exact Matrix.PosDef.posSemidef_add hlo (Matrix.PosDef.one.smul hδε)
    · have hmat : (((A + ε • 1 : SymmetricMatrix n) : Matrix (Fin n) (Fin n) ℝ) - C) =
          (((A + δ • 1 : SymmetricMatrix n) : Matrix (Fin n) (Fin n) ℝ) - C) + (ε - δ) • 1 := by
        simp only [coe_add_symm, coe_smul_symm, coe_one_symm]; ext i j; simp; ring
      rw [hmat]; exact Matrix.PosDef.posSemidef_add hhi (Matrix.PosDef.one.smul hδε)

/-- Embed `t ∈ (0, 1)` as the scalar matrix `t • 1 ∈ OpenMatrixInterval 0 1`. -/
def scalarIntervalPt {n : ℕ} (t : Set.Ioo (0 : ℝ) 1) :
    OpenMatrixInterval (0 : SymmetricMatrix n) 1 :=
  ⟨t.1 • 1, by
    rw [mem_openMatrixInterval_iff, strictlyLoewnerLT_iff, strictlyLoewnerLT_iff]
    refine ⟨?_, ?_⟩
    · simpa using Matrix.PosDef.one.smul t.2.1
    · have hmat : ((1 : SymmetricMatrix n) : Matrix (Fin n) (Fin n) ℝ) -
          ((t.1 • 1 : SymmetricMatrix n) : Matrix (Fin n) (Fin n) ℝ) = (1 - t.1) • 1 := by
        ext i j; simp; ring
      rw [hmat]
      exact Matrix.PosDef.one.smul (sub_pos.mpr t.2.2)⟩

@[simp]
theorem coe_scalarIntervalPt {n : ℕ} (t : Set.Ioo (0 : ℝ) 1) :
    ((scalarIntervalPt t : OpenMatrixInterval (0 : SymmetricMatrix n) 1) : SymmetricMatrix n) =
      t.1 • 1 :=
  rfl

private lemma symm_dist_eq_norm_sub {n : ℕ} (X Y : SymmetricMatrix n) :
    dist X Y = ‖(X : Matrix (Fin n) (Fin n) ℝ) - (Y : Matrix (Fin n) (Fin n) ℝ)‖ := by
  rw [Subtype.dist_eq, dist_eq_norm]

private noncomputable def traceOnRay {n : ℕ}
    (φ : OpenMatrixInterval (0 : SymmetricMatrix n) 1 → SymmetricMatrix n) (t : ℝ) : ℝ :=
  @dite _ (t ∈ Set.Ioo (0 : ℝ) 1) (Classical.propDecidable _)
    (fun ht ↦ (φ (scalarIntervalPt ⟨t, ht⟩) : Matrix (Fin n) (Fin n) ℝ).trace)
    (fun _ ↦ 0)

private lemma traceOnRay_of_mem {n : ℕ}
    (φ : OpenMatrixInterval (0 : SymmetricMatrix n) 1 → SymmetricMatrix n)
    {t : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) 1) :
    traceOnRay φ t = (φ (scalarIntervalPt ⟨t, ht⟩) : Matrix (Fin n) (Fin n) ℝ).trace := by
  unfold traceOnRay; exact dite_eq_left_of_eq_true (eq_true ht)

private lemma smul_one_le_smul_one {n : ℕ} {a b : ℝ} (hab : a ≤ b) :
    (a • (1 : SymmetricMatrix n)) ≤ b • 1 := by
  rw [symm_le_iff]
  have hmat : ((b • (1 : SymmetricMatrix n) : SymmetricMatrix n) : Matrix (Fin n) (Fin n) ℝ) -
      (a • (1 : SymmetricMatrix n) : SymmetricMatrix n) = (b - a) • 1 := by
    ext i j; simp; ring
  rw [hmat]
  exact Matrix.PosDef.one.posSemidef.smul (sub_nonneg.mpr hab)

private lemma monotoneOn_traceOnRay {n : ℕ}
    {φ : OpenMatrixInterval (0 : SymmetricMatrix n) 1 → SymmetricMatrix n}
    (hφ : IsOrderEmbeddingOn (OpenMatrixInterval 0 1) φ) :
    MonotoneOn (traceOnRay φ) (Set.Ioo (0 : ℝ) 1) := by
  intro s hs t ht hst
  rw [traceOnRay_of_mem φ hs, traceOnRay_of_mem φ ht]
  have hle_out : φ (scalarIntervalPt ⟨s, hs⟩) ≤ φ (scalarIntervalPt ⟨t, ht⟩) :=
    (hφ _ _).mp (smul_one_le_smul_one hst)
  have htr_nonneg : 0 ≤ ((φ (scalarIntervalPt ⟨t, ht⟩) : Matrix (Fin n) (Fin n) ℝ) -
      (φ (scalarIntervalPt ⟨s, hs⟩) : Matrix (Fin n) (Fin n) ℝ)).trace := by
    have hH := (symm_isHermitian (φ (scalarIntervalPt ⟨t, ht⟩))).sub
      (symm_isHermitian (φ (scalarIntervalPt ⟨s, hs⟩)))
    have hsum : ((φ (scalarIntervalPt ⟨t, ht⟩) : Matrix (Fin n) (Fin n) ℝ) -
        (φ (scalarIntervalPt ⟨s, hs⟩) : Matrix (Fin n) (Fin n) ℝ)).trace =
        ∑ i : Fin n, hH.eigenvalues i := by
      simpa using hH.trace_eq_sum_eigenvalues
    rw [hsum]
    exact Finset.sum_nonneg fun i _ ↦ (symm_le_iff.mp hle_out).eigenvalues_nonneg i
  rw [Matrix.trace_sub] at htr_nonneg; linarith

/-- **Lemma `automcont`**: If `φ : (0, I) → S_n` is an order embedding, the set of `t ∈ (0, 1)`
at which `φ` fails to be continuous at `t • I` is at most countable. -/
theorem lemma_automcont {n : ℕ}
    {φ : OpenMatrixInterval (0 : SymmetricMatrix n) 1 → SymmetricMatrix n}
    (hφ : IsOrderEmbeddingOn (OpenMatrixInterval 0 1) φ) :
    let C : Set ℝ :=
      {t : ℝ | ∃ ht : t ∈ Set.Ioo (0 : ℝ) 1, ContinuousAt φ (scalarIntervalPt ⟨t, ht⟩)}
    (Set.Ioo (0 : ℝ) 1 \ C).Countable := by
  refine (monotoneOn_traceOnRay hφ).countable_not_continuousWithinAt.mono ?_
  rintro t₀ ⟨ht₀, hnotC⟩
  refine ⟨ht₀, fun hcontWithin ↦ hnotC ⟨ht₀, ?_⟩⟩
  have hcont_f : ContinuousAt (traceOnRay φ) t₀ :=
    (continuousWithinAt_iff_continuousAt (isOpen_Ioo.mem_nhds ht₀)).mp hcontWithin
  rw [Metric.continuousAt_iff] at hcont_f ⊢
  intro ε hε
  obtain ⟨δ, hδpos, hδf⟩ := hcont_f (ε / 3) (by linarith)
  let δ₁ : ℝ := min (δ / 2) (min (t₀ / 2) ((1 - t₀) / 2))
  have hδ₁pos : 0 < δ₁ := by
    have : 0 < t₀ := ht₀.1
    have : 0 < 1 - t₀ := sub_pos.mpr ht₀.2
    positivity
  have hδ₁_t₀ : δ₁ ≤ t₀ / 2 := (min_le_right _ _).trans (min_le_left _ _)
  have hδ₁_1t₀ : δ₁ ≤ (1 - t₀) / 2 := (min_le_right _ _).trans (min_le_right _ _)
  have hminus_mem : t₀ - δ₁ ∈ Set.Ioo (0 : ℝ) 1 := ⟨by linarith [ht₀.1], by linarith [ht₀.2]⟩
  have hplus_mem : t₀ + δ₁ ∈ Set.Ioo (0 : ℝ) 1 := ⟨by linarith [ht₀.1], by linarith [ht₀.2]⟩
  have hδ₁_lt_δ : δ₁ < δ := lt_of_le_of_lt (min_le_left _ _) (half_lt_self hδpos)
  have hf_plus : traceOnRay φ (t₀ + δ₁) - traceOnRay φ t₀ ≤ ε / 3 := by
    have hd := hδf (by rw [Real.dist_eq, add_sub_cancel_left, abs_of_pos hδ₁pos]; exact hδ₁_lt_δ)
    rw [Real.dist_eq, abs_lt] at hd; linarith
  have hf_minus : traceOnRay φ t₀ - traceOnRay φ (t₀ - δ₁) ≤ ε / 3 := by
    have hd := hδf (by
      rw [Real.dist_eq, sub_sub_cancel_left, abs_neg, abs_of_pos hδ₁pos]; exact hδ₁_lt_δ)
    rw [Real.dist_eq, abs_lt] at hd; linarith
  let Aminus := scalarIntervalPt (n := n) ⟨t₀ - δ₁, hminus_mem⟩
  let Azero := scalarIntervalPt (n := n) ⟨t₀, ht₀⟩
  let Aplus := scalarIntervalPt (n := n) ⟨t₀ + δ₁, hplus_mem⟩
  have hφ_mp : φ Aminus ≤ φ Aplus :=
    (hφ Aminus Aplus).mp (smul_one_le_smul_one (by linarith) : Aminus.1 ≤ Aplus.1)
  have hnorm_mp :
      ‖(φ Aplus : Matrix (Fin n) (Fin n) ℝ) - (φ Aminus : Matrix (Fin n) (Fin n) ℝ)‖ ≤
        2 * (ε / 3) := by
    have htr_le : ((φ Aplus - φ Aminus : SymmetricMatrix n) : Matrix (Fin n) (Fin n) ℝ).trace ≤
        2 * (ε / 3) := by
      rw [coe_sub_symm, Matrix.trace_sub, ← traceOnRay_of_mem φ hplus_mem,
        ← traceOnRay_of_mem φ hminus_mem]
      linarith
    exact (norm_le_trace_of_nonneg (sub_nonneg.mpr hφ_mp)).trans htr_le
  refine ⟨δ₁, hδ₁pos, fun A hAdist ↦ ?_⟩
  have hAdist' : ‖(A.1 : Matrix (Fin n) (Fin n) ℝ) -
      ((t₀ • (1 : SymmetricMatrix n) : SymmetricMatrix n) : Matrix (Fin n) (Fin n) ℝ)‖ ≤ δ₁ := by
    have hd : dist A Azero < δ₁ := hAdist
    rw [Subtype.dist_eq, symm_dist_eq_norm_sub] at hd; exact hd.le
  obtain ⟨hAlo, hAhi⟩ := (norm_sub_le_iff_Icc_smul_one hδ₁pos.le).mp hAdist'
  have hAmin_le : Aminus ≤ A := by
    change Aminus.1 ≤ A.1
    rwa [show Aminus.1 = t₀ • (1 : SymmetricMatrix n) - δ₁ • 1 by
      apply ext_symm; ext i j; simp [Aminus]; ring]
  have hA_le_max : A ≤ Aplus := by
    change A.1 ≤ Aplus.1
    rwa [show Aplus.1 = t₀ • (1 : SymmetricMatrix n) + δ₁ • 1 by
      apply ext_symm; ext i j; simp [Aplus]; ring]
  have h0min_le : Aminus ≤ Azero := smul_one_le_smul_one (by linarith : t₀ - δ₁ ≤ t₀)
  have h0_le_max : Azero ≤ Aplus := smul_one_le_smul_one (by linarith : t₀ ≤ t₀ + δ₁)
  have hbound := norm_sub_le_of_Icc_bound ((hφ Aminus Azero).mp h0min_le)
    ((hφ Aminus A).mp hAmin_le) ((hφ Azero Aplus).mp h0_le_max)
    ((hφ A Aplus).mp hA_le_max) hnorm_mp
  rw [symm_dist_eq_norm_sub]
  rw [norm_sub_rev] at hbound
  linarith

end OperatorNormAndOrder

section RangeAndRankMonotone

private lemma posSemidef_mulVec_eq_zero_of_dotProduct_eq_zero {n : ℕ}
    {M : Matrix (Fin n) (Fin n) ℝ} (hM : M.PosSemidef) {v : Fin n → ℝ}
    (hv : v ⬝ᵥ M *ᵥ v = 0) : M *ᵥ v = 0 := by
  have hH := hM.isHermitian; have hspec := hH.spectral_theorem
  let U : Matrix (Fin n) (Fin n) ℝ := hH.eigenvectorUnitary; let w : Fin n → ℝ := Uᵀ *ᵥ v
  have hstar : (star hH.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ) = Uᵀ := by
    simp [U, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial]
  have hsum : ∑ i : Fin n, hH.eigenvalues i * w i ^ 2 = 0 := by
    have h1 : v ⬝ᵥ M *ᵥ v = ∑ i : Fin n, hH.eigenvalues i * w i ^ 2 := by
      conv_lhs => rw [hspec, Unitary.conjStarAlgAut_apply]
      rw [hstar, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
        ← Matrix.mulVec_transpose U v]
      simp [w, dotProduct, Matrix.mulVec_diagonal, mul_left_comm, sq]
    linarith
  have hterm : ∀ i : Fin n, hH.eigenvalues i * w i = 0 := fun i ↦ by
    have h0 : hH.eigenvalues i * w i ^ 2 = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦
        mul_nonneg (hM.eigenvalues_nonneg j) (sq_nonneg _)).mp hsum i (Finset.mem_univ i)
    rcases mul_eq_zero.mp h0 with h1 | h2
    · simp [h1]
    · simp [sq_eq_zero_iff.mp h2]
  rw [hspec, Unitary.conjStarAlgAut_apply, hstar, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
  have hdiag : (Matrix.diagonal (RCLike.ofReal ∘ hH.eigenvalues) :
      Matrix (Fin n) (Fin n) ℝ) *ᵥ w = 0 := by
    ext i; simp [Matrix.mulVec_diagonal, hterm i]
  rw [hdiag, Matrix.mulVec_zero]

private lemma range_mulVecLin_eq_orthogonal_ker {n : ℕ} (A : SymmetricMatrix n) :
    LinearMap.range (A : Matrix (Fin n) (Fin n) ℝ).mulVecLin =
      (LinearMap.ker (A : Matrix (Fin n) (Fin n) ℝ).toEuclideanLin)ᗮ.map
        (WithLp.linearEquiv 2 ℝ (Fin n → ℝ)).toLinearMap := by
  have hsym : (A : Matrix (Fin n) (Fin n) ℝ).toEuclideanLin.IsSymmetric :=
    Matrix.isSymmetric_toEuclideanLin_iff.mpr (symm_isHermitian A)
  rw [← hsym.orthogonal_range, Submodule.orthogonal_orthogonal]
  ext v
  simp only [LinearMap.mem_range, Matrix.mulVecLin_apply, Submodule.mem_map,
    LinearEquiv.coe_coe, WithLp.linearEquiv_apply]
  refine ⟨fun ⟨u, hu⟩ ↦ ⟨WithLp.toLp 2 v, ⟨WithLp.toLp 2 u, PiLp.ext fun i ↦ ?_⟩, rfl⟩,
    fun ⟨w, ⟨u, hu⟩, hw⟩ ↦ ⟨u.ofLp, funext fun i ↦ ?_⟩⟩
  · simp [Matrix.toLpLin_apply, hu]
  · rw [← hw]
    simpa [Matrix.toLpLin_apply] using congr_arg (fun z : EuclideanSpace ℝ (Fin n) ↦ z.ofLp i) hu

/-- **Lemma `trvtrv`**: If `0 ≤ A ≤ B` in `S_n` (including for nonzero `A, B`), then `Im A ⊆ Im B`
and `rank A ≤ rank B`. -/
theorem lemma_trvtrv {n : ℕ} {A B : SymmetricMatrix n} (hA : 0 ≤ A) (hAB : A ≤ B) :
    LinearMap.range (A : Matrix (Fin n) (Fin n) ℝ).mulVecLin ≤
      LinearMap.range (B : Matrix (Fin n) (Fin n) ℝ).mulVecLin ∧
      (A : Matrix (Fin n) (Fin n) ℝ).rank ≤ (B : Matrix (Fin n) (Fin n) ℝ).rank := by
  have hA_pd : (A : Matrix (Fin n) (Fin n) ℝ).PosSemidef := by
    simpa using symm_le_iff.mp hA
  have hker : LinearMap.ker (B : Matrix (Fin n) (Fin n) ℝ).toEuclideanLin ≤
      LinearMap.ker (A : Matrix (Fin n) (Fin n) ℝ).toEuclideanLin := by
    intro v hv
    rw [LinearMap.mem_ker] at hv ⊢
    have hvB : (B : Matrix (Fin n) (Fin n) ℝ) *ᵥ v.ofLp = 0 := by
      simpa [Matrix.toLpLin_apply] using congr_arg WithLp.ofLp hv
    have hdotB : v.ofLp ⬝ᵥ (B : Matrix (Fin n) (Fin n) ℝ) *ᵥ v.ofLp = 0 := by
      rw [hvB, dotProduct_zero]
    have hdotA_nonneg : 0 ≤ v.ofLp ⬝ᵥ (A : Matrix (Fin n) (Fin n) ℝ) *ᵥ v.ofLp := by
      simpa using hA_pd.dotProduct_mulVec_nonneg v.ofLp
    have hdotAB := symm_le_iff_dotProduct.mp hAB v.ofLp
    have hdotA : v.ofLp ⬝ᵥ (A : Matrix (Fin n) (Fin n) ℝ) *ᵥ v.ofLp = 0 := by linarith
    apply PiLp.ext
    simpa [Matrix.toLpLin_apply] using
      congr_fun (posSemidef_mulVec_eq_zero_of_dotProduct_eq_zero hA_pd hdotA)
  have hrange : LinearMap.range (A : Matrix (Fin n) (Fin n) ℝ).mulVecLin ≤
      LinearMap.range (B : Matrix (Fin n) (Fin n) ℝ).mulVecLin := by
    rw [range_mulVecLin_eq_orthogonal_ker A, range_mulVecLin_eq_orthogonal_ker B]
    exact Submodule.map_mono (Submodule.orthogonal_le hker)
  exact ⟨hrange, Submodule.finrank_mono hrange⟩

end RangeAndRankMonotone

section RankOneRepresentationAndAlpha

private lemma dotProduct_rankOneProjOfUnitVec {n : ℕ} (x : EuclideanSpace ℝ (Fin n))
    (hx : ‖x‖ = 1) (v : Fin n → ℝ) :
    v ⬝ᵥ ((rankOneProjOfUnitVec x hx).1 : Matrix (Fin n) (Fin n) ℝ) *ᵥ v =
      ⟪x, WithLp.toLp 2 v⟫_ℝ ^ 2 := by
  have h1 : ⟪x, WithLp.toLp 2 v⟫_ℝ = x.ofLp ⬝ᵥ v := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]; simp
  rw [h1]
  simp only [coe_rankOneProjOfUnitVec, dotProduct, Matrix.mulVec, Matrix.vecMulVec_apply,
    Finset.mul_sum, Finset.sum_mul, sq]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring

private lemma rankOneProjOfUnitVec_mulVec_self {n : ℕ} (x : EuclideanSpace ℝ (Fin n))
    (hx : ‖x‖ = 1) :
    ((rankOneProjOfUnitVec x hx).1 : Matrix (Fin n) (Fin n) ℝ) *ᵥ x.ofLp = x.ofLp := by
  ext i
  simp only [coe_rankOneProjOfUnitVec, Matrix.mulVec, Matrix.vecMulVec_apply, dotProduct]
  have hsum : ∑ j : Fin n, x.ofLp i * x.ofLp j * x.ofLp j =
      x.ofLp i * ∑ j : Fin n, x.ofLp j * x.ofLp j := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hsum]
  change x.ofLp i * (x.ofLp ⬝ᵥ x.ofLp) = x.ofLp i
  rw [unitVec_dotProduct_self x hx, mul_one]

/-- Every rank-one projection `P ∈ P_n^1` has the form `P = x xᵀ` for a unit vector
`x ∈ EuclideanSpace ℝ (Fin n)`. -/
theorem exists_rankOneProjOfUnitVec {n : ℕ} (P : RankOneProj n) :
    ∃ (x : EuclideanSpace ℝ (Fin n)) (hx : ‖x‖ = 1), P = rankOneProjOfUnitVec x hx := by
  have hr : Module.finrank ℝ (LinearMap.range (P.1 : Matrix (Fin n) (Fin n) ℝ).toEuclideanLin) =
      1 := by
    have hlin : (LinearMap.range (P.1 : Matrix (Fin n) (Fin n) ℝ).mulVecLin).map
        (WithLp.linearEquiv 2 ℝ (Fin n → ℝ)).symm.toLinearMap =
        LinearMap.range (P.1 : Matrix (Fin n) (Fin n) ℝ).toEuclideanLin := by
      ext v
      simp only [Submodule.mem_map, LinearEquiv.coe_coe, WithLp.linearEquiv_symm_apply,
        LinearMap.mem_range, Matrix.mulVecLin_apply]
      refine ⟨fun ⟨_, ⟨y, rfl⟩, hy⟩ ↦ ⟨WithLp.toLp 2 y, PiLp.ext fun i ↦ by
        have hi := congr_fun (congr_arg WithLp.ofLp hy) i
        simpa [Matrix.toLpLin_apply] using hi⟩,
        fun ⟨y, hy⟩ ↦ ⟨(P.1 : Matrix (Fin n) (Fin n) ℝ) *ᵥ y.ofLp, ⟨y.ofLp, rfl⟩,
          PiLp.ext fun i ↦ by
            simpa [Matrix.toLpLin_apply] using congr_fun (congr_arg WithLp.ofLp hy) i⟩⟩
    rw [← hlin, LinearEquiv.finrank_map_eq]
    exact P.2.2
  obtain ⟨v, hv_ne, hv_span⟩ := finrank_eq_one_iff'.mp hr
  have hnorm_ne : ‖(v : EuclideanSpace ℝ (Fin n))‖ ≠ 0 :=
    norm_ne_zero_iff.mpr fun h ↦ hv_ne (Subtype.ext h)
  let x : EuclideanSpace ℝ (Fin n) :=
    ‖(v : EuclideanSpace ℝ (Fin n))‖⁻¹ • (v : EuclideanSpace ℝ (Fin n))
  have hx : ‖x‖ = 1 := by simp [x, norm_smul, inv_mul_cancel₀ hnorm_ne]
  have hPx : (P.1 : Matrix (Fin n) (Fin n) ℝ).toEuclideanLin x = x := by
    obtain ⟨w, hw⟩ := v.2
    have hsm : (P.1 : Matrix (Fin n) (Fin n) ℝ).toEuclideanLin
        (‖(v : EuclideanSpace ℝ (Fin n))‖⁻¹ • w) = x := by rw [map_smul, hw]
    rw [← hsm]
    apply PiLp.ext; intro i
    have hidem := congr_fun (congr_arg (fun M ↦ M *ᵥ (‖(v : EuclideanSpace ℝ (Fin n))‖⁻¹ •
      w).ofLp) P.2.1) i
    rw [← Matrix.mulVec_mulVec] at hidem
    simpa only [Matrix.toLpLin_apply] using hidem
  refine ⟨x, hx, Subtype.ext (ext_symm ?_)⟩
  apply Matrix.toEuclideanLin.injective
  ext z
  obtain ⟨c, hc⟩ := hv_span ⟨(P.1 : Matrix (Fin n) (Fin n) ℝ).toEuclideanLin z,
    LinearMap.mem_range_self _ z⟩
  have hPz : (P.1 : Matrix (Fin n) (Fin n) ℝ).toEuclideanLin z =
      (c * ‖(v : EuclideanSpace ℝ (Fin n))‖) • x := by
    have hc' := congr_arg Subtype.val hc
    simp only [Submodule.coe_smul] at hc'
    rw [← hc', smul_smul, mul_assoc, mul_inv_cancel₀ hnorm_ne, mul_one]
  have hsym : (P.1 : Matrix (Fin n) (Fin n) ℝ).toEuclideanLin.IsSymmetric :=
    Matrix.isSymmetric_toEuclideanLin_iff.mpr (symm_isHermitian P.1)
  have hcoeff : c * ‖(v : EuclideanSpace ℝ (Fin n))‖ = ⟪x, z⟫_ℝ := by
    calc c * ‖(v : EuclideanSpace ℝ (Fin n))‖
      _ = (c * ‖(v : EuclideanSpace ℝ (Fin n))‖) * ⟪x, x⟫_ℝ := by
          rw [real_inner_self_eq_norm_sq, hx, one_pow, mul_one]
      _ = ⟪x, (c * ‖(v : EuclideanSpace ℝ (Fin n))‖) • x⟫_ℝ :=
          (inner_smul_right x x _).symm
      _ = ⟪x, (P.1 : Matrix (Fin n) (Fin n) ℝ).toEuclideanLin z⟫_ℝ := by rw [← hPz]
      _ = ⟪(P.1 : Matrix (Fin n) (Fin n) ℝ).toEuclideanLin x, z⟫_ℝ := (hsym x z).symm
      _ = ⟪x, z⟫_ℝ := by rw [hPx]
  rw [hPz, hcoeff, coe_rankOneProjOfUnitVec]
  apply congr_fun (congr_arg WithLp.ofLp (by
    apply PiLp.ext; intro i
    have hinner : ⟪x, z⟫_ℝ = x.ofLp ⬝ᵥ z.ofLp := by
      rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]; simp
    simp only [Matrix.toLpLin_apply, PiLp.smul_apply, smul_eq_mul, Matrix.mulVec,
      Matrix.vecMulVec_apply, hinner]
    change (x.ofLp ⬝ᵥ z.ofLp) * x.ofLp i = ∑ j : Fin n, x.ofLp i * x.ofLp j * z.ofLp j
    rw [dotProduct, Finset.sum_mul]
    exact Finset.sum_congr rfl fun j _ ↦ by ring))

/-- The range of `rankOneProjOfUnitVec x hx` is `span {x.ofLp}`. -/
theorem range_mulVecLin_rankOneProjOfUnitVec {n : ℕ} (x : EuclideanSpace ℝ (Fin n))
    (hx : ‖x‖ = 1) :
    LinearMap.range ((rankOneProjOfUnitVec x hx).1 : Matrix (Fin n) (Fin n) ℝ).mulVecLin =
      Submodule.span ℝ {x.ofLp} := by
  have hmulVec : ∀ w : Fin n → ℝ,
      Matrix.vecMulVec x.ofLp x.ofLp *ᵥ w = (x.ofLp ⬝ᵥ w) • x.ofLp := by
    intro w; ext i
    simp only [Matrix.mulVec, Matrix.vecMulVec_apply, dotProduct, Pi.smul_apply, smul_eq_mul,
      Finset.sum_mul]
    exact Finset.sum_congr rfl fun k _ ↦ by ring
  rw [coe_rankOneProjOfUnitVec]
  refine le_antisymm ?_ ?_
  · rintro y ⟨w, rfl⟩
    rw [Matrix.mulVecLin_apply, hmulVec]
    exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)
  · rw [Submodule.span_singleton_le_iff_mem]
    refine ⟨x.ofLp, ?_⟩
    rw [Matrix.mulVecLin_apply, hmulVec, unitVec_dotProduct_self x hx, one_smul]

/-- For any matrix `M`, `tr(M (x xᵀ)) = ⟪x, M x⟫`. -/
theorem trace_mul_rankOneProjOfUnitVec {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (hx : ‖x‖ = 1) :
    (M * (rankOneProjOfUnitVec x hx).1).trace = ⟪x, M.toEuclideanLin x⟫_ℝ := by
  rw [coe_rankOneProjOfUnitVec, inner_toEuclideanLin_eq_dotProduct]
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.vecMulVec_apply,
    dotProduct, Matrix.mulVec, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  change M i j * (x.ofLp j * x.ofLp i) = x.ofLp i * (M i j * x.ofLp j)
  ring

/-- Every rank-one projection has trace `1`. -/
theorem trace_rankOneProjOfUnitVec {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) (hx : ‖x‖ = 1) :
    ((rankOneProjOfUnitVec x hx).1 : Matrix (Fin n) (Fin n) ℝ).trace = 1 := by
  have h := trace_mul_rankOneProjOfUnitVec (1 : Matrix (Fin n) (Fin n) ℝ) x hx
  rw [Matrix.one_mul, inner_toEuclideanLin_eq_dotProduct, Matrix.one_mulVec,
    unitVec_dotProduct_self x hx] at h
  exact h

/-- `0` belongs to `{t : ℝ | A + t • P ≤ B}` whenever `A ≤ B`. -/
theorem zero_mem_alpha_set {n : ℕ} {A B : SymmetricMatrix n} (P : RankOneProj n) (hAB : A ≤ B) :
    (0 : ℝ) ∈ {t : ℝ | A + t • P.1 ≤ B} := by
  simpa using hAB

private lemma alpha_mem_le_norm {n : ℕ} {A B : SymmetricMatrix n} (P : RankOneProj n)
    {t : ℝ} (ht : A + t • P.1 ≤ B) :
    t ≤ ‖(B : Matrix (Fin n) (Fin n) ℝ) - (A : Matrix (Fin n) (Fin n) ℝ)‖ := by
  obtain ⟨x, hx, rfl⟩ := exists_rankOneProjOfUnitVec P
  have hq := symm_le_iff_dotProduct.mp ht x.ofLp
  simp only [coe_add_symm, coe_smul_symm, Matrix.add_mulVec, Matrix.smul_mulVec, dotProduct_add,
    dotProduct_smul, smul_eq_mul, rankOneProjOfUnitVec_mulVec_self, unitVec_dotProduct_self x hx,
    mul_one] at hq
  have hBA_herm : ((B : Matrix (Fin n) (Fin n) ℝ) - (A : Matrix (Fin n) (Fin n) ℝ)).IsHermitian :=
    (symm_isHermitian B).sub (symm_isHermitian A)
  have hnorm_bound := (hermitian_norm_le_iff hBA_herm (norm_nonneg _)).mp le_rfl x hx
  rw [inner_toEuclideanLin_eq_dotProduct, Matrix.sub_mulVec, dotProduct_sub, abs_le] at hnorm_bound
  linarith [hq, hnorm_bound.2]

/-- The set `{t : ℝ | A + t • P ≤ B}` is bounded above by `‖B - A‖`. -/
theorem bddAbove_alpha_set {n : ℕ} (A : SymmetricMatrix n) (P : RankOneProj n)
    (B : SymmetricMatrix n) :
    BddAbove {t : ℝ | A + t • P.1 ≤ B} :=
  ⟨‖(B : Matrix (Fin n) (Fin n) ℝ) - (A : Matrix (Fin n) (Fin n) ℝ)‖,
    fun _ ht ↦ alpha_mem_le_norm P ht⟩

/-- For `A ≤ B` and `P ∈ P_n^1`, `0 ≤ α(A, P; B)`. -/
theorem alpha_nonneg {n : ℕ} {A B : SymmetricMatrix n} (P : RankOneProj n) (hAB : A ≤ B) :
    0 ≤ alpha A P B :=
  le_csSup (bddAbove_alpha_set A P B) (zero_mem_alpha_set P hAB)

/-- For `A ≤ B` and `P ∈ P_n^1`, `α(A, P; B) ≤ ‖B - A‖`. -/
theorem alpha_le_norm {n : ℕ} {A B : SymmetricMatrix n} (P : RankOneProj n) (hAB : A ≤ B) :
    alpha A P B ≤ ‖(B : Matrix (Fin n) (Fin n) ℝ) - (A : Matrix (Fin n) (Fin n) ℝ)‖ :=
  csSup_le ⟨0, zero_mem_alpha_set P hAB⟩ fun _ ht ↦ alpha_mem_le_norm P ht

/-- For `A ≤ B`, the supremum `α(A, P; B)` is attained: `A + α(A, P; B) • P ≤ B`. -/
theorem add_alpha_smul_le {n : ℕ} {A B : SymmetricMatrix n} (P : RankOneProj n) (hAB : A ≤ B) :
    A + alpha A P B • P.1 ≤ B := by
  have hclosed : IsClosed {t : ℝ | A + t • P.1 ≤ B} :=
    isClosed_Iic.preimage (continuous_const.add (continuous_id.smul continuous_const))
  exact hclosed.csSup_mem ⟨0, zero_mem_alpha_set P hAB⟩ (bddAbove_alpha_set A P B)

/-- For `A ≤ B` and `t : ℝ`, `t ≤ α(A, P; B) ↔ A + t • P ≤ B`. -/
theorem le_alpha_iff {n : ℕ} {A B : SymmetricMatrix n} (P : RankOneProj n) (hAB : A ≤ B)
    (t : ℝ) :
    t ≤ alpha A P B ↔ A + t • P.1 ≤ B := by
  refine ⟨fun ht ↦ ?_, fun ht ↦ le_csSup (bddAbove_alpha_set A P B) ht⟩
  have hdiff : 0 ≤ (alpha A P B - t) • P.1 :=
    symm_le_iff.mpr (by simpa using P.2.posSemidef.smul (sub_nonneg.mpr ht))
  have hsum : A + alpha A P B • P.1 = (alpha A P B - t) • P.1 + (A + t • P.1) := by
    rw [add_comm ((alpha A P B - t) • P.1), add_assoc, ← add_smul, add_sub_cancel]
  have hle := add_le_add_right hdiff (A + t • P.1)
  rw [add_zero, add_comm (A + t • P.1) _, ← hsum] at hle
  exact hle.trans (add_alpha_smul_le P hAB)

private lemma symm_moorePenroseInverse_apply_mem_range {n : ℕ}
    {T : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n)}
    (hTsym : T.IsSymmetric) {x : EuclideanSpace ℝ (Fin n)} (hxT : x ∈ T.range) :
    T.moorePenroseInverse x = (hTsym.rangeEquiv.symm ⟨x, hxT⟩ : EuclideanSpace ℝ (Fin n)) := by
  have hproj : T.range.orthogonalProjectionOnto x = ⟨x, hxT⟩ :=
    Subtype.ext (Submodule.starProjection_eq_self_iff.mpr hxT)
  rw [hTsym.moorePenroseInverse_eq_rangeEquiv_symm_comp]; simp [hproj]

/-- The symmetric Moore–Penrose inverse `S† ∈ S_n` of a real symmetric matrix `S ∈ S_n`. -/
noncomputable def symmMPInv {n : ℕ} (S : SymmetricMatrix n) : SymmetricMatrix n :=
  symmOf
    (LinearMap.toMatrixOrthonormal (EuclideanSpace.basisFun (Fin n) ℝ)
      (S : Matrix (Fin n) (Fin n) ℝ).toEuclideanLin.moorePenroseInverse)
    (by
      rw [← Matrix.isSymmetric_toEuclideanLin_iff]
      have hsym : (S : Matrix (Fin n) (Fin n) ℝ).toEuclideanLin.IsSymmetric :=
        Matrix.isSymmetric_toEuclideanLin_iff.mpr (symm_isHermitian S)
      have hadj : (S : Matrix (Fin n) (Fin n) ℝ).toEuclideanLin.moorePenroseInverse.adjoint =
          (S : Matrix (Fin n) (Fin n) ℝ).toEuclideanLin.moorePenroseInverse := by
        rw [← LinearMap.moorePenroseInverse_adjoint, hsym.adjoint_eq]
      have hlin : (LinearMap.toMatrixOrthonormal (EuclideanSpace.basisFun (Fin n) ℝ)
          (S : Matrix (Fin n) (Fin n) ℝ).toEuclideanLin.moorePenroseInverse).toEuclideanLin =
          (S : Matrix (Fin n) (Fin n) ℝ).toEuclideanLin.moorePenroseInverse := by
        ext v; simp [Matrix.toEuclideanLin_eq_toLin_orthonormal]
      rw [hlin]
      intro u v
      have h := LinearMap.adjoint_inner_right
        (S : Matrix (Fin n) (Fin n) ℝ).toEuclideanLin.moorePenroseInverse u v
      rw [hadj] at h
      exact h.symm)

@[simp]
theorem toEuclideanLin_symmMPInv {n : ℕ} (S : SymmetricMatrix n) :
    (symmMPInv S : Matrix (Fin n) (Fin n) ℝ).toEuclideanLin =
      (S : Matrix (Fin n) (Fin n) ℝ).toEuclideanLin.moorePenroseInverse := by
  ext v; simp [symmMPInv, Matrix.toEuclideanLin_eq_toLin_orthonormal]

/-- **Lemma `sformula` (range case)**: If `A ≤ B` and `P = x xᵀ` with `x ∈ Im(B - A)`, then
`α(A, P; B) = (tr((B - A)† P))⁻¹ = (⟪x, (B - A)† x⟫)⁻¹ > 0`. -/
theorem lemma_sformula_mem_range {n : ℕ} {A B : SymmetricMatrix n} (hAB : A ≤ B)
    (x : EuclideanSpace ℝ (Fin n)) (hx : ‖x‖ = 1)
    (hx_mem : x.ofLp ∈ LinearMap.range
      ((B : Matrix (Fin n) (Fin n) ℝ) - (A : Matrix (Fin n) (Fin n) ℝ)).mulVecLin) :
    let P := rankOneProjOfUnitVec x hx
    alpha A P B = (((symmMPInv (B - A) : Matrix (Fin n) (Fin n) ℝ) * P.1).trace)⁻¹ ∧
      alpha A P B = (⟪x, (symmMPInv (B - A) : Matrix (Fin n) (Fin n) ℝ).toEuclideanLin x⟫_ℝ)⁻¹ ∧
      0 < alpha A P B := by
  intro P
  set D : SymmetricMatrix n := B - A
  set T := (D : Matrix (Fin n) (Fin n) ℝ).toEuclideanLin
  have hTsym : T.IsSymmetric := Matrix.isSymmetric_toEuclideanLin_iff.mpr (symm_isHermitian D)
  have hD_pd : (D : Matrix (Fin n) (Fin n) ℝ).PosSemidef := by
    simpa [D] using symm_le_iff.mp hAB
  have hTpos : T.IsPositive :=
    ⟨hTsym, fun u ↦ by
      rw [RCLike.re_to_real, real_inner_comm, inner_toEuclideanLin_eq_dotProduct]
      simpa using hD_pd.dotProduct_mulVec_nonneg u.ofLp⟩
  have hxT : x ∈ T.range := by
    obtain ⟨w, hw⟩ := hx_mem
    refine ⟨WithLp.toLp 2 w, PiLp.ext fun i ↦ ?_⟩
    simpa [T, D, Matrix.toLpLin_apply] using congr_fun hw i
  let y : T.range := hTsym.rangeEquiv.symm ⟨x, hxT⟩
  have hy_eq : T.moorePenroseInverse x = (y : EuclideanSpace ℝ (Fin n)) :=
    symm_moorePenroseInverse_apply_mem_range hTsym hxT
  have hTy : T (y : EuclideanSpace ℝ (Fin n)) = x := hTsym.apply_rangeEquiv_symm ⟨x, hxT⟩
  have hy_ne : (y : EuclideanSpace ℝ (Fin n)) ≠ 0 := fun hy0 ↦ by
    rw [hy0, map_zero] at hTy; rw [← hTy, norm_zero] at hx; norm_num at hx
  set c : ℝ := ⟪x, T.moorePenroseInverse x⟫_ℝ
  have hc_eq : c = ⟪(y : EuclideanSpace ℝ (Fin n)), x⟫_ℝ := by
    rw [show c = ⟪x, T.moorePenroseInverse x⟫_ℝ from rfl, hy_eq, real_inner_comm]
  have hc_pos : 0 < c := by
    have hpos := hTpos.re_inner_pos_of_mem_range y.2 hy_ne
    rw [RCLike.re_to_real, hTy, real_inner_comm, ← hc_eq] at hpos; exact hpos
  have hiff : ∀ t : ℝ, A + t • P.1 ≤ B ↔ t ≤ c⁻¹ := fun t ↦ by
    have hle_iff : A + t • P.1 ≤ B ↔
        ∀ u : EuclideanSpace ℝ (Fin n), t * ⟪x, u⟫_ℝ ^ 2 ≤ ⟪u, T u⟫_ℝ := by
      rw [symm_le_iff_dotProduct]
      refine ⟨fun hall u ↦ ?_, fun hu v ↦ ?_⟩
      · have hq := hall u.ofLp; dsimp only [P] at hq
        simp only [coe_add_symm, coe_smul_symm, Matrix.add_mulVec, Matrix.smul_mulVec,
          dotProduct_add, dotProduct_smul, smul_eq_mul, dotProduct_rankOneProjOfUnitVec,
          WithLp.toLp_ofLp] at hq
        rw [inner_toEuclideanLin_eq_dotProduct]
        simp only [D, coe_sub_symm, Matrix.sub_mulVec, dotProduct_sub]; linarith
      · have hq := hu (WithLp.toLp 2 v); rw [inner_toEuclideanLin_eq_dotProduct] at hq
        simp only [D, coe_sub_symm, Matrix.sub_mulVec, dotProduct_sub] at hq
        dsimp only [P]
        simp only [coe_add_symm, coe_smul_symm, Matrix.add_mulVec, Matrix.smul_mulVec,
          dotProduct_add, dotProduct_smul, smul_eq_mul, dotProduct_rankOneProjOfUnitVec]
        linarith
    rw [hle_iff]
    refine ⟨fun hall ↦ ?_, fun htc u ↦ ?_⟩
    · have h1 := hall (y : EuclideanSpace ℝ (Fin n))
      rw [hTy, ← hc_eq] at h1
      have hxy : ⟪x, (y : EuclideanSpace ℝ (Fin n))⟫_ℝ = c := by rw [real_inner_comm, ← hc_eq]
      rw [hxy] at h1
      have htc : t * c ≤ 1 := by
        by_contra hgt; push Not at hgt
        have : c < t * c ^ 2 := by nlinarith
        linarith
      exact ((le_div_iff₀ hc_pos).mpr htc).trans_eq (one_div c)
    · by_cases ht0 : t ≤ 0
      · have hTu : 0 ≤ ⟪u, T u⟫_ℝ := by
          have := hTpos.re_inner_nonneg_left u; rwa [RCLike.re_to_real, real_inner_comm] at this
        exact (mul_nonpos_of_nonpos_of_nonneg ht0 (sq_nonneg _)).trans hTu
      · push Not at ht0
        let a : ℝ := ⟪x, u⟫_ℝ / c
        let z : EuclideanSpace ℝ (Fin n) := u - a • (y : EuclideanSpace ℝ (Fin n))
        have hz : 0 ≤ ⟪z, T z⟫_ℝ := by
          have := hTpos.re_inner_nonneg_left z; rwa [RCLike.re_to_real, real_inner_comm] at this
        have hzy : ⟪(y : EuclideanSpace ℝ (Fin n)), T u⟫_ℝ = ⟪x, u⟫_ℝ := by
          rw [← hTsym (y : EuclideanSpace ℝ (Fin n)) u, hTy]
        have hexp : ⟪z, T z⟫_ℝ = ⟪u, T u⟫_ℝ - ⟪x, u⟫_ℝ ^ 2 / c := by
          simp only [z, map_sub, map_smul, inner_sub_left, inner_sub_right, inner_smul_left,
            inner_smul_right, RCLike.conj_to_real, hzy, hTy, real_inner_comm x u, ← hc_eq, a]
          field_simp [hc_pos.ne']; ring
        rw [hexp] at hz
        calc t * ⟪x, u⟫_ℝ ^ 2
          _ ≤ c⁻¹ * ⟪x, u⟫_ℝ ^ 2 := mul_le_mul_of_nonneg_right htc (sq_nonneg _)
          _ = ⟪x, u⟫_ℝ ^ 2 / c := by rw [div_eq_inv_mul]
          _ ≤ ⟪u, T u⟫_ℝ := sub_nonneg.mp hz
  have hset : {t : ℝ | A + t • P.1 ≤ B} = Set.Iic c⁻¹ := by ext t; exact hiff t
  have halpha : alpha A P B = c⁻¹ := by rw [alpha_def, hset, csSup_Iic]
  have htr_c : ((symmMPInv (B - A) : Matrix (Fin n) (Fin n) ℝ) * P.1).trace = c := by
    rw [trace_mul_rankOneProjOfUnitVec, toEuclideanLin_symmMPInv]
  exact ⟨by rw [halpha, htr_c], by rw [halpha, toEuclideanLin_symmMPInv],
    by rw [halpha]; exact inv_pos.mpr hc_pos⟩

/-- **Lemma `sformula` (outside range)**: If `A ≤ B` and `P = x xᵀ` with `x ∉ Im(B - A)`, then
`α(A, P; B) = 0`. -/
theorem lemma_sformula_not_mem_range {n : ℕ} {A B : SymmetricMatrix n} (hAB : A ≤ B)
    (x : EuclideanSpace ℝ (Fin n)) (hx : ‖x‖ = 1)
    (hx_not : x.ofLp ∉ LinearMap.range
      ((B : Matrix (Fin n) (Fin n) ℝ) - (A : Matrix (Fin n) (Fin n) ℝ)).mulVecLin) :
    alpha A (rankOneProjOfUnitVec x hx) B = 0 := by
  let P := rankOneProjOfUnitVec x hx
  refine le_antisymm ?_ (alpha_nonneg P hAB)
  refine csSup_le ⟨0, zero_mem_alpha_set P hAB⟩ fun t ht ↦ ?_
  by_contra hpos; push Not at hpos
  have hle : t • P.1 ≤ B - A := by simpa [add_sub_cancel_left] using sub_le_sub_right ht A
  have hnonneg_tP : 0 ≤ t • P.1 := symm_le_iff.mpr (by simpa using P.2.posSemidef.smul hpos.le)
  have hrange := (lemma_trvtrv hnonneg_tP hle).1
  have hx_in : x.ofLp ∈ LinearMap.range ((t • P.1 : SymmetricMatrix n) :
      Matrix (Fin n) (Fin n) ℝ).mulVecLin := by
    obtain ⟨w, hw⟩ := (range_mulVecLin_rankOneProjOfUnitVec x hx).ge
      (Submodule.mem_span_singleton_self _)
    refine ⟨t⁻¹ • w, ?_⟩
    rw [Matrix.mulVecLin_apply, coe_smul_symm, Matrix.smul_mulVec, Matrix.mulVec_smul,
      smul_smul, mul_inv_cancel₀ hpos.ne', one_smul, ← Matrix.mulVecLin_apply, hw]
  exact hx_not (hrange hx_in)

/-- When `A < B` in the strict Loewner order, `α(A, P; B) = (tr((B - A)⁻¹ P))⁻¹ > 0` for every
`P ∈ P_n^1`. -/
theorem alpha_eq_inv_trace_of_strictlyLoewnerLT {n : ℕ} {A B : SymmetricMatrix n}
    (hAB : StrictlyLoewnerLT A B) (P : RankOneProj n) :
    alpha A P B =
      ((((B : Matrix (Fin n) (Fin n) ℝ) - (A : Matrix (Fin n) (Fin n) ℝ))⁻¹ * P.1).trace)⁻¹ ∧
      0 < alpha A P B := by
  obtain ⟨x, hx, rfl⟩ := exists_rankOneProjOfUnitVec P
  set D : Matrix (Fin n) (Fin n) ℝ :=
    (B : Matrix (Fin n) (Fin n) ℝ) - (A : Matrix (Fin n) (Fin n) ℝ)
  have hD : D.PosDef := hAB
  let _ : Invertible D := hD.isUnit.invertible
  have hDDinv : D.toEuclideanLin.comp D⁻¹.toEuclideanLin = LinearMap.id := by
    ext v i; simp [Matrix.toLpLin_apply, Matrix.mulVec_mulVec]
  have hDinvD : D⁻¹.toEuclideanLin.comp D.toEuclideanLin = LinearMap.id := by
    ext v i; simp [Matrix.toLpLin_apply, Matrix.mulVec_mulVec]
  let e : EuclideanSpace ℝ (Fin n) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin n) :=
    LinearEquiv.ofLinearMap D.toEuclideanLin D⁻¹.toEuclideanLin hDDinv hDinvD
  have hx_mem : x.ofLp ∈ LinearMap.range D.mulVecLin := by
    obtain ⟨u, hu⟩ := e.surjective x
    refine ⟨u.ofLp, funext fun i ↦ ?_⟩
    have hi := congr_arg (fun z : EuclideanSpace ℝ (Fin n) ↦ z.ofLp i) hu
    simpa [e, Matrix.toLpLin_apply] using hi
  obtain ⟨h1, _, hpos⟩ := lemma_sformula_mem_range hAB.le x hx hx_mem
  have hmp_eq : (symmMPInv (B - A) : Matrix (Fin n) (Fin n) ℝ) = D⁻¹ := by
    apply Matrix.toEuclideanLin.injective; rw [toEuclideanLin_symmMPInv]
    exact e.moorePenroseInverse_eq_symm
  rw [hmp_eq] at h1; exact ⟨h1, hpos⟩

end RankOneRepresentationAndAlpha

section RankOneCorollaries

/-- **Corollary `picnar`**: If `A < B` in `S_n` and `P ∈ P_n^1`, then `B - (A + t • P)` is
invertible when `t ≠ α(A, P; B)` and has rank `n - 1` when `t = α(A, P; B)`. -/
theorem corollary_picnar {n : ℕ} {A B : SymmetricMatrix n} (hAB : StrictlyLoewnerLT A B)
    (P : RankOneProj n) (t : ℝ) :
    (t ≠ alpha A P B → IsUnit ((B : Matrix (Fin n) (Fin n) ℝ) - (A + t • P.1))) ∧
      (t = alpha A P B → ((B : Matrix (Fin n) (Fin n) ℝ) - (A + t • P.1)).rank = n - 1) := by
  obtain ⟨x, hx, rfl⟩ := exists_rankOneProjOfUnitVec P
  set D : Matrix (Fin n) (Fin n) ℝ :=
    (B : Matrix (Fin n) (Fin n) ℝ) - (A : Matrix (Fin n) (Fin n) ℝ)
  have hD : D.PosDef := hAB
  let _ : Invertible D := hD.isUnit.invertible
  obtain ⟨halpha_eq, halpha_pos⟩ :=
    alpha_eq_inv_trace_of_strictlyLoewnerLT hAB (rankOneProjOfUnitVec x hx)
  set α : ℝ := alpha A (rankOneProjOfUnitVec x hx) B
  let w : Fin n → ℝ := D⁻¹ *ᵥ x.ofLp
  have hxw : x.ofLp ⬝ᵥ w = α⁻¹ := by
    have htr : (D⁻¹ * (rankOneProjOfUnitVec x hx).1).trace = α⁻¹ := by rw [halpha_eq, inv_inv]
    rwa [trace_mul_rankOneProjOfUnitVec, inner_toEuclideanLin_eq_dotProduct] at htr
  have hxw_ne : x.ofLp ⬝ᵥ w ≠ 0 := by rw [hxw]; exact inv_ne_zero halpha_pos.ne'
  let M : Matrix (Fin n) (Fin n) ℝ := 1 - t • Matrix.vecMulVec w x.ofLp
  have hfac : (B : Matrix (Fin n) (Fin n) ℝ) - (A + t • (rankOneProjOfUnitVec x hx).1) =
      D * M := by
    have hDw : D * Matrix.vecMulVec w x.ofLp = Matrix.vecMulVec x.ofLp x.ofLp := by
      ext i j
      simp only [Matrix.mul_apply, Matrix.vecMulVec_apply, w, Matrix.mulVec, dotProduct]
      have hsum : (∑ k : Fin n, D i k * ∑ l : Fin n, D⁻¹ k l * x.ofLp l) = x.ofLp i := by
        have hmul := congr_arg (fun N : Matrix (Fin n) (Fin n) ℝ ↦ N *ᵥ x.ofLp)
          (Matrix.mul_inv_of_invertible D)
        rw [← Matrix.mulVec_mulVec, Matrix.one_mulVec] at hmul
        simpa [Matrix.mulVec, dotProduct] using congr_fun hmul i
      calc ∑ k : Fin n, D i k * ((∑ l : Fin n, D⁻¹ k l * x.ofLp l) * x.ofLp j)
        _ = (∑ k : Fin n, D i k * ∑ l : Fin n, D⁻¹ k l * x.ofLp l) * x.ofLp j := by
            rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun k _ ↦ by ring
        _ = x.ofLp i * x.ofLp j := by rw [hsum]
    simp only [M, coe_rankOneProjOfUnitVec, Matrix.mul_sub, Matrix.mul_one, Matrix.mul_smul,
      hDw, D]
    abel
  have hM_apply : ∀ v : Fin n → ℝ, M *ᵥ v = v - (t * (x.ofLp ⬝ᵥ v)) • w := fun v ↦ by
    ext i
    simp only [M, Matrix.mulVec, dotProduct, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
      Matrix.sub_apply, Matrix.one_apply, Matrix.smul_apply, Matrix.vecMulVec_apply,
      sub_mul, ite_mul, one_mul, zero_mul, Finset.sum_sub_distrib, Finset.mul_sum]
    congr 1
    · simp
    · rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun j _ ↦ by ring
  refine ⟨fun hne ↦ ?_, fun heq ↦ ?_⟩
  · rw [hfac]; refine hD.isUnit.mul ?_
    have hinj : Function.Injective M.mulVecLin :=
      (injective_iff_map_eq_zero M.mulVecLin).mpr fun v hv ↦ by
        have hv_eq : v = (t * (x.ofLp ⬝ᵥ v)) • w :=
          sub_eq_zero.mp (by simpa [Matrix.mulVecLin_apply, hM_apply] using hv)
        have hdot : x.ofLp ⬝ᵥ v = (t * (x.ofLp ⬝ᵥ v)) * (x.ofLp ⬝ᵥ w) := by
          conv_lhs => rw [hv_eq]; rw [dotProduct_smul, smul_eq_mul]
        rw [hxw] at hdot
        have hxv0 : x.ofLp ⬝ᵥ v = 0 := by
          by_contra hxv
          exact hne (eq_of_mul_inv_eq_one (mul_right_cancel₀ hxv (by linarith)))
        rw [hv_eq, hxv0, mul_zero, zero_smul]
    let eM : (Fin n → ℝ) ≃ₗ[ℝ] (Fin n → ℝ) :=
      LinearEquiv.ofBijective M.mulVecLin ⟨hinj, LinearMap.injective_iff_surjective.mp hinj⟩
    let Minv : Matrix (Fin n) (Fin n) ℝ := LinearMap.toMatrix' eM.symm.toLinearMap
    refine ⟨⟨M, Minv, ?_, ?_⟩, rfl⟩
    · apply Matrix.toLin'.injective; apply LinearMap.ext; intro v
      have h1 : Matrix.toLin' (M * Minv) v = M *ᵥ eM.symm v := by
        rw [Matrix.toLin'_mul, LinearMap.comp_apply, Matrix.toLin'_apply,
          Matrix.toLin'_toMatrix']; rfl
      rw [h1, Matrix.toLin'_one, LinearMap.id_apply]; exact eM.apply_symm_apply v
    · apply Matrix.toLin'.injective; apply LinearMap.ext; intro v
      have h1 : Matrix.toLin' (Minv * M) v = eM.symm (M *ᵥ v) := by
        rw [Matrix.toLin'_mul, LinearMap.comp_apply, Matrix.toLin'_toMatrix',
          Matrix.toLin'_apply]; rfl
      rw [h1, Matrix.toLin'_one, LinearMap.id_apply]; exact eM.symm_apply_apply v
  · rw [hfac]
    have hinjD : Function.Injective D.mulVecLin := fun v₁ v₂ hv ↦ by
      have hv' : D *ᵥ v₁ = D *ᵥ v₂ := hv
      have hinv := congr_arg (fun u ↦ D⁻¹ *ᵥ u) hv'
      rwa [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.inv_mul_of_invertible,
        Matrix.one_mulVec, Matrix.one_mulVec] at hinv
    let eD : (Fin n → ℝ) ≃ₗ[ℝ] (Fin n → ℝ) :=
      LinearEquiv.ofBijective D.mulVecLin ⟨hinjD, LinearMap.injective_iff_surjective.mp hinjD⟩
    have hrank_mul : (D * M).rank = M.rank := by
      rw [Matrix.rank, Matrix.rank, Matrix.mulVecLin_mul, LinearMap.range_comp]
      exact LinearEquiv.finrank_map_eq eD _
    rw [hrank_mul]
    have hker_eq : LinearMap.ker M.mulVecLin = Submodule.span ℝ {w} := by
      ext v
      simp only [LinearMap.mem_ker, Matrix.mulVecLin_apply, hM_apply, sub_eq_zero,
        Submodule.mem_span_singleton]
      refine ⟨fun hv ↦ ⟨t * (x.ofLp ⬝ᵥ v), hv.symm⟩, ?_⟩
      rintro ⟨c, rfl⟩
      rw [dotProduct_smul, smul_eq_mul, hxw, heq, mul_left_comm, mul_inv_cancel₀ halpha_pos.ne',
        mul_one]
    have hw_ne : w ≠ 0 := fun hw0 ↦ hxw_ne (by rw [hw0, dotProduct_zero])
    have hrn := LinearMap.finrank_range_add_finrank_ker M.mulVecLin
    rw [Module.finrank_pi, Fintype.card_fin, hker_eq, finrank_span_singleton hw_ne] at hrn
    change Module.finrank ℝ (LinearMap.range M.mulVecLin) = n - 1; omega

/-- **Corollary `trvdva`**: If `0 < A < B` in `S_n` and `P ∈ P_n^1`, then
`α(0, P; A) < α(0, P; B)`. -/
theorem corollary_trvdva {n : ℕ} {A B : SymmetricMatrix n} (hA : StrictlyLoewnerLT 0 A)
    (hAB : StrictlyLoewnerLT A B) (P : RankOneProj n) :
    alpha 0 P A < alpha 0 P B := by
  have hA_pd : (A : Matrix (Fin n) (Fin n) ℝ).PosDef := by
    simpa [strictlyLoewnerLT_iff] using hA
  have hB : StrictlyLoewnerLT 0 B := hA.trans hAB
  have hB_pd : (B : Matrix (Fin n) (Fin n) ℝ).PosDef := by
    simpa [strictlyLoewnerLT_iff] using hB
  have hinv_le : (B : Matrix (Fin n) (Fin n) ℝ)⁻¹ ≤ (A : Matrix (Fin n) (Fin n) ℝ)⁻¹ :=
    hA_pd.inv_le_inv hAB.le
  obtain ⟨x, hx, rfl⟩ := exists_rankOneProjOfUnitVec P
  obtain ⟨halphaA, _⟩ := alpha_eq_inv_trace_of_strictlyLoewnerLT hA (rankOneProjOfUnitVec x hx)
  obtain ⟨halphaB, hposB⟩ := alpha_eq_inv_trace_of_strictlyLoewnerLT hB (rankOneProjOfUnitVec x hx)
  simp only [coe_zero_symm, sub_zero] at halphaA halphaB
  have hdiff_pd :
      ((A : Matrix (Fin n) (Fin n) ℝ)⁻¹ - (B : Matrix (Fin n) (Fin n) ℝ)⁻¹).PosDef := by
    refine (Matrix.le_iff.mp hinv_le).posDef_iff_isUnit.mpr ?_
    let _ : Invertible (A : Matrix (Fin n) (Fin n) ℝ) := hA_pd.isUnit.invertible
    let _ : Invertible (B : Matrix (Fin n) (Fin n) ℝ) := hB_pd.isUnit.invertible
    have hfac : (A : Matrix (Fin n) (Fin n) ℝ)⁻¹ - (B : Matrix (Fin n) (Fin n) ℝ)⁻¹ =
        (A : Matrix (Fin n) (Fin n) ℝ)⁻¹ *
          ((B : Matrix (Fin n) (Fin n) ℝ) - (A : Matrix (Fin n) (Fin n) ℝ)) *
          (B : Matrix (Fin n) (Fin n) ℝ)⁻¹ := by
      rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc, Matrix.mul_inv_of_invertible,
        Matrix.mul_one, Matrix.inv_mul_of_invertible, Matrix.one_mul]
    rw [hfac]; exact (hA_pd.inv.isUnit.mul hAB.isUnit).mul hB_pd.inv.isUnit
  have hx_ne : x.ofLp ≠ 0 := fun h0 ↦ by
    have : x = 0 := PiLp.ext fun i ↦ congr_fun h0 i
    rw [this, norm_zero] at hx; norm_num at hx
  have hstrict : (((B : Matrix (Fin n) (Fin n) ℝ)⁻¹ * (rankOneProjOfUnitVec x hx).1).trace) <
      (((A : Matrix (Fin n) (Fin n) ℝ)⁻¹ * (rankOneProjOfUnitVec x hx).1).trace) := by
    rw [trace_mul_rankOneProjOfUnitVec, trace_mul_rankOneProjOfUnitVec,
      inner_toEuclideanLin_eq_dotProduct, inner_toEuclideanLin_eq_dotProduct]
    have hq := hdiff_pd.dotProduct_mulVec_pos hx_ne
    simp only [star_trivial, Matrix.sub_mulVec, dotProduct_sub] at hq; linarith
  have htrB_pos : 0 < (((B : Matrix (Fin n) (Fin n) ℝ)⁻¹ *
      (rankOneProjOfUnitVec x hx).1).trace) := by
    have : 0 < ((((B : Matrix (Fin n) (Fin n) ℝ)⁻¹ *
        (rankOneProjOfUnitVec x hx).1).trace))⁻¹ := by rwa [← halphaB]
    exact inv_pos.mp this
  rw [halphaA, halphaB]; exact inv_strictAnti₀ htrB_pos hstrict

/-- Separation consequence of `corollary_trvdva`: if `0 < A < B` and `P ∈ P_n^1`, there exists
`s > 0` with `¬ (s • P ≤ A)` and `s • P ≤ B`. -/
theorem corollary_trvdva_exists_between {n : ℕ} {A B : SymmetricMatrix n}
    (hA : StrictlyLoewnerLT 0 A) (hAB : StrictlyLoewnerLT A B) (P : RankOneProj n) :
    ∃ s : ℝ, 0 < s ∧ ¬ (s • P.1 ≤ A) ∧ s • P.1 ≤ B := by
  have hlt := corollary_trvdva hA hAB P
  have hnonneg := alpha_nonneg P hA.le
  refine ⟨(alpha 0 P A + alpha 0 P B) / 2, by linarith, ?_, ?_⟩
  · rw [← zero_add ((_ / 2) • P.1), ← le_alpha_iff P hA.le]; linarith
  · rw [← zero_add ((_ / 2) • P.1), ← le_alpha_iff P (hA.trans hAB).le]; linarith

private noncomputable def circleUnitVec (θ : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![Real.cos θ, Real.sin θ]

private lemma norm_circleUnitVec (θ : ℝ) : ‖circleUnitVec θ‖ = 1 := by
  have hsq : ‖circleUnitVec θ‖ ^ 2 = 1 := by
    rw [← real_inner_self_eq_norm_sq, EuclideanSpace.inner_eq_star_dotProduct]
    simp only [circleUnitVec, star_trivial, dotProduct, Fin.sum_univ_two,
      Matrix.cons_val_zero, Matrix.cons_val_one]
    linear_combination Real.cos_sq_add_sin_sq θ
  nlinarith [norm_nonneg (circleUnitVec θ)]

private noncomputable def circleProj (θ : ℝ) : RankOneProj 2 :=
  rankOneProjOfUnitVec (circleUnitVec θ) (norm_circleUnitVec θ)

private lemma continuous_circleProj : Continuous circleProj := by
  refine Continuous.subtype_mk (Continuous.subtype_mk ?_ _) _
  refine continuous_pi fun i ↦ continuous_pi fun j ↦ ?_
  dsimp only [circleProj, coe_rankOneProjOfUnitVec, circleUnitVec]
  fin_cases i <;> fin_cases j <;> simp only [Matrix.vecMulVec_apply] <;> fun_prop

/-- **Corollary `trvtriv`**: For `0 < q < t < p`, there exist rank-one projections `P, Q ∈ P_2^1`
such that `t = α(0, Q; p • P + q • (1 - P))`. -/
theorem corollary_trvtriv (t p q : ℝ) (hq : 0 < q) (hqt : q < t) (htp : t < p) :
    ∃ P Q : RankOneProj 2, t = alpha 0 Q (p • P.1 + q • (1 - P.1)) := by
  have hp_pos : 0 < p := hq.trans (hqt.trans htp)
  have ht_pos : 0 < t := hq.trans hqt
  let P : RankOneProj 2 := circleProj 0
  let M : SymmetricMatrix 2 := p • P.1 + q • (1 - P.1)
  have hM_eq : (M : Matrix (Fin 2) (Fin 2) ℝ) = Matrix.diagonal ![p, q] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [M, P, circleProj, circleUnitVec]
  have hM_pd : StrictlyLoewnerLT 0 M := by
    rw [strictlyLoewnerLT_iff, coe_zero_symm, sub_zero, hM_eq, Matrix.posDef_diagonal_iff]
    intro i; fin_cases i <;> simp [hq, hp_pos]
  have hMinv : (M : Matrix (Fin 2) (Fin 2) ℝ)⁻¹ = Matrix.diagonal ![p⁻¹, q⁻¹] := by
    rw [hM_eq]; refine Matrix.inv_eq_right_inv ?_
    ext i j; fin_cases i <;> fin_cases j <;> simp [hp_pos.ne', hq.ne']
  let g : ℝ → ℝ := fun θ ↦ (((M : Matrix (Fin 2) (Fin 2) ℝ)⁻¹ * (circleProj θ).1).trace)
  have hg_eq : ∀ θ : ℝ, g θ = p⁻¹ * Real.cos θ ^ 2 + q⁻¹ * Real.sin θ ^ 2 := fun θ ↦ by
    dsimp only [g, circleProj]
    rw [trace_mul_rankOneProjOfUnitVec, inner_toEuclideanLin_eq_dotProduct, hMinv]
    simp [circleUnitVec, dotProduct, Matrix.mulVec_diagonal, Fin.sum_univ_two, sq, mul_left_comm]
  have hg_cont : Continuous g := by
    rw [show g = fun θ ↦ p⁻¹ * Real.cos θ ^ 2 + q⁻¹ * Real.sin θ ^ 2 from funext hg_eq]; fun_prop
  have hmem : t⁻¹ ∈ Set.Icc (g 0) (g (Real.pi / 2)) := by
    simp only [hg_eq, Real.cos_zero, Real.sin_zero, Real.cos_pi_div_two, Real.sin_pi_div_two]
    norm_num; exact ⟨inv_anti₀ ht_pos htp.le, inv_anti₀ hq hqt.le⟩
  obtain ⟨θ, _, hθ⟩ := intermediate_value_Icc (by positivity : (0 : ℝ) ≤ Real.pi / 2)
    hg_cont.continuousOn hmem
  refine ⟨P, circleProj θ, ?_⟩
  obtain ⟨halpha, _⟩ := alpha_eq_inv_trace_of_strictlyLoewnerLT hM_pd (circleProj θ)
  simp only [coe_zero_symm, sub_zero] at halpha
  rw [halpha]; change t = (g θ)⁻¹; rw [hθ, inv_inv]

end RankOneCorollaries

section AlphaComparisonAndContinuity

/-- **Lemma `less`**: If `A ≤ B₁` and `A ≤ B₂` in `S_n`, then `B₁ ≤ B₂` if and only if
`α(A, P; B₁) ≤ α(A, P; B₂)` for every `P ∈ P_n^1`. -/
theorem lemma_less {n : ℕ} {A B₁ B₂ : SymmetricMatrix n} (hAB₁ : A ≤ B₁) (hAB₂ : A ≤ B₂) :
    B₁ ≤ B₂ ↔ ∀ P : RankOneProj n, alpha A P B₁ ≤ alpha A P B₂ := by
  rw [(sub_le_sub_iff_right A).symm]
  simp_rw [alpha_eq_alpha_sub A _ B₁, alpha_eq_alpha_sub A _ B₂]
  set C₁ : SymmetricMatrix n := B₁ - A; set C₂ : SymmetricMatrix n := B₂ - A
  have hC₁ : 0 ≤ C₁ := sub_nonneg.mpr hAB₁
  have hC₂ : 0 ≤ C₂ := sub_nonneg.mpr hAB₂
  refine ⟨fun h12 P ↦ csSup_le ⟨0, zero_mem_alpha_set P hC₁⟩ fun _ ht ↦
    le_csSup (bddAbove_alpha_set 0 P C₂) (ht.trans h12), fun hall ↦ ?_⟩
  rw [symm_le_iff_dotProduct]; intro v
  let y : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 v
  by_cases hC₁y : (C₁ : Matrix (Fin n) (Fin n) ℝ).toEuclideanLin y = 0
  · have hv0 : (C₁ : Matrix (Fin n) (Fin n) ℝ) *ᵥ v = 0 := by
      ext i; simpa [y, Matrix.toLpLin_apply] using congr_fun (congr_arg WithLp.ofLp hC₁y) i
    rw [hv0, dotProduct_zero]; simpa using symm_le_iff_dotProduct.mp hC₂ v
  · let z : EuclideanSpace ℝ (Fin n) := (C₁ : Matrix (Fin n) (Fin n) ℝ).toEuclideanLin y
    have hznorm : ‖z‖ ≠ 0 := norm_ne_zero_iff.mpr hC₁y
    let x : EuclideanSpace ℝ (Fin n) := ‖z‖⁻¹ • z
    have hx : ‖x‖ = 1 := by simp [x, norm_smul, inv_mul_cancel₀ hznorm]
    let P : RankOneProj n := rankOneProjOfUnitVec x hx
    have hx_mem : x.ofLp ∈ LinearMap.range
        ((C₁ : Matrix (Fin n) (Fin n) ℝ) - (0 : SymmetricMatrix n)).mulVecLin := by
      rw [coe_zero_symm, sub_zero]
      exact ⟨‖z‖⁻¹ • v, by ext i; simp [x, z, y, Matrix.toLpLin_apply]⟩
    obtain ⟨_, halpha1, _⟩ := lemma_sformula_mem_range hC₁ x hx hx_mem
    have hle_P : alpha 0 P C₁ • P.1 ≤ C₂ := by
      simpa using (le_alpha_iff P hC₂ (alpha 0 P C₁)).mp (hall P)
    have hq2 := symm_le_iff_dotProduct.mp hle_P v
    dsimp only [P] at hq2
    simp only [coe_smul_symm, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul,
      dotProduct_rankOneProjOfUnitVec] at hq2
    have hC₁_apply : (C₁ : Matrix (Fin n) (Fin n) ℝ).toEuclideanLin (‖z‖⁻¹ • y) = x := by
      rw [map_smul]
    have hmp_inner : ⟪x, (symmMPInv (C₁ - 0) : Matrix (Fin n) (Fin n) ℝ).toEuclideanLin x⟫_ℝ =
        ⟪x, ‖z‖⁻¹ • y⟫_ℝ := by
      rw [sub_zero, toEuclideanLin_symmMPInv]
      set T := (C₁ : Matrix (Fin n) (Fin n) ℝ).toEuclideanLin
      have hTsym : T.IsSymmetric := Matrix.isSymmetric_toEuclideanLin_iff.mpr (symm_isHermitian C₁)
      have hxT : x ∈ T.range := ⟨‖z‖⁻¹ • y, hC₁_apply⟩
      have hmp_apply : T (T.moorePenroseInverse x) = x := by
        rw [symm_moorePenroseInverse_apply_mem_range hTsym hxT, hTsym.apply_rangeEquiv_symm]
      have horth : ⟪x, (‖z‖⁻¹ • y) - T.moorePenroseInverse x⟫_ℝ = 0 := by
        obtain ⟨u, hu⟩ := hxT
        calc ⟪x, (‖z‖⁻¹ • y) - T.moorePenroseInverse x⟫_ℝ
          _ = ⟪T u, (‖z‖⁻¹ • y) - T.moorePenroseInverse x⟫_ℝ := by rw [hu]
          _ = ⟪u, T ((‖z‖⁻¹ • y) - T.moorePenroseInverse x)⟫_ℝ := hTsym u _
          _ = ⟪u, T (‖z‖⁻¹ • y) - T (T.moorePenroseInverse x)⟫_ℝ := by rw [map_sub]
          _ = 0 := by rw [hC₁_apply, hmp_apply, sub_self, inner_zero_right]
      exact (sub_eq_zero.mp (by rwa [inner_sub_right] at horth)).symm
    have hyC₁y : v ⬝ᵥ (C₁ : Matrix (Fin n) (Fin n) ℝ) *ᵥ v = ⟪y, z⟫_ℝ :=
      (inner_toEuclideanLin_eq_dotProduct _ y y).symm
    have hxy : ⟪x, y⟫_ℝ = ‖z‖⁻¹ * ⟪y, z⟫_ℝ := by
      simp only [x, inner_smul_left, RCLike.conj_to_real, real_inner_comm]
    have hC₁_pd : (C₁ : Matrix (Fin n) (Fin n) ℝ).PosSemidef := by
      simpa using symm_le_iff.mp hC₁
    have hyC₁y_pos : 0 < ⟪y, z⟫_ℝ := by
      rw [← hyC₁y]
      refine lt_of_le_of_ne (by simpa using hC₁_pd.dotProduct_mulVec_nonneg v) fun hzero ↦
        hC₁y (PiLp.ext fun i ↦ congr_fun
          (posSemidef_mulVec_eq_zero_of_dotProduct_eq_zero hC₁_pd hzero.symm) i)
    rw [hmp_inner, inner_smul_right, hxy] at halpha1
    have hprod : alpha 0 P C₁ * ⟪x, y⟫_ℝ ^ 2 = ⟪y, z⟫_ℝ := by
      dsimp only [P]; rw [halpha1, hxy]; field_simp [hznorm, hyC₁y_pos.ne']
    rw [hyC₁y]; linarith

/-- **Corollary `equal1`**: If `A ≤ B₁` and `A ≤ B₂` in `S_n`, then `B₁ = B₂` if and only if
`α(A, P; B₁) = α(A, P; B₂)` for every `P ∈ P_n^1`. -/
theorem corollary_equal1 {n : ℕ} {A B₁ B₂ : SymmetricMatrix n} (hAB₁ : A ≤ B₁) (hAB₂ : A ≤ B₂) :
    B₁ = B₂ ↔ ∀ P : RankOneProj n, alpha A P B₁ = alpha A P B₂ :=
  ⟨fun h P ↦ by rw [h], fun hall ↦ le_antisymm
    ((lemma_less hAB₁ hAB₂).mpr fun P ↦ (hall P).le)
    ((lemma_less hAB₂ hAB₁).mpr fun P ↦ (hall P).ge)⟩

/-- **Lemma `jztzavr`**: If `A < B` in `S_n` and `P_k → P` in `P_n^1`, then
`α(A, P_k; B) → α(A, P; B)`. -/
theorem lemma_jztzavr {n : ℕ} {A B : SymmetricMatrix n} (hAB : StrictlyLoewnerLT A B)
    {P : ℕ → RankOneProj n} {P₀ : RankOneProj n}
    (hlim : Filter.Tendsto P Filter.atTop (nhds P₀)) :
    Filter.Tendsto (fun k ↦ alpha A (P k) B) Filter.atTop (nhds (alpha A P₀ B)) := by
  obtain ⟨h0, hpos0⟩ := alpha_eq_inv_trace_of_strictlyLoewnerLT hAB P₀
  have htr0_ne :
      (((B : Matrix (Fin n) (Fin n) ℝ) - (A : Matrix (Fin n) (Fin n) ℝ))⁻¹ * P₀.1).trace ≠ 0 := by
    intro hzero; rw [hzero, inv_zero] at h0; linarith
  have hcont : Continuous (fun Q : RankOneProj n ↦
      (((B : Matrix (Fin n) (Fin n) ℝ) - (A : Matrix (Fin n) (Fin n) ℝ))⁻¹ * Q.1).trace) :=
    Continuous.matrix_trace
      (continuous_const.mul (continuous_subtype_val.comp continuous_subtype_val))
  have heq : (fun k ↦ alpha A (P k) B) = fun k ↦
      ((((B : Matrix (Fin n) (Fin n) ℝ) - (A : Matrix (Fin n) (Fin n) ℝ))⁻¹ *
        (P k).1).trace)⁻¹ :=
    funext fun k ↦ (alpha_eq_inv_trace_of_strictlyLoewnerLT hAB (P k)).1
  rw [heq, h0]
  exact ((hcont.tendsto P₀).comp hlim).inv₀ htr0_ne

/-- For any rank-one projection `P ∈ P_n^1`, `α(0, P; P) = 1`. -/
theorem alpha_zero_proj_self {n : ℕ} (P : RankOneProj n) : alpha 0 P P.1 = 1 := by
  refine le_antisymm ?_ (le_csSup (bddAbove_alpha_set 0 P P.1) (by simp))
  refine csSup_le ⟨0, zero_mem_alpha_set P P.2.nonneg⟩ fun t ht ↦ ?_
  obtain ⟨x, hx, rfl⟩ := exists_rankOneProjOfUnitVec P
  have hq := symm_le_iff_dotProduct.mp ht x.ofLp
  simp only [coe_smul_symm, zero_add, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul,
    rankOneProjOfUnitVec_mulVec_self, unitVec_dotProduct_self x hx, mul_one] at hq
  exact hq

/-- For distinct `P ≠ Q` in `P_n^1`, `α(0, P; Q) = 0`. -/
theorem alpha_zero_proj_eq_zero_of_ne {n : ℕ} {P Q : RankOneProj n} (hne : P ≠ Q) :
    alpha 0 P Q.1 = 0 := by
  obtain ⟨x, hx, rfl⟩ := exists_rankOneProjOfUnitVec P
  obtain ⟨y, hy, rfl⟩ := exists_rankOneProjOfUnitVec Q
  refine lemma_sformula_not_mem_range (rankOneProjOfUnitVec y hy).2.nonneg x hx fun hmem ↦ ?_
  rw [coe_zero_symm, sub_zero, range_mulVecLin_rankOneProjOfUnitVec,
    Submodule.mem_span_singleton] at hmem
  obtain ⟨c, hc⟩ := hmem
  have hx_eq : x = c • y := PiLp.ext fun i ↦ (congr_fun hc i).symm
  have hc_sq : c ^ 2 = 1 := by
    have h1 : ‖x‖ = 1 := hx
    rw [hx_eq, norm_smul, hy, mul_one, Real.norm_eq_abs] at h1
    have hsq : |c| ^ 2 = 1 ^ 2 := congr_arg (· ^ 2) h1
    nlinarith [sq_abs c]
  apply hne; apply Subtype.ext; apply ext_symm; ext i j
  simp only [coe_rankOneProjOfUnitVec, Matrix.vecMulVec_apply, hx_eq, WithLp.ofLp_smul,
    Pi.smul_apply, smul_eq_mul]
  calc (c * y.ofLp i) * (c * y.ofLp j) = c ^ 2 * (y.ofLp i * y.ofLp j) := by ring
    _ = y.ofLp i * y.ofLp j := by rw [hc_sq, one_mul]

private lemma circleProj_ne_zero (k : ℕ) : circleProj (1 / (k + 2 : ℝ)) ≠ circleProj 0 := by
  intro hEq
  have h01 := congr_fun (congr_fun (congr_arg (fun Q : RankOneProj 2 ↦
    (Q.1 : Matrix (Fin 2) (Fin 2) ℝ)) hEq) 0) 1
  simp only [circleProj, coe_rankOneProjOfUnitVec, Matrix.vecMulVec_apply, circleUnitVec,
    Matrix.cons_val_zero, Matrix.cons_val_one, Real.cos_zero, Real.sin_zero, mul_zero] at h01
  have hθ_pos : 0 < 1 / (k + 2 : ℝ) := by positivity
  have hθ_le : 1 / (k + 2 : ℝ) ≤ 1 / 2 :=
    one_div_le_one_div_of_le (by norm_num) (by linarith [Nat.cast_nonneg (α := ℝ) k])
  have hpi2 : (1 : ℝ) ≤ Real.pi / 2 := by linarith [Real.two_le_pi]
  have hcos : 0 < Real.cos (1 / (k + 2 : ℝ)) := Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
  have hsin : 0 < Real.sin (1 / (k + 2 : ℝ)) :=
    Real.sin_pos_of_pos_of_lt_pi hθ_pos (by linarith [Real.two_le_pi])
  linarith [mul_pos hcos hsin]

private lemma tendsto_circleProj :
    Filter.Tendsto (fun k : ℕ ↦ circleProj (1 / (k + 2 : ℝ)))
      Filter.atTop (nhds (circleProj 0)) := by
  have hθ_lim : Filter.Tendsto (fun k : ℕ ↦ 1 / (k + 2 : ℝ)) Filter.atTop (nhds 0) := by
    rw [show (fun k : ℕ ↦ 1 / (k + 2 : ℝ)) = fun k : ℕ ↦ 1 / (((k + 1 : ℕ) : ℝ) + 1) by
      ext k; push_cast; ring]
    exact tendsto_one_div_add_atTop_nhds_zero_nat.comp (Filter.tendsto_add_atTop_nat 1)
  exact (continuous_circleProj.tendsto 0).comp hθ_lim

/-- **Remark after `jztzavr` (counterexample)**: When `A ≤ B` fails `A < B` (even for `A = 0` and
`B = P₀ ∈ P_2^1`), there exist `P_k → P₀` in `P_2^1` with `α(0, P_k; P₀) = 0` for all `k` while
`α(0, P₀; P₀) = 1`. -/
theorem remark_jztzavr_counterexample :
    ∃ (B : SymmetricMatrix 2) (P : ℕ → RankOneProj 2) (P₀ : RankOneProj 2),
      0 ≤ B ∧ Filter.Tendsto P Filter.atTop (nhds P₀) ∧
        (∀ k : ℕ, alpha 0 (P k) B = 0) ∧ alpha 0 P₀ B = 1 :=
  ⟨(circleProj 0).1, fun k ↦ circleProj (1 / (k + 2 : ℝ)), circleProj 0,
    (circleProj 0).2.nonneg, tendsto_circleProj,
    fun k ↦ alpha_zero_proj_eq_zero_of_ne (circleProj_ne_zero k),
    alpha_zero_proj_self (circleProj 0)⟩

/-- **Corollary `equal`**: If `A < B₁` and `A < B₂` in `S_n` and `S ⊆ P_n^1` is dense, then
`B₁ = B₂` if and only if `α(A, P; B₁) = α(A, P; B₂)` for every `P ∈ S`. -/
theorem corollary_equal {n : ℕ} {A B₁ B₂ : SymmetricMatrix n} (hAB₁ : StrictlyLoewnerLT A B₁)
    (hAB₂ : StrictlyLoewnerLT A B₂) {S : Set (RankOneProj n)} (hdense : Dense S) :
    B₁ = B₂ ↔ ∀ P ∈ S, alpha A P B₁ = alpha A P B₂ := by
  refine ⟨fun h P _ ↦ by rw [h], fun hall ↦ ?_⟩
  rw [corollary_equal1 hAB₁.le hAB₂.le]; intro P
  obtain ⟨u, hu_mem, hu_lim⟩ := mem_closure_iff_seq_limit.mp (hdense.closure_eq ▸ Set.mem_univ P)
  have h1 := lemma_jztzavr hAB₁ hu_lim
  have h2 := lemma_jztzavr hAB₂ hu_lim
  rw [show (fun k ↦ alpha A (u k) B₁) = fun k ↦ alpha A (u k) B₂ from
    funext fun k ↦ hall (u k) (hu_mem k)] at h1
  exact tendsto_nhds_unique h1 h2

/-- **Lemma `jztzb`**: If `A < B` in `S_n` and `B_k → B` in `S_n` (generalizing the paper's
assumption `A ≤ B_k`, which automatically holds eventually since `{X | A < X}` is open), then
for every `P ∈ P_n^1`, `α(A, P; B_k) → α(A, P; B)`. -/
theorem lemma_jztzb {n : ℕ} {A B : SymmetricMatrix n} (hAB : StrictlyLoewnerLT A B)
    {Bseq : ℕ → SymmetricMatrix n} (hlim : Filter.Tendsto Bseq Filter.atTop (nhds B))
    (P : RankOneProj n) :
    Filter.Tendsto (fun k ↦ alpha A P (Bseq k)) Filter.atTop (nhds (alpha A P B)) := by
  have hev : ∀ᶠ k in Filter.atTop, StrictlyLoewnerLT A (Bseq k) :=
    hlim.eventually ((isOpen_strictlyLoewnerLT_left A).mem_nhds hAB)
  obtain ⟨h0, hpos0⟩ := alpha_eq_inv_trace_of_strictlyLoewnerLT hAB P
  have htr0_ne :
      (((B : Matrix (Fin n) (Fin n) ℝ) - (A : Matrix (Fin n) (Fin n) ℝ))⁻¹ * P.1).trace ≠ 0 := by
    intro hzero; rw [hzero, inv_zero] at h0; linarith
  have hlim_sub : Filter.Tendsto
      (fun k ↦ (Bseq k : Matrix (Fin n) (Fin n) ℝ) - (A : Matrix (Fin n) (Fin n) ℝ)) Filter.atTop
      (nhds ((B : Matrix (Fin n) (Fin n) ℝ) - (A : Matrix (Fin n) (Fin n) ℝ))) :=
    ((continuous_subtype_val.tendsto B).comp hlim).sub tendsto_const_nhds
  have hdet_lim : Filter.Tendsto
      (fun k ↦ ((Bseq k : Matrix (Fin n) (Fin n) ℝ) - (A : Matrix (Fin n) (Fin n) ℝ)).det)
      Filter.atTop (nhds ((B : Matrix (Fin n) (Fin n) ℝ) - (A : Matrix (Fin n) (Fin n) ℝ)).det) :=
    (continuous_id.matrix_det.tendsto _).comp hlim_sub
  have hadj_lim : Filter.Tendsto
      (fun k ↦ ((Bseq k : Matrix (Fin n) (Fin n) ℝ) - (A : Matrix (Fin n) (Fin n) ℝ)).adjugate)
      Filter.atTop
      (nhds ((B : Matrix (Fin n) (Fin n) ℝ) - (A : Matrix (Fin n) (Fin n) ℝ)).adjugate) :=
    (continuous_id.matrix_adjugate.tendsto _).comp hlim_sub
  have hlim_inv : Filter.Tendsto
      (fun k ↦ ((Bseq k : Matrix (Fin n) (Fin n) ℝ) - (A : Matrix (Fin n) (Fin n) ℝ))⁻¹)
      Filter.atTop (nhds ((B : Matrix (Fin n) (Fin n) ℝ) - (A : Matrix (Fin n) (Fin n) ℝ))⁻¹) := by
    have h0_inv : ((B : Matrix (Fin n) (Fin n) ℝ) - (A : Matrix (Fin n) (Fin n) ℝ))⁻¹ =
        ((B : Matrix (Fin n) (Fin n) ℝ) - (A : Matrix (Fin n) (Fin n) ℝ)).det⁻¹ •
          ((B : Matrix (Fin n) (Fin n) ℝ) - (A : Matrix (Fin n) (Fin n) ℝ)).adjugate := by
      rw [Matrix.nonsing_inv_apply _ (isUnit_iff_ne_zero.mpr hAB.det_pos.ne')]
      simp [Units.val_inv_eq_inv_val]
    rw [h0_inv]; refine ((hdet_lim.inv₀ hAB.det_pos.ne').smul hadj_lim).congr' ?_
    filter_upwards [hev] with k hk
    rw [Matrix.nonsing_inv_apply _ (isUnit_iff_ne_zero.mpr hk.det_pos.ne')]
    simp [Units.val_inv_eq_inv_val]
  have hlim_tr : Filter.Tendsto
      (fun k ↦
        (((Bseq k : Matrix (Fin n) (Fin n) ℝ) - (A : Matrix (Fin n) (Fin n) ℝ))⁻¹ * P.1).trace)
      Filter.atTop
      (nhds (((B : Matrix (Fin n) (Fin n) ℝ) - (A : Matrix (Fin n) (Fin n) ℝ))⁻¹ * P.1).trace) :=
    ((Continuous.matrix_trace (continuous_id.mul continuous_const)).tendsto _).comp hlim_inv
  rw [h0]; refine (hlim_tr.inv₀ htr0_ne).congr' ?_
  filter_upwards [hev] with k hk
  exact (alpha_eq_inv_trace_of_strictlyLoewnerLT hk P).1.symm

private lemma proj_add_smul_one_sub_mul_inv {n : ℕ} (Q : RankOneProj n) {c : ℝ} (hc : c ≠ 0) :
    ((Q.1 : Matrix (Fin n) (Fin n) ℝ) + c • (1 - Q.1)) *
      ((Q.1 : Matrix (Fin n) (Fin n) ℝ) + c⁻¹ • (1 - Q.1)) = 1 := by
  let M : Matrix (Fin n) (Fin n) ℝ := Q.1
  have hMM : M * M = M := Q.2.1
  have hM1 : M * (1 - M) = 0 := by rw [Matrix.mul_sub, Matrix.mul_one, hMM, sub_self]
  have h1M : (1 - M) * M = 0 := by rw [Matrix.sub_mul, Matrix.one_mul, hMM, sub_self]
  have h11 : (1 - M) * (1 - M) = 1 - M := by
    rw [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_sub, Matrix.mul_one, hMM, sub_self, sub_zero]
  change (M + c • (1 - M)) * (M + c⁻¹ • (1 - M)) = 1
  rw [Matrix.add_mul, Matrix.mul_add, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul,
    Matrix.smul_mul, Matrix.mul_smul, smul_smul, hMM, hM1, h1M, h11, smul_zero, smul_zero,
    add_zero, zero_add, mul_inv_cancel₀ hc, one_smul, add_sub_cancel]

private lemma dotProduct_circleUnitVec_sq_le (θ : ℝ) (v : Fin 2 → ℝ) :
    ((circleUnitVec θ).ofLp ⬝ᵥ v) ^ 2 ≤ v ⬝ᵥ v := by
  have hcs := abs_real_inner_le_norm (circleUnitVec θ) (WithLp.toLp 2 v)
  have h1 : ⟪circleUnitVec θ, WithLp.toLp 2 v⟫_ℝ = (circleUnitVec θ).ofLp ⬝ᵥ v := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]; simp
  rw [norm_circleUnitVec, one_mul, h1] at hcs
  have hsq : |(circleUnitVec θ).ofLp ⬝ᵥ v| ^ 2 ≤ ‖WithLp.toLp 2 v‖ ^ 2 :=
    sq_le_sq.mpr (by rwa [abs_of_nonneg (norm_nonneg _), abs_abs])
  rwa [sq_abs, euclidean_norm_sq_eq_dotProduct v] at hsq

/-- **Remark after `jztzb` (counterexample)**: Even when `0 < B_k` for every `k` and `B_k → B`
with `0 ≤ B`, `α(0, P; B_k)` need not converge to `α(0, P; B)`: in `S_2`, there exist `P ∈ P_2^1`
and `B_k > 0` with `B_k → P`, `α(0, P; B_k) → 0`, and `α(0, P; P) = 1`. -/
theorem remark_jztzb_counterexample :
    ∃ (P : RankOneProj 2) (B : ℕ → SymmetricMatrix 2),
      (∀ k : ℕ, StrictlyLoewnerLT 0 (B k)) ∧
        Filter.Tendsto B Filter.atTop (nhds P.1) ∧
        Filter.Tendsto (fun k ↦ alpha 0 P (B k)) Filter.atTop (nhds 0) ∧
        alpha 0 P P.1 = 1 := by
  let P : RankOneProj 2 := circleProj 0
  let Pseq : ℕ → RankOneProj 2 := fun k ↦ circleProj (1 / (k + 2 : ℝ))
  have htr_bounds : ∀ k : ℕ,
      0 ≤ ((P.1 : Matrix (Fin 2) (Fin 2) ℝ) * (Pseq k).1).trace ∧
      ((P.1 : Matrix (Fin 2) (Fin 2) ℝ) * (Pseq k).1).trace < 1 := fun k ↦ by
    have htr_eq : ((P.1 : Matrix (Fin 2) (Fin 2) ℝ) * (Pseq k).1).trace =
        Real.cos (1 / (k + 2 : ℝ)) ^ 2 := by
      dsimp only [P, Pseq, circleProj]
      rw [trace_mul_rankOneProjOfUnitVec, inner_toEuclideanLin_eq_dotProduct,
        dotProduct_rankOneProjOfUnitVec, WithLp.toLp_ofLp]
      have h1 : ⟪circleUnitVec 0, circleUnitVec (1 / (k + 2 : ℝ))⟫_ℝ =
          Real.cos (1 / (k + 2 : ℝ)) := by
        rw [EuclideanSpace.inner_eq_star_dotProduct]
        simp [circleUnitVec, dotProduct, Fin.sum_univ_two]
      rw [h1]
    rw [htr_eq]; refine ⟨sq_nonneg _, ?_⟩
    have hθ_pos : 0 < 1 / (k + 2 : ℝ) := by positivity
    have hθ_le : 1 / (k + 2 : ℝ) ≤ 1 / 2 :=
      one_div_le_one_div_of_le (by norm_num) (by linarith [Nat.cast_nonneg (α := ℝ) k])
    have hsin_ne : Real.sin (1 / (k + 2 : ℝ)) ≠ 0 :=
      (Real.sin_pos_of_pos_of_lt_pi hθ_pos (by linarith [Real.two_le_pi])).ne'
    have hpyth := Real.cos_sq_add_sin_sq (1 / (k + 2 : ℝ))
    nlinarith [sq_pos_of_ne_zero hsin_ne]
  let c : ℕ → ℝ := fun k ↦
    ((P.1 : Matrix (Fin 2) (Fin 2) ℝ) * (1 - (Pseq k).1)).trace / (k + 1 : ℝ)
  have hc_bounds : ∀ k : ℕ, 0 < c k ∧ c k ≤ 1 / (k + 1 : ℝ) := fun k ↦ by
    have htr_id : ((P.1 : Matrix (Fin 2) (Fin 2) ℝ) * (1 - (Pseq k).1)).trace =
        1 - ((P.1 : Matrix (Fin 2) (Fin 2) ℝ) * (Pseq k).1).trace := by
      rw [Matrix.mul_sub, Matrix.mul_one, Matrix.trace_sub,
        show (P.1 : Matrix (Fin 2) (Fin 2) ℝ).trace = 1 from
          trace_rankOneProjOfUnitVec (circleUnitVec 0) (norm_circleUnitVec 0)]
    obtain ⟨hge, hlt⟩ := htr_bounds k
    simp only [c, htr_id]
    exact ⟨div_pos (by linarith) (by positivity),
      div_le_div_of_nonneg_right (by linarith) (by positivity)⟩
  let B : ℕ → SymmetricMatrix 2 := fun k ↦ (Pseq k).1 + c k • (1 - (Pseq k).1)
  have hB_pd : ∀ k : ℕ, StrictlyLoewnerLT 0 (B k) := fun k ↦ by
    rw [strictlyLoewnerLT_iff, coe_zero_symm, sub_zero]
    let y := circleUnitVec (1 / (k + 2 : ℝ))
    let hy := norm_circleUnitVec (1 / (k + 2 : ℝ))
    refine Matrix.PosDef.of_dotProduct_mulVec_pos
      (by simpa [B] using symm_isHermitian (B k)) fun v hv ↦ ?_
    simp only [star_trivial]
    have hc_pos := (hc_bounds k).1
    have hvy_le := dotProduct_circleUnitVec_sq_le (1 / (k + 2 : ℝ)) v
    have hPquad : v ⬝ᵥ ((Pseq k).1 : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ v = (y.ofLp ⬝ᵥ v) ^ 2 := by
      change v ⬝ᵥ ((rankOneProjOfUnitVec y hy).1 : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ v = _
      rw [dotProduct_rankOneProjOfUnitVec, EuclideanSpace.inner_eq_star_dotProduct,
        dotProduct_comm]; simp
    simp only [B, coe_add_symm, coe_smul_symm, coe_sub_symm, coe_one_symm, Matrix.add_mulVec,
      dotProduct_add, Matrix.smul_mulVec, Matrix.sub_mulVec, Matrix.one_mulVec, dotProduct_sub,
      dotProduct_smul, smul_eq_mul, hPquad]
    have hv_pos : 0 < v ⬝ᵥ v := by
      rw [← euclidean_norm_sq_eq_dotProduct v]
      exact sq_pos_of_pos (norm_pos_iff.mpr ((WithLp.toLp_eq_zero 2).ne.mpr hv))
    by_cases hy0 : y.ofLp ⬝ᵥ v = 0
    · rw [hy0]; nlinarith
    · nlinarith [sq_pos_of_ne_zero hy0]
  have hc_lim : Filter.Tendsto c Filter.atTop (nhds 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      tendsto_one_div_add_atTop_nhds_zero_nat
      (fun k ↦ (hc_bounds k).1.le) (fun k ↦ (hc_bounds k).2)
  have hB_lim : Filter.Tendsto B Filter.atTop (nhds P.1) := by
    have h1 : Filter.Tendsto (fun k ↦ (Pseq k).1) Filter.atTop (nhds P.1) :=
      (continuous_subtype_val.tendsto P).comp tendsto_circleProj
    have h2 : Filter.Tendsto (fun k ↦ c k • ((1 : SymmetricMatrix 2) - (Pseq k).1))
        Filter.atTop (nhds 0) := by
      simpa using hc_lim.smul ((tendsto_const_nhds (x := (1 : SymmetricMatrix 2))).sub h1)
    simpa [B] using h1.add h2
  have halpha_bound : ∀ k : ℕ, 0 ≤ alpha 0 P (B k) ∧ alpha 0 P (B k) ≤ 1 / (k + 1 : ℝ) := fun k ↦ by
    refine ⟨alpha_nonneg P (hB_pd k).le, ?_⟩
    obtain ⟨halpha, _⟩ := alpha_eq_inv_trace_of_strictlyLoewnerLT (hB_pd k) P
    simp only [coe_zero_symm, sub_zero] at halpha
    have hinv : (B k : Matrix (Fin 2) (Fin 2) ℝ)⁻¹ =
        ((Pseq k).1 : Matrix (Fin 2) (Fin 2) ℝ) + (c k)⁻¹ • (1 - (Pseq k).1) :=
      Matrix.inv_eq_right_inv (proj_add_smul_one_sub_mul_inv (Pseq k) (hc_bounds k).1.ne')
    have htr_ne : ((P.1 : Matrix (Fin 2) (Fin 2) ℝ) * (1 - (Pseq k).1)).trace ≠ 0 := fun h0 ↦ by
      have hpos := (hc_bounds k).1; simp [c, h0] at hpos
    have htr_calc : (((B k : Matrix (Fin 2) (Fin 2) ℝ)⁻¹ * P.1).trace) =
        (((Pseq k).1 : Matrix (Fin 2) (Fin 2) ℝ) * P.1).trace + (k + 1 : ℝ) := by
      rw [hinv, Matrix.add_mul, Matrix.smul_mul, Matrix.trace_add, Matrix.trace_smul, smul_eq_mul,
        Matrix.trace_mul_comm (1 - ((Pseq k).1 : Matrix (Fin 2) (Fin 2) ℝ))
          (P.1 : Matrix (Fin 2) (Fin 2) ℝ)]
      simp only [c, inv_div]; field_simp [htr_ne]
    rw [halpha, htr_calc, one_div]
    have htr_nonneg : 0 ≤ (((Pseq k).1 : Matrix (Fin 2) (Fin 2) ℝ) * P.1).trace := by
      rw [Matrix.trace_mul_comm ((Pseq k).1 : Matrix (Fin 2) (Fin 2) ℝ)
        (P.1 : Matrix (Fin 2) (Fin 2) ℝ)]
      exact (htr_bounds k).1
    exact inv_anti₀ (by positivity) (by linarith)
  have halpha_lim : Filter.Tendsto (fun k ↦ alpha 0 P (B k)) Filter.atTop (nhds 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      tendsto_one_div_add_atTop_nhds_zero_nat
      (fun k ↦ (halpha_bound k).1) (fun k ↦ (halpha_bound k).2)
  exact ⟨P, B, hB_pd, hB_lim, halpha_lim, alpha_zero_proj_self P⟩

end AlphaComparisonAndContinuity

end Papers.arxiv_2606_20126
