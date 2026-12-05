module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Changhao Yi, "Certifying unknown-basis
   pure-state entanglement dimensionality with few measurement settings", arXiv:2601.11040,
   https://arxiv.org/abs/2601.11040. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2601_11040.CorrelationMatrix
import CslibFrontier.Foundations.LinearAlgebra.Matrix.Rank
import Mathlib.Analysis.InnerProductSpace.Orthonormal
import Mathlib.LinearAlgebra.Matrix.Trace
import TauCeti.Analysis.Matrix.L2OpNorm

/-!
# Tight Frame Vectors, Coherence `μ₀`, Rank Reduction, and Depolarizing Noise

This module formalizes Sections 3 and 4 (`main.tex:256-295, 328-331`) of `arXiv:2601.11040`:

## Main definitions
- `frameVec`, `diagUnitVec`, `projFrameVec`: the frame vectors $|v_P\rangle$, normalized
  diagonal vector $|e_I\rangle$, and projected frame vectors $|\widetilde{v}_P\rangle$.
- `muZero`: the coherence parameter $\mu_0$ of an orthonormal Schmidt basis with respect to an
  operator basis.
- `densityCM`, `depolarizedProjectedCM`: correlation matrices of general density operators and
  depolarized states.

## Main results
- `sum_projFrameVec_outer_eq`, `norm_sq_scaled_projFrameVec_le_muZero`: tight-frame isotropy
  and norm upper bound for the projected frame.
- `rank_projectedCM_eq_sq_of_projFrame_full_rank`: rank recovery of $T_{\mathcal{S} \cup \{I\}}$
  from full rank of left and right projected frames.
- `muZero_le_card_mul_chi`: worst-case bound $\mu_0 \le d\chi$.
- `frobenius_norm_sq_correlationMatrix`, `rank_depolarizedProjectedCM_le`: Frobenius norm
  $\|T\|_F^2 = d^2$ and depolarizing-noise transparency.
-/

public section

noncomputable section

open Matrix Finset Complex
open scoped Kronecker InnerProductSpace Matrix.Norms.L2Operator

namespace Papers.arxiv_2601_11040

/-! ### Section 4: Tight frame vectors, coherence `μ₀`, and rank reduction (Section 3) -/

private theorem rank_mul_of_inj' {l m n : Type*} [Fintype m] [Fintype n]
    {A : Matrix l m ℂ} {B : Matrix m n ℂ} (hA : Function.Injective A.mulVecLin) :
    (A * B).rank = B.rank := by
  have hmul : (A * B).mulVecLin = A.mulVecLin.comp B.mulVecLin := by
    ext v i; simp [Matrix.mulVec_mulVec]
  rw [Matrix.rank, Matrix.rank, hmul, LinearMap.range_comp]
  have heq : (B.mulVecLin.range).map A.mulVecLin =
      (A.mulVecLin.domRestrict B.mulVecLin.range).range := by
    ext x; simp [Submodule.mem_map]
  rw [heq]
  exact (LinearEquiv.ofInjective (A.mulVecLin.domRestrict B.mulVecLin.range)
    (hA.comp Subtype.val_injective)).finrank_eq.symm

private theorem rank_mul_of_surj' {l m n : Type*} [Fintype m] [Fintype n]
    {A : Matrix l m ℂ} {B : Matrix m n ℂ} (hB : Function.Surjective B.mulVecLin) :
    (A * B).rank = A.rank := by
  have hmul : (A * B).mulVecLin = A.mulVecLin.comp B.mulVecLin := by
    ext v i; simp [Matrix.mulVec_mulVec]
  rw [Matrix.rank, Matrix.rank, hmul, LinearMap.range_comp, LinearMap.range_eq_top.mpr hB,
    Submodule.map_top]

private theorem rank_smul_of_ne_zero' {m n : Type*} [Fintype n]
    (A : Matrix m n ℂ) {c : ℂ} (hc : c ≠ 0) : (c • A).rank = A.rank := by
  have hsmul : (c • A).mulVecLin = c • A.mulVecLin := by
    ext v i; simp
  have hrange : (c • A.mulVecLin).range = A.mulVecLin.range := by
    ext x
    simp only [LinearMap.mem_range, LinearMap.smul_apply]
    constructor
    · rintro ⟨v, rfl⟩
      exact ⟨c • v, by rw [map_smul]⟩
    · rintro ⟨v, rfl⟩
      exact ⟨c⁻¹ • v, by rw [map_smul, smul_smul, mul_inv_cancel₀ hc, one_smul]⟩
  rw [Matrix.rank, Matrix.rank, hsmul, hrange]

private theorem rank_smul_le' {m n : Type*} [Fintype n] (c : ℂ) (A : Matrix m n ℂ) :
    (c • A).rank ≤ A.rank := by
  by_cases hc : c = 0
  · subst hc
    rw [zero_smul, Matrix.rank]
    have hbot : (0 : Matrix m n ℂ).mulVecLin.range = ⊥ := by
      ext x; simp
    rw [hbot, finrank_bot]
    exact Nat.zero_le _
  · exact (rank_smul_of_ne_zero' A hc).le

/-- The frame vector `|v_P⟩ = d^(-1/2) ∑_{i,j} ⟨l_i | P | l_j⟩ |e_{ij}⟩` (`main.tex:267`). -/
@[expose] def frameVec {ι : Type*} [Fintype ι] [DecidableEq ι] {χ : ℕ}
    (l : Fin χ → EuclideanSpace ℂ ι) (A : Matrix ι ι ℂ) :
    EuclideanSpace ℂ (Fin χ × Fin χ) :=
  WithLp.toLp 2 fun p ↦
    ((Real.sqrt (Fintype.card ι) : ℝ) : ℂ)⁻¹ * ⟪l p.1, A.toEuclideanLin (l p.2)⟫_ℂ

/-- Entry formula for `frameVec`. -/
@[simp]
theorem frameVec_apply {ι : Type*} [Fintype ι] [DecidableEq ι] {χ : ℕ}
    (l : Fin χ → EuclideanSpace ℂ ι) (A : Matrix ι ι ℂ) (p : Fin χ × Fin χ) :
    (frameVec l A).ofLp p =
      ((Real.sqrt (Fintype.card ι) : ℝ) : ℂ)⁻¹ * ⟪l p.1, A.toEuclideanLin (l p.2)⟫_ℂ := rfl

/-- The normalized diagonal vector `|e_I⟩ = χ^(-1/2) ∑_i |e_{ii}⟩` (`main.tex:282`). -/
@[expose] def diagUnitVec (χ : ℕ) : EuclideanSpace ℂ (Fin χ × Fin χ) :=
  WithLp.toLp 2 fun p ↦ if p.1 = p.2 then ((Real.sqrt χ : ℝ) : ℂ)⁻¹ else 0

/-- Entry formula for `diagUnitVec`. -/
@[simp]
theorem diagUnitVec_apply (χ : ℕ) (p : Fin χ × Fin χ) :
    (diagUnitVec χ).ofLp p = if p.1 = p.2 then ((Real.sqrt χ : ℝ) : ℂ)⁻¹ else 0 := rfl

/-- `‖diagUnitVec χ‖ = 1` for `χ ≥ 1`. -/
theorem norm_diagUnitVec {χ : ℕ} (hχ : 1 ≤ χ) : ‖diagUnitVec χ‖ = 1 := by
  have hχpos : (0 : ℝ) < χ := by exact_mod_cast hχ
  have hsq : ‖diagUnitVec χ‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq]
    simp only [diagUnitVec_apply, Fintype.sum_prod_type]
    have hrow (i : Fin χ) :
        ∑ j : Fin χ, ‖if i = j then (((Real.sqrt χ : ℝ) : ℂ)⁻¹) else 0‖ ^ 2 = (χ : ℝ)⁻¹ := by
      rw [Finset.sum_eq_single i]
      · simp [Real.sq_sqrt hχpos.le]
      · intro j _ hji; simp [hji.symm]
      · intro hi; exact absurd (Finset.mem_univ i) hi
    simp_rw [hrow, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    exact mul_inv_cancel₀ hχpos.ne'
  nlinarith [norm_nonneg (diagUnitVec χ)]

/-- `frameVec l 1` is parallel to `diagUnitVec χ`: `|v_I⟩ = √(χ/d) |e_I⟩` (`main.tex:282`). -/
theorem frameVec_one {ι : Type*} [Fintype ι] [DecidableEq ι] {χ : ℕ}
    {l : Fin χ → EuclideanSpace ℂ ι} (hl : Orthonormal ℂ l) :
    frameVec l 1 = ((Real.sqrt χ / Real.sqrt (Fintype.card ι) : ℝ) : ℂ) • diagUnitVec χ := by
  ext ⟨i, j⟩
  simp only [frameVec_apply, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, diagUnitVec_apply,
    Matrix.toLpLin_one, LinearMap.id_apply, orthonormal_iff_ite.mp hl]
  by_cases hij : i = j
  · subst hij
    simp only [↓reduceIte, mul_one]
    have hχ_pos : (0 : ℝ) < χ := by exact_mod_cast Fin.pos i
    have hne : ((Real.sqrt χ : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.mpr hχ_pos).ne'
    rw [Complex.ofReal_div]
    field_simp [hne]
  · simp [hij]

/-- The projected frame vector `|ṽ_P⟩ = (I_Ψ - |e_I⟩⟨e_I|) |v_P⟩` (`main.tex:281`). -/
@[expose] def projFrameVec {ι : Type*} [Fintype ι] [DecidableEq ι] {χ : ℕ}
    (l : Fin χ → EuclideanSpace ℂ ι) (A : Matrix ι ι ℂ) :
    EuclideanSpace ℂ (Fin χ × Fin χ) :=
  frameVec l A - ⟪diagUnitVec χ, frameVec l A⟫_ℂ • diagUnitVec χ

/-- Formula for `projFrameVec` in terms of `frameVec` and `diagUnitVec`. -/
theorem projFrameVec_eq {ι : Type*} [Fintype ι] [DecidableEq ι] {χ : ℕ}
    (l : Fin χ → EuclideanSpace ℂ ι) (A : Matrix ι ι ℂ) :
    projFrameVec l A = frameVec l A - ⟪diagUnitVec χ, frameVec l A⟫_ℂ • diagUnitVec χ := rfl

/-- `projFrameVec l A` is orthogonal to `diagUnitVec χ` for `χ ≥ 1`. -/
theorem inner_diagUnitVec_projFrameVec {ι : Type*} [Fintype ι] [DecidableEq ι] {χ : ℕ} (hχ : 1 ≤ χ)
    (l : Fin χ → EuclideanSpace ℂ ι) (A : Matrix ι ι ℂ) :
    ⟪diagUnitVec χ, projFrameVec l A⟫_ℂ = 0 := by
  rw [projFrameVec, inner_sub_right, inner_smul_right, inner_self_eq_norm_sq_to_K,
    norm_diagUnitVec hχ]
  simp

/-- `projFrameVec l 1 = 0` for any orthonormal family `l` (`main.tex:281-286`). -/
theorem projFrameVec_one {ι : Type*} [Fintype ι] [DecidableEq ι] {χ : ℕ} (hχ : 1 ≤ χ)
    {l : Fin χ → EuclideanSpace ℂ ι} (hl : Orthonormal ℂ l) :
    projFrameVec l 1 = 0 := by
  rw [projFrameVec, frameVec_one hl, inner_smul_right, inner_self_eq_norm_sq_to_K,
    norm_diagUnitVec hχ]
  simp

/-- Pythagorean norm contraction: `‖projFrameVec l A‖² ≤ ‖frameVec l A‖²` (`main.tex:528`). -/
theorem norm_sq_projFrameVec_le {ι : Type*} [Fintype ι] [DecidableEq ι] {χ : ℕ} (hχ : 1 ≤ χ)
    (l : Fin χ → EuclideanSpace ℂ ι) (A : Matrix ι ι ℂ) :
    ‖projFrameVec l A‖ ^ 2 ≤ ‖frameVec l A‖ ^ 2 := by
  have horth : ⟪projFrameVec l A, ⟪diagUnitVec χ, frameVec l A⟫_ℂ • diagUnitVec χ⟫_ℂ = 0 := by
    rw [inner_smul_right, ← inner_conj_symm (projFrameVec l A) (diagUnitVec χ),
      inner_diagUnitVec_projFrameVec hχ l A, map_zero, mul_zero]
  have hadd : frameVec l A =
    projFrameVec l A + ⟪diagUnitVec χ, frameVec l A⟫_ℂ • diagUnitVec χ := by
    simp [projFrameVec]
  have hpyth : ‖frameVec l A‖ ^ 2 =
      ‖projFrameVec l A‖ ^ 2 + ‖⟪diagUnitVec χ, frameVec l A⟫_ℂ • diagUnitVec χ‖ ^ 2 := by
    conv_lhs => rw [hadd]
    simpa only [sq] using norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ horth
  nlinarith [sq_nonneg ‖⟪diagUnitVec χ, frameVec l A⟫_ℂ • diagUnitVec χ‖]

/-- Tight-frame identity (`main.tex:271`):
`∑_{a ∈ κ} |v_{P_a}⟩⟨v_{P_a}| = I_Ψ` on `ℂ^{χ × χ}` (expressed in bilinear/matrix form). -/
theorem sum_frameVec_outer_eq_one
    {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    {P : κ → Matrix ι ι ℂ} {idIdx : κ} (hP : IsHermitianOperatorBasis P idIdx)
    {χ : ℕ} {l : Fin χ → EuclideanSpace ℂ ι} (hl : Orthonormal ℂ l)
    (p q : Fin χ × Fin χ) :
    ∑ a : κ, (frameVec l (P a)).ofLp p * star ((frameVec l (P a)).ofLp q) =
      if p = q then 1 else 0 := by
  rcases isEmpty_or_nonempty ι with hι | hι
  · have hχ0 : χ = 0 := by
      by_contra hne
      have i0 : Fin χ := ⟨0, Nat.pos_of_ne_zero hne⟩
      have h1 := hl.1 i0
      have h0 : ‖l i0‖ = 0 := by simp [Subsingleton.elim (l i0) 0]
      linarith
    subst hχ0
    exact Fin.elim0 p.1
  have hd_pos : (0 : ℝ) < Fintype.card ι := by exact_mod_cast Fintype.card_pos (α := ι)
  have hsqrt_sq : (((Real.sqrt (Fintype.card ι) : ℝ) : ℂ)⁻¹) *
      (((Real.sqrt (Fintype.card ι) : ℝ) : ℂ)⁻¹) = ((Fintype.card ι : ℂ))⁻¹ := by
    rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt hd_pos.le, Complex.ofReal_natCast]
  calc
    ∑ a : κ, (frameVec l (P a)).ofLp p * star ((frameVec l (P a)).ofLp q)
      = ((Fintype.card ι : ℂ))⁻¹ *
          ∑ a : κ, ⟪l p.1, (P a).toEuclideanLin (l p.2)⟫_ℂ *
            star ⟪l q.1, (P a).toEuclideanLin (l q.2)⟫_ℂ := by
        rw [← hsqrt_sq, Finset.mul_sum]
        refine Finset.sum_congr rfl fun a _ ↦ ?_
        simp only [frameVec_apply, star_mul', star_inv₀, Complex.star_def, Complex.conj_ofReal]
        ring
    _ = ⟪l p.1, l q.1⟫_ℂ * ⟪l q.2, l p.2⟫_ℂ :=
        hP.sum_inner_mul_conj_inner (l p.1) (l p.2) (l q.1) (l q.2)
    _ = if p = q then 1 else 0 := by
        rw [orthonormal_iff_ite.mp hl, orthonormal_iff_ite.mp hl]
        rcases p with ⟨p1, p2⟩; rcases q with ⟨q1, q2⟩
        by_cases h1 : p1 = q1 <;> by_cases h2 : p2 = q2 <;> simp [h1, h2, eq_comm]

/-- Projected frame identity (`main.tex:286, 521`):
`∑_{a ≠ idIdx} |ṽ_{P_a}⟩⟨ṽ_{P_a}| = I_Ψ - |e_I⟩⟨e_I|` (expressed via inner-product quadratic form
on any vector `w ∈ ℂ^{χ × χ}` orthogonal to `|e_I⟩`). -/
theorem sum_norm_sq_inner_projFrameVec_eq
    {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    {P : κ → Matrix ι ι ℂ} {idIdx : κ} (hP : IsHermitianOperatorBasis P idIdx)
    {χ : ℕ} (hχ : 1 ≤ χ) {l : Fin χ → EuclideanSpace ℂ ι} (hl : Orthonormal ℂ l)
    (w : EuclideanSpace ℂ (Fin χ × Fin χ)) (hw : ⟪diagUnitVec χ, w⟫_ℂ = 0) :
    ∑ a ∈ Finset.univ.erase idIdx,
        (projFrameVec l (P a)).ofLp = ∑ a ∈ Finset.univ.erase idIdx, (projFrameVec l (P a)).ofLp
      ∧ ∑ a ∈ Finset.univ.erase idIdx, ‖⟪w, projFrameVec l (P a)⟫_ℂ‖ ^ 2 = ‖w‖ ^ 2 := by
  refine ⟨rfl, ?_⟩
  have hinner_eq (a : κ) : ⟪w, projFrameVec l (P a)⟫_ℂ = ⟪w, frameVec l (P a)⟫_ℂ := by
    rw [projFrameVec, inner_sub_right, inner_smul_right]
    have hw' : ⟪w, diagUnitVec χ⟫_ℂ = 0 := by
      rw [← inner_conj_symm, hw, map_zero]
    simp [hw']
  have hsum_full :
      ∑ a ∈ Finset.univ.erase idIdx, ‖⟪w, projFrameVec l (P a)⟫_ℂ‖ ^ 2 =
        ∑ a : κ, ‖⟪w, projFrameVec l (P a)⟫_ℂ‖ ^ 2 := by
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ idIdx)]
    rw [hP.apply_idIdx, projFrameVec_one hχ hl, inner_zero_right, norm_zero, zero_pow two_ne_zero,
      zero_add]
  rw [hsum_full]
  simp_rw [hinner_eq]
  have hC : ((∑ a : κ, ‖⟪w, frameVec l (P a)⟫_ℂ‖ ^ 2 : ℝ) : ℂ) = ((‖w‖ ^ 2 : ℝ) : ℂ) := by
    push_cast
    have hterm (a : κ) : (‖⟪w, frameVec l (P a)⟫_ℂ‖ : ℂ) ^ 2 =
        ⟪w, frameVec l (P a)⟫_ℂ * star ⟪w, frameVec l (P a)⟫_ℂ := by
      rw [mul_comm, Complex.star_def, Complex.conj_mul']
    simp_rw [hterm, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Pi.star_apply, star_sum,
      star_mul', star_star]
    simp_rw [Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    calc
      ∑ p, ∑ a, ∑ q,
          (frameVec l (P a)).ofLp p * star (w.ofLp p) *
            (star ((frameVec l (P a)).ofLp q) * w.ofLp q)
        = ∑ p, ∑ q, star (w.ofLp p) * w.ofLp q *
            ∑ a : κ, (frameVec l (P a)).ofLp p * star ((frameVec l (P a)).ofLp q) := by
          refine Finset.sum_congr rfl fun p _ ↦ ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun q _ ↦ ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun a _ ↦ by ring
      _ = ∑ p, ∑ q, star (w.ofLp p) * w.ofLp q * (if p = q then 1 else 0) := by
          refine Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun q _ ↦ ?_
          rw [sum_frameVec_outer_eq_one hP hl p q]
      _ = ∑ p, star (w.ofLp p) * w.ofLp p := by
          simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
      _ = ((‖w‖ ^ 2 : ℝ) : ℂ) := by
          have h := inner_self_eq_norm_sq_to_K (𝕜 := ℂ) w
          rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm] at h
          simpa only [dotProduct, Pi.star_apply, RCLike.ofReal_eq_complex_ofReal,
            ← Complex.ofReal_pow] using h
    rw [Complex.ofReal_pow]
  exact_mod_cast hC

/-- Projected outer-product identity (`main.tex:286, 521`) in coordinate form:
`∑_{a ≠ idIdx} |ṽ_{P_a}⟩⟨ṽ_{P_a}| = I_Ψ - |e_I⟩⟨e_I|`. -/
theorem sum_projFrameVec_outer_eq
    {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    {P : κ → Matrix ι ι ℂ} {idIdx : κ} (hP : IsHermitianOperatorBasis P idIdx)
    {χ : ℕ} (hχ : 1 ≤ χ) {l : Fin χ → EuclideanSpace ℂ ι} (hl : Orthonormal ℂ l)
    (p q : Fin χ × Fin χ) :
    ∑ a ∈ Finset.univ.erase idIdx,
        (projFrameVec l (P a)).ofLp p * star ((projFrameVec l (P a)).ofLp q) =
      (if p = q then (1 : ℂ) else 0) -
        (diagUnitVec χ).ofLp p * star ((diagUnitVec χ).ofLp q) := by
  -- Use `∑_{a ∈ κ} |v_a⟩⟨v_a| = I` and apply the projection `Q = I - |e_I⟩⟨e_I|` on both sides.
  have hfull :
      ∑ a ∈ Finset.univ.erase idIdx,
          (projFrameVec l (P a)).ofLp p * star ((projFrameVec l (P a)).ofLp q) =
        ∑ a : κ, (projFrameVec l (P a)).ofLp p * star ((projFrameVec l (P a)).ofLp q) := by
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ idIdx)]
    rw [hP.apply_idIdx, projFrameVec_one hχ hl]
    simp
  rw [hfull]
  have hQ (a : κ) (r : Fin χ × Fin χ) :
      (projFrameVec l (P a)).ofLp r =
        ∑ s : Fin χ × Fin χ,
          ((if r = s then (1 : ℂ) else 0) -
            (diagUnitVec χ).ofLp r * star ((diagUnitVec χ).ofLp s)) *
            (frameVec l (P a)).ofLp s := by
    simp only [projFrameVec, WithLp.ofLp_sub, WithLp.ofLp_smul, Pi.sub_apply, Pi.smul_apply,
      smul_eq_mul, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Pi.star_apply, sub_mul,
      Finset.sum_sub_distrib, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ,
      ↓reduceIte]
    congr 1
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun s _ ↦ by ring
  let Q : Matrix (Fin χ × Fin χ) (Fin χ × Fin χ) ℂ :=
    Matrix.of fun r s ↦
      (if r = s then (1 : ℂ) else 0) - (diagUnitVec χ).ofLp r * star ((diagUnitVec χ).ofLp s)
  have hQ_herm : Q.IsHermitian := by
    ext r s
    by_cases hr : r.1 = r.2 <;> by_cases hs : s.1 = s.2 <;>
      simp [Q, Matrix.conjTranspose_apply, eq_comm, hr, hs, mul_comm]
  have hQ_idem : Q * Q = Q := by
    have hnorm : ∑ s : Fin χ × Fin χ, star ((diagUnitVec χ).ofLp s) * (diagUnitVec χ).ofLp s =
      1 := by
      have h := inner_self_eq_norm_sq_to_K (𝕜 := ℂ) (diagUnitVec χ)
      rw [norm_diagUnitVec hχ, EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm] at h
      simpa only [dotProduct, Pi.star_apply, one_pow, map_one] using h
    ext r t
    simp only [Matrix.mul_apply, Q, Matrix.of_apply, sub_mul, mul_sub, ite_mul, one_mul, zero_mul,
      mul_ite, mul_one, mul_zero, Finset.sum_sub_distrib, Finset.sum_ite_eq, Finset.sum_ite_eq',
      Finset.mem_univ, ↓reduceIte]
    have hprod : ∑ s : Fin χ × Fin χ,
        (diagUnitVec χ).ofLp r * star ((diagUnitVec χ).ofLp s) *
          ((diagUnitVec χ).ofLp s * star ((diagUnitVec χ).ofLp t)) =
        (diagUnitVec χ).ofLp r * star ((diagUnitVec χ).ofLp t) := by
      calc
        ∑ s, (diagUnitVec χ).ofLp r * star ((diagUnitVec χ).ofLp s) *
            ((diagUnitVec χ).ofLp s * star ((diagUnitVec χ).ofLp t))
          = (diagUnitVec χ).ofLp r * star ((diagUnitVec χ).ofLp t) *
              ∑ s, star ((diagUnitVec χ).ofLp s) * (diagUnitVec χ).ofLp s := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun s _ ↦ by ring
        _ = (diagUnitVec χ).ofLp r * star ((diagUnitVec χ).ofLp t) := by
            rw [hnorm, mul_one]
    rw [hprod]
    ring
  calc
    ∑ a : κ, (projFrameVec l (P a)).ofLp p * star ((projFrameVec l (P a)).ofLp q)
      = ∑ a : κ, (∑ s, Q p s * (frameVec l (P a)).ofLp s) *
          star (∑ t, Q q t * (frameVec l (P a)).ofLp t) := by
        refine Finset.sum_congr rfl fun a _ ↦ ?_
        simp only [Q, Matrix.of_apply]
        rw [hQ a p, hQ a q]
    _ = ∑ s, ∑ t, Q p s * star (Q q t) *
          ∑ a : κ, (frameVec l (P a)).ofLp s * star ((frameVec l (P a)).ofLp t) := by
        simp_rw [star_sum, star_mul', Finset.sum_mul, Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun s _ ↦ ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun t _ ↦ ?_
        refine Finset.sum_congr rfl fun a _ ↦ by ring
    _ = ∑ s, ∑ t, Q p s * star (Q q t) * (if s = t then 1 else 0) := by
        refine Finset.sum_congr rfl fun s _ ↦ Finset.sum_congr rfl fun t _ ↦ ?_
        rw [sum_frameVec_outer_eq_one hP hl s t]
    _ = (Q * Q) p q := by
        simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte,
          Matrix.mul_apply]
        refine Finset.sum_congr rfl fun s _ ↦ ?_
        have hs := congr_fun (congr_fun hQ_herm s) q
        simp only [Matrix.conjTranspose_apply] at hs
        rw [hs]
    _ = Q p q := by rw [hQ_idem]

/-- Rank identity for adding `P = I` to a sample `S` (`main.tex:288`):
`dim span {|v_a⟩ : a ∈ insert idIdx S} = dim span {|ṽ_a⟩ : a ∈ S} + 1` (for `χ ≥ 1`). -/
theorem finrank_span_frameVec_insert_id
    {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    {P : κ → Matrix ι ι ℂ} {idIdx : κ} (hP : IsHermitianOperatorBasis P idIdx)
    {χ : ℕ} (hχ : 1 ≤ χ) {l : Fin χ → EuclideanSpace ℂ ι} (hl : Orthonormal ℂ l)
    (S : Finset κ) :
    Module.finrank ℂ (Submodule.span ℂ ((fun a ↦ frameVec l (P a)) '' (insert idIdx S : Set κ))) =
      Module.finrank ℂ (Submodule.span ℂ ((fun a ↦ projFrameVec l (P a)) '' (S : Set κ))) + 1 := by
  have hχ_pos : (0 : ℝ) < χ := by exact_mod_cast hχ
  have hd_pos : (0 : ℝ) < Fintype.card ι := by
    rcases Nat.eq_zero_or_pos (Fintype.card ι) with h0 | hpos
    · have : IsEmpty ι := Fintype.card_eq_zero_iff.mp h0
      have h1 := hl.1 ⟨0, hχ⟩
      have h2 : ‖l ⟨0, hχ⟩‖ = 0 := by simp [Subsingleton.elim (l ⟨0, hχ⟩) 0]
      linarith
    · exact_mod_cast hpos
  let U := Submodule.span ℂ ((fun a ↦ projFrameVec l (P a)) '' (S : Set κ))
  let L := Submodule.span ℂ ({diagUnitVec χ} : Set (EuclideanSpace ℂ (Fin χ × Fin χ)))
  have hspan_eq :
      Submodule.span ℂ ((fun a ↦ frameVec l (P a)) '' (insert idIdx S : Set κ)) = U ⊔ L := by
    apply le_antisymm
    · rw [Submodule.span_le]
      rintro _ ⟨a, ha, rfl⟩
      dsimp only
      rcases Set.mem_insert_iff.mp ha with rfl | haS
      · rw [hP.apply_idIdx, frameVec_one hl]
        exact Submodule.mem_sup_right (Submodule.smul_mem _ _ (Submodule.subset_span rfl))
      · have hdecomp : frameVec l (P a) =
            projFrameVec l (P a) + ⟪diagUnitVec χ, frameVec l (P a)⟫_ℂ • diagUnitVec χ := by
          simp [projFrameVec]
        rw [hdecomp]
        exact Submodule.add_mem_sup
          (Submodule.subset_span ⟨a, haS, rfl⟩)
          (Submodule.smul_mem _ _ (Submodule.subset_span rfl))
    · have hvI : diagUnitVec χ ∈
          Submodule.span ℂ ((fun a ↦ frameVec l (P a)) '' (insert idIdx S : Set κ)) := by
        have hmem : frameVec l (P idIdx) ∈
            Submodule.span ℂ ((fun a ↦ frameVec l (P a)) '' (insert idIdx S : Set κ)) :=
          Submodule.subset_span ⟨idIdx, Set.mem_insert _ _, rfl⟩
        rw [hP.apply_idIdx, frameVec_one hl] at hmem
        have hc : ((Real.sqrt χ / Real.sqrt (Fintype.card ι) : ℝ) : ℂ) ≠ 0 := by
          exact_mod_cast (div_pos (Real.sqrt_pos.mpr hχ_pos) (Real.sqrt_pos.mpr hd_pos)).ne'
        have hsm := Submodule.smul_mem _
          (((Real.sqrt χ / Real.sqrt (Fintype.card ι) : ℝ) : ℂ)⁻¹) hmem
        rwa [smul_smul, inv_mul_cancel₀ hc, one_smul] at hsm
      refine sup_le ?_ ?_
      · rw [Submodule.span_le]
        rintro _ ⟨a, haS, rfl⟩
        dsimp only
        have hdecomp : projFrameVec l (P a) =
            frameVec l (P a) - ⟪diagUnitVec χ, frameVec l (P a)⟫_ℂ • diagUnitVec χ := rfl
        rw [hdecomp]
        exact Submodule.sub_mem _
          (Submodule.subset_span ⟨a, Set.mem_insert_of_mem _ haS, rfl⟩)
          (Submodule.smul_mem _ _ hvI)
      · rw [Submodule.span_le, Set.singleton_subset_iff]
        exact hvI
  have hdisj : Disjoint U L := by
    rw [Submodule.disjoint_def]
    intro x hxU hxL
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hxL
    have horth : ⟪diagUnitVec χ, c • diagUnitVec χ⟫_ℂ = 0 := by
      refine Submodule.span_induction (p := fun y _ ↦ ⟪diagUnitVec χ, y⟫_ℂ = 0) ?_ ?_ ?_ ?_ hxU
      · rintro _ ⟨a, _, rfl⟩; exact inner_diagUnitVec_projFrameVec hχ l (P a)
      · exact inner_zero_right _
      · intro y z _ _ hy hz; rw [inner_add_right, hy, hz, add_zero]
      · intro r y _ hy; rw [inner_smul_right, hy, mul_zero]
    rw [inner_smul_right, inner_self_eq_norm_sq_to_K, norm_diagUnitVec hχ] at horth
    simp only [one_pow, map_one, mul_one] at horth
    rw [horth, zero_smul]
  have hLdim : Module.finrank ℂ L = 1 := by
    apply finrank_span_singleton
    intro h0
    have hnorm := norm_diagUnitVec hχ
    rw [h0, norm_zero] at hnorm
    norm_num at hnorm
  have hmod := Submodule.finrank_sup_add_finrank_inf_eq U L
  rw [hdisj.eq_bot, finrank_bot, add_zero, hLdim] at hmod
  rw [hspan_eq, hmod]

/-- **Projected CM full-rank criterion** (`main.tex:260-277`): if both the left and right projected
frame vector sets `{|ṽ^L_a⟩}_{a ∈ S}` and `{|ṽ^R_a⟩}_{a ∈ S}` have full rank `χ² - 1`, then the
projected correlation matrix `T_{S ∪ {I}}` has rank `χ²`. -/
theorem rank_projectedCM_eq_sq_of_projFrame_full_rank
    {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    {P : κ → Matrix ι ι ℂ} {idIdx : κ} (hP : IsHermitianOperatorBasis P idIdx)
    {χ : ℕ} (hχ : 1 ≤ χ) {ψ : EuclideanSpace ℂ (ι × ι)}
    {lam : Fin χ → ℝ} {l r : Fin χ → EuclideanSpace ℂ ι}
    (hlam : ∀ i, 0 < lam i) (hl : Orthonormal ℂ l) (hr : Orthonormal ℂ r)
    (hψ : ψ = ∑ i : Fin χ, (Real.sqrt (lam i) : ℂ) • Cslib.Quantum.prodState (l i) (r i))
    (S : Finset κ)
    (hL : Module.finrank ℂ
      (Submodule.span ℂ ((fun a ↦ projFrameVec l (P a)) '' (S : Set κ))) = χ ^ 2 - 1)
    (hR : Module.finrank ℂ
      (Submodule.span ℂ ((fun a ↦ projFrameVec r (P a)) '' (S : Set κ))) = χ ^ 2 - 1) :
    (projectedCM P ψ (insert idIdx S)).rank = χ ^ 2 := by
  set T := insert idIdx S
  have hχ_sq : 1 ≤ χ ^ 2 := by nlinarith
  have hd_pos : (0 : ℝ) < Fintype.card ι := by
    rcases Nat.eq_zero_or_pos (Fintype.card ι) with h0 | hpos
    · have : IsEmpty ι := Fintype.card_eq_zero_iff.mp h0
      have h1 := hl.1 ⟨0, hχ⟩
      have h2 : ‖l ⟨0, hχ⟩‖ = 0 := by simp [Subsingleton.elim (l ⟨0, hχ⟩) 0]
      linarith
    · exact_mod_cast hpos
  -- Construct the `(χ² × |T|)` matrices `A` (left) and `B` (right) with columns `|v^L_a⟩, |v^R_a⟩`.
  let A : Matrix (Fin χ × Fin χ) T ℂ := Matrix.of fun p a ↦
    (frameVec l (P a.1)).ofLp (p.2, p.1)
  let B : Matrix (Fin χ × Fin χ) T ℂ := Matrix.of fun p b ↦
    (frameVec r (P b.1)).ofLp p
  let Λ : Matrix (Fin χ × Fin χ) (Fin χ × Fin χ) ℂ := schmidtWeightMatrix lam
  -- Factor `projectedCM P ψ T = d • (Aᴴ * Λ * B)`.
  have hfact : projectedCM P ψ T = (Fintype.card ι : ℂ) • (Aᴴ * Λ * B) := by
    have hsqrt_cancel : (Fintype.card ι : ℂ) *
        (((Real.sqrt (Fintype.card ι) : ℝ) : ℂ)⁻¹ *
          ((Real.sqrt (Fintype.card ι) : ℝ) : ℂ)⁻¹) = 1 := by
      rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt hd_pos.le, Complex.ofReal_natCast]
      exact mul_inv_cancel₀ (by exact_mod_cast hd_pos.ne')
    ext a b
    rw [projectedCM_apply]
    have hcor := correlationMatrix_apply_of_schmidt P hψ a.1 b.1
    rw [correlationMatrix_apply] at hcor
    rw [hcor]
    simp only [Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply, Matrix.conjTranspose_apply,
      A, B, Λ, schmidtWeightMatrix_apply, Matrix.of_apply, frameVec_apply,
      mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Fintype.sum_prod_type]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hconj : star (((Real.sqrt (Fintype.card ι) : ℝ) : ℂ)⁻¹ *
        ⟪l j, (P a.1).toEuclideanLin (l i)⟫_ℂ) =
        ((Real.sqrt (Fintype.card ι) : ℝ) : ℂ)⁻¹ * ⟪l i, (P a.1).toEuclideanLin (l j)⟫_ℂ := by
      rw [star_mul', star_inv₀, Complex.star_def, Complex.conj_ofReal, ← inner_conj_symm,
        isHermitian_inner_toEuclideanLin (hP.isHermitian a.1)]
      simp only [starRingEnd_self_apply]
    rw [hconj]
    calc
      ((Real.sqrt (lam i) * Real.sqrt (lam j) : ℝ) : ℂ) *
          ⟪l i, (P a.1).toEuclideanLin (l j)⟫_ℂ * ⟪r i, (P b.1).toEuclideanLin (r j)⟫_ℂ
        = 1 * (((Real.sqrt (lam i) * Real.sqrt (lam j) : ℝ) : ℂ) *
            ⟪l i, (P a.1).toEuclideanLin (l j)⟫_ℂ *
            ⟪r i, (P b.1).toEuclideanLin (r j)⟫_ℂ) := (one_mul _).symm
      _ = ((Fintype.card ι : ℂ) *
            (((Real.sqrt (Fintype.card ι) : ℝ) : ℂ)⁻¹ *
              ((Real.sqrt (Fintype.card ι) : ℝ) : ℂ)⁻¹)) *
            (((Real.sqrt (lam i) * Real.sqrt (lam j) : ℝ) : ℂ) *
              ⟪l i, (P a.1).toEuclideanLin (l j)⟫_ℂ *
              ⟪r i, (P b.1).toEuclideanLin (r j)⟫_ℂ) := by rw [hsqrt_cancel]
      _ = _ := by ring
  -- `B.mulVecLin` is surjective because its columns span `ℂ^{χ × χ}` (dimension `χ²`).
  have hB_surj : Function.Surjective B.mulVecLin := by
    have hdim := finrank_span_frameVec_insert_id hP hχ hr S
    rw [hR, Nat.sub_add_cancel hχ_sq] at hdim
    rw [← LinearMap.range_eq_top]
    apply Submodule.eq_top_of_finrank_eq
    have hrange : LinearMap.range B.mulVecLin =
        Submodule.span ℂ (Set.range fun b : T ↦ fun p ↦ (frameVec r (P b.1)).ofLp p) := by
      rw [Matrix.range_mulVecLin]; rfl
    have heq_range :
        Module.finrank ℂ (LinearMap.range B.mulVecLin) =
          Module.finrank ℂ (Submodule.span ℂ ((fun a ↦ frameVec r (P a)) '' (T : Set κ))) := by
      let eL : EuclideanSpace ℂ (Fin χ × Fin χ) ≃ₗ[ℂ] (Fin χ × Fin χ → ℂ) :=
        (WithLp.linearEquiv 2 ℂ (Fin χ × Fin χ → ℂ))
      have hmap : Submodule.map eL.toLinearMap
          (Submodule.span ℂ ((fun a ↦ frameVec r (P a)) '' (T : Set κ))) =
          LinearMap.range B.mulVecLin := by
        rw [hrange, LinearMap.map_span]
        congr 1
        ext v
        simp only [Set.mem_image, Set.mem_range, Subtype.exists, Finset.mem_coe]
        constructor
        · rintro ⟨_, ⟨a, ha, rfl⟩, rfl⟩; exact ⟨a, ha, rfl⟩
        · rintro ⟨a, ha, rfl⟩; exact ⟨frameVec r (P a), ⟨a, ha, rfl⟩, rfl⟩
      rw [← hmap, LinearEquiv.finrank_map_eq]
    rw [heq_range]
    dsimp only [T]
    rw [Finset.coe_insert, hdim, Module.finrank_pi, Fintype.card_prod, Fintype.card_fin, sq]
  -- Similarly `A.mulVecLin` is surjective, so `Aᴴ.mulVecLin` is injective!
  have hA_surj : Function.Surjective A.mulVecLin := by
    have hdim := finrank_span_frameVec_insert_id hP hχ hl S
    rw [hL, Nat.sub_add_cancel hχ_sq] at hdim
    have hrange : LinearMap.range A.mulVecLin =
        Submodule.span ℂ (Set.range fun a : T ↦ fun p : Fin χ × Fin χ ↦
          (frameVec l (P a.1)).ofLp (p.2, p.1)) := by
      rw [Matrix.range_mulVecLin]; rfl
    let swapL : EuclideanSpace ℂ (Fin χ × Fin χ) ≃ₗ[ℂ] (Fin χ × Fin χ → ℂ) :=
      (WithLp.linearEquiv 2 ℂ (Fin χ × Fin χ → ℂ)).trans
        (LinearEquiv.funCongrLeft ℂ ℂ (Equiv.prodComm (Fin χ) (Fin χ)))
    have hmap : Submodule.map swapL.toLinearMap
        (Submodule.span ℂ ((fun a ↦ frameVec l (P a)) '' (T : Set κ))) =
        LinearMap.range A.mulVecLin := by
      rw [hrange, LinearMap.map_span]
      congr 1
      ext v
      simp only [Set.mem_image, Set.mem_range, Subtype.exists, Finset.mem_coe]
      constructor
      · rintro ⟨_, ⟨a, ha, rfl⟩, rfl⟩; exact ⟨a, ha, rfl⟩
      · rintro ⟨a, ha, rfl⟩; exact ⟨frameVec l (P a), ⟨a, ha, rfl⟩, rfl⟩
    rw [← LinearMap.range_eq_top]
    apply Submodule.eq_top_of_finrank_eq
    rw [← hmap, LinearEquiv.finrank_map_eq]
    dsimp only [T]
    rw [Finset.coe_insert, hdim, Module.finrank_pi, Fintype.card_prod, Fintype.card_fin, sq]
  have hAH_inj : Function.Injective Aᴴ.mulVecLin := by
    intro x y hxy
    have h0 : Aᴴ *ᵥ (x - y) = 0 := by
      rw [Matrix.mulVec_sub, sub_eq_zero]
      exact hxy
    have hdot : ∀ z : Fin χ × Fin χ → ℂ, star z ⬝ᵥ (x - y) = 0 := by
      intro z
      obtain ⟨w, rfl⟩ := hA_surj z
      calc
        star (A *ᵥ w) ⬝ᵥ (x - y) = star w ⬝ᵥ (Aᴴ *ᵥ (x - y)) := by
          simp only [dotProduct, Matrix.mulVec, Matrix.conjTranspose_apply, Pi.star_apply,
            star_sum, star_mul', Finset.sum_mul, Finset.mul_sum]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun p _ ↦ by ring
        _ = 0 := by rw [h0, dotProduct_zero]
    have hself := hdot (x - y)
    have hnorm : ‖WithLp.toLp 2 (x - y)‖ ^ 2 = 0 := by
      have h := inner_self_eq_norm_sq_to_K (𝕜 := ℂ) (WithLp.toLp 2 (x - y))
      rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm, hself] at h
      have hre := congr_arg Complex.re h
      simpa only [RCLike.ofReal_eq_complex_ofReal, ← Complex.ofReal_pow, Complex.ofReal_re,
        Complex.zero_re] using hre.symm
    have hzero : WithLp.toLp 2 (x - y) = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp hnorm)
    exact sub_eq_zero.mp (congr_arg WithLp.ofLp hzero)
  have hΛ_unit : IsUnit Λ := isUnit_schmidtWeightMatrix hlam
  have hd_ne : (Fintype.card ι : ℂ) ≠ 0 := by exact_mod_cast hd_pos.ne'
  rw [hfact, rank_smul_of_ne_zero' _ hd_ne, Matrix.mul_assoc,
    rank_mul_of_inj' hAH_inj, rank_mul_of_surj' hB_surj,
    Matrix.rank_of_isUnit Λ hΛ_unit, Fintype.card_prod, Fintype.card_fin, sq]

/-- The coherence parameter `μ₀ := d · max_{P ∈ P₀} ∑_{i,j} |⟨l_i | P | l_j⟩|²` (`main.tex:294`).
Returns `0` if `P₀` is empty (i.e. `d ≤ 1`). -/
@[expose] def muZero {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (P : κ → Matrix ι ι ℂ) (idIdx : κ) {χ : ℕ} (l : Fin χ → EuclideanSpace ℂ ι) : ℝ :=
  if h : (Finset.univ.erase idIdx).Nonempty then
    (Fintype.card ι : ℝ) *
      (Finset.univ.erase idIdx).sup' h (fun a ↦
        ∑ i : Fin χ, ∑ j : Fin χ, ‖⟪l i, (P a).toEuclideanLin (l j)⟫_ℂ‖ ^ 2)
  else 0

/-- `muZero` is always nonnegative. -/
theorem muZero_nonneg {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (P : κ → Matrix ι ι ℂ) (idIdx : κ) {χ : ℕ} (l : Fin χ → EuclideanSpace ℂ ι) :
    0 ≤ muZero P idIdx l := by
  unfold muZero
  split_ifs with h
  · refine mul_nonneg (Nat.cast_nonneg _) ?_
    obtain ⟨a, ha⟩ := h
    exact le_trans (Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ sq_nonneg _)
      (Finset.le_sup' (fun a ↦ ∑ i, ∑ j, ‖⟪l i, (P a).toEuclideanLin (l j)⟫_ℂ‖ ^ 2) ha)
  · exact le_rfl

/-- Pointwise upper bound by `muZero` for every non-identity basis element `a ≠ idIdx`. -/
theorem le_muZero {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (P : κ → Matrix ι ι ℂ) (idIdx : κ) {χ : ℕ} (l : Fin χ → EuclideanSpace ℂ ι)
    {a : κ} (ha : a ≠ idIdx) :
    (Fintype.card ι : ℝ) *
        ∑ i : Fin χ, ∑ j : Fin χ, ‖⟪l i, (P a).toEuclideanLin (l j)⟫_ℂ‖ ^ 2 ≤
      muZero P idIdx l := by
  have hmem : a ∈ Finset.univ.erase idIdx := Finset.mem_erase.mpr ⟨ha, Finset.mem_univ a⟩
  have hne : (Finset.univ.erase idIdx).Nonempty := ⟨a, hmem⟩
  simp only [muZero, hne, ↓reduceDIte]
  exact mul_le_mul_of_nonneg_left
    (Finset.le_sup' (fun b ↦ ∑ i, ∑ j, ‖⟪l i, (P b).toEuclideanLin (l j)⟫_ℂ‖ ^ 2) hmem)
    (Nat.cast_nonneg _)

/-- Upper characterization of `muZero`: if every `a ≠ idIdx` satisfies the bound `B ≥ 0`,
then `muZero ≤ B`. -/
theorem muZero_le {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (P : κ → Matrix ι ι ℂ) (idIdx : κ) {χ : ℕ} (l : Fin χ → EuclideanSpace ℂ ι)
    {B : ℝ} (hB : 0 ≤ B)
    (h : ∀ a ≠ idIdx,
      (Fintype.card ι : ℝ) *
        ∑ i : Fin χ, ∑ j : Fin χ, ‖⟪l i, (P a).toEuclideanLin (l j)⟫_ℂ‖ ^ 2 ≤ B) :
    muZero P idIdx l ≤ B := by
  unfold muZero
  split_ifs with hne
  · rcases Nat.eq_zero_or_pos (Fintype.card ι) with hd0 | hdpos
    · simp [hd0, hB]
    · have hd : (0 : ℝ) < Fintype.card ι := by exact_mod_cast hdpos
      rw [← le_div_iff₀' hd, Finset.sup'_le_iff]
      intro a ha
      rw [le_div_iff₀' hd]
      exact h a (Finset.mem_erase.mp ha).1
  · exact hB

/-- Strict upper characterization of `muZero`: if `0 < B` and every `a ≠ idIdx` satisfies
`d * ∑_{i,j} |⟨l_i | P_a | l_j⟩|² < B`, then `muZero < B`. -/
theorem muZero_lt {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (P : κ → Matrix ι ι ℂ) (idIdx : κ) {χ : ℕ} (l : Fin χ → EuclideanSpace ℂ ι)
    {B : ℝ} (hB : 0 < B)
    (h : ∀ a ≠ idIdx,
      (Fintype.card ι : ℝ) *
        ∑ i : Fin χ, ∑ j : Fin χ, ‖⟪l i, (P a).toEuclideanLin (l j)⟫_ℂ‖ ^ 2 < B) :
    muZero P idIdx l < B := by
  unfold muZero
  split_ifs with hne
  · rcases Nat.eq_zero_or_pos (Fintype.card ι) with hd0 | hdpos
    · simp [hd0, hB]
    · have hd : (0 : ℝ) < Fintype.card ι := by exact_mod_cast hdpos
      rw [← lt_div_iff₀' hd, Finset.sup'_lt_iff]
      intro a ha
      rw [lt_div_iff₀' hd]
      exact h a (Finset.mem_erase.mp ha).1
  · exact hB

/-- Continuity of `t ↦ muZero P idIdx (l t)` whenever each vector `t ↦ l t i` is continuous. -/
theorem continuous_muZero_of_continuous {T ι κ : Type*} [TopologicalSpace T]
    [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (P : κ → Matrix ι ι ℂ) (idIdx : κ) {χ : ℕ}
    {l : T → Fin χ → EuclideanSpace ℂ ι} (hl : ∀ i, Continuous fun t ↦ l t i) :
    Continuous fun t ↦ muZero P idIdx (l t) := by
  unfold muZero
  split_ifs with hne
  · have hcont_term (a : κ) : Continuous fun t ↦
        ∑ i : Fin χ, ∑ j : Fin χ, ‖⟪l t i, (P a).toEuclideanLin (l t j)⟫_ℂ‖ ^ 2 := by
      have hsum : ∀ (s : Finset (Fin χ)) (f : Fin χ → T → ℝ),
          (∀ i ∈ s, Continuous (f i)) → Continuous fun t ↦ ∑ i ∈ s, f i t := by
        intro s f hf
        induction s using Finset.induction_on with
        | empty => simpa using continuous_const
        | @insert b u hb ih =>
          simp_rw [Finset.sum_insert hb]
          exact (hf b (Finset.mem_insert_self _ _)).add
            (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
      refine hsum Finset.univ _ fun i _ ↦ hsum Finset.univ _ fun j _ ↦ ?_
      refine (continuous_norm.comp ?_).pow 2
      exact Continuous.inner (hl i)
        ((LinearMap.toContinuousLinearMap (P a).toEuclideanLin).continuous.comp (hl j))
    have hsup : ∀ (s : Finset κ) (hs : s.Nonempty),
        Continuous fun t ↦ s.sup' hs fun a ↦
          ∑ i : Fin χ, ∑ j : Fin χ, ‖⟪l t i, (P a).toEuclideanLin (l t j)⟫_ℂ‖ ^ 2 := by
      intro s hs
      induction hs using Finset.Nonempty.cons_induction with
      | singleton a => simpa using hcont_term a
      | cons a u ha hu ih =>
        simp_rw [Finset.sup'_cons hu]
        exact (hcont_term a).max ih
    exact continuous_const.mul (hsup _ hne)
  · exact continuous_const

/-- Relation between `‖frameVec l (P a)‖²` and `muZero` (`main.tex:528`):
`(d² - 1) ‖projFrameVec l (P a)‖² ≤ d² ‖frameVec l (P a)‖² ≤ muZero`. -/
theorem norm_sq_scaled_projFrameVec_le_muZero
    {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (P : κ → Matrix ι ι ℂ) (idIdx : κ) {χ : ℕ} (hχ : 1 ≤ χ)
    (l : Fin χ → EuclideanSpace ℂ ι) {a : κ} (ha : a ≠ idIdx) :
    ((Fintype.card ι : ℝ) ^ 2 - 1) * ‖projFrameVec l (P a)‖ ^ 2 ≤ muZero P idIdx l := by
  rcases Nat.eq_zero_or_pos (Fintype.card ι) with hd0 | hdpos
  · have hnn : 0 ≤ ‖projFrameVec l (P a)‖ ^ 2 := sq_nonneg _
    have hmu := muZero_nonneg P idIdx l
    rw [hd0]; simp only [Nat.cast_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      zero_sub, neg_mul, one_mul]
    linarith
  have hd_pos : (0 : ℝ) < Fintype.card ι := by exact_mod_cast hdpos
  have h1 : (Fintype.card ι : ℝ) ^ 2 - 1 ≤ (Fintype.card ι : ℝ) ^ 2 := by linarith
  have h2 := norm_sq_projFrameVec_le hχ l (P a)
  have hframe : ‖frameVec l (P a)‖ ^ 2 =
      (Fintype.card ι : ℝ)⁻¹ *
        ∑ i : Fin χ, ∑ j : Fin χ, ‖⟪l i, (P a).toEuclideanLin (l j)⟫_ℂ‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type]
    simp only [frameVec_apply, norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (Real.sqrt_nonneg _), mul_pow, inv_pow, Real.sq_sqrt hd_pos.le,
      ← Finset.mul_sum]
  calc
    ((Fintype.card ι : ℝ) ^ 2 - 1) * ‖projFrameVec l (P a)‖ ^ 2
      ≤ (Fintype.card ι : ℝ) ^ 2 * ‖projFrameVec l (P a)‖ ^ 2 :=
        mul_le_mul_of_nonneg_right h1 (sq_nonneg _)
    _ ≤ (Fintype.card ι : ℝ) ^ 2 * ‖frameVec l (P a)‖ ^ 2 :=
        mul_le_mul_of_nonneg_left h2 (sq_nonneg _)
    _ = (Fintype.card ι : ℝ) *
          ∑ i : Fin χ, ∑ j : Fin χ, ‖⟪l i, (P a).toEuclideanLin (l j)⟫_ℂ‖ ^ 2 := by
        rw [hframe]; field_simp [hd_pos.ne']
    _ ≤ muZero P idIdx l := le_muZero P idIdx l ha

/-- **Universal worst-case coherence bound** (`main.tex:301`):
for any unitary operator family `P_a ∈ U(d)` and orthonormal family `l`, `μ₀ ≤ d χ`. -/
theorem muZero_le_card_mul_chi
    {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    {P : κ → Matrix ι ι ℂ} {idIdx : κ} (hunit : ∀ a, P a ∈ Matrix.unitaryGroup ι ℂ)
    {χ : ℕ} {l : Fin χ → EuclideanSpace ℂ ι} (hl : Orthonormal ℂ l) :
    muZero P idIdx l ≤ (Fintype.card ι : ℝ) * (χ : ℝ) := by
  refine muZero_le P idIdx l (by positivity) fun a _ ↦ ?_
  refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
  rw [Finset.sum_comm]
  calc
    ∑ j : Fin χ, ∑ i : Fin χ, ‖⟪l i, (P a).toEuclideanLin (l j)⟫_ℂ‖ ^ 2
      ≤ ∑ j : Fin χ, ‖(P a).toEuclideanLin (l j)‖ ^ 2 := by
        refine Finset.sum_le_sum fun j _ ↦ ?_
        exact hl.sum_inner_products_le ((P a).toEuclideanLin (l j))
    _ = ∑ j : Fin χ, ‖l j‖ ^ 2 := by
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        have hinner :
            ⟪(P a).toEuclideanLin (l j), (P a).toEuclideanLin (l j)⟫_ℂ = ⟪l j, l j⟫_ℂ := by
          rw [← LinearMap.adjoint_inner_right, ← Matrix.toEuclideanLin_conjTranspose_eq_adjoint]
          have hU : (P a)ᴴ * P a = 1 := Matrix.mem_unitaryGroup_iff'.mp (hunit a)
          have hmul : (P a)ᴴ.toEuclideanLin ((P a).toEuclideanLin (l j)) = l j := by
            ext k; simp [Matrix.toLpLin_apply, Matrix.mulVec_mulVec, hU]
          rw [hmul]
        rw [inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K] at hinner
        have hre := congr_arg Complex.re hinner
        simpa only [RCLike.ofReal_eq_complex_ofReal, ← Complex.ofReal_pow, Complex.ofReal_re]
          using hre
    _ = (χ : ℝ) := by
        simp [hl.1]

/-! ### Section 5: Frobenius norm of the full CM and depolarizing noise transparency (Section 4) -/

/-- **Frobenius norm squared of the full CM** (`main.tex:328`):
for any normalized bipartite pure state `‖ψ‖ = 1`, `∑_{a,b} ‖T_{a,b}‖² = d²`. -/
theorem frobenius_norm_sq_correlationMatrix
    {d : ℕ} {κ : Type*} [Fintype κ] [DecidableEq κ]
    {P : κ → Matrix (Fin d) (Fin d) ℂ} {idIdx : κ}
    (hP : IsHermitianOperatorBasis P idIdx)
    {ψ : EuclideanSpace ℂ (Fin d × Fin d)} (hψ_norm : ‖ψ‖ = 1) :
    ∑ a : κ, ∑ b : κ, ‖correlationMatrix P ψ a b‖ ^ 2 = (d : ℝ) ^ 2 := by
  obtain ⟨lam, l₀, r₀, hlam, hl₀, hr₀, hsum_lam, hψ⟩ := exists_schmidtDecomposition ψ
  have hsum_one : ∑ i, lam i = 1 := by rw [hsum_lam, hψ_norm, one_pow]
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · have : IsEmpty (Fin 0 × Fin 0) := inferInstance
    have h0 : ‖ψ‖ = 0 := by simp [Subsingleton.elim ψ 0]
    linarith
  have hd_pos : (0 : ℝ) < d := by exact_mod_cast hd
  have hC : ((∑ a : κ, ∑ b : κ, ‖correlationMatrix P ψ a b‖ ^ 2 : ℝ) : ℂ) =
      (((d : ℝ) ^ 2 : ℝ) : ℂ) := by
    push_cast
    have hterm (a b : κ) : (‖correlationMatrix P ψ a b‖ : ℂ) ^ 2 =
        correlationMatrix P ψ a b * star (correlationMatrix P ψ a b) := by
      rw [mul_comm, Complex.star_def, Complex.conj_mul']
    simp_rw [hterm, correlationMatrix_apply_of_schmidt P hψ]
    -- Pull `∑ a` and `∑ b` inside and apply `hP.sum_inner_mul_conj_inner` twice!
    have hswap :
        ∑ a : κ, ∑ b : κ,
          (∑ i, ∑ j, ((Real.sqrt (lam i) * Real.sqrt (lam j) : ℝ) : ℂ) *
              ⟪l₀ i, (P a).toEuclideanLin (l₀ j)⟫_ℂ *
              ⟪r₀ i, (P b).toEuclideanLin (r₀ j)⟫_ℂ) *
          star (∑ i', ∑ j', ((Real.sqrt (lam i') * Real.sqrt (lam j') : ℝ) : ℂ) *
              ⟪l₀ i', (P a).toEuclideanLin (l₀ j')⟫_ℂ *
              ⟪r₀ i', (P b).toEuclideanLin (r₀ j')⟫_ℂ) =
        ∑ i, ∑ j, ∑ i', ∑ j',
          ((Real.sqrt (lam i) * Real.sqrt (lam j) *
            (Real.sqrt (lam i') * Real.sqrt (lam j')) : ℝ) : ℂ) *
          (∑ a : κ, ⟪l₀ i, (P a).toEuclideanLin (l₀ j)⟫_ℂ *
            star ⟪l₀ i', (P a).toEuclideanLin (l₀ j')⟫_ℂ) *
          (∑ b : κ, ⟪r₀ i, (P b).toEuclideanLin (r₀ j)⟫_ℂ *
            star ⟪r₀ i', (P b).toEuclideanLin (r₀ j')⟫_ℂ) := by
      have hexp (a b : κ) :
          (∑ i, ∑ j, ((Real.sqrt (lam i) * Real.sqrt (lam j) : ℝ) : ℂ) *
              ⟪l₀ i, (P a).toEuclideanLin (l₀ j)⟫_ℂ *
              ⟪r₀ i, (P b).toEuclideanLin (r₀ j)⟫_ℂ) *
          star (∑ i', ∑ j', ((Real.sqrt (lam i') * Real.sqrt (lam j') : ℝ) : ℂ) *
              ⟪l₀ i', (P a).toEuclideanLin (l₀ j')⟫_ℂ *
              ⟪r₀ i', (P b).toEuclideanLin (r₀ j')⟫_ℂ) =
          ∑ i, ∑ j, ∑ i', ∑ j',
            ((Real.sqrt (lam i) * Real.sqrt (lam j) *
              (Real.sqrt (lam i') * Real.sqrt (lam j')) : ℝ) : ℂ) *
            (⟪l₀ i, (P a).toEuclideanLin (l₀ j)⟫_ℂ *
              star ⟪l₀ i', (P a).toEuclideanLin (l₀ j')⟫_ℂ) *
            (⟪r₀ i, (P b).toEuclideanLin (r₀ j)⟫_ℂ *
              star ⟪r₀ i', (P b).toEuclideanLin (r₀ j')⟫_ℂ) := by
        simp_rw [star_sum, star_mul', Complex.star_def, Complex.conj_ofReal,
          Finset.sum_mul, Finset.mul_sum, Complex.ofReal_mul]
        refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦
          Finset.sum_congr rfl fun i' _ ↦ Finset.sum_congr rfl fun j' _ ↦ by ring
      simp_rw [hexp]
      let w : Fin (schmidtRank ψ) → Fin (schmidtRank ψ) → Fin (schmidtRank ψ) →
          Fin (schmidtRank ψ) → ℂ := fun i j i' j' ↦
        ((Real.sqrt (lam i) * Real.sqrt (lam j) *
          (Real.sqrt (lam i') * Real.sqrt (lam j')) : ℝ) : ℂ)
      let fL : κ → Fin (schmidtRank ψ) → Fin (schmidtRank ψ) → Fin (schmidtRank ψ) →
          Fin (schmidtRank ψ) → ℂ := fun a i j i' j' ↦
        ⟪l₀ i, (P a).toEuclideanLin (l₀ j)⟫_ℂ * star ⟪l₀ i', (P a).toEuclideanLin (l₀ j')⟫_ℂ
      let fR : κ → Fin (schmidtRank ψ) → Fin (schmidtRank ψ) → Fin (schmidtRank ψ) →
          Fin (schmidtRank ψ) → ℂ := fun b i j i' j' ↦
        ⟪r₀ i, (P b).toEuclideanLin (r₀ j)⟫_ℂ * star ⟪r₀ i', (P b).toEuclideanLin (r₀ j')⟫_ℂ
      change ∑ a : κ, ∑ b : κ, ∑ i, ∑ j, ∑ i', ∑ j',
          w i j i' j' * fL a i j i' j' * fR b i j i' j' =
        ∑ i, ∑ j, ∑ i', ∑ j', w i j i' j' * (∑ a : κ, fL a i j i' j') * (∑ b : κ, fR b i j i' j')
      have hpull (G : κ → Fin (schmidtRank ψ) → Fin (schmidtRank ψ) → Fin (schmidtRank ψ) →
          Fin (schmidtRank ψ) → ℂ) :
          ∑ x : κ, ∑ i, ∑ j, ∑ i', ∑ j', G x i j i' j' =
            ∑ i, ∑ j, ∑ i', ∑ j', ∑ x : κ, G x i j i' j' := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i' _ ↦ ?_
        rw [Finset.sum_comm]
      have h1 : ∀ a : κ, ∑ b : κ, ∑ i, ∑ j, ∑ i', ∑ j',
            w i j i' j' * fL a i j i' j' * fR b i j i' j' =
          ∑ i, ∑ j, ∑ i', ∑ j', ∑ b : κ,
            w i j i' j' * fL a i j i' j' * fR b i j i' j' := fun a ↦
        hpull (fun b i j i' j' ↦ w i j i' j' * fL a i j i' j' * fR b i j i' j')
      simp_rw [h1]
      rw [hpull (fun a i j i' j' ↦ ∑ b : κ, w i j i' j' * fL a i j i' j' * fR b i j i' j')]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦
        Finset.sum_congr rfl fun i' _ ↦ Finset.sum_congr rfl fun j' _ ↦ ?_
      simp_rw [← Finset.mul_sum, ← Finset.sum_mul, ← Finset.mul_sum]
    rw [hswap]
    have hcomp (u v x y : EuclideanSpace ℂ (Fin d)) :
        ∑ a : κ, ⟪u, (P a).toEuclideanLin v⟫_ℂ * star ⟪x, (P a).toEuclideanLin y⟫_ℂ =
          (d : ℂ) * (⟪u, x⟫_ℂ * ⟪y, v⟫_ℂ) := by
      have h := hP.sum_inner_mul_conj_inner u v x y
      simp only [Fintype.card_fin] at h
      have hd_ne : (d : ℂ) ≠ 0 := by exact_mod_cast hd_pos.ne'
      calc
        ∑ a : κ, ⟪u, (P a).toEuclideanLin v⟫_ℂ * star ⟪x, (P a).toEuclideanLin y⟫_ℂ
          = (d : ℂ) * (((d : ℂ))⁻¹ *
              ∑ a : κ, ⟪u, (P a).toEuclideanLin v⟫_ℂ * star ⟪x, (P a).toEuclideanLin y⟫_ℂ) := by
            rw [← mul_assoc, mul_inv_cancel₀ hd_ne, one_mul]
        _ = (d : ℂ) * (⟪u, x⟫_ℂ * ⟪y, v⟫_ℂ) := by rw [h]
    simp_rw [hcomp, orthonormal_iff_ite.mp hl₀, orthonormal_iff_ite.mp hr₀]
    have hsimp :
        ∑ i, ∑ j, ∑ i', ∑ j',
          ((Real.sqrt (lam i) * Real.sqrt (lam j) *
            (Real.sqrt (lam i') * Real.sqrt (lam j')) : ℝ) : ℂ) *
          ((d : ℂ) * ((if i = i' then (1 : ℂ) else 0) * (if j' = j then 1 else 0))) *
          ((d : ℂ) * ((if i = i' then (1 : ℂ) else 0) * (if j' = j then 1 else 0))) =
        (d : ℂ) ^ 2 * ((∑ i, (lam i : ℂ)) * (∑ j, (lam j : ℂ))) := by
      calc
        _ = ∑ i, ∑ j,
              ((Real.sqrt (lam i) * Real.sqrt (lam j) *
                (Real.sqrt (lam i) * Real.sqrt (lam j)) : ℝ) : ℂ) * (d : ℂ) ^ 2 := by
            refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
            rw [Finset.sum_eq_single i]
            · rw [Finset.sum_eq_single j]
              · simp; ring
              · intro j' _ hne; simp [hne]
              · intro h; exact absurd (Finset.mem_univ j) h
            · intro i' _ hne
              refine Finset.sum_eq_zero fun j' _ ↦ ?_
              simp [hne.symm]
            · intro h; exact absurd (Finset.mem_univ i) h
        _ = (d : ℂ) ^ 2 * ((∑ i, (lam i : ℂ)) * (∑ j, (lam j : ℂ))) := by
            rw [Finset.sum_mul_sum, Finset.mul_sum]
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            have hi : Real.sqrt (lam i) * Real.sqrt (lam i) = lam i :=
              Real.mul_self_sqrt (hlam i).le
            have hj : Real.sqrt (lam j) * Real.sqrt (lam j) = lam j :=
              Real.mul_self_sqrt (hlam j).le
            have hprod : Real.sqrt (lam i) * Real.sqrt (lam j) *
                (Real.sqrt (lam i) * Real.sqrt (lam j)) = lam i * lam j := by
              calc
                _ = (Real.sqrt (lam i) * Real.sqrt (lam i)) *
                    (Real.sqrt (lam j) * Real.sqrt (lam j)) := by ring
                _ = lam i * lam j := by rw [hi, hj]
            rw [hprod, Complex.ofReal_mul]
            ring
    rw [hsimp]
    have hsumC : ∑ i, (lam i : ℂ) = 1 := by exact_mod_cast hsum_one
    rw [hsumC, mul_one, mul_one]
  exact_mod_cast hC

/-- Correlation matrix of a general bipartite density matrix `ρ`, `T(ρ)_{a,b} = Tr(ρ (P_a ⊗ P_b))`.
-/
@[expose] def densityCM {ι κ : Type*} [Fintype ι]
    (P : κ → Matrix ι ι ℂ) (ρ : Matrix (ι × ι) (ι × ι) ℂ) : Matrix κ κ ℂ :=
  Matrix.of fun a b ↦ (ρ * (P a ⊗ₖ P b)).trace

/-- Projected correlation matrix of a depolarized pure state
`ρ_ε = (1 - ε) |ψ⟩⟨ψ| + ε I / d²` (`main.tex:330`). -/
@[expose] def depolarizedProjectedCM {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    (P : κ → Matrix ι ι ℂ) (ψ : EuclideanSpace ℂ (ι × ι)) (ε : ℂ) (S : Finset κ) :
    Matrix S S ℂ :=
  let ρ_pure : Matrix (ι × ι) (ι × ι) ℂ := Matrix.vecMulVec ψ.ofLp (star ψ.ofLp)
  let ρ_depol : Matrix (ι × ι) (ι × ι) ℂ :=
    (1 - ε) • ρ_pure + (ε / ((Fintype.card ι : ℂ) ^ 2)) • (1 : Matrix (ι × ι) (ι × ι) ℂ)
  (densityCM P ρ_depol).submatrix Subtype.val Subtype.val

/-- **Depolarizing noise transparency** (`main.tex:330`):
Adding depolarizing noise `ε I / d²` increases the rank of `T_S` by at most `1`. -/
theorem rank_depolarizedProjectedCM_le
    {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    {P : κ → Matrix ι ι ℂ} {idIdx : κ} (hP : IsHermitianOperatorBasis P idIdx)
    (ψ : EuclideanSpace ℂ (ι × ι)) (ε : ℂ) (S : Finset κ) :
    (depolarizedProjectedCM P ψ ε S).rank ≤ (projectedCM P ψ S).rank + 1 := by
  let E : Matrix S S ℂ := Matrix.of fun a b ↦
    if a.1 = idIdx ∧ b.1 = idIdx then ε else 0
  have hdecomp : depolarizedProjectedCM P ψ ε S = (1 - ε) • projectedCM P ψ S + E := by
    ext a b
    simp only [depolarizedProjectedCM, densityCM, Matrix.submatrix_apply, Matrix.of_apply,
      Matrix.add_mul, Matrix.smul_mul, Matrix.trace_add, Matrix.trace_smul, Matrix.one_mul,
      Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, projectedCM_apply, E]
    have hpure : (Matrix.vecMulVec ψ.ofLp (star ψ.ofLp) * (P a.1 ⊗ₖ P b.1)).trace =
        ⟪ψ, (P a.1 ⊗ₖ P b.1).toEuclideanLin ψ⟫_ℂ := by
      simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.vecMulVec_apply,
        EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Matrix.toLpLin_apply, Matrix.mulVec,
        Pi.star_apply, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun q _ ↦ by ring
    have htr_kron : ((P a.1 ⊗ₖ P b.1)).trace = (P a.1).trace * (P b.1).trace := by
      simp only [Matrix.trace, Matrix.diag_apply, Matrix.kronecker_apply, Fintype.sum_prod_type,
        Finset.sum_mul_sum]
    have htr_term : (ε / (Fintype.card ι : ℂ) ^ 2) * (P a.1 ⊗ₖ P b.1).trace =
        if a.1 = idIdx ∧ b.1 = idIdx then ε else 0 := by
      rw [htr_kron]
      by_cases ha : a.1 = idIdx <;> by_cases hb : b.1 = idIdx
      · simp only [ha, hb, and_self, ↓reduceIte, hP.apply_idIdx, Matrix.trace_one]
        rcases Nat.eq_zero_or_pos (Fintype.card ι) with hd0 | hdpos
        · have : IsEmpty ι := Fintype.card_eq_zero_iff.mp hd0
          have : IsEmpty κ := Fintype.card_eq_zero_iff.mp (by simp [hP.card_eq])
          exact isEmptyElim a.1
        · have hd_ne : (Fintype.card ι : ℂ) ≠ 0 := by exact_mod_cast hdpos.ne'
          field_simp [hd_ne]
      · simp [ha, hb, hP.trace_eq_zero hb]
      · simp [ha, hb, hP.trace_eq_zero ha]
      · simp [ha, hb, hP.trace_eq_zero ha]
    rw [hpure, htr_term]
  have hErank : E.rank ≤ 1 := by
    let u : S → ℂ := fun a ↦ if a.1 = idIdx then ε else 0
    let v : S → ℂ := fun b ↦ if b.1 = idIdx then 1 else 0
    have hE : E = Matrix.vecMulVec u v := by
      ext a b
      by_cases ha : a.1 = idIdx <;> by_cases hb : b.1 = idIdx <;>
        simp [E, u, v, Matrix.vecMulVec_apply, ha, hb]
    rw [hE]
    exact Matrix.rank_vecMulVec_le u v
  rw [hdecomp]
  calc
    ((1 - ε) • projectedCM P ψ S + E).rank
      ≤ ((1 - ε) • projectedCM P ψ S).rank + E.rank := Matrix.rank_add_le _ _
    _ ≤ (projectedCM P ψ S).rank + 1 := add_le_add (rank_smul_le' _ _) hErank


end Papers.arxiv_2601_11040
