module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Seyoon Ragavan, "Efficient Unclonable
   Encryption from Pauli Eigenstates", arXiv:2607.21811, https://arxiv.org/abs/2607.21811.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.Matrix.Order
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Key Linear-Algebraic Separator Lemma (Section 6)

Formalization of Section 6 ("Key Linear-Algebraic Lemma") of *Efficient Unclonable Encryption
from Pauli Eigenstates* (`arXiv:2607.21811`).

## Main results

* `Papers.arxiv_2607_21811.posSemidef_fromBlocks_iff_schur`: Lemma 6.1, Item 1
  (`lem:2x2`, `item:schurblocks`) — for Hermitian `A, B, C` with `C` positive definite,
  `fromBlocks A B B C` is PSD iff `A - B C⁻¹ B` is PSD.
* `Papers.arxiv_2607_21811.posSemidef_fromBlocks_same_iff`: Lemma 6.1, Item 2
  (`lem:2x2`, `item:hadamardblocks`) — for Hermitian `A, B`,
  `fromBlocks A B B A` is PSD iff `A - B` and `A + B` are both PSD.
* `Papers.arxiv_2607_21811.separator_bound`: Theorem 6.2 (`thm:separator`) — if Hermitian
  operators `S_B, S_C, D` satisfy `D ⪰ (S_B - S_C)/2`, `D ⪰ (S_C - S_B)/2`, and
  `‖S_B (D + δ I)⁻¹ S_C‖ ≤ γ` for `δ, γ > 0`, then `(S_B + S_C)/2 - D ⪯ max δ γ · I`.
-/

public section

namespace Papers.arxiv_2607_21811

open Matrix
open scoped ComplexOrder MatrixOrder

/-- Helper: real scalar multiple of a Hermitian complex matrix is Hermitian. -/
private theorem isHermitian_smul_real {ι : Type*} {A : Matrix ι ι ℂ}
    (hA : A.IsHermitian) (r : ℝ) : ((r : ℂ) • A).IsHermitian := by
  rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, hA.eq, Complex.star_def, Complex.conj_ofReal]

/-- Helper: block-diagonal matrix of two PSD matrices is PSD. -/
private theorem posSemidef_fromBlocks_diag {ι : Type*} [Finite ι] {A D : Matrix ι ι ℂ}
    (hA : A.PosSemidef) (hD : D.PosSemidef) :
    (Matrix.fromBlocks A (0 : Matrix ι ι ℂ) 0 D).PosSemidef := by
  have _ : Fintype ι := Fintype.ofFinite ι
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨by rw [Matrix.IsHermitian, Matrix.fromBlocks_conjTranspose, hA.isHermitian.eq,
      hD.isHermitian.eq, Matrix.conjTranspose_zero], fun v => ?_⟩
  have h1 : star v ⬝ᵥ (Matrix.fromBlocks A 0 0 D *ᵥ v) =
      star (v ∘ Sum.inl) ⬝ᵥ (A *ᵥ (v ∘ Sum.inl)) +
      star (v ∘ Sum.inr) ⬝ᵥ (D *ᵥ (v ∘ Sum.inr)) := by
    have hv : v = Sum.elim (v ∘ Sum.inl) (v ∘ Sum.inr) := by ext s; cases s <;> rfl
    conv_lhs => rw [hv]
    rw [Matrix.fromBlocks_mulVec, Matrix.zero_mulVec, Matrix.zero_mulVec, add_zero, zero_add]
    have hcomp1 : (Sum.elim (v ∘ Sum.inl) (v ∘ Sum.inr)) ∘ Sum.inl = v ∘ Sum.inl := rfl
    have hcomp2 : (Sum.elim (v ∘ Sum.inl) (v ∘ Sum.inr)) ∘ Sum.inr = v ∘ Sum.inr := rfl
    rw [hcomp1, hcomp2]
    simp only [dotProduct, Fintype.sum_sum_type, Pi.star_apply, Sum.elim_inl, Sum.elim_inr]
  rw [h1]
  exact add_nonneg ((Matrix.posSemidef_iff_dotProduct_mulVec.mp hA).2 _)
    ((Matrix.posSemidef_iff_dotProduct_mulVec.mp hD).2 _)

/-- Helper: sum of a PSD matrix and a positive-definite matrix is positive definite. -/
private theorem posDef_of_posSemidef_add_posDef {ι : Type*} [Finite ι] {A B : Matrix ι ι ℂ}
    (hA : A.PosSemidef) (hB : B.PosDef) : (A + B).PosDef := by
  have _ : Fintype ι := Fintype.ofFinite ι
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨hA.isHermitian.add hB.isHermitian, fun x hx => ?_⟩
  rw [Matrix.add_mulVec, dotProduct_add]
  exact add_pos_of_nonneg_of_pos ((Matrix.posSemidef_iff_dotProduct_mulVec.mp hA).2 x)
    ((Matrix.posDef_iff_dotProduct_mulVec.mp hB).2 hx)

/-- **Lemma 6.1, Item 1 (`lem:2x2`, `item:schurblocks`)**: for Hermitian `A, B, C` with `C`
positive definite, the `2 × 2` block matrix `[[A, B], [B, C]]` is PSD iff `A - B C⁻¹ B` is PSD. -/
theorem posSemidef_fromBlocks_iff_schur {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A B C : Matrix ι ι ℂ} (hB : B.IsHermitian) (hC : C.PosDef) :
    (Matrix.fromBlocks A B B C).PosSemidef ↔ (A - B * C⁻¹ * B).PosSemidef := by
  let _ : Invertible C := hC.isUnit.invertible
  have h := hC.fromBlocks₂₂ A B
  rwa [hB.eq] at h

/-- **Lemma 6.1, Item 2 (`lem:2x2`, `item:hadamardblocks`)**: for Hermitian `A, B` on a finite
index type, the `2 × 2` block matrix `[[A, B], [B, A]]` is PSD iff both `A - B` and `A + B`
are PSD. -/
theorem posSemidef_fromBlocks_same_iff {ι : Type*} [Finite ι] {A B : Matrix ι ι ℂ}
    (hA : A.IsHermitian) (hB : B.IsHermitian) :
    (Matrix.fromBlocks A B B A).PosSemidef ↔ (A - B).PosSemidef ∧ (A + B).PosSemidef := by
  have _ : Fintype ι := Fintype.ofFinite ι
  have hHblock : (Matrix.fromBlocks A B B A).IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.fromBlocks_conjTranspose, hA.eq, hB.eq]
  have hquad : ∀ x y : ι → ℂ,
      star (Sum.elim x y) ⬝ᵥ ((Matrix.fromBlocks A B B A) *ᵥ Sum.elim x y) =
        ((2 : ℂ)⁻¹) * (star (x + y) ⬝ᵥ ((A + B) *ᵥ (x + y))) +
        ((2 : ℂ)⁻¹) * (star (x - y) ⬝ᵥ ((A - B) *ᵥ (x - y))) := by
    intro x y
    have h1 : star (Sum.elim x y) ⬝ᵥ ((Matrix.fromBlocks A B B A) *ᵥ Sum.elim x y) =
        star x ⬝ᵥ (A *ᵥ x) + star x ⬝ᵥ (B *ᵥ y) +
        star y ⬝ᵥ (B *ᵥ x) + star y ⬝ᵥ (A *ᵥ y) := by
      rw [Matrix.fromBlocks_mulVec]
      have hcomp1 : (Sum.elim x y) ∘ Sum.inl = x := rfl
      have hcomp2 : (Sum.elim x y) ∘ Sum.inr = y := rfl
      rw [hcomp1, hcomp2]
      simp only [dotProduct, Fintype.sum_sum_type, Pi.star_apply, Sum.elim_inl, Sum.elim_inr,
        Pi.add_apply, mul_add, Finset.sum_add_distrib]
      ring
    have h2 : star (x + y) ⬝ᵥ ((A + B) *ᵥ (x + y)) =
        star x ⬝ᵥ (A *ᵥ x) + star x ⬝ᵥ (B *ᵥ x) + star x ⬝ᵥ (A *ᵥ y) + star x ⬝ᵥ (B *ᵥ y) +
        star y ⬝ᵥ (A *ᵥ x) + star y ⬝ᵥ (B *ᵥ x) + star y ⬝ᵥ (A *ᵥ y) + star y ⬝ᵥ (B *ᵥ y) := by
      simp only [star_add, add_dotProduct, Matrix.add_mulVec, Matrix.mulVec_add, dotProduct_add]
      ring
    have h3 : star (x - y) ⬝ᵥ ((A - B) *ᵥ (x - y)) =
        star x ⬝ᵥ (A *ᵥ x) - star x ⬝ᵥ (B *ᵥ x) - star x ⬝ᵥ (A *ᵥ y) + star x ⬝ᵥ (B *ᵥ y) -
        star y ⬝ᵥ (A *ᵥ x) + star y ⬝ᵥ (B *ᵥ x) + star y ⬝ᵥ (A *ᵥ y) - star y ⬝ᵥ (B *ᵥ y) := by
      simp only [star_sub, sub_dotProduct, Matrix.sub_mulVec, Matrix.mulVec_sub, dotProduct_sub]
      ring
    rw [h1, h2, h3]
    ring
  have hhalf_nonneg : (0 : ℂ) ≤ (2 : ℂ)⁻¹ := by
    rw [Complex.le_def]; norm_num
  simp only [Matrix.posSemidef_iff_dotProduct_mulVec]
  constructor
  · intro hM
    refine ⟨⟨hA.sub hB, fun x => ?_⟩, ⟨hA.add hB, fun x => ?_⟩⟩
    · have hv := hM.2 (Sum.elim x (-x))
      rw [hquad x (-x)] at hv
      have hsub : x - (-x) = (2 : ℂ) • x := by
        ext i; simp only [Pi.sub_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul]; ring
      rw [add_neg_cancel, star_zero, zero_dotProduct, mul_zero, zero_add, hsub,
        star_smul, Matrix.mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul,
        smul_eq_mul] at hv
      have hscale : (2 : ℂ)⁻¹ * (star (2 : ℂ) * ((2 : ℂ) * (star x ⬝ᵥ ((A - B) *ᵥ x)))) =
          (2 : ℂ) * (star x ⬝ᵥ ((A - B) *ᵥ x)) := by
        simp only [Complex.star_def, map_ofNat]
        ring
      rw [hscale] at hv
      have hmul := mul_nonneg hhalf_nonneg hv
      simpa using hmul
    · have hv := hM.2 (Sum.elim x x)
      rw [hquad x x] at hv
      have hadd : x + x = (2 : ℂ) • x := by
        ext i; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
      rw [sub_self, star_zero, zero_dotProduct, mul_zero, add_zero, hadd,
        star_smul, Matrix.mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul,
        smul_eq_mul] at hv
      have hscale : (2 : ℂ)⁻¹ * (star (2 : ℂ) * ((2 : ℂ) * (star x ⬝ᵥ ((A + B) *ᵥ x)))) =
          (2 : ℂ) * (star x ⬝ᵥ ((A + B) *ᵥ x)) := by
        simp only [Complex.star_def, map_ofNat]
        ring
      rw [hscale] at hv
      have hmul := mul_nonneg hhalf_nonneg hv
      simpa using hmul
  · rintro ⟨hsub, hadd⟩
    refine ⟨hHblock, fun v => ?_⟩
    have hv : v = Sum.elim (v ∘ Sum.inl) (v ∘ Sum.inr) := by
      ext s; cases s <;> rfl
    rw [hv, hquad]
    exact add_nonneg (mul_nonneg hhalf_nonneg (hadd.2 _)) (mul_nonneg hhalf_nonneg (hsub.2 _))

/-- Self-adjoint norm bound in the Loewner order: if `H` is Hermitian and `‖H‖ ≤ r` (`0 ≤ r`),
then `r • 1 - H` is PSD. -/
private theorem posSemidef_smul_one_sub_of_norm_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    {H : Matrix ι ι ℂ} (hH : H.IsHermitian) {r : ℝ}
    (hnorm : ‖Matrix.toEuclideanCLM (𝕜 := ℂ) H‖ ≤ r) :
    ((r : ℂ) • (1 : Matrix ι ι ℂ) - H).PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨(isHermitian_smul_real Matrix.isHermitian_one r).sub hH, fun x => ?_⟩
  let v : EuclideanSpace ℂ ι := WithLp.toLp 2 x
  have hreal_H : (star x ⬝ᵥ (H *ᵥ x)).im = 0 := by
    have hconj : star (star x ⬝ᵥ (H *ᵥ x)) = star x ⬝ᵥ (H *ᵥ x) := by
      calc star (star x ⬝ᵥ (H *ᵥ x))
          = star (H *ᵥ x) ⬝ᵥ star (star x) := by
            simp only [dotProduct, star_sum, star_mul', Pi.star_apply, mul_comm]
        _ = (star x ᵥ* Hᴴ) ⬝ᵥ x := by rw [Matrix.star_mulVec, star_star]
        _ = star x ⬝ᵥ (H *ᵥ x) := by rw [hH.eq, Matrix.dotProduct_mulVec]
    have := congrArg Complex.im hconj
    simp only [Complex.star_def, Complex.conj_im] at this
    linarith
  have hnorm_inner : ‖star x ⬝ᵥ (H *ᵥ x)‖ ≤ r * ‖v‖ ^ 2 := by
    have hinner : star x ⬝ᵥ (H *ᵥ x) = inner ℂ v (Matrix.toEuclideanCLM (𝕜 := ℂ) H v) := by
      rw [EuclideanSpace.inner_eq_star_dotProduct]
      simp [v, dotProduct_comm]
    rw [hinner]
    calc ‖inner ℂ v (Matrix.toEuclideanCLM (𝕜 := ℂ) H v)‖
        ≤ ‖v‖ * ‖Matrix.toEuclideanCLM (𝕜 := ℂ) H v‖ := norm_inner_le_norm _ _
      _ ≤ ‖v‖ * (‖Matrix.toEuclideanCLM (𝕜 := ℂ) H‖ * ‖v‖) := by
          gcongr
          exact ContinuousLinearMap.le_opNorm _ _
      _ ≤ ‖v‖ * (r * ‖v‖) := by gcongr
      _ = r * ‖v‖ ^ 2 := by ring
  have hre_le : (star x ⬝ᵥ (H *ᵥ x)).re ≤ r * ‖v‖ ^ 2 :=
    le_trans (Complex.re_le_norm _) hnorm_inner
  have hdiag : star x ⬝ᵥ (((r : ℂ) • (1 : Matrix ι ι ℂ)) *ᵥ x) = ((r * ‖v‖ ^ 2 : ℝ) : ℂ) := by
    rw [Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul, smul_eq_mul,
      show star x ⬝ᵥ x = ((‖v‖ ^ 2 : ℝ) : ℂ) by
        rw [EuclideanSpace.norm_sq_eq]
        push_cast
        simp only [dotProduct, v, Pi.star_apply, Complex.star_def]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
        norm_cast]
    push_cast
    ring
  rw [Matrix.sub_mulVec, dotProduct_sub, hdiag, Complex.le_def]
  constructor
  · simp only [Complex.sub_re, Complex.ofReal_re, Complex.zero_re]
    linarith
  · simp only [Complex.sub_im, Complex.ofReal_im, Complex.zero_im]
    linarith

/-- Operator antitonicity of matrix inverse on positive definite matrices:
if `0 ≺ A ⪯ B`, then `B⁻¹ ⪯ A⁻¹` (via `2 × 2` Schur complements). -/
private theorem posSemidef_inv_sub_inv {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A B : Matrix ι ι ℂ} (hA : A.PosDef) (hB : B.PosDef) (hAB : (B - A).PosSemidef) :
    (A⁻¹ - B⁻¹).PosSemidef := by
  have hAinv : A⁻¹.PosDef := hA.inv
  let _ : Invertible A⁻¹ := hAinv.isUnit.invertible
  let _ : Invertible B := hB.isUnit.invertible
  have hAdet : IsUnit A.det := (Matrix.isUnit_iff_isUnit_det A).mp hA.isUnit
  have hblockA : (Matrix.fromBlocks A (1 : Matrix ι ι ℂ) 1 A⁻¹).PosSemidef := by
    have h := hAinv.fromBlocks₂₂ A (1 : Matrix ι ι ℂ)
    rw [Matrix.conjTranspose_one, Matrix.mul_one, Matrix.one_mul,
      Matrix.nonsing_inv_nonsing_inv A hAdet, sub_self] at h
    exact h.mpr Matrix.PosSemidef.zero
  have hblockB : (Matrix.fromBlocks B (1 : Matrix ι ι ℂ) 1 A⁻¹).PosSemidef := by
    have hdiff : (Matrix.fromBlocks (B - A) (0 : Matrix ι ι ℂ) 0 0).PosSemidef :=
      posSemidef_fromBlocks_diag hAB Matrix.PosSemidef.zero
    have hsum := hblockA.add hdiff
    have heq : Matrix.fromBlocks A (1 : Matrix ι ι ℂ) 1 A⁻¹ +
        Matrix.fromBlocks (B - A) 0 0 0 = Matrix.fromBlocks B 1 1 A⁻¹ := by
      rw [Matrix.fromBlocks_add, add_sub_cancel, add_zero, add_zero]
    rwa [heq] at hsum
  have h11 := hB.fromBlocks₁₁ (1 : Matrix ι ι ℂ) A⁻¹
  rw [Matrix.conjTranspose_one, Matrix.one_mul, Matrix.mul_one] at h11
  exact h11.mp hblockB

/-- **Theorem 6.2 (`thm:separator`)**: If Hermitian operators `S_B, S_C, D` satisfy
`D ⪰ (S_B - S_C) / 2` and `D ⪰ (S_C - S_B) / 2`, and for reals `δ > 0` and `γ` we have
`‖S_B (D + δ I)⁻¹ S_C‖ ≤ γ`, then `(S_B + S_C) / 2 - D ⪯ max δ γ · I`. -/
theorem separator_bound {ι : Type*} [Fintype ι] [DecidableEq ι]
    {S_B S_C D : Matrix ι ι ℂ}
    (hSB : S_B.IsHermitian) (hSC : S_C.IsHermitian) (hD : D.IsHermitian)
    (h1 : (D - (2 : ℂ)⁻¹ • (S_B - S_C)).PosSemidef)
    (h2 : (D - (2 : ℂ)⁻¹ • (S_C - S_B)).PosSemidef)
    {δ γ : ℝ} (hδ : 0 < δ)
    (hnorm : ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (S_B * (D + (δ : ℂ) • 1)⁻¹ * S_C)‖ ≤ γ) :
    (((max δ γ : ℝ) : ℂ) • (1 : Matrix ι ι ℂ) - ((2 : ℂ)⁻¹ • (S_B + S_C) - D)).PosSemidef := by
  let m : ℝ := max δ γ
  -- Step 1: D ⪰ 0, so D + δ I and D + m I are positive definite.
  have hD_psd : D.PosSemidef := by
    have hsum := h1.add h2
    have heq : (D - (2 : ℂ)⁻¹ • (S_B - S_C)) + (D - (2 : ℂ)⁻¹ • (S_C - S_B)) = (2 : ℂ) • D := by
      ext i j; simp; ring
    rw [heq] at hsum
    have hhalf : (((2⁻¹ : ℝ) : ℂ) • ((2 : ℂ) • D)).PosSemidef := by
      have hs := hsum.smul (show (0 : ℝ) ≤ 2⁻¹ by positivity)
      have heq_smul : (2⁻¹ : ℝ) • ((2 : ℂ) • D) = ((2⁻¹ : ℝ) : ℂ) • ((2 : ℂ) • D) := by
        ext i j; simp [Complex.real_smul]
      rwa [heq_smul] at hs
    have hD_eq : ((2⁻¹ : ℝ) : ℂ) • ((2 : ℂ) • D) = D := by
      rw [smul_smul]; norm_num
    rwa [hD_eq] at hhalf
  have hm_pos : 0 < m := lt_max_of_lt_left hδ
  have hDδ_pd : (D + (δ : ℂ) • 1).PosDef := by
    have hδ1 : ((δ : ℂ) • (1 : Matrix ι ι ℂ)).PosDef := by
      have hs := (Matrix.PosDef.one (n := ι) (R := ℂ)).smul hδ
      have heq : δ • (1 : Matrix ι ι ℂ) = (δ : ℂ) • (1 : Matrix ι ι ℂ) := by
        ext i j; simp [Complex.real_smul]
      rwa [heq] at hs
    exact posDef_of_posSemidef_add_posDef hD_psd hδ1
  have hDm_pd : (D + (m : ℂ) • 1).PosDef := by
    have hm1 : ((m : ℂ) • (1 : Matrix ι ι ℂ)).PosDef := by
      have hs := (Matrix.PosDef.one (n := ι) (R := ℂ)).smul hm_pos
      have heq : m • (1 : Matrix ι ι ℂ) = (m : ℂ) • (1 : Matrix ι ι ℂ) := by
        ext i j; simp [Complex.real_smul]
      rwa [heq] at hs
    exact posDef_of_posSemidef_add_posDef hD_psd hm1
  have hDδ_inv_herm : (D + (δ : ℂ) • 1)⁻¹.IsHermitian := hDδ_pd.inv.isHermitian
  -- Step 2: Bound (S_B + S_C)(D + δ I)⁻¹(S_B + S_C) - (S_B - S_C)(D + δ I)⁻¹(S_B - S_C) ⪯ 4γ I.
  let K : Matrix ι ι ℂ := S_B * (D + (δ : ℂ) • 1)⁻¹ * S_C
  have hK_adj : Kᴴ = S_C * (D + (δ : ℂ) • 1)⁻¹ * S_B := by
    simp only [K, Matrix.conjTranspose_mul, hSB.eq, hSC.eq, hDδ_inv_herm.eq, Matrix.mul_assoc]
  have hK_adj_norm : ‖Matrix.toEuclideanCLM (𝕜 := ℂ) Kᴴ‖ ≤ γ := by
    let _ := Matrix.instL2OpNormedAddCommGroup (m := ι) (n := ι) (𝕜 := ℂ)
    let _ := Matrix.instL2OpNormedSpace (m := ι) (n := ι) (𝕜 := ℂ)
    let _ := Matrix.instL2OpNormedRing (n := ι) (𝕜 := ℂ)
    have h1eq : ‖Matrix.toEuclideanCLM (𝕜 := ℂ) Kᴴ‖ = ‖Kᴴ‖ := rfl
    have h2eq : ‖K‖ = ‖Matrix.toEuclideanCLM (𝕜 := ℂ) K‖ := rfl
    rw [h1eq, Matrix.l2_opNorm_conjTranspose, h2eq]
    exact hnorm
  have hsym_herm : ((2 : ℂ)⁻¹ • (K + Kᴴ)).IsHermitian := by
    have hKK : (K + Kᴴ).IsHermitian := by
      rw [Matrix.IsHermitian, Matrix.conjTranspose_add, Matrix.conjTranspose_conjTranspose,
        add_comm]
    simpa using isHermitian_smul_real hKK (2⁻¹ : ℝ)
  have hsym_norm : ‖Matrix.toEuclideanCLM (𝕜 := ℂ) ((2 : ℂ)⁻¹ • (K + Kᴴ))‖ ≤ γ := by
    rw [map_smul, map_add, norm_smul, show ‖(2 : ℂ)⁻¹‖ = (2 : ℝ)⁻¹ by norm_num]
    calc (2 : ℝ)⁻¹ * ‖Matrix.toEuclideanCLM (𝕜 := ℂ) K + Matrix.toEuclideanCLM (𝕜 := ℂ) Kᴴ‖
        ≤ (2 : ℝ)⁻¹ * (‖Matrix.toEuclideanCLM (𝕜 := ℂ) K‖ +
            ‖Matrix.toEuclideanCLM (𝕜 := ℂ) Kᴴ‖) := by gcongr; exact norm_add_le _ _
      _ ≤ (2 : ℝ)⁻¹ * (γ + γ) := by gcongr
      _ = γ := by ring
  have hsym_psd : ((γ : ℂ) • (1 : Matrix ι ι ℂ) - (2 : ℂ)⁻¹ • (K + Kᴴ)).PosSemidef :=
    posSemidef_smul_one_sub_of_norm_le hsym_herm hsym_norm
  have hident : (2 : ℂ)⁻¹ • (K + Kᴴ) =
      (4 : ℂ)⁻¹ • ((S_B + S_C) * (D + (δ : ℂ) • 1)⁻¹ * (S_B + S_C)) -
      (4 : ℂ)⁻¹ • ((S_B - S_C) * (D + (δ : ℂ) • 1)⁻¹ * (S_B - S_C)) := by
    rw [hK_adj]
    simp only [K, Matrix.add_mul, Matrix.mul_add, Matrix.sub_mul, Matrix.mul_sub]
    ext i j
    simp only [Matrix.smul_apply, Matrix.add_apply, Matrix.sub_apply, smul_eq_mul]
    ring
  -- Step 3 & 4: From 2x2 block matrix [[D, (S_B-S_C)/2], [(S_B-S_C)/2, D + δI]] ⪰ 0,
  -- Schur complement yields D - (1/4)(S_B-S_C)(D + δI)⁻¹(S_B-S_C) ⪰ 0.
  let Bminus : Matrix ι ι ℂ := (2 : ℂ)⁻¹ • (S_B - S_C)
  have hBminus_herm : Bminus.IsHermitian := by
    simpa [Bminus] using isHermitian_smul_real (hSB.sub hSC) (2⁻¹ : ℝ)
  have hblock1 : (Matrix.fromBlocks D Bminus Bminus D).PosSemidef := by
    rw [posSemidef_fromBlocks_same_iff hD hBminus_herm]
    refine ⟨h1, ?_⟩
    have hplus : D + Bminus = D - (2 : ℂ)⁻¹ • (S_C - S_B) := by
      ext i j; simp [Bminus]; ring
    rwa [hplus]
  have hblock2 : (Matrix.fromBlocks D Bminus Bminus (D + (δ : ℂ) • 1)).PosSemidef := by
    have hδ1 : ((δ : ℂ) • (1 : Matrix ι ι ℂ)).PosSemidef := by
      have hs := (Matrix.PosSemidef.one (n := ι) (R := ℂ)).smul hδ.le
      have heq : δ • (1 : Matrix ι ι ℂ) = (δ : ℂ) • (1 : Matrix ι ι ℂ) := by
        ext i j; simp [Complex.real_smul]
      rwa [heq] at hs
    have h0δ : (Matrix.fromBlocks (0 : Matrix ι ι ℂ) 0 0 ((δ : ℂ) • 1)).PosSemidef :=
      posSemidef_fromBlocks_diag Matrix.PosSemidef.zero hδ1
    have hsum := hblock1.add h0δ
    simpa [Matrix.fromBlocks_add] using hsum
  have hschur1 : (D - Bminus * (D + (δ : ℂ) • 1)⁻¹ * Bminus).PosSemidef :=
    (posSemidef_fromBlocks_iff_schur hBminus_herm hDδ_pd).mp hblock2
  -- Step 5 & 6: Combine with hsym_psd and operator antitonicity of inverse.
  have hstep5 : (D + (m : ℂ) • 1 -
      (4 : ℂ)⁻¹ • ((S_B + S_C) * (D + (δ : ℂ) • 1)⁻¹ * (S_B + S_C))).PosSemidef := by
    have hmγ : (((m - γ : ℝ) : ℂ) • (1 : Matrix ι ι ℂ)).PosSemidef := by
      have hs := (Matrix.PosSemidef.one (n := ι) (R := ℂ)).smul
        (sub_nonneg.mpr (le_max_right δ γ))
      have heq : (m - γ) • (1 : Matrix ι ι ℂ) = ((m - γ : ℝ) : ℂ) • (1 : Matrix ι ι ℂ) := by
        ext i j; simp [Complex.real_smul]
      rwa [heq] at hs
    have hcomb := (hschur1.add hsym_psd).add hmγ
    have heq : (D - Bminus * (D + (δ : ℂ) • 1)⁻¹ * Bminus) +
        ((γ : ℂ) • 1 - (2 : ℂ)⁻¹ • (K + Kᴴ)) +
        (((m - γ : ℝ) : ℂ) • 1) =
        D + (m : ℂ) • 1 -
          (4 : ℂ)⁻¹ • ((S_B + S_C) * (D + (δ : ℂ) • 1)⁻¹ * (S_B + S_C)) := by
      rw [hident]
      simp only [Bminus, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
      ext i j
      simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
        Complex.ofReal_sub]
      ring
    rwa [heq] at hcomb
  have hinv_diff : ((D + (δ : ℂ) • 1)⁻¹ - (D + (m : ℂ) • 1)⁻¹).PosSemidef := by
    refine posSemidef_inv_sub_inv hDδ_pd hDm_pd ?_
    have heq : (D + (m : ℂ) • 1) - (D + (δ : ℂ) • 1) =
        (((m - δ : ℝ) : ℂ) • (1 : Matrix ι ι ℂ)) := by
      ext i j; simp [Complex.ofReal_sub]; ring
    rw [heq]
    have hs := (Matrix.PosSemidef.one (n := ι) (R := ℂ)).smul (sub_nonneg.mpr (le_max_left δ γ))
    have heq2 : (m - δ) • (1 : Matrix ι ι ℂ) = ((m - δ : ℝ) : ℂ) • (1 : Matrix ι ι ℂ) := by
      ext i j; simp [Complex.real_smul]
    rwa [heq2] at hs
  let Bplus : Matrix ι ι ℂ := (2 : ℂ)⁻¹ • (S_B + S_C)
  have hBplus_herm : Bplus.IsHermitian := by
    simpa [Bplus] using isHermitian_smul_real (hSB.add hSC) (2⁻¹ : ℝ)
  have hconj : (Bplus * ((D + (δ : ℂ) • 1)⁻¹ - (D + (m : ℂ) • 1)⁻¹) * Bplus).PosSemidef := by
    have hc := hinv_diff.conjTranspose_mul_mul_same Bplus
    rwa [hBplus_herm.eq] at hc
  have hschur2 :
      (D + (m : ℂ) • 1 - Bplus * (D + (m : ℂ) • 1)⁻¹ * Bplus).PosSemidef := by
    have hsum := hstep5.add hconj
    have heq : (D + (m : ℂ) • 1 -
        (4 : ℂ)⁻¹ • ((S_B + S_C) * (D + (δ : ℂ) • 1)⁻¹ * (S_B + S_C))) +
        (Bplus * ((D + (δ : ℂ) • 1)⁻¹ - (D + (m : ℂ) • 1)⁻¹) * Bplus) =
        D + (m : ℂ) • 1 - Bplus * (D + (m : ℂ) • 1)⁻¹ * Bplus := by
      simp only [Bplus, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
      ext i j
      simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
      ring
    rwa [heq] at hsum
  -- Step 7 & 8: Apply Lemma 6.1 backwards.
  have hblock3 : (Matrix.fromBlocks (D + (m : ℂ) • 1) Bplus Bplus
      (D + (m : ℂ) • 1)).PosSemidef :=
    (posSemidef_fromBlocks_iff_schur hBplus_herm hDm_pd).mpr hschur2
  have hDm_herm : (D + (m : ℂ) • 1).IsHermitian := hDm_pd.isHermitian
  have hfinal := ((posSemidef_fromBlocks_same_iff hDm_herm hBplus_herm).mp hblock3).1
  have heq_final : (D + (m : ℂ) • 1) - Bplus =
      (m : ℂ) • 1 - ((2 : ℂ)⁻¹ • (S_B + S_C) - D) := by
    ext i j; simp [Bplus]; ring
  rwa [heq_final] at hfinal

end Papers.arxiv_2607_21811
