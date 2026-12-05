module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohammad Sababheh, Hamid Reza Moradi, "More
   inner product bounds with applications", arXiv:2601.01555, https://arxiv.org/abs/2601.01555.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.InnerProductSpace.NumericalRange
public import PaperLib.Analysis.Matrix.NumericalRange
public import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap
public import TauCeti.Analysis.InnerProductSpace.Modulus
public import TauCeti.Analysis.Matrix.EuclideanLin

/-!
# Two-by-Two Complex Matrix Operators on Euclidean Space

Closed-form operator norms, operator moduli, and numerical radius bounds for `2 × 2` complex
matrices acting on `EuclideanSpace ℂ (Fin 2)` via `Matrix.toEuclideanCLM`, supporting the
block-operator reductions and concrete comparison examples in *More inner product bounds with
applications* (`arXiv:2601.01555v1`).

## Main declarations

* `Papers.arxiv_2601_01555.matFinTwo`, `Papers.arxiv_2601_01555.vecFinTwo`: constructors and
  coordinate APIs for `2 × 2` complex matrices and `EuclideanSpace ℂ (Fin 2)` vectors.
* `Papers.arxiv_2601_01555.opNorm_toEuclideanCLM_finTwo_of_nonneg` and
  `Papers.arxiv_2601_01555.opNorm_sq_toEuclideanCLM_finTwo`: closed-form operator norms for
  `2 × 2` positive Hermitian and general `2 × 2` complex matrices.
* `Papers.arxiv_2601_01555.modulus_toEuclideanCLM_finTwo`: closed-form operator modulus
  `(Matrix.toEuclideanCLM (𝕜 := ℂ) M).modulus` for nonzero `2 × 2` complex matrices.
* `Papers.arxiv_2601_01555.numericalRadius_matFinTwo_upperTri_le`: upper bound on the numerical
  radius of an upper-triangular `2 × 2` matrix with nonnegative entries.
* `Papers.arxiv_2601_01555.finTwoNumRadBound` and
  `Papers.arxiv_2601_01555.numericalRadius_toEuclideanCLM_finTwo_le`: general Bloch-sphere upper
  bound on the numerical radius of an arbitrary `2 × 2` complex matrix operator.

## Source correspondence

Supports the `2 × 2` reductions and concrete matrix examples in Sections 2 and 3 of
`Inner_w_Mixed.tex` (`arXiv:2601.01555v1`).

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open scoped InnerProduct InnerProductSpace ComplexConjugate

namespace Papers.arxiv_2601_01555

section Constructors

/-- Construct a `2 × 2` complex matrix from its four entries `a b c d : ℂ`. -/
def matFinTwo (a b c d : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of fun i j ↦ if i = 0 then (if j = 0 then a else b) else (if j = 0 then c else d)

/-- Definitional unfolding of `matFinTwo`. -/
theorem matFinTwo_def (a b c d : ℂ) :
    matFinTwo a b c d =
      Matrix.of fun i j ↦ if i = 0 then (if j = 0 then a else b) else (if j = 0 then c else d) :=
  rfl

/-- Entry evaluation of `matFinTwo`. -/
@[simp]
theorem matFinTwo_apply (a b c d : ℂ) (i j : Fin 2) :
    matFinTwo a b c d i j =
      if i = 0 then (if j = 0 then a else b) else (if j = 0 then c else d) :=
  rfl

/-- Construct a vector in `EuclideanSpace ℂ (Fin 2)` from its two coordinates `x y : ℂ`. -/
def vecFinTwo (x y : ℂ) : EuclideanSpace ℂ (Fin 2) :=
  WithLp.toLp 2 fun i : Fin 2 ↦ if i = 0 then x else y

/-- Definitional unfolding of `vecFinTwo`. -/
theorem vecFinTwo_def (x y : ℂ) :
    vecFinTwo x y = WithLp.toLp 2 fun i : Fin 2 ↦ if i = 0 then x else y := rfl

/-- Coordinate evaluation of `vecFinTwo`. -/
@[simp]
theorem vecFinTwo_apply (x y : ℂ) (i : Fin 2) :
    vecFinTwo x y i = if i = 0 then x else y := rfl

/-- Squared Euclidean norm of `vecFinTwo x y`. -/
theorem norm_sq_vecFinTwo (x y : ℂ) :
    ‖vecFinTwo x y‖ ^ 2 = ‖x‖ ^ 2 + ‖y‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
  simp

private lemma norm_eq_one_of_sq_eq_one {E : Type*} [SeminormedAddCommGroup E] {x : E}
    (h : ‖x‖ ^ 2 = 1) : ‖x‖ = 1 :=
  (sq_eq_sq₀ (norm_nonneg x) zero_le_one).mp (by simpa using h)

/-- Action of `matFinTwo a b c d` as a continuous linear map on `vecFinTwo x y`. -/
theorem toEuclideanCLM_matFinTwo_apply (a b c d x y : ℂ) :
    Matrix.toEuclideanCLM (𝕜 := ℂ) (matFinTwo a b c d) (vecFinTwo x y) =
      vecFinTwo (a * x + b * y) (c * x + d * y) := by
  ext i
  rw [Matrix.toEuclideanCLM_apply, Matrix.toLpLin_apply]
  simp only [Matrix.mulVec, dotProduct]
  fin_cases i <;> simp

/-- Inner product `⟪vecFinTwo x y, (matFinTwo a b c d).toEuclideanCLM (vecFinTwo x y)⟫_ℂ`. -/
theorem inner_vecFinTwo_matFinTwo (a b c d x y : ℂ) :
    ⟪vecFinTwo x y, Matrix.toEuclideanCLM (𝕜 := ℂ) (matFinTwo a b c d) (vecFinTwo x y)⟫_ℂ =
      star x * (a * x + b * y) + star y * (c * x + d * y) := by
  rw [toEuclideanCLM_matFinTwo_apply, PiLp.inner_apply, Fin.sum_univ_two]
  simp [RCLike.inner_apply, mul_comm]

private lemma finTwo_ext {u v : EuclideanSpace ℂ (Fin 2)} (h0 : u 0 = v 0) (h1 : u 1 = v 1) :
    u = v := by
  refine PiLp.ext fun i ↦ ?_
  fin_cases i
  · exact h0
  · exact h1

private lemma matFinTwo_ext {M N : Matrix (Fin 2) (Fin 2) ℂ}
    (h00 : M 0 0 = N 0 0) (h01 : M 0 1 = N 0 1)
    (h10 : M 1 0 = N 1 0) (h11 : M 1 1 = N 1 1) : M = N := by
  ext i j
  fin_cases i <;> fin_cases j
  · exact h00
  · exact h01
  · exact h10
  · exact h11

end Constructors

section NormAndModulus

private lemma isPositive_toEuclideanCLM_finTwo_aux (a d : ℝ) (b : ℂ)
    (ha : 0 ≤ a) (hd : 0 ≤ d) (hdet : ‖b‖ ^ 2 ≤ a * d) :
    (Matrix.toEuclideanCLM (𝕜 := ℂ) (matFinTwo a b (star b) d)).IsPositive := by
  set H : Matrix (Fin 2) (Fin 2) ℂ := matFinTwo a b (star b) d
  have hH_herm : H.IsHermitian := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [H]
  have hsa : IsSelfAdjoint (Matrix.toEuclideanCLM (𝕜 := ℂ) H) :=
    isSelfAdjoint_iff.mpr ((map_star (Matrix.toEuclideanCLM (𝕜 := ℂ)) H).symm.trans
      (congrArg (Matrix.toEuclideanCLM (𝕜 := ℂ)) hH_herm.eq))
  refine ContinuousLinearMap.isPositive_def.mpr ⟨hsa.isSymmetric, fun v ↦ ?_⟩
  change 0 ≤ RCLike.re ⟪Matrix.toEuclideanCLM (𝕜 := ℂ) H v, v⟫_ℂ
  rw [inner_re_symm]
  set v₀ : ℂ := v 0
  set v₁ : ℂ := v 1
  have hv_eq : v = vecFinTwo v₀ v₁ := by
    ext i; fin_cases i <;> simp [v₀, v₁]
  have hre_form : RCLike.re ⟪v, Matrix.toEuclideanCLM (𝕜 := ℂ) H v⟫_ℂ =
      a * ‖v₀‖ ^ 2 + 2 * (b * star v₀ * v₁).re + d * ‖v₁‖ ^ 2 := by
    rw [hv_eq, inner_vecFinTwo_matFinTwo]
    simp only [RCLike.re_to_complex, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.star_def, Complex.conj_re, Complex.conj_im,
      ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    ring
  rw [hre_form]
  rcases eq_or_lt_of_le ha with rfl | ha_pos
  · have hb0 : b = 0 := norm_le_zero_iff.mp (by nlinarith [norm_nonneg b])
    subst hb0
    simp only [zero_mul, Complex.zero_re, mul_zero, add_zero, zero_add]
    exact mul_nonneg hd (sq_nonneg _)
  · have hquad : ‖(a : ℂ) * v₀ + b * v₁‖ ^ 2 + (a * d - ‖b‖ ^ 2) * ‖v₁‖ ^ 2 =
        a * (a * ‖v₀‖ ^ 2 + 2 * (b * star v₀ * v₁).re + d * ‖v₁‖ ^ 2) := by
      simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.add_re, Complex.add_im,
        Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.star_def,
        Complex.conj_re, Complex.conj_im]
      ring
    have hnn : 0 ≤ a * (a * ‖v₀‖ ^ 2 + 2 * (b * star v₀ * v₁).re + d * ‖v₁‖ ^ 2) := by
      rw [← hquad]
      exact add_nonneg (sq_nonneg _) (mul_nonneg (sub_nonneg.mpr hdet) (sq_nonneg _))
    exact nonneg_of_mul_nonneg_right hnn ha_pos

/-- Exact operator norm of a positive `2 × 2` Hermitian matrix `matFinTwo a b (star b) d`. -/
theorem opNorm_toEuclideanCLM_finTwo_of_nonneg (a d : ℝ) (b : ℂ)
    (ha : 0 ≤ a) (hd : 0 ≤ d) (hdet : ‖b‖ ^ 2 ≤ a * d) :
    ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (matFinTwo a b (star b) d)‖ =
      ((a + d) + √((a - d) ^ 2 + 4 * ‖b‖ ^ 2)) / 2 := by
  set H : Matrix (Fin 2) (Fin 2) ℂ := matFinTwo a b (star b) d
  set T : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2) :=
    Matrix.toEuclideanCLM (𝕜 := ℂ) H
  set disc : ℝ := (a - d) ^ 2 + 4 * ‖b‖ ^ 2
  have hdisc_nn : 0 ≤ disc := by positivity
  set lam : ℝ := ((a + d) + √disc) / 2
  have hlam_nn : 0 ≤ lam := by positivity
  have hH_herm : H.IsHermitian := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [H]
  have hT_sa : IsSelfAdjoint T :=
    isSelfAdjoint_iff.mpr ((map_star (Matrix.toEuclideanCLM (𝕜 := ℂ)) H).symm.trans
      (congrArg (Matrix.toEuclideanCLM (𝕜 := ℂ)) hH_herm.eq))
  have hsqrt_ge : |a - d| ≤ √disc := by
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt (by linarith [sq_nonneg ‖b‖])
  have hlam_a : 0 ≤ lam - a := by
    have h1 : a - d ≤ √disc := (le_abs_self (a - d)).trans hsqrt_ge
    rw [sub_nonneg]
    dsimp only [lam]
    rw [le_div_iff₀ zero_lt_two]
    linarith
  have hlam_d : 0 ≤ lam - d := by
    have h1 : d - a ≤ √disc := by linarith [neg_le_abs (a - d)]
    rw [sub_nonneg]
    dsimp only [lam]
    rw [le_div_iff₀ zero_lt_two]
    linarith
  have hlam_det : ‖-b‖ ^ 2 ≤ (lam - a) * (lam - d) := by
    rw [norm_neg]
    have hsq : √disc ^ 2 = disc := Real.sq_sqrt hdisc_nn
    have hid : 4 * ((lam - a) * (lam - d)) = √disc ^ 2 - (a - d) ^ 2 := by
      dsimp only [lam]
      ring
    rw [hsq] at hid
    dsimp only [disc] at hid
    linarith
  have hle : ‖T‖ ≤ lam := by
    rw [← hT_sa.numericalRadius_eq_opNorm, ContinuousLinearMap.numericalRadius_le_iff hlam_nn]
    intro v hv
    have hpos := isPositive_toEuclideanCLM_finTwo_aux (lam - a) (lam - d) (-b)
      hlam_a hlam_d hlam_det
    have hre_nn := hpos.re_inner_nonneg_right v
    have hshift : Matrix.toEuclideanCLM (𝕜 := ℂ)
        (matFinTwo ((lam - a : ℝ) : ℂ) (-b) (star (-b)) ((lam - d : ℝ) : ℂ)) =
        (lam : ℂ) • (1 : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)) - T := by
      ext u i
      simp only [T, H, Matrix.toEuclideanCLM_apply, Matrix.toLpLin_apply, Matrix.mulVec,
        dotProduct, sub_apply, smul_apply, one_apply_eq_self, PiLp.sub_apply, PiLp.smul_apply,
        smul_eq_mul, matFinTwo_apply]
      fin_cases i <;> simp <;> ring
    rw [hshift, sub_apply, smul_apply, one_apply_eq_self, inner_sub_right, inner_smul_right,
      inner_self_eq_norm_sq_to_K, hv] at hre_nn
    simp only [RCLike.ofReal_one, one_pow, mul_one, map_sub, RCLike.re_to_complex,
      Complex.ofReal_re, sub_nonneg] at hre_nn
    have him : (⟪v, T v⟫_ℂ).im = 0 := by
      have hadj : star ⟪v, T v⟫_ℂ = ⟪v, T v⟫_ℂ := by
        rw [RCLike.star_def, inner_conj_symm, hT_sa.isSymmetric.apply_clm]
      exact Complex.conj_eq_iff_im.mp hadj
    have hre_abs : |RCLike.re ⟪v, T v⟫_ℂ| ≤ lam := by
      have hpos_T := isPositive_toEuclideanCLM_finTwo_aux a d b ha hd hdet
      exact abs_le.mpr ⟨by linarith [hpos_T.re_inner_nonneg_right v], hre_nn⟩
    have hnorm_eq : ‖⟪v, T v⟫_ℂ‖ = |RCLike.re ⟪v, T v⟫_ℂ| := by
      rw [← Complex.re_add_im ⟪v, T v⟫_ℂ, him, Complex.ofReal_zero, zero_mul, add_zero,
        Complex.norm_real, Real.norm_eq_abs]
      rfl
    rw [hnorm_eq]
    exact hre_abs
  have hge : lam ≤ ‖T‖ := by
    by_cases hb0 : b = 0
    · subst hb0
      rcases le_total a d with had | hda
      · have hlam_eq : lam = d := by
          dsimp only [lam, disc]
          simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero,
            add_zero, Real.sqrt_sq_eq_abs, abs_of_nonpos (sub_nonpos.mpr had)]
          ring
        rw [hlam_eq]
        set e₁ : EuclideanSpace ℂ (Fin 2) := vecFinTwo 0 1
        have he₁ : ‖e₁‖ = 1 := norm_eq_one_of_sq_eq_one (by rw [norm_sq_vecFinTwo]; simp)
        have hTe₁ : T e₁ = ((d : ℝ) : ℂ) • e₁ := by
          ext i
          rw [toEuclideanCLM_matFinTwo_apply]
          fin_cases i <;> simp [e₁]
        have hnorm_Te₁ : ‖T e₁‖ = d := by
          rw [hTe₁, norm_smul, he₁, mul_one, Complex.norm_real, Real.norm_of_nonneg hd]
        simpa [he₁, hnorm_Te₁] using T.le_opNorm e₁
      · have hlam_eq : lam = a := by
          dsimp only [lam, disc]
          simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero,
            add_zero, Real.sqrt_sq_eq_abs, abs_of_nonneg (sub_nonneg.mpr hda)]
          ring
        rw [hlam_eq]
        set e₀ : EuclideanSpace ℂ (Fin 2) := vecFinTwo 1 0
        have he₀ : ‖e₀‖ = 1 := norm_eq_one_of_sq_eq_one (by rw [norm_sq_vecFinTwo]; simp)
        have hTe₀ : T e₀ = ((a : ℝ) : ℂ) • e₀ := by
          ext i
          rw [toEuclideanCLM_matFinTwo_apply]
          fin_cases i <;> simp [e₀]
        have hnorm_Te₀ : ‖T e₀‖ = a := by
          rw [hTe₀, norm_smul, he₀, mul_one, Complex.norm_real, Real.norm_of_nonneg ha]
        simpa [he₀, hnorm_Te₀] using T.le_opNorm e₀
    · set s : ℝ := √(‖b‖ ^ 2 + (lam - a) ^ 2)
      have hs_pos : 0 < s := Real.sqrt_pos.mpr (by positivity)
      set v : EuclideanSpace ℂ (Fin 2) := ((s⁻¹ : ℝ) : ℂ) • vecFinTwo b ((lam - a : ℝ) : ℂ)
      have hv_norm : ‖v‖ = 1 := by
        refine norm_eq_one_of_sq_eq_one ?_
        rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hs_pos.le),
          mul_pow, norm_sq_vecFinTwo, Complex.norm_real, Real.norm_of_nonneg hlam_a,
          inv_pow]
        have hs_sq : s ^ 2 = ‖b‖ ^ 2 + (lam - a) ^ 2 := Real.sq_sqrt (by positivity)
        rw [← hs_sq, inv_mul_cancel₀ (by positivity)]
      have hdet_eq : (lam - a) * (lam - d) = ‖b‖ ^ 2 := by
        have hsq : √disc ^ 2 = disc := Real.sq_sqrt hdisc_nn
        have hid : 4 * ((lam - a) * (lam - d)) = √disc ^ 2 - (a - d) ^ 2 := by
          dsimp only [lam]; ring
        rw [hsq] at hid
        dsimp only [disc] at hid
        linarith
      have hTv : T v = ((lam : ℝ) : ℂ) • v := by
        rw [map_smul, toEuclideanCLM_matFinTwo_apply, smul_comm ((lam : ℝ) : ℂ) ((s⁻¹ : ℝ) : ℂ)]
        congr 1
        refine finTwo_ext ?_ ?_
        · simp only [vecFinTwo_apply, ↓reduceIte, PiLp.smul_apply, smul_eq_mul]
          push_cast
          ring
        · simp only [vecFinTwo_apply, one_ne_zero, ↓reduceIte, PiLp.smul_apply, smul_eq_mul]
          have hbb : star b * b = ((‖b‖ ^ 2 : ℝ) : ℂ) := by
            rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq,
              Complex.ofReal_pow]
          rw [hbb, ← hdet_eq]
          push_cast
          ring
      have hnorm_Tv : ‖T v‖ = lam := by
        rw [hTv, norm_smul, hv_norm, mul_one, Complex.norm_real, Real.norm_of_nonneg hlam_nn]
      simpa [hv_norm, hnorm_Tv] using T.le_opNorm v
  exact le_antisymm hle hge

private lemma gram_finTwo_eq_and_det (M : Matrix (Fin 2) (Fin 2) ℂ) :
    let p : ℝ := ‖M 0 0‖ ^ 2 + ‖M 1 0‖ ^ 2
    let r : ℝ := ‖M 0 1‖ ^ 2 + ‖M 1 1‖ ^ 2
    let q : ℂ := star (M 0 0) * M 0 1 + star (M 1 0) * M 1 1
    (Matrix.toEuclideanCLM (𝕜 := ℂ) M)† ∘L Matrix.toEuclideanCLM (𝕜 := ℂ) M =
        Matrix.toEuclideanCLM (𝕜 := ℂ) (matFinTwo (p : ℂ) q (star q) (r : ℂ)) ∧
      ‖q‖ ^ 2 ≤ p * r := by
  intro p r q
  refine ⟨?_, ?_⟩
  · rw [Matrix.adjoint_toEuclideanCLM, ← ContinuousLinearMap.mul_def, ← map_mul]
    congr 1
    have hmul (z : ℂ) : (starRingEnd ℂ) z * z = ((‖z‖ ^ 2 : ℝ) : ℂ) := by
      rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
    refine matFinTwo_ext ?_ ?_ ?_ ?_
    · simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.conjTranspose_apply, Complex.star_def,
        matFinTwo_apply, ↓reduceIte, p]
      rw [hmul (M 0 0), hmul (M 1 0)]
      push_cast
      ring
    · simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.conjTranspose_apply, Complex.star_def,
        matFinTwo_apply, ↓reduceIte, one_ne_zero, q]
    · simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.conjTranspose_apply, Complex.star_def,
        matFinTwo_apply, one_ne_zero, ↓reduceIte, q, map_add, map_mul, RingHomCompTriple.comp_apply,
        RingHom.id_apply]
      ring
    · simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.conjTranspose_apply, Complex.star_def,
        matFinTwo_apply, one_ne_zero, ↓reduceIte, r]
      rw [hmul (M 0 1), hmul (M 1 1)]
      push_cast
      ring
  · have hcs : ‖star (M 0 0) * M 0 1 + star (M 1 0) * M 1 1‖ ≤
        ‖M 0 0‖ * ‖M 0 1‖ + ‖M 1 0‖ * ‖M 1 1‖ :=
      (norm_add_le _ _).trans (by simp)
    have hsq : ‖q‖ ^ 2 ≤ (‖M 0 0‖ * ‖M 0 1‖ + ‖M 1 0‖ * ‖M 1 1‖) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) hcs 2
    exact hsq.trans
      (by dsimp only [p, r]; nlinarith [sq_nonneg (‖M 0 0‖ * ‖M 1 1‖ - ‖M 1 0‖ * ‖M 0 1‖)])

/-- Exact closed-form operator norm squared of `M.toEuclideanCLM` for a `2 × 2` complex
matrix `M`. -/
theorem opNorm_sq_toEuclideanCLM_finTwo (M : Matrix (Fin 2) (Fin 2) ℂ) :
    ‖Matrix.toEuclideanCLM (𝕜 := ℂ) M‖ ^ 2 =
      ((‖M 0 0‖ ^ 2 + ‖M 1 0‖ ^ 2 + (‖M 0 1‖ ^ 2 + ‖M 1 1‖ ^ 2)) +
        √(((‖M 0 0‖ ^ 2 + ‖M 1 0‖ ^ 2) - (‖M 0 1‖ ^ 2 + ‖M 1 1‖ ^ 2)) ^ 2 +
          4 * ‖star (M 0 0) * M 0 1 + star (M 1 0) * M 1 1‖ ^ 2)) / 2 := by
  set T := Matrix.toEuclideanCLM (𝕜 := ℂ) M
  have hnorm_sq : ‖T‖ ^ 2 = ‖T† ∘L T‖ := by
    rw [← ContinuousLinearMap.mul_def, ← ContinuousLinearMap.star_eq_adjoint,
      CStarRing.norm_star_mul_self, sq]
  obtain ⟨hcomp, hdet⟩ := gram_finTwo_eq_and_det M
  rw [hnorm_sq, hcomp, opNorm_toEuclideanCLM_finTwo_of_nonneg _ _ _ (by positivity) (by positivity)
    hdet]

/-- Closed-form operator modulus `(Matrix.toEuclideanCLM (𝕜 := ℂ) M).modulus` for a `2 × 2`
complex matrix `M` with nonzero Frobenius norm (`0 < √(p + r + 2 * δ)`). -/
theorem modulus_toEuclideanCLM_finTwo (M : Matrix (Fin 2) (Fin 2) ℂ)
    (hpos : 0 < √((‖M 0 0‖ ^ 2 + ‖M 1 0‖ ^ 2) + (‖M 0 1‖ ^ 2 + ‖M 1 1‖ ^ 2) +
      2 * √((‖M 0 0‖ ^ 2 + ‖M 1 0‖ ^ 2) * (‖M 0 1‖ ^ 2 + ‖M 1 1‖ ^ 2) -
        ‖star (M 0 0) * M 0 1 + star (M 1 0) * M 1 1‖ ^ 2))) :
    let p : ℝ := ‖M 0 0‖ ^ 2 + ‖M 1 0‖ ^ 2
    let r : ℝ := ‖M 0 1‖ ^ 2 + ‖M 1 1‖ ^ 2
    let q : ℂ := star (M 0 0) * M 0 1 + star (M 1 0) * M 1 1
    let δ : ℝ := √(p * r - ‖q‖ ^ 2)
    let τ : ℝ := √(p + r + 2 * δ)
    (Matrix.toEuclideanCLM (𝕜 := ℂ) M).modulus =
      Matrix.toEuclideanCLM (𝕜 := ℂ) (matFinTwo
        (((p + δ) / τ : ℝ) : ℂ) (((τ⁻¹ : ℝ) : ℂ) * q)
        (star (((τ⁻¹ : ℝ) : ℂ) * q)) (((r + δ) / τ : ℝ) : ℂ)) := by
  intro p r q δ τ
  obtain ⟨hcomp, hdet⟩ := gram_finTwo_eq_and_det M
  have hp : 0 ≤ p := by positivity
  have hr : 0 ≤ r := by positivity
  have hδ_nn : 0 ≤ δ := Real.sqrt_nonneg _
  have hδ_sq : δ ^ 2 = p * r - ‖q‖ ^ 2 := Real.sq_sqrt (sub_nonneg.mpr hdet)
  have hτ_pos : 0 < τ := hpos
  have hτ_sq : τ ^ 2 = p + r + 2 * δ := Real.sq_sqrt (by positivity)
  set a' : ℝ := (p + δ) / τ
  set d' : ℝ := (r + δ) / τ
  set b' : ℂ := ((τ⁻¹ : ℝ) : ℂ) * q
  have ha' : 0 ≤ a' := div_nonneg (add_nonneg hp hδ_nn) hτ_pos.le
  have hd' : 0 ≤ d' := div_nonneg (add_nonneg hr hδ_nn) hτ_pos.le
  have hdet' : ‖b'‖ ^ 2 ≤ a' * d' := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hτ_pos.le), mul_pow,
      inv_pow, ← div_eq_inv_mul]
    dsimp only [a', d']
    rw [div_mul_div_comm, ← sq]
    have h1 : (p + δ) * (r + δ) = p * r + (p + r) * δ + δ ^ 2 := by ring
    rw [h1, hδ_sq]
    have hpr : 0 ≤ p * r - ‖q‖ ^ 2 := sub_nonneg.mpr hdet
    have h3 : 0 ≤ (p + r) * δ := mul_nonneg (add_nonneg hp hr) hδ_nn
    exact div_le_div_of_nonneg_right (by linarith) (sq_nonneg τ)
  set S : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2) :=
    Matrix.toEuclideanCLM (𝕜 := ℂ) (matFinTwo (a' : ℂ) b' (star b') (d' : ℂ))
  have hS_pos : S.IsPositive := isPositive_toEuclideanCLM_finTwo_aux a' d' b' ha' hd' hdet'
  have hS_sq : S ∘L S =
      (Matrix.toEuclideanCLM (𝕜 := ℂ) M)† ∘L Matrix.toEuclideanCLM (𝕜 := ℂ) M := by
    rw [hcomp]
    dsimp only [S]
    rw [← ContinuousLinearMap.mul_def, ← map_mul]
    congr 1
    have hqq : q * (starRingEnd ℂ) q = ((‖q‖ ^ 2 : ℝ) : ℂ) := by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
    have hsq_q : (starRingEnd ℂ) q * q = ((‖q‖ ^ 2 : ℝ) : ℂ) := by
      rw [mul_comm, hqq]
    refine matFinTwo_ext ?_ ?_ ?_ ?_
    · simp only [Matrix.mul_apply, Fin.sum_univ_two, matFinTwo_apply, ↓reduceIte, one_ne_zero,
        a', b']
      have hnum : (((p + δ) / τ : ℝ) : ℂ) * (((p + δ) / τ : ℝ) : ℂ) +
          ((τ⁻¹ : ℝ) : ℂ) * q * star (((τ⁻¹ : ℝ) : ℂ) * q) =
          ((((p + δ) ^ 2 + ‖q‖ ^ 2) / τ ^ 2 : ℝ) : ℂ) := by
        simp only [star_mul, Complex.star_def, Complex.conj_ofReal]
        have h1 : (((τ⁻¹ : ℝ) : ℂ) * q) * ((starRingEnd ℂ) q * ((τ⁻¹ : ℝ) : ℂ)) =
            ((τ⁻¹ ^ 2 : ℝ) : ℂ) * (q * (starRingEnd ℂ) q) := by
          push_cast; ring
        rw [h1, hqq]
        push_cast
        ring
      rw [hnum]
      congr 1
      have htop : (p + δ) ^ 2 + ‖q‖ ^ 2 = p * τ ^ 2 := by
        have h1 : (p + δ) ^ 2 + ‖q‖ ^ 2 = p ^ 2 + 2 * p * δ + δ ^ 2 + ‖q‖ ^ 2 := by ring
        rw [h1, hδ_sq, hτ_sq]
        ring
      rw [htop, mul_div_cancel_right₀ _ (pow_ne_zero 2 hτ_pos.ne')]
    · simp only [Matrix.mul_apply, Fin.sum_univ_two, matFinTwo_apply, ↓reduceIte, one_ne_zero,
        a', b', d']
      have hnum : (((p + δ) / τ : ℝ) : ℂ) * (((τ⁻¹ : ℝ) : ℂ) * q) +
          ((τ⁻¹ : ℝ) : ℂ) * q * (((r + δ) / τ : ℝ) : ℂ) =
          ((((p + r + 2 * δ) / τ ^ 2 : ℝ) : ℂ) * q) := by
        push_cast; ring
      rw [hnum, ← hτ_sq, div_self (pow_ne_zero 2 hτ_pos.ne'), Complex.ofReal_one, one_mul]
    · simp only [Matrix.mul_apply, Fin.sum_univ_two, matFinTwo_apply, ↓reduceIte, one_ne_zero,
        a', b', d']
      have hnum : star (((τ⁻¹ : ℝ) : ℂ) * q) * (((p + δ) / τ : ℝ) : ℂ) +
          (((r + δ) / τ : ℝ) : ℂ) * star (((τ⁻¹ : ℝ) : ℂ) * q) =
          ((((p + r + 2 * δ) / τ ^ 2 : ℝ) : ℂ) * star q) := by
        simp only [star_mul, Complex.star_def, Complex.conj_ofReal]
        push_cast; ring
      rw [hnum, ← hτ_sq, div_self (pow_ne_zero 2 hτ_pos.ne'), Complex.ofReal_one, one_mul]
    · simp only [Matrix.mul_apply, Fin.sum_univ_two, matFinTwo_apply, ↓reduceIte, one_ne_zero,
        b', d']
      have hnum : star (((τ⁻¹ : ℝ) : ℂ) * q) * (((τ⁻¹ : ℝ) : ℂ) * q) +
          (((r + δ) / τ : ℝ) : ℂ) * (((r + δ) / τ : ℝ) : ℂ) =
          ((((‖q‖ ^ 2 + (r + δ) ^ 2) / τ ^ 2 : ℝ) : ℂ)) := by
        simp only [star_mul, Complex.star_def, Complex.conj_ofReal]
        have h1 : ((starRingEnd ℂ) q * ((τ⁻¹ : ℝ) : ℂ)) * (((τ⁻¹ : ℝ) : ℂ) * q) =
            ((τ⁻¹ ^ 2 : ℝ) : ℂ) * ((starRingEnd ℂ) q * q) := by
          push_cast; ring
        rw [h1, hsq_q]
        push_cast
        ring
      rw [hnum]
      congr 1
      have htop : ‖q‖ ^ 2 + (r + δ) ^ 2 = r * τ ^ 2 := by
        have h1 : ‖q‖ ^ 2 + (r + δ) ^ 2 = ‖q‖ ^ 2 + r ^ 2 + 2 * r * δ + δ ^ 2 := by ring
        rw [h1, hδ_sq, hτ_sq]
        ring
      rw [htop, mul_div_cancel_right₀ _ (pow_ne_zero 2 hτ_pos.ne')]
  exact (ContinuousLinearMap.eq_modulus_iff.mpr ⟨hS_pos, hS_sq⟩).symm

end NormAndModulus

section NumericalRadiusBounds

private lemma real_mul_add_mul_sq_le_aux {a₁ a₂ b₁ b₂ : ℝ} :
    (a₁ * b₁ + a₂ * b₂) ^ 2 ≤ (a₁ ^ 2 + a₂ ^ 2) * (b₁ ^ 2 + b₂ ^ 2) := by
  have h : 0 ≤ (a₁ * b₂ - a₂ * b₁) ^ 2 := sq_nonneg _
  linarith

/-- Upper bound on the numerical radius of an upper-triangular `2 × 2` matrix with nonnegative real
entries `matFinTwo a c 0 d`:
`(matFinTwo a c 0 d).numericalRadius ≤ (1 / 2) * (a + d) + (1 / 2) * √((a - d) ^ 2 + c ^ 2)`. -/
theorem numericalRadius_matFinTwo_upperTri_le {a c d : ℝ}
    (ha : 0 ≤ a) (hc : 0 ≤ c) (hd : 0 ≤ d) :
    (matFinTwo (a : ℂ) (c : ℂ) 0 (d : ℂ)).numericalRadius ≤
      (1 / 2 : ℝ) * (a + d) + (1 / 2 : ℝ) * √((a - d) ^ 2 + c ^ 2) := by
  set M : Matrix (Fin 2) (Fin 2) ℂ := matFinTwo (a : ℂ) (c : ℂ) 0 (d : ℂ)
  set disc : ℝ := (a - d) ^ 2 + c ^ 2
  have hdisc_nn : 0 ≤ disc := by positivity
  set rhs : ℝ := (1 / 2 : ℝ) * (a + d) + (1 / 2 : ℝ) * √disc
  have hrhs_nn : 0 ≤ rhs := by positivity
  refine (Matrix.numericalRadius_le_iff hrhs_nn).mpr ?_
  simp only [Matrix.mem_numericalRange_iff]
  rintro _ ⟨z, hz, rfl⟩
  set u : ℝ := ‖z 0‖
  set v : ℝ := ‖z 1‖
  have huv : u ^ 2 + v ^ 2 = 1 := by
    have h := EuclideanSpace.norm_sq_eq z
    rw [hz, one_pow, Fin.sum_univ_two] at h
    exact h.symm
  have hinner : ⟪z, M.toEuclideanLin z⟫_ℂ =
      ((a : ℂ) * (star (z 0) * z 0) + (c : ℂ) * (star (z 0) * z 1)) +
        (d : ℂ) * (star (z 1) * z 1) := by
    rw [PiLp.inner_apply, Fin.sum_univ_two]
    simp only [M, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
      matFinTwo_apply, ↓reduceIte, one_ne_zero, zero_mul, zero_add, RCLike.inner_apply,
      ← Complex.star_def]
    ring
  have hnorm_le : ‖⟪z, M.toEuclideanLin z⟫_ℂ‖ ≤ a * u ^ 2 + c * u * v + d * v ^ 2 := by
    rw [hinner]
    calc ‖((a : ℂ) * (star (z 0) * z 0) + (c : ℂ) * (star (z 0) * z 1)) +
          (d : ℂ) * (star (z 1) * z 1)‖
        ≤ ‖(a : ℂ) * (star (z 0) * z 0) + (c : ℂ) * (star (z 0) * z 1)‖ +
          ‖(d : ℂ) * (star (z 1) * z 1)‖ := norm_add_le _ _
      _ ≤ ‖(a : ℂ) * (star (z 0) * z 0)‖ + ‖(c : ℂ) * (star (z 0) * z 1)‖ +
          ‖(d : ℂ) * (star (z 1) * z 1)‖ := add_le_add (norm_add_le _ _) le_rfl
      _ = a * u ^ 2 + c * u * v + d * v ^ 2 := by
          simp only [norm_mul, norm_star, Complex.norm_real, Real.norm_of_nonneg ha,
            Real.norm_of_nonneg hc, Real.norm_of_nonneg hd, u, v]
          ring
  have hcs_sq : ((a - d) * (u ^ 2 - v ^ 2) + c * (2 * u * v)) ^ 2 ≤ √disc ^ 2 := by
    have h1 :=
      real_mul_add_mul_sq_le_aux (a₁ := a - d) (a₂ := c) (b₁ := u ^ 2 - v ^ 2) (b₂ := 2 * u * v)
    have hid : (u ^ 2 - v ^ 2) ^ 2 + (2 * u * v) ^ 2 = (u ^ 2 + v ^ 2) ^ 2 := by ring
    rw [hid, huv, one_pow, mul_one] at h1
    change ((a - d) * (u ^ 2 - v ^ 2) + c * (2 * u * v)) ^ 2 ≤ disc at h1
    rw [← Real.sq_sqrt hdisc_nn] at h1
    exact h1
  have hcs : (a - d) * (u ^ 2 - v ^ 2) + c * (2 * u * v) ≤ √disc :=
    (abs_le_of_sq_le_sq' hcs_sq (Real.sqrt_nonneg _)).2
  have hquad_id : a * u ^ 2 + c * u * v + d * v ^ 2 =
      (1 / 2 : ℝ) * (a + d) * (u ^ 2 + v ^ 2) +
        (1 / 2 : ℝ) * ((a - d) * (u ^ 2 - v ^ 2) + c * (2 * u * v)) := by
    ring
  rw [hquad_id, huv, mul_one] at hnorm_le
  exact hnorm_le.trans (by dsimp only [rhs]; linarith)

/-- Closed-form Bloch-sphere upper bound on the numerical radius of an arbitrary `2 × 2` complex
matrix `matFinTwo a b c d`. -/
def finTwoNumRadBound (a b c d : ℂ) : ℝ :=
  let α : ℂ := (a - d) / 2
  let β : ℂ := (b + c) / 2
  let γ : ℂ := Complex.I * (b - c) / 2
  let nR : ℝ := α.re ^ 2 + β.re ^ 2 + γ.re ^ 2
  let nI : ℝ := α.im ^ 2 + β.im ^ 2 + γ.im ^ 2
  let dotRI : ℝ := α.re * α.im + β.re * β.im + γ.re * γ.im
  ‖a + d‖ / 2 + √(((nR + nI) + √((nR - nI) ^ 2 + 4 * dotRI ^ 2)) / 2)

/-- Definitional unfolding of `finTwoNumRadBound`. -/
theorem finTwoNumRadBound_def (a b c d : ℂ) :
    finTwoNumRadBound a b c d =
      let α : ℂ := (a - d) / 2
      let β : ℂ := (b + c) / 2
      let γ : ℂ := Complex.I * (b - c) / 2
      let nR : ℝ := α.re ^ 2 + β.re ^ 2 + γ.re ^ 2
      let nI : ℝ := α.im ^ 2 + β.im ^ 2 + γ.im ^ 2
      let dotRI : ℝ := α.re * α.im + β.re * β.im + γ.re * γ.im
      ‖a + d‖ / 2 + √(((nR + nI) + √((nR - nI) ^ 2 + 4 * dotRI ^ 2)) / 2) :=
  rfl

/-- `finTwoNumRadBound a b c d` is always nonnegative. -/
theorem finTwoNumRadBound_nonneg (a b c d : ℂ) : 0 ≤ finTwoNumRadBound a b c d := by
  rw [finTwoNumRadBound_def]
  positivity

private lemma bloch_sphere_quadratic_le (α β γ : ℂ) (s₁ s₂ s₃ : ℝ)
    (hs : s₁ ^ 2 + s₂ ^ 2 + s₃ ^ 2 = 1) :
    let nR : ℝ := α.re ^ 2 + β.re ^ 2 + γ.re ^ 2
    let nI : ℝ := α.im ^ 2 + β.im ^ 2 + γ.im ^ 2
    let dotRI : ℝ := α.re * α.im + β.re * β.im + γ.re * γ.im
    ‖α * (s₁ : ℂ) + β * (s₂ : ℂ) + γ * (s₃ : ℂ)‖ ≤
      √(((nR + nI) + √((nR - nI) ^ 2 + 4 * dotRI ^ 2)) / 2) := by
  intro nR nI dotRI
  set disc : ℝ := (nR - nI) ^ 2 + 4 * dotRI ^ 2
  have hdisc_nn : 0 ≤ disc := by positivity
  set radSq : ℝ := ((nR + nI) + √disc) / 2
  have hradSq_nn : 0 ≤ radSq := by positivity
  set pR : ℝ := α.re * s₁ + β.re * s₂ + γ.re * s₃
  set pI : ℝ := α.im * s₁ + β.im * s₂ + γ.im * s₃
  have hnorm_sq : ‖α * (s₁ : ℂ) + β * (s₂ : ℂ) + γ * (s₃ : ℂ)‖ ^ 2 = pR ^ 2 + pI ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, mul_zero, sub_zero, pR, pI]
    ring
  refine (sq_le_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _)).mp ?_
  rw [hnorm_sq, Real.sq_sqrt hradSq_nn]
  rcases eq_or_lt_of_le hradSq_nn with hzero | hpos
  · have hnR_nn : 0 ≤ nR := by positivity
    have hnI_nn : 0 ≤ nI := by positivity
    have hsqrt_nn : 0 ≤ √disc := Real.sqrt_nonneg disc
    have hsum0 : (nR + nI) + √disc = 0 := by dsimp only [radSq] at hzero; linarith
    have hnR0 : nR = 0 := by linarith
    have hnI0 : nI = 0 := by linarith
    dsimp only [nR] at hnR0
    dsimp only [nI] at hnI0
    have hαr : α.re = 0 := sq_eq_zero_iff.mp (by
      have h1 : α.re ^ 2 ≤ 0 := by linarith [sq_nonneg β.re, sq_nonneg γ.re]
      exact le_antisymm h1 (sq_nonneg _))
    have hβr : β.re = 0 := sq_eq_zero_iff.mp (by
      have h1 : β.re ^ 2 ≤ 0 := by linarith [sq_nonneg α.re, sq_nonneg γ.re]
      exact le_antisymm h1 (sq_nonneg _))
    have hγr : γ.re = 0 := sq_eq_zero_iff.mp (by
      have h1 : γ.re ^ 2 ≤ 0 := by linarith [sq_nonneg α.re, sq_nonneg β.re]
      exact le_antisymm h1 (sq_nonneg _))
    have hαi : α.im = 0 := sq_eq_zero_iff.mp (by
      have h1 : α.im ^ 2 ≤ 0 := by linarith [sq_nonneg β.im, sq_nonneg γ.im]
      exact le_antisymm h1 (sq_nonneg _))
    have hβi : β.im = 0 := sq_eq_zero_iff.mp (by
      have h1 : β.im ^ 2 ≤ 0 := by linarith [sq_nonneg α.im, sq_nonneg γ.im]
      exact le_antisymm h1 (sq_nonneg _))
    have hγi : γ.im = 0 := sq_eq_zero_iff.mp (by
      have h1 : γ.im ^ 2 ≤ 0 := by linarith [sq_nonneg α.im, sq_nonneg β.im]
      exact le_antisymm h1 (sq_nonneg _))
    simp [pR, pI, hαr, hβr, hγr, hαi, hβi, hγi, ← hzero]
  · have hsqrt_ge : |nR - nI| ≤ √disc := by
      rw [← Real.sqrt_sq_eq_abs]
      exact Real.sqrt_le_sqrt (by linarith [sq_nonneg dotRI])
    have hnR_le : nR ≤ radSq := by
      have h1 : nR - nI ≤ √disc := (le_abs_self _).trans hsqrt_ge
      dsimp only [radSq]
      linarith
    have hnI_le : nI ≤ radSq := by
      have h1 : nI - nR ≤ √disc := by linarith [neg_le_abs (nR - nI)]
      dsimp only [radSq]
      linarith
    have hdet_eq : (radSq - nR) * (radSq - nI) = dotRI ^ 2 := by
      have hsq : √disc ^ 2 = disc := Real.sq_sqrt hdisc_nn
      have hid : 4 * ((radSq - nR) * (radSq - nI)) = √disc ^ 2 - (nR - nI) ^ 2 := by
        dsimp only [radSq]; ring
      rw [hsq] at hid
      dsimp only [disc] at hid
      linarith
    have hquad_nn : 0 ≤ (radSq - nR) * pR ^ 2 - 2 * dotRI * pR * pI + (radSq - nI) * pI ^ 2 := by
      rcases eq_or_lt_of_le (sub_nonneg.mpr hnR_le) with h0 | hposR
      · have hdot0 : dotRI = 0 := sq_eq_zero_iff.mp (by rw [← hdet_eq, ← h0, zero_mul])
        rw [← h0, hdot0]
        have h1 : 0 ≤ (radSq - nI) * pI ^ 2 := mul_nonneg (sub_nonneg.mpr hnI_le) (sq_nonneg pI)
        linarith
      · have hmul : 0 ≤ (radSq - nR) *
            ((radSq - nR) * pR ^ 2 - 2 * dotRI * pR * pI + (radSq - nI) * pI ^ 2) := by
          have hid : (radSq - nR) *
              ((radSq - nR) * pR ^ 2 - 2 * dotRI * pR * pI + (radSq - nI) * pI ^ 2) =
              ((radSq - nR) * pR - dotRI * pI) ^ 2 +
                ((radSq - nR) * (radSq - nI) - dotRI ^ 2) * pI ^ 2 := by
            ring
          rw [hid, hdet_eq, sub_self, zero_mul, add_zero]
          exact sq_nonneg _
        exact nonneg_of_mul_nonneg_right hmul hposR
    set w₁ : ℝ := radSq * s₁ - pR * α.re - pI * α.im
    set w₂ : ℝ := radSq * s₂ - pR * β.re - pI * β.im
    set w₃ : ℝ := radSq * s₃ - pR * γ.re - pI * γ.im
    have hgram : radSq * (radSq - pR ^ 2 - pI ^ 2) =
        (w₁ ^ 2 + w₂ ^ 2 + w₃ ^ 2) +
          ((radSq - nR) * pR ^ 2 - 2 * dotRI * pR * pI + (radSq - nI) * pI ^ 2) := by
      have hid : radSq ^ 2 * (s₁ ^ 2 + s₂ ^ 2 + s₃ ^ 2) - 2 * radSq * (pR ^ 2 + pI ^ 2) +
          (nR * pR ^ 2 + 2 * dotRI * pR * pI + nI * pI ^ 2) =
          (w₁ ^ 2 + w₂ ^ 2 + w₃ ^ 2) := by
        dsimp only [w₁, w₂, w₃, pR, pI, nR, nI, dotRI]
        ring
      rw [hs, mul_one] at hid
      linarith
    have hprod_nn : 0 ≤ radSq * (radSq - pR ^ 2 - pI ^ 2) := by
      rw [hgram]
      exact add_nonneg (by positivity) hquad_nn
    have hsub_nn : 0 ≤ radSq - pR ^ 2 - pI ^ 2 := nonneg_of_mul_nonneg_right hprod_nn hpos
    linarith

/-- General Bloch-sphere upper bound on the numerical radius of
`(matFinTwo a b c d).toEuclideanCLM`:
`ω(matFinTwo a b c d) ≤ finTwoNumRadBound a b c d`. -/
theorem numericalRadius_toEuclideanCLM_finTwo_le (a b c d : ℂ) :
    (Matrix.toEuclideanCLM (𝕜 := ℂ) (matFinTwo a b c d)).numericalRadius ≤
      finTwoNumRadBound a b c d := by
  set T := Matrix.toEuclideanCLM (𝕜 := ℂ) (matFinTwo a b c d)
  refine ContinuousLinearMap.numericalRadius_le_iff (finTwoNumRadBound_nonneg a b c d) |>.mpr ?_
  intro z hz
  set z₀ : ℂ := z 0
  set z₁ : ℂ := z 1
  have hz_eq : z = vecFinTwo z₀ z₁ := by
    ext i; fin_cases i <;> simp [z₀, z₁]
  have hz_sq : (z₀.re ^ 2 + z₀.im ^ 2) + (z₁.re ^ 2 + z₁.im ^ 2) = 1 := by
    have h := EuclideanSpace.norm_sq_eq z
    rw [hz, one_pow, Fin.sum_univ_two] at h
    change 1 = ‖z₀‖ ^ 2 + ‖z₁‖ ^ 2 at h
    rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq,
      Complex.normSq_apply, Complex.normSq_apply] at h
    linarith
  set s₁ : ℝ := (z₀.re ^ 2 + z₀.im ^ 2) - (z₁.re ^ 2 + z₁.im ^ 2)
  set s₂ : ℝ := 2 * (z₀.re * z₁.re + z₀.im * z₁.im)
  set s₃ : ℝ := 2 * (z₀.re * z₁.im - z₀.im * z₁.re)
  have hs_sphere : s₁ ^ 2 + s₂ ^ 2 + s₃ ^ 2 = 1 := by
    have hid : s₁ ^ 2 + s₂ ^ 2 + s₃ ^ 2 =
        ((z₀.re ^ 2 + z₀.im ^ 2) + (z₁.re ^ 2 + z₁.im ^ 2)) ^ 2 := by
      dsimp only [s₁, s₂, s₃]
      ring
    rw [hid, hz_sq, one_pow]
  set α : ℂ := (a - d) / 2
  set β : ℂ := (b + c) / 2
  set γ : ℂ := Complex.I * (b - c) / 2
  have hinner : ⟪z, T z⟫_ℂ =
      (a + d) / 2 + (α * (s₁ : ℂ) + β * (s₂ : ℂ) + γ * (s₃ : ℂ)) := by
    have hhom : ⟪z, T z⟫_ℂ =
        ((a + d) / 2) * (((z₀.re ^ 2 + z₀.im ^ 2) + (z₁.re ^ 2 + z₁.im ^ 2) : ℝ) : ℂ) +
          (α * (s₁ : ℂ) + β * (s₂ : ℂ) + γ * (s₃ : ℂ)) := by
      rw [hz_eq]
      dsimp only [T]
      rw [inner_vecFinTwo_matFinTwo]
      apply Complex.ext
      · simp only [Complex.add_re, Complex.div_ofNat_re, Complex.mul_re, Complex.sub_re,
          Complex.I_re, Complex.I_im, Complex.sub_im, Complex.ofReal_re, Complex.ofReal_im,
          Complex.star_def, Complex.conj_re, Complex.conj_im, α, β, γ, s₁, s₂, s₃]
        simp only [Complex.add_im, Complex.mul_im]
        ring
      · simp only [Complex.add_im, Complex.div_ofNat_im, Complex.mul_im, Complex.sub_im,
          Complex.I_re, Complex.I_im, Complex.sub_re, Complex.ofReal_re, Complex.ofReal_im,
          Complex.star_def, Complex.conj_re, Complex.conj_im, α, β, γ, s₁, s₂, s₃]
        simp only [Complex.add_re, Complex.mul_re]
        ring
    rwa [hz_sq, Complex.ofReal_one, mul_one] at hhom
  have hbloch := bloch_sphere_quadratic_le α β γ s₁ s₂ s₃ hs_sphere
  rw [hinner, finTwoNumRadBound_def]
  calc ‖(a + d) / 2 + (α * (s₁ : ℂ) + β * (s₂ : ℂ) + γ * (s₃ : ℂ))‖
      ≤ ‖(a + d) / 2‖ + ‖α * (s₁ : ℂ) + β * (s₂ : ℂ) + γ * (s₃ : ℂ)‖ := norm_add_le _ _
    _ ≤ ‖a + d‖ / 2 + _ := by
        rw [norm_div, Complex.norm_ofNat]
        exact add_le_add le_rfl hbloch

end NumericalRadiusBounds

end Papers.arxiv_2601_01555
