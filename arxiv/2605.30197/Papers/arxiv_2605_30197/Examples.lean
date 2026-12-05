module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anton Arnold, Stefan Egger, "Connection of
   hypocoercivity and hypocontractivity via the $θ$-methods", arXiv:2605.30197 (v2),
   https://arxiv.org/abs/2605.30197. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_30197.ThetaMethods
public import TauCeti.Analysis.Matrix.EuclideanLin

import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Examples and $2 \times 2$ Spectral Norm Formula (Section 4)

Formalization of Section 4 (Examples 1 and 2, together with the $2 \times 2$ real matrix spectral
norm formula) of Arnold and Egger, "Connection of hypocoercivity and hypocontractivity via the
$\theta$-methods" (`arXiv:2605.30197v2`):

1. **$2 \times 2$ real matrix spectral norm**: `mat2`, `mat2_discriminant_nonneg`,
   `mat2_spectralNormSq_nonneg`, and `norm_toEuclideanCLM_mat2_ofReal`.
2. **Example 1 (`m_{HC} = 1`)**: `example1B`, `example1B_hermitianPart`, `example1B_hcGram_one`,
   `example1B_hasHCIndex_one`, `example1B_isHypocoercive`; explicit Euler
   (`example1_explicit_formula`, `example1_explicit_apply_e0_norm`,
   `example1_explicit_not_semiContractive`, `example1_explicit_not_semiContractive_via_theorem5`);
   and implicit Euler (`example1_implicit_formula`, `example1_implicit_g_eq`,
   `example1_implicit_h_eq`, `example1_implicit_discriminant_eq`, `example1_implicit_norm`,
   `example1_implicit_contractive`).
3. **Example 2 (`m_{HC} = 0`)**: `example2B`, `example2B_hermitianPart`,
   `example2B_hasHCIndex_zero`, `example2B_isHypocoercive`; explicit Euler
   (`example2_explicit_formula`, `example2_explicit_norm`, `example2_explicit_threshold`);
   and implicit Euler (`example2_implicit_formula`, `example2_implicit_norm`,
   `example2_implicit_contractive`).
-/

public section

noncomputable section

namespace Papers.arxiv_2605_30197

open scoped InnerProductSpace

/-! ### 2x2 Matrix Constructor, Algebra, and Spectral Norm Formula -/

section MatrixTwoByTwo

/-- Explicit $2 \times 2$ complex matrix constructor avoiding nested 2D notation. -/
def mat2 (a b c d : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of fun i j ↦ if i = 0 then (if j = 0 then a else b) else (if j = 0 then c else d)

/-- Definitional expansion of `mat2`. -/
theorem mat2_def (a b c d : ℂ) :
    mat2 a b c d =
      Matrix.of fun i j ↦
        if i = 0 then (if j = 0 then a else b) else (if j = 0 then c else d) := by
  rw [mat2]

@[simp] theorem mat2_zero_zero (a b c d : ℂ) : mat2 a b c d 0 0 = a := by rw [mat2_def]; simp
@[simp] theorem mat2_zero_one (a b c d : ℂ) : mat2 a b c d 0 1 = b := by rw [mat2_def]; simp
@[simp] theorem mat2_one_zero (a b c d : ℂ) : mat2 a b c d 1 0 = c := by rw [mat2_def]; simp
@[simp] theorem mat2_one_one (a b c d : ℂ) : mat2 a b c d 1 1 = d := by rw [mat2_def]; simp

private lemma mat2_eq_of_entries {M : Matrix (Fin 2) (Fin 2) ℂ} {a b c d : ℂ}
    (h00 : M 0 0 = a) (h01 : M 0 1 = b) (h10 : M 1 0 = c) (h11 : M 1 1 = d) :
    M = mat2 a b c d := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [h00, h01, h10, h11]

private lemma mat2_ext {a₁ b₁ c₁ d₁ a₂ b₂ c₂ d₂ : ℂ}
    (h00 : a₁ = a₂) (h01 : b₁ = b₂) (h10 : c₁ = c₂) (h11 : d₁ = d₂) :
    mat2 a₁ b₁ c₁ d₁ = mat2 a₂ b₂ c₂ d₂ := by
  rw [h00, h01, h10, h11]

private lemma mat2_one : (1 : Matrix (Fin 2) (Fin 2) ℂ) = mat2 1 0 0 1 :=
  mat2_eq_of_entries rfl rfl rfl rfl

private lemma mat2_add (a₁ b₁ c₁ d₁ a₂ b₂ c₂ d₂ : ℂ) :
    mat2 a₁ b₁ c₁ d₁ + mat2 a₂ b₂ c₂ d₂ = mat2 (a₁ + a₂) (b₁ + b₂) (c₁ + c₂) (d₁ + d₂) :=
  mat2_eq_of_entries rfl rfl rfl rfl

private lemma mat2_sub (a₁ b₁ c₁ d₁ a₂ b₂ c₂ d₂ : ℂ) :
    mat2 a₁ b₁ c₁ d₁ - mat2 a₂ b₂ c₂ d₂ = mat2 (a₁ - a₂) (b₁ - b₂) (c₁ - c₂) (d₁ - d₂) :=
  mat2_eq_of_entries rfl rfl rfl rfl

private lemma mat2_smul (r a b c d : ℂ) :
    r • mat2 a b c d = mat2 (r * a) (r * b) (r * c) (r * d) :=
  mat2_eq_of_entries rfl rfl rfl rfl

private lemma mat2_mul (a₁ b₁ c₁ d₁ a₂ b₂ c₂ d₂ : ℂ) :
    mat2 a₁ b₁ c₁ d₁ * mat2 a₂ b₂ c₂ d₂ =
      mat2 (a₁ * a₂ + b₁ * c₂) (a₁ * b₂ + b₁ * d₂)
        (c₁ * a₂ + d₁ * c₂) (c₁ * b₂ + d₁ * d₂) := by
  refine mat2_eq_of_entries ?_ ?_ ?_ ?_ <;> simp [Matrix.mul_apply, Fin.sum_univ_two]

private lemma mat2_conjTranspose (a b c d : ℂ) :
    Matrix.conjTranspose (mat2 a b c d) = mat2 (star a) (star c) (star b) (star d) :=
  mat2_eq_of_entries rfl rfl rfl rfl

private lemma mat2_det (a b c d : ℂ) : (mat2 a b c d).det = a * d - b * c := by
  rw [Matrix.det_fin_two]; simp

private lemma toEuclideanCLM_mat2_hermitianPart (a b c d : ℂ) :
    (Matrix.toEuclideanCLM (𝕜 := ℂ) (mat2 a b c d)).hermitianPart =
      Matrix.toEuclideanCLM (𝕜 := ℂ)
        (mat2 ((1 / 2 : ℂ) * (a + star a)) ((1 / 2 : ℂ) * (b + star c))
          ((1 / 2 : ℂ) * (c + star b)) ((1 / 2 : ℂ) * (d + star d))) := by
  rw [ContinuousLinearMap.hermitianPart_def, Matrix.adjoint_toEuclideanCLM,
    mat2_conjTranspose, ← map_add, ← map_smul, mat2_add, mat2_smul]

private lemma re_inner_toEuclideanCLM_mat2_ofReal (a b c d : ℝ)
    (x : EuclideanSpace ℂ (Fin 2)) :
    (⟪Matrix.toEuclideanCLM (𝕜 := ℂ) (mat2 (a : ℂ) (b : ℂ) (c : ℂ) (d : ℂ)) x, x⟫_ℂ).re =
      a * ‖x 0‖ ^ 2 + d * ‖x 1‖ ^ 2 +
        b * (x 1 * star (x 0)).re + c * (x 0 * star (x 1)).re := by
  rw [PiLp.inner_apply, Fin.sum_univ_two]
  simp only [RCLike.inner_apply', Matrix.toEuclideanCLM_apply_apply, Fin.sum_univ_two,
    mat2_zero_zero, mat2_zero_one, mat2_one_zero, mat2_one_one, ← Complex.normSq_eq_norm_sq,
    Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
    Complex.ofReal_re, Complex.ofReal_im, Complex.star_def, Complex.conj_re, Complex.conj_im]
  ring

private lemma norm_ofReal_mul_add_ofReal_mul_sq (a b : ℝ) (z₀ z₁ : ℂ) :
    ‖(a : ℂ) * z₀ + (b : ℂ) * z₁‖ ^ 2 =
      a ^ 2 * ‖z₀‖ ^ 2 + b ^ 2 * ‖z₁‖ ^ 2 + 2 * a * b * (star z₀ * z₁).re := by
  simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.add_re, Complex.add_im,
    Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.star_def,
    Complex.conj_re, Complex.conj_im]
  ring

private lemma norm_sq_toEuclideanCLM_mat2_ofReal_apply (a b c d : ℝ)
    (x : EuclideanSpace ℂ (Fin 2)) :
    ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (mat2 (a : ℂ) (b : ℂ) (c : ℂ) (d : ℂ)) x‖ ^ 2 =
      (a ^ 2 + c ^ 2) * ‖x 0‖ ^ 2 + (b ^ 2 + d ^ 2) * ‖x 1‖ ^ 2 +
        2 * (a * b + c * d) * (star (x 0) * x 1).re := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two,
    Matrix.toEuclideanCLM_apply_apply, Matrix.toEuclideanCLM_apply_apply,
    Fin.sum_univ_two, Fin.sum_univ_two]
  simp only [mat2_zero_zero, mat2_zero_one, mat2_one_zero, mat2_one_one]
  rw [norm_ofReal_mul_add_ofReal_mul_sq a b, norm_ofReal_mul_add_ofReal_mul_sq c d]
  ring

private lemma mat2_discriminant_identity (a b c d : ℝ) :
    (a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2) ^ 2 - 4 * (a * d - b * c) ^ 2 =
      ((a ^ 2 + c ^ 2) - (b ^ 2 + d ^ 2)) ^ 2 + 4 * (a * b + c * d) ^ 2 := by
  ring

/-- Nonnegativity of the singular-value discriminant $g^2 - 4h$ for a real $2 \times 2$ matrix. -/
theorem mat2_discriminant_nonneg (a b c d : ℝ) :
    0 ≤ (a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2) ^ 2 - 4 * (a * d - b * c) ^ 2 := by
  rw [mat2_discriminant_identity]; positivity

/-- Nonnegativity of $(g + \sqrt{g^2 - 4h}) / 2$ for a real $2 \times 2$ matrix. -/
theorem mat2_spectralNormSq_nonneg (a b c d : ℝ) :
    0 ≤ ((a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2) +
      Real.sqrt ((a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2) ^ 2 - 4 * (a * d - b * c) ^ 2)) / 2 := by
  have hg : 0 ≤ a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 := by positivity
  have hs : 0 ≤ Real.sqrt ((a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2) ^ 2 - 4 * (a * d - b * c) ^ 2) :=
    Real.sqrt_nonneg _
  linarith

/-- Spectral norm formula for a real $2 \times 2$ matrix acting on $\mathbb{C}^2$:
`‖T‖ = √((g + √(g^2 - 4h)) / 2)` where `g = a^2 + b^2 + c^2 + d^2` and `h = (ad - bc)^2`. -/
theorem norm_toEuclideanCLM_mat2_ofReal (a b c d : ℝ) :
    ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (mat2 (a : ℂ) (b : ℂ) (c : ℂ) (d : ℂ))‖ =
      Real.sqrt (((a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2) +
        Real.sqrt ((a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2) ^ 2 - 4 * (a * d - b * c) ^ 2)) / 2) := by
  set T := Matrix.toEuclideanCLM (𝕜 := ℂ) (mat2 (a : ℂ) (b : ℂ) (c : ℂ) (d : ℂ))
  set α : ℝ := a ^ 2 + c ^ 2
  set β : ℝ := b ^ 2 + d ^ 2
  set γ : ℝ := a * b + c * d
  set g : ℝ := a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2
  set h : ℝ := (a * d - b * c) ^ 2
  set S : ℝ := Real.sqrt (g ^ 2 - 4 * h)
  set L : ℝ := (g + S) / 2
  have hdisc : g ^ 2 - 4 * h = (α - β) ^ 2 + 4 * γ ^ 2 := by
    simpa only [g, h, α, β, γ] using mat2_discriminant_identity a b c d
  have hL_nn : 0 ≤ L := mat2_spectralNormSq_nonneg a b c d
  have hS_sq : S ^ 2 = (α - β) ^ 2 + 4 * γ ^ 2 := by
    rw [show S = Real.sqrt (g ^ 2 - 4 * h) from rfl,
      Real.sq_sqrt (mat2_discriminant_nonneg a b c d), hdisc]
  have hS_ge_abs : |α - β| ≤ S := by
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt (by rw [hdisc]; linarith [sq_nonneg γ])
  have hg_eq : g = α + β := by dsimp only [g, α, β]; ring
  have hL_sub_α : 0 ≤ L - α := by
    dsimp only [L]; rw [hg_eq]; linarith [(le_abs_self _).trans hS_ge_abs]
  have hL_sub_β : 0 ≤ L - β := by
    dsimp only [L]; rw [hg_eq]; linarith [(neg_le_abs _).trans hS_ge_abs]
  have hprod : (L - α) * (L - β) = γ ^ 2 := by
    rw [show (L - α) * (L - β) = (S ^ 2 - (α - β) ^ 2) / 4 by dsimp only [L]; rw [hg_eq]; ring,
      hS_sq]; ring
  have hT_sq : ∀ x : EuclideanSpace ℂ (Fin 2), ‖T x‖ ^ 2 ≤ L * ‖x‖ ^ 2 := by
    intro x
    rw [norm_sq_toEuclideanCLM_mat2_ofReal_apply, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    set A : ℝ := (L - α) * ‖x 0‖ ^ 2 + (L - β) * ‖x 1‖ ^ 2
    set B : ℝ := 2 * γ * (star (x 0) * x 1).re
    have hA_nn : 0 ≤ A :=
      add_nonneg (mul_nonneg hL_sub_α (sq_nonneg _)) (mul_nonneg hL_sub_β (sq_nonneg _))
    have hre_sq : (star (x 0) * x 1).re ^ 2 ≤ ‖x 0‖ ^ 2 * ‖x 1‖ ^ 2 := by
      have h1 : |(star (x 0) * x 1).re| ≤ ‖x 0‖ * ‖x 1‖ := by
        simpa only [norm_mul, norm_star] using Complex.abs_re_le_norm (star (x 0) * x 1)
      simpa only [mul_pow, sq_abs] using pow_le_pow_left₀ (abs_nonneg _) h1 2
    have hB_sq : B ^ 2 ≤ A ^ 2 := by
      have hB2 : B ^ 2 ≤ 4 * γ ^ 2 * (‖x 0‖ ^ 2 * ‖x 1‖ ^ 2) := by
        rw [show B ^ 2 = 4 * γ ^ 2 * (star (x 0) * x 1).re ^ 2 by dsimp only [B]; ring]
        exact mul_le_mul_of_nonneg_left hre_sq (by positivity)
      have hA_id : A ^ 2 - 4 * γ ^ 2 * (‖x 0‖ ^ 2 * ‖x 1‖ ^ 2) =
          ((L - α) * ‖x 0‖ ^ 2 - (L - β) * ‖x 1‖ ^ 2) ^ 2 := by
        dsimp only [A]; rw [← hprod]; ring
      nlinarith [sq_nonneg ((L - α) * ‖x 0‖ ^ 2 - (L - β) * ‖x 1‖ ^ 2)]
    have hBA : B ≤ A := by
      by_contra hlt; have hlt' : A < B := not_le.mp hlt; nlinarith
    have hid : L * (‖x 0‖ ^ 2 + ‖x 1‖ ^ 2) - (α * ‖x 0‖ ^ 2 + β * ‖x 1‖ ^ 2 + B) = A - B := by
      dsimp only [A, B]; ring
    change α * ‖x 0‖ ^ 2 + β * ‖x 1‖ ^ 2 + B ≤ L * (‖x 0‖ ^ 2 + ‖x 1‖ ^ 2); linarith
  have hle : ‖T‖ ≤ Real.sqrt L := ContinuousLinearMap.opNorm_le_bound T (Real.sqrt_nonneg L) fun x ↦
    (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg L) (norm_nonneg x))).mp
      (by rw [mul_pow, Real.sq_sqrt hL_nn]; exact hT_sq x)
  have hge : Real.sqrt L ≤ ‖T‖ := by
    have hw : ∃ x : EuclideanSpace ℂ (Fin 2), x ≠ 0 ∧ ‖T x‖ ^ 2 = L * ‖x‖ ^ 2 := by
      by_cases hγ : γ = 0
      · have hS_eq : S = |α - β| := by
          rw [show S = Real.sqrt (g ^ 2 - 4 * h) from rfl, hdisc, hγ]; simp [Real.sqrt_sq_eq_abs]
        rcases le_or_gt β α with hβα | hαβ
        · refine ⟨EuclideanSpace.single 0 1, fun h0 ↦ by
              have h := congrArg (fun v : EuclideanSpace ℂ (Fin 2) ↦ v 0) h0; simp at h, ?_⟩
          have hL_eq : L = α := by
            rw [show L = (g + S) / 2 from rfl, hg_eq, hS_eq, abs_of_nonneg (sub_nonneg.mpr hβα)]
            ring
          rw [norm_sq_toEuclideanCLM_mat2_ofReal_apply, EuclideanSpace.norm_sq_eq,
            Fin.sum_univ_two, hL_eq]; simp [α]
        · refine ⟨EuclideanSpace.single 1 1, fun h0 ↦ by
              have h := congrArg (fun v : EuclideanSpace ℂ (Fin 2) ↦ v 1) h0; simp at h, ?_⟩
          have hL_eq : L = β := by
            rw [show L = (g + S) / 2 from rfl, hg_eq, hS_eq, abs_of_neg (sub_neg.mpr hαβ)]
            ring
          rw [norm_sq_toEuclideanCLM_mat2_ofReal_apply, EuclideanSpace.norm_sq_eq,
            Fin.sum_univ_two, hL_eq]; simp [β]
      · let x : EuclideanSpace ℂ (Fin 2) :=
          WithLp.toLp 2 fun i : Fin 2 ↦ if i = 0 then (γ : ℂ) else ((L - α : ℝ) : ℂ)
        refine ⟨x, fun h0 ↦ hγ (Complex.ofReal_eq_zero.mp (congrArg
          (fun v : EuclideanSpace ℂ (Fin 2) ↦ v 0) h0)), ?_⟩
        rw [norm_sq_toEuclideanCLM_mat2_ofReal_apply, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two,
          show x 0 = (γ : ℂ) from rfl, show x 1 = ((L - α : ℝ) : ℂ) from rfl]
        simp only [Complex.norm_real, Real.norm_eq_abs, sq_abs, Complex.star_def,
          Complex.conj_ofReal, ← Complex.ofReal_mul, Complex.ofReal_re]
        change α * γ ^ 2 + β * (L - α) ^ 2 + 2 * γ * (γ * (L - α)) = L * (γ ^ 2 + (L - α) ^ 2)
        have hdiff : L * (γ ^ 2 + (L - α) ^ 2) -
            (α * γ ^ 2 + β * (L - α) ^ 2 + 2 * γ * (γ * (L - α))) =
            (L - α) * ((L - α) * (L - β) - γ ^ 2) := by ring
        rw [hprod, sub_self, mul_zero] at hdiff; linarith
    obtain ⟨x, hx_ne, hx_eq⟩ := hw
    have hx_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx_ne
    have hmul : Real.sqrt L * ‖x‖ ≤ ‖T‖ * ‖x‖ :=
      (sq_le_sq₀ (mul_nonneg (Real.sqrt_nonneg L) hx_pos.le)
        (mul_nonneg (norm_nonneg T) hx_pos.le)).mp
        (by rw [mul_pow, Real.sq_sqrt hL_nn, ← hx_eq]
            exact pow_le_pow_left₀ (norm_nonneg _) (T.le_opNorm x) 2)
    exact le_of_mul_le_mul_right hmul hx_pos
  exact le_antisymm hle hge

private lemma norm_toEuclideanCLM_eq_of_forall_norm_sq {T : EuclideanSpace ℂ (Fin 2) →L[ℂ]
    EuclideanSpace ℂ (Fin 2)} {c : ℝ} (hc : 0 ≤ c)
    (hsq : ∀ x : EuclideanSpace ℂ (Fin 2), ‖T x‖ ^ 2 = c * ‖x‖ ^ 2) :
    ‖T‖ = Real.sqrt c := by
  refine le_antisymm ?_ ?_
  · refine T.opNorm_le_bound (Real.sqrt_nonneg c) fun x ↦ ?_
    exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg c) (norm_nonneg x))).mp
      (by rw [mul_pow, Real.sq_sqrt hc, hsq x])
  · let e₀ : EuclideanSpace ℂ (Fin 2) := EuclideanSpace.single 0 1
    have he₀ : ‖e₀‖ = 1 :=
      (EuclideanSpace.orthonormal_single (𝕜 := ℂ) (ι := Fin 2)).norm_eq_one 0
    exact (sq_le_sq₀ (Real.sqrt_nonneg c) (norm_nonneg T)).mp (by
      rw [Real.sq_sqrt hc]
      calc c = c * ‖e₀‖ ^ 2 := by rw [he₀, one_pow, mul_one]
        _ = ‖T e₀‖ ^ 2 := (hsq e₀).symm
        _ ≤ (‖T‖ * ‖e₀‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (T.le_opNorm e₀) 2
        _ = ‖T‖ ^ 2 := by rw [he₀, mul_one])

private lemma det_eq_zero_of_mem_spectrum_neg_mat2 {M : Matrix (Fin 2) (Fin 2) ℂ} {z : ℂ}
    (hz : z ∈ spectrum ℂ (-Matrix.toEuclideanCLM (𝕜 := ℂ) M)) :
    (z • (1 : Matrix (Fin 2) (Fin 2) ℂ) + M).det = 0 := by
  rw [_root_.spectrum.mem_iff, Algebra.algebraMap_eq_smul_one, sub_neg_eq_add] at hz
  have hM_unit : ¬ IsUnit (z • (1 : Matrix (Fin 2) (Fin 2) ℂ) + M) := fun hunit ↦ hz <| by
    have hmap : Matrix.toEuclideanCLM (𝕜 := ℂ) (z • (1 : Matrix (Fin 2) (Fin 2) ℂ) + M) =
        z • 1 + Matrix.toEuclideanCLM (𝕜 := ℂ) M := by simp only [map_add, map_smul, map_one]
    rw [← hmap]; exact hunit.map (Matrix.toEuclideanCLM (𝕜 := ℂ) (n := Fin 2)).toRingHom
  rwa [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero, not_not] at hM_unit

private lemma thetaMethodOp_zero_mat2 (a b c d : ℂ) (τ : ℝ) :
    thetaMethodOp 0 τ (Matrix.toEuclideanCLM (𝕜 := ℂ) (mat2 a b c d)) =
      Matrix.toEuclideanCLM (𝕜 := ℂ)
        (mat2 (1 - τ * a) (-(τ * b)) (-(τ * c)) (1 - τ * d)) := by
  rw [thetaMethodOp_eq]
  simp only [zero_mul, Complex.ofReal_zero, zero_smul, add_zero, Ring.inverse_one, one_mul,
    sub_zero]
  rw [← map_smul, ← map_one (Matrix.toEuclideanCLM (𝕜 := ℂ) (n := Fin 2)), ← map_sub,
    mat2_one, mat2_smul, mat2_sub]
  congr 1; exact mat2_ext (by ring) (by ring) (by ring) (by ring)

private lemma thetaMethodOp_one_mat2_ofReal {a b c d τ : ℝ}
    (hden : ((1 + a * τ) * (1 + d * τ) - b * c * τ ^ 2) ≠ 0) :
    thetaMethodOp 1 τ
        (Matrix.toEuclideanCLM (𝕜 := ℂ) (mat2 (a : ℂ) (b : ℂ) (c : ℂ) (d : ℂ))) =
      ((((1 + a * τ) * (1 + d * τ) - b * c * τ ^ 2)⁻¹ : ℝ) : ℂ) •
        Matrix.toEuclideanCLM (𝕜 := ℂ)
          (mat2 (1 + d * τ) (-b * τ) (-c * τ) (1 + a * τ)) := by
  rw [thetaMethodOp_eq]
  simp only [one_mul, sub_self, zero_mul, Complex.ofReal_zero, zero_smul, sub_zero, mul_one]
  set den : ℝ := (1 + a * τ) * (1 + d * τ) - b * c * τ ^ 2
  have hden_ne : (den : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hden
  set S : Matrix (Fin 2) (Fin 2) ℂ := mat2 (1 + a * τ) (b * τ) (c * τ) (1 + d * τ)
  set T : Matrix (Fin 2) (Fin 2) ℂ :=
    (den⁻¹ : ℂ) • mat2 (1 + d * τ) (-b * τ) (-c * τ) (1 + a * τ)
  have hS : 1 + (τ : ℂ) • Matrix.toEuclideanCLM (𝕜 := ℂ) (mat2 (a : ℂ) (b : ℂ) (c : ℂ) (d : ℂ)) =
      Matrix.toEuclideanCLM (𝕜 := ℂ) S := by
    rw [← map_smul, ← map_one (Matrix.toEuclideanCLM (𝕜 := ℂ) (n := Fin 2)), ← map_add,
      mat2_one, mat2_smul, mat2_add]
    congr 1; exact mat2_ext (by ring) (by ring) (by ring) (by ring)
  have hST : S * T = 1 := by
    rw [Matrix.mul_smul, mat2_mul, mat2_smul, mat2_one]
    refine mat2_ext ?_ (by ring) (by ring) ?_ <;>
      · field_simp [hden_ne]; dsimp only [den]; push_cast; ring
  have hTS : T * S = 1 := by
    rw [Matrix.smul_mul, mat2_mul, mat2_smul, mat2_one]
    refine mat2_ext ?_ (by ring) (by ring) ?_ <;>
      · field_simp [hden_ne]; dsimp only [den]; push_cast; ring
  let u : (EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2))ˣ :=
    ⟨(Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ)) S,
      (Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ)) T,
      by rw [← map_mul, hST, map_one], by rw [← map_mul, hTS, map_one]⟩
  rw [hS, show (Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ)) S = u from rfl, Ring.inverse_unit]
  change (Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ)) T = _
  rw [map_smul]; congr 1; push_cast; rfl

end MatrixTwoByTwo

/-! ### Example 1 (`m_{HC} = 1`, Section 4) -/

section Example1

/-- Matrix operator $B = \begin{pmatrix} 0 & 1/2 \\ -1/2 & 1 \end{pmatrix}$ of Example 1. -/
def example1B : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2) :=
  Matrix.toEuclideanCLM (𝕜 := ℂ) (mat2 0 (1 / 2) (-1 / 2) 1)

/-- Definitional expansion of `example1B`. -/
theorem example1B_def :
    example1B = Matrix.toEuclideanCLM (𝕜 := ℂ) (mat2 0 (1 / 2) (-1 / 2) 1) := by rw [example1B]

/-- Hermitian part $B_H = \begin{pmatrix} 0 & 0 \\ 0 & 1 \end{pmatrix}$ of Example 1. -/
theorem example1B_hermitianPart :
    example1B.hermitianPart = Matrix.toEuclideanCLM (𝕜 := ℂ) (mat2 0 0 0 1) := by
  rw [example1B_def, toEuclideanCLM_mat2_hermitianPart]
  congr 1; refine mat2_ext ?_ ?_ ?_ ?_ <;> norm_num

/-- Nonnegativity of `example1B.hermitianPart` ($B_H \ge 0$). -/
theorem example1B_hermitianPart_nonneg : 0 ≤ example1B.hermitianPart := by
  rw [ContinuousLinearMap.hermitianPart_nonneg_iff]
  intro x
  rw [example1B_def,
    show mat2 (0 : ℂ) (1 / 2) (-1 / 2) 1 =
      mat2 ((0 : ℝ) : ℂ) ((1 / 2 : ℝ) : ℂ) ((-1 / 2 : ℝ) : ℂ) ((1 : ℝ) : ℂ) by push_cast; rfl,
    re_inner_toEuclideanCLM_mat2_ofReal]
  have hre : (x 0 * star (x 1)).re = (x 1 * star (x 0)).re := by
    simp [Complex.mul_re]; ring
  rw [hre]; linarith [sq_nonneg ‖x 1‖]

/-- `-example1B` is semi-dissipative. -/
theorem example1B_isSemiDissipative_neg : (-example1B).IsSemiDissipative :=
  (ContinuousLinearMap.isSemiDissipative_neg_iff example1B).mpr example1B_hermitianPart_nonneg

/-- First hypocoercivity Gram operator $B_H + B^* B_H B = \begin{pmatrix} 1/4 & -1/2 \\
-1/2 & 2 \end{pmatrix}$ of Example 1. -/
theorem example1B_hcGram_one :
    example1B.hcGram 1 = Matrix.toEuclideanCLM (𝕜 := ℂ) (mat2 (1 / 4) (-1 / 2) (-1 / 2) 2) := by
  rw [ContinuousLinearMap.hcGram_succ, ContinuousLinearMap.hcGram_zero, pow_one, pow_one,
    example1B_hermitianPart, example1B_def, Matrix.adjoint_toEuclideanCLM, mat2_conjTranspose,
    ← ContinuousLinearMap.mul_def, ← ContinuousLinearMap.mul_def, ← map_mul, ← map_mul, ← map_add,
    mat2_mul, mat2_mul, mat2_add]
  congr 1; refine mat2_ext ?_ ?_ ?_ ?_ <;> norm_num

/-- Example 1 has hypocoercivity index $m_{HC} = 1$. -/
theorem example1B_hasHCIndex_one : example1B.HasHCIndex 1 := by
  rw [ContinuousLinearMap.hasHCIndex_iff]
  refine ⟨example1B_hermitianPart_nonneg, ⟨1 / 12, by norm_num, ?_⟩, fun k hk ↦ ?_⟩
  · rw [ContinuousLinearMap.smul_one_le_iff_of_isSelfAdjoint (example1B.isSelfAdjoint_hcGram 1)]
    intro x
    rw [example1B_hcGram_one,
      show mat2 (1 / 4 : ℂ) (-1 / 2) (-1 / 2) 2 =
        mat2 ((1 / 4 : ℝ) : ℂ) ((-1 / 2 : ℝ) : ℂ) ((-1 / 2 : ℝ) : ℂ) ((2 : ℝ) : ℂ) by
          push_cast; rfl,
      re_inner_toEuclideanCLM_mat2_ofReal, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    have hre_sym : (x 0 * star (x 1)).re = (x 1 * star (x 0)).re := by
      simp [Complex.mul_re]; ring
    have hcs : (x 1 * star (x 0)).re ≤ ‖x 0‖ * ‖x 1‖ :=
      (le_abs_self _).trans ((Complex.abs_re_le_norm _).trans_eq (by rw [norm_mul, norm_star,
        mul_comm]))
    have hsq : 0 ≤ (‖x 0‖ - 3 * ‖x 1‖) ^ 2 := sq_nonneg _
    rw [hre_sym]; nlinarith [sq_nonneg ‖x 1‖]
  · have hk0 : k = 0 := Nat.lt_one_iff.mp hk
    subst hk0
    rintro ⟨κ, hκ_pos, hκ⟩
    rw [ContinuousLinearMap.hcGram_zero,
      ContinuousLinearMap.smul_one_le_iff_of_isSelfAdjoint example1B.isSelfAdjoint_hermitianPart]
      at hκ
    let e₀ : EuclideanSpace ℂ (Fin 2) := EuclideanSpace.single 0 1
    have he₀ : ‖e₀‖ = 1 :=
      (EuclideanSpace.orthonormal_single (𝕜 := ℂ) (ι := Fin 2)).norm_eq_one 0
    have hquad := hκ e₀
    rw [example1B_hermitianPart,
      show mat2 (0 : ℂ) 0 0 1 =
        mat2 ((0 : ℝ) : ℂ) ((0 : ℝ) : ℂ) ((0 : ℝ) : ℂ) ((1 : ℝ) : ℂ) by push_cast; rfl,
      re_inner_toEuclideanCLM_mat2_ofReal, he₀] at hquad
    simp [e₀] at hquad; linarith

/-- Example 1 (`example1B`) is hypocoercive. -/
theorem example1B_isHypocoercive : example1B.IsHypocoercive := by
  rw [ContinuousLinearMap.isHypocoercive_iff_spectrum_neg_subset_leftHalfPlane]
  intro z hz
  rw [example1B_def] at hz
  have hdet0 := det_eq_zero_of_mem_spectrum_neg_mat2 hz
  have hM_eq : z • (1 : Matrix (Fin 2) (Fin 2) ℂ) + mat2 0 (1 / 2) (-1 / 2) 1 =
      mat2 z (1 / 2) (-1 / 2) (z + 1) := by
    rw [mat2_one, mat2_smul, mat2_add]
    exact mat2_ext (by ring) (by ring) (by ring) (by ring)
  rw [hM_eq, mat2_det, show z * (z + 1) - 1 / 2 * (-1 / 2) = (z + 1 / 2) ^ 2 by ring,
    sq_eq_zero_iff] at hdet0
  have hre := congrArg Complex.re hdet0
  simp at hre; linarith

/-- Explicit Euler operator $D(\tau) = \begin{pmatrix} 1 & -\tau/2 \\ \tau/2 & 1 - \tau
\end{pmatrix}$ for Example 1. -/
theorem example1_explicit_formula (τ : ℝ) :
    thetaMethodOp 0 τ example1B =
      Matrix.toEuclideanCLM (𝕜 := ℂ) (mat2 1 (-τ / 2) (τ / 2) (1 - τ)) := by
  rw [example1B_def, thetaMethodOp_zero_mat2]
  congr 1; exact mat2_ext (by ring) (by ring) (by ring) (by ring)

/-- Norm of the explicit Euler image of $e_0 = (1, 0)^T$ in Example 1:
$\|D(\tau) e_0\| = \sqrt{1 + \tau^2 / 4}$. -/
theorem example1_explicit_apply_e0_norm (τ : ℝ) :
    ‖thetaMethodOp 0 τ example1B (EuclideanSpace.single 0 1)‖ = Real.sqrt (1 + τ ^ 2 / 4) := by
  rw [example1_explicit_formula]
  have hsq : ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (mat2 1 (-τ / 2) (τ / 2) (1 - τ))
      (EuclideanSpace.single 0 1)‖ ^ 2 = 1 + τ ^ 2 / 4 := by
    rw [show mat2 (1 : ℂ) (-τ / 2) (τ / 2) (1 - τ) =
        mat2 ((1 : ℝ) : ℂ) ((-τ / 2 : ℝ) : ℂ) ((τ / 2 : ℝ) : ℂ) ((1 - τ : ℝ) : ℂ) by
          push_cast; rfl,
      norm_sq_toEuclideanCLM_mat2_ofReal_apply]
    simp; ring
  rw [← Real.sqrt_sq (norm_nonneg _), hsq]

/-- Explicit Euler (`θ = 0`) for `example1B` fails semi-contractivity for every `τ > 0`, verified
directly at $e_0 = (1, 0)^T$. -/
theorem example1_explicit_not_semiContractive :
    ∀ τ : ℝ, 0 < τ → ¬ IsSemiContractive (thetaMethodOp 0 τ example1B) := by
  intro τ hτ hsemi
  rw [isSemiContractive_iff] at hsemi
  let e₀ : EuclideanSpace ℂ (Fin 2) := EuclideanSpace.single 0 1
  have he₀ : ‖e₀‖ = 1 :=
    (EuclideanSpace.orthonormal_single (𝕜 := ℂ) (ι := Fin 2)).norm_eq_one 0
  have hle : ‖thetaMethodOp 0 τ example1B e₀‖ ≤ 1 := by
    calc ‖thetaMethodOp 0 τ example1B e₀‖
        ≤ ‖thetaMethodOp 0 τ example1B‖ * ‖e₀‖ := (thetaMethodOp 0 τ example1B).le_opNorm e₀
      _ ≤ 1 * 1 := mul_le_mul hsemi he₀.le (norm_nonneg _) zero_le_one
      _ = 1 := one_mul 1
  rw [example1_explicit_apply_e0_norm] at hle
  have h1 : 1 + τ ^ 2 / 4 ≤ 1 := Real.sqrt_le_one.mp hle
  have hpos : 0 < τ ^ 2 / 4 := by positivity
  linarith

/-- Explicit-Euler non-semi-contractivity corollary for `example1B` obtained via the general
positive-HC-index obstruction `theorem5_ii_not_semiContractive`. -/
theorem example1_explicit_not_semiContractive_via_theorem5 :
    ∀ τ : ℝ, 0 < τ → ¬ IsSemiContractive (thetaMethodOp 0 τ example1B) :=
  theorem5_ii_not_semiContractive (le_refl 0) (by norm_num) example1B_isHypocoercive
    Nat.zero_lt_one example1B_hasHCIndex_one

/-- Implicit Euler operator
$D(\tau) = (1 + \tau/2)^{-2} \begin{pmatrix} 1+\tau & -\tau/2 \\ \tau/2 & 1 \end{pmatrix}$
for `example1B`. -/
theorem example1_implicit_formula {τ : ℝ} (hτ : 0 < τ) :
    thetaMethodOp 1 τ example1B =
      ((((1 + τ / 2) ^ 2)⁻¹ : ℝ) : ℂ) •
        Matrix.toEuclideanCLM (𝕜 := ℂ) (mat2 (1 + τ) (-τ / 2) (τ / 2) 1) := by
  rw [example1B_def,
    show mat2 (0 : ℂ) (1 / 2) (-1 / 2) 1 =
      mat2 ((0 : ℝ) : ℂ) ((1 / 2 : ℝ) : ℂ) ((-1 / 2 : ℝ) : ℂ) ((1 : ℝ) : ℂ) by push_cast; rfl]
  have hid1 : (1 + 0 * τ) * (1 + 1 * τ) - (1 / 2) * (-1 / 2) * τ ^ 2 = (1 + τ / 2) ^ 2 := by
    ring
  have hden : (1 + 0 * τ) * (1 + 1 * τ) - (1 / 2) * (-1 / 2) * τ ^ 2 ≠ 0 := by
    rw [hid1]; positivity
  rw [thetaMethodOp_one_mat2_ofReal hden, hid1]
  congr 2
  exact mat2_ext (by push_cast; ring) (by push_cast; ring) (by push_cast; ring) (by simp)

/-- Frobenius-norm-squared identity $g = 2((1+\tau/2)^2 + \tau^2/2)$ for the implicit Euler
numerator matrix of `example1B`. -/
theorem example1_implicit_g_eq (τ : ℝ) :
    (1 + τ) ^ 2 + (-τ / 2) ^ 2 + (τ / 2) ^ 2 + 1 ^ 2 =
      2 * ((1 + τ / 2) ^ 2 + τ ^ 2 / 2) := by ring

/-- Determinant-squared identity $h = (1+\tau/2)^4$ for the implicit Euler numerator matrix of
`example1B`. -/
theorem example1_implicit_h_eq (τ : ℝ) :
    ((1 + τ) * 1 - (-τ / 2) * (τ / 2)) ^ 2 = (1 + τ / 2) ^ 4 := by ring

/-- Singular-value discriminant identity $g^2 - 4h = 4\tau^2 + 4\tau^3 + 2\tau^4$ for the
implicit Euler numerator matrix of `example1B`. -/
theorem example1_implicit_discriminant_eq (τ : ℝ) :
    (2 * ((1 + τ / 2) ^ 2 + τ ^ 2 / 2)) ^ 2 - 4 * (1 + τ / 2) ^ 4 =
      4 * τ ^ 2 + 4 * τ ^ 3 + 2 * τ ^ 4 := by ring

/-- Exact spectral norm of the implicit Euler operator for `example1B` when `τ > 0`. -/
theorem example1_implicit_norm {τ : ℝ} (hτ : 0 < τ) :
    ‖thetaMethodOp 1 τ example1B‖ =
      ((1 + τ / 2) ^ 2)⁻¹ *
        Real.sqrt ((2 * ((1 + τ / 2) ^ 2 + τ ^ 2 / 2) +
          Real.sqrt (4 * τ ^ 2 + 4 * τ ^ 3 + 2 * τ ^ 4)) / 2) := by
  rw [example1_implicit_formula hτ, norm_smul, Complex.norm_real,
    Real.norm_of_nonneg (inv_nonneg.mpr (sq_nonneg _)),
    show mat2 (1 + (τ : ℂ)) (-τ / 2) (τ / 2) 1 =
      mat2 ((1 + τ : ℝ) : ℂ) ((-τ / 2 : ℝ) : ℂ) ((τ / 2 : ℝ) : ℂ) ((1 : ℝ) : ℂ) by
        push_cast; rfl,
    norm_toEuclideanCLM_mat2_ofReal, example1_implicit_g_eq, example1_implicit_h_eq,
    example1_implicit_discriminant_eq]

/-- Implicit Euler (`θ = 1`) for `example1B` is contractive with `HasDHCIndex _ 0` for all
`τ > 0`. -/
theorem example1_implicit_contractive :
    ∀ τ : ℝ, 0 < τ →
      IsContractive (thetaMethodOp 1 τ example1B) ∧
        HasDHCIndex (thetaMethodOp 1 τ example1B) 0 := by
  intro τ hτ
  have hcontr : IsContractive (thetaMethodOp 1 τ example1B) := by
    rw [isContractive_iff, example1_implicit_norm hτ]
    set g : ℝ := 2 * ((1 + τ / 2) ^ 2 + τ ^ 2 / 2)
    set d : ℝ := 4 * τ ^ 2 + 4 * τ ^ 3 + 2 * τ ^ 4
    have hden_pos : 0 < (1 + τ / 2) ^ 2 := by positivity
    have hrhs_eq : 2 * (1 + τ / 2) ^ 4 - g = 2 * τ + 3 / 2 * τ ^ 2 + τ ^ 3 + τ ^ 4 / 8 := by
      dsimp only [g]; ring
    have hdisc_lt : d < (2 * (1 + τ / 2) ^ 4 - g) ^ 2 := by
      rw [hrhs_eq]
      exact (by dsimp only [d]; nlinarith [pow_pos hτ 3, pow_pos hτ 4] :
          d < (2 * τ + 3 / 2 * τ ^ 2) ^ 2).trans (by nlinarith [pow_pos hτ 3, pow_pos hτ 4])
    have hnum_lt : (g + Real.sqrt d) / 2 < (1 + τ / 2) ^ 4 := by
      linarith [(Real.sqrt_lt' (by rw [hrhs_eq]; positivity)).mpr hdisc_lt]
    have hrad_lt : Real.sqrt ((g + Real.sqrt d) / 2) < (1 + τ / 2) ^ 2 :=
      (Real.sqrt_lt' hden_pos).mpr
        (by simpa only [show ((1 + τ / 2) ^ 2) ^ 2 = (1 + τ / 2) ^ 4 by ring] using hnum_lt)
    exact ((mul_lt_mul_of_pos_left hrad_lt (inv_pos.mpr hden_pos)).trans_eq
      (inv_mul_cancel₀ hden_pos.ne'))
  exact ⟨hcontr, hcontr.hasDHCIndex_zero⟩

end Example1

/-! ### Example 2 (`m_{HC} = 0`, Section 4) -/

section Example2

/-- Matrix operator $B = \begin{pmatrix} 1 & 1/2 \\ -1/2 & 1 \end{pmatrix}$ of Example 2. -/
def example2B : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2) :=
  Matrix.toEuclideanCLM (𝕜 := ℂ) (mat2 1 (1 / 2) (-1 / 2) 1)

/-- Definitional expansion of `example2B`. -/
theorem example2B_def :
    example2B = Matrix.toEuclideanCLM (𝕜 := ℂ) (mat2 1 (1 / 2) (-1 / 2) 1) := by rw [example2B]

/-- Hermitian part $B_H = I$ of Example 2. -/
theorem example2B_hermitianPart : example2B.hermitianPart = 1 := by
  rw [example2B_def, toEuclideanCLM_mat2_hermitianPart,
    ← map_one (Matrix.toEuclideanCLM (𝕜 := ℂ) (n := Fin 2)), mat2_one]
  congr 1; refine mat2_ext ?_ ?_ ?_ ?_ <;> norm_num

/-- Example 2 has hypocoercivity index $m_{HC} = 0$. -/
theorem example2B_hasHCIndex_zero : example2B.HasHCIndex 0 := by
  rw [ContinuousLinearMap.hasHCIndex_zero_iff, example2B_hermitianPart]
  exact ⟨1, zero_lt_one, by rw [Complex.ofReal_one, one_smul]⟩

/-- Example 2 (`example2B`) is hypocoercive. -/
theorem example2B_isHypocoercive : example2B.IsHypocoercive := by
  rw [ContinuousLinearMap.isHypocoercive_iff_spectrum_neg_subset_leftHalfPlane]
  intro z hz
  rw [example2B_def] at hz
  have hdet0 := det_eq_zero_of_mem_spectrum_neg_mat2 hz
  have hM_eq : z • (1 : Matrix (Fin 2) (Fin 2) ℂ) + mat2 1 (1 / 2) (-1 / 2) 1 =
      mat2 (z + 1) (1 / 2) (-1 / 2) (z + 1) := by
    rw [mat2_one, mat2_smul, mat2_add]
    exact mat2_ext (by ring) (by ring) (by ring) (by ring)
  have hdet_eq : (mat2 (z + 1) (1 / 2) (-1 / 2) (z + 1)).det =
      ((z + 1) - (1 / 2 : ℂ) * Complex.I) * ((z + 1) + (1 / 2 : ℂ) * Complex.I) := by
    rw [mat2_det]; linear_combination (1 / 4 : ℂ) * Complex.I_sq
  rw [hM_eq, hdet_eq, mul_eq_zero] at hdet0
  rcases hdet0 with h1 | h2
  · have hre := congrArg Complex.re (sub_eq_zero.mp h1); simp at hre; linarith
  · have hre := congrArg Complex.re (eq_neg_of_add_eq_zero_left h2); simp at hre; linarith

/-- Explicit Euler operator $D(\tau) = \begin{pmatrix} 1 - \tau & -\tau/2 \\ \tau/2 & 1 - \tau
\end{pmatrix}$ for Example 2. -/
theorem example2_explicit_formula (τ : ℝ) :
    thetaMethodOp 0 τ example2B =
      Matrix.toEuclideanCLM (𝕜 := ℂ) (mat2 (1 - τ) (-τ / 2) (τ / 2) (1 - τ)) := by
  rw [example2B_def, thetaMethodOp_zero_mat2]
  congr 1; exact mat2_ext (by ring) (by ring) (by ring) (by ring)

/-- Exact spectral norm $\|D(\tau)\| = \sqrt{(1 - \tau)^2 + \tau^2 / 4}$ of the explicit Euler
operator for Example 2. -/
theorem example2_explicit_norm (τ : ℝ) :
    ‖thetaMethodOp 0 τ example2B‖ = Real.sqrt ((1 - τ) ^ 2 + τ ^ 2 / 4) := by
  rw [example2_explicit_formula]
  refine norm_toEuclideanCLM_eq_of_forall_norm_sq (by positivity) fun x ↦ ?_
  rw [show mat2 (1 - (τ : ℂ)) (-τ / 2) (τ / 2) (1 - τ) =
      mat2 ((1 - τ : ℝ) : ℂ) ((-τ / 2 : ℝ) : ℂ) ((τ / 2 : ℝ) : ℂ) ((1 - τ : ℝ) : ℂ) by
        push_cast; rfl,
    norm_sq_toEuclideanCLM_mat2_ofReal_apply, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
  ring

/-- Exact step-size threshold for `example2B` under explicit Euler (`θ = 0`): semi-contractive on
`(0, 8/5]` and contractive on `(0, 8/5)` with sharp threshold `τ₀ = 8/5`. -/
theorem example2_explicit_threshold :
    {τ : ℝ | 0 < τ ∧ IsSemiContractive (thetaMethodOp 0 τ example2B)} = Set.Ioc 0 (8 / 5) ∧
      {τ : ℝ | 0 < τ ∧ IsContractive (thetaMethodOp 0 τ example2B)} = Set.Ioo 0 (8 / 5) := by
  constructor
  · ext τ
    simp only [Set.mem_ofPred_eq, isSemiContractive_iff, example2_explicit_norm, Set.mem_Ioc]
    exact ⟨fun ⟨hτ, hle⟩ ↦ ⟨hτ, by have hsq := Real.sqrt_le_one.mp hle; nlinarith⟩,
      fun ⟨hτ, hle⟩ ↦ ⟨hτ, Real.sqrt_le_iff.mpr ⟨zero_le_one, by rw [one_pow]; nlinarith⟩⟩⟩
  · ext τ
    simp only [Set.mem_ofPred_eq, isContractive_iff, example2_explicit_norm, Set.mem_Ioo]
    exact ⟨fun ⟨hτ, hlt⟩ ↦
        ⟨hτ, by have hsq := (Real.sqrt_lt' zero_lt_one).mp hlt; rw [one_pow] at hsq; nlinarith⟩,
      fun ⟨hτ, hlt⟩ ↦ ⟨hτ, (Real.sqrt_lt' zero_lt_one).mpr (by rw [one_pow]; nlinarith)⟩⟩

/-- Implicit Euler operator
$D(\tau) = ((1 + \tau)^2 + \tau^2/4)^{-1} \begin{pmatrix} 1+\tau & -\tau/2 \\ \tau/2 & 1+\tau
\end{pmatrix}$ for `example2B`. -/
theorem example2_implicit_formula {τ : ℝ} (hτ : 0 < τ) :
    thetaMethodOp 1 τ example2B =
      ((((1 + τ) ^ 2 + τ ^ 2 / 4)⁻¹ : ℝ) : ℂ) •
        Matrix.toEuclideanCLM (𝕜 := ℂ) (mat2 (1 + τ) (-τ / 2) (τ / 2) (1 + τ)) := by
  rw [example2B_def,
    show mat2 (1 : ℂ) (1 / 2) (-1 / 2) 1 =
      mat2 ((1 : ℝ) : ℂ) ((1 / 2 : ℝ) : ℂ) ((-1 / 2 : ℝ) : ℂ) ((1 : ℝ) : ℂ) by push_cast; rfl]
  have hid1 : (1 + 1 * τ) * (1 + 1 * τ) - (1 / 2) * (-1 / 2) * τ ^ 2 =
      (1 + τ) ^ 2 + τ ^ 2 / 4 := by ring
  have hden : (1 + 1 * τ) * (1 + 1 * τ) - (1 / 2) * (-1 / 2) * τ ^ 2 ≠ 0 := by
    rw [hid1]; positivity
  rw [thetaMethodOp_one_mat2_ofReal hden, hid1]
  congr 2
  exact mat2_ext (by push_cast; ring) (by push_cast; ring) (by push_cast; ring)
    (by push_cast; ring)

/-- Exact spectral norm $\|D(\tau)\| = ((1 + \tau)^2 + \tau^2 / 4)^{-1/2}$ of the implicit Euler
operator for `example2B` when `τ > 0`. -/
theorem example2_implicit_norm {τ : ℝ} (hτ : 0 < τ) :
    ‖thetaMethodOp 1 τ example2B‖ = (Real.sqrt ((1 + τ) ^ 2 + τ ^ 2 / 4))⁻¹ := by
  rw [example2_implicit_formula hτ, norm_smul, Complex.norm_real,
    Real.norm_of_nonneg (inv_nonneg.mpr (by positivity))]
  have hnorm_mat : ‖Matrix.toEuclideanCLM (𝕜 := ℂ)
      (mat2 (1 + (τ : ℂ)) (-τ / 2) (τ / 2) (1 + τ))‖ =
      Real.sqrt ((1 + τ) ^ 2 + τ ^ 2 / 4) := by
    refine norm_toEuclideanCLM_eq_of_forall_norm_sq (by positivity) fun x ↦ ?_
    rw [show mat2 (1 + (τ : ℂ)) (-τ / 2) (τ / 2) (1 + τ) =
        mat2 ((1 + τ : ℝ) : ℂ) ((-τ / 2 : ℝ) : ℂ) ((τ / 2 : ℝ) : ℂ) ((1 + τ : ℝ) : ℂ) by
          push_cast; rfl,
      norm_sq_toEuclideanCLM_mat2_ofReal_apply, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    ring
  have hden_pos : 0 < (1 + τ) ^ 2 + τ ^ 2 / 4 := by positivity
  set s : ℝ := Real.sqrt ((1 + τ) ^ 2 + τ ^ 2 / 4)
  have hs_ne : s ≠ 0 := (Real.sqrt_pos.mpr hden_pos).ne'
  have hs_sq : s ^ 2 = (1 + τ) ^ 2 + τ ^ 2 / 4 := Real.sq_sqrt hden_pos.le
  rw [hnorm_mat, ← hs_sq]
  change (s ^ 2)⁻¹ * s = s⁻¹
  field_simp [hs_ne]

/-- Implicit Euler (`θ = 1`) for `example2B` is contractive with `HasDHCIndex _ 0` for all
`τ > 0`. -/
theorem example2_implicit_contractive :
    ∀ τ : ℝ, 0 < τ →
      IsContractive (thetaMethodOp 1 τ example2B) ∧
        HasDHCIndex (thetaMethodOp 1 τ example2B) 0 := by
  intro τ hτ
  have hcontr : IsContractive (thetaMethodOp 1 τ example2B) := by
    rw [isContractive_iff, example2_implicit_norm hτ]
    have hgt : 1 < (1 + τ) ^ 2 + τ ^ 2 / 4 := by nlinarith
    exact inv_lt_one_of_one_lt₀
      (Real.sqrt_one.symm.trans_lt (Real.sqrt_lt_sqrt zero_le_one hgt))
  exact ⟨hcontr, hcontr.hasDHCIndex_zero⟩

end Example2

end Papers.arxiv_2605_30197

end

end
