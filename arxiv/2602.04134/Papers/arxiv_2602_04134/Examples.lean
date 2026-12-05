module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shankhadeep Mondal, Ram Narayan Mohapatra,
   Kasun Tharuka Dewage, "Refined upper bounds for the numerical radius via weighted operator
   means", arXiv:2602.04134, https://arxiv.org/abs/2602.04134v2. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2602_04134.Sharpness

/-!
# Finite-Dimensional Numerical Examples Illustrating Sharpness

Formalizes Section 6 of Mondal, Mohapatra, and Dewage (`arXiv:2602.04134v2`) on the two-dimensional
complex Hilbert space `WithLp 2 (ℂ × ℂ)`:
- **Example 6.1** (`example_6_1`): nilpotent `2 × 2` operator `A = [[0, 2], [0, 0]]`, showing that
  equality holds in Theorem 2.1 at `r = 1`, `θ = 1 / 2` despite `A` being non-normal.
- **Example 6.2** (`example_6_2`): positive normal operator `A = [[2, 0], [0, 1]]`, attaining
  equality `w(A) ^ (2 * r) = 2 ^ (2 * r)` in both Theorem 2.1 and Proposition 3.1 for all `r ≥ 1`
  at `θ = 1 / 2`.
- **Example 6.3** (`example_6_3`): invertible non-normal operator `A = [[1, 2], [0, 1]]`,
  illustrating the parameterized family `w(A) ^ 2 ≤ Φ_{A,1}(θ)` on `[0, 1]` and attainment of its
  minimum via Proposition 2.5.
- **Example 6.4** (`example_6_4`): non-normal block operator `T = [[0, A], [A, 0]]` with
  `A = [[1, 1], [0, 1]]`, verifying `w(T) ^ 2 = 9 / 4 < 49 / 20` and strict inequality in
  Theorem 4.1 at `r = 1`, `θ = 1 / 2`.
-/

public section

namespace Papers.arxiv_2602_04134

open scoped InnerProduct InnerProductSpace ComplexConjugate ENNReal NNReal

section FiniteDimExamples

/-- `2 × 2` complex matrix operator `[[a, b], [c, d]]` acting on `WithLp 2 (ℂ × ℂ)`. -/
noncomputable def mat2 (a b c d : ℂ) :
    WithLp 2 (ℂ × ℂ) →L[ℂ] WithLp 2 (ℂ × ℂ) :=
  ContinuousLinearMap.blockOp (a • ContinuousLinearMap.id ℂ ℂ) (b • ContinuousLinearMap.id ℂ ℂ)
    (c • ContinuousLinearMap.id ℂ ℂ) (d • ContinuousLinearMap.id ℂ ℂ)

theorem mat2_def (a b c d : ℂ) :
    mat2 a b c d =
      ContinuousLinearMap.blockOp (a • ContinuousLinearMap.id ℂ ℂ) (b • ContinuousLinearMap.id ℂ ℂ)
        (c • ContinuousLinearMap.id ℂ ℂ) (d • ContinuousLinearMap.id ℂ ℂ) := by
  rw [mat2]

@[simp]
theorem mat2_apply (a b c d : ℂ) (x : WithLp 2 (ℂ × ℂ)) :
    mat2 a b c d x = WithLp.toLp 2 (a * x.fst + b * x.snd, c * x.fst + d * x.snd) := by
  simp [mat2_def]

private lemma mat2_ext {a₁ b₁ c₁ d₁ a₂ b₂ c₂ d₂ : ℂ}
    (ha : a₁ = a₂) (hb : b₁ = b₂) (hc : c₁ = c₂) (hd : d₁ = d₂) :
    mat2 a₁ b₁ c₁ d₁ = mat2 a₂ b₂ c₂ d₂ := by
  subst ha hb hc hd
  rfl

private theorem mat2_add (a₁ b₁ c₁ d₁ a₂ b₂ c₂ d₂ : ℂ) :
    mat2 a₁ b₁ c₁ d₁ + mat2 a₂ b₂ c₂ d₂ = mat2 (a₁ + a₂) (b₁ + b₂) (c₁ + c₂) (d₁ + d₂) := by
  ext x : 1
  simp only [add_apply, mat2_apply]
  apply WithLp.ofLp_injective 2
  ext <;> simp <;> ring

private theorem mat2_smul (z a b c d : ℂ) :
    z • mat2 a b c d = mat2 (z * a) (z * b) (z * c) (z * d) := by
  ext x : 1
  simp only [FunLike.coe_smul, Pi.smul_apply, mat2_apply]
  apply WithLp.ofLp_injective 2
  ext <;> simp <;> ring

private theorem mat2_comp (a₁ b₁ c₁ d₁ a₂ b₂ c₂ d₂ : ℂ) :
    mat2 a₁ b₁ c₁ d₁ ∘L mat2 a₂ b₂ c₂ d₂ =
      mat2 (a₁ * a₂ + b₁ * c₂) (a₁ * b₂ + b₁ * d₂)
        (c₁ * a₂ + d₁ * c₂) (c₁ * b₂ + d₁ * d₂) := by
  ext x : 1
  simp only [ContinuousLinearMap.comp_apply, mat2_apply]
  apply WithLp.ofLp_injective 2
  ext <;> simp <;> ring

private theorem mat2_adjoint (a b c d : ℂ) :
    (mat2 a b c d)† = mat2 (star a) (star c) (star b) (star d) := by
  have h1 : ∀ z : ℂ, (z • ContinuousLinearMap.id ℂ ℂ)† = star z • ContinuousLinearMap.id ℂ ℂ := by
    intro z
    apply ContinuousLinearMap.ext
    intro u
    apply ext_inner_right ℂ
    intro v
    rw [ContinuousLinearMap.adjoint_inner_left]
    simp only [FunLike.coe_smul, ContinuousLinearMap.id_apply, Pi.smul_apply,
      inner_smul_left, inner_smul_right, starRingEnd_apply, star_star]
  simp [mat2_def, h1]

private theorem mat2_eq_zero_iff (a b c d : ℂ) :
    mat2 a b c d = 0 ↔ a = 0 ∧ b = 0 ∧ c = 0 ∧ d = 0 := by
  constructor
  · intro h
    have h1 : a = 0 := by
      simpa using congrArg (fun T : WithLp 2 (ℂ × ℂ) →L[ℂ] WithLp 2 (ℂ × ℂ) ↦
        (T (WithLp.toLp 2 (1, 0))).fst) h
    have h2 : b = 0 := by
      simpa using congrArg (fun T : WithLp 2 (ℂ × ℂ) →L[ℂ] WithLp 2 (ℂ × ℂ) ↦
        (T (WithLp.toLp 2 (0, 1))).fst) h
    have h3 : c = 0 := by
      simpa using congrArg (fun T : WithLp 2 (ℂ × ℂ) →L[ℂ] WithLp 2 (ℂ × ℂ) ↦
        (T (WithLp.toLp 2 (1, 0))).snd) h
    have h4 : d = 0 := by
      simpa using congrArg (fun T : WithLp 2 (ℂ × ℂ) →L[ℂ] WithLp 2 (ℂ × ℂ) ↦
        (T (WithLp.toLp 2 (0, 1))).snd) h
    exact ⟨h1, h2, h3, h4⟩
  · rintro ⟨rfl, rfl, rfl, rfl⟩
    ext x : 1
    simp only [mat2_apply, zero_mul, add_zero, zero_apply]
    rfl

private lemma not_isStarNormal_of_adjoint_comp_ne
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {T : E →L[ℂ] E} (h : T† ∘L T ≠ T ∘L T†) :
    ¬ IsStarNormal T := by
  intro hnorm
  apply h
  rw [← ContinuousLinearMap.mul_def, ← ContinuousLinearMap.mul_def,
    ← ContinuousLinearMap.star_eq_adjoint]
  exact star_comm_self' T

private theorem isPositive_mat2 {a d : ℝ} (ha : 0 ≤ a) (hd : 0 ≤ d) (b : ℂ)
    (hb : ‖b‖ ^ 2 ≤ a * d) :
    (mat2 a b (star b) d).IsPositive := by
  rw [ContinuousLinearMap.isPositive_def, ← ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric]
  refine ⟨?_, fun x ↦ ?_⟩
  · rw [IsSelfAdjoint, ContinuousLinearMap.star_eq_adjoint, mat2_adjoint, star_star,
      Complex.star_def, Complex.conj_ofReal, Complex.conj_ofReal]
  · simp only [ContinuousLinearMap.reApplyInnerSelf_apply, WithLp.prod_inner_apply,
      mat2_apply, RCLike.inner_apply, RCLike.re_to_complex]
    have hcomm_inner :
        (x.fst * star ((a : ℂ) * x.fst + b * x.snd) +
          x.snd * star (star b * x.fst + (d : ℂ) * x.snd)).re =
        (star x.fst * ((a : ℂ) * x.fst + b * x.snd) +
          star x.snd * (star b * x.fst + (d : ℂ) * x.snd)).re := by
      simp only [Complex.add_re, Complex.mul_re, Complex.star_def, Complex.conj_re, Complex.conj_im]
      ring
    have hinner_eq :
        (star x.fst * ((a : ℂ) * x.fst + b * x.snd) +
          star x.snd * (star b * x.fst + (d : ℂ) * x.snd)).re =
        a * ‖x.fst‖ ^ 2 + d * ‖x.snd‖ ^ 2 +
          2 * (x.fst.re * (b.re * x.snd.re - b.im * x.snd.im) +
            x.fst.im * (b.re * x.snd.im + b.im * x.snd.re)) := by
      simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
        Complex.ofReal_re, Complex.ofReal_im, Complex.star_def, Complex.conj_re,
        Complex.conj_im, Complex.sq_norm, Complex.normSq_apply]
      ring
    have hcs : -(‖x.fst‖ * ‖b‖ * ‖x.snd‖) ≤
        x.fst.re * (b.re * x.snd.re - b.im * x.snd.im) +
          x.fst.im * (b.re * x.snd.im + b.im * x.snd.re) := by
      have hre : (star x.fst * b * x.snd).re =
          x.fst.re * (b.re * x.snd.re - b.im * x.snd.im) +
            x.fst.im * (b.re * x.snd.im + b.im * x.snd.re) := by
        simp [Complex.mul_re, Complex.mul_im]
        ring
      rw [← hre]
      have habs : |(star x.fst * b * x.snd).re| ≤ ‖x.fst‖ * ‖b‖ * ‖x.snd‖ := by
        calc |(star x.fst * b * x.snd).re|
            ≤ ‖star x.fst * b * x.snd‖ := Complex.abs_re_le_norm _
          _ = ‖x.fst‖ * ‖b‖ * ‖x.snd‖ := by simp
      exact (abs_le.mp habs).1
    have hquad : 2 * (‖x.fst‖ * ‖b‖ * ‖x.snd‖) ≤ a * ‖x.fst‖ ^ 2 + d * ‖x.snd‖ ^ 2 := by
      have h1 : (‖b‖ * ‖x.snd‖) ^ 2 ≤ (a * d) * ‖x.snd‖ ^ 2 := by
        rw [mul_pow]
        exact mul_le_mul_of_nonneg_right hb (sq_nonneg _)
      have h2 : 2 * (‖x.fst‖ * (‖b‖ * ‖x.snd‖)) ≤ ‖x.fst‖ ^ 2 + (‖b‖ * ‖x.snd‖) ^ 2 := by
        nlinarith [sq_nonneg (‖x.fst‖ - ‖b‖ * ‖x.snd‖)]
      by_cases ha0 : a = 0
      · subst ha0
        have hb0 : ‖b‖ = 0 := by nlinarith [sq_nonneg ‖b‖]
        simp only [hb0, mul_zero, zero_mul, zero_add]
        exact mul_nonneg hd (sq_nonneg _)
      · have ha_pos : 0 < a := lt_of_le_of_ne ha (Ne.symm ha0)
        have h3 : 2 * (a * ‖x.fst‖) * (‖b‖ * ‖x.snd‖) ≤
            (a * ‖x.fst‖) ^ 2 + (‖b‖ * ‖x.snd‖) ^ 2 := by
          nlinarith [sq_nonneg (a * ‖x.fst‖ - ‖b‖ * ‖x.snd‖)]
        nlinarith [sq_nonneg ‖x.fst‖]
    change 0 ≤ (x.fst * star ((a : ℂ) * x.fst + b * x.snd) +
      x.snd * star (star b * x.fst + (d : ℂ) * x.snd)).re
    rw [hcomm_inner, hinner_eq]
    nlinarith

private theorem modulus_mat2_of_isPositive (A P : WithLp 2 (ℂ × ℂ) →L[ℂ] WithLp 2 (ℂ × ℂ))
    (hP : P.IsPositive) (hsq : P ∘L P = A† ∘L A) :
    A.modulus = P :=
  ((ContinuousLinearMap.eq_modulus_iff (T := A) (S := P)).mpr ⟨hP, hsq⟩).symm

private theorem opNorm_diag_mat2 {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    ‖mat2 a 0 0 b‖ = max a b := by
  have heq : mat2 a 0 0 b =
      diagBlockOp ((a : ℂ) • ContinuousLinearMap.id ℂ ℂ)
        ((b : ℂ) • ContinuousLinearMap.id ℂ ℂ) := by
    simp [mat2_def, diagBlockOp_def]
  rw [heq, opNorm_diagBlockOp]
  simp [norm_smul, abs_of_nonneg ha, abs_of_nonneg hb]

private theorem norm_unitDiagVec2 :
    ‖(((Real.sqrt 2)⁻¹ : ℝ) • WithLp.toLp 2 ((1 : ℂ), (1 : ℂ)))‖ = 1 := by
  rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, norm_smul,
    Real.norm_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg 2)), mul_pow,
    WithLp.prod_norm_sq_eq_of_L2]
  have hsq : ((Real.sqrt 2)⁻¹) ^ 2 = (1 / 2 : ℝ) := by
    rw [inv_pow, Real.sq_sqrt (by norm_num)]
    norm_num
  change ((Real.sqrt 2)⁻¹) ^ 2 * (‖(1 : ℂ)‖ ^ 2 + ‖(1 : ℂ)‖ ^ 2) = 1 ^ 2
  rw [hsq]
  norm_num

private theorem opNorm_symm_real_mat2 {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    ‖mat2 a b b a‖ = a + b := by
  refine le_antisymm ?_ ?_
  · refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun x ↦ ?_
    rw [← sq_le_sq₀ (norm_nonneg _) (by positivity), WithLp.prod_norm_sq_eq_of_L2]
    simp only [mat2_apply]
    have hnorm : ‖x‖ ^ 2 = ‖x.fst‖ ^ 2 + ‖x.snd‖ ^ 2 := WithLp.prod_norm_sq_eq_of_L2 x
    have hid : ‖(a : ℂ) * x.fst + (b : ℂ) * x.snd‖ ^ 2 +
        ‖(b : ℂ) * x.fst + (a : ℂ) * x.snd‖ ^ 2 =
        (a ^ 2 + b ^ 2) * (‖x.fst‖ ^ 2 + ‖x.snd‖ ^ 2) +
          4 * a * b * (star x.fst * x.snd).re := by
      simp only [Complex.sq_norm, Complex.normSq_apply, Complex.add_re, Complex.add_im,
        Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.star_def,
        Complex.conj_re, Complex.conj_im]
      ring
    have hre : (star x.fst * x.snd).re ≤ ‖x.fst‖ * ‖x.snd‖ := by
      calc (star x.fst * x.snd).re
          ≤ ‖star x.fst * x.snd‖ := Complex.re_le_norm _
        _ = ‖x.fst‖ * ‖x.snd‖ := by simp
    have hamgm : 2 * (‖x.fst‖ * ‖x.snd‖) ≤ ‖x.fst‖ ^ 2 + ‖x.snd‖ ^ 2 := by
      nlinarith [sq_nonneg (‖x.fst‖ - ‖x.snd‖)]
    change ‖(a : ℂ) * x.fst + (b : ℂ) * x.snd‖ ^ 2 +
        ‖(b : ℂ) * x.fst + (a : ℂ) * x.snd‖ ^ 2 ≤ ((a + b) * ‖x‖) ^ 2
    rw [hid, mul_pow, hnorm]
    nlinarith [mul_nonneg ha hb]
  · let u : WithLp 2 (ℂ × ℂ) := ((Real.sqrt 2)⁻¹ : ℝ) • WithLp.toLp 2 (1, 1)
    have hval : ‖mat2 a b b a u‖ = a + b := by
      rw [← sq_eq_sq₀ (norm_nonneg _) (by positivity), WithLp.prod_norm_sq_eq_of_L2]
      have hterm : ((Real.sqrt 2 : ℂ))⁻¹ * (a : ℂ) + ((Real.sqrt 2 : ℂ))⁻¹ * (b : ℂ) =
          (((Real.sqrt 2)⁻¹ * (a + b) : ℝ) : ℂ) := by
        push_cast
        ring
      have hterm2 : ((Real.sqrt 2 : ℂ))⁻¹ * (b : ℂ) + ((Real.sqrt 2 : ℂ))⁻¹ * (a : ℂ) =
          (((Real.sqrt 2)⁻¹ * (a + b) : ℝ) : ℂ) := by
        push_cast
        ring
      suffices h :
          ‖((Real.sqrt 2 : ℂ))⁻¹ * (a : ℂ) + ((Real.sqrt 2 : ℂ))⁻¹ * (b : ℂ)‖ ^ 2 +
            ‖((Real.sqrt 2 : ℂ))⁻¹ * (b : ℂ) + ((Real.sqrt 2 : ℂ))⁻¹ * (a : ℂ)‖ ^ 2 =
          (a + b) ^ 2 by
        simpa [u, mat2_apply] using h
      rw [hterm, hterm2, Complex.norm_of_nonneg (by positivity), mul_pow, inv_pow,
        Real.sq_sqrt (by norm_num)]
      ring
    calc a + b = ‖mat2 a b b a u‖ := hval.symm
      _ ≤ ‖mat2 a b b a‖ * ‖u‖ := (mat2 a b b a).le_opNorm u
      _ = ‖mat2 a b b a‖ := by rw [norm_unitDiagVec2, mul_one]

private theorem numericalRadius_shift_offDiag_mat2 {c p q : ℝ} (hc : 0 ≤ c) (hp : 0 ≤ p)
    (hq : 0 ≤ q) :
    (mat2 c p q c).numericalRadius = c + (p + q) / 2 := by
  refine le_antisymm ?_ ?_
  · rw [ContinuousLinearMap.numericalRadius_le_iff (by positivity)]
    intro x hx
    have hsum : ‖x.fst‖ ^ 2 + ‖x.snd‖ ^ 2 = 1 := by
      rw [← WithLp.prod_norm_sq_eq_of_L2, hx, one_pow]
    have hinner : ⟪x, mat2 c p q c x⟫_ℂ =
        (c : ℂ) + (p : ℂ) * (star x.fst * x.snd) + (q : ℂ) * (star x.snd * x.fst) := by
      simp only [WithLp.prod_inner_apply, mat2_apply, RCLike.inner_apply]
      have hnorm_sum : x.fst * star x.fst + x.snd * star x.snd = (1 : ℂ) := by
        have h1 : x.fst * star x.fst = ((‖x.fst‖ ^ 2 : ℝ) : ℂ) := by
          rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
        have h2 : x.snd * star x.snd = ((‖x.snd‖ ^ 2 : ℝ) : ℂ) := by
          rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
        rw [h1, h2, ← Complex.ofReal_add, hsum, Complex.ofReal_one]
      calc (c * x.fst + p * x.snd) * star x.fst + (q * x.fst + c * x.snd) * star x.snd
          = (c : ℂ) * (x.fst * star x.fst + x.snd * star x.snd) +
              (p : ℂ) * (star x.fst * x.snd) + (q : ℂ) * (star x.snd * x.fst) := by ring
        _ = (c : ℂ) + (p : ℂ) * (star x.fst * x.snd) + (q : ℂ) * (star x.snd * x.fst) := by
            rw [hnorm_sum, mul_one]
    have hcross : ‖x.fst‖ * ‖x.snd‖ ≤ (1 / 2 : ℝ) := by
      nlinarith [sq_nonneg (‖x.fst‖ - ‖x.snd‖)]
    rw [hinner]
    have htri1 :
        ‖(c : ℂ) + (p : ℂ) * (star x.fst * x.snd)‖ ≤
          ‖(c : ℂ)‖ + ‖(p : ℂ) * (star x.fst * x.snd)‖ :=
      norm_add_le _ _
    calc ‖(c : ℂ) + (p : ℂ) * (star x.fst * x.snd) + (q : ℂ) * (star x.snd * x.fst)‖
        ≤ ‖(c : ℂ) + (p : ℂ) * (star x.fst * x.snd)‖ +
            ‖(q : ℂ) * (star x.snd * x.fst)‖ := norm_add_le _ _
      _ ≤ ‖(c : ℂ)‖ + ‖(p : ℂ) * (star x.fst * x.snd)‖ +
            ‖(q : ℂ) * (star x.snd * x.fst)‖ := by linarith
      _ = c + p * (‖x.fst‖ * ‖x.snd‖) + q * (‖x.snd‖ * ‖x.fst‖) := by
          simp [abs_of_nonneg hc, abs_of_nonneg hp, abs_of_nonneg hq]
      _ = c + (p + q) * (‖x.fst‖ * ‖x.snd‖) := by ring
      _ ≤ c + (p + q) * (1 / 2 : ℝ) := by nlinarith
      _ = c + (p + q) / 2 := by ring
  · let u : WithLp 2 (ℂ × ℂ) := ((Real.sqrt 2)⁻¹ : ℝ) • WithLp.toLp 2 (1, 1)
    have hinner_u : ⟪u, mat2 c p q c u⟫_ℂ = ((c + (p + q) / 2 : ℝ) : ℂ) := by
      have h2 : (Real.sqrt 2)⁻¹ * (Real.sqrt 2)⁻¹ = (1 / 2 : ℝ) := by
        rw [← mul_inv, Real.mul_self_sqrt (by norm_num)]
        norm_num
      have hsq : ((Real.sqrt 2 : ℂ))⁻¹ * ((Real.sqrt 2 : ℂ))⁻¹ = (1 / 2 : ℂ) := by
        norm_cast
        rw [h2]
        norm_num
      suffices h :
          (((Real.sqrt 2 : ℂ))⁻¹ * (c : ℂ) + ((Real.sqrt 2 : ℂ))⁻¹ * (p : ℂ)) *
              ((Real.sqrt 2 : ℂ))⁻¹ +
            (((Real.sqrt 2 : ℂ))⁻¹ * (q : ℂ) + ((Real.sqrt 2 : ℂ))⁻¹ * (c : ℂ)) *
              ((Real.sqrt 2 : ℂ))⁻¹ =
          (c : ℂ) + ((p : ℂ) + (q : ℂ)) / 2 by
        simpa [u, mat2_apply, WithLp.prod_inner_apply] using h
      linear_combination ((c : ℂ) + (p : ℂ) + (q : ℂ) + (c : ℂ)) * hsq
    have hq_u := (mat2 c p q c).norm_inner_apply_self_le_numericalRadius u
    rw [norm_unitDiagVec2, one_pow, mul_one, hinner_u,
      Complex.norm_of_nonneg (by positivity)] at hq_u
    exact hq_u

/-- **Example 6.1**: For the nilpotent `2 × 2` operator `A = [[0, 2], [0, 0]]`,
`|A| = [[0, 0], [0, 2]]`, `|A*| = [[2, 0], [0, 0]]`, `w(A) = 1`, `‖A‖ = 2`, and equality holds in
Theorem 2.1 at `r = 1`, `θ = 1 / 2` despite `A` being non-normal. -/
theorem example_6_1 :
    let A : WithLp 2 (ℂ × ℂ) →L[ℂ] WithLp 2 (ℂ × ℂ) := mat2 0 2 0 0
    A ∘L A = 0 ∧
      ¬ IsStarNormal A ∧
      A.modulus = mat2 0 0 0 2 ∧
      (A†).modulus = mat2 2 0 0 0 ∧
      A.numericalRadius = 1 ∧
      ‖A‖ = 2 ∧
      A.modulus ^ (2 : ℝ) + (A†).modulus ^ (2 : ℝ) = mat2 4 0 0 4 ∧
      ‖A.modulus ^ (2 : ℝ) + (A†).modulus ^ (2 : ℝ)‖ = 4 ∧
      (A.modulus ^ (1 : ℝ)) ∘L ((A†).modulus ^ (1 : ℝ)) = 0 ∧
      ((A.modulus ^ (1 : ℝ)) ∘L ((A†).modulus ^ (1 : ℝ))).numericalRadius = 0 ∧
      weightedBound A 1 (1 / 2) = 1 ∧
      A.numericalRadius ^ (2 * (1 : ℝ)) = weightedBound A 1 (1 / 2) := by
  intro A
  have hnilp : A ∘L A = 0 := by
    rw [mat2_comp]
    simp [mat2_eq_zero_iff]
  have hnot_norm : ¬ IsStarNormal A := by
    refine not_isStarNormal_of_adjoint_comp_ne fun hcomm ↦ ?_
    simp only [A, mat2_adjoint, mat2_comp] at hcomm
    norm_num at hcomm
    have hzero : mat2 0 0 0 4 - mat2 4 0 0 0 = 0 := sub_eq_zero.mpr hcomm
    have hsub : mat2 0 0 0 4 - mat2 4 0 0 0 = mat2 (-4) 0 0 4 := by
      ext x : 1
      simp only [sub_apply, mat2_apply]
      apply WithLp.ofLp_injective 2
      ext <;> simp
    rw [hsub, mat2_eq_zero_iff] at hzero
    norm_num at hzero
  have hmodA : A.modulus = mat2 0 0 0 2 := by
    have hpos : (mat2 0 0 0 2).IsPositive := by
      rw [show mat2 0 0 0 2 = mat2 (0 : ℝ) 0 (star (0 : ℂ)) (2 : ℝ) by apply mat2_ext <;> norm_num]
      exact isPositive_mat2 (by norm_num) (by norm_num) 0 (by norm_num)
    refine modulus_mat2_of_isPositive A (mat2 0 0 0 2) hpos ?_
    rw [mat2_comp]
    simp only [A, mat2_adjoint, mat2_comp]
    apply mat2_ext <;> norm_num
  have hmodA_adj : (A†).modulus = mat2 2 0 0 0 := by
    have hpos : (mat2 2 0 0 0).IsPositive := by
      rw [show mat2 2 0 0 0 = mat2 (2 : ℝ) 0 (star (0 : ℂ)) (0 : ℝ) by apply mat2_ext <;> norm_num]
      exact isPositive_mat2 (by norm_num) (by norm_num) 0 (by norm_num)
    refine modulus_mat2_of_isPositive (A†) (mat2 2 0 0 0) hpos ?_
    rw [mat2_comp]
    simp only [A, mat2_adjoint, mat2_comp]
    apply mat2_ext <;> norm_num
  have hwA : A.numericalRadius = 1 := by
    have h1 := numericalRadius_shift_offDiag_mat2 (c := 0) (p := 2) (q := 0)
      (by norm_num) (by norm_num) (by norm_num)
    simpa [A] using h1
  have hnormA : ‖A‖ = 2 := by
    have hsq : ‖A‖ ^ 2 = 4 := by
      rw [sq, ← CStarRing.norm_star_mul_self, ContinuousLinearMap.star_eq_adjoint,
        ContinuousLinearMap.mul_def]
      have hprod : A† ∘L A = mat2 (0 : ℝ) 0 0 (4 : ℝ) := by
        simp only [A, mat2_adjoint, mat2_comp]
        apply mat2_ext <;> norm_num
      rw [hprod, opNorm_diag_mat2 (by norm_num) (by norm_num)]
      norm_num
    nlinarith [norm_nonneg A]
  have hpow2_A : A.modulus ^ (2 : ℝ) = mat2 0 0 0 4 := by
    rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, CFC.rpow_natCast A.modulus 2 A.modulus_nonneg,
      sq, ContinuousLinearMap.mul_def, hmodA, mat2_comp]
    apply mat2_ext <;> norm_num
  have hpow2_adj : (A†).modulus ^ (2 : ℝ) = mat2 4 0 0 0 := by
    rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num,
      CFC.rpow_natCast (A†).modulus 2 (A†).modulus_nonneg,
      sq, ContinuousLinearMap.mul_def, hmodA_adj, mat2_comp]
    apply mat2_ext <;> norm_num
  have hsum2 : A.modulus ^ (2 : ℝ) + (A†).modulus ^ (2 : ℝ) = mat2 4 0 0 4 := by
    rw [hpow2_A, hpow2_adj, mat2_add]
    apply mat2_ext <;> norm_num
  have hnorm_sum2 : ‖A.modulus ^ (2 : ℝ) + (A†).modulus ^ (2 : ℝ)‖ = 4 := by
    rw [hsum2, show mat2 4 0 0 4 = mat2 (4 : ℝ) 0 0 (4 : ℝ) by apply mat2_ext <;> norm_num,
      opNorm_diag_mat2 (by norm_num) (by norm_num)]
    norm_num
  have hprod1 : (A.modulus ^ (1 : ℝ)) ∘L ((A†).modulus ^ (1 : ℝ)) = 0 := by
    rw [CFC.rpow_one A.modulus A.modulus_nonneg,
      CFC.rpow_one (A†).modulus (A†).modulus_nonneg, hmodA, hmodA_adj, mat2_comp]
    simp [mat2_eq_zero_iff]
  have hw_prod1 : ((A.modulus ^ (1 : ℝ)) ∘L ((A†).modulus ^ (1 : ℝ))).numericalRadius = 0 := by
    rw [hprod1, ContinuousLinearMap.numericalRadius_zero]
  have hwb : weightedBound A 1 (1 / 2) = 1 := by
    rw [weightedBound_half, show 2 * (1 : ℝ) = 2 by norm_num, hnorm_sum2, hw_prod1]
    norm_num
  refine ⟨hnilp, hnot_norm, hmodA, hmodA_adj, hwA, hnormA, hsum2, hnorm_sum2,
    hprod1, hw_prod1, hwb, ?_⟩
  rw [hwA, hwb]
  norm_num

/-- **Example 6.2**: For the positive normal operator `A = [[2, 0], [0, 1]]` and every `r ≥ 1`,
`w(A) = ‖A‖ = 2`, `|A| = |A*| = A`, `|A|^r |A*|^r = A^{2r}`,
`r(A^{2r}) = w(A^{2r}) = ‖A^{2r}‖ = 2^{2r}`, and equality holds at `θ = 1 / 2` in both Theorem 2.1
and Proposition 3.1 with `w(A) ^ (2 * r) = 2 ^ (2 * r)`. -/
theorem example_6_2 :
    let A : WithLp 2 (ℂ × ℂ) →L[ℂ] WithLp 2 (ℂ × ℂ) := mat2 2 0 0 1
    A.IsPositive ∧
      IsStarNormal A ∧
      A.modulus = A ∧
      (A†).modulus = A ∧
      A.numericalRadius = 2 ∧
      ‖A‖ = 2 ∧
      ∀ {r : ℝ}, 1 ≤ r →
        (A.modulus ^ r) ∘L ((A†).modulus ^ r) = A ^ (2 * r) ∧
        (spectralRadius ℂ (A ^ (2 * r))).toReal = (A ^ (2 * r)).numericalRadius ∧
        (A ^ (2 * r)).numericalRadius = ‖A ^ (2 * r)‖ ∧
        ‖A ^ (2 * r)‖ = (2 : ℝ) ^ (2 * r) ∧
        weightedBound A r (1 / 2) = A.numericalRadius ^ (2 * r) ∧
        A.numericalRadius ^ (2 * r) = (2 : ℝ) ^ (2 * r) ∧
        (1 / 4 : ℝ) * ‖A.modulus ^ (2 * r) + (A†).modulus ^ (2 * r)‖ +
          (1 / 2 : ℝ) * (spectralRadius ℂ ((A.modulus ^ r) ∘L ((A†).modulus ^ r))).toReal =
          A.numericalRadius ^ (2 * r) := by
  intro A
  have hposA : A.IsPositive := by
    have h1 : A = mat2 (2 : ℝ) 0 (star (0 : ℂ)) (1 : ℝ) := by
      dsimp only [A]
      apply mat2_ext <;> norm_num
    rw [h1]
    exact isPositive_mat2 (by norm_num) (by norm_num) 0 (by norm_num)
  have hnormA_star : IsStarNormal A := hposA.isSelfAdjoint.isStarNormal
  have hmodA : A.modulus = A := by
    refine modulus_mat2_of_isPositive A A hposA ?_
    rw [hposA.isSelfAdjoint.adjoint_eq]
  have hmodA_adj : (A†).modulus = A := by
    rw [isStarNormal_modulus_adjoint_eq A, hmodA]
  have hnormA : ‖A‖ = 2 := by
    have h1 : A = mat2 (2 : ℝ) 0 0 (1 : ℝ) := by
      dsimp only [A]
      apply mat2_ext <;> norm_num
    rw [h1, opNorm_diag_mat2 (by norm_num) (by norm_num)]
    norm_num
  have hwA : A.numericalRadius = 2 := by
    rw [isStarNormal_numericalRadius_eq_opNorm A, hnormA]
  refine ⟨hposA, hnormA_star, hmodA, hmodA_adj, hwA, hnormA, fun {r} hr ↦ ?_⟩
  have hr_pos : 0 < r := zero_lt_one.trans_le hr
  have h2r_pos : 0 < 2 * r := by linarith
  have hprod : (A.modulus ^ r) ∘L ((A†).modulus ^ r) = A ^ (2 * r) := by
    rw [modulus_rpow_mul_modulus_adjoint_rpow_of_isStarNormal A hr_pos, hmodA]
  have hnorm_pow : ‖A ^ (2 * r)‖ = (2 : ℝ) ^ (2 * r) := by
    rw [← hmodA, opNorm_modulus_rpow A h2r_pos, hnormA]
  have hw_pow : (A ^ (2 * r)).numericalRadius = ‖A ^ (2 * r)‖ := by
    rw [← hmodA, numericalRadius_modulus_rpow A h2r_pos, opNorm_modulus_rpow A h2r_pos]
  have hspec_pow : (spectralRadius ℂ (A ^ (2 * r))).toReal = (A ^ (2 * r)).numericalRadius := by
    rw [← hmodA, toReal_spectralRadius_modulus_rpow A h2r_pos,
      numericalRadius_modulus_rpow A h2r_pos]
  have h1 := weightedBound_half_eq_of_isStarNormal A hr
  have h2 : A.numericalRadius ^ (2 * r) = (2 : ℝ) ^ (2 * r) := by rw [hwA]
  have h3 := (numericalRadius_rpow_eq_spectral_symmetric_of_isStarNormal A hr).symm
  exact ⟨hprod, hspec_pow, hw_pow, hnorm_pow, h1, h2, h3⟩

/-- **Example 6.3**: For the invertible non-normal operator `A = [[1, 2], [0, 1]]` and `r = 1`,
`w(A) = 2`, `w(A) ^ 2 ≤ Φ_{A,1}(θ)` for all `θ ∈ [0, 1]`, and `Φ_{A,1}` attains its minimum on
`[0, 1]` with `w(A) ^ 2 ≤ min_{θ ∈ [0, 1]} Φ_{A,1}(θ) ≤ Φ_{A,1}(1 / 2)`. -/
theorem example_6_3 :
    let A : WithLp 2 (ℂ × ℂ) →L[ℂ] WithLp 2 (ℂ × ℂ) := mat2 1 2 0 1
    IsUnit A ∧
      ¬ IsStarNormal A ∧
      A.numericalRadius = 2 ∧
      (∀ θ ∈ Set.Icc (0 : ℝ) 1, A.numericalRadius ^ (2 * (1 : ℝ)) ≤ weightedBound A 1 θ) ∧
      (∃ θ₀ ∈ Set.Icc (0 : ℝ) 1, IsMinOn (weightedBound A 1) (Set.Icc 0 1) θ₀) ∧
      A.numericalRadius ^ (2 * (1 : ℝ)) ≤ sInf (weightedBound A 1 '' Set.Icc 0 1) ∧
      sInf (weightedBound A 1 '' Set.Icc 0 1) ≤ weightedBound A 1 (1 / 2) := by
  intro A
  have hunit : IsUnit A := by
    refine ⟨⟨A, mat2 1 (-2) 0 1, ?_, ?_⟩, rfl⟩
    · change A ∘L mat2 1 (-2) 0 1 = 1
      dsimp only [A]
      rw [mat2_comp]
      ext x : 1
      simp only [mat2_apply]
      apply WithLp.ofLp_injective 2
      ext <;> simp
    · change mat2 1 (-2) 0 1 ∘L A = 1
      dsimp only [A]
      rw [mat2_comp]
      ext x : 1
      simp only [mat2_apply]
      apply WithLp.ofLp_injective 2
      ext <;> simp
  have hnot_norm : ¬ IsStarNormal A := by
    refine not_isStarNormal_of_adjoint_comp_ne fun hcomm ↦ ?_
    simp only [A, mat2_adjoint, mat2_comp] at hcomm
    norm_num at hcomm
    have hzero : mat2 1 2 2 5 - mat2 5 2 2 1 = 0 := sub_eq_zero.mpr hcomm
    have hsub : mat2 1 2 2 5 - mat2 5 2 2 1 = mat2 (-4) 0 0 4 := by
      ext x : 1
      simp only [sub_apply, mat2_apply]
      apply WithLp.ofLp_injective 2
      ext <;> simp <;> ring
    rw [hsub, mat2_eq_zero_iff] at hzero
    norm_num at hzero
  have hwA : A.numericalRadius = 2 := by
    have h1 := numericalRadius_shift_offDiag_mat2 (c := 1) (p := 2) (q := 0)
      (by norm_num) (by norm_num) (by norm_num)
    have hA_eq : A = mat2 (1 : ℝ) (2 : ℝ) (0 : ℝ) (1 : ℝ) := by
      dsimp only [A]
      apply mat2_ext <;> norm_num
    rw [hA_eq, h1]
    norm_num
  obtain ⟨_, hinf1, hinf2, _⟩ := numericalRadius_rpow_le_inf_weightedBound hunit (le_refl (1 : ℝ))
  exact ⟨hunit, hnot_norm, hwA,
    fun θ hθ ↦ numericalRadius_rpow_le_weightedBound A (le_refl 1) hθ,
    exists_isMinOn_weightedBound hunit 1, hinf1, hinf2⟩

private theorem numericalRange_jordanOne :
    (mat2 1 1 0 1).numericalRange = Metric.closedBall (1 : ℂ) (1 / 2) := by
  ext z
  rw [ContinuousLinearMap.mem_numericalRange_iff, Metric.mem_closedBall, dist_eq_norm]
  constructor
  · rintro ⟨x, hx, rfl⟩
    have hsum : ‖x.fst‖ ^ 2 + ‖x.snd‖ ^ 2 = 1 := by
      rw [← WithLp.prod_norm_sq_eq_of_L2, hx, one_pow]
    have hinner : ⟪x, mat2 1 1 0 1 x⟫_ℂ - 1 = star x.fst * x.snd := by
      simp only [WithLp.prod_inner_apply, mat2_apply, RCLike.inner_apply, one_mul, zero_mul,
        zero_add, ← Complex.star_def]
      have h1 : x.fst * star x.fst = ((‖x.fst‖ ^ 2 : ℝ) : ℂ) := by
        rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
      have h2 : x.snd * star x.snd = ((‖x.snd‖ ^ 2 : ℝ) : ℂ) := by
        rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
      have hnorm_sum : x.fst * star x.fst + x.snd * star x.snd = (1 : ℂ) := by
        rw [h1, h2, ← Complex.ofReal_add, hsum, Complex.ofReal_one]
      change (x.fst + x.snd) * star x.fst + x.snd * star x.snd - 1 = star x.fst * x.snd
      linear_combination hnorm_sum
    rw [hinner, norm_mul, norm_star]
    nlinarith [sq_nonneg (‖x.fst‖ - ‖x.snd‖)]
  · intro hz
    set w : ℂ := z - 1
    have hw : ‖w‖ ≤ 1 / 2 := hz
    have hdisc : 0 ≤ 1 - 4 * ‖w‖ ^ 2 := by nlinarith [norm_nonneg w]
    set s : ℝ := Real.sqrt (1 - 4 * ‖w‖ ^ 2)
    have hs_nn : 0 ≤ s := Real.sqrt_nonneg _
    have hs_sq : s ^ 2 = 1 - 4 * ‖w‖ ^ 2 := Real.sq_sqrt hdisc
    have hs_le : s ≤ 1 := by nlinarith [norm_nonneg w]
    set a : ℝ := Real.sqrt ((1 + s) / 2)
    set b : ℝ := Real.sqrt ((1 - s) / 2)
    have ha_nn : 0 ≤ a := Real.sqrt_nonneg _
    have hb_nn : 0 ≤ b := Real.sqrt_nonneg _
    have ha_sq : a ^ 2 = (1 + s) / 2 := Real.sq_sqrt (by linarith)
    have hb_sq : b ^ 2 = (1 - s) / 2 := Real.sq_sqrt (by linarith)
    have hab : a * b = ‖w‖ := by
      have hsq : (a * b) ^ 2 = ‖w‖ ^ 2 := by
        rw [mul_pow, ha_sq, hb_sq]
        nlinarith [hs_sq]
      nlinarith [mul_nonneg ha_nn hb_nn, norm_nonneg w]
    set u : ℂ := if w = 0 then 1 else w / (‖w‖ : ℂ)
    have hu_norm : ‖u‖ = 1 := by
      by_cases hw0 : w = 0
      · simp [u, hw0]
      · simp [u, hw0]
    have hu_mul : (‖w‖ : ℂ) * u = w := by
      by_cases hw0 : w = 0
      · simp [u, hw0]
      · have hne : ((‖w‖ : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hw0)
        simp [u, hw0, mul_div_cancel₀ _ hne]
    refine ⟨WithLp.toLp 2 ((a : ℂ), (b : ℂ) * u), ?_, ?_⟩
    · rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, WithLp.prod_norm_sq_eq_of_L2]
      change ‖(a : ℂ)‖ ^ 2 + ‖(b : ℂ) * u‖ ^ 2 = 1 ^ 2
      rw [norm_mul, hu_norm, mul_one, Complex.norm_of_nonneg ha_nn, Complex.norm_of_nonneg hb_nn]
      linarith [ha_sq, hb_sq]
    · simp only [WithLp.prod_inner_apply, mat2_apply, RCLike.inner_apply, one_mul, zero_mul,
        zero_add, map_mul, Complex.conj_ofReal]
      have hconj_u : u * (starRingEnd ℂ) u = 1 := by
        rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hu_norm]
        norm_num
      have h1 : ((a : ℂ) + (b : ℂ) * u) * (a : ℂ) +
          (b : ℂ) * u * ((b : ℂ) * (starRingEnd ℂ) u) =
          (((a ^ 2 + b ^ 2 : ℝ) : ℂ)) + ((a * b : ℝ) : ℂ) * u := by
        push_cast
        linear_combination ((b : ℂ) ^ 2) * hconj_u
      change ((a : ℂ) + (b : ℂ) * u) * (a : ℂ) +
          (b : ℂ) * u * ((b : ℂ) * (starRingEnd ℂ) u) = z
      rw [h1, show a ^ 2 + b ^ 2 = 1 by linarith, hab, Complex.ofReal_one, hu_mul]
      simp [w]

/-- **Example 6.4**: For `T = [[0, A], [A, 0]]` with `A = [[1, 1], [0, 1]]`, `T` is non-normal,
`W(A)` is the closed disk centered at `1` with radius `1 / 2`, `w(T) = w(A) = 3 / 2`,
`|A| = (1 / √5) [[2, 1], [1, 3]]`, `|A*| = (1 / √5) [[3, 1], [1, 2]]`,
`‖|A|^2 + |A*|^2‖ = 5`, `w(|A| |A*|) = 12 / 5`, and Theorem 4.1 at `r = 1`, `θ = 1 / 2` yields the
strict inequality `w(T) ^ 2 = 9 / 4 < 49 / 20`. -/
theorem example_6_4 :
    let A : WithLp 2 (ℂ × ℂ) →L[ℂ] WithLp 2 (ℂ × ℂ) := mat2 1 1 0 1
    let T := offDiagBlockOp A A
    ¬ IsStarNormal A ∧
      ¬ IsStarNormal T ∧
      A.numericalRange = Metric.closedBall (1 : ℂ) (1 / 2) ∧
      T.numericalRadius = A.numericalRadius ∧
      A.numericalRadius = 3 / 2 ∧
      T.numericalRadius ^ (2 * (1 : ℝ)) = 9 / 4 ∧
      A.modulus = (((Real.sqrt 5)⁻¹ : ℝ) : ℂ) • mat2 2 1 1 3 ∧
      (A†).modulus = (((Real.sqrt 5)⁻¹ : ℝ) : ℂ) • mat2 3 1 1 2 ∧
      ‖A.modulus ^ (2 : ℝ) + (A†).modulus ^ (2 : ℝ)‖ = 5 ∧
      (A.modulus ^ (1 : ℝ)) ∘L ((A†).modulus ^ (1 : ℝ)) =
        mat2 (7 / 5) (4 / 5) (6 / 5) (7 / 5) ∧
      ((A.modulus ^ (1 : ℝ)) ∘L ((A†).modulus ^ (1 : ℝ))).numericalRadius = 12 / 5 ∧
      (1 / 4 : ℝ) * ‖A.modulus ^ (2 : ℝ) + (A†).modulus ^ (2 : ℝ)‖ +
        (1 / 2 : ℝ) * ((A.modulus ^ (1 : ℝ)) ∘L ((A†).modulus ^ (1 : ℝ))).numericalRadius =
        49 / 20 ∧
      T.numericalRadius ^ (2 * (1 : ℝ)) <
        (1 / 4 : ℝ) * ‖A.modulus ^ (2 : ℝ) + (A†).modulus ^ (2 : ℝ)‖ +
          (1 / 2 : ℝ) * ((A.modulus ^ (1 : ℝ)) ∘L ((A†).modulus ^ (1 : ℝ))).numericalRadius := by
  intro A T
  have hnot_normA : ¬ IsStarNormal A := by
    refine not_isStarNormal_of_adjoint_comp_ne fun hcomm ↦ ?_
    simp only [A, mat2_adjoint, mat2_comp] at hcomm
    norm_num at hcomm
    have hzero : mat2 1 1 1 2 - mat2 2 1 1 1 = 0 := sub_eq_zero.mpr hcomm
    have hsub : mat2 1 1 1 2 - mat2 2 1 1 1 = mat2 (-1) 0 0 1 := by
      ext x : 1
      simp only [sub_apply, mat2_apply]
      apply WithLp.ofLp_injective 2
      ext <;> simp <;> ring
    rw [hsub, mat2_eq_zero_iff] at hzero
    norm_num at hzero
  have hnot_normT : ¬ IsStarNormal T := by
    refine not_isStarNormal_of_adjoint_comp_ne fun hcomm ↦ ?_
    apply hnot_normA
    refine ⟨?_⟩
    rw [ContinuousLinearMap.star_eq_adjoint]
    ext x : 1
    have h2 := congrArg (fun S ↦ (S (WithLp.toLp 2 (0, x))).snd) hcomm
    simpa [T, offDiagBlockOp_def, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.adjoint_blockOp, ContinuousLinearMap.blockOp_apply] using h2
  have hrangeA : A.numericalRange = Metric.closedBall (1 : ℂ) (1 / 2) := numericalRange_jordanOne
  have hwT_eq : T.numericalRadius = A.numericalRadius := numericalRadius_offDiagBlockOp_self A
  have hwA : A.numericalRadius = 3 / 2 := by
    have h1 := numericalRadius_shift_offDiag_mat2 (c := 1) (p := 1) (q := 0)
      (by norm_num) (by norm_num) (by norm_num)
    have hA_eq : A = mat2 (1 : ℝ) (1 : ℝ) (0 : ℝ) (1 : ℝ) := by
      dsimp only [A]
      apply mat2_ext <;> norm_num
    rw [hA_eq, h1]
    norm_num
  have hwT2 : T.numericalRadius ^ (2 * (1 : ℝ)) = 9 / 4 := by
    rw [hwT_eq, hwA]
    norm_num
  have h5inv : (((Real.sqrt 5)⁻¹ : ℝ) : ℂ) * (((Real.sqrt 5)⁻¹ : ℝ) : ℂ) = (1 / 5 : ℂ) := by
    have h2 : (Real.sqrt 5)⁻¹ * (Real.sqrt 5)⁻¹ = (1 / 5 : ℝ) := by
      rw [← mul_inv, Real.mul_self_sqrt (by norm_num)]
      norm_num
    rw [← Complex.ofReal_mul, h2]
    norm_num
  have hs5_nn : 0 ≤ (Real.sqrt 5)⁻¹ := inv_nonneg.mpr (Real.sqrt_nonneg 5)
  have hmodA : A.modulus = (((Real.sqrt 5)⁻¹ : ℝ) : ℂ) • mat2 2 1 1 3 := by
    rw [mat2_smul]
    refine modulus_mat2_of_isPositive A _ ?_ ?_
    · have h1 := isPositive_mat2 (a := (Real.sqrt 5)⁻¹ * 2) (d := (Real.sqrt 5)⁻¹ * 3)
        (by positivity) (by positivity) (((Real.sqrt 5)⁻¹ : ℝ) : ℂ) (by
          rw [Complex.norm_of_nonneg hs5_nn]
          nlinarith [sq_nonneg ((Real.sqrt 5)⁻¹)])
      simpa using h1
    · rw [← mat2_smul, ContinuousLinearMap.smul_comp, ContinuousLinearMap.comp_smul, smul_smul,
        h5inv, mat2_comp, mat2_smul]
      simp only [A, mat2_adjoint, mat2_comp]
      apply mat2_ext <;> norm_num
  have hmodA_adj : (A†).modulus = (((Real.sqrt 5)⁻¹ : ℝ) : ℂ) • mat2 3 1 1 2 := by
    rw [mat2_smul]
    refine modulus_mat2_of_isPositive (A†) _ ?_ ?_
    · have h1 := isPositive_mat2 (a := (Real.sqrt 5)⁻¹ * 3) (d := (Real.sqrt 5)⁻¹ * 2)
        (by positivity) (by positivity) (((Real.sqrt 5)⁻¹ : ℝ) : ℂ) (by
          rw [Complex.norm_of_nonneg hs5_nn]
          nlinarith [sq_nonneg ((Real.sqrt 5)⁻¹)])
      simpa using h1
    · rw [← mat2_smul, ContinuousLinearMap.smul_comp, ContinuousLinearMap.comp_smul, smul_smul,
        h5inv, mat2_comp, mat2_smul]
      simp only [A, mat2_adjoint, mat2_comp]
      apply mat2_ext <;> norm_num
  have hsum2_eq : A.modulus ^ (2 : ℝ) + (A†).modulus ^ (2 : ℝ) = mat2 3 2 2 3 := by
    rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num,
      CFC.rpow_natCast A.modulus 2 A.modulus_nonneg,
      CFC.rpow_natCast (A†).modulus 2 (A†).modulus_nonneg, sq, sq,
      ContinuousLinearMap.mul_def, ContinuousLinearMap.mul_def, hmodA, hmodA_adj,
      ContinuousLinearMap.smul_comp, ContinuousLinearMap.comp_smul, smul_smul,
      ContinuousLinearMap.smul_comp, ContinuousLinearMap.comp_smul, smul_smul, h5inv,
      mat2_comp, mat2_comp, mat2_smul, mat2_smul, mat2_add]
    apply mat2_ext <;> norm_num
  have hnorm_sum2 : ‖A.modulus ^ (2 : ℝ) + (A†).modulus ^ (2 : ℝ)‖ = 5 := by
    rw [hsum2_eq,
      show mat2 3 2 2 3 = mat2 (3 : ℝ) (2 : ℝ) (2 : ℝ) (3 : ℝ) by apply mat2_ext <;> norm_num,
      opNorm_symm_real_mat2 (by norm_num) (by norm_num)]
    norm_num
  have hprod1 : (A.modulus ^ (1 : ℝ)) ∘L ((A†).modulus ^ (1 : ℝ)) =
      mat2 (7 / 5) (4 / 5) (6 / 5) (7 / 5) := by
    rw [CFC.rpow_one A.modulus A.modulus_nonneg,
      CFC.rpow_one (A†).modulus (A†).modulus_nonneg, hmodA, hmodA_adj,
      ContinuousLinearMap.smul_comp, ContinuousLinearMap.comp_smul, smul_smul, h5inv,
      mat2_comp, mat2_smul]
    apply mat2_ext <;> norm_num
  have hw_prod1 : ((A.modulus ^ (1 : ℝ)) ∘L ((A†).modulus ^ (1 : ℝ))).numericalRadius = 12 / 5 := by
    have h1 := numericalRadius_shift_offDiag_mat2 (c := 7 / 5) (p := 4 / 5) (q := 6 / 5)
      (by norm_num) (by norm_num) (by norm_num)
    have hm_eq : mat2 (7 / 5) (4 / 5) (6 / 5) (7 / 5) =
        mat2 (7 / 5 : ℝ) (4 / 5 : ℝ) (6 / 5 : ℝ) (7 / 5 : ℝ) := by
      apply mat2_ext <;> norm_num
    rw [hprod1, hm_eq, h1]
    norm_num
  have hrhs : (1 / 4 : ℝ) * ‖A.modulus ^ (2 : ℝ) + (A†).modulus ^ (2 : ℝ)‖ +
      (1 / 2 : ℝ) * ((A.modulus ^ (1 : ℝ)) ∘L ((A†).modulus ^ (1 : ℝ))).numericalRadius =
      49 / 20 := by
    rw [hnorm_sum2, hw_prod1]
    norm_num
  refine ⟨hnot_normA, hnot_normT, hrangeA, hwT_eq, hwA, hwT2, hmodA, hmodA_adj,
    hnorm_sum2, hprod1, hw_prod1, hrhs, ?_⟩
  rw [hwT2, hrhs]
  norm_num

end FiniteDimExamples

end Papers.arxiv_2602_04134
