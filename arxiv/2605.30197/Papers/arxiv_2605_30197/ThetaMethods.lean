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

public import Papers.arxiv_2605_30197.Defs

/-!
# Contractivity and Hypocontractivity of $\theta$-Methods ($\theta \neq 1/2$)

Formalization of Section 3 (Lemmas 1–3, Theorems 4–5, and Remark 1) of Arnold and Egger,
"Connection of hypocoercivity and hypocontractivity via the $\theta$-methods"
(`arXiv:2605.30197v2`):

1. **Operator contractivity and Möbius rewrites**: Loewner-order characterizations of
   `IsSemiContractive` and `IsContractive` via `1 - A^* A` and via the congruence rewrite for
   `mobiusThetaOp θ τ A`.
2. **Coercivity of `B^* B`**: lower and upper Loewner bounds `μ • 1 ≤ B^* B ≤ λ • 1` for
   hypocoercive operators `B`.
3. **Implicit and explicit $\theta$-methods**: unconditional contractivity and zero dHC-index
   for `1 / 2 < θ` (generalizing `1 / 2 < θ ≤ 1`), maximal semi-contractivity interval `(0, τ₀]`,
   strict contractivity on `(0, τ₀)`, and endpoint norm equality `‖thetaMethodOp θ tau0 B‖ = 1`
   for `0 ≤ θ < 1 / 2` with `B.HasHCIndex 0`, unconditional failure of semi-contractivity when
   `0 ≤ θ < 1 / 2` and `B.HasHCIndex m` with `0 < m`, and Remark 1 showing that no positive
   hypocoercivity index is preserved for `0 ≤ θ` with `θ ≠ 1 / 2`.

## Main declarations

* `Papers.«arxiv-2605.30197».lemma1_semiContractive_iff`,
  `Papers.«arxiv-2605.30197».lemma1_contractive_iff`
* `Papers.«arxiv-2605.30197».lemma2_semiContractive_iff`,
  `Papers.«arxiv-2605.30197».lemma2_semiContractive_iff_of_notMem_spectrum`,
  `Papers.«arxiv-2605.30197».lemma2_contractive_iff`,
  `Papers.«arxiv-2605.30197».lemma2_contractive_iff_of_notMem_spectrum`
* `Papers.«arxiv-2605.30197».lemma3_adjoint_comp_self_coercive`
* `Papers.«arxiv-2605.30197».theorem4_implicit_contractive`
* `Papers.«arxiv-2605.30197».theorem5_i_coercive_step_sizes`,
  `Papers.«arxiv-2605.30197».theorem5_ii_not_semiContractive`
* `Papers.«arxiv-2605.30197».remark1_not_preserved_of_ne_half`
-/

public section

noncomputable section

namespace Papers.arxiv_2605_30197

open scoped InnerProductSpace

section Helpers

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

private lemma isSelfAdjoint_id : IsSelfAdjoint (1 : H →L[ℂ] H) := by
  rw [IsSelfAdjoint, star_one]

private lemma isSelfAdjoint_adjoint_comp_self (A : H →L[ℂ] H) :
    IsSelfAdjoint (A.adjoint ∘L A) := by
  rw [IsSelfAdjoint, ← ContinuousLinearMap.mul_def, star_mul,
    ← ContinuousLinearMap.star_eq_adjoint, star_star, ContinuousLinearMap.mul_def]

private lemma isSelfAdjoint_one_sub_adjoint_comp_self (A : H →L[ℂ] H) :
    IsSelfAdjoint (1 - A.adjoint ∘L A) :=
  isSelfAdjoint_id.sub (isSelfAdjoint_adjoint_comp_self A)

private lemma isSelfAdjoint_ofReal_smul {P : H →L[ℂ] H} (hP : IsSelfAdjoint P) (r : ℝ) :
    IsSelfAdjoint ((r : ℂ) • P) := by
  rw [IsSelfAdjoint, star_smul, Complex.star_def, Complex.conj_ofReal, hP.star_eq]

private lemma isSelfAdjoint_adjoint_comp_comp {T P : H →L[ℂ] H} (hP : IsSelfAdjoint P) :
    IsSelfAdjoint (T.adjoint ∘L P ∘L T) := by
  simp only [IsSelfAdjoint, ← ContinuousLinearMap.mul_def, star_mul,
    ← ContinuousLinearMap.star_eq_adjoint, star_star, hP.star_eq, mul_assoc]

private lemma nonneg_iff_of_isSelfAdjoint {P : H →L[ℂ] H} (hP : IsSelfAdjoint P) :
    0 ≤ P ↔ ∀ x : H, 0 ≤ (⟪P x, x⟫_ℂ).re := by
  have h := ContinuousLinearMap.smul_one_le_iff_of_isSelfAdjoint hP 0
  simpa only [Complex.ofReal_zero, zero_smul, zero_mul] using h

private lemma le_smul_one_iff_of_isSelfAdjoint {P : H →L[ℂ] H} (hP : IsSelfAdjoint P) (lam : ℝ) :
    P ≤ (lam : ℂ) • (1 : H →L[ℂ] H) ↔ ∀ x : H, (⟪P x, x⟫_ℂ).re ≤ lam * ‖x‖ ^ 2 := by
  have hsa : IsSelfAdjoint ((lam : ℂ) • (1 : H →L[ℂ] H) - P) :=
    (isSelfAdjoint_ofReal_smul isSelfAdjoint_id lam).sub hP
  rw [← sub_nonneg, nonneg_iff_of_isSelfAdjoint hsa]
  refine forall_congr' fun x ↦ ?_
  have hx : (⟪x, x⟫_ℂ).re = ‖x‖ ^ 2 := by
    rw [← RCLike.re_to_complex, inner_self_eq_norm_sq (𝕜 := ℂ)]
  rw [sub_apply, smul_apply, one_apply_eq_self, inner_sub_left, inner_smul_left,
    Complex.conj_ofReal, Complex.sub_re, Complex.re_ofReal_mul, hx, sub_nonneg]

private lemma re_inner_adjoint_comp_self (A : H →L[ℂ] H) (x : H) :
    (⟪(A.adjoint ∘L A) x, x⟫_ℂ).re = ‖A x‖ ^ 2 := by
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.adjoint_inner_left,
    ← RCLike.re_to_complex, inner_self_eq_norm_sq (𝕜 := ℂ)]

private lemma re_inner_one_sub_adjoint_comp_self (A : H →L[ℂ] H) (x : H) :
    (⟪(1 - A.adjoint ∘L A) x, x⟫_ℂ).re = ‖x‖ ^ 2 - ‖A x‖ ^ 2 := by
  rw [sub_apply, one_apply_eq_self, inner_sub_left, Complex.sub_re,
    ← RCLike.re_to_complex, inner_self_eq_norm_sq (𝕜 := ℂ), re_inner_adjoint_comp_self]

private lemma re_inner_adjoint_comp_comp (T P : H →L[ℂ] H) (x : H) :
    (⟪(T.adjoint ∘L P ∘L T) x, x⟫_ℂ).re = (⟪P (T x), T x⟫_ℂ).re := by
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.adjoint_inner_left]

private lemma nonneg_adjoint_comp_iff_of_isUnit {T P : H →L[ℂ] H} (hP : IsSelfAdjoint P)
    (hT : IsUnit T) :
    0 ≤ T.adjoint ∘L P ∘L T ↔ 0 ≤ P := by
  obtain ⟨u, rfl⟩ := hT
  let Tinv : H →L[ℂ] H := (u⁻¹ : (H →L[ℂ] H)ˣ)
  have hQ : IsSelfAdjoint ((u : H →L[ℂ] H).adjoint ∘L P ∘L (u : H →L[ℂ] H)) :=
    isSelfAdjoint_adjoint_comp_comp hP
  rw [nonneg_iff_of_isSelfAdjoint hQ, nonneg_iff_of_isSelfAdjoint hP]
  constructor
  · intro h y
    have hy : (u : H →L[ℂ] H) (Tinv y) = y := by
      calc (u : H →L[ℂ] H) (Tinv y)
          = ((u : H →L[ℂ] H) * Tinv) y := rfl
        _ = (1 : H →L[ℂ] H) y := by simp [Tinv]
        _ = y := rfl
    have h0 := h (Tinv y)
    rwa [re_inner_adjoint_comp_comp, hy] at h0
  · intro h x
    rw [re_inner_adjoint_comp_comp]
    exact h ((u : H →L[ℂ] H) x)

private lemma coercive_adjoint_comp_iff_of_isUnit {T P : H →L[ℂ] H} (hP : IsSelfAdjoint P)
    (hT : IsUnit T) :
    (∃ lam : ℝ, 0 < lam ∧ (lam : ℂ) • (1 : H →L[ℂ] H) ≤ T.adjoint ∘L P ∘L T) ↔
      (∃ lam : ℝ, 0 < lam ∧ (lam : ℂ) • (1 : H →L[ℂ] H) ≤ P) := by
  have hQ : IsSelfAdjoint (T.adjoint ∘L P ∘L T) := isSelfAdjoint_adjoint_comp_comp hP
  have dir : ∀ {S M : H →L[ℂ] H} (hM : IsSelfAdjoint M) (hS : IsUnit S),
      (∃ lam : ℝ, 0 < lam ∧ (lam : ℂ) • (1 : H →L[ℂ] H) ≤ M) →
      (∃ lam : ℝ, 0 < lam ∧ (lam : ℂ) • (1 : H →L[ℂ] H) ≤ S.adjoint ∘L M ∘L S) := by
    intro S M hM hS ⟨lam, hlam, hle⟩
    obtain ⟨u, rfl⟩ := hS
    let Sinv : H →L[ℂ] H := (u⁻¹ : (H →L[ℂ] H)ˣ)
    have hden : 0 < ‖Sinv‖ ^ 2 + 1 := by positivity
    refine ⟨lam / (‖Sinv‖ ^ 2 + 1), div_pos hlam hden, ?_⟩
    rw [ContinuousLinearMap.smul_one_le_iff_of_isSelfAdjoint (isSelfAdjoint_adjoint_comp_comp hM)]
    have hM' := (ContinuousLinearMap.smul_one_le_iff_of_isSelfAdjoint hM lam).mp hle
    intro x
    rw [re_inner_adjoint_comp_comp]
    have hx_eq : x = Sinv ((u : H →L[ℂ] H) x) := by
      calc x = (1 : H →L[ℂ] H) x := rfl
        _ = (Sinv * (u : H →L[ℂ] H)) x := by simp [Sinv]
        _ = Sinv ((u : H →L[ℂ] H) x) := rfl
    have hnorm : ‖x‖ ≤ ‖Sinv‖ * ‖(u : H →L[ℂ] H) x‖ := by
      conv_lhs => rw [hx_eq]
      exact Sinv.le_opNorm _
    have hsq : ‖x‖ ^ 2 ≤ (‖Sinv‖ ^ 2 + 1) * ‖(u : H →L[ℂ] H) x‖ ^ 2 := by
      have h1 : ‖x‖ ^ 2 ≤ ‖Sinv‖ ^ 2 * ‖(u : H →L[ℂ] H) x‖ ^ 2 := by
        simpa only [mul_pow] using pow_le_pow_left₀ (norm_nonneg _) hnorm 2
      linarith [sq_nonneg ‖(u : H →L[ℂ] H) x‖]
    calc (lam / (‖Sinv‖ ^ 2 + 1)) * ‖x‖ ^ 2
        ≤ (lam / (‖Sinv‖ ^ 2 + 1)) * ((‖Sinv‖ ^ 2 + 1) * ‖(u : H →L[ℂ] H) x‖ ^ 2) :=
          mul_le_mul_of_nonneg_left hsq (div_pos hlam hden).le
      _ = lam * ‖(u : H →L[ℂ] H) x‖ ^ 2 := by field_simp [hden.ne']
      _ ≤ (⟪M ((u : H →L[ℂ] H) x), (u : H →L[ℂ] H) x⟫_ℂ).re := hM' _
  constructor
  · intro h
    obtain ⟨u, rfl⟩ := hT
    let Tinv : H →L[ℂ] H := (u⁻¹ : (H →L[ℂ] H)ˣ)
    have hP_eq : P = Tinv.adjoint ∘L
        (((u : H →L[ℂ] H).adjoint ∘L P ∘L (u : H →L[ℂ] H))) ∘L Tinv := by
      simp only [← ContinuousLinearMap.mul_def, ← ContinuousLinearMap.star_eq_adjoint]
      have hmul : (u : H →L[ℂ] H) * Tinv = 1 := by simp [Tinv]
      have hstar : star Tinv * star (u : H →L[ℂ] H) = 1 := by
        rw [← star_mul, hmul, star_one]
      calc P = 1 * P * 1 := by rw [one_mul, mul_one]
        _ = (star Tinv * star (u : H →L[ℂ] H)) * P * ((u : H →L[ℂ] H) * Tinv) := by
            rw [hstar, hmul]
        _ = star Tinv * (star (u : H →L[ℂ] H) * P * (u : H →L[ℂ] H)) * Tinv := by
            simp only [mul_assoc]
    rw [hP_eq]
    exact dir hQ u⁻¹.isUnit h
  · exact dir hP hT

end Helpers

/-! ### Contractivity and Möbius rewrites -/

section ContractivityRewrite

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- An operator `A` is semi-contractive if and only if `1 - A^* A` is positive semidefinite. -/
theorem lemma1_semiContractive_iff (A : H →L[ℂ] H) :
    IsSemiContractive A ↔ 0 ≤ 1 - A.adjoint ∘L A := by
  rw [isSemiContractive_iff,
    nonneg_iff_of_isSelfAdjoint (isSelfAdjoint_one_sub_adjoint_comp_self A)]
  simp only [re_inner_one_sub_adjoint_comp_self, sub_nonneg]
  constructor
  · intro h x
    calc ‖A x‖ ^ 2 ≤ (‖A‖ * ‖x‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (A.le_opNorm x) 2
      _ = ‖A‖ ^ 2 * ‖x‖ ^ 2 := by ring
      _ ≤ 1 ^ 2 * ‖x‖ ^ 2 :=
          mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) h 2) (sq_nonneg _)
      _ = ‖x‖ ^ 2 := by ring
  · intro h
    refine ContinuousLinearMap.opNorm_le_bound A zero_le_one fun x ↦ ?_
    rw [one_mul]
    exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (h x)

/-- An operator `A` is contractive if and only if `1 - A^* A` is uniformly coercive. -/
theorem lemma1_contractive_iff (A : H →L[ℂ] H) :
    IsContractive A ↔
      ∃ lam : ℝ, 0 < lam ∧ (lam : ℂ) • (1 : H →L[ℂ] H) ≤ 1 - A.adjoint ∘L A := by
  rw [isContractive_iff]
  simp only [ContinuousLinearMap.smul_one_le_iff_of_isSelfAdjoint
    (isSelfAdjoint_one_sub_adjoint_comp_self A), re_inner_one_sub_adjoint_comp_self]
  constructor
  · intro h
    refine ⟨1 - ‖A‖ ^ 2, sub_pos.mpr (by nlinarith [norm_nonneg A]), fun x ↦ ?_⟩
    have hAx : ‖A x‖ ^ 2 ≤ ‖A‖ ^ 2 * ‖x‖ ^ 2 := by
      simpa only [mul_pow] using pow_le_pow_left₀ (norm_nonneg _) (A.le_opNorm x) 2
    linarith
  · rintro ⟨lam, hlam, h⟩
    set c : ℝ := max (1 - lam) 0
    have hc_nn : 0 ≤ c := le_max_right _ _
    have hc_lt : c < 1 := max_lt (by linarith) zero_lt_one
    have hbound : ‖A‖ ≤ Real.sqrt c := by
      refine ContinuousLinearMap.opNorm_le_bound A (Real.sqrt_nonneg c) fun x ↦ ?_
      have hx : ‖A x‖ ^ 2 ≤ c * ‖x‖ ^ 2 := by
        have hx0 := h x
        have hx1 : ‖A x‖ ^ 2 ≤ (1 - lam) * ‖x‖ ^ 2 := by linarith
        exact hx1.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg _))
      have hsq : ‖A x‖ ^ 2 ≤ (Real.sqrt c * ‖x‖) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt hc_nn]; exact hx
      exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg c) (norm_nonneg x))).mp hsq
    exact hbound.trans_lt ((Real.sqrt_lt' zero_lt_one).mpr (by simpa only [one_pow] using hc_lt))

private lemma isSelfAdjoint_thetaQuad (r s : ℝ) (A : H →L[ℂ] H) :
    IsSelfAdjoint ((r : ℂ) • A.hermitianPart + (s : ℂ) • (A.adjoint ∘L A)) :=
  (isSelfAdjoint_ofReal_smul A.isSelfAdjoint_hermitianPart r).add
    (isSelfAdjoint_ofReal_smul (isSelfAdjoint_adjoint_comp_self A) s)

private lemma thetaQuad_eq_sub (θ τ : ℝ) (A : H →L[ℂ] H) :
    let S : H →L[ℂ] H := 1 - ((θ * τ : ℝ) : ℂ) • A
    let R : H →L[ℂ] H := 1 + (((1 - θ) * τ : ℝ) : ℂ) • A
    S.adjoint ∘L S - R.adjoint ∘L R =
      ((-2 * τ : ℝ) : ℂ) • A.hermitianPart +
        ((τ ^ 2 * (2 * θ - 1) : ℝ) : ℂ) • (A.adjoint ∘L A) := by
  intro S R
  have hSadj : S.adjoint = 1 - ((θ * τ : ℝ) : ℂ) • A.adjoint := by
    simp only [S, ← ContinuousLinearMap.star_eq_adjoint, star_sub, star_one, star_smul,
      Complex.star_def, Complex.conj_ofReal]
  have hRadj : R.adjoint = 1 + (((1 - θ) * τ : ℝ) : ℂ) • A.adjoint := by
    simp only [R, ← ContinuousLinearMap.star_eq_adjoint, star_add, star_one, star_smul,
      Complex.star_def, Complex.conj_ofReal]
  ext x
  simp only [sub_apply, add_apply, ContinuousLinearMap.comp_apply, smul_apply, one_apply_eq_self,
    hSadj, hRadj, S, R, map_sub, map_add, map_smul, ContinuousLinearMap.hermitianPart_apply]
  push_cast
  module

private lemma one_sub_mobiusThetaOp_adjoint_comp_self {θ τ : ℝ} {A : H →L[ℂ] H}
    (hunit : IsUnit (1 - ((θ * τ : ℝ) : ℂ) • A)) :
    ∃ T : H →L[ℂ] H, IsUnit T ∧
      1 - (mobiusThetaOp θ τ A).adjoint ∘L mobiusThetaOp θ τ A =
        T.adjoint ∘L
          (((-2 * τ : ℝ) : ℂ) • A.hermitianPart +
            ((τ ^ 2 * (2 * θ - 1) : ℝ) : ℂ) • (A.adjoint ∘L A)) ∘L T := by
  set S : H →L[ℂ] H := 1 - ((θ * τ : ℝ) : ℂ) • A
  set R : H →L[ℂ] H := 1 + (((1 - θ) * τ : ℝ) : ℂ) • A
  obtain ⟨u, hu⟩ := hunit
  let T : H →L[ℂ] H := (u⁻¹ : (H →L[ℂ] H)ˣ)
  refine ⟨T, u⁻¹.isUnit, ?_⟩
  have hcomm_SR : Commute S R := commute_one_sub_smul θ τ A
  have hST : S * T = 1 := by simp [T, ← hu]
  have hTS : T * S = 1 := by simp [T, ← hu]
  have hcomm_TR : Commute T R := by
    calc T * R = T * R * (S * T) := by rw [hST, mul_one]
      _ = T * (R * S) * T := by simp only [mul_assoc]
      _ = T * (S * R) * T := by rw [hcomm_SR.eq]
      _ = (T * S) * R * T := by simp only [mul_assoc]
      _ = R * T := by rw [hTS, one_mul]
  have hM : mobiusThetaOp θ τ A = R * T := by
    rw [mobiusThetaOp_def]
    change Ring.inverse S * R = R * T
    rw [← hu, Ring.inverse_unit]
    exact hcomm_TR.eq
  have hstar_ST : star T * star S = 1 := by
    rw [← star_mul, hST, star_one]
  have h1 : (1 : H →L[ℂ] H) = T.adjoint ∘L (S.adjoint ∘L S) ∘L T := by
    simp only [← ContinuousLinearMap.mul_def, ← ContinuousLinearMap.star_eq_adjoint]
    calc (1 : H →L[ℂ] H) = 1 * 1 := by rw [one_mul]
      _ = (star T * star S) * (S * T) := by rw [hstar_ST, hST]
      _ = star T * (star S * S) * T := by simp only [mul_assoc]
  have h2 : (mobiusThetaOp θ τ A).adjoint ∘L mobiusThetaOp θ τ A =
      T.adjoint ∘L (R.adjoint ∘L R) ∘L T := by
    rw [hM]
    simp only [← ContinuousLinearMap.mul_def, ← ContinuousLinearMap.star_eq_adjoint, star_mul,
      mul_assoc]
  rw [← thetaQuad_eq_sub θ τ A]
  calc 1 - (mobiusThetaOp θ τ A).adjoint ∘L mobiusThetaOp θ τ A
      = T.adjoint ∘L (S.adjoint ∘L S) ∘L T - T.adjoint ∘L (R.adjoint ∘L R) ∘L T := by
          conv_lhs => rw [h1, h2]
    _ = T.adjoint ∘L (S.adjoint ∘L S - R.adjoint ∘L R) ∘L T := by
          simp only [← ContinuousLinearMap.mul_def, mul_sub, sub_mul, mul_assoc]

/-- Characterization of semi-contractivity of `mobiusThetaOp θ τ A` via the Hermitian part and
`A^* A`, assuming `1 - θ τ A` is invertible. -/
theorem lemma2_semiContractive_iff {θ τ : ℝ} {A : H →L[ℂ] H}
    (hunit : IsUnit (1 - ((θ * τ : ℝ) : ℂ) • A)) :
    IsSemiContractive (mobiusThetaOp θ τ A) ↔
      0 ≤ ((-2 * τ : ℝ) : ℂ) • A.hermitianPart +
        ((τ ^ 2 * (2 * θ - 1) : ℝ) : ℂ) • (A.adjoint ∘L A) := by
  obtain ⟨T, hT, heq⟩ := one_sub_mobiusThetaOp_adjoint_comp_self hunit
  rw [lemma1_semiContractive_iff, heq]
  exact nonneg_adjoint_comp_iff_of_isUnit (isSelfAdjoint_thetaQuad (-2 * τ) (τ ^ 2 * (2 * θ - 1)) A)
    hT

/-- Spectral version of `lemma2_semiContractive_iff` when `θ > 0` and `τ > 0`. -/
theorem lemma2_semiContractive_iff_of_notMem_spectrum {θ τ : ℝ} (hθ : 0 < θ) (hτ : 0 < τ)
    {A : H →L[ℂ] H} (hspec : ((1 / (θ * τ) : ℝ) : ℂ) ∉ spectrum ℂ A) :
    IsSemiContractive (mobiusThetaOp θ τ A) ↔
      0 ≤ ((-2 * τ : ℝ) : ℂ) • A.hermitianPart +
        ((τ ^ 2 * (2 * θ - 1) : ℝ) : ℂ) • (A.adjoint ∘L A) :=
  lemma2_semiContractive_iff ((isUnit_one_sub_theta_smul_iff hθ hτ A).mpr hspec)

/-- Characterization of contractivity of `mobiusThetaOp θ τ A` via uniform coercivity of
`-2 τ A_H + τ^2 (2 θ - 1) A^* A`, assuming `1 - θ τ A` is invertible. -/
theorem lemma2_contractive_iff {θ τ : ℝ} {A : H →L[ℂ] H}
    (hunit : IsUnit (1 - ((θ * τ : ℝ) : ℂ) • A)) :
    IsContractive (mobiusThetaOp θ τ A) ↔
      ∃ lam : ℝ, 0 < lam ∧ (lam : ℂ) • (1 : H →L[ℂ] H) ≤
        ((-2 * τ : ℝ) : ℂ) • A.hermitianPart +
          ((τ ^ 2 * (2 * θ - 1) : ℝ) : ℂ) • (A.adjoint ∘L A) := by
  obtain ⟨T, hT, heq⟩ := one_sub_mobiusThetaOp_adjoint_comp_self hunit
  rw [lemma1_contractive_iff, heq]
  exact coercive_adjoint_comp_iff_of_isUnit
    (isSelfAdjoint_thetaQuad (-2 * τ) (τ ^ 2 * (2 * θ - 1)) A) hT

/-- Spectral version of `lemma2_contractive_iff` when `θ > 0` and `τ > 0`. -/
theorem lemma2_contractive_iff_of_notMem_spectrum {θ τ : ℝ} (hθ : 0 < θ) (hτ : 0 < τ)
    {A : H →L[ℂ] H} (hspec : ((1 / (θ * τ) : ℝ) : ℂ) ∉ spectrum ℂ A) :
    IsContractive (mobiusThetaOp θ τ A) ↔
      ∃ lam : ℝ, 0 < lam ∧ (lam : ℂ) • (1 : H →L[ℂ] H) ≤
        ((-2 * τ : ℝ) : ℂ) • A.hermitianPart +
          ((τ ^ 2 * (2 * θ - 1) : ℝ) : ℂ) • (A.adjoint ∘L A) :=
  lemma2_contractive_iff ((isUnit_one_sub_theta_smul_iff hθ hτ A).mpr hspec)

private lemma thetaMethodOp_quad_eq (θ τ : ℝ) (B : H →L[ℂ] H) :
    ((-2 * τ : ℝ) : ℂ) • (-B).hermitianPart +
        ((τ ^ 2 * (2 * θ - 1) : ℝ) : ℂ) • ((-B).adjoint ∘L (-B)) =
      ((2 * τ : ℝ) : ℂ) • B.hermitianPart +
        ((τ ^ 2 * (2 * θ - 1) : ℝ) : ℂ) • (B.adjoint ∘L B) := by
  rw [ContinuousLinearMap.hermitianPart_neg, smul_neg, ← neg_smul, ← Complex.ofReal_neg,
    neg_mul, neg_neg, map_neg, ContinuousLinearMap.neg_comp, ContinuousLinearMap.comp_neg,
    neg_neg]

private lemma thetaMethodOp_semiContractive_iff {θ τ : ℝ} {B : H →L[ℂ] H}
    (hunit : IsUnit (1 + ((θ * τ : ℝ) : ℂ) • B)) :
    IsSemiContractive (thetaMethodOp θ τ B) ↔
      0 ≤ ((2 * τ : ℝ) : ℂ) • B.hermitianPart +
        ((τ ^ 2 * (2 * θ - 1) : ℝ) : ℂ) • (B.adjoint ∘L B) := by
  have hunit' : IsUnit (1 - ((θ * τ : ℝ) : ℂ) • (-B)) := by
    simpa only [smul_neg, sub_neg_eq_add] using hunit
  rw [thetaMethodOp_def, lemma2_semiContractive_iff hunit', thetaMethodOp_quad_eq]

private lemma thetaMethodOp_contractive_iff {θ τ : ℝ} {B : H →L[ℂ] H}
    (hunit : IsUnit (1 + ((θ * τ : ℝ) : ℂ) • B)) :
    IsContractive (thetaMethodOp θ τ B) ↔
      ∃ lam : ℝ, 0 < lam ∧ (lam : ℂ) • (1 : H →L[ℂ] H) ≤
        ((2 * τ : ℝ) : ℂ) • B.hermitianPart +
          ((τ ^ 2 * (2 * θ - 1) : ℝ) : ℂ) • (B.adjoint ∘L B) := by
  have hunit' : IsUnit (1 - ((θ * τ : ℝ) : ℂ) • (-B)) := by
    simpa only [smul_neg, sub_neg_eq_add] using hunit
  rw [thetaMethodOp_def, lemma2_contractive_iff hunit', thetaMethodOp_quad_eq]

end ContractivityRewrite

/-! ### Coercivity of `B^* B` and implicit/explicit $\theta$-methods -/

section MainTheorems

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- If `B` is hypocoercive, then `B^* B` is both uniformly coercive and bounded above:
there exist `0 < μ ≤ λ` such that `μ • 1 ≤ B^* B ≤ λ • 1`. -/
theorem lemma3_adjoint_comp_self_coercive {B : H →L[ℂ] H} (hB : B.IsHypocoercive) :
    ∃ lam mu : ℝ, 0 < mu ∧ mu ≤ lam ∧
      (mu : ℂ) • (1 : H →L[ℂ] H) ≤ B.adjoint ∘L B ∧
      B.adjoint ∘L B ≤ (lam : ℂ) • (1 : H →L[ℂ] H) := by
  rcases subsingleton_or_nontrivial H with hsub | hnt
  · refine ⟨1, 1, zero_lt_one, le_rfl, ?_, ?_⟩
    · rw [ContinuousLinearMap.smul_one_le_iff_of_isSelfAdjoint (isSelfAdjoint_adjoint_comp_self B)]
      intro x
      rw [Subsingleton.elim x 0]
      simp
    · rw [le_smul_one_iff_of_isSelfAdjoint (isSelfAdjoint_adjoint_comp_self B)]
      intro x
      rw [Subsingleton.elim x 0]
      simp
  · obtain ⟨u, hu⟩ := hB.isUnit
    let Binv : H →L[ℂ] H := (u⁻¹ : (H →L[ℂ] H)ˣ)
    obtain ⟨x₀, hx₀⟩ := exists_ne (0 : H)
    have hx₀_pos : 0 < ‖x₀‖ := norm_pos_iff.mpr hx₀
    have hBinv_pos : 0 < ‖Binv‖ := by
      by_contra hle
      have h0 : ‖Binv‖ = 0 := le_antisymm (not_lt.mp hle) (norm_nonneg _)
      have hxx : x₀ = B (Binv x₀) := by
        calc x₀ = (1 : H →L[ℂ] H) x₀ := rfl
          _ = ((u : H →L[ℂ] H) * Binv) x₀ := by simp [Binv]
          _ = B (Binv x₀) := by rw [hu]; rfl
      have hnorm : ‖x₀‖ ≤ ‖B‖ * (‖Binv‖ * ‖x₀‖) := by
        conv_lhs => rw [hxx]
        exact (B.le_opNorm _).trans (mul_le_mul_of_nonneg_left (Binv.le_opNorm _) (norm_nonneg _))
      rw [h0, zero_mul, mul_zero] at hnorm
      linarith
    let mu : ℝ := ‖Binv‖⁻¹ ^ 2
    let lam : ℝ := ‖B‖ ^ 2
    have hmu_pos : 0 < mu := by positivity
    have hlower : (mu : ℂ) • (1 : H →L[ℂ] H) ≤ B.adjoint ∘L B := by
      rw [ContinuousLinearMap.smul_one_le_iff_of_isSelfAdjoint (isSelfAdjoint_adjoint_comp_self B)]
      intro x
      rw [re_inner_adjoint_comp_self]
      have hx_eq : x = Binv (B x) := by
        calc x = (1 : H →L[ℂ] H) x := rfl
          _ = (Binv * (u : H →L[ℂ] H)) x := by simp [Binv]
          _ = Binv (B x) := by rw [hu]; rfl
      have hnorm : ‖x‖ ≤ ‖Binv‖ * ‖B x‖ := by
        conv_lhs => rw [hx_eq]
        exact Binv.le_opNorm _
      have hlin : ‖Binv‖⁻¹ * ‖x‖ ≤ ‖B x‖ := by
        rw [inv_mul_le_iff₀ hBinv_pos]
        exact hnorm
      simpa only [mu, mul_pow] using
        pow_le_pow_left₀ (mul_nonneg (inv_nonneg.mpr hBinv_pos.le) (norm_nonneg x)) hlin 2
    have hupper : B.adjoint ∘L B ≤ (lam : ℂ) • (1 : H →L[ℂ] H) := by
      rw [le_smul_one_iff_of_isSelfAdjoint (isSelfAdjoint_adjoint_comp_self B)]
      intro x
      rw [re_inner_adjoint_comp_self]
      simpa only [lam, mul_pow] using pow_le_pow_left₀ (norm_nonneg _) (B.le_opNorm x) 2
    have hmu_le : mu ≤ lam := by
      have hle := hlower.trans hupper
      have hle' := (ContinuousLinearMap.smul_one_le_iff_of_isSelfAdjoint
        (isSelfAdjoint_ofReal_smul isSelfAdjoint_id lam) mu).mp hle x₀
      have hx₀_re : (⟪((lam : ℂ) • (1 : H →L[ℂ] H)) x₀, x₀⟫_ℂ).re = lam * ‖x₀‖ ^ 2 := by
        rw [smul_apply, one_apply_eq_self, inner_smul_left, Complex.conj_ofReal,
          Complex.re_ofReal_mul, ← RCLike.re_to_complex, inner_self_eq_norm_sq (𝕜 := ℂ)]
      rw [hx₀_re] at hle'
      exact le_of_mul_le_mul_right hle' (sq_pos_iff.mpr hx₀_pos.ne')
    exact ⟨lam, mu, hmu_pos, hmu_le, hlower, hupper⟩

/-- Implicit $\theta$-methods with `1 / 2 < θ` applied to a hypocoercive operator `B` with
semi-dissipative `-B` are contractive (hence hypocontractive with dHC-index `0`) for every
`τ > 0`. -/
theorem theorem4_implicit_contractive {θ τ : ℝ} (hθ_gt : 1 / 2 < θ) (hτ : 0 < τ)
    {B : H →L[ℂ] H} (hhyp : B.IsHypocoercive) (hdiss : (-B).IsSemiDissipative) :
    IsContractive (thetaMethodOp θ τ B) ∧ IsHypocontractive (thetaMethodOp θ τ B) ∧
      HasDHCIndex (thetaMethodOp θ τ B) 0 := by
  have hB_nn : 0 ≤ B.hermitianPart := (ContinuousLinearMap.isSemiDissipative_neg_iff B).mp hdiss
  have hθ_nn : 0 ≤ θ := by linarith
  have hunit := isUnit_one_add_theta_smul_of_hermitianPart_nonneg hθ_nn hτ hB_nn
  obtain ⟨_, mu, hmu_pos, _, hmu_le, _⟩ := lemma3_adjoint_comp_self_coercive hhyp
  have hc_pos : 0 < τ ^ 2 * (2 * θ - 1) := mul_pos (sq_pos_of_pos hτ) (by linarith)
  have hcontr : IsContractive (thetaMethodOp θ τ B) := by
    rw [thetaMethodOp_contractive_iff hunit]
    refine ⟨τ ^ 2 * (2 * θ - 1) * mu, mul_pos hc_pos hmu_pos, ?_⟩
    rw [ContinuousLinearMap.smul_one_le_iff_of_isSelfAdjoint
      (isSelfAdjoint_thetaQuad (2 * τ) (τ ^ 2 * (2 * θ - 1)) B)]
    have hmu' := (ContinuousLinearMap.smul_one_le_iff_of_isSelfAdjoint
      (isSelfAdjoint_adjoint_comp_self B) mu).mp hmu_le
    have hBh := (nonneg_iff_of_isSelfAdjoint B.isSelfAdjoint_hermitianPart).mp hB_nn
    intro x
    rw [add_apply, smul_apply, smul_apply, inner_add_left, inner_smul_left, inner_smul_left,
      Complex.conj_ofReal, Complex.conj_ofReal, Complex.add_re, Complex.re_ofReal_mul,
      Complex.re_ofReal_mul]
    have hx1 : 0 ≤ 2 * τ * (⟪B.hermitianPart x, x⟫_ℂ).re :=
      mul_nonneg (by positivity) (hBh x)
    have hx2 : τ ^ 2 * (2 * θ - 1) * mu * ‖x‖ ^ 2 ≤
        τ ^ 2 * (2 * θ - 1) * (⟪(B.adjoint ∘L B) x, x⟫_ℂ).re := by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (hmu' x) hc_pos.le
    linarith
  exact ⟨hcontr, hcontr.isHypocontractive, hcontr.hasDHCIndex_zero⟩

private lemma re_inner_thetaQuad_apply {B : H →L[ℂ] H} (r s : ℝ) (x : H) :
    (⟪((r : ℂ) • B.hermitianPart + (s : ℂ) • (B.adjoint ∘L B)) x, x⟫_ℂ).re =
      r * (⟪B.hermitianPart x, x⟫_ℂ).re + s * ‖B x‖ ^ 2 := by
  rw [add_apply, smul_apply, smul_apply, inner_add_left, inner_smul_left, inner_smul_left,
    Complex.conj_ofReal, Complex.conj_ofReal, Complex.add_re, Complex.re_ofReal_mul,
    Complex.re_ofReal_mul, re_inner_adjoint_comp_self]

private lemma norm_thetaMethodOp_eq_one_of_Ioc {θ tau0 lam : ℝ} (hθ_nn : 0 ≤ θ)
    (h12θ : 0 < 1 - 2 * θ) (htau0_pos : 0 < tau0) (hlam_pos : 0 < lam) {B : H →L[ℂ] H}
    (hB_nn : 0 ≤ B.hermitianPart) (hlam' : ∀ x : H, ‖B x‖ ^ 2 ≤ lam * ‖x‖ ^ 2)
    (hT_eq : {τ : ℝ | 0 < τ ∧ IsSemiContractive (thetaMethodOp θ τ B)} = Set.Ioc 0 tau0)
    (hT_iff : ∀ {τ : ℝ}, 0 < τ →
      (τ ∈ {τ : ℝ | 0 < τ ∧ IsSemiContractive (thetaMethodOp θ τ B)} ↔
        ∀ x : H, τ * (1 - 2 * θ) * ‖B x‖ ^ 2 ≤ 2 * (⟪B.hermitianPart x, x⟫_ℂ).re))
    (htau0_mem : tau0 ∈ {τ : ℝ | 0 < τ ∧ IsSemiContractive (thetaMethodOp θ τ B)}) :
    ‖thetaMethodOp θ tau0 B‖ = 1 := by
  refine le_antisymm ((isSemiContractive_iff _).mp htau0_mem.2) ?_
  by_contra hlt
  push Not at hlt
  have hunit0 := isUnit_one_add_theta_smul_of_hermitianPart_nonneg hθ_nn htau0_pos hB_nn
  obtain ⟨c, hc_pos, hc_le⟩ :=
    (thetaMethodOp_contractive_iff hunit0).mp ((isContractive_iff _).mpr hlt)
  have hc' := (ContinuousLinearMap.smul_one_le_iff_of_isSelfAdjoint
    (isSelfAdjoint_thetaQuad (2 * tau0) (tau0 ^ 2 * (2 * θ - 1)) B) c).mp hc_le
  have hden_pos : 0 < tau0 * (1 - 2 * θ) * lam := mul_pos (mul_pos htau0_pos h12θ) hlam_pos
  set ε : ℝ := c / (tau0 * (1 - 2 * θ) * lam)
  have hε_pos : 0 < ε := div_pos hc_pos hden_pos
  have hτ'_pos : 0 < tau0 + ε := add_pos htau0_pos hε_pos
  have hτ'_mem : tau0 + ε ∈ {τ : ℝ | 0 < τ ∧ IsSemiContractive (thetaMethodOp θ τ B)} :=
    (hT_iff hτ'_pos).mpr fun x ↦ by
      have hcx := hc' x
      rw [re_inner_thetaQuad_apply] at hcx
      have hstep : tau0 * ε * (1 - 2 * θ) * ‖B x‖ ^ 2 ≤
          tau0 * ε * (1 - 2 * θ) * (lam * ‖x‖ ^ 2) :=
        mul_le_mul_of_nonneg_left (hlam' x)
          (mul_nonneg (mul_nonneg htau0_pos.le hε_pos.le) h12θ.le)
      have hcancel : tau0 * ε * (1 - 2 * θ) * (lam * ‖x‖ ^ 2) = c * ‖x‖ ^ 2 := by
        calc tau0 * ε * (1 - 2 * θ) * (lam * ‖x‖ ^ 2)
            = (ε * (tau0 * (1 - 2 * θ) * lam)) * ‖x‖ ^ 2 := by ring
          _ = c * ‖x‖ ^ 2 := by rw [div_mul_cancel₀ c hden_pos.ne']
      have hid : tau0 * (2 * (⟪B.hermitianPart x, x⟫_ℂ).re) -
          tau0 * ((tau0 + ε) * (1 - 2 * θ) * ‖B x‖ ^ 2) =
          (2 * tau0 * (⟪B.hermitianPart x, x⟫_ℂ).re + tau0 ^ 2 * (2 * θ - 1) * ‖B x‖ ^ 2) -
            tau0 * ε * (1 - 2 * θ) * ‖B x‖ ^ 2 := by ring
      have hmul : tau0 * ((tau0 + ε) * (1 - 2 * θ) * ‖B x‖ ^ 2) ≤
          tau0 * (2 * (⟪B.hermitianPart x, x⟫_ℂ).re) := by
        linarith only [hcx, hstep, hcancel, hid]
      exact le_of_mul_le_mul_left hmul htau0_pos
  rw [hT_eq] at hτ'_mem
  linarith only [hτ'_mem.2, hε_pos]

/-- Explicit/partially-implicit $\theta$-methods with `0 ≤ θ < 1 / 2` applied to a hypocoercive
operator `B` of HC-index `0` on a nontrivial Hilbert space are semi-contractive precisely for
`τ ∈ (0, τ₀]` for some `τ₀ > 0`, contractive (hence hypocontractive with dHC-index `0`) for
`τ ∈ (0, τ₀)`, and satisfy the endpoint norm equality `‖thetaMethodOp θ τ₀ B‖ = 1`. -/
theorem theorem5_i_coercive_step_sizes [Nontrivial H] {θ : ℝ} (hθ_nn : 0 ≤ θ)
    (hθ_lt : θ < 1 / 2) {B : H →L[ℂ] H} (hhyp : B.IsHypocoercive)
    (hm0 : B.HasHCIndex 0) :
    ∃ tau0 : ℝ, 0 < tau0 ∧
      {τ : ℝ | 0 < τ ∧ IsSemiContractive (thetaMethodOp θ τ B)} = Set.Ioc 0 tau0 ∧
      (∀ τ ∈ Set.Ioo 0 tau0,
        IsContractive (thetaMethodOp θ τ B) ∧ IsHypocontractive (thetaMethodOp θ τ B) ∧
          HasDHCIndex (thetaMethodOp θ τ B) 0) ∧
      ‖thetaMethodOp θ tau0 B‖ = 1 := by
  have hB_nn : 0 ≤ B.hermitianPart := hm0.hermitianPart_nonneg
  have hBh_nn := (nonneg_iff_of_isSelfAdjoint B.isSelfAdjoint_hermitianPart).mp hB_nn
  obtain ⟨kappa, hkappa_pos, hkappa_le⟩ := (ContinuousLinearMap.hasHCIndex_zero_iff B).mp hm0
  have hkappa' := (ContinuousLinearMap.smul_one_le_iff_of_isSelfAdjoint
    B.isSelfAdjoint_hermitianPart kappa).mp hkappa_le
  obtain ⟨lam, mu, hmu_pos, _, hmu_le, hlam_le⟩ := lemma3_adjoint_comp_self_coercive hhyp
  have hmu' : ∀ x : H, mu * ‖x‖ ^ 2 ≤ ‖B x‖ ^ 2 := fun x ↦ by
    have h := (ContinuousLinearMap.smul_one_le_iff_of_isSelfAdjoint
      (isSelfAdjoint_adjoint_comp_self B) mu).mp hmu_le x
    rwa [re_inner_adjoint_comp_self] at h
  have hlam' : ∀ x : H, ‖B x‖ ^ 2 ≤ lam * ‖x‖ ^ 2 := fun x ↦ by
    have h := (le_smul_one_iff_of_isSelfAdjoint
      (isSelfAdjoint_adjoint_comp_self B) lam).mp hlam_le x
    rwa [re_inner_adjoint_comp_self] at h
  have hlam_pos : 0 < lam := by linarith
  have h12θ : 0 < 1 - 2 * θ := by linarith
  let T : Set ℝ := {τ : ℝ | 0 < τ ∧ IsSemiContractive (thetaMethodOp θ τ B)}
  have hT_iff : ∀ {τ : ℝ}, 0 < τ →
      (τ ∈ T ↔ ∀ x : H, τ * (1 - 2 * θ) * ‖B x‖ ^ 2 ≤ 2 * (⟪B.hermitianPart x, x⟫_ℂ).re) := by
    intro τ hτ
    have hunit := isUnit_one_add_theta_smul_of_hermitianPart_nonneg hθ_nn hτ hB_nn
    simp only [T, Set.mem_ofPred_eq, and_iff_right hτ]
    rw [thetaMethodOp_semiContractive_iff hunit,
      nonneg_iff_of_isSelfAdjoint (isSelfAdjoint_thetaQuad (2 * τ) (τ ^ 2 * (2 * θ - 1)) B)]
    refine forall_congr' fun x ↦ ?_
    rw [re_inner_thetaQuad_apply]
    have heq : 2 * τ * (⟪B.hermitianPart x, x⟫_ℂ).re + τ ^ 2 * (2 * θ - 1) * ‖B x‖ ^ 2 =
        τ * (2 * (⟪B.hermitianPart x, x⟫_ℂ).re - τ * (1 - 2 * θ) * ‖B x‖ ^ 2) := by ring
    rw [heq, mul_nonneg_iff_of_pos_left hτ, sub_nonneg]
  let tau1 : ℝ := (2 * kappa) / ((1 - 2 * θ) * lam)
  have htau1_pos : 0 < tau1 := div_pos (by positivity) (mul_pos h12θ hlam_pos)
  have htau1_mem : tau1 ∈ T := (hT_iff htau1_pos).mpr fun x ↦ by
    have h1 : tau1 * (1 - 2 * θ) * ‖B x‖ ^ 2 ≤ tau1 * (1 - 2 * θ) * (lam * ‖x‖ ^ 2) :=
      mul_le_mul_of_nonneg_left (hlam' x) (mul_nonneg htau1_pos.le h12θ.le)
    have h2 : tau1 * (1 - 2 * θ) * (lam * ‖x‖ ^ 2) = 2 * (kappa * ‖x‖ ^ 2) := by
      dsimp only [tau1]; field_simp [h12θ.ne', hlam_pos.ne']
    linarith [hkappa' x]
  have hT_nonempty : T.Nonempty := ⟨tau1, htau1_mem⟩
  obtain ⟨x₀, hx₀⟩ := exists_ne (0 : H)
  have hx₀_pos : 0 < ‖x₀‖ := norm_pos_iff.mpr hx₀
  have hBx₀_pos : 0 < ‖B x₀‖ ^ 2 :=
    lt_of_lt_of_le (mul_pos hmu_pos (sq_pos_iff.mpr hx₀_pos.ne')) (hmu' x₀)
  have hT_bdd : BddAbove T := by
    refine ⟨(2 * (⟪B.hermitianPart x₀, x₀⟫_ℂ).re) / ((1 - 2 * θ) * ‖B x₀‖ ^ 2), fun τ hτ ↦ ?_⟩
    have hτ_le := (hT_iff hτ.1).mp hτ x₀
    rw [le_div_iff₀ (mul_pos h12θ hBx₀_pos)]
    linarith
  let tau0 : ℝ := sSup T
  have htau0_pos : 0 < tau0 := htau1_pos.trans_le (le_csSup hT_bdd htau1_mem)
  have htau0_mem : tau0 ∈ T := (hT_iff htau0_pos).mpr fun x ↦ by
    rcases eq_or_lt_of_le (sq_nonneg ‖B x‖) with h0 | hpos
    · rw [← h0, mul_zero]; exact mul_nonneg zero_le_two (hBh_nn x)
    · have hle : tau0 ≤ (2 * (⟪B.hermitianPart x, x⟫_ℂ).re) / ((1 - 2 * θ) * ‖B x‖ ^ 2) :=
        csSup_le hT_nonempty fun τ hτ ↦
          (le_div_iff₀ (mul_pos h12θ hpos)).mpr (by linarith [(hT_iff hτ.1).mp hτ x])
      have hmul := (le_div_iff₀ (mul_pos h12θ hpos)).mp hle
      linarith
  have hT_eq : T = Set.Ioc 0 tau0 := by
    ext τ
    constructor
    · intro hτ
      exact ⟨hτ.1, le_csSup hT_bdd hτ⟩
    · rintro ⟨hτ_pos, hτ_le⟩
      refine (hT_iff hτ_pos).mpr fun x ↦ ?_
      have h1 : τ * (1 - 2 * θ) * ‖B x‖ ^ 2 ≤ tau0 * (1 - 2 * θ) * ‖B x‖ ^ 2 := by
        have hc : 0 ≤ (1 - 2 * θ) * ‖B x‖ ^ 2 := mul_nonneg h12θ.le (sq_nonneg _)
        simpa only [mul_assoc] using mul_le_mul_of_nonneg_right hτ_le hc
      exact h1.trans ((hT_iff htau0_pos).mp htau0_mem x)
  refine ⟨tau0, htau0_pos, hT_eq, fun τ ⟨hτ_pos, hτ_lt⟩ ↦ ?_,
    norm_thetaMethodOp_eq_one_of_Ioc hθ_nn h12θ htau0_pos hlam_pos hB_nn hlam' hT_eq hT_iff
      htau0_mem⟩
  have hunit := isUnit_one_add_theta_smul_of_hermitianPart_nonneg hθ_nn hτ_pos hB_nn
  have hcontr : IsContractive (thetaMethodOp θ τ B) := by
    rw [thetaMethodOp_contractive_iff hunit]
    refine ⟨τ * (tau0 - τ) * (1 - 2 * θ) * mu,
      mul_pos (mul_pos (mul_pos hτ_pos (sub_pos.mpr hτ_lt)) h12θ) hmu_pos, ?_⟩
    rw [ContinuousLinearMap.smul_one_le_iff_of_isSelfAdjoint
      (isSelfAdjoint_thetaQuad (2 * τ) (τ ^ 2 * (2 * θ - 1)) B)]
    intro x
    rw [re_inner_thetaQuad_apply]
    have htau0_x := (hT_iff htau0_pos).mp htau0_mem x
    have hgap : τ * (tau0 - τ) * (1 - 2 * θ) * (mu * ‖x‖ ^ 2) ≤
        τ * (tau0 - τ) * (1 - 2 * θ) * ‖B x‖ ^ 2 :=
      mul_le_mul_of_nonneg_left (hmu' x)
        (mul_nonneg (mul_nonneg hτ_pos.le (sub_pos.mpr hτ_lt).le) h12θ.le)
    have hnonneg :
        0 ≤ τ * (2 * (⟪B.hermitianPart x, x⟫_ℂ).re - tau0 * (1 - 2 * θ) * ‖B x‖ ^ 2) :=
      mul_nonneg hτ_pos.le (sub_nonneg.mpr htau0_x)
    have hid : 2 * τ * (⟪B.hermitianPart x, x⟫_ℂ).re + τ ^ 2 * (2 * θ - 1) * ‖B x‖ ^ 2 =
        τ * (2 * (⟪B.hermitianPart x, x⟫_ℂ).re - tau0 * (1 - 2 * θ) * ‖B x‖ ^ 2) +
          τ * (tau0 - τ) * (1 - 2 * θ) * ‖B x‖ ^ 2 := by ring
    linarith
  exact ⟨hcontr, hcontr.isHypocontractive, hcontr.hasDHCIndex_zero⟩

/-- Explicit/partially-implicit $\theta$-methods with `0 ≤ θ < 1 / 2` applied to a hypocoercive
operator `B` of positive HC-index are never semi-contractive for any `τ > 0`. -/
theorem theorem5_ii_not_semiContractive {θ : ℝ} (hθ_nn : 0 ≤ θ) (hθ_lt : θ < 1 / 2)
    {B : H →L[ℂ] H} (hhyp : B.IsHypocoercive) {m : ℕ} (hm_pos : 0 < m)
    (hm : B.HasHCIndex m) :
    ∀ τ : ℝ, 0 < τ → ¬ IsSemiContractive (thetaMethodOp θ τ B) := by
  intro τ hτ hsemi
  have hB_nn : 0 ≤ B.hermitianPart := hm.hermitianPart_nonneg
  have hunit := isUnit_one_add_theta_smul_of_hermitianPart_nonneg hθ_nn hτ hB_nn
  rw [thetaMethodOp_semiContractive_iff hunit,
    nonneg_iff_of_isSelfAdjoint (isSelfAdjoint_thetaQuad (2 * τ) (τ ^ 2 * (2 * θ - 1)) B)] at hsemi
  obtain ⟨_, mu, hmu_pos, _, hmu_le, _⟩ := lemma3_adjoint_comp_self_coercive hhyp
  have h12θ : 0 < 1 - 2 * θ := by linarith
  have hnot : ¬ ∃ κ : ℝ, 0 < κ ∧ (κ : ℂ) • (1 : H →L[ℂ] H) ≤ B.hcGram 0 :=
    ((ContinuousLinearMap.hasHCIndex_def B m).mp hm).2.2 0 hm_pos
  have heps : 0 < τ * (1 - 2 * θ) * mu / 2 := by positivity
  obtain ⟨x, hx_norm, hx_lt⟩ :=
    ContinuousLinearMap.exists_unit_norm_re_inner_hcGram_lt hB_nn hnot heps
  rw [Nat.zero_add, Finset.range_one, Finset.sum_singleton, pow_zero, one_apply_eq_self,
    ContinuousLinearMap.norm_sqrt_hermitianPart_sq hB_nn] at hx_lt
  have hquad := hsemi x
  rw [re_inner_thetaQuad_apply] at hquad
  have hmu_x : mu ≤ ‖B x‖ ^ 2 := by
    have h := (ContinuousLinearMap.smul_one_le_iff_of_isSelfAdjoint
      (isSelfAdjoint_adjoint_comp_self B) mu).mp hmu_le x
    rw [re_inner_adjoint_comp_self, hx_norm, one_pow, mul_one] at h
    exact h
  have h1 : τ * (1 - 2 * θ) * mu ≤ τ * (1 - 2 * θ) * ‖B x‖ ^ 2 :=
    mul_le_mul_of_nonneg_left hmu_x (mul_nonneg hτ.le h12θ.le)
  have h2 : 2 * τ * (⟪B.hermitianPart x, x⟫_ℂ).re < τ ^ 2 * (1 - 2 * θ) * mu := by
    have : 2 * (⟪B.hermitianPart x, x⟫_ℂ).re < τ * (1 - 2 * θ) * mu := by linarith
    nlinarith
  have hid : 2 * τ * (⟪B.hermitianPart x, x⟫_ℂ).re + τ ^ 2 * (2 * θ - 1) * ‖B x‖ ^ 2 =
      2 * τ * (⟪B.hermitianPart x, x⟫_ℂ).re - τ * (τ * (1 - 2 * θ) * ‖B x‖ ^ 2) := by ring
  rw [hid] at hquad
  nlinarith

/-- For `0 ≤ θ` with `θ ≠ 1 / 2`, a hypocoercive operator `B` with positive HC-index `m > 0`
never has its HC-index preserved by `thetaMethodOp θ τ B` for any `τ > 0` (for `θ > 1 / 2` the
dHC-index collapses to `0`, and for `0 ≤ θ < 1 / 2` the operator is not even semi-contractive). -/
theorem remark1_not_preserved_of_ne_half {θ τ : ℝ} (hθ_nn : 0 ≤ θ) (hθ_ne : θ ≠ 1 / 2)
    (hτ : 0 < τ) {B : H →L[ℂ] H} (hhyp : B.IsHypocoercive) {m : ℕ} (hm_pos : 0 < m)
    (hm : B.HasHCIndex m) :
    ¬ HasDHCIndex (thetaMethodOp θ τ B) m := by
  intro hdhc
  rcases lt_or_gt_of_ne hθ_ne with hθ_lt | hθ_gt
  · exact theorem5_ii_not_semiContractive hθ_nn hθ_lt hhyp hm_pos hm τ hτ hdhc.isSemiContractive
  · have hdiss : (-B).IsSemiDissipative :=
      (ContinuousLinearMap.isSemiDissipative_neg_iff B).mpr hm.hermitianPart_nonneg
    have hdhc0 : HasDHCIndex (thetaMethodOp θ τ B) 0 :=
      (theorem4_implicit_contractive hθ_gt hτ hhyp hdiss).2.2
    exact hm_pos.ne' (hdhc.unique hdhc0)

end MainTheorems

end Papers.arxiv_2605_30197

end

end
