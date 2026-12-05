module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Peter T. J. Bradshaw, Marcus Gouveia, Jonte
   R. Hance, "How to unitarily map between any two pure states with a single closed-form
   exponential", arXiv:2604.16285 (v1), https://arxiv.org/abs/2604.16285. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2604_16285.Defs
public import Papers.arxiv_2604_16285.ExponentialFormula
public import Papers.arxiv_2604_16285.StateMapping
public import Mathlib.Analysis.InnerProductSpace.PiL2

import Papers.arxiv_2604_16285.Generators

/-!
# Unified Pure-State Mapping Existence and Joint Non-Vacuity

Formalizes the unified pure-state mapping theorems across all three generator regimes
(`H(a, b) ≠ 0`, `H(a, b) = 0 ∧ t(a; b) ≠ 0`, and `t(a; b) = 0`,
`main.tex`, lines 22–26, 45–47, 53–57, 189–227, 238–240,
eqs. (22)–(29)) on an arbitrary complex inner product space without `[CompleteSpace H]`,
together with an unconditional joint non-vacuity witness.

## Main results

- `Papers.«arxiv-2604.16285».exists_expUnitaryEquiv_smul_eq`: any two nonzero pure states `a, b : H`
  are linked up to a nonzero complex scalar of modulus `‖a‖ / ‖b‖` by `expUnitaryEquiv a b s` for
  a single real parameter `s : ℝ`.
- `Papers.«arxiv-2604.16285».exists_expUnitaryEquiv_eq_of_norm_eq`: any two nonzero pure states of
  equal norm satisfy `expUnitaryEquiv a b s a = exp (iφ) • b` for explicit real `s, φ`.
- `Papers.«arxiv-2604.16285».exists_expUnitaryEquiv_phase_free_collinear`: phase-free mapping in
  the collinear regime (`H(a, b) = 0`) when `t(a; b) ≠ 0` or `b = k • a` (`k > 0`).
- `Papers.«arxiv-2604.16285».nonvacuity_unitary_state_mapping`: joint non-vacuity witness across
  all three generator regimes on unit vectors.
-/

public section

namespace Papers.arxiv_2604_16285

open InnerProductSpace

section UnifiedExistence

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

private lemma sqrt_norm_sq_div_unified {E : Type*} [NormedAddCommGroup E] (a b : E) :
    Real.sqrt (‖a‖ ^ 2 / ‖b‖ ^ 2) = ‖a‖ / ‖b‖ := by
  rw [Real.sqrt_div (sq_nonneg _), Real.sqrt_sq (norm_nonneg a), Real.sqrt_sq (norm_nonneg b)]

/-- Unified state-mapping existence for ALL nonzero pure states `a, b : H`: a single real
exponent `s` maps `a` via `expUnitaryEquiv a b s` to `c • b` with `c ≠ 0` and
`‖c‖ = ‖a‖ / ‖b‖` (even when `t(a; b) = 0` or `dim ℂ H = 1`). -/
theorem exists_expUnitaryEquiv_smul_eq {a b : H} (ha : a ≠ 0) (hb : b ≠ 0) :
    ∃ (s : ℝ) (c : ℂ), c ≠ 0 ∧ ‖c‖ = ‖a‖ / ‖b‖ ∧ expUnitaryEquiv a b s a = c • b := by
  have hnapos : 0 < ‖a‖ := norm_pos_iff.mpr ha
  have hnbpos : 0 < ‖b‖ := norm_pos_iff.mpr hb
  by_cases hH : bigInner a b ≠ 0
  · let θ' : ℝ := caseOne_principalAngle a b
    let c : ℂ := ((Real.sqrt (‖a‖ ^ 2 / ‖b‖ ^ 2) : ℝ) : ℂ) *
      Complex.exp (-(Complex.I * (symplecticForm a b : ℂ) * (θ' : ℂ) / (bigMetric a b : ℂ)))
    have hexp_norm : ‖Complex.exp (-(Complex.I * (symplecticForm a b : ℂ) * (θ' : ℂ) /
        (bigMetric a b : ℂ)))‖ = 1 := by
      rw [show -(Complex.I * (symplecticForm a b : ℂ) * (θ' : ℂ) / (bigMetric a b : ℂ)) =
          ((-(symplecticForm a b * θ' / bigMetric a b) : ℝ) : ℂ) * Complex.I by push_cast; ring,
        Complex.norm_exp_ofReal_mul_I]
    refine ⟨θ' / bigMetric a b, c,
      mul_ne_zero (Complex.ofReal_ne_zero.mpr (by positivity)) (Complex.exp_ne_zero _), ?_, ?_⟩
    · rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _),
        sqrt_norm_sq_div_unified a b, hexp_norm, mul_one]
    · rw [expUnitaryEquiv_apply]
      simpa [c, θ', smul_smul] using caseOne_exp_apply_principalAngle hH
  · push Not at hH
    by_cases ht : unitaryGenerator a b ≠ 0
    · refine ⟨caseTwo_principalAngle a b / symplecticForm a b,
        ((Real.sqrt (‖a‖ ^ 2 / ‖b‖ ^ 2) : ℝ) : ℂ),
        Complex.ofReal_ne_zero.mpr (by positivity), ?_, ?_⟩
      · rw [Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _),
          sqrt_norm_sq_div_unified a b]
      · rw [expUnitaryEquiv_apply]; exact caseTwo_exp_apply_principalAngle hH ht
    · push Not at ht
      obtain ⟨k, hk_eq⟩ := (unitaryGenerator_eq_zero_iff_of_ne_zero ha).mp ht
      have hk0 : k ≠ 0 := fun h0 ↦ hb (by simp [hk_eq, h0])
      have hnorm_b : ‖b‖ = |k| * ‖a‖ := by
        rw [hk_eq, norm_smul, Complex.norm_real, Real.norm_eq_abs]
      refine ⟨0, ((k⁻¹ : ℝ) : ℂ), Complex.ofReal_ne_zero.mpr (inv_ne_zero hk0), ?_, ?_⟩
      · rw [Complex.norm_real, Real.norm_eq_abs, abs_inv, hnorm_b]
        field_simp [abs_ne_zero.mpr hk0, hnapos.ne']
      · rw [expUnitaryEquiv_apply, zero_smul, NormedSpace.exp_zero, one_apply_eq_self, hk_eq,
          smul_smul, ← Complex.ofReal_mul, inv_mul_cancel₀ hk0, Complex.ofReal_one, one_smul]

/-- Equal-norm unitary mapping (`‖a‖ = ‖b‖ ≠ 0`): there exist `s, φ : ℝ` such that
`expUnitaryEquiv a b s a = exp (iφ) • b`. -/
theorem exists_expUnitaryEquiv_eq_of_norm_eq {a b : H} (ha : a ≠ 0) (hnorm : ‖a‖ = ‖b‖) :
    ∃ (s φ : ℝ), expUnitaryEquiv a b s a = Complex.exp (Complex.I * (φ : ℂ)) • b := by
  have hb : b ≠ 0 := fun h0 ↦ ha (by rw [← norm_eq_zero, hnorm, h0, norm_zero])
  have hsqrt : Real.sqrt (‖a‖ ^ 2 / ‖b‖ ^ 2) = 1 := by
    rw [hnorm, div_self (pow_ne_zero 2 (norm_ne_zero_iff.mpr hb)), Real.sqrt_one]
  by_cases hH : bigInner a b ≠ 0
  · let θ' : ℝ := caseOne_principalAngle a b
    refine ⟨θ' / bigMetric a b, -(symplecticForm a b * θ' / bigMetric a b), ?_⟩
    have hexp := caseOne_exp_apply_principalAngle hH
    rw [hsqrt, Complex.ofReal_one, one_smul] at hexp
    rw [expUnitaryEquiv_apply, hexp]; congr 2; push_cast; ring
  · push Not at hH
    by_cases ht : unitaryGenerator a b ≠ 0
    · refine ⟨caseTwo_principalAngle a b / symplecticForm a b, 0, ?_⟩
      have hexp := caseTwo_exp_apply_principalAngle hH ht
      rw [hsqrt, Complex.ofReal_one, one_smul] at hexp
      rw [expUnitaryEquiv_apply, hexp]; simp
    · push Not at ht
      obtain ⟨k, hk_eq⟩ := (unitaryGenerator_eq_zero_iff_of_ne_zero ha).mp ht
      have hnorm_eq : ‖a‖ = |k| * ‖a‖ := by
        calc ‖a‖ = ‖b‖ := hnorm
          _ = |k| * ‖a‖ := by rw [hk_eq, norm_smul, Complex.norm_real, Real.norm_eq_abs]
      have hk_abs : |k| = 1 := mul_right_cancel₀ (norm_ne_zero_iff.mpr ha) (by linarith)
      rcases abs_eq zero_le_one |>.mp hk_abs with rfl | rfl
      · exact ⟨0, 0, by
          rw [expUnitaryEquiv_apply, zero_smul, NormedSpace.exp_zero, one_apply_eq_self, hk_eq]
          simp⟩
      · exact ⟨0, Real.pi, by
          rw [expUnitaryEquiv_apply, zero_smul, NormedSpace.exp_zero, one_apply_eq_self, hk_eq,
            show Complex.I * (Real.pi : ℂ) = (Real.pi : ℂ) * Complex.I by ring,
            Complex.exp_pi_mul_I]
          simp⟩

/-- Phase-free unitary mapping in the collinear regime (`H(a, b) = 0`), whenever either
`t(a; b) ≠ 0` (Case ii) or `b = k • a` with `k > 0`. -/
theorem exists_expUnitaryEquiv_phase_free_collinear {a b : H} (ha : a ≠ 0) (hb : b ≠ 0)
    (hH : bigInner a b = 0)
    (hpos : unitaryGenerator a b ≠ 0 ∨ ∃ k : ℝ, 0 < k ∧ b = (k : ℂ) • a) :
    ∃ s : ℝ, expUnitaryEquiv a b s a = ((Real.sqrt (‖a‖ ^ 2 / ‖b‖ ^ 2) : ℝ) : ℂ) • b := by
  rcases hpos with ht | ⟨k, hkpos, rfl⟩
  · exact ⟨caseTwo_principalAngle a b / symplecticForm a b,
      by rw [expUnitaryEquiv_apply]; exact caseTwo_exp_apply_principalAngle hH ht⟩
  · have hsqrt : Real.sqrt (‖a‖ ^ 2 / ‖(k : ℂ) • a‖ ^ 2) = k⁻¹ := by
      rw [sqrt_norm_sq_div_unified a ((k : ℂ) • a), norm_smul, Complex.norm_real,
        Real.norm_of_nonneg hkpos.le]
      field_simp [hkpos.ne', (norm_pos_iff.mpr ha).ne']
    refine ⟨0, ?_⟩
    rw [expUnitaryEquiv_apply, zero_smul, NormedSpace.exp_zero, one_apply_eq_self, hsqrt,
      smul_smul, ← Complex.ofReal_mul, inv_mul_cancel₀ hkpos.ne', Complex.ofReal_one, one_smul]

/-- Unconditional joint non-vacuity witness across all three generator regimes (`H ≠ 0`,
`H = 0 ∧ t ≠ 0`, and `t = 0`) on nontrivial inner product spaces with explicit unit vectors. -/
theorem nonvacuity_unitary_state_mapping :
    (∃ (a b : EuclideanSpace ℂ (Fin 2)) (s : ℝ) (c : ℂ),
        ‖a‖ = 1 ∧ ‖b‖ = 1 ∧ bigInner a b ≠ 0 ∧ ‖c‖ = 1 ∧
          expUnitaryEquiv a b s a = c • b) ∧
      (∃ (a b : ℂ) (s : ℝ) (c : ℂ),
        ‖a‖ = 1 ∧ ‖b‖ = 1 ∧ bigInner a b = 0 ∧ unitaryGenerator a b ≠ 0 ∧ ‖c‖ = 1 ∧
          expUnitaryEquiv a b s a = c • b) ∧
      (∃ (a b : ℂ) (s : ℝ) (c : ℂ),
        ‖a‖ = 1 ∧ ‖b‖ = 1 ∧ unitaryGenerator a b = 0 ∧ ‖c‖ = 1 ∧
          expUnitaryEquiv a b s a = c • b) := by
  refine ⟨?_, ?_, ?_⟩
  · let a : EuclideanSpace ℂ (Fin 2) := EuclideanSpace.single 0 1
    let b : EuclideanSpace ℂ (Fin 2) := EuclideanSpace.single 1 1
    have ho := orthonormal_iff_ite.mp (EuclideanSpace.orthonormal_single (𝕜 := ℂ) (ι := Fin 2))
    have ha1 : ‖a‖ = 1 :=
      (EuclideanSpace.orthonormal_single (𝕜 := ℂ) (ι := Fin 2)).norm_eq_one 0
    have hb1 : ‖b‖ = 1 :=
      (EuclideanSpace.orthonormal_single (𝕜 := ℂ) (ι := Fin 2)).norm_eq_one 1
    have hab : ⟪a, b⟫_ℂ = 0 := by simpa [a, b] using ho 0 1
    have hH : bigInner a b ≠ 0 := by
      rw [bigInner_def, bigInnerSq_def, ha1, hb1, hab]; norm_num
    obtain ⟨s, c, _, hcn, hmap⟩ :=
      exists_expUnitaryEquiv_smul_eq (a := a) (b := b)
        (by rw [← norm_ne_zero_iff, ha1]; exact one_ne_zero)
        (by rw [← norm_ne_zero_iff, hb1]; exact one_ne_zero)
    rw [ha1, hb1, div_one] at hcn
    exact ⟨a, b, s, c, ha1, hb1, hH, hcn, hmap⟩
  · have hH : bigInner (1 : ℂ) Complex.I = 0 := by
      rw [bigInner_def]; simpa using congrArg Real.sqrt (bigInnerSq_smul_right (1 : ℂ) Complex.I)
    have ht : unitaryGenerator (1 : ℂ) Complex.I ≠ 0 := by
      intro h0
      have h0a := congrArg (fun T : ℂ →L[ℂ] ℂ ↦ T (1 : ℂ)) h0
      rw [unitaryGenerator_apply_left_of_bigInner_eq_zero hH] at h0a
      have hω : symplecticForm (1 : ℂ) Complex.I = -1 := by
        rw [symplecticForm_def, RCLike.inner_apply]; simp
      rw [hω] at h0a; simp at h0a
    obtain ⟨s, c, _, hcn, hmap⟩ :=
      exists_expUnitaryEquiv_smul_eq (a := (1 : ℂ)) (b := Complex.I) one_ne_zero Complex.I_ne_zero
    simp only [norm_one, Complex.norm_I, div_one] at hcn
    exact ⟨1, Complex.I, s, c, norm_one, Complex.norm_I, hH, ht, hcn, hmap⟩
  · have ht : unitaryGenerator (1 : ℂ) (-1 : ℂ) = 0 :=
      (unitaryGenerator_eq_zero_iff (1 : ℂ) (-1 : ℂ)).mpr (Or.inr ⟨-1, by simp⟩)
    obtain ⟨s, c, _, hcn, hmap⟩ :=
      exists_expUnitaryEquiv_smul_eq (a := (1 : ℂ)) (b := (-1 : ℂ)) one_ne_zero
        (neg_ne_zero.mpr one_ne_zero)
    simp only [norm_one, norm_neg, div_one] at hcn
    exact ⟨1, -1, s, c, norm_one, by simp, ht, hcn, hmap⟩

end UnifiedExistence

end Papers.arxiv_2604_16285
