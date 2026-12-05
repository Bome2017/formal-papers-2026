module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Qihao Zhou, "Optimal Oracle Complexity for
   Finite-Sum Monotone Inclusions", arXiv:2610.05038, https://arxiv.org/abs/2610.05038. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_05038.OperatorFacts

/-!
# Centered Stochastic Proximal Iteration

Formalization of Section 3.2 and Lemma 5 (Appendix B.1) of `arXiv:2610.05038`: the centered
stochastic proximal iteration `CenteredContract(a, v, λ, b)`, its `1/64` mean-square contraction
toward the shifted regularized root `z ∈ zer(F + B_{λ, b} + (v - F(a)))`, and its step and oracle
complexity bounds.

## Main declarations

- `Papers.arxiv_2610_05038.centeredMeasure`,
  `Papers.arxiv_2610_05038.isProbabilityMeasure_centeredMeasure`
- `Papers.arxiv_2610_05038.centeredIter`, `Papers.arxiv_2610_05038.centeredContract`
- `Papers.arxiv_2610_05038.centeredCompCost`, `Papers.arxiv_2610_05038.centeredResCost`
- `Papers.arxiv_2610_05038.centeredSteps_le`
- `Papers.arxiv_2610_05038.centeredContract_contraction`
-/

namespace Papers.arxiv_2610_05038

open MeasureTheory MonotoneOperator
open scoped BigOperators RealInnerProductSpace

public section

/-! ### Iteration definition and sampling measure (Section 3.2) -/

/-- The `k`-step independent uniform sampling probability measure on `FinStep (Fin n) k`. -/
noncomputable def centeredMeasure (n k : ℕ) : Measure (FinStep (Fin n) k) :=
  finStepMeasure (unifFinMeasure n) k

theorem centeredMeasure_def (n k : ℕ) :
    centeredMeasure n k = finStepMeasure (unifFinMeasure n) k := by
  unfold centeredMeasure
  rfl

@[simp]
theorem isProbabilityMeasure_centeredMeasure {n : ℕ} (hn : 0 < n) (k : ℕ) :
    IsProbabilityMeasure (centeredMeasure n k) := by
  rw [centeredMeasure_def]
  have : IsProbabilityMeasure (unifFinMeasure n) := isProbabilityMeasure_unifFinMeasure hn
  exact isProbabilityMeasure_finStepMeasure (unifFinMeasure n) k

/-- The `k`-th iterate `w_k` of the centered stochastic proximal iteration with center `a`,
stored estimate `v`, regularization strength `lam`, and offset `b` (eq. (5)). -/
noncomputable def centeredIter {n d : ℕ}
    (F : Fin n → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (G : EuclideanSpace ℝ (Fin d) → Set (EuclideanSpace ℝ (Fin d)))
    (L lam : ℝ) (b a v : EuclideanSpace ℝ (Fin d)) :
    ∀ k : ℕ, FinStep (Fin n) k → EuclideanSpace ℝ (Fin d)
  | 0, _ => a
  | k + 1, (hist, i) =>
    let w := centeredIter F G L lam b a v k hist
    let Q := v + F i w - F i a
    resolvent (regOp G lam b) (centeredTau L lam) (w - centeredTau L lam • Q)

@[simp]
theorem centeredIter_zero {n d : ℕ}
    (F : Fin n → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (G : EuclideanSpace ℝ (Fin d) → Set (EuclideanSpace ℝ (Fin d)))
    (L lam : ℝ) (b a v : EuclideanSpace ℝ (Fin d)) (ω : FinStep (Fin n) 0) :
    centeredIter F G L lam b a v 0 ω = a := by
  unfold centeredIter
  rfl

@[simp]
theorem centeredIter_succ {n d : ℕ}
    (F : Fin n → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (G : EuclideanSpace ℝ (Fin d) → Set (EuclideanSpace ℝ (Fin d)))
    (L lam : ℝ) (b a v : EuclideanSpace ℝ (Fin d)) (k : ℕ)
    (hist : FinStep (Fin n) k) (i : Fin n) :
    centeredIter F G L lam b a v (k + 1) (hist, i) =
      resolvent (regOp G lam b) (centeredTau L lam)
        (centeredIter F G L lam b a v k hist -
          centeredTau L lam •
            (v + F i (centeredIter F G L lam b a v k hist) - F i a)) := by
  rfl

/-- The output `w_N` of `CenteredContract(a, v, λ, b)` after `N = centeredSteps L lam` steps
(Section 3.2). -/
noncomputable def centeredContract {n d : ℕ}
    (F : Fin n → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (G : EuclideanSpace ℝ (Fin d) → Set (EuclideanSpace ℝ (Fin d)))
    (L lam : ℝ) (b a v : EuclideanSpace ℝ (Fin d)) :
    FinStep (Fin n) (centeredSteps L lam) → EuclideanSpace ℝ (Fin d) :=
  centeredIter F G L lam b a v (centeredSteps L lam)

@[simp]
theorem centeredContract_def {n d : ℕ}
    (F : Fin n → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (G : EuclideanSpace ℝ (Fin d) → Set (EuclideanSpace ℝ (Fin d)))
    (L lam : ℝ) (b a v : EuclideanSpace ℝ (Fin d)) :
    centeredContract F G L lam b a v =
      centeredIter F G L lam b a v (centeredSteps L lam) := by
  unfold centeredContract
  rfl

/-- Number of component evaluations `2 N` performed by `CenteredContract` (Lemma 5). -/
noncomputable def centeredCompCost (L lam : ℝ) : ℕ :=
  2 * centeredSteps L lam

theorem centeredCompCost_def (L lam : ℝ) :
    centeredCompCost L lam = 2 * centeredSteps L lam := by
  unfold centeredCompCost
  rfl

/-- Number of resolvent evaluations `N` performed by `CenteredContract` (Lemma 5). -/
noncomputable def centeredResCost (L lam : ℝ) : ℕ :=
  centeredSteps L lam

theorem centeredResCost_def (L lam : ℝ) :
    centeredResCost L lam = centeredSteps L lam := by
  unfold centeredResCost
  rfl

/-! ### Parameter inequalities and step count bound -/

private theorem centeredRate_eq (L lam : ℝ) :
    centeredTau L lam * lam = lam ^ 2 / (256 * (L ^ 2 + lam ^ 2)) := by
  rw [centeredTau_def]
  ring

private theorem centeredRate_pos {L lam : ℝ} (hlam : 0 < lam) :
    0 < centeredTau L lam * lam :=
  mul_pos (centeredTau_pos hlam) hlam

private theorem centeredRate_le {L lam : ℝ} (hlam : 0 < lam) :
    centeredTau L lam * lam ≤ 1 / 256 := by
  rw [centeredRate_eq]
  have hden : 0 < L ^ 2 + lam ^ 2 := by nlinarith [sq_nonneg L]
  rw [div_le_div_iff₀ (by positivity) (by norm_num : (0 : ℝ) < 256)]
  nlinarith [sq_nonneg L]

private theorem centeredTau_sq_mul_sq_le {L lam : ℝ} (hlam : 0 < lam) :
    (centeredTau L lam) ^ 2 * L ^ 2 ≤ (centeredTau L lam * lam) / 256 := by
  rw [centeredTau_def]
  have hden : 0 < L ^ 2 + lam ^ 2 := by nlinarith [sq_nonneg L]
  have h1 : (lam / (256 * (L ^ 2 + lam ^ 2))) ^ 2 * L ^ 2 =
      lam ^ 2 * L ^ 2 / (256 ^ 2 * (L ^ 2 + lam ^ 2) ^ 2) := by
    field_simp [hden.ne']
  have h2 : lam / (256 * (L ^ 2 + lam ^ 2)) * lam / 256 =
      lam ^ 2 * (L ^ 2 + lam ^ 2) / (256 ^ 2 * (L ^ 2 + lam ^ 2) ^ 2) := by
    field_simp [hden.ne']
  rw [h1, h2]
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  nlinarith [sq_nonneg lam]

private theorem centered_coeff_one_le {L lam : ℝ} (hlam : 0 < lam) :
    (1 + 3 * (centeredTau L lam) ^ 2 * L ^ 2) / (1 + centeredTau L lam * lam) ^ 2 ≤
      1 - centeredTau L lam * lam := by
  set r := centeredTau L lam * lam
  have hr0 : 0 < r := centeredRate_pos hlam
  have hr1 : r ≤ 1 / 256 := centeredRate_le hlam
  have hτL : (centeredTau L lam) ^ 2 * L ^ 2 ≤ r / 256 := centeredTau_sq_mul_sq_le hlam
  have hden : 0 < (1 + r) ^ 2 := by positivity
  rw [div_le_iff₀ hden]
  have hcube : r ^ 2 + r ^ 3 ≤ (1 / 128 : ℝ) * r := by
    have hr2 : r ^ 2 ≤ (1 / 256 : ℝ) * r := by nlinarith
    have hr3 : r ^ 3 ≤ (1 / 256 : ℝ) * r ^ 2 := by nlinarith
    nlinarith
  nlinarith

private theorem centered_coeff_two_le {L lam : ℝ} (hlam : 0 < lam) :
    2 * (centeredTau L lam) ^ 2 * L ^ 2 / (1 + centeredTau L lam * lam) ^ 2 ≤
      (centeredTau L lam * lam) / 128 := by
  set r := centeredTau L lam * lam
  have hr0 : 0 < r := centeredRate_pos hlam
  have hτL : (centeredTau L lam) ^ 2 * L ^ 2 ≤ r / 256 := centeredTau_sq_mul_sq_le hlam
  have hden : 1 ≤ (1 + r) ^ 2 := by nlinarith
  have hnum : 0 ≤ 2 * (centeredTau L lam) ^ 2 * L ^ 2 := by positivity
  calc 2 * (centeredTau L lam) ^ 2 * L ^ 2 / (1 + r) ^ 2
      ≤ 2 * (centeredTau L lam) ^ 2 * L ^ 2 / 1 :=
        div_le_div_of_nonneg_left hnum zero_lt_one hden
    _ = 2 * ((centeredTau L lam) ^ 2 * L ^ 2) := by ring
    _ ≤ 2 * (r / 256) := by linarith
    _ = r / 128 := by ring

/-- Upper bound on the inner iteration count `N = ⌈log(128) / (τ λ)⌉` (Lemma 5). -/
theorem centeredSteps_le {L lam : ℝ} (hlam : 0 < lam) :
    (centeredSteps L lam : ℝ) ≤ 1 + 256 * Real.log 128 * (1 + L ^ 2 / lam ^ 2) := by
  rw [centeredSteps_def]
  have hlog : 0 ≤ Real.log 128 := Real.log_nonneg (by norm_num)
  have hinv : Real.log 128 / (centeredTau L lam * lam) =
      256 * Real.log 128 * (1 + L ^ 2 / lam ^ 2) := by
    rw [centeredRate_eq]
    have hden : 0 < L ^ 2 + lam ^ 2 := by nlinarith [sq_nonneg L]
    field_simp [hlam.ne', hden.ne']
    ring
  rw [hinv]
  have hnonneg : 0 ≤ 256 * Real.log 128 * (1 + L ^ 2 / lam ^ 2) := by positivity
  have hlt := Nat.ceil_lt_add_one hnonneg
  linarith

/-! ### Variance bound, one-step recursion, and Lemma 5 -/

private theorem sum_centered_noise_eq_zero {n d : ℕ}
    (F : Fin n → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (hn : 0 < n) (w a : EuclideanSpace ℝ (Fin d)) :
    ∑ i : Fin n, ((F i w - F i a) - (meanOp F w - meanOp F a)) = 0 := by
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
  have hmean : meanOp F w - meanOp F a = ((n : ℝ)⁻¹) • ∑ i : Fin n, (F i w - F i a) := by
    simp only [meanOp_apply, ← smul_sub, Finset.sum_sub_distrib]
  rw [hmean, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul, mul_inv_cancel₀ hn_pos.ne', one_smul,
    sub_self]

private theorem mean_sq_centered_noise_le {n d : ℕ} {L : ℝ}
    {F : Fin n → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hn : 0 < n) (hF_msl : IsMeanSquareLipschitz L F)
    (w a : EuclideanSpace ℝ (Fin d)) :
    ((n : ℝ)⁻¹) * ∑ i : Fin n, ‖(F i w - F i a) - (meanOp F w - meanOp F a)‖ ^ 2 ≤
      L ^ 2 * ‖w - a‖ ^ 2 := by
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
  set m := meanOp F w - meanOp F a
  set ξ : Fin n → EuclideanSpace ℝ (Fin d) := fun i ↦ (F i w - F i a) - m
  have hsum_zero : ∑ i : Fin n, ξ i = 0 := sum_centered_noise_eq_zero F hn w a
  have hdecomp : ∀ i : Fin n,
      ‖F i w - F i a‖ ^ 2 = ‖ξ i‖ ^ 2 + 2 * ⟪ξ i, m⟫ + ‖m‖ ^ 2 := by
    intro i
    have hsplit : F i w - F i a = ξ i + m := by
      change F i w - F i a = ((F i w - F i a) - m) + m
      abel
    rw [hsplit, norm_add_sq_real]
  have hsum_eq : ∑ i : Fin n, ‖F i w - F i a‖ ^ 2 =
      (∑ i : Fin n, ‖ξ i‖ ^ 2) + (n : ℝ) * ‖m‖ ^ 2 := by
    calc ∑ i : Fin n, ‖F i w - F i a‖ ^ 2
        = ∑ i : Fin n, (‖ξ i‖ ^ 2 + 2 * ⟪ξ i, m⟫ + ‖m‖ ^ 2) :=
          Finset.sum_congr rfl fun i _ ↦ hdecomp i
      _ = (∑ i : Fin n, ‖ξ i‖ ^ 2) + 2 * (∑ i : Fin n, ⟪ξ i, m⟫) +
            ∑ _i : Fin n, ‖m‖ ^ 2 := by
          rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.mul_sum]
      _ = (∑ i : Fin n, ‖ξ i‖ ^ 2) + 2 * ⟪∑ i : Fin n, ξ i, m⟫ +
            (n : ℝ) * ‖m‖ ^ 2 := by
          rw [← sum_inner, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      _ = (∑ i : Fin n, ‖ξ i‖ ^ 2) + (n : ℝ) * ‖m‖ ^ 2 := by
          rw [hsum_zero, inner_zero_left, mul_zero, add_zero]
  have hvar : ∑ i : Fin n, ‖ξ i‖ ^ 2 ≤ ∑ i : Fin n, ‖F i w - F i a‖ ^ 2 := by
    have hnn : 0 ≤ (n : ℝ) * ‖m‖ ^ 2 := by positivity
    linarith
  calc ((n : ℝ)⁻¹) * ∑ i : Fin n, ‖ξ i‖ ^ 2
      ≤ ((n : ℝ)⁻¹) * ∑ i : Fin n, ‖F i w - F i a‖ ^ 2 :=
        mul_le_mul_of_nonneg_left hvar (inv_nonneg.2 hn_pos.le)
    _ ≤ L ^ 2 * ‖w - a‖ ^ 2 := (isMeanSquareLipschitz_iff.1 hF_msl) w a

private theorem centered_one_step_le {n d : ℕ} {L lam : ℝ}
    {F : Fin n → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {G : EuclideanSpace ℝ (Fin d) → Set (EuclideanSpace ℝ (Fin d))}
    (hn : 0 < n) (hL : 0 < L) (hlam : 0 < lam)
    (hF_mono : IsMonotoneOperator (meanOp F))
    (hG_max : IsMaximalMonotone G)
    (hF_msl : IsMeanSquareLipschitz L F)
    (b a v w : EuclideanSpace ℝ (Fin d)) :
    let e := v - meanOp F a
    let z := shiftedZero (meanOp F) G lam b e
    let τ := centeredTau L lam
    let r := τ * lam
    ∫ i : Fin n,
        ‖resolvent (regOp G lam b) τ (w - τ • (v + F i w - F i a)) - z‖ ^ 2
      ∂unifFinMeasure n ≤
      (1 - r) * ‖w - z‖ ^ 2 + (r / 128) * ‖a - z‖ ^ 2 := by
  intro e z τ r
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
  have hτ : 0 < τ := centeredTau_pos hlam
  have hr0 : 0 < r := centeredRate_pos hlam
  have hF_cont : Continuous (meanOp F) := continuous_meanOp hn hL.le hF_msl
  have hB_max : IsMaximalMonotone (regOp G lam b) := isMaximalMonotone_regOp hG_max hlam.le b
  have hB_str : IsSetStronglyMonotone lam (regOp G lam b) :=
    isSetStronglyMonotone_regOp hG_max.isSetMonotone lam b
  have hz_fix : z = resolvent (regOp G lam b) τ (z - τ • (meanOp F z + e)) :=
    shiftedZero_eq_resolvent_regOp hF_mono hF_cont hG_max hlam hτ b e
  set u := w - z - τ • (meanOp F w - meanOp F z)
  set ξ : Fin n → EuclideanSpace ℝ (Fin d) :=
    fun i ↦ (F i w - F i a) - (meanOp F w - meanOp F a)
  have hpt : ∀ i : Fin n,
      ‖resolvent (regOp G lam b) τ (w - τ • (v + F i w - F i a)) - z‖ ^ 2 ≤
        ((1 + r) ^ 2)⁻¹ * (‖u‖ ^ 2 - 2 * τ * ⟪u, ξ i⟫ + τ ^ 2 * ‖ξ i‖ ^ 2) := by
    intro i
    have hres := norm_resolvent_sub_le_of_stronglyMonotone hB_max hB_str hlam.le hτ
      (w - τ • (v + F i w - F i a)) (z - τ • (meanOp F z + e))
    rw [← hz_fix] at hres
    have harg : (w - τ • (v + F i w - F i a)) - (z - τ • (meanOp F z + e)) =
        u - τ • ξ i := by
      have hQ : v + F i w - F i a = meanOp F w + e + ξ i := by
        change v + F i w - F i a =
          meanOp F w + (v - meanOp F a) + ((F i w - F i a) - (meanOp F w - meanOp F a))
        abel
      rw [hQ]
      change (w - τ • (meanOp F w + e + ξ i)) - (z - τ • (meanOp F z + e)) =
        (w - z - τ • (meanOp F w - meanOp F z)) - τ • ξ i
      simp only [smul_add, smul_sub]
      abel
    rw [harg] at hres
    have hsq := pow_le_pow_left₀ (norm_nonneg _) hres 2
    rw [mul_pow, inv_pow] at hsq
    have hnorm_u : ‖u - τ • ξ i‖ ^ 2 = ‖u‖ ^ 2 - 2 * τ * ⟪u, ξ i⟫ + τ ^ 2 * ‖ξ i‖ ^ 2 := by
      rw [norm_sub_sq_real, inner_smul_right, norm_smul, Real.norm_of_nonneg hτ.le, mul_pow]
      ring
    rwa [hnorm_u] at hsq
  have hsum_zero : ∑ i : Fin n, ξ i = 0 := sum_centered_noise_eq_zero F hn w a
  have havg_eq : ((n : ℝ)⁻¹) *
      ∑ i : Fin n, (‖u‖ ^ 2 - 2 * τ * ⟪u, ξ i⟫ + τ ^ 2 * ‖ξ i‖ ^ 2) =
      ‖u‖ ^ 2 + τ ^ 2 * (((n : ℝ)⁻¹) * ∑ i : Fin n, ‖ξ i‖ ^ 2) := by
    have hcross : ∑ i : Fin n, (2 * τ * ⟪u, ξ i⟫) = 0 := by
      rw [← Finset.mul_sum, ← inner_sum, hsum_zero, inner_zero_right, mul_zero]
    rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, hcross, sub_zero,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      ← Finset.mul_sum, mul_add, ← mul_assoc, inv_mul_cancel₀ hn_pos.ne', one_mul]
    ring
  have hu_sq : ‖u‖ ^ 2 ≤ (1 + τ ^ 2 * L ^ 2) * ‖w - z‖ ^ 2 := by
    have hmono : 0 ≤ ⟪w - z, meanOp F w - meanOp F z⟫ := by
      rw [real_inner_comm]
      exact (isMonotoneOperator_iff.1 hF_mono) w z
    have hlip : ‖meanOp F w - meanOp F z‖ ≤ L * ‖w - z‖ :=
      norm_meanOp_sub_le hn hL.le hF_msl w z
    have hlip2 : ‖meanOp F w - meanOp F z‖ ^ 2 ≤ L ^ 2 * ‖w - z‖ ^ 2 := by
      have h := pow_le_pow_left₀ (norm_nonneg _) hlip 2
      rwa [mul_pow] at h
    have hexp : ‖u‖ ^ 2 = ‖w - z‖ ^ 2 - 2 * τ * ⟪w - z, meanOp F w - meanOp F z⟫ +
        τ ^ 2 * ‖meanOp F w - meanOp F z‖ ^ 2 := by
      change ‖(w - z) - τ • (meanOp F w - meanOp F z)‖ ^ 2 = _
      rw [norm_sub_sq_real, inner_smul_right, norm_smul, Real.norm_of_nonneg hτ.le, mul_pow]
      ring
    nlinarith [sq_nonneg τ]
  have hvar : ((n : ℝ)⁻¹) * ∑ i : Fin n, ‖ξ i‖ ^ 2 ≤ L ^ 2 * ‖w - a‖ ^ 2 :=
    mean_sq_centered_noise_le hn hF_msl w a
  have htri : ‖w - a‖ ^ 2 ≤ 2 * ‖w - z‖ ^ 2 + 2 * ‖a - z‖ ^ 2 := by
    have hdiff : w - a = (w - z) - (a - z) := by abel
    have hle : ‖w - a‖ ≤ ‖w - z‖ + ‖a - z‖ := by
      rw [hdiff]
      exact norm_sub_le _ _
    nlinarith [norm_nonneg (w - a), sq_nonneg (‖w - z‖ - ‖a - z‖)]
  have hint_eq : ∫ i : Fin n,
      ‖resolvent (regOp G lam b) τ (w - τ • (v + F i w - F i a)) - z‖ ^ 2
      ∂unifFinMeasure n =
      ((n : ℝ)⁻¹) * ∑ i : Fin n,
        ‖resolvent (regOp G lam b) τ (w - τ • (v + F i w - F i a)) - z‖ ^ 2 := by
    rw [integral_unifFinMeasure hn, smul_eq_mul]
  rw [hint_eq]
  have hsum_le : ((n : ℝ)⁻¹) * ∑ i : Fin n,
      ‖resolvent (regOp G lam b) τ (w - τ • (v + F i w - F i a)) - z‖ ^ 2 ≤
      ((1 + r) ^ 2)⁻¹ * (‖u‖ ^ 2 + τ ^ 2 * (((n : ℝ)⁻¹) * ∑ i : Fin n, ‖ξ i‖ ^ 2)) := by
    have h1 := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦ hpt i
    rw [← Finset.mul_sum] at h1
    have h2 := mul_le_mul_of_nonneg_left h1 (inv_nonneg.2 hn_pos.le)
    calc ((n : ℝ)⁻¹) * ∑ i : Fin n,
            ‖resolvent (regOp G lam b) τ (w - τ • (v + F i w - F i a)) - z‖ ^ 2
        ≤ ((n : ℝ)⁻¹) * (((1 + r) ^ 2)⁻¹ *
            ∑ i : Fin n, (‖u‖ ^ 2 - 2 * τ * ⟪u, ξ i⟫ + τ ^ 2 * ‖ξ i‖ ^ 2)) := h2
      _ = ((1 + r) ^ 2)⁻¹ * (((n : ℝ)⁻¹) *
            ∑ i : Fin n, (‖u‖ ^ 2 - 2 * τ * ⟪u, ξ i⟫ + τ ^ 2 * ‖ξ i‖ ^ 2)) := by ring
      _ = ((1 + r) ^ 2)⁻¹ * (‖u‖ ^ 2 + τ ^ 2 * (((n : ℝ)⁻¹) * ∑ i : Fin n, ‖ξ i‖ ^ 2)) := by
            rw [havg_eq]
  have hcomb : ‖u‖ ^ 2 + τ ^ 2 * (((n : ℝ)⁻¹) * ∑ i : Fin n, ‖ξ i‖ ^ 2) ≤
      (1 + 3 * τ ^ 2 * L ^ 2) * ‖w - z‖ ^ 2 + 2 * τ ^ 2 * L ^ 2 * ‖a - z‖ ^ 2 := by
    have hvar' := mul_le_mul_of_nonneg_left hvar (sq_nonneg τ)
    have htri' := mul_le_mul_of_nonneg_left htri (by positivity : 0 ≤ τ ^ 2 * L ^ 2)
    linarith
  have hinv_nn : 0 ≤ ((1 + r) ^ 2)⁻¹ := by positivity
  have hstep1 : ((1 + r) ^ 2)⁻¹ *
      (‖u‖ ^ 2 + τ ^ 2 * (((n : ℝ)⁻¹) * ∑ i : Fin n, ‖ξ i‖ ^ 2)) ≤
      ((1 + 3 * τ ^ 2 * L ^ 2) / (1 + r) ^ 2) * ‖w - z‖ ^ 2 +
        (2 * τ ^ 2 * L ^ 2 / (1 + r) ^ 2) * ‖a - z‖ ^ 2 := by
    have h := mul_le_mul_of_nonneg_left hcomb hinv_nn
    have hrhs : ((1 + r) ^ 2)⁻¹ *
        ((1 + 3 * τ ^ 2 * L ^ 2) * ‖w - z‖ ^ 2 + 2 * τ ^ 2 * L ^ 2 * ‖a - z‖ ^ 2) =
        ((1 + 3 * τ ^ 2 * L ^ 2) / (1 + r) ^ 2) * ‖w - z‖ ^ 2 +
          (2 * τ ^ 2 * L ^ 2 / (1 + r) ^ 2) * ‖a - z‖ ^ 2 := by ring
    linarith
  have hc1 := centered_coeff_one_le (L := L) hlam
  have hc2 := centered_coeff_two_le (L := L) hlam
  nlinarith [sq_nonneg ‖w - z‖, sq_nonneg ‖a - z‖]

private theorem centeredIter_sq_le {n d : ℕ} {L lam : ℝ}
    {F : Fin n → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {G : EuclideanSpace ℝ (Fin d) → Set (EuclideanSpace ℝ (Fin d))}
    (hn : 0 < n) (hL : 0 < L) (hlam : 0 < lam)
    (hF_mono : IsMonotoneOperator (meanOp F))
    (hG_max : IsMaximalMonotone G)
    (hF_msl : IsMeanSquareLipschitz L F)
    (b a v : EuclideanSpace ℝ (Fin d)) (k : ℕ) :
    ∫ ω, ‖centeredIter F G L lam b a v k ω -
        shiftedZero (meanOp F) G lam b (v - meanOp F a)‖ ^ 2
      ∂centeredMeasure n k ≤
      ((1 - centeredTau L lam * lam) ^ k + 1 / 128) *
        ‖a - shiftedZero (meanOp F) G lam b (v - meanOp F a)‖ ^ 2 := by
  set z := shiftedZero (meanOp F) G lam b (v - meanOp F a)
  set r := centeredTau L lam * lam
  have hr1 : r ≤ 1 / 256 := centeredRate_le hlam
  have h1mr : 0 ≤ 1 - r := by linarith
  have : IsProbabilityMeasure (unifFinMeasure n) := isProbabilityMeasure_unifFinMeasure hn
  induction k with
  | zero =>
    rw [centeredMeasure_def, integral_finStepMeasure_zero, pow_zero]
    have h0 : centeredIter F G L lam b a v 0 PUnit.unit = a := rfl
    rw [h0]
    nlinarith [sq_nonneg ‖a - z‖]
  | succ k ih =>
    have : IsProbabilityMeasure (centeredMeasure n k) :=
      isProbabilityMeasure_centeredMeasure hn k
    rw [centeredMeasure_def, integral_finStepMeasure_succ, ← centeredMeasure_def]
    simp_rw [centeredIter_succ]
    have hpt : ∀ hist : FinStep (Fin n) k,
        ∫ i : Fin n,
          ‖resolvent (regOp G lam b) (centeredTau L lam)
              (centeredIter F G L lam b a v k hist -
                centeredTau L lam •
                  (v + F i (centeredIter F G L lam b a v k hist) - F i a)) - z‖ ^ 2
          ∂unifFinMeasure n ≤
          (1 - r) * ‖centeredIter F G L lam b a v k hist - z‖ ^ 2 +
            (r / 128) * ‖a - z‖ ^ 2 :=
      fun hist ↦ centered_one_step_le hn hL hlam hF_mono hG_max hF_msl b a v
        (centeredIter F G L lam b a v k hist)
    have hmono := integral_mono (μ := centeredMeasure n k)
      Integrable.of_finite Integrable.of_finite hpt
    have hsplit : ∫ hist, ((1 - r) * ‖centeredIter F G L lam b a v k hist - z‖ ^ 2 +
        (r / 128) * ‖a - z‖ ^ 2) ∂centeredMeasure n k =
        (1 - r) * (∫ hist, ‖centeredIter F G L lam b a v k hist - z‖ ^ 2
          ∂centeredMeasure n k) + (r / 128) * ‖a - z‖ ^ 2 := by
      rw [integral_add Integrable.of_finite (integrable_const _), integral_const_mul,
        integral_const, probReal_univ, smul_eq_mul, one_mul]
    rw [hsplit] at hmono
    have hstep := mul_le_mul_of_nonneg_left ih h1mr
    have halg : (1 - r) * (((1 - r) ^ k + 1 / 128) * ‖a - z‖ ^ 2) + (r / 128) * ‖a - z‖ ^ 2 =
        ((1 - r) ^ (k + 1) + 1 / 128) * ‖a - z‖ ^ 2 := by
      rw [pow_succ]
      ring
    linarith

/-- Lemma 5 (`lem:centered`): after `N = centeredSteps L lam` iterations, `CenteredContract`
contracts the mean-square distance to the shifted regularized root `z` by a factor of `1/64`. -/
theorem centeredContract_contraction {n d : ℕ} {L lam : ℝ}
    {F : Fin n → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {G : EuclideanSpace ℝ (Fin d) → Set (EuclideanSpace ℝ (Fin d))}
    (hn : 0 < n) (hL : 0 < L) (hlam : 0 < lam)
    (hF_mono : IsMonotoneOperator (meanOp F))
    (hG_max : IsMaximalMonotone G)
    (hF_msl : IsMeanSquareLipschitz L F)
    (b a v : EuclideanSpace ℝ (Fin d)) :
    ∫ ω, ‖centeredContract F G L lam b a v ω -
        shiftedZero (meanOp F) G lam b (v - meanOp F a)‖ ^ 2
      ∂centeredMeasure n (centeredSteps L lam) ≤
      (1 / 64 : ℝ) * ‖a - shiftedZero (meanOp F) G lam b (v - meanOp F a)‖ ^ 2 := by
  set z := shiftedZero (meanOp F) G lam b (v - meanOp F a)
  set r := centeredTau L lam * lam
  set N := centeredSteps L lam
  have hr0 : 0 < r := centeredRate_pos hlam
  have hr1 : r ≤ 1 / 256 := centeredRate_le hlam
  have h1mr : 0 ≤ 1 - r := by linarith
  have hbase := centeredIter_sq_le hn hL hlam hF_mono hG_max hF_msl b a v N
  have hpow : (1 - r) ^ N ≤ 1 / 128 := by
    have hle_exp : 1 - r ≤ Real.exp (-r) := by
      have h := Real.add_one_le_exp (-r)
      linarith
    have h1 : (1 - r) ^ N ≤ Real.exp (-r) ^ N := pow_le_pow_left₀ h1mr hle_exp N
    have h2 : Real.exp (-r) ^ N = Real.exp (-(r * (N : ℝ))) := by
      rw [← Real.exp_nat_mul]
      congr 1
      ring
    have hceil : Real.log 128 / r ≤ (N : ℝ) := by
      change Real.log 128 / r ≤ (centeredSteps L lam : ℝ)
      rw [centeredSteps_def]
      exact Nat.le_ceil _
    have hmul : Real.log 128 ≤ r * (N : ℝ) := by
      have := (div_le_iff₀ hr0).1 hceil
      linarith
    have h3 : Real.exp (-(r * (N : ℝ))) ≤ Real.exp (-Real.log 128) :=
      Real.exp_le_exp.2 (by linarith)
    have h4 : Real.exp (-Real.log 128) = 1 / 128 := by
      rw [Real.exp_neg, Real.exp_log (by norm_num : (0 : ℝ) < 128), one_div]
    linarith
  have hgoal : ((1 - r) ^ N + 1 / 128) * ‖a - z‖ ^ 2 ≤ (1 / 64 : ℝ) * ‖a - z‖ ^ 2 := by
    nlinarith [sq_nonneg ‖a - z‖]
  rw [centeredContract_def]
  exact hbase.trans hgoal

end

end Papers.arxiv_2610_05038
