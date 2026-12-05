module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sharan Vaswani, Yifan Sun, Reza Babanezhad,
   "Convergence of Steepest Descent and Adam under Non-Uniform Smoothness", arXiv:2605.30648
   (v1), https://arxiv.org/abs/2605.30648. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2605_30648.Defs
public import Papers.arxiv_2605_30648.ModelsAndAlgorithms
public import Papers.arxiv_2605_30648.NUSProperties

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Normalized Steepest Descent Specializations, Descent, and Recurrence Solvers

Formalizes the specializations of Normalized Steepest Descent (`prop:nsd-derivation`), the
one-step descent lemma (`lemma:sd-descent`), and the Phase 1 / Phase 2 recurrence solvers
(`lemma:sd-p1`, `lemma:sd-p2`) from Section 4 (`Sections/SD.tex`) and Appendix D
(`Appendix/SD-Proofs.tex`) of `arXiv:2605.30648v1`: *Convergence of Steepest Descent and Adam
under Non-Uniform Smoothness* by Sharan Vaswani, Yifan Sun, and Reza Babanezhad, under standard
Lean axioms.

## Main declarations

- **Specializations of NSD (`prop:nsd-derivation`)**: `signVec_isNSDDirection`,
  `signGDStep_isNSDStep`, `normDir_isNSDDirection`, `normGDStep_isNSDStep`,
  `signCDStep_isNSDStep`.
- **Descent & recurrence solvers (`lemma:sd-descent`, `lemma:sd-p1`, `lemma:sd-p2`)**:
  `sd_descent`, `sd_descent_div`, `sd_recurrence_phase1`, `sdPhase2Threshold`,
  `sd_recurrence_phase2_hits`, `sd_recurrence_phase2`, `sd_p2_unrestricted_counterexample`.

## Source correspondence

- `Sections/SD.tex` (`\label{eq:sd-update}`).
- `Appendix/SD-Proofs.tex` (`\label{prop:nsd-derivation}`, `\label{lemma:sd-p1}`,
  `\label{lemma:sd-p2}`, `\label{lemma:sd-descent}`).
-/

public section

namespace Papers.arxiv_2605_30648

open scoped ENNReal NNReal RealInnerProductSpace BigOperators
open Set Finset

/-! ### 1. Specializations of Normalized Steepest Descent (`prop:nsd-derivation`) -/

section NSDSpecializations

variable {ι : Type*} [Fintype ι]

/-- `sign(g)` is an `ℓ_∞`-normalized steepest descent direction (`prop:nsd-derivation`, Case 1). -/
theorem signVec_isNSDDirection (g : EuclideanSpace ℝ ι) :
    IsNSDDirection ∞ g (signVec g) := by
  rw [isNSDDirection_iff]
  refine ⟨(lpNorm_top_le_iff zero_le_one).mpr fun i ↦ ?_, fun u hu ↦ ?_⟩
  · rw [signVec_ofLp]; exact abs_signReal_le_one (g.ofLp i)
  · have hinner_u : ⟪u, g⟫ ≤ lpNorm 1 g := by
      calc ⟪u, g⟫ ≤ |⟪u, g⟫| := le_abs_self _
        _ ≤ lpNorm ∞ u * lpNorm 1 g :=
            abs_inner_le_lpNorm_mul_lpNorm ENNReal.HolderConjugate.top_one u g
        _ ≤ 1 * lpNorm 1 g := mul_le_mul_of_nonneg_right hu (lpNorm_nonneg le_rfl g)
        _ = lpNorm 1 g := one_mul _
    have hinner_s : ⟪signVec g, g⟫ = lpNorm 1 g := by
      rw [lpNorm_one, PiLp.inner_apply]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [RCLike.inner_apply, conj_trivial, signVec_ofLp, mul_comm, signReal_mul_eq_abs]
    linarith

/-- Sign Gradient Descent (`SignGD`) is an `ℓ_∞`-NSD step (`prop:nsd-derivation`, Case 1). -/
theorem signGDStep_isNSDStep (f : EuclideanSpace ℝ ι → ℝ) (η : ℝ) (θ : EuclideanSpace ℝ ι) :
    IsNSDStep ∞ f η θ (signGDStep f η θ) :=
  isNSDStep_iff.mpr
    ⟨signVec (gradient f θ), signVec_isNSDDirection (gradient f θ), signGDStep_def f η θ⟩

/-- `g / ‖g‖₂` (with `0 ↦ 0`) is an `ℓ_2`-normalized steepest descent direction
(`prop:nsd-derivation`, Case 2). -/
theorem normDir_isNSDDirection (g : EuclideanSpace ℝ ι) :
    IsNSDDirection 2 g (‖g‖⁻¹ • g) := by
  have h2 : (1 : ℝ≥0∞) ≤ 2 := by norm_num
  rw [isNSDDirection_iff]
  refine ⟨?_, fun u hu ↦ ?_⟩
  · rcases eq_or_ne g 0 with rfl | hg
    · simp [lpNorm_zero 2 h2]
    · rw [lpNorm_two, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hg)]
  · rcases eq_or_ne g 0 with rfl | hg
    · simp
    · have hinner_u : ⟪u, g⟫ ≤ ‖g‖ := by
        calc ⟪u, g⟫ ≤ |⟪u, g⟫| := le_abs_self _
          _ ≤ ‖u‖ * ‖g‖ := abs_real_inner_le_norm u g
          _ ≤ 1 * ‖g‖ := mul_le_mul_of_nonneg_right (by simpa [lpNorm_two] using hu) (norm_nonneg g)
          _ = ‖g‖ := one_mul _
      have hinner_d : ⟪‖g‖⁻¹ • g, g⟫ = ‖g‖ := by
        rw [inner_smul_left, RCLike.conj_to_real, real_inner_self_eq_norm_sq, sq, ← mul_assoc,
          inv_mul_cancel₀ (norm_ne_zero_iff.mpr hg), one_mul]
      linarith

/-- Normalized Gradient Descent (`NormGD`) is an `ℓ_2`-NSD step (`prop:nsd-derivation`, Case 2). -/
theorem normGDStep_isNSDStep (f : EuclideanSpace ℝ ι → ℝ) (η : ℝ) (θ : EuclideanSpace ℝ ι) :
    IsNSDStep 2 f η θ (normGDStep f η θ) :=
  isNSDStep_iff.mpr
    ⟨‖gradient f θ‖⁻¹ • gradient f θ, normDir_isNSDDirection (gradient f θ), normGDStep_def f η θ⟩

/-- Sign Coordinate Descent with Gauss–Southwell selection (`SignCD`) is an `ℓ_1`-NSD step
(`prop:nsd-derivation`, Case 3). -/
theorem signCDStep_isNSDStep [DecidableEq ι] {f : EuclideanSpace ℝ ι → ℝ} {η : ℝ}
    {θ θ' : EuclideanSpace ℝ ι} (h : IsSignCDStep f η θ θ') :
    IsNSDStep 1 f η θ θ' := by
  obtain ⟨i₀, hmax, rfl⟩ := isSignCDStep_iff.mp h
  let g := gradient f θ
  let d : EuclideanSpace ℝ ι := EuclideanSpace.single i₀ (signReal (g.ofLp i₀))
  refine isNSDStep_iff.mpr ⟨d, isNSDDirection_iff.mpr ⟨?_, fun u hu ↦ ?_⟩, rfl⟩
  · rw [lpNorm_one]
    have hsum : ∑ j : ι, |d.ofLp j| = |signReal (g.ofLp i₀)| := by
      rw [Finset.sum_eq_single i₀]
      · simp [d]
      · intro j _ hj; simp [d, hj]
      · intro hi; exact absurd (Finset.mem_univ i₀) hi
    rw [hsum]; exact abs_signReal_le_one (g.ofLp i₀)
  · have : Nonempty ι := ⟨i₀⟩
    have hinner_u : ⟪u, g⟫ ≤ lpNorm ∞ g := by
      calc ⟪u, g⟫ ≤ |⟪u, g⟫| := le_abs_self _
        _ ≤ lpNorm 1 u * lpNorm ∞ g :=
            abs_inner_le_lpNorm_mul_lpNorm ENNReal.HolderConjugate.one_top u g
        _ ≤ 1 * lpNorm ∞ g := mul_le_mul_of_nonneg_right hu (lpNorm_nonneg le_top g)
        _ = lpNorm ∞ g := one_mul _
    have htop_le : lpNorm ∞ g ≤ |g.ofLp i₀| := by
      rw [lpNorm_top]; exact ciSup_le hmax
    have hinner_d : ⟪d, g⟫ = |g.ofLp i₀| := by
      rw [PiLp.inner_apply, Finset.sum_eq_single i₀]
      · simp [d, RCLike.inner_apply, conj_trivial]
      · intro j _ hj; simp [d, hj]
      · intro hi; exact absurd (Finset.mem_univ i₀) hi
    linarith

end NSDSpecializations

/-! ### 2. Descent Lemma and Recurrence Solvers (`lemma:sd-descent`, `lemma:sd-p1`, `lemma:sd-p2`)
-/

section RecurrenceAndDescent

variable {ι : Type*} [Fintype ι]

/-- One-step descent inequality for Normalized Steepest Descent (`lemma:sd-descent`,
`Appendix/SD-Proofs.tex:297-303`): for `0 ≤ η` with `√H₁ · η ≤ 1`,
`f(θ') ≤ f(θ) - η ‖∇ f(θ)‖_q + (H₀ + H₁ f(θ)) η²`. -/
theorem sd_descent {p q : ℝ≥0∞} {H₀ H₁ η : ℝ} {f : EuclideanSpace ℝ ι → ℝ}
    {θ θ' : EuclideanSpace ℝ ι} (hf : IsNonnegC2 f) (hnus : IsNUS p q H₀ H₁ f)
    (hη0 : 0 ≤ η) (hη_step : Real.sqrt H₁ * η ≤ 1) (hstep : IsNSDStep p f η θ θ') :
    f θ' ≤ f θ - η * lpNorm q (gradient f θ) + (H₀ + H₁ * f θ) * η ^ 2 := by
  obtain ⟨hpq, hH₀, hH₁, _⟩ := isNUS_iff.mp hnus
  obtain ⟨d, hd, rfl⟩ := isNSDStep_iff.mp hstep
  have hp1 : 1 ≤ p := ENNReal.HolderConjugate.one_le p q
  have hd_norm : lpNorm p d ≤ 1 := (isNSDDirection_iff.mp hd).1
  have hdiff : θ - η • d - θ = -(η • d) := by abel
  have hnorm_diff : lpNorm p (θ - η • d - θ) ≤ η := by
    rw [hdiff, lpNorm_neg p hp1, lpNorm_smul hp1, abs_of_nonneg hη0]
    exact mul_le_of_le_one_right hη0 hd_norm
  have hsmall : Real.sqrt H₁ * lpNorm p (θ - η • d - θ) ≤ 1 :=
    (mul_le_mul_of_nonneg_left hnorm_diff (Real.sqrt_nonneg H₁)).trans hη_step
  have hdesc := nus_descent_ineq_gen hf hnus hsmall
  have hinner : ⟪gradient f θ, θ - η • d - θ⟫ = -(η * lpNorm q (gradient f θ)) := by
    rw [hdiff, inner_neg_right, inner_smul_right, real_inner_comm, hd.inner_eq_lpNorm hpq]
  have hsq : (lpNorm p (θ - η • d - θ)) ^ 2 ≤ η ^ 2 :=
    pow_le_pow_left₀ (lpNorm_nonneg hp1 _) hnorm_diff 2
  have hL_nn : 0 ≤ H₀ + H₁ * f θ := add_nonneg hH₀ (mul_nonneg hH₁ (hf.nonneg θ))
  calc f (θ - η • d)
      ≤ f θ + ⟪gradient f θ, θ - η • d - θ⟫ + (H₀ + H₁ * f θ) * (lpNorm p (θ - η • d - θ)) ^ 2 :=
        hdesc
    _ ≤ f θ - η * lpNorm q (gradient f θ) + (H₀ + H₁ * f θ) * η ^ 2 := by
        rw [hinner]; nlinarith

/-- Division-form specialization of `sd_descent` for `0 < H₁` and `η ≤ 1 / √H₁`. -/
theorem sd_descent_div {p q : ℝ≥0∞} {H₀ H₁ η : ℝ} {f : EuclideanSpace ℝ ι → ℝ}
    {θ θ' : EuclideanSpace ℝ ι} (hf : IsNonnegC2 f) (hnus : IsNUS p q H₀ H₁ f)
    (hH₁ : 0 < H₁) (hη0 : 0 ≤ η) (hη_step : η ≤ 1 / Real.sqrt H₁)
    (hstep : IsNSDStep p f η θ θ') :
    f θ' ≤ f θ - η * lpNorm q (gradient f θ) + (H₀ + H₁ * f θ) * η ^ 2 := by
  have hsqrt : 0 < Real.sqrt H₁ := Real.sqrt_pos.mpr hH₁
  exact sd_descent hf hnus hη0
    ((mul_le_mul_of_nonneg_left hη_step hsqrt.le).trans_eq (mul_one_div_cancel hsqrt.ne')) hstep

/-- Linear-phase recurrence solver (`lemma:sd-p1`, `Appendix/SD-Proofs.tex:194-204`). -/
theorem sd_recurrence_phase1 {A B ηBar δ : ℝ} (hA : 0 < A) (hB : 0 < B) (hηBar : 0 < ηBar)
    (hδ : 0 < δ) {u : ℕ → ℝ} (hu_nn : ∀ t : ℕ, 1 ≤ t → 0 ≤ u t)
    (hrec : ∀ t : ℕ, 1 ≤ t →
      u (t + 1) ≤ u t - min ηBar (A / (2 * B)) * A * u t +
        (min ηBar (A / (2 * B))) ^ 2 * B * u t) :
    (∀ t : ℕ, 1 ≤ t → u (t + 1) ≤ u t) ∧
      ∀ T : ℕ, (2 * max (1 / ηBar) (2 * B / A) / A) * Real.log (u 1 / δ) ≤ (T : ℝ) →
        u (T + 1) ≤ δ := by
  let η := min ηBar (A / (2 * B))
  have hη_pos : 0 < η := lt_min hηBar (by positivity)
  have hη_le : η ≤ A / (2 * B) := min_le_right _ _
  have hstep : ∀ t : ℕ, 1 ≤ t → u (t + 1) ≤ (1 - A * η / 2) * u t := fun t ht ↦ by
    have h1 : u (t + 1) ≤ u t - η * A * u t + η ^ 2 * B * u t := hrec t ht
    have hquad : η ^ 2 * B ≤ η * (A / 2) := by
      calc η ^ 2 * B = η * (η * B) := by ring
        _ ≤ η * ((A / (2 * B)) * B) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hη_le hB.le) hη_pos.le
        _ = η * (A / 2) := by field_simp [hB.ne']
    nlinarith [hu_nn t ht]
  have hmono : ∀ t : ℕ, 1 ≤ t → u (t + 1) ≤ u t := fun t ht ↦ by
    have h1 := hstep t ht
    have hfac : 1 - A * η / 2 ≤ 1 := by linarith [mul_pos hA hη_pos]
    nlinarith [hu_nn t ht]
  refine ⟨hmono, fun T hT ↦ ?_⟩
  have hinv_eq : 1 / η = max (1 / ηBar) (2 * B / A) := by
    have hinv_ab : 1 / (A / (2 * B)) = 2 * B / A := by field_simp [hA.ne', hB.ne']
    dsimp only [η]
    rcases le_total ηBar (A / (2 * B)) with hle | hle
    · rw [min_eq_left hle, max_eq_left]
      rw [← hinv_ab]; exact one_div_le_one_div_of_le hηBar hle
    · rw [min_eq_right hle, max_eq_right, hinv_ab]
      rw [← hinv_ab]; exact one_div_le_one_div_of_le (by positivity) hle
  rcases le_or_gt (u 1) δ with hu1_le | hu1_gt
  · have hdesc_T : ∀ m : ℕ, u (m + 1) ≤ u 1 := fun m ↦ by
      induction m with
      | zero => simp
      | succ k ih => exact (hmono (k + 1) (Nat.le_add_left 1 k)).trans ih
    exact (hdesc_T T).trans hu1_le
  · have hu1_pos : 0 < u 1 := hδ.trans hu1_gt
    rcases lt_or_ge (1 - A * η / 2) 0 with hneg | hnonneg
    · have hu2_le : u 2 ≤ 0 := by nlinarith [hstep 1 le_rfl]
      have hu2_eq : u 2 = 0 := le_antisymm hu2_le (hu_nn 2 (by omega))
      have hT_pos : 1 ≤ T := by
        by_contra hT0
        have hT0' : T = 0 := by omega
        subst hT0'
        have hlog_pos : 0 < Real.log (u 1 / δ) := Real.log_pos ((one_lt_div hδ).mpr hu1_gt)
        have hpos_lhs : 0 < (2 * max (1 / ηBar) (2 * B / A) / A) * Real.log (u 1 / δ) := by
          rw [← hinv_eq]; positivity
        simp only [Nat.cast_zero, one_div] at hT hpos_lhs
        linarith
      have hzero_from2 : ∀ k : ℕ, 1 ≤ k → u (k + 1) = 0 := fun k hk ↦ by
        induction k, hk using Nat.le_induction with
        | base => exact hu2_eq
        | succ m hm ih =>
          have hle := hmono (m + 1) (by omega)
          rw [ih] at hle; exact le_antisymm hle (hu_nn (m + 2) (by omega))
      rw [hzero_from2 T hT_pos]; exact hδ.le
    · have hpow : ∀ m : ℕ, u (m + 1) ≤ (1 - A * η / 2) ^ m * u 1 := fun m ↦ by
        induction m with
        | zero => simp
        | succ k ih =>
          calc u (k + 2) ≤ (1 - A * η / 2) * u (k + 1) := hstep (k + 1) (Nat.le_add_left 1 k)
            _ ≤ (1 - A * η / 2) * ((1 - A * η / 2) ^ k * u 1) :=
                mul_le_mul_of_nonneg_left ih hnonneg
            _ = (1 - A * η / 2) ^ (k + 1) * u 1 := by rw [pow_succ']; ring
      have hexp_pow : (1 - A * η / 2) ^ T ≤ Real.exp (-(T : ℝ) * (A * η / 2)) := by
        calc (1 - A * η / 2) ^ T ≤ (Real.exp (-(A * η / 2))) ^ T :=
              pow_le_pow_left₀ hnonneg (by linarith [Real.add_one_le_exp (-(A * η / 2))]) T
          _ = Real.exp (-(T : ℝ) * (A * η / 2)) := by rw [← Real.exp_nat_mul]; ring_nf
      have hlog_le : Real.log (u 1 / δ) ≤ (T : ℝ) * (A * η / 2) := by
        rw [← hinv_eq] at hT
        have h1 : (2 / (A * η)) * Real.log (u 1 / δ) ≤ (T : ℝ) := by
          convert hT using 1; ring
        have hAη_pos : 0 < A * η := mul_pos hA hη_pos
        calc Real.log (u 1 / δ) = (A * η / 2) * ((2 / (A * η)) * Real.log (u 1 / δ)) := by
              field_simp [hAη_pos.ne']
          _ ≤ (A * η / 2) * (T : ℝ) := mul_le_mul_of_nonneg_left h1 (by positivity)
          _ = (T : ℝ) * (A * η / 2) := mul_comm _ _
      calc u (T + 1) ≤ (1 - A * η / 2) ^ T * u 1 := hpow T
        _ ≤ Real.exp (-(T : ℝ) * (A * η / 2)) * u 1 :=
            mul_le_mul_of_nonneg_right hexp_pow hu1_pos.le
        _ ≤ Real.exp (-Real.log (u 1 / δ)) * u 1 :=
            mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (by linarith)) hu1_pos.le
        _ = (u 1 / δ)⁻¹ * u 1 := by rw [Real.exp_neg, Real.exp_log (div_pos hu1_pos hδ)]
        _ = δ := by field_simp [hu1_pos.ne', hδ.ne']

/-- Threshold formula for `sd_recurrence_phase2` (`Appendix/SD-Proofs.tex:225-229`). -/
noncomputable def sdPhase2Threshold (A B r ηBar δ u₁ : ℝ) : ℝ :=
  if r = 1 then
    (2 * max (1 / ηBar) (2 * B / (A * δ)) / A) * Real.log (u₁ / δ) + 1
  else if r < 1 then
    (2 * u₁ ^ (1 - r) * max (1 / ηBar) (2 * B / (A * δ ^ r))) / (A * (1 - r)) + 1
  else
    (2 * max (1 / ηBar) (2 * B / (A * δ ^ r)) * δ ^ (1 - r)) / (A * (r - 1)) + 1

theorem sdPhase2Threshold_def (A B r ηBar δ u₁ : ℝ) :
    sdPhase2Threshold A B r ηBar δ u₁ =
      if r = 1 then
        (2 * max (1 / ηBar) (2 * B / (A * δ)) / A) * Real.log (u₁ / δ) + 1
      else if r < 1 then
        (2 * u₁ ^ (1 - r) * max (1 / ηBar) (2 * B / (A * δ ^ r))) / (A * (1 - r)) + 1
      else
        (2 * max (1 / ηBar) (2 * B / (A * δ ^ r)) * δ ^ (1 - r)) / (A * (r - 1)) + 1 := by rfl

private lemma rpow_one_sub_le_tangent {r x y : ℝ} (hr0 : 0 < r) (hr1 : r < 1)
    (hx : 0 < x) (hy : 0 ≤ y) :
    y ^ (1 - r) ≤ x ^ (1 - r) + (1 - r) * x ^ (-r) * (y - x) := by
  let α : ℝ := 1 - r
  have hα0 : 0 < α := sub_pos.mpr hr1
  have hα1 : α < 1 := by dsimp [α]; linarith
  rcases eq_or_lt_of_le hy with rfl | hy_pos
  · rw [Real.zero_rpow hα0.ne']
    have hmul : α * x ^ (-r) * (0 - x) = -α * x ^ α := by
      have hx_eq : x ^ (-r) * x = x ^ α := by
        rw [← Real.rpow_add_one hx.ne']; dsimp [α]; ring_nf
      calc α * x ^ (-r) * (0 - x) = -α * (x ^ (-r) * x) := by ring
        _ = -α * x ^ α := by rw [hx_eq]
    rw [hmul]; nlinarith [Real.rpow_pos_of_pos hx α]
  · rcases lt_trichotomy y x with hyx | rfl | hxy
    · obtain ⟨ξ, hξ_mem, hξ_eq⟩ := exists_deriv_eq_slope (fun z : ℝ ↦ z ^ α) hyx
        (Real.continuous_rpow_const hα0.le).continuousOn
        (fun z hz ↦ (Real.hasDerivAt_rpow_const (p := α)
          (Or.inl (hy_pos.trans hz.1).ne')).differentiableAt.differentiableWithinAt)
      have hderiv : deriv (fun z : ℝ ↦ z ^ α) ξ = α * ξ ^ (-r) := by
        rw [(Real.hasDerivAt_rpow_const (p := α) (Or.inl (hy_pos.trans hξ_mem.1).ne')).deriv]
        dsimp [α]; ring_nf
      rw [hderiv, eq_div_iff (sub_ne_zero.mpr hyx.ne')] at hξ_eq
      have hξ_rpow : x ^ (-r) ≤ ξ ^ (-r) := by
        have h1 : ξ ^ r ≤ x ^ r := Real.rpow_le_rpow (hy_pos.trans hξ_mem.1).le hξ_mem.2.le hr0.le
        rw [Real.rpow_neg (hy_pos.trans hξ_mem.1).le, Real.rpow_neg hx.le]
        exact inv_anti₀ (Real.rpow_pos_of_pos (hy_pos.trans hξ_mem.1) r) h1
      have hmul : α * ξ ^ (-r) * (y - x) ≤ α * x ^ (-r) * (y - x) :=
        mul_le_mul_of_nonpos_right
          (mul_le_mul_of_nonneg_left hξ_rpow hα0.le) (sub_nonpos.mpr hyx.le)
      linarith
    · simp
    · obtain ⟨ξ, hξ_mem, hξ_eq⟩ := exists_deriv_eq_slope (fun z : ℝ ↦ z ^ α) hxy
        (Real.continuous_rpow_const hα0.le).continuousOn
        (fun z hz ↦ (Real.hasDerivAt_rpow_const (p := α)
          (Or.inl (hx.trans hz.1).ne')).differentiableAt.differentiableWithinAt)
      have hderiv : deriv (fun z : ℝ ↦ z ^ α) ξ = α * ξ ^ (-r) := by
        rw [(Real.hasDerivAt_rpow_const (p := α) (Or.inl (hx.trans hξ_mem.1).ne')).deriv]
        dsimp [α]; ring_nf
      rw [hderiv, eq_div_iff (sub_ne_zero.mpr hxy.ne')] at hξ_eq
      have hξ_rpow : ξ ^ (-r) ≤ x ^ (-r) := by
        have h1 : x ^ r ≤ ξ ^ r := Real.rpow_le_rpow hx.le hξ_mem.1.le hr0.le
        rw [Real.rpow_neg (hx.trans hξ_mem.1).le, Real.rpow_neg hx.le]
        exact inv_anti₀ (Real.rpow_pos_of_pos hx r) h1
      have hmul : α * ξ ^ (-r) * (y - x) ≤ α * x ^ (-r) * (y - x) :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hξ_rpow hα0.le) (sub_nonneg.mpr hxy.le)
      linarith

private lemma tangent_le_rpow_one_sub {r x y : ℝ} (hr1 : 1 < r) (hx : 0 < x) (hy : 0 < y) :
    x ^ (1 - r) + (1 - r) * x ^ (-r) * (y - x) ≤ y ^ (1 - r) := by
  let α : ℝ := 1 - r
  have hr0 : 0 < r := zero_lt_one.trans hr1
  have hα_neg : α < 0 := sub_neg.mpr hr1
  rcases lt_trichotomy y x with hyx | rfl | hxy
  · obtain ⟨ξ, hξ_mem, hξ_eq⟩ := exists_deriv_eq_slope (fun z : ℝ ↦ z ^ α) hyx
      (ContinuousOn.rpow_const continuousOn_id fun z hz ↦ Or.inl (hy.trans_le hz.1).ne')
      (fun z hz ↦ (Real.hasDerivAt_rpow_const (p := α)
        (Or.inl (hy.trans hz.1).ne')).differentiableAt.differentiableWithinAt)
    have hderiv : deriv (fun z : ℝ ↦ z ^ α) ξ = α * ξ ^ (-r) := by
      rw [(Real.hasDerivAt_rpow_const (p := α) (Or.inl (hy.trans hξ_mem.1).ne')).deriv]
      dsimp [α]; ring_nf
    rw [hderiv, eq_div_iff (sub_ne_zero.mpr hyx.ne')] at hξ_eq
    have hξ_rpow : x ^ (-r) ≤ ξ ^ (-r) := by
      have h1 : ξ ^ r ≤ x ^ r := Real.rpow_le_rpow (hy.trans hξ_mem.1).le hξ_mem.2.le hr0.le
      rw [Real.rpow_neg (hy.trans hξ_mem.1).le, Real.rpow_neg hx.le]
      exact inv_anti₀ (Real.rpow_pos_of_pos (hy.trans hξ_mem.1) r) h1
    have hmul : α * x ^ (-r) * (y - x) ≤ α * ξ ^ (-r) * (y - x) :=
      mul_le_mul_of_nonpos_right
        (mul_le_mul_of_nonpos_left hξ_rpow hα_neg.le) (sub_nonpos.mpr hyx.le)
    linarith
  · simp
  · obtain ⟨ξ, hξ_mem, hξ_eq⟩ := exists_deriv_eq_slope (fun z : ℝ ↦ z ^ α) hxy
      (ContinuousOn.rpow_const continuousOn_id fun z hz ↦ Or.inl (hx.trans_le hz.1).ne')
      (fun z hz ↦ (Real.hasDerivAt_rpow_const (p := α)
        (Or.inl (hx.trans hz.1).ne')).differentiableAt.differentiableWithinAt)
    have hderiv : deriv (fun z : ℝ ↦ z ^ α) ξ = α * ξ ^ (-r) := by
      rw [(Real.hasDerivAt_rpow_const (p := α) (Or.inl (hx.trans hξ_mem.1).ne')).deriv]
      dsimp [α]; ring_nf
    rw [hderiv, eq_div_iff (sub_ne_zero.mpr hxy.ne')] at hξ_eq
    have hξ_rpow : ξ ^ (-r) ≤ x ^ (-r) := by
      have h1 : x ^ r ≤ ξ ^ r := Real.rpow_le_rpow hx.le hξ_mem.1.le hr0.le
      rw [Real.rpow_neg (hx.trans hξ_mem.1).le, Real.rpow_neg hx.le]
      exact inv_anti₀ (Real.rpow_pos_of_pos hx r) h1
    have hsub : 0 < y - x := sub_pos.mpr hxy
    have hmul : α * x ^ (-r) * (y - x) ≤ α * ξ ^ (-r) * (y - x) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonpos_left hξ_rpow hα_neg.le) hsub.le
    linarith

/-- Hitting-time and descent-while-above-target lemma for the Phase 2 recurrence
(`lemma:sd-p2`, `Appendix/SD-Proofs.tex:218-294`). -/
theorem sd_recurrence_phase2_hits {A B r ηBar δ : ℝ} (hA : 0 < A) (hB : 0 < B) (hr : 0 < r)
    (hηBar : 0 < ηBar) (hδ : 0 < δ) {u : ℕ → ℝ} (hu_nn : ∀ t : ℕ, 1 ≤ t → 0 ≤ u t)
    (hrec : ∀ t : ℕ, 1 ≤ t →
      let η := min ηBar (A * δ ^ r / (2 * B))
      u (t + 1) ≤ u t - η * A * (u t) ^ r + η ^ 2 * B) :
    let η := min ηBar (A * δ ^ r / (2 * B))
    (∀ t : ℕ, 1 ≤ t → δ ≤ u t → u (t + 1) ≤ u t - (η * A / 2) * (u t) ^ r) ∧
      ∀ T : ℕ, sdPhase2Threshold A B r ηBar δ (u 1) ≤ (T : ℝ) →
        ∃ k ≤ T, u (k + 1) ≤ δ := by
  intro η
  have hδr_pos : 0 < δ ^ r := Real.rpow_pos_of_pos hδ r
  have hη_pos : 0 < η := lt_min hηBar (by positivity)
  have hη_le : η ≤ A * δ ^ r / (2 * B) := min_le_right _ _
  have hquad_le : η ^ 2 * B ≤ η * A * δ ^ r / 2 := by
    calc η ^ 2 * B = η * (η * B) := by ring
      _ ≤ η * ((A * δ ^ r / (2 * B)) * B) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hη_le hB.le) hη_pos.le
      _ = η * A * δ ^ r / 2 := by field_simp [hB.ne']
  have habove : ∀ t : ℕ, 1 ≤ t → δ ≤ u t → u (t + 1) ≤ u t - (η * A / 2) * (u t) ^ r := by
    intro t ht hut
    have hpow : δ ^ r ≤ (u t) ^ r := Real.rpow_le_rpow hδ.le hut hr.le
    have h1 := hrec t ht
    have h2 : η * A * δ ^ r ≤ η * A * (u t) ^ r :=
      mul_le_mul_of_nonneg_left hpow (mul_nonneg hη_pos.le hA.le)
    linarith
  refine ⟨habove, fun T hT ↦ ?_⟩
  by_contra! hall
  have hinv_eq : 1 / η = max (1 / ηBar) (2 * B / (A * δ ^ r)) := by
    have hinv_ab : 1 / (A * δ ^ r / (2 * B)) = 2 * B / (A * δ ^ r) := by
      field_simp [hA.ne', hB.ne', hδr_pos.ne']
    dsimp only [η]
    rcases le_total ηBar (A * δ ^ r / (2 * B)) with hle | hle
    · rw [min_eq_left hle, max_eq_left]
      rw [← hinv_ab]; exact one_div_le_one_div_of_le hηBar hle
    · rw [min_eq_right hle, max_eq_right, hinv_ab]
      rw [← hinv_ab]; exact one_div_le_one_div_of_le (by positivity) hle
  have hu1_gt : δ < u 1 := hall 0 (Nat.zero_le T)
  have hu1_pos : 0 < u 1 := hδ.trans hu1_gt
  rcases lt_trichotomy r 1 with hr_lt | rfl | hr_gt
  · have hα_pos : 0 < 1 - r := sub_pos.mpr hr_lt
    have hstep_rpow : ∀ k : ℕ, k < T →
        (u (k + 2)) ^ (1 - r) ≤ (u (k + 1)) ^ (1 - r) - (1 - r) * (η * A / 2) := by
      intro k hk
      have huk_gt : δ < u (k + 1) := hall k hk.le
      have huk_pos : 0 < u (k + 1) := hδ.trans huk_gt
      have hdesc := habove (k + 1) (Nat.le_add_left 1 k) huk_gt.le
      have htang := rpow_one_sub_le_tangent hr hr_lt huk_pos (hu_nn (k + 2) (by omega))
      have hprod : (u (k + 1)) ^ (-r) * (u (k + 1)) ^ r = 1 := by
        rw [← Real.rpow_add huk_pos, neg_add_cancel, Real.rpow_zero]
      have hmul : (1 - r) * (u (k + 1)) ^ (-r) * (u (k + 2) - u (k + 1)) ≤
          -(1 - r) * (η * A / 2) := by
        calc (1 - r) * (u (k + 1)) ^ (-r) * (u (k + 2) - u (k + 1))
            ≤ (1 - r) * (u (k + 1)) ^ (-r) * (-((η * A / 2) * (u (k + 1)) ^ r)) :=
              mul_le_mul_of_nonneg_left (by linarith)
                (mul_nonneg hα_pos.le (Real.rpow_nonneg huk_pos.le _))
          _ = -(1 - r) * (η * A / 2) * ((u (k + 1)) ^ (-r) * (u (k + 1)) ^ r) := by ring
          _ = -(1 - r) * (η * A / 2) := by rw [hprod, mul_one]
      linarith
    have htele : ∀ m : ℕ, m ≤ T →
        (u (m + 1)) ^ (1 - r) ≤ (u 1) ^ (1 - r) - (m : ℝ) * ((1 - r) * (η * A / 2)) := by
      intro m hm
      induction m with
      | zero => simp
      | succ k ih =>
        have ih' := ih (Nat.le_of_succ_le hm)
        have hlast := hstep_rpow k (Nat.lt_of_succ_le hm)
        push_cast; linarith
    have hT_pos : 0 < T := by
      by_contra hT0
      have hT0' : T = 0 := by omega
      subst hT0'
      have hthresh : 1 ≤ sdPhase2Threshold A B r ηBar δ (u 1) := by
        simp only [sdPhase2Threshold, hr_lt.ne, ↓reduceIte, hr_lt]
        have : 0 ≤ (2 * u 1 ^ (1 - r) * max (1 / ηBar) (2 * B / (A * δ ^ r))) / (A * (1 - r)) := by
          rw [← hinv_eq]; positivity
        linarith
      simp at hT; linarith
    have hδ_lt_rpow : δ ^ (1 - r) < (u (T + 1)) ^ (1 - r) :=
      Real.rpow_lt_rpow hδ.le (hall T le_rfl) hα_pos
    have hδ_rpow_pos : 0 < δ ^ (1 - r) := Real.rpow_pos_of_pos hδ (1 - r)
    have hteleT := htele T le_rfl
    have hT_lt : (T : ℝ) < (2 * (u 1) ^ (1 - r)) / (A * η * (1 - r)) := by
      have h1 : (T : ℝ) * ((1 - r) * (η * A / 2)) < (u 1) ^ (1 - r) := by linarith
      rw [lt_div_iff₀ (by positivity)]; linarith
    have hthresh_eq : sdPhase2Threshold A B r ηBar δ (u 1) =
        (2 * (u 1) ^ (1 - r)) / (A * η * (1 - r)) + 1 := by
      simp only [sdPhase2Threshold, hr_lt.ne, ↓reduceIte, hr_lt, ← hinv_eq]
      field_simp [hA.ne', hα_pos.ne', hη_pos.ne']
    linarith
  · have hstep_lin : ∀ k : ℕ, k < T → u (k + 2) ≤ (1 - η * A / 2) * u (k + 1) := by
      intro k hk
      have h1 := habove (k + 1) (Nat.le_add_left 1 k) (hall k hk.le).le
      rw [Real.rpow_one] at h1; linarith
    have hfac_pos : 0 < 1 - η * A / 2 := by
      by_contra! hnonpos
      rcases eq_or_lt_of_le (Nat.zero_le T) with hT0 | hT_pos
      · subst hT0
        have hthresh : 1 ≤ sdPhase2Threshold A B 1 ηBar δ (u 1) := by
          simp only [sdPhase2Threshold, ↓reduceIte]
          have hlog : 0 ≤ Real.log (u 1 / δ) := (Real.log_pos ((one_lt_div hδ).mpr hu1_gt)).le
          have hinv1 : 1 / η = max (1 / ηBar) (2 * B / (A * δ)) := by simpa using hinv_eq
          have hpos_term :
              0 ≤ (2 * max (1 / ηBar) (2 * B / (A * δ)) / A) * Real.log (u 1 / δ) := by
            rw [← hinv1]
            exact mul_nonneg
              (div_nonneg (mul_nonneg two_pos.le (one_div_nonneg.mpr hη_pos.le)) hA.le) hlog
          linarith
        simp at hT; linarith
      · have hu2 := hstep_lin 0 hT_pos
        simp only [zero_add] at hu2
        have hu1_nn : 0 ≤ u 1 := hu1_pos.le
        have hu2_le : u 2 ≤ 0 := hu2.trans (mul_nonpos_of_nonpos_of_nonneg hnonpos hu1_nn)
        have hu2_gt : δ < u 2 := hall 1 hT_pos
        linarith
    have hpow : ∀ m : ℕ, m ≤ T → u (m + 1) ≤ (1 - η * A / 2) ^ m * u 1 := by
      intro m hm
      induction m with
      | zero => simp
      | succ k ih =>
        calc u (k + 2) ≤ (1 - η * A / 2) * u (k + 1) := hstep_lin k (Nat.lt_of_succ_le hm)
          _ ≤ (1 - η * A / 2) * ((1 - η * A / 2) ^ k * u 1) :=
              mul_le_mul_of_nonneg_left (ih (Nat.le_of_succ_le hm)) hfac_pos.le
          _ = (1 - η * A / 2) ^ (k + 1) * u 1 := by rw [pow_succ']; ring
    have hexp_pow : (1 - η * A / 2) ^ T ≤ Real.exp (-(T : ℝ) * (η * A / 2)) := by
      calc (1 - η * A / 2) ^ T ≤ (Real.exp (-(η * A / 2))) ^ T :=
            pow_le_pow_left₀ hfac_pos.le (by linarith [Real.add_one_le_exp (-(η * A / 2))]) T
        _ = Real.exp (-(T : ℝ) * (η * A / 2)) := by rw [← Real.exp_nat_mul]; ring_nf
    have hlt_exp : δ < Real.exp (-(T : ℝ) * (η * A / 2)) * u 1 :=
      (hall T le_rfl).trans_le
        ((hpow T le_rfl).trans (mul_le_mul_of_nonneg_right hexp_pow hu1_pos.le))
    have hT_lt : (T : ℝ) < (2 / (A * η)) * Real.log (u 1 / δ) := by
      have hdiv : δ / u 1 < Real.exp (-(T : ℝ) * (η * A / 2)) := (div_lt_iff₀ hu1_pos).mpr hlt_exp
      have hlog := Real.log_lt_log (div_pos hδ hu1_pos) hdiv
      rw [Real.log_exp, Real.log_div hδ.ne' hu1_pos.ne'] at hlog
      have hlog' : (T : ℝ) * (η * A / 2) < Real.log (u 1 / δ) := by
        rw [Real.log_div hu1_pos.ne' hδ.ne']; linarith
      have hAη_pos : 0 < A * η := mul_pos hA hη_pos
      calc (T : ℝ) = ((T : ℝ) * (η * A / 2)) * (2 / (A * η)) := by field_simp [hAη_pos.ne']
        _ < Real.log (u 1 / δ) * (2 / (A * η)) :=
            mul_lt_mul_of_pos_right hlog' (div_pos two_pos hAη_pos)
        _ = (2 / (A * η)) * Real.log (u 1 / δ) := mul_comm _ _
    have hthresh_eq : sdPhase2Threshold A B 1 ηBar δ (u 1) =
        (2 / (A * η)) * Real.log (u 1 / δ) + 1 := by
      simp only [sdPhase2Threshold, ↓reduceIte]
      have hinv1 : 1 / η = max (1 / ηBar) (2 * B / (A * δ)) := by simpa using hinv_eq
      rw [← hinv1]; ring
    linarith
  · have hα_pos : 0 < r - 1 := sub_pos.mpr hr_gt
    have hstep_rpow : ∀ k : ℕ, k < T →
        (u (k + 1)) ^ (1 - r) + (r - 1) * (η * A / 2) ≤ (u (k + 2)) ^ (1 - r) := by
      intro k hk
      have huk_gt : δ < u (k + 1) := hall k hk.le
      have huk2_gt : δ < u (k + 2) := hall (k + 1) (Nat.succ_le_of_lt hk)
      have huk_pos : 0 < u (k + 1) := hδ.trans huk_gt
      have huk2_pos : 0 < u (k + 2) := hδ.trans huk2_gt
      have hdesc := habove (k + 1) (Nat.le_add_left 1 k) huk_gt.le
      have htang := tangent_le_rpow_one_sub hr_gt huk_pos huk2_pos
      have hprod : (u (k + 1)) ^ (-r) * (u (k + 1)) ^ r = 1 := by
        rw [← Real.rpow_add huk_pos, neg_add_cancel, Real.rpow_zero]
      have h1r_neg : 1 - r < 0 := sub_neg.mpr hr_gt
      have hmul : (r - 1) * (η * A / 2) ≤
          (1 - r) * (u (k + 1)) ^ (-r) * (u (k + 2) - u (k + 1)) := by
        have hstep_neg : u (k + 2) - u (k + 1) ≤ -((η * A / 2) * (u (k + 1)) ^ r) := by linarith
        have hcoeff_nonpos : (1 - r) * (u (k + 1)) ^ (-r) ≤ 0 :=
          mul_nonpos_of_nonpos_of_nonneg h1r_neg.le (Real.rpow_nonneg huk_pos.le _)
        calc (r - 1) * (η * A / 2)
            = -(1 - r) * (η * A / 2) * ((u (k + 1)) ^ (-r) * (u (k + 1)) ^ r) := by
              rw [hprod, mul_one]; ring
          _ = (1 - r) * (u (k + 1)) ^ (-r) * (-((η * A / 2) * (u (k + 1)) ^ r)) := by ring
          _ ≤ (1 - r) * (u (k + 1)) ^ (-r) * (u (k + 2) - u (k + 1)) :=
              mul_le_mul_of_nonpos_left hstep_neg hcoeff_nonpos
      linarith
    have htele : ∀ m : ℕ, m ≤ T →
        (u 1) ^ (1 - r) + (m : ℝ) * ((r - 1) * (η * A / 2)) ≤ (u (m + 1)) ^ (1 - r) := by
      intro m hm
      induction m with
      | zero => simp
      | succ k ih =>
        have ih' := ih (Nat.le_of_succ_le hm)
        have hlast := hstep_rpow k (Nat.lt_of_succ_le hm)
        push_cast; linarith
    have huT_lt_δ : (u (T + 1)) ^ (1 - r) < δ ^ (1 - r) := by
      have h1 : δ ^ (r - 1) < (u (T + 1)) ^ (r - 1) :=
        Real.rpow_lt_rpow hδ.le (hall T le_rfl) hα_pos
      have heq1 : (u (T + 1)) ^ (1 - r) = ((u (T + 1)) ^ (r - 1))⁻¹ := by
        rw [← Real.rpow_neg (hδ.trans (hall T le_rfl)).le]; congr 1; ring
      have heq2 : δ ^ (1 - r) = (δ ^ (r - 1))⁻¹ := by
        rw [← Real.rpow_neg hδ.le]; congr 1; ring
      rw [heq1, heq2]; exact inv_strictAnti₀ (Real.rpow_pos_of_pos hδ (r - 1)) h1
    have hu1_rpow_pos : 0 < (u 1) ^ (1 - r) := Real.rpow_pos_of_pos hu1_pos (1 - r)
    have hteleT := htele T le_rfl
    have hT_lt : (T : ℝ) < (2 * δ ^ (1 - r)) / (A * η * (r - 1)) := by
      have h1 : (T : ℝ) * ((r - 1) * (η * A / 2)) < δ ^ (1 - r) := by linarith
      rw [lt_div_iff₀ (by positivity)]; linarith
    have hthresh_eq : sdPhase2Threshold A B r ηBar δ (u 1) =
        (2 * δ ^ (1 - r)) / (A * η * (r - 1)) + 1 := by
      simp only [sdPhase2Threshold, not_lt.mpr hr_gt.le, hr_gt.ne', ↓reduceIte, ← hinv_eq]
      field_simp [hA.ne', hα_pos.ne', hη_pos.ne']
    linarith

/-- Full Phase 2 convergence & invariance (`lemma:sd-p2`) when `η A max(1, r) δ^{r-1} ≤ 1`. -/
theorem sd_recurrence_phase2 {A B r ηBar δ : ℝ} (hA : 0 < A) (hB : 0 < B) (hr : 0 < r)
    (hηBar : 0 < ηBar) (hδ : 0 < δ) {u : ℕ → ℝ} (hu_nn : ∀ t : ℕ, 1 ≤ t → 0 ≤ u t)
    (hrec : ∀ t : ℕ, 1 ≤ t →
      let η := min ηBar (A * δ ^ r / (2 * B))
      u (t + 1) ≤ u t - η * A * (u t) ^ r + η ^ 2 * B)
    (hinv : min ηBar (A * δ ^ r / (2 * B)) * A * max 1 r * δ ^ (r - 1) ≤ 1) :
    let η := min ηBar (A * δ ^ r / (2 * B))
    (∀ t : ℕ, 1 ≤ t → δ ≤ u t → u (t + 1) ≤ u t - (η * A / 2) * (u t) ^ r) ∧
      ∀ T : ℕ, sdPhase2Threshold A B r ηBar δ (u 1) ≤ (T : ℝ) → u (T + 1) ≤ δ := by
  intro η
  obtain ⟨habove, hhits⟩ := sd_recurrence_phase2_hits hA hB hr hηBar hδ hu_nn hrec
  have hδr_pos : 0 < δ ^ r := Real.rpow_pos_of_pos hδ r
  have hη_pos : 0 < η := lt_min hηBar (by positivity)
  have hη_le : η ≤ A * δ ^ r / (2 * B) := min_le_right _ _
  have hquad_le : η ^ 2 * B ≤ η * A * δ ^ r / 2 := by
    calc η ^ 2 * B = η * (η * B) := by ring
      _ ≤ η * ((A * δ ^ r / (2 * B)) * B) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hη_le hB.le) hη_pos.le
      _ = η * A * δ ^ r / 2 := by field_simp [hB.ne']
  have hstay : ∀ x : ℝ, 0 ≤ x → x ≤ δ → x - η * A * x ^ r + η ^ 2 * B ≤ δ := by
    intro x hx0 hxδ
    rcases le_or_gt r 1 with hr1 | hr1
    · have hmax1 : max 1 r = 1 := max_eq_left hr1
      have hηA_le : η * A * δ ^ (r - 1) ≤ 1 := by
        have h := hinv; change η * A * max 1 r * δ ^ (r - 1) ≤ 1 at h
        rwa [hmax1, mul_one] at h
      have hηAδ : η * A * δ ^ r ≤ δ := by
        have hmul := mul_le_mul_of_nonneg_right hηA_le hδ.le
        have hpow_eq : δ ^ (r - 1) * δ = δ ^ r := by
          rw [← Real.rpow_add_one hδ.ne']; congr 1; ring
        rw [mul_assoc (η * A), hpow_eq, one_mul] at hmul
        exact hmul
      let t : ℝ := x / δ
      have ht0 : 0 ≤ t := div_nonneg hx0 hδ.le
      have ht1 : t ≤ 1 := (div_le_one hδ).mpr hxδ
      have hx_eq : x = t * δ := (div_mul_cancel₀ x hδ.ne').symm
      have htr : t ≤ t ^ r := by
        rcases eq_or_lt_of_le ht0 with ht_zero | ht_pos
        · rw [← ht_zero, Real.zero_rpow hr.ne']
        · simpa using Real.rpow_le_rpow_of_exponent_ge ht_pos ht1 hr1
      have hxr : t * δ ^ r ≤ x ^ r := by
        rw [hx_eq, Real.mul_rpow ht0 hδ.le]
        exact mul_le_mul_of_nonneg_right htr hδr_pos.le
      have ht_mul : t * (δ - η * A * δ ^ r) ≤ δ - η * A * δ ^ r :=
        mul_le_of_le_one_left (sub_nonneg.mpr hηAδ) ht1
      calc x - η * A * x ^ r + η ^ 2 * B
          ≤ t * δ - η * A * (t * δ ^ r) + η ^ 2 * B := by
            have := mul_le_mul_of_nonneg_left hxr (mul_nonneg hη_pos.le hA.le)
            linarith [hx_eq]
        _ = t * (δ - η * A * δ ^ r) + η ^ 2 * B := by ring
        _ ≤ 1 * (δ - η * A * δ ^ r) + η ^ 2 * B := by linarith
        _ ≤ δ - η * A * δ ^ r + η * A * δ ^ r / 2 := by linarith
        _ ≤ δ := by linarith [mul_pos hη_pos (mul_pos hA hδr_pos)]
    · have hmaxr : max 1 r = r := max_eq_right hr1.le
      have hηAr_le : η * A * r * δ ^ (r - 1) ≤ 1 := by
        have h := hinv; change η * A * max 1 r * δ ^ (r - 1) ≤ 1 at h
        rwa [hmaxr] at h
      have hmono_fn : x - η * A * x ^ r ≤ δ - η * A * δ ^ r := by
        rcases eq_or_lt_of_le hxδ with rfl | hx_lt
        · exact le_rfl
        · obtain ⟨ξ, hξ_mem, hξ_eq⟩ := exists_deriv_eq_slope (fun z : ℝ ↦ z - η * A * z ^ r) hx_lt
            (continuous_id.sub
              (continuous_const.mul (Real.continuous_rpow_const hr.le))).continuousOn
            (fun z hz ↦ ((hasDerivAt_id' z).fun_sub
              ((Real.hasDerivAt_rpow_const (p := r) (Or.inl (hx0.trans_lt hz.1).ne')).const_mul
                (η * A))).differentiableAt.differentiableWithinAt)
          have hderiv : deriv (fun z : ℝ ↦ z - η * A * z ^ r) ξ = 1 - η * A * r * ξ ^ (r - 1) := by
            rw [((hasDerivAt_id' ξ).fun_sub
              ((Real.hasDerivAt_rpow_const (p := r) (Or.inl (hx0.trans_lt hξ_mem.1).ne')).const_mul
                (η * A))).deriv]; ring
          rw [hderiv, eq_div_iff (sub_ne_zero.mpr hx_lt.ne')] at hξ_eq
          have hξ_pow : ξ ^ (r - 1) ≤ δ ^ (r - 1) :=
            Real.rpow_le_rpow (hx0.trans_lt hξ_mem.1).le hξ_mem.2.le (sub_nonneg.mpr hr1.le)
          have hderiv_nn : 0 ≤ 1 - η * A * r * ξ ^ (r - 1) := by
            have := mul_le_mul_of_nonneg_left hξ_pow (by positivity : 0 ≤ η * A * r)
            linarith
          have : 0 ≤ (1 - η * A * r * ξ ^ (r - 1)) * (δ - x) :=
            mul_nonneg hderiv_nn (sub_nonneg.mpr hx_lt.le)
          linarith
      linarith [mul_pos hη_pos (mul_pos hA hδr_pos)]
  refine ⟨habove, fun T hT ↦ ?_⟩
  obtain ⟨k, hkT, huk⟩ := hhits T hT
  have hkeep : ∀ m : ℕ, k ≤ m → u (m + 1) ≤ δ := fun m hm ↦ by
    induction m, hm using Nat.le_induction with
    | base => exact huk
    | succ j hj ih =>
      exact (hrec (j + 1) (Nat.le_add_left 1 j)).trans
        (hstay (u (j + 1)) (hu_nn (j + 1) (Nat.le_add_left 1 j)) ih)
  exact hkeep T hkT

/-- Counterexample showing that without the step-size invariance bound in `lemma:sd-p2`,
a positive period-3 sequence satisfying the exact recurrence of `lemma:sd-p2` cycles through
`(7/10, 17/20, 101/100)` around `δ = 1`, violating both `u_{t+1} ≤ u_t` and `u_{T+1} ≤ δ`
for arbitrarily large `T`. -/
theorem sd_p2_unrestricted_counterexample :
    let A : ℝ := 4 / 5
    let B : ℝ := 4 / 5
    let r : ℝ := 16
    let δ : ℝ := 1
    let ηBar : ℝ := 10
    let η : ℝ := min ηBar (A * δ ^ r / (2 * B))
    let u : ℕ → ℝ := fun t ↦ if t % 3 = 1 then 7 / 10 else if t % 3 = 2 then 17 / 20 else 101 / 100
    (∀ t : ℕ, 1 ≤ t → 0 ≤ u t) ∧
      (∀ t : ℕ, 1 ≤ t → u (t + 1) ≤ u t - η * A * (u t) ^ r + η ^ 2 * B) ∧
      (∀ k : ℕ, u (3 * k + 1 + 1) > u (3 * k + 1)) ∧
      (∀ k : ℕ, u ((3 * k + 2) + 1) > δ) := by
  intro A B r δ ηBar η u
  have hη : η = 1 / 2 := by
    dsimp [η, ηBar, A, B, δ, r]; norm_num
  have hrpow : ∀ x : ℝ, x ^ r = x ^ (16 : ℕ) := fun x ↦ by
    dsimp [r]; exact Real.rpow_natCast x 16
  have h02 : (0 : ℕ) ≠ 2 := by omega
  have h21 : (2 : ℕ) ≠ 1 := by omega
  refine ⟨fun t _ ↦ by dsimp [u]; split_ifs <;> norm_num, fun t _ ↦ ?_, fun k ↦ ?_, fun k ↦ ?_⟩
  · rw [hη, hrpow]; dsimp [u, A, B]
    have hmod : t % 3 = 0 ∨ t % 3 = 1 ∨ t % 3 = 2 := by omega
    rcases hmod with ht0 | ht1 | ht2
    · have ht' : (t + 1) % 3 = 1 := by omega
      simp only [ht0, ht', ↓reduceIte, zero_ne_one, h02]
      norm_num
    · have ht' : (t + 1) % 3 = 2 := by omega
      simp only [ht1, ht', ↓reduceIte, h21]
      norm_num
    · have ht' : (t + 1) % 3 = 0 := by omega
      simp only [ht2, ht', ↓reduceIte, h21, zero_ne_one, h02]
      norm_num
  · have h1 : (3 * k + 1) % 3 = 1 := by omega
    have h2 : (3 * k + 1 + 1) % 3 = 2 := by omega
    dsimp [u]; simp only [h1, h2, ↓reduceIte, h21]; norm_num
  · have h0 : ((3 * k + 2) + 1) % 3 = 0 := by omega
    dsimp [u, δ]; simp only [h0, zero_ne_one, h02, ↓reduceIte]; norm_num

end RecurrenceAndDescent

end Papers.arxiv_2605_30648
