module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Raghav Bongole, Tobias J. Oechtering,
   Mikael Skoglund, "Instantiating Bayesian CVaR lower bounds in Interactive Decision Making
   Problems", arXiv:2604.12519 (v1), https://arxiv.org/abs/2604.12519v1. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2604_12519.TwoPointHellinger
public import Mathlib.Probability.Distributions.Gaussian.Real

/-!
# Verified Errata Counterexamples

This module formalizes compiling, genuine-carrier counterexamples under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`) for the threshold-domain errata in
`arXiv:2604.12519v1` (`bare_jrnl.tex`):

1. **Unrestricted `t ∈ ℝ` in the bounded-hinge bound (`cor:hinge-lower`,
   `bare_jrnl.tex:1021-1031`)**: for `t < 0`, `φ_t(ℓ) = (ℓ - t)_+ / L_max` need not lie in
   `[0, 1]`, and the reference benchmark `b_t` can exceed `1`, leaving `Bern(b_t)` undefined.
2. **Divergence to `-∞` at `α = 0, Γ_H > 0` (`lem:two-point-hellinger-cvar`,
   `cor:balanced-two-point-hellinger`, `bare_jrnl.tex:1097-1108, 1131-1143`)**: the
   unconstrained infimum over `t ∈ ℝ` does not exist (no lower bound and no least element).
3. **Strict undercutting of `[0, L_max]` and `L_max * Ψ_α(ρ)` for `0 < α < 1`
   (`prop:gaussian-mean-hellinger-cvar`, `bare_jrnl.tex:1263, 1811`;
   `thm:two-armed-gaussian-hellinger-cvar`, `bare_jrnl.tex:1333, 1917`)**: the unconstrained
   minimum over `t ∈ ℝ` strictly undercuts both `min_{t ∈ [0, L_max]}` and `L_max * Ψ_α(ρ)`
   both when `ρ > 1` (`L_max * Ψ_α(ρ) = 0`) and in the positive regime `α < ρ < 1`
   (`L_max * Ψ_α(ρ) > 0`).

## Main definitions and results

* `Papers.arxiv_2604_12519.exists_hingeTransform_gt_one_of_lt_zero`,
  `Papers.arxiv_2604_12519.hingeTransform_not_mem_unitInterval_of_neg_t`,
  `Papers.arxiv_2604_12519.hingeBenchmark_not_mem_unitInterval_of_neg_t`: counterexamples to
  `t ∈ ℝ` range claims in `cor:hinge-lower`.
* `Papers.arxiv_2604_12519.balancedHellingerObj_zero_eq_of_le`,
  `Papers.arxiv_2604_12519.balancedHellingerObj_zero_eq_sub_sqrt`,
  `Papers.arxiv_2604_12519.not_bddBelow_balancedHellingerObj_zero`,
  `Papers.arxiv_2604_12519.not_bddBelow_balancedHellingerObj_zero_of_pos`,
  `Papers.arxiv_2604_12519.not_bddBelow_twoPointHellingerObj_zero_of_pos`: proofs that the
  unconstrained `α = 0, Γ_H > 0` minimization diverges to `-∞` and admits no minimum.
* `Papers.arxiv_2604_12519.gaussianMean_unconstrained_min_strictly_lt_psiAlpha`,
  `Papers.arxiv_2604_12519.gaussianMean_unconstrained_min_strictly_lt_positive_psiAlpha`,
  `Papers.arxiv_2604_12519.gaussianBandit_unconstrained_min_strictly_lt_psiAlpha`: explicit
  counterexamples showing the unconstrained `t ∈ ℝ` objective strictly undercuts `[0, L_max]`
  and `L_max * Ψ_α(ρ)` for `0 < α < 1`.

## Source correspondence

* `\label{cor:hinge-lower}` (`bare_jrnl.tex:1021-1031`):
  `exists_hingeTransform_gt_one_of_lt_zero`, `hingeTransform_not_mem_unitInterval_of_neg_t`,
  `hingeBenchmark_not_mem_unitInterval_of_neg_t`.
* `\label{lem:two-point-hellinger-cvar}` and `\label{cor:balanced-two-point-hellinger}`
  (`bare_jrnl.tex:1097-1108, 1131-1143`): `balancedHellingerObj_zero_eq_of_le`,
  `balancedHellingerObj_zero_eq_sub_sqrt`, `not_bddBelow_balancedHellingerObj_zero`,
  `not_bddBelow_balancedHellingerObj_zero_of_pos`,
  `not_bddBelow_twoPointHellingerObj_zero_of_pos`.
* `\label{prop:gaussian-mean-hellinger-cvar}` Eq. A.11 & Step 4 (`bare_jrnl.tex:1263, 1811`):
  `gaussianMeanObj_eq_balancedHellingerObj`,
  `gaussianMean_unconstrained_min_strictly_lt_psiAlpha`,
  `gaussianMean_unconstrained_min_strictly_lt_positive_psiAlpha`.
* `\label{thm:two-armed-gaussian-hellinger-cvar}` Eq. A.12 & Step 4 (`bare_jrnl.tex:1333, 1917`):
  `gaussianBanditObj_eq_balancedHellingerObj`,
  `gaussianBandit_unconstrained_min_strictly_lt_psiAlpha`.
-/

public section

open MeasureTheory ProbabilityTheory Set

namespace Papers.arxiv_2604_12519

/-! ### 1. Unrestricted `t ∈ ℝ` in the Bounded-Hinge Transform and Benchmark -/

section HingeErrata

/-- For every `Lmax > 0` and negative threshold `t < 0`, the bounded loss value `Lmax ∈ [0, Lmax]`
has `hingeTransform Lmax t Lmax > 1`, so `hingeTransform` fails to map into `[0, 1]`. -/
theorem exists_hingeTransform_gt_one_of_lt_zero {Lmax t : ℝ} (hLmax : 0 < Lmax) (ht : t < 0) :
    Lmax ∈ Set.Icc 0 Lmax ∧ 1 < hingeTransform Lmax t Lmax := by
  refine ⟨⟨hLmax.le, le_rfl⟩, ?_⟩
  rw [hingeTransform_def, max_eq_left (by linarith), one_lt_div hLmax]
  linarith

/-- Explicit counterexample at `Lmax = 1`, `ℓ = 1 ∈ [0, 1]`, and `t = -1`:
`hingeTransform 1 (-1) 1 = 2 ∉ [0, 1]`. -/
theorem hingeTransform_not_mem_unitInterval_of_neg_t :
    (1 : ℝ) ∈ Set.Icc (0 : ℝ) 1 ∧
      hingeTransform 1 (-1) 1 = 2 ∧
      hingeTransform 1 (-1) 1 ∉ Set.Icc (0 : ℝ) 1 := by
  have heq : hingeTransform 1 (-1) 1 = 2 := by
    rw [hingeTransform_def]
    norm_num
  refine ⟨⟨zero_le_one, le_rfl⟩, heq, ?_⟩
  rw [heq]
  norm_num

/-- Genuine ISDM counterexample (`μ = twoPointPrior 1 (-1)`, reference `Q = gaussianReal 0 1`,
`Lmax = 1`, constant bounded loss `L _ = 1 ∈ [0, 1]`, `t = -1`):
`hingeBenchmark μ Q 1 L (-1) = 2`, so `hingeBenchmark` lies outside `[0, 1]` and `Bern(b_t)` is
undefined. -/
theorem hingeBenchmark_not_mem_unitInterval_of_neg_t :
    let μ : Measure ℝ := twoPointPrior 1 (-1)
    let Q : Measure ℝ := gaussianReal 0 1
    let L : ℝ × ℝ → ℝ := fun _ ↦ 1
    (∀ p : ℝ × ℝ, L p ∈ Set.Icc (0 : ℝ) 1) ∧
      hingeBenchmark μ Q 1 L (-1) = 2 ∧
      hingeBenchmark μ Q 1 L (-1) ∉ Set.Icc (0 : ℝ) 1 := by
  intro μ Q L
  have heq : hingeBenchmark μ Q 1 L (-1) = 2 := by
    rw [hingeBenchmark_def]
    have hfun : (fun p : ℝ × ℝ ↦ max (L p - (-1)) 0) = fun _ ↦ (2 : ℝ) := by
      ext p
      dsimp [L]
      norm_num
    rw [hfun, integral_const, probReal_univ, one_smul, div_one]
  refine ⟨fun _ ↦ ⟨zero_le_one, le_rfl⟩, heq, ?_⟩
  rw [heq]
  norm_num

end HingeErrata

/-! ### 2. Divergence to `-∞` of the Unconstrained Objective at `α = 0, Γ_H > 0` -/

section ZeroAlphaDivergence

/-- For `Lmax > 0`, `ΓH ≥ 0`, `α = 0`, and `t ≤ Lmax / 2 - Lmax * ΓH`, `balancedHellingerObj`
simplifies to `Lmax / 2 + Lmax * ΓH - 2 * sqrt (Lmax * ΓH) * sqrt (Lmax / 2 - t)`. -/
theorem balancedHellingerObj_zero_eq_of_le {Lmax ΓH t : ℝ} (hLmax : 0 < Lmax) (hΓ : 0 ≤ ΓH)
    (ht : t ≤ Lmax / 2 - Lmax * ΓH) :
    balancedHellingerObj Lmax ΓH 0 t =
      Lmax / 2 + Lmax * ΓH - 2 * Real.sqrt (Lmax * ΓH) * Real.sqrt (Lmax / 2 - t) := by
  have ht' : Lmax * ΓH ≤ Lmax / 2 - t := by linarith
  have h_ge : ΓH ≤ 1 / 2 - t / Lmax := by
    calc ΓH = (Lmax * ΓH) / Lmax := by field_simp [hLmax.ne']
      _ ≤ (Lmax / 2 - t) / Lmax := div_le_div_of_nonneg_right ht' hLmax.le
      _ = 1 / 2 - t / Lmax := by field_simp [hLmax.ne']
  have h0 : 0 ≤ 1 / 2 - t / Lmax := hΓ.trans h_ge
  have hL2 : 0 ≤ Lmax / 2 - t := le_trans (mul_nonneg hLmax.le hΓ) ht'
  have hsqrt_ge : Real.sqrt ΓH ≤ Real.sqrt (1 / 2 - t / Lmax) := Real.sqrt_le_sqrt h_ge
  have hmul_sqrt :
      Lmax * Real.sqrt (1 / 2 - t / Lmax) = Real.sqrt Lmax * Real.sqrt (Lmax / 2 - t) := by
    have hdiv : 1 / 2 - t / Lmax = (Lmax / 2 - t) / Lmax := by field_simp [hLmax.ne']
    have hLsqrt_ne : Real.sqrt Lmax ≠ 0 := Real.sqrt_ne_zero'.mpr hLmax
    rw [hdiv, Real.sqrt_div hL2]
    calc Lmax * (Real.sqrt (Lmax / 2 - t) / Real.sqrt Lmax)
        = Real.sqrt Lmax ^ 2 * (Real.sqrt (Lmax / 2 - t) / Real.sqrt Lmax) := by
          nth_rw 1 [← Real.sq_sqrt hLmax.le]
      _ = Real.sqrt Lmax * Real.sqrt (Lmax / 2 - t) := by
          field_simp [hLsqrt_ne]
  rw [balancedHellingerObj_def, sub_zero, div_one, max_eq_left h0,
    max_eq_left (sub_nonneg.mpr hsqrt_ge)]
  calc t + Lmax * (Real.sqrt (1 / 2 - t / Lmax) - Real.sqrt ΓH) ^ 2
      = t + Lmax * ((Real.sqrt (1 / 2 - t / Lmax)) ^ 2 -
          2 * Real.sqrt (1 / 2 - t / Lmax) * Real.sqrt ΓH + (Real.sqrt ΓH) ^ 2) := by ring
    _ = t + Lmax * (1 / 2 - t / Lmax) -
          2 * (Lmax * Real.sqrt (1 / 2 - t / Lmax)) * Real.sqrt ΓH + Lmax * ΓH := by
        rw [Real.sq_sqrt h0, Real.sq_sqrt hΓ]
        ring
    _ = Lmax / 2 + Lmax * ΓH -
          2 * (Real.sqrt Lmax * Real.sqrt ΓH) * Real.sqrt (Lmax / 2 - t) := by
        rw [hmul_sqrt]
        have htL : t + Lmax * (1 / 2 - t / Lmax) = Lmax / 2 := by
          field_simp [hLmax.ne']
          ring
        linarith [show 2 * (Real.sqrt Lmax * Real.sqrt (Lmax / 2 - t)) * Real.sqrt ΓH =
          2 * (Real.sqrt Lmax * Real.sqrt ΓH) * Real.sqrt (Lmax / 2 - t) by ring]
    _ = Lmax / 2 + Lmax * ΓH - 2 * Real.sqrt (Lmax * ΓH) * Real.sqrt (Lmax / 2 - t) := by
        rw [← Real.sqrt_mul hLmax.le ΓH]

/-- Specialization to `Lmax = 1`, `ΓH = 1 / 4`, `α = 0`, and `t ≤ 0`:
`balancedHellingerObj 1 (1 / 4) 0 t = 3 / 4 - sqrt (1 / 2 - t)`. -/
theorem balancedHellingerObj_zero_eq_sub_sqrt {t : ℝ} (ht : t ≤ 0) :
    balancedHellingerObj 1 (1 / 4) 0 t = 3 / 4 - Real.sqrt (1 / 2 - t) := by
  have h := balancedHellingerObj_zero_eq_of_le (Lmax := 1) (ΓH := 1 / 4) (t := t)
    zero_lt_one (by norm_num) (by linarith)
  have hsqrt : Real.sqrt (1 * (1 / 4 : ℝ)) = 1 / 2 := by
    rw [one_mul, show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  rw [h, hsqrt]
  ring

/-- For every `Lmax > 0`, `ΓH > 0`, and bound `B : ℝ`, there exists `t : ℝ` with
`balancedHellingerObj Lmax ΓH 0 t < B`. -/
theorem exists_balancedHellingerObj_zero_lt_of_pos {Lmax ΓH : ℝ} (hLmax : 0 < Lmax)
    (hΓ : 0 < ΓH) (B : ℝ) :
    ∃ t : ℝ, balancedHellingerObj Lmax ΓH 0 t < B := by
  let c : ℝ := 2 * Real.sqrt (Lmax * ΓH)
  have hc : 0 < c := mul_pos two_pos (Real.sqrt_pos.mpr (mul_pos hLmax hΓ))
  let A : ℝ := Lmax / 2 + Lmax * ΓH
  let s : ℝ := max ((A - B) / c + 1) (Real.sqrt (Lmax * ΓH))
  have hs_ge_sqrt : Real.sqrt (Lmax * ΓH) ≤ s := le_max_right _ _
  have hs_pos : 0 < s := lt_of_lt_of_le (Real.sqrt_pos.mpr (mul_pos hLmax hΓ)) hs_ge_sqrt
  have hs_gt : (A - B) / c < s := lt_of_lt_of_le (lt_add_one _) (le_max_left _ _)
  have hsq : Lmax * ΓH ≤ s ^ 2 := by
    calc Lmax * ΓH = Real.sqrt (Lmax * ΓH) ^ 2 := (Real.sq_sqrt (mul_pos hLmax hΓ).le).symm
      _ ≤ s ^ 2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) hs_ge_sqrt 2
  refine ⟨Lmax / 2 - s ^ 2, ?_⟩
  rw [balancedHellingerObj_zero_eq_of_le hLmax hΓ.le (by linarith),
    show Lmax / 2 - (Lmax / 2 - s ^ 2) = s ^ 2 by ring, Real.sqrt_sq hs_pos.le]
  have hcs : A - B < c * s := (div_lt_iff₀' hc).mp hs_gt
  change A - c * s < B
  linarith

/-- For every `Lmax > 0` and `ΓH > 0`, the unconstrained range of `balancedHellingerObj Lmax ΓH 0`
is not bounded below. -/
theorem not_bddBelow_balancedHellingerObj_zero_of_pos {Lmax ΓH : ℝ} (hLmax : 0 < Lmax)
    (hΓ : 0 < ΓH) :
    ¬ BddBelow (Set.range (balancedHellingerObj Lmax ΓH 0)) := by
  rintro ⟨B, hB⟩
  obtain ⟨t, ht⟩ := exists_balancedHellingerObj_zero_lt_of_pos hLmax hΓ B
  exact not_lt.mpr (hB ⟨t, rfl⟩) ht

/-- For every `Lmax > 0` and `ΓH > 0`, `balancedHellingerObj Lmax ΓH 0` has no least value over
`t ∈ ℝ`. -/
theorem not_exists_isLeast_balancedHellingerObj_zero_of_pos {Lmax ΓH : ℝ} (hLmax : 0 < Lmax)
    (hΓ : 0 < ΓH) :
    ¬ ∃ m : ℝ, IsLeast (Set.range (balancedHellingerObj Lmax ΓH 0)) m := by
  rintro ⟨_, hm⟩
  exact not_bddBelow_balancedHellingerObj_zero_of_pos hLmax hΓ hm.bddBelow

/-- For every `B : ℝ`, there exists `t : ℝ` with `balancedHellingerObj 1 (1 / 4) 0 t < B`. -/
theorem exists_balancedHellingerObj_zero_lt (B : ℝ) :
    ∃ t : ℝ, balancedHellingerObj 1 (1 / 4) 0 t < B := by
  let s : ℝ := max (3 / 4 - B + 1) 1
  have hs1 : 1 ≤ s := le_max_right _ _
  have hs_pos : 0 < s := lt_of_lt_of_le zero_lt_one hs1
  have hsq : 1 ≤ s ^ 2 := by nlinarith
  refine ⟨1 / 2 - s ^ 2, ?_⟩
  rw [balancedHellingerObj_zero_eq_sub_sqrt (by linarith),
    show (1 / 2 - (1 / 2 - s ^ 2) : ℝ) = s ^ 2 by ring, Real.sqrt_sq hs_pos.le]
  have hs_gt : 3 / 4 - B < s := lt_of_lt_of_le (lt_add_one _) (le_max_left _ _)
  linarith

/-- The unconstrained range of `balancedHellingerObj 1 (1 / 4) 0` is not bounded below. -/
theorem not_bddBelow_balancedHellingerObj_zero :
    ¬ BddBelow (Set.range (balancedHellingerObj 1 (1 / 4) 0)) := by
  rintro ⟨B, hB⟩
  obtain ⟨t, ht⟩ := exists_balancedHellingerObj_zero_lt B
  exact not_lt.mpr (hB ⟨t, rfl⟩) ht

/-- The unconstrained range of `balancedHellingerObj 1 (1 / 4) 0` has no least element. -/
theorem not_exists_isLeast_balancedHellingerObj_zero :
    ¬ ∃ t₀ : ℝ, IsLeast (Set.range (balancedHellingerObj 1 (1 / 4) 0)) t₀ := by
  rintro ⟨_, ht₀⟩
  exact not_bddBelow_balancedHellingerObj_zero ht₀.bddBelow

/-- For every `Lmax > 0` and `ΓH > 0`, the unconstrained range of
`twoPointHellingerObj Lmax Lmax ΓH 0` is likewise not bounded below. -/
theorem not_bddBelow_twoPointHellingerObj_zero_of_pos {Lmax ΓH : ℝ} (hLmax : 0 < Lmax)
    (hΓ : 0 < ΓH) :
    ¬ BddBelow (Set.range (twoPointHellingerObj Lmax Lmax ΓH 0)) := by
  have heq : Set.range (twoPointHellingerObj Lmax Lmax ΓH 0) =
      Set.range (balancedHellingerObj Lmax ΓH 0) := by
    ext y
    simp only [Set.mem_range, twoPointHellingerObj_def, balancedHellingerObj_def]
    have hdiv : ∀ t : ℝ, (Lmax / 2 - t) / Lmax = 1 / 2 - t / Lmax := fun t ↦ by
      field_simp [hLmax.ne']
    simp_rw [hdiv]
  rw [heq]
  exact not_bddBelow_balancedHellingerObj_zero_of_pos hLmax hΓ

end ZeroAlphaDivergence

/-! ### 3. Unconstrained Minimization Undercuts `[0, Lmax]` and `Lmax * Ψ_α` for `0 < α < 1` -/

section PositiveAlphaUndercut

/-- Exact identification of the Gaussian mean estimation objective inside the unconstrained
minimization with `balancedHellingerObj (2 * Δ) (2 * n * Δ ^ 2) α t`. -/
lemma gaussianMeanObj_eq_balancedHellingerObj {Δ : ℝ} (hΔ : 0 < Δ) (n : ℕ) (α t : ℝ) :
    t + (2 * Δ) / (1 - α) *
        (max (Real.sqrt (max ((Δ - t) / (2 * Δ)) 0) - Real.sqrt (2 * (n : ℝ)) * Δ) 0) ^ 2 =
      balancedHellingerObj (2 * Δ) (2 * (n : ℝ) * Δ ^ 2) α t := by
  have hsqrt : Real.sqrt (2 * (n : ℝ) * Δ ^ 2) = Real.sqrt (2 * (n : ℝ)) * Δ := by
    rw [Real.sqrt_mul (by positivity), Real.sqrt_sq hΔ.le]
  have hdiv : (Δ - t) / (2 * Δ) = 1 / 2 - t / (2 * Δ) := by
    field_simp [hΔ.ne']
  rw [balancedHellingerObj_def, hsqrt, hdiv]

/-- Exact identification of the two-armed Gaussian bandit objective inside the unconstrained
minimization with `balancedHellingerObj (g * T) (g ^ 2 * T / 2) α t` for `g > 0` and `T > 0`. -/
lemma gaussianBanditObj_eq_balancedHellingerObj {g : ℝ} (hg : 0 < g) {T : ℕ} (hT : 0 < T)
    (α t : ℝ) :
    t + (g * (T : ℝ)) / (1 - α) *
        (max (Real.sqrt (max ((g * (T : ℝ) / 2 - t) / (g * (T : ℝ))) 0) -
          g * Real.sqrt (T : ℝ) / Real.sqrt 2) 0) ^ 2 =
      balancedHellingerObj (g * (T : ℝ)) (g ^ 2 * (T : ℝ) / 2) α t := by
  have hT_pos : (0 : ℝ) < T := Nat.cast_pos.mpr hT
  have hgT_ne : g * (T : ℝ) ≠ 0 := (mul_pos hg hT_pos).ne'
  have hsqrt : Real.sqrt (g ^ 2 * (T : ℝ) / 2) = g * Real.sqrt (T : ℝ) / Real.sqrt 2 := by
    rw [Real.sqrt_div (by positivity), Real.sqrt_mul (sq_nonneg g), Real.sqrt_sq hg.le]
  have hdiv : (g * (T : ℝ) / 2 - t) / (g * (T : ℝ)) = 1 / 2 - t / (g * (T : ℝ)) := by
    field_simp [hgT_ne]
  rw [balancedHellingerObj_def, hsqrt, hdiv]

/-- Rational counterexample for Gaussian mean estimation (`n = 2, Δ = 1 / 2, α = 1 / 2`, so
`Lmax = 1, ΓH = 1, ρ = sqrt 2 > 1`): at `t = -(7 / 2)`, `balancedHellingerObj 1 1 (1 / 2) t`
equals `-(3 / 2)`, strictly below `0 = (2 * Δ) * Ψ_α(2 * sqrt n * Δ)` and the `[0, 1]`
minimum. -/
theorem gaussianMean_unconstrained_min_strictly_lt_psiAlpha :
    balancedHellingerObj 1 1 (1 / 2) (-(7 / 2)) = -(3 / 2) ∧
      (2 * (1 / 2)) * psiAlpha (1 / 2) (2 * Real.sqrt 2 * (1 / 2)) = 0 ∧
      sInf ((balancedHellingerObj 1 1 (1 / 2)) '' Set.Icc 0 1) = 0 ∧
      balancedHellingerObj 1 1 (1 / 2) (-(7 / 2)) <
        sInf ((balancedHellingerObj 1 1 (1 / 2)) '' Set.Icc 0 1) := by
  have hval : balancedHellingerObj 1 1 (1 / 2) (-(7 / 2)) = -(3 / 2) := by
    rw [balancedHellingerObj_def]
    have hinner : max (1 / 2 - (-(7 / 2 : ℝ)) / 1) 0 = 2 ^ 2 := by norm_num
    rw [hinner, Real.sqrt_sq (by norm_num), Real.sqrt_one]
    norm_num
  have hpsi : (2 * (1 / 2)) * psiAlpha (1 / 2) (2 * Real.sqrt 2 * (1 / 2)) = 0 := by
    have hr : (2 * Real.sqrt 2 * (1 / 2) : ℝ) = Real.sqrt 2 := by ring
    rw [hr, psiAlpha_of_one_le (by norm_num) (Real.one_le_sqrt.mpr (by norm_num)), mul_zero]
  have hinf : sInf ((balancedHellingerObj 1 1 (1 / 2)) '' Set.Icc 0 1) = 0 := by
    rw [sInf_balancedHellingerObj 1 zero_lt_one (by norm_num),
      show (2 * (1 : ℝ)) = 2 by norm_num,
      psiAlpha_of_one_le (by norm_num) (Real.one_le_sqrt.mpr (by norm_num)), mul_zero]
  refine ⟨hval, hpsi, hinf, ?_⟩
  linarith

/-- Positive-regime counterexample for Gaussian mean estimation (`n = 1, Δ = 1 / 4, α = 1 / 4`,
where `0 < ρ = 1 / 2 < 1` and `2 * Δ * Ψ_α(ρ) = 1 / 12 > 0`): at `t = -(1 / 4)`,
`balancedHellingerObj (1 / 2) (1 / 8) (1 / 4) (-(1 / 4)) = 1 / 2 - sqrt 2 / 3 < 1 / 12`. -/
theorem gaussianMean_unconstrained_min_strictly_lt_positive_psiAlpha :
    balancedHellingerObj (1 / 2) (1 / 8) (1 / 4) (-(1 / 4)) = 1 / 2 - Real.sqrt 2 / 3 ∧
      (2 * (1 / 4)) * psiAlpha (1 / 4) (2 * Real.sqrt 1 * (1 / 4)) = 1 / 12 ∧
      sInf ((balancedHellingerObj (1 / 2) (1 / 8) (1 / 4)) '' Set.Icc 0 (1 / 2)) = 1 / 12 ∧
      balancedHellingerObj (1 / 2) (1 / 8) (1 / 4) (-(1 / 4)) <
        (2 * (1 / 4)) * psiAlpha (1 / 4) (2 * Real.sqrt 1 * (1 / 4)) := by
  have hsqrt8 : Real.sqrt (1 / 8 : ℝ) = Real.sqrt 2 / 4 := by
    rw [show (1 / 8 : ℝ) = 2 / 4 ^ 2 by norm_num, Real.sqrt_div (by norm_num),
      Real.sqrt_sq (by norm_num)]
  have hsqrt2_lt : Real.sqrt 2 < 4 := by
    have hlt : Real.sqrt 2 < Real.sqrt (4 ^ 2) := Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    rwa [Real.sqrt_sq (by norm_num)] at hlt
  have hval :
      balancedHellingerObj (1 / 2) (1 / 8) (1 / 4) (-(1 / 4)) = 1 / 2 - Real.sqrt 2 / 3 := by
    rw [balancedHellingerObj_def]
    have hinner : max (1 / 2 - (-(1 / 4 : ℝ)) / (1 / 2)) 0 = 1 := by norm_num
    have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    rw [hinner, Real.sqrt_one, hsqrt8, max_eq_left (by linarith)]
    calc -(1 / 4 : ℝ) + (1 / 2) / (1 - 1 / 4) * (1 - Real.sqrt 2 / 4) ^ 2
        = -(1 / 4) + 2 / 3 * (1 - Real.sqrt 2 / 2 + Real.sqrt 2 ^ 2 / 16) := by ring
      _ = 1 / 2 - Real.sqrt 2 / 3 := by rw [hsq2]; ring
  have hpsi : (2 * (1 / 4)) * psiAlpha (1 / 4) (2 * Real.sqrt 1 * (1 / 4)) = 1 / 12 := by
    have hr : (2 * Real.sqrt 1 * (1 / 4) : ℝ) = 1 / 2 := by
      rw [Real.sqrt_one]
      norm_num
    rw [hr, psiAlpha_of_lt_of_le (by norm_num) (by norm_num) (by norm_num)]
    norm_num
  have hinf : sInf ((balancedHellingerObj (1 / 2) (1 / 8) (1 / 4)) '' Set.Icc 0 (1 / 2)) =
      1 / 12 := by
    rw [sInf_balancedHellingerObj (1 / 8) (by norm_num) (by norm_num),
      show (2 * (1 / 8 : ℝ)) = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num),
      psiAlpha_of_lt_of_le (by norm_num) (by norm_num) (by norm_num)]
    norm_num
  have hlt_main : 1 / 2 - Real.sqrt 2 / 3 < 1 / 12 := by
    have hlt_sqrt : (5 / 4 : ℝ) < Real.sqrt 2 := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 5 / 4)]
      exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    linarith
  refine ⟨hval, hpsi, hinf, ?_⟩
  rw [hval, hpsi]
  exact hlt_main

/-- Rational counterexample for two-armed Gaussian bandits (`T = 2, g = 1, α = 1 / 2`, so
`g * T = 2, ΓH = 1, ρ = sqrt 2 > 1`): at `t = -(7 / 2)`, `balancedHellingerObj 2 1 (1 / 2) t`
equals `-(5 / 2)`, strictly below `0 = (g * T) * Ψ_α(g * sqrt T)` and the `[0, 2]` minimum. -/
theorem gaussianBandit_unconstrained_min_strictly_lt_psiAlpha :
    balancedHellingerObj 2 1 (1 / 2) (-(7 / 2)) = -(5 / 2) ∧
      (1 * 2) * psiAlpha (1 / 2) (1 * Real.sqrt 2) = 0 ∧
      sInf ((balancedHellingerObj 2 1 (1 / 2)) '' Set.Icc 0 2) = 0 ∧
      balancedHellingerObj 2 1 (1 / 2) (-(7 / 2)) <
        (1 * 2) * psiAlpha (1 / 2) (1 * Real.sqrt 2) := by
  have hval : balancedHellingerObj 2 1 (1 / 2) (-(7 / 2)) = -(5 / 2) := by
    rw [balancedHellingerObj_def]
    have hinner : max (1 / 2 - (-(7 / 2 : ℝ)) / 2) 0 = (3 / 2) ^ 2 := by norm_num
    rw [hinner, Real.sqrt_sq (by norm_num), Real.sqrt_one]
    norm_num
  have hpsi : (1 * 2) * psiAlpha (1 / 2) (1 * Real.sqrt 2) = 0 := by
    rw [show (1 * Real.sqrt 2 : ℝ) = Real.sqrt 2 by ring,
      psiAlpha_of_one_le (by norm_num) (Real.one_le_sqrt.mpr (by norm_num)), mul_zero]
  have hinf : sInf ((balancedHellingerObj 2 1 (1 / 2)) '' Set.Icc 0 2) = 0 := by
    rw [sInf_balancedHellingerObj 1 (by norm_num) (by norm_num),
      show (2 * (1 : ℝ)) = 2 by norm_num,
      psiAlpha_of_one_le (by norm_num) (Real.one_le_sqrt.mpr (by norm_num)), mul_zero]
  refine ⟨hval, hpsi, hinf, ?_⟩
  linarith

end PositiveAlphaUndercut

end Papers.arxiv_2604_12519
