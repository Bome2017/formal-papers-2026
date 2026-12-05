module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Domingos S. P. Salazar, "A Bessel-zero
   obstruction to hyperbolic complete monotonicity of noncentral chi-square densities",
   arXiv:2606.22066, https://arxiv.org/abs/2606.22066. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import «Papers».arxiv_2606_22066.SmallUAsymptotics


/-!
# Bessel-Zero Obstruction to Hyperbolic Complete Monotonicity of Noncentral Chi-Square Densities

This module completes the proof of the main theorem (`\label{thm:main}`), its two probabilistic
corollaries (`\label{cor:noncentral-chi-square}` and `\label{cor:poisson-mixture-not-hcm}`), and
the Laguerre-polynomial obstruction (`Remark 1` in Section 5) of Domingos S. P. Salazar,
*A Bessel-zero obstruction to hyperbolic complete monotonicity of noncentral chi-square densities*
(`arXiv:2606.22066`).

## Main declarations (in `namespace Papers.«arxiv-2606.22066»`)

* `not_isHyperbolicallyCompletelyMonotone_zeroOneF1GammaPDFReal`,
  `isHyperbolicallyCompletelyMonotone_zeroOneF1GammaPDFReal_iff`:
  Theorem 1 (`\label{thm:main}`), proving that for `a, b > 0` and `θ ≥ 0`, the `₀F₁`-gamma
  deformation density `p_{a, b, θ}` is hyperbolically completely monotone (HCM) if and only if
  `θ = 0`.
* `noncentralChiSquaredPDFReal_besselI_eq_zeroOneF1GammaPDFReal`,
  `isHyperbolicallyCompletelyMonotone_noncentralChiSquaredPDFReal_iff`,
  `isHyperbolicallyCompletelyMonotone_noncentralChiSquaredPDFReal_real_iff`:
  Corollary 1 (`\label{cor:noncentral-chi-square}`), proving that for `μ > 0` and `λ ≥ 0`, the
  noncentral chi-square density `χ_{μ, λ}` is HCM if and only if `λ = 0`.
* `poisson_gamma_mixture_not_hcm`: Corollary 2 (`\label{cor:poisson-mixture-not-hcm}`), showing
  that fixed-rate Poisson shape-mixtures of HCM gamma densities fail to be HCM whenever `θ > 0`.
* `exists_genLaguerre_eval_neg`,
  `exists_small_u_hyperbolicProd_deriv_sign_violation`: Remark 1 (Laguerre-polynomial form of the
  obstruction), establishing that for every `a > 0` and `θ > 0`, there exists `n ≥ 1` with
  `L_n^{(a-1)}(θ) < 0` and an explicit violation of the `n`-th HCM derivative sign at every
  `w > 2` for all sufficiently small `u > 0`.

## Source correspondence

* `article.tex` (`arXiv:2606.22066`):
  - `\label{thm:main}`, `\label{sec:proof-main}`:
    `not_isHyperbolicallyCompletelyMonotone_zeroOneF1GammaPDFReal`,
    `isHyperbolicallyCompletelyMonotone_zeroOneF1GammaPDFReal_iff`.
  - `\label{cor:noncentral-chi-square}`:
    `noncentralChiSquaredPDFReal_besselI_eq_zeroOneF1GammaPDFReal`,
    `isHyperbolicallyCompletelyMonotone_noncentralChiSquaredPDFReal_iff`,
    `isHyperbolicallyCompletelyMonotone_noncentralChiSquaredPDFReal_real_iff`.
  - `\label{cor:poisson-mixture-not-hcm}`: `poisson_gamma_mixture_not_hcm`.
  - Section 5 Remark 1 (Laguerre-polynomial form of the obstruction):
    `exists_genLaguerre_eval_neg`, `exists_small_u_hyperbolicProd_deriv_sign_violation`.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Real Set
open scoped NNReal Nat

namespace Papers.arxiv_2606_22066

/-! ### Main Theorem (`\label{thm:main}`) -/

/-- **Bessel-zero obstruction for positive `₀F₁`-gamma deformations** (`\label{thm:main}`,
`\label{sec:proof-main}`): for every `a, b, θ > 0`, the deformed gamma density
`zeroOneF1GammaPDFReal a b θ` is not hyperbolically completely monotone. -/
theorem not_isHyperbolicallyCompletelyMonotone_zeroOneF1GammaPDFReal {a b θ : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hθ : 0 < θ) :
    ¬ TauCeti.IsHyperbolicallyCompletelyMonotone (zeroOneF1GammaPDFReal a b θ) := by
  intro hhcm
  obtain ⟨t₀, ht₀_pos, hzero⟩ := exists_pos_zero_signedBellGenerator ha hb hθ
  have hsum := hasSum_neg_one_pow_completeBellPoly_bellObstructionSeq ha hb hθ t₀
  rw [hzero] at hsum
  have hterm_nonneg : ∀ n : ℕ,
      0 ≤ (-1 : ℝ) ^ n * completeBellPoly n (bellObstructionSeq a b θ) *
        (t₀ ^ n / (n ! : ℝ)) := by
    intro n
    cases n with
    | zero => simp
    | succ k =>
      have hbell := neg_one_pow_mul_completeBellPoly_nonneg_of_hcm ha hb hθ hhcm (Nat.succ_pos k)
      have hpow : 0 ≤ t₀ ^ (k + 1) / ((k + 1)! : ℝ) := by positivity
      exact mul_nonneg hbell hpow
  have hpos :
      0 < ∑' n : ℕ,
        (-1 : ℝ) ^ n * completeBellPoly n (bellObstructionSeq a b θ) *
          (t₀ ^ n / (n ! : ℝ)) :=
    hsum.summable.tsum_pos hterm_nonneg 0 (by simp)
  linarith [hsum.tsum_eq]

/-- **Bessel-zero obstruction for `₀F₁`-gamma deformations** (`\label{thm:main}`):
for `a, b > 0` and `θ ≥ 0`, `p_{a, b, θ}` is hyperbolically completely monotone if and only if
`θ = 0`. -/
theorem isHyperbolicallyCompletelyMonotone_zeroOneF1GammaPDFReal_iff {a b θ : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hθ : 0 ≤ θ) :
    TauCeti.IsHyperbolicallyCompletelyMonotone (zeroOneF1GammaPDFReal a b θ) ↔ θ = 0 := by
  constructor
  · intro hhcm
    by_contra hne
    exact not_isHyperbolicallyCompletelyMonotone_zeroOneF1GammaPDFReal
      ha hb (lt_of_le_of_ne hθ (Ne.symm hne)) hhcm
  · rintro rfl
    exact isHyperbolicallyCompletelyMonotone_zeroOneF1GammaPDFReal_zero ha hb

/-! ### Corollaries (`\label{cor:noncentral-chi-square}`, `\label{cor:poisson-mixture-not-hcm}`) -/

/-- Closed-form modified-Bessel identity linking the `I_{μ/2 - 1}` formula of `χ_{μ, λ}(x)`
to `p_{μ/2, 1/2, λ/2}(x)` for `μ > 0`, `λ > 0`, and `x > 0`
(`\label{cor:noncentral-chi-square}`). -/
theorem noncentralChiSquaredPDFReal_besselI_eq_zeroOneF1GammaPDFReal {μ : ℝ} (hμ : 0 < μ)
    {l : ℝ≥0} (hl : 0 < l) {x : ℝ} (hx : 0 < x) :
    (1 / 2 : ℝ) * Real.exp (-(x + l) / 2) * (x / l) ^ (μ / 4 - 1 / 2) *
        Real.besselI (μ / 2 - 1) (Real.sqrt ((l : ℝ) * x)) =
      zeroOneF1GammaPDFReal (μ / 2) (1 / 2) ((l : ℝ) / 2) x := by
  rw [← TauCeti.Probability.noncentralChiSquaredPDFReal_eq_besselI hμ.le hl hx,
    noncentralChiSquaredPDFReal_eq_zeroOneF1GammaPDFReal hμ l x]

/-- **Noncentral chi-square HCM range** (`\label{cor:noncentral-chi-square}`):
for degrees of freedom `μ > 0` and noncentrality `l : ℝ≥0`, the noncentral chi-square density
`TauCeti.Probability.noncentralChiSquaredPDFReal μ l` is hyperbolically completely monotone if and
only if `l = 0`. -/
theorem isHyperbolicallyCompletelyMonotone_noncentralChiSquaredPDFReal_iff {μ : ℝ}
    (hμ : 0 < μ) (l : ℝ≥0) :
    TauCeti.IsHyperbolicallyCompletelyMonotone
      (TauCeti.Probability.noncentralChiSquaredPDFReal μ l) ↔ l = 0 := by
  have heq :
      TauCeti.Probability.noncentralChiSquaredPDFReal μ l =
        zeroOneF1GammaPDFReal (μ / 2) (1 / 2) ((l : ℝ) / 2) :=
    funext (noncentralChiSquaredPDFReal_eq_zeroOneF1GammaPDFReal hμ l)
  rw [heq, isHyperbolicallyCompletelyMonotone_zeroOneF1GammaPDFReal_iff
    (half_pos hμ) one_half_pos (div_nonneg l.coe_nonneg (by norm_num))]
  constructor
  · intro hhalf
    have hcoe : (l : ℝ) = 0 := by linarith
    exact NNReal.eq hcoe
  · rintro rfl
    simp

/-- **Noncentral chi-square HCM range on real parameters** (`\label{cor:noncentral-chi-square}`):
for `μ > 0` and real `lam ≥ 0`, `χ_{μ, lam}` is hyperbolically completely monotone if and only if
`lam = 0`. -/
theorem isHyperbolicallyCompletelyMonotone_noncentralChiSquaredPDFReal_real_iff {μ lam : ℝ}
    (hμ : 0 < μ) (hlam : 0 ≤ lam) :
    TauCeti.IsHyperbolicallyCompletelyMonotone
      (TauCeti.Probability.noncentralChiSquaredPDFReal μ ⟨lam, hlam⟩) ↔ lam = 0 := by
  rw [isHyperbolicallyCompletelyMonotone_noncentralChiSquaredPDFReal_iff hμ ⟨lam, hlam⟩]
  exact ⟨fun h ↦ congrArg NNReal.toReal h, fun h ↦ NNReal.eq h⟩

/-- **Poisson shape-mixtures of gamma densities need not be HCM**
(`\label{cor:poisson-mixture-not-hcm}`): for every `a, b, θ > 0`, each summand `γ_{a + m, b}` is
hyperbolically completely monotone and `p_{a, b, θ}` is their convergent `Poisson(θ)` mixture on
`(0, ∞)`, yet `p_{a, b, θ}` is not hyperbolically completely monotone. -/
theorem poisson_gamma_mixture_not_hcm {a b θ : ℝ} (ha : 0 < a) (hb : 0 < b) (hθ : 0 < θ) :
    (∀ m : ℕ, TauCeti.IsHyperbolicallyCompletelyMonotone
      (ProbabilityTheory.gammaPDFReal (a + m) b)) ∧
    (∀ x : ℝ, 0 < x →
      zeroOneF1GammaPDFReal a b θ x =
        Real.exp (-θ) *
          ∑' m : ℕ, (θ ^ m / (m ! : ℝ)) * ProbabilityTheory.gammaPDFReal (a + m) b x) ∧
    ¬ TauCeti.IsHyperbolicallyCompletelyMonotone (zeroOneF1GammaPDFReal a b θ) :=
  ⟨fun _ ↦ isHyperbolicallyCompletelyMonotone_gammaPDFReal (by positivity) hb,
   fun _ hx ↦ zeroOneF1GammaPDFReal_eq_tsum_poisson_gamma ha hb hx,
   not_isHyperbolicallyCompletelyMonotone_zeroOneF1GammaPDFReal ha hb hθ⟩

/-! ### Laguerre-polynomial form of the obstruction (Section 5, Remark 1) -/

private lemma ascPochhammer_eval_pos_of_pos {a : ℝ} (ha : 0 < a) (n : ℕ) :
    0 < (ascPochhammer ℝ n).eval a := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [ascPochhammer_succ_eval]
    have hk : 0 < a + (k : ℝ) := by positivity
    exact mul_pos ih hk

/-- **Laguerre sign obstruction** (Section 5, Remark 1): for every `a > 0` and `θ > 0`, there
exists an index `n ≥ 1` for which the generalized Laguerre polynomial satisfies
`L_n^{(a - 1)}(θ) < 0`. -/
theorem exists_genLaguerre_eval_neg {a θ : ℝ} (ha : 0 < a) (hθ : 0 < θ) :
    ∃ n : ℕ, 1 ≤ n ∧ (Polynomial.genLaguerre ℝ (a - 1) n).eval θ < 0 := by
  by_contra hall
  push Not at hall
  have hbell_nonneg : ∀ n : ℕ, 1 ≤ n →
      0 ≤ (-1 : ℝ) ^ n * completeBellPoly n (bellObstructionSeq a 1 θ) := by
    intro n hn
    rw [neg_one_pow_completeBellPoly_eq_genLaguerre ha zero_lt_one hθ n, one_pow, mul_one]
    have hpoch : 0 < (ascPochhammer ℝ n).eval a := ascPochhammer_eval_pos_of_pos ha n
    have hlag : 0 ≤ (Polynomial.genLaguerre ℝ (a - 1) n).eval θ := hall n hn
    positivity
  obtain ⟨t₀, ht₀_pos, hzero⟩ := exists_pos_zero_signedBellGenerator ha zero_lt_one hθ
  have hsum := hasSum_neg_one_pow_completeBellPoly_bellObstructionSeq ha zero_lt_one hθ t₀
  rw [hzero] at hsum
  have hterm_nonneg : ∀ n : ℕ,
      0 ≤ (-1 : ℝ) ^ n * completeBellPoly n (bellObstructionSeq a 1 θ) *
        (t₀ ^ n / (n ! : ℝ)) := by
    intro n
    cases n with
    | zero => simp
    | succ k =>
      have hbell := hbell_nonneg (k + 1) (Nat.succ_pos k)
      have hpow : 0 ≤ t₀ ^ (k + 1) / ((k + 1)! : ℝ) := by positivity
      exact mul_nonneg hbell hpow
  have hpos :
      0 < ∑' n : ℕ,
        (-1 : ℝ) ^ n * completeBellPoly n (bellObstructionSeq a 1 θ) *
          (t₀ ^ n / (n ! : ℝ)) :=
    hsum.summable.tsum_pos hterm_nonneg 0 (by simp)
  linarith [hsum.tsum_eq]

/-- **Finite-order small-`u` HCM derivative violation** (Section 5, Remark 1): for every
`a, b, θ > 0` and every `w > 2`, there exist an index `n ≥ 1` and a threshold `u₀ > 0` such that
`(-1)^n (d^n / dw^n) H_u(w) < 0` for all `0 < u < u₀`. -/
theorem exists_small_u_hyperbolicProd_deriv_sign_violation {a b θ : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hθ : 0 < θ) {w : ℝ} (hw : 2 < w) :
    ∃ n : ℕ, 1 ≤ n ∧ ∃ u₀ : ℝ, 0 < u₀ ∧ ∀ u : ℝ, 0 < u → u < u₀ →
      (-1 : ℝ) ^ n *
        iteratedDeriv n (TauCeti.hyperbolicProd (zeroOneF1GammaPDFReal a b θ) u) w < 0 := by
  obtain ⟨n, hn, hlag_neg⟩ := exists_genLaguerre_eval_neg ha hθ
  have hpoch : 0 < (ascPochhammer ℝ n).eval a := ascPochhammer_eval_pos_of_pos ha n
  let B_val : ℝ := (-1 : ℝ) ^ n * completeBellPoly n (bellObstructionSeq a b θ)
  have hB_neg : B_val < 0 := by
    dsimp only [B_val]
    rw [neg_one_pow_completeBellPoly_eq_genLaguerre ha hb hθ n]
    have hfac : 0 < (n ! : ℝ) * b ^ n / (ascPochhammer ℝ n).eval a := by positivity
    exact mul_neg_of_pos_of_neg hfac hlag_neg
  have hB_pos : 0 < -B_val := neg_pos.mpr hB_neg
  obtain ⟨u₁, hu₁, C, hC, hasymp⟩ :=
    exists_uniform_bound_iteratedDeriv_hyperbolicProd_div ha hb hθ hn (α := w) (β := w) hw le_rfl
  let u₀ : ℝ := min u₁ ((-B_val) / (C + 1))
  have hu₀ : 0 < u₀ := lt_min hu₁ (by positivity)
  refine ⟨n, hn, u₀, hu₀, fun u hu hu_lt ↦ ?_⟩
  have hu_lt₁ : u < u₁ := lt_of_lt_of_le hu_lt (min_le_left _ _)
  have hu_le₂ : u ≤ (-B_val) / (C + 1) := le_trans hu_lt.le (min_le_right _ _)
  have hbound := hasymp u w hu hu_lt₁ le_rfl le_rfl
  have habs_signed :
      |(-1 : ℝ) ^ n *
          (iteratedDeriv n (TauCeti.hyperbolicProd (zeroOneF1GammaPDFReal a b θ) u) w /
            TauCeti.hyperbolicProd (zeroOneF1GammaPDFReal a b θ) u w) -
        u ^ n * B_val| ≤ C * u ^ (n + 1) := by
    have heq :
        (-1 : ℝ) ^ n *
            (iteratedDeriv n (TauCeti.hyperbolicProd (zeroOneF1GammaPDFReal a b θ) u) w /
              TauCeti.hyperbolicProd (zeroOneF1GammaPDFReal a b θ) u w) -
          u ^ n * B_val =
        (-1 : ℝ) ^ n *
          (iteratedDeriv n (TauCeti.hyperbolicProd (zeroOneF1GammaPDFReal a b θ) u) w /
            TauCeti.hyperbolicProd (zeroOneF1GammaPDFReal a b θ) u w -
            u ^ n * completeBellPoly n (bellObstructionSeq a b θ)) := by
      dsimp only [B_val]
      ring
    rw [heq, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
    exact hbound
  have hupper :
      (-1 : ℝ) ^ n *
        (iteratedDeriv n (TauCeti.hyperbolicProd (zeroOneF1GammaPDFReal a b θ) u) w /
          TauCeti.hyperbolicProd (zeroOneF1GammaPDFReal a b θ) u w) ≤
      u ^ n * B_val + C * u ^ (n + 1) := by
    linarith [(abs_le.mp habs_signed).2]
  have hC1 : C < C + 1 := lt_add_one C
  have hCu : C * u < -B_val := by
    calc C * u ≤ C * ((-B_val) / (C + 1)) := by gcongr
      _ < (C + 1) * ((-B_val) / (C + 1)) := by gcongr
      _ = -B_val := by field_simp [show C + 1 ≠ 0 by linarith]
  have hupow_pos : 0 < u ^ n := pow_pos hu n
  have hneg_rhs : u ^ n * B_val + C * u ^ (n + 1) < 0 := by
    have hfac : u ^ n * B_val + C * u ^ (n + 1) = u ^ n * (B_val + C * u) := by
      rw [pow_succ]; ring
    rw [hfac]
    exact mul_neg_of_pos_of_neg hupow_pos (by linarith)
  have hquot_neg :
      (-1 : ℝ) ^ n *
        (iteratedDeriv n (TauCeti.hyperbolicProd (zeroOneF1GammaPDFReal a b θ) u) w /
          TauCeti.hyperbolicProd (zeroOneF1GammaPDFReal a b θ) u w) < 0 :=
    lt_of_le_of_lt hupper hneg_rhs
  have hH_pos : 0 < TauCeti.hyperbolicProd (zeroOneF1GammaPDFReal a b θ) u w := by
    rw [TauCeti.hyperbolicProd_def]
    have hvw : 0 < TauCeti.hyperbolicFactor w := TauCeti.hyperbolicFactor_pos hw.le
    exact mul_pos (zeroOneF1GammaPDFReal_pos ha hb hθ.le (mul_pos hu hvw))
      (zeroOneF1GammaPDFReal_pos ha hb hθ.le (div_pos hu hvw))
  have hmul_eq :
      (-1 : ℝ) ^ n *
        iteratedDeriv n (TauCeti.hyperbolicProd (zeroOneF1GammaPDFReal a b θ) u) w =
      ((-1 : ℝ) ^ n *
        (iteratedDeriv n (TauCeti.hyperbolicProd (zeroOneF1GammaPDFReal a b θ) u) w /
          TauCeti.hyperbolicProd (zeroOneF1GammaPDFReal a b θ) u w)) *
        TauCeti.hyperbolicProd (zeroOneF1GammaPDFReal a b θ) u w := by
    field_simp [hH_pos.ne']
  rw [hmul_eq]
  exact mul_neg_of_neg_of_pos hquot_neg hH_pos

/-! ### Intended-domain concrete witness checks -/

/-- Non-degenerate intended-domain witness: the noncentral chi-square density with `μ = 2`
degrees of freedom and noncentrality `λ = 2` (`a = 1, b = 1/2, θ = 1`) integrates to `1` on
`(0, ∞)` and is not hyperbolically completely monotone, whereas the central density (`λ = 0`) is
hyperbolically completely monotone. -/
theorem noncentralChiSquared_two_witness :
    (∫ x in Set.Ioi (0 : ℝ),
        TauCeti.Probability.noncentralChiSquaredPDFReal 2 2 x = 1) ∧
    ¬ TauCeti.IsHyperbolicallyCompletelyMonotone
        (TauCeti.Probability.noncentralChiSquaredPDFReal 2 2) ∧
    TauCeti.IsHyperbolicallyCompletelyMonotone
      (TauCeti.Probability.noncentralChiSquaredPDFReal 2 0) := by
  refine ⟨?_, ?_, ?_⟩
  · have heq :
        TauCeti.Probability.noncentralChiSquaredPDFReal 2 2 =
          zeroOneF1GammaPDFReal 1 (1 / 2) 1 := by
      ext x
      simpa using noncentralChiSquaredPDFReal_eq_zeroOneF1GammaPDFReal
        (by norm_num : (0 : ℝ) < 2) 2 x
    rw [heq]
    exact integral_Ioi_zeroOneF1GammaPDFReal_eq_one zero_lt_one one_half_pos zero_le_one
  · intro hhcm
    have h0 := (isHyperbolicallyCompletelyMonotone_noncentralChiSquaredPDFReal_iff
      (by norm_num : (0 : ℝ) < 2) 2).mp hhcm
    norm_num at h0
  · exact (isHyperbolicallyCompletelyMonotone_noncentralChiSquaredPDFReal_iff
      (by norm_num : (0 : ℝ) < 2) 0).mpr rfl

end Papers.arxiv_2606_22066

end
