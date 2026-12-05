module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chiara Cavalagli, Alberto Bemporad, Mario
   Zanon, "Characterization and Computation of Feedback Nash Equilibria in Scalar Discounted
   N-Player Linear Quadratic Games", arXiv:2606.13087 (v1), https://arxiv.org/abs/2606.13087.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_13087.SymmetricPhiAnalysis
public import Mathlib.Basic.Real.Sign

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Symmetric Scalar Discounted LQ Games: Strict Convexity and Root Trichotomy

This module establishes the strict-convexity and root-trichotomy analysis of the characteristic
function `symmPhi` for symmetric scalar discounted $N$-player linear-quadratic games in Lean with
standard axioms:

1. **Positive-domain reduction and calculus**: `symmPhiReduced`, `symmPhiReducedDeriv`,
   `hasDerivAt_symmPhiReduced`, `hasDerivAt_symmPhiReducedDeriv`, and
   `strictMonoOn_symmPhiReducedDeriv`.
2. **Unique active critical point**: `existsUnique_symmPhiReducedCritPt`, `symmPhiCritPt`,
   `symmPhiCritPt_spec`, `symmPhiCritPt_even_mid`, and `symmPhi_crit_strictAnti`.
3. **Exact root trichotomy and analytical verification of Assumption 1**:
   `symmPhi_two_roots_of_crit_pos`, `symmPhi_one_root_of_crit_eq_zero`,
   `symmPhi_no_roots_of_crit_neg`, `assumption_phi_roots_of_strict_bound`, and
   `assumption_phi_roots_not_universal`.

## Main declarations

- `symmPhiReduced`, `symmPhiReducedDeriv`, `hasDerivAt_symmPhiReduced`,
  `strictMonoOn_symmPhiReducedDeriv`: reduced positive-domain characteristic function and its first
  and second derivatives.
- `symmPhiCritPt`, `symmPhiCritPt_spec`, `symmPhiCritPt_even_mid`, `symmPhi_crit_strictAnti`:
  existence, uniqueness, midpoint formula, and strict monotonicity of active critical points.
- `symmPhi_two_roots_of_crit_pos`, `symmPhi_one_root_of_crit_eq_zero`,
  `symmPhi_no_roots_of_crit_neg`: exact root-count trichotomy for $\Phi_p(k) = 0$.
- `assumption_phi_roots_of_strict_bound`, `assumption_phi_roots_not_universal`: analytical proof
  of Assumption 1 under the strict active-pair bound and counterexample showing unconditional
  failure.

## Source correspondence

Anchored to Section 4 (`\label{sec:symmetric_setting}`, Assumption `\ref{ass:phi_roots}` and the
critical-point analysis of Theorem 4.2, unlabelled in `LQ_N_player.tex` lines 285--303) of
`LQ_N_player.tex` (`arXiv:2606.13087v1`).

## Formalization Notes

- **Unconditional Assumption (`\ref{ass:phi_roots}`)**: Stated without parameter hypotheses in
  the preprint, $\Phi_p(k) = 0$ can fail to have real roots when $|a|$ is below the critical
  threshold (`assumption_phi_roots_not_universal` at
  $(N, p, a, \gamma, \sigma_0) = (4, 2, 1, 1, 1)$). Under the strict maximal multiplicity
  condition, Assumption (`\ref{ass:phi_roots}`) holds analytically
  (`assumption_phi_roots_of_strict_bound`).
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2606_13087

/-! ### Analytical proof of Assumption 1 via strict convexity -/

section StrictConvexity

/-- Reduced positive-domain representation of $\mathrm{sign}(a)\Phi_p(-\mathrm{sign}(a)t)$ for
$t > 0$. -/
def symmPhiReduced (N p : ℕ) (a γ σ₀ t : ℝ) : ℝ :=
  ((2 * (N : ℝ) - 2 * (p : ℝ) - 1) * σ₀) / (2 * t) + ((2 * (p : ℝ) - 1) * t) / 2 +
    √(t ^ 2 / 4 + σ₀ / 2 + σ₀ ^ 2 / (4 * t ^ 2) + 1 / γ) - |a|

/-- Definitional identity for `symmPhiReduced`. -/
theorem symmPhiReduced_def (N p : ℕ) (a γ σ₀ t : ℝ) :
    symmPhiReduced N p a γ σ₀ t =
      ((2 * (N : ℝ) - 2 * (p : ℝ) - 1) * σ₀) / (2 * t) + ((2 * (p : ℝ) - 1) * t) / 2 +
        √(t ^ 2 / 4 + σ₀ / 2 + σ₀ ^ 2 / (4 * t ^ 2) + 1 / γ) - |a| :=
  rfl

/-- Square of `Real.sign a` for nonzero `a`. -/
theorem sign_sq_of_ne_zero {a : ℝ} (ha : a ≠ 0) : Real.sign a * Real.sign a = 1 := by
  rcases lt_or_gt_of_ne ha with ha_neg | ha_pos <;> simp [Real.sign_of_neg, Real.sign_of_pos, *]

/-- Product `Real.sign a * a = |a|` for nonzero `a`. -/
theorem sign_mul_self_eq_abs {a : ℝ} (ha : a ≠ 0) : Real.sign a * a = |a| := by
  rcases lt_or_gt_of_ne ha with ha_neg | ha_pos
  · simp [Real.sign_of_neg ha_neg, abs_of_neg ha_neg]
  · simp [Real.sign_of_pos ha_pos, abs_of_pos ha_pos]

/-- Exact relation between `symmPhi` along the active half-line $k = -\mathrm{sign}(a)t$ ($t > 0$)
and `symmPhiReduced`. -/
theorem sign_mul_symmPhi_eq_symmPhiReduced (N p : ℕ) {a γ σ₀ t : ℝ}
    (ha : a ≠ 0) (hγ : 0 < γ) (_hσ₀ : 0 < σ₀) (ht : 0 < t) :
    Real.sign a * symmPhi N p a γ σ₀ (-Real.sign a * t) =
      symmPhiReduced N p a γ σ₀ t := by
  rw [symmPhi_def, symmPhiReduced_def]
  set s : ℝ := Real.sign a
  have hs_sq : s * s = 1 := sign_sq_of_ne_zero ha
  have hsa : s * a = |a| := sign_mul_self_eq_abs ha
  have hkt2 : (-s * t) ^ 2 = t ^ 2 := by
    calc (-s * t) ^ 2 = (s * s) * t ^ 2 := by ring
      _ = t ^ 2 := by rw [hs_sq, one_mul]
  have h2γt : 0 < 2 * γ * t := by positivity
  have hrad :
      γ ^ 2 * ((-s * t) ^ 2 + σ₀) ^ 2 + 4 * γ * (-s * t) ^ 2 =
        (2 * γ * t) ^ 2 * (t ^ 2 / 4 + σ₀ / 2 + σ₀ ^ 2 / (4 * t ^ 2) + 1 / γ) := by
    rw [hkt2]
    field_simp [hγ.ne', ht.ne']
    ring
  have hsqrt :
      √(γ ^ 2 * ((-s * t) ^ 2 + σ₀) ^ 2 + 4 * γ * (-s * t) ^ 2) =
        2 * γ * t * √(t ^ 2 / 4 + σ₀ / 2 + σ₀ ^ 2 / (4 * t ^ 2) + 1 / γ) := by
    rw [hrad, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq h2γt.le]
  have hs_ne : s ≠ 0 := by intro hs0; rw [hs0, mul_zero] at hs_sq; norm_num at hs_sq
  have hden : 2 * γ * (-s * t) ≠ 0 :=
    mul_ne_zero (mul_ne_zero two_ne_zero hγ.ne') (mul_ne_zero (neg_ne_zero.mpr hs_ne) ht.ne')
  have hdiv : ∀ num : ℝ, s * (num / (2 * γ * (-s * t))) = -num / (2 * γ * t) := by
    intro num
    rw [← mul_div_assoc, div_eq_div_iff hden (mul_ne_zero (mul_ne_zero two_ne_zero hγ.ne') ht.ne')]
    ring
  rw [hsqrt, hkt2, hdiv]
  have hakt : 2 * a * γ * (-s * t) = -(2 * |a| * γ * t) := by
    calc 2 * a * γ * (-s * t) = -(2 * (s * a) * γ * t) := by ring
      _ = -(2 * |a| * γ * t) := by rw [hsa]
  rw [hakt]
  field_simp [hγ.ne', ht.ne']
  ring

/-- Sign-flipped form of `sign_mul_symmPhi_eq_symmPhiReduced`: for $a \ne 0$, $\gamma > 0$,
$\sigma_0 > 0$, and $t > 0$,
$\Phi_p(-\mathrm{sign}(a)t)\,\mathrm{sign}(-a) = -\mathrm{symmPhiReduced}(t)$. -/
theorem symmPhi_mul_sign_neg_eq_neg_symmPhiReduced (N p : ℕ) {a γ σ₀ t : ℝ}
    (ha : a ≠ 0) (hγ : 0 < γ) (hσ₀ : 0 < σ₀) (ht : 0 < t) :
    symmPhi N p a γ σ₀ (-Real.sign a * t) * Real.sign (-a) =
      -symmPhiReduced N p a γ σ₀ t := by
  rw [Real.sign_neg, mul_neg, mul_comm, sign_mul_symmPhi_eq_symmPhiReduced N p ha hγ hσ₀ ht]

/-- Evaluation of `symmPhiReduced` at $t = \sqrt{\sigma_0}$ for $\gamma > 0$ and $\sigma_0 > 0$. -/
theorem symmPhiReduced_sqrt_sigma (N p : ℕ) (a : ℝ) {γ σ₀ : ℝ}
    (hγ : 0 < γ) (hσ₀ : 0 < σ₀) :
    symmPhiReduced N p a γ σ₀ (√σ₀) =
      √σ₀ * ((N : ℝ) - 1) + √(σ₀ + 1 / γ) - |a| := by
  rw [symmPhiReduced_def]
  have hs : √σ₀ ^ 2 = σ₀ := Real.sq_sqrt hσ₀.le
  have hsqrt_pos : 0 < √σ₀ := Real.sqrt_pos.mpr hσ₀
  have hrad : √σ₀ ^ 2 / 4 + σ₀ / 2 + σ₀ ^ 2 / (4 * √σ₀ ^ 2) + 1 / γ = σ₀ + 1 / γ := by
    rw [hs]; field_simp [hσ₀.ne']; ring
  rw [hrad]
  have h1 :
      ((2 * (N : ℝ) - 2 * (p : ℝ) - 1) * σ₀) / (2 * √σ₀) + ((2 * (p : ℝ) - 1) * √σ₀) / 2 =
        √σ₀ * ((N : ℝ) - 1) := by
    field_simp [hsqrt_pos.ne']; rw [hs]; ring
  linarith

/-- Step difference of `symmPhiReduced` in $p$ for $t \ne 0$:
$\mathrm{symmPhiReduced}_{p+1}(t) - \mathrm{symmPhiReduced}_p(t) = t - \sigma_0 / t$. -/
theorem symmPhiReduced_succ_sub (N p : ℕ) (a γ σ₀ t : ℝ) (ht : t ≠ 0) :
    symmPhiReduced N (p + 1) a γ σ₀ t - symmPhiReduced N p a γ σ₀ t = t - σ₀ / t := by
  rw [symmPhiReduced_def, symmPhiReduced_def, Nat.cast_add, Nat.cast_one]
  field_simp [ht]
  ring

/-- Hyperbolic inversion symmetry of `symmPhiReduced` for $p \le N$, $\gamma > 0$, $\sigma_0 > 0$,
and $t > 0$. -/
theorem symmPhiReduced_div_eq {N p : ℕ} (hp : p ≤ N) (a : ℝ) {γ σ₀ t : ℝ}
    (_hγ : 0 < γ) (hσ₀ : 0 < σ₀) (ht : 0 < t) :
    symmPhiReduced N p a γ σ₀ (σ₀ / t) = symmPhiReduced N (N - p) a γ σ₀ t := by
  rw [symmPhiReduced_def, symmPhiReduced_def, Nat.cast_sub hp]
  have hrad :
      (σ₀ / t) ^ 2 / 4 + σ₀ / 2 + σ₀ ^ 2 / (4 * (σ₀ / t) ^ 2) + 1 / γ =
        t ^ 2 / 4 + σ₀ / 2 + σ₀ ^ 2 / (4 * t ^ 2) + 1 / γ := by
    field_simp [hσ₀.ne', ht.ne']; ring
  rw [hrad]
  field_simp [hσ₀.ne', ht.ne']
  ring

/-- First derivative of `symmPhiReduced N p a γ σ₀` on $(0, \infty)$. -/
def symmPhiReducedDeriv (N p : ℕ) (σ₀ γ t : ℝ) : ℝ :=
  -((2 * (N : ℝ) - 2 * (p : ℝ) - 1) * σ₀) / (2 * t ^ 2) + (2 * (p : ℝ) - 1) / 2 +
    (t / 2 - σ₀ ^ 2 / (2 * t ^ 3)) /
      (2 * √(t ^ 2 / 4 + σ₀ / 2 + σ₀ ^ 2 / (4 * t ^ 2) + 1 / γ))

/-- Definitional identity for `symmPhiReducedDeriv`. -/
theorem symmPhiReducedDeriv_def (N p : ℕ) (σ₀ γ t : ℝ) :
    symmPhiReducedDeriv N p σ₀ γ t =
      -((2 * (N : ℝ) - 2 * (p : ℝ) - 1) * σ₀) / (2 * t ^ 2) + (2 * (p : ℝ) - 1) / 2 +
        (t / 2 - σ₀ ^ 2 / (2 * t ^ 3)) /
          (2 * √(t ^ 2 / 4 + σ₀ / 2 + σ₀ ^ 2 / (4 * t ^ 2) + 1 / γ)) :=
  rfl

/-- Evaluation of `symmPhiReducedDeriv` at $t = \sqrt{\sigma_0}$:
$g_p'(\sqrt{\sigma_0}) = 2p - N$. -/
theorem symmPhiReducedDeriv_sqrt_sigma (N p : ℕ) {σ₀ γ : ℝ} (_hγ : 0 < γ) (hσ₀ : 0 < σ₀) :
    symmPhiReducedDeriv N p σ₀ γ (√σ₀) = 2 * (p : ℝ) - (N : ℝ) := by
  rw [symmPhiReducedDeriv_def]
  have hs : √σ₀ ^ 2 = σ₀ := Real.sq_sqrt hσ₀.le
  have hsqrt_pos : 0 < √σ₀ := Real.sqrt_pos.mpr hσ₀
  have hnum0 : √σ₀ / 2 - σ₀ ^ 2 / (2 * √σ₀ ^ 3) = 0 := by
    rw [sub_eq_zero, div_eq_div_iff two_ne_zero
      (mul_ne_zero two_ne_zero (pow_ne_zero 3 hsqrt_pos.ne'))]
    calc √σ₀ * (2 * √σ₀ ^ 3) = 2 * (√σ₀ ^ 2) ^ 2 := by ring
      _ = σ₀ ^ 2 * 2 := by rw [hs]; ring
  rw [hnum0, zero_div, add_zero]
  field_simp [hsqrt_pos.ne']
  rw [hs]
  ring

private lemma hasDerivAt_const_div_mul_pow (c d : ℝ) (n : ℕ) {t : ℝ} (hd : d ≠ 0) (ht : t ≠ 0) :
    HasDerivAt (fun x : ℝ ↦ c / (d * x ^ n)) (-(n : ℝ) * c / (d * t ^ (n + 1))) t := by
  have hden : HasDerivAt (fun x : ℝ ↦ d * x ^ n) (d * ((n : ℝ) * t ^ (n - 1))) t :=
    (hasDerivAt_pow n t).const_mul d
  refine ((hasDerivAt_const t c).div hden (mul_ne_zero hd (pow_ne_zero n ht))).congr_deriv ?_
  cases n with
  | zero => simp
  | succ m =>
    simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]
    field_simp [hd, ht]
    ring

private lemma hasDerivAt_radicand (σ₀ γ : ℝ) {t : ℝ} (ht : t ≠ 0) :
    HasDerivAt (fun x : ℝ ↦ x ^ 2 / 4 + σ₀ / 2 + σ₀ ^ 2 / (4 * x ^ 2) + 1 / γ)
      (t / 2 - σ₀ ^ 2 / (2 * t ^ 3)) t := by
  refine (((((hasDerivAt_pow 2 t).div_const 4).add_const (σ₀ / 2)).add
    (hasDerivAt_const_div_mul_pow (σ₀ ^ 2) 4 2 (by norm_num) ht)).add_const
    (1 / γ)).congr_deriv ?_
  ring

/-- Exact first derivative of `symmPhiReduced N p a γ σ₀` at every $t > 0$. -/
theorem hasDerivAt_symmPhiReduced (N p : ℕ) (a : ℝ) {γ σ₀ t : ℝ}
    (hγ : 0 < γ) (hσ₀ : 0 < σ₀) (ht : 0 < t) :
    HasDerivAt (symmPhiReduced N p a γ σ₀) (symmPhiReducedDeriv N p σ₀ γ t) t := by
  set c₁ : ℝ := (2 * (N : ℝ) - 2 * (p : ℝ) - 1) * σ₀
  set c₂ : ℝ := 2 * (p : ℝ) - 1
  have h1 : HasDerivAt (fun x : ℝ ↦ c₁ / (2 * x)) (-c₁ / (2 * t ^ 2)) t := by
    have hfun : (fun x : ℝ ↦ c₁ / (2 * x)) = fun x : ℝ ↦ c₁ / (2 * x ^ 1) := by ext x; simp
    rw [hfun]
    exact (hasDerivAt_const_div_mul_pow c₁ 2 1 two_ne_zero ht.ne').congr_deriv (by ring)
  have h2 : HasDerivAt (fun x : ℝ ↦ c₂ * x / 2) (c₂ / 2) t := by
    have hfun : (fun x : ℝ ↦ c₂ * x / 2) = fun x : ℝ ↦ (c₂ / 2) * x := by ext x; ring
    rw [hfun]
    simpa using (hasDerivAt_id t).const_mul (c₂ / 2)
  let h : ℝ → ℝ := fun x ↦ x ^ 2 / 4 + σ₀ / 2 + σ₀ ^ 2 / (4 * x ^ 2) + 1 / γ
  have hh_pos : 0 < h t := by dsimp only [h]; positivity
  have hsqrt := (hasDerivAt_radicand σ₀ γ ht.ne').sqrt hh_pos.ne'
  have hfun_eq : symmPhiReduced N p a γ σ₀ =
      fun x ↦ c₁ / (2 * x) + c₂ * x / 2 + √(h x) - |a| := rfl
  rw [hfun_eq, symmPhiReducedDeriv_def]
  exact ((h1.add h2).add hsqrt).sub_const |a|

/-- Strict positivity of the second derivative of `symmPhiReduced N p a γ σ₀` on $(0, \infty)$
for $1 \le p \le N - 1$. -/
theorem hasDerivAt_symmPhiReducedDeriv {N p : ℕ} (_hp1 : 1 ≤ p) (hpN : p ≤ N - 1)
    {σ₀ γ t : ℝ} (hγ : 0 < γ) (hσ₀ : 0 < σ₀) (ht : 0 < t) :
    ∃ d2 : ℝ, HasDerivAt (symmPhiReducedDeriv N p σ₀ γ) d2 t ∧ 0 < d2 := by
  set c₁ : ℝ := (2 * (N : ℝ) - 2 * (p : ℝ) - 1) * σ₀
  have hpN' : (p : ℝ) ≤ (N : ℝ) - 1 := by
    have h1 : (p : ℝ) + 1 ≤ N := by exact_mod_cast (by omega : p + 1 ≤ N)
    linarith
  have hc₁_pos : 0 < c₁ := mul_pos (by linarith) hσ₀
  have ht1 : HasDerivAt (fun x : ℝ ↦ -c₁ / (2 * x ^ 2) + (2 * (p : ℝ) - 1) / 2) (c₁ / t ^ 3) t :=
    ((hasDerivAt_const_div_mul_pow (-c₁) 2 2 two_ne_zero ht.ne').add_const _).congr_deriv (by ring)
  let h : ℝ → ℝ := fun x ↦ x ^ 2 / 4 + σ₀ / 2 + σ₀ ^ 2 / (4 * x ^ 2) + 1 / γ
  let hp : ℝ → ℝ := fun x ↦ x / 2 - σ₀ ^ 2 / (2 * x ^ 3)
  let hpp : ℝ := 1 / 2 + 3 * σ₀ ^ 2 / (2 * t ^ 4)
  have ha' : HasDerivAt (fun x : ℝ ↦ x / 2) (1 / 2) t := by
    simpa using (hasDerivAt_id t).div_const 2
  have hhp_deriv : HasDerivAt hp hpp t :=
    (ha'.sub (hasDerivAt_const_div_mul_pow (σ₀ ^ 2) 2 3 two_ne_zero ht.ne')).congr_deriv
      (by dsimp only [hpp]; ring)
  have hh_pos : 0 < h t := by dsimp only [h]; positivity
  have hden_deriv : HasDerivAt (fun x : ℝ ↦ 2 * √(h x)) (hp t / √(h t)) t := by
    refine (((hasDerivAt_radicand σ₀ γ ht.ne').sqrt hh_pos.ne').const_mul 2).congr_deriv ?_
    dsimp only [hp, h]
    field_simp [Real.sqrt_pos.mpr hh_pos]
  have hden_ne : 2 * √(h t) ≠ 0 := (mul_pos two_pos (Real.sqrt_pos.mpr hh_pos)).ne'
  have hquot := hhp_deriv.div hden_deriv hden_ne
  set qd : ℝ := (hpp * (2 * √(h t)) - hp t * (hp t / √(h t))) / (2 * √(h t)) ^ 2
  have hqd_eq :
      qd = (σ₀ / 2 + 1 / γ + 3 * σ₀ ^ 2 / (2 * t ^ 2) + 3 * σ₀ ^ 3 / (2 * t ^ 4) +
        3 * σ₀ ^ 2 / (γ * t ^ 4) + σ₀ ^ 4 / (2 * t ^ 6)) / (4 * h t * √(h t)) := by
    have hs : √(h t) ^ 2 = h t := Real.sq_sqrt hh_pos.le
    have h4 : (2 * √(h t)) ^ 2 = 4 * h t := by
      calc (2 * √(h t)) ^ 2 = 4 * √(h t) ^ 2 := by ring
        _ = 4 * h t := by rw [hs]
    dsimp only [qd]
    rw [h4, div_eq_div_iff (mul_ne_zero (by norm_num) hh_pos.ne')
      (mul_ne_zero (mul_ne_zero (by norm_num) hh_pos.ne') (Real.sqrt_pos.mpr hh_pos).ne')]
    have h1 : (hpp * (2 * √(h t)) - hp t * (hp t / √(h t))) * (4 * h t * √(h t)) =
        4 * h t * (2 * hpp * √(h t) ^ 2 - hp t ^ 2) := by
      field_simp [(Real.sqrt_pos.mpr hh_pos).ne']
    rw [h1, hs]
    dsimp only [hpp, hp, h]
    field_simp [ht.ne', hγ.ne']
    ring
  have hqd_pos : 0 < qd := by
    rw [hqd_eq]
    have hnum_pos :
        0 < σ₀ / 2 + 1 / γ + 3 * σ₀ ^ 2 / (2 * t ^ 2) + 3 * σ₀ ^ 3 / (2 * t ^ 4) +
          3 * σ₀ ^ 2 / (γ * t ^ 4) + σ₀ ^ 4 / (2 * t ^ 6) := by positivity
    exact div_pos hnum_pos (mul_pos (mul_pos (by norm_num) hh_pos) (Real.sqrt_pos.mpr hh_pos))
  have hfun_eq : symmPhiReducedDeriv N p σ₀ γ =
      fun x ↦ (-c₁ / (2 * x ^ 2) + (2 * (p : ℝ) - 1) / 2) + hp x / (2 * √(h x)) := rfl
  refine ⟨c₁ / t ^ 3 + qd, ?_, add_pos (div_pos hc₁_pos (pow_pos ht 3)) hqd_pos⟩
  rw [hfun_eq]
  exact ht1.add hquot

/-- Strict monotonicity of `symmPhiReducedDeriv N p σ₀ γ` on $(0, \infty)$ for
$1 \le p \le N - 1$, $\gamma > 0$, and $\sigma_0 > 0$. -/
theorem strictMonoOn_symmPhiReducedDeriv {N p : ℕ} (hp1 : 1 ≤ p) (hpN : p ≤ N - 1)
    {σ₀ γ : ℝ} (hγ : 0 < γ) (hσ₀ : 0 < σ₀) :
    StrictMonoOn (symmPhiReducedDeriv N p σ₀ γ) (Set.Ioi 0) := by
  refine strictMonoOn_of_deriv_pos (convex_Ioi 0) (fun t ht ↦ ?_) (fun t ht ↦ ?_)
  · exact (hasDerivAt_symmPhiReducedDeriv hp1 hpN hγ hσ₀
      ht).choose_spec.1.continuousAt.continuousWithinAt
  · rw [interior_Ioi] at ht
    obtain ⟨d2, hd2, hd2_pos⟩ := hasDerivAt_symmPhiReducedDeriv hp1 hpN hγ hσ₀ ht
    rwa [hd2.deriv]

private lemma symmPhiReducedDeriv_neg_of_le {N p : ℕ} (hp1 : 1 ≤ p) (hpN : p ≤ N - 1)
    {σ₀ γ t : ℝ} (hγ : 0 < γ) (hσ₀ : 0 < σ₀) (ht_pos : 0 < t) (ht_sqrt : t ≤ √σ₀)
    (ht_bound : t ^ 2 ≤ ((2 * (N : ℝ) - 2 * (p : ℝ) - 1) * σ₀) / (2 * (2 * (p : ℝ) - 1))) :
    symmPhiReducedDeriv N p σ₀ γ t < 0 := by
  rw [symmPhiReducedDeriv_def]
  have hp1' : (1 : ℝ) ≤ p := Nat.one_le_cast.mpr hp1
  have hpN' : (p : ℝ) ≤ (N : ℝ) - 1 := by
    have h1 : (p : ℝ) + 1 ≤ N := by exact_mod_cast (by omega : p + 1 ≤ N)
    linarith
  have hrad_nonpos : t / 2 - σ₀ ^ 2 / (2 * t ^ 3) ≤ 0 := by
    rw [sub_nonpos, div_le_div_iff₀ two_pos (by positivity)]
    have ht4 : t ^ 4 ≤ σ₀ ^ 2 := by
      calc t ^ 4 = (t ^ 2) ^ 2 := by ring
        _ ≤ ((√σ₀) ^ 2) ^ 2 := pow_le_pow_left₀ (sq_nonneg t)
            (pow_le_pow_left₀ ht_pos.le ht_sqrt 2) 2
        _ = σ₀ ^ 2 := by rw [Real.sq_sqrt hσ₀.le]
    linarith
  have hterm3 := div_nonpos_of_nonpos_of_nonneg hrad_nonpos
    (by positivity : 0 ≤ 2 * √(t ^ 2 / 4 + σ₀ / 2 + σ₀ ^ 2 / (4 * t ^ 2) + 1 / γ))
  have h2p_pos : 0 < 2 * (p : ℝ) - 1 := by linarith
  have hmul := mul_le_mul_of_nonneg_left ht_bound (by positivity : 0 ≤ 2 * (2 * (p : ℝ) - 1))
  have hcancel :
      2 * (2 * (p : ℝ) - 1) * (((2 * (N : ℝ) - 2 * (p : ℝ) - 1) * σ₀) / (2 * (2 * (p : ℝ) - 1))) =
        (2 * (N : ℝ) - 2 * (p : ℝ) - 1) * σ₀ := by field_simp [h2p_pos.ne']
  have hterm12 :
      -((2 * (N : ℝ) - 2 * (p : ℝ) - 1) * σ₀) / (2 * t ^ 2) + (2 * (p : ℝ) - 1) / 2 < 0 := by
    rw [← hcancel]
    have ht2_pos : 0 < 2 * t ^ 2 := by positivity
    rw [neg_div, neg_add_lt_iff_lt_add, add_zero, div_lt_div_iff₀ (by norm_num) ht2_pos]
    nlinarith
  linarith

private lemma symmPhiReducedDeriv_pos_of_ge {N p : ℕ} (hp1 : 1 ≤ p) (hpN : p ≤ N - 1)
    {σ₀ γ t : ℝ} (hγ : 0 < γ) (hσ₀ : 0 < σ₀) (ht_sqrt : √σ₀ ≤ t)
    (ht_bound : 2 * ((2 * (N : ℝ) - 2 * (p : ℝ) - 1) * σ₀) / (2 * (p : ℝ) - 1) ≤ t ^ 2) :
    0 < symmPhiReducedDeriv N p σ₀ γ t := by
  rw [symmPhiReducedDeriv_def]
  have ht_pos : 0 < t := (Real.sqrt_pos.mpr hσ₀).trans_le ht_sqrt
  have hp1' : (1 : ℝ) ≤ p := Nat.one_le_cast.mpr hp1
  have hpN' : (p : ℝ) ≤ (N : ℝ) - 1 := by
    have h1 : (p : ℝ) + 1 ≤ N := by exact_mod_cast (by omega : p + 1 ≤ N)
    linarith
  have hrad_nonneg : 0 ≤ t / 2 - σ₀ ^ 2 / (2 * t ^ 3) := by
    rw [sub_nonneg, div_le_div_iff₀ (by positivity) two_pos]
    have ht4 : σ₀ ^ 2 ≤ t ^ 4 := by
      calc σ₀ ^ 2 = ((√σ₀) ^ 2) ^ 2 := by rw [Real.sq_sqrt hσ₀.le]
        _ ≤ (t ^ 2) ^ 2 := pow_le_pow_left₀ (sq_nonneg _)
            (pow_le_pow_left₀ (Real.sqrt_nonneg σ₀) ht_sqrt 2) 2
        _ = t ^ 4 := by ring
    linarith
  have hterm3 := div_nonneg hrad_nonneg
    (by positivity : 0 ≤ 2 * √(t ^ 2 / 4 + σ₀ / 2 + σ₀ ^ 2 / (4 * t ^ 2) + 1 / γ))
  have h2p_pos : 0 < 2 * (p : ℝ) - 1 := by linarith
  have hmul := mul_le_mul_of_nonneg_left ht_bound h2p_pos.le
  have hcancel :
      (2 * (p : ℝ) - 1) * (2 * ((2 * (N : ℝ) - 2 * (p : ℝ) - 1) * σ₀) / (2 * (p : ℝ) - 1)) =
        2 * ((2 * (N : ℝ) - 2 * (p : ℝ) - 1) * σ₀) := by field_simp [h2p_pos.ne']
  have hterm12 :
      0 < -((2 * (N : ℝ) - 2 * (p : ℝ) - 1) * σ₀) / (2 * t ^ 2) + (2 * (p : ℝ) - 1) / 2 := by
    have ht2_pos : 0 < 2 * t ^ 2 := by positivity
    rw [neg_div, lt_neg_add_iff_add_lt, add_zero, div_lt_div_iff₀ ht2_pos (by norm_num)]
    nlinarith
  linarith

/-- Existence and uniqueness of the active critical point $t > 0$ of `symmPhiReducedDeriv` for
$1 \le p \le N - 1$, $\gamma > 0$, and $\sigma_0 > 0$. -/
theorem existsUnique_symmPhiReducedCritPt {N p : ℕ} (hp1 : 1 ≤ p) (hpN : p ≤ N - 1)
    {γ σ₀ : ℝ} (hγ : 0 < γ) (hσ₀ : 0 < σ₀) :
    ∃! t : ℝ, 0 < t ∧ symmPhiReducedDeriv N p σ₀ γ t = 0 := by
  have hp1' : (1 : ℝ) ≤ p := Nat.one_le_cast.mpr hp1
  have hpN' : (p : ℝ) ≤ (N : ℝ) - 1 := by
    have h1 : (p : ℝ) + 1 ≤ N := by exact_mod_cast (by omega : p + 1 ≤ N)
    linarith
  set R₁ : ℝ := ((2 * (N : ℝ) - 2 * (p : ℝ) - 1) * σ₀) / (2 * (2 * (p : ℝ) - 1))
  set R₂ : ℝ := 2 * ((2 * (N : ℝ) - 2 * (p : ℝ) - 1) * σ₀) / (2 * (p : ℝ) - 1)
  have hR₁ : 0 < R₁ := div_pos (mul_pos (by linarith) hσ₀) (by linarith)
  have hR₂ : 0 < R₂ := div_pos (mul_pos two_pos (mul_pos (by linarith) hσ₀)) (by linarith)
  set t₁ : ℝ := min (√σ₀) (√R₁)
  set t₂ : ℝ := max (√σ₀) (√R₂)
  have ht₁_pos : 0 < t₁ := lt_min (Real.sqrt_pos.mpr hσ₀) (Real.sqrt_pos.mpr hR₁)
  have ht₂_pos : 0 < t₂ := lt_max_of_lt_left (Real.sqrt_pos.mpr hσ₀)
  have ht₁_deriv : symmPhiReducedDeriv N p σ₀ γ t₁ < 0 :=
    symmPhiReducedDeriv_neg_of_le hp1 hpN hγ hσ₀ ht₁_pos (min_le_left _ _)
      ((pow_le_pow_left₀ ht₁_pos.le (min_le_right _ _) 2).trans_eq (Real.sq_sqrt hR₁.le))
  have ht₂_deriv : 0 < symmPhiReducedDeriv N p σ₀ γ t₂ :=
    symmPhiReducedDeriv_pos_of_ge hp1 hpN hγ hσ₀ (le_max_left _ _)
      ((Real.sq_sqrt hR₂.le).symm.trans_le
        (pow_le_pow_left₀ (Real.sqrt_nonneg _) (le_max_right _ _) 2))
  have hmono := strictMonoOn_symmPhiReducedDeriv hp1 hpN hγ hσ₀
  have ht₁₂ : t₁ ≤ t₂ := by
    by_contra! hlt
    linarith [hmono ht₂_pos ht₁_pos hlt]
  have hcont : ContinuousOn (symmPhiReducedDeriv N p σ₀ γ) (Set.Icc t₁ t₂) := fun t ht ↦
    (hasDerivAt_symmPhiReducedDeriv hp1 hpN hγ hσ₀
      (ht₁_pos.trans_le ht.1)).choose_spec.1.continuousAt.continuousWithinAt
  obtain ⟨tBar, htBar_mem, htBar_eq⟩ :=
    intermediate_value_Icc ht₁₂ hcont ⟨ht₁_deriv.le, ht₂_deriv.le⟩
  have htBar_pos : 0 < tBar := ht₁_pos.trans_le htBar_mem.1
  exact ⟨tBar, ⟨htBar_pos, htBar_eq⟩, fun t ⟨ht_pos, ht_eq⟩ ↦
    hmono.injOn ht_pos htBar_pos (ht_eq.trans htBar_eq.symm)⟩

/-- Unique active critical point $\bar{k}_p$ of $\Phi_p$ satisfying $k a < 0$ and
$\Phi_p'(\bar{k}_p) = 0$ for $1 \le p \le N - 1$, $a \ne 0$, $\gamma > 0$, and $\sigma_0 > 0$. -/
def symmPhiCritPt (N p : ℕ) (a γ σ₀ : ℝ) : ℝ :=
  if h : 1 ≤ p ∧ p ≤ N - 1 ∧ a ≠ 0 ∧ 0 < γ ∧ 0 < σ₀ then
    -Real.sign a * (existsUnique_symmPhiReducedCritPt h.1 h.2.1 h.2.2.2.1 h.2.2.2.2).exists.choose
  else 0

/-- Positive-halfline witness `tBar > 0` for `symmPhiCritPt N p a γ σ₀ = -Real.sign a * tBar`. -/
theorem symmPhiCritPt_eq_neg_sign_mul {N p : ℕ} (hp1 : 1 ≤ p) (hpN : p ≤ N - 1)
    {a γ σ₀ : ℝ} (ha : a ≠ 0) (hγ : 0 < γ) (hσ₀ : 0 < σ₀) :
    ∃ tBar : ℝ, 0 < tBar ∧ symmPhiReducedDeriv N p σ₀ γ tBar = 0 ∧
      symmPhiCritPt N p a γ σ₀ = -Real.sign a * tBar := by
  have hcond : 1 ≤ p ∧ p ≤ N - 1 ∧ a ≠ 0 ∧ 0 < γ ∧ 0 < σ₀ := ⟨hp1, hpN, ha, hγ, hσ₀⟩
  let tBar := (existsUnique_symmPhiReducedCritPt hp1 hpN hγ hσ₀).exists.choose
  have htBar := (existsUnique_symmPhiReducedCritPt hp1 hpN hγ hσ₀).exists.choose_spec
  exact ⟨tBar, htBar.1, htBar.2, dite_eq_left hcond⟩

private lemma hasDerivAt_symmPhi_of_mul_neg (N p : ℕ) {a γ σ₀ k : ℝ}
    (hγ : 0 < γ) (hσ₀ : 0 < σ₀) (hka : k * a < 0) :
    HasDerivAt (symmPhi N p a γ σ₀)
      (-symmPhiReducedDeriv N p σ₀ γ (-Real.sign a * k)) k := by
  have ha : a ≠ 0 := right_ne_zero_of_mul hka.ne
  let s : ℝ := Real.sign a
  have hs_sq : s * s = 1 := sign_sq_of_ne_zero ha
  have hsa : s * a = |a| := sign_mul_self_eq_abs ha
  have hpos_of : ∀ x : ℝ, x * a < 0 → 0 < -s * x := fun x hx ↦ by
    have h1 : 0 < -(x * a) := neg_pos.mpr hx
    have h2 : (-s * x) * |a| = -(x * a) := by
      calc (-s * x) * |a| = (-s * x) * (s * a) := by rw [hsa]
        _ = (s * s) * -(x * a) := by ring
        _ = -(x * a) := by rw [hs_sq, one_mul]
    nlinarith [abs_pos.mpr ha]
  have hred := hasDerivAt_symmPhiReduced N p a hγ hσ₀ (hpos_of k hka)
  have hlin : HasDerivAt (fun x : ℝ ↦ -s * x) (-s) k := by
    simpa using (hasDerivAt_id k).const_mul (-s)
  have hcomp : HasDerivAt (fun x : ℝ ↦ s * symmPhiReduced N p a γ σ₀ (-s * x))
      (-symmPhiReducedDeriv N p σ₀ γ (-s * k)) k := by
    refine ((hred.comp k hlin).const_mul s).congr_deriv ?_
    calc s * (symmPhiReducedDeriv N p σ₀ γ (-s * k) * -s)
        = (s * s) * -symmPhiReducedDeriv N p σ₀ γ (-s * k) := by ring
      _ = -symmPhiReducedDeriv N p σ₀ γ (-s * k) := by rw [hs_sq, one_mul]
  have hev : (fun x : ℝ ↦ s * symmPhiReduced N p a γ σ₀ (-s * x)) =ᶠ[nhds k]
      symmPhi N p a γ σ₀ := by
    have hopen : IsOpen {x : ℝ | x * a < 0} :=
      isOpen_lt (continuous_id.mul continuous_const) continuous_const
    refine Filter.eventuallyEq_iff_exists_mem.mpr ⟨{x : ℝ | x * a < 0}, hopen.mem_nhds hka, ?_⟩
    intro x hx
    change s * symmPhiReduced N p a γ σ₀ (-s * x) = symmPhi N p a γ σ₀ x
    have hrel := sign_mul_symmPhi_eq_symmPhiReduced N p ha hγ hσ₀ (hpos_of x hx)
    have hxx : -s * (-s * x) = x := by
      calc -s * (-s * x) = (s * s) * x := by ring
        _ = x := by rw [hs_sq, one_mul]
    dsimp only [s] at hrel hxx ⊢
    rw [← hrel, hxx, ← mul_assoc]
    dsimp only [s] at hs_sq
    rw [hs_sq, one_mul]
  exact hcomp.congr_of_eventuallyEq hev.symm

/-- Specification and uniqueness of `symmPhiCritPt`: for $1 \le p \le N - 1$, $a \ne 0$,
$\gamma > 0$, and $\sigma_0 > 0$, `kBar = symmPhiCritPt N p a γ σ₀` satisfies $k a < 0$,
`HasDerivAt (symmPhi N p a γ σ₀) 0 kBar`, `deriv (symmPhi N p a γ σ₀) kBar = 0`, and is the
unique critical point of `symmPhi N p a γ σ₀` on $\{k : k a < 0\}$. -/
theorem symmPhiCritPt_spec {N p : ℕ} (hp1 : 1 ≤ p) (hpN : p ≤ N - 1)
    {a γ σ₀ : ℝ} (ha : a ≠ 0) (hγ : 0 < γ) (hσ₀ : 0 < σ₀) :
    let kBar := symmPhiCritPt N p a γ σ₀
    kBar * a < 0 ∧
      HasDerivAt (symmPhi N p a γ σ₀) 0 kBar ∧
      deriv (symmPhi N p a γ σ₀) kBar = 0 ∧
      ∀ k : ℝ, k * a < 0 → deriv (symmPhi N p a γ σ₀) k = 0 → k = kBar := by
  intro kBar
  obtain ⟨tBar, htBar_pos, htBar_deriv, hkBar_eq⟩ :=
    symmPhiCritPt_eq_neg_sign_mul hp1 hpN ha hγ hσ₀
  have hka_bar : kBar * a < 0 := by
    have h1 : kBar * a = -tBar * |a| := by
      dsimp only [kBar]
      rw [hkBar_eq]
      calc (-Real.sign a * tBar) * a = -tBar * (Real.sign a * a) := by ring
        _ = -tBar * |a| := by rw [sign_mul_self_eq_abs ha]
    nlinarith [abs_pos.mpr ha]
  have hderiv_bar : HasDerivAt (symmPhi N p a γ σ₀) 0 kBar := by
    have h1 := hasDerivAt_symmPhi_of_mul_neg N p hγ hσ₀ hka_bar
    have harg : -Real.sign a * kBar = tBar := by
      dsimp only [kBar]
      rw [hkBar_eq]
      calc -Real.sign a * (-Real.sign a * tBar) = (Real.sign a * Real.sign a) * tBar := by ring
        _ = tBar := by rw [sign_sq_of_ne_zero ha, one_mul]
    rw [harg, htBar_deriv, neg_zero] at h1
    exact h1
  refine ⟨hka_bar, hderiv_bar, hderiv_bar.deriv, fun k hka hk_deriv ↦ ?_⟩
  have h1 := hasDerivAt_symmPhi_of_mul_neg N p hγ hσ₀ hka
  rw [h1.deriv, neg_eq_zero] at hk_deriv
  have ht_pos : 0 < -Real.sign a * k := by
    have h2 : (-Real.sign a * k) * |a| = -(k * a) := by
      calc (-Real.sign a * k) * |a| = (-Real.sign a * k) * (Real.sign a * a) := by
            rw [sign_mul_self_eq_abs ha]
        _ = (Real.sign a * Real.sign a) * -(k * a) := by ring
        _ = -(k * a) := by rw [sign_sq_of_ne_zero ha, one_mul]
    nlinarith [abs_pos.mpr ha]
  have ht_eq : -Real.sign a * k = tBar :=
    (existsUnique_symmPhiReducedCritPt hp1 hpN hγ hσ₀).unique ⟨ht_pos, hk_deriv⟩
      ⟨htBar_pos, htBar_deriv⟩
  calc k = (Real.sign a * Real.sign a) * k := by rw [sign_sq_of_ne_zero ha, one_mul]
    _ = -Real.sign a * (-Real.sign a * k) := by ring
    _ = -Real.sign a * tBar := by rw [ht_eq]
    _ = kBar := hkBar_eq.symm

/-- For even $N = 2m$ ($m \ge 1$) and $p = m$, the active critical point of $\Phi_m$ is
$\bar{k}_m = -\mathrm{sign}(a)\sqrt{\sigma_0}$. -/
theorem symmPhiCritPt_even_mid {m : ℕ} (hm : 1 ≤ m) {a γ σ₀ : ℝ}
    (ha : a ≠ 0) (hγ : 0 < γ) (hσ₀ : 0 < σ₀) :
    symmPhiCritPt (2 * m) m a γ σ₀ = -Real.sign a * √σ₀ := by
  have hpN : m ≤ 2 * m - 1 := by omega
  obtain ⟨tBar, htBar_pos, htBar_deriv, hkBar_eq⟩ :=
    symmPhiCritPt_eq_neg_sign_mul hm hpN ha hγ hσ₀
  have hsqrt_deriv : symmPhiReducedDeriv (2 * m) m σ₀ γ (√σ₀) = 0 := by
    rw [symmPhiReducedDeriv_sqrt_sigma (2 * m) m hγ hσ₀]
    push_cast; ring
  have ht_eq : tBar = √σ₀ :=
    (existsUnique_symmPhiReducedCritPt hm hpN hγ hσ₀).unique ⟨htBar_pos, htBar_deriv⟩
      ⟨Real.sqrt_pos.mpr hσ₀, hsqrt_deriv⟩
  rw [hkBar_eq, ht_eq]

/-- Strict antitonicity of `symmPhiReduced` on $(0, \bar{t}_p]$. -/
theorem strictAntiOn_symmPhiReduced_Ioc {N p : ℕ} (hp1 : 1 ≤ p) (hpN : p ≤ N - 1)
    (a : ℝ) {γ σ₀ tBar : ℝ} (hγ : 0 < γ) (hσ₀ : 0 < σ₀) (htBar_pos : 0 < tBar)
    (htBar_deriv : symmPhiReducedDeriv N p σ₀ γ tBar = 0) :
    StrictAntiOn (symmPhiReduced N p a γ σ₀) (Set.Ioc 0 tBar) := by
  refine strictAntiOn_of_deriv_neg (convex_Ioc 0 tBar) (fun t ht ↦ ?_) (fun t ht ↦ ?_)
  · exact (hasDerivAt_symmPhiReduced N p a hγ hσ₀ ht.1).continuousAt.continuousWithinAt
  · rw [interior_Ioc] at ht
    rw [(hasDerivAt_symmPhiReduced N p a hγ hσ₀ ht.1).deriv, ← htBar_deriv]
    exact strictMonoOn_symmPhiReducedDeriv hp1 hpN hγ hσ₀ ht.1 htBar_pos ht.2

/-- Strict monotonicity of `symmPhiReduced` on $[\bar{t}_p, \infty)$. -/
theorem strictMonoOn_symmPhiReduced_Ici {N p : ℕ} (hp1 : 1 ≤ p) (hpN : p ≤ N - 1)
    (a : ℝ) {γ σ₀ tBar : ℝ} (hγ : 0 < γ) (hσ₀ : 0 < σ₀) (htBar_pos : 0 < tBar)
    (htBar_deriv : symmPhiReducedDeriv N p σ₀ γ tBar = 0) :
    StrictMonoOn (symmPhiReduced N p a γ σ₀) (Set.Ici tBar) := by
  refine strictMonoOn_of_deriv_pos (convex_Ici tBar) (fun t ht ↦ ?_) (fun t ht ↦ ?_)
  · exact (hasDerivAt_symmPhiReduced N p a hγ hσ₀
      (htBar_pos.trans_le ht)).continuousAt.continuousWithinAt
  · rw [interior_Ici] at ht
    rw [(hasDerivAt_symmPhiReduced N p a hγ hσ₀ (htBar_pos.trans ht)).deriv, ← htBar_deriv]
    exact strictMonoOn_symmPhiReducedDeriv hp1 hpN hγ hσ₀ htBar_pos (htBar_pos.trans ht) ht

/-- Unique strict global minimum of `symmPhiReduced` on $(0, \infty)$ at $\bar{t}_p$. -/
theorem symmPhiReduced_crit_strict_min {N p : ℕ} (hp1 : 1 ≤ p) (hpN : p ≤ N - 1)
    (a : ℝ) {γ σ₀ tBar : ℝ} (hγ : 0 < γ) (hσ₀ : 0 < σ₀) (htBar_pos : 0 < tBar)
    (htBar_deriv : symmPhiReducedDeriv N p σ₀ γ tBar = 0)
    {t : ℝ} (ht_pos : 0 < t) (hne : t ≠ tBar) :
    symmPhiReduced N p a γ σ₀ tBar < symmPhiReduced N p a γ σ₀ t := by
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact strictAntiOn_symmPhiReduced_Ioc hp1 hpN a hγ hσ₀ htBar_pos htBar_deriv
      ⟨ht_pos, hlt.le⟩ ⟨htBar_pos, le_rfl⟩ hlt
  · exact strictMonoOn_symmPhiReduced_Ici hp1 hpN a hγ hσ₀ htBar_pos htBar_deriv
      le_rfl hgt.le hgt

/-- Global minimum bound `symmPhiReduced N p a γ σ₀ tBar ≤ symmPhiReduced N p a γ σ₀ t` for
$t > 0$. -/
theorem symmPhiReduced_crit_le {N p : ℕ} (hp1 : 1 ≤ p) (hpN : p ≤ N - 1)
    (a : ℝ) {γ σ₀ tBar : ℝ} (hγ : 0 < γ) (hσ₀ : 0 < σ₀) (htBar_pos : 0 < tBar)
    (htBar_deriv : symmPhiReducedDeriv N p σ₀ γ tBar = 0)
    {t : ℝ} (ht_pos : 0 < t) :
    symmPhiReduced N p a γ σ₀ tBar ≤ symmPhiReduced N p a γ σ₀ t := by
  rcases eq_or_ne t tBar with rfl | hne
  · exact le_rfl
  · exact (symmPhiReduced_crit_strict_min hp1 hpN a hγ hσ₀ htBar_pos htBar_deriv ht_pos hne).le

/-- Strict monotonicity of critical values across $1 \le p < q \le N / 2$:
$\Phi_q(\bar{k}_q)\,\mathrm{sign}(-a) < \Phi_p(\bar{k}_p)\,\mathrm{sign}(-a)$. -/
theorem symmPhi_crit_strictAnti {N p q : ℕ} (hp1 : 1 ≤ p) (hpq : p < q) (hqN : q ≤ N / 2)
    {a γ σ₀ : ℝ} (ha : a ≠ 0) (hγ : 0 < γ) (hσ₀ : 0 < σ₀) :
    symmPhi N q a γ σ₀ (symmPhiCritPt N q a γ σ₀) * Real.sign (-a) <
      symmPhi N p a γ σ₀ (symmPhiCritPt N p a γ σ₀) * Real.sign (-a) := by
  have hpN1 : p ≤ N - 1 := by omega
  have hqN1 : q ≤ N - 1 := by omega
  obtain ⟨tp, htp_pos, htp_deriv, hkp_eq⟩ := symmPhiCritPt_eq_neg_sign_mul hp1 hpN1 ha hγ hσ₀
  obtain ⟨tq, htq_pos, htq_deriv, hkq_eq⟩ :=
    symmPhiCritPt_eq_neg_sign_mul (by omega : 1 ≤ q) hqN1 ha hγ hσ₀
  rw [hkp_eq, hkq_eq,
    symmPhi_mul_sign_neg_eq_neg_symmPhiReduced N p ha hγ hσ₀ htp_pos,
    symmPhi_mul_sign_neg_eq_neg_symmPhiReduced N q ha hγ hσ₀ htq_pos, neg_lt_neg_iff]
  have hsqrt_pos : 0 < √σ₀ := Real.sqrt_pos.mpr hσ₀
  have hq_le : 2 * (q : ℝ) ≤ N := by exact_mod_cast (by omega : 2 * q ≤ N)
  have hderiv_q_sqrt : symmPhiReducedDeriv N q σ₀ γ (√σ₀) ≤ 0 := by
    rw [symmPhiReducedDeriv_sqrt_sigma N q hγ hσ₀]; linarith
  have hsqrt_le_tq : √σ₀ ≤ tq := by
    by_contra! hlt
    linarith [strictMonoOn_symmPhiReducedDeriv (by omega : 1 ≤ q) hqN1 hγ hσ₀ htq_pos hsqrt_pos hlt]
  rcases eq_or_lt_of_le hsqrt_le_tq with hsqrt_eq | hsqrt_lt
  · have h2q : 2 * q = N := by
      have h0 : symmPhiReducedDeriv N q σ₀ γ (√σ₀) = 0 := hsqrt_eq ▸ htq_deriv
      rw [symmPhiReducedDeriv_sqrt_sigma N q hγ hσ₀] at h0
      exact_mod_cast (by linarith : 2 * (q : ℝ) = N)
    have hp_lt : 2 * (p : ℝ) < N := by exact_mod_cast (by omega : 2 * p < N)
    have hderiv_p_sqrt : symmPhiReducedDeriv N p σ₀ γ (√σ₀) < 0 := by
      rw [symmPhiReducedDeriv_sqrt_sigma N p hγ hσ₀]; linarith
    have htp_ne_sqrt : tp ≠ √σ₀ := fun heq ↦ by
      rw [← heq, htp_deriv] at hderiv_p_sqrt; exact lt_irrefl 0 hderiv_p_sqrt
    have hmin_p := symmPhiReduced_crit_strict_min hp1 hpN1 a hγ hσ₀ htp_pos htp_deriv
      hsqrt_pos htp_ne_sqrt.symm
    have hsame : symmPhiReduced N p a γ σ₀ (√σ₀) = symmPhiReduced N q a γ σ₀ tq := by
      rw [← hsqrt_eq, symmPhiReduced_sqrt_sigma N p a hγ hσ₀,
        symmPhiReduced_sqrt_sigma N q a hγ hσ₀]
    linarith
  · have hdiff : symmPhiReduced N p a γ σ₀ tq < symmPhiReduced N q a γ σ₀ tq := by
      have hstep : ∀ k : ℕ, symmPhiReduced N k a γ σ₀ tq <
          symmPhiReduced N (k + 1) a γ σ₀ tq := fun k ↦ by
        have hsub := symmPhiReduced_succ_sub N k a γ σ₀ tq htq_pos.ne'
        have hdiv_lt : σ₀ / tq < tq := by
          rw [div_lt_iff₀ htq_pos]
          calc σ₀ = √σ₀ * √σ₀ := (Real.mul_self_sqrt hσ₀.le).symm
            _ < tq * tq := mul_lt_mul'' hsqrt_lt hsqrt_lt hsqrt_pos.le hsqrt_pos.le
        linarith
      clear hqN hqN1 htq_deriv hkq_eq hderiv_q_sqrt hsqrt_le_tq hq_le
      induction hpq with
      | refl => exact hstep p
      | step _ ih => exact ih.trans (hstep _)
    linarith [symmPhiReduced_crit_le hp1 hpN1 a hγ hσ₀ htp_pos htp_deriv htq_pos]

private lemma exists_symmPhiReduced_pos_left_right {N p : ℕ} (hp1 : 1 ≤ p) (hpN : p ≤ N - 1)
    (a : ℝ) {γ σ₀ tBar : ℝ} (_hγ : 0 < γ) (hσ₀ : 0 < σ₀) (htBar_pos : 0 < tBar) :
    (∃ t_low ∈ Set.Ioo 0 tBar, 0 < symmPhiReduced N p a γ σ₀ t_low) ∧
      (∃ t_high ∈ Set.Ioi tBar, 0 < symmPhiReduced N p a γ σ₀ t_high) := by
  set A : ℝ := (2 * (N : ℝ) - 2 * (p : ℝ) - 1) * σ₀ / 2
  set B : ℝ := (2 * (p : ℝ) - 1) / 2
  have hp1' : (1 : ℝ) ≤ p := Nat.one_le_cast.mpr hp1
  have hpN' : (p : ℝ) ≤ (N : ℝ) - 1 := by
    have h1 : (p : ℝ) + 1 ≤ N := by exact_mod_cast (by omega : p + 1 ≤ N)
    linarith
  have hA : 0 < A := by dsimp only [A]; exact div_pos (mul_pos (by linarith) hσ₀) two_pos
  have hB : 0 < B := by dsimp only [B]; linarith
  have hlb : ∀ t : ℝ, 0 < t → A / t + B * t - |a| ≤ symmPhiReduced N p a γ σ₀ t := fun t _ ↦ by
    rw [symmPhiReduced_def]
    have hid : ((2 * (N : ℝ) - 2 * (p : ℝ) - 1) * σ₀) / (2 * t) +
        ((2 * (p : ℝ) - 1) * t) / 2 = A / t + B * t := by dsimp only [A, B]; ring
    linarith [Real.sqrt_nonneg (t ^ 2 / 4 + σ₀ / 2 + σ₀ ^ 2 / (4 * t ^ 2) + 1 / γ)]
  refine ⟨⟨min (tBar / 2) (A / (|a| + 1)),
      ⟨lt_min (half_pos htBar_pos) (div_pos hA (by positivity)),
        (min_le_left _ _).trans_lt (half_lt_self htBar_pos)⟩, ?_⟩,
      ⟨max (tBar + 1) ((|a| + 1) / B), (lt_add_one tBar).trans_le (le_max_left _ _), ?_⟩⟩
  · set t := min (tBar / 2) (A / (|a| + 1))
    have ht_pos : 0 < t := lt_min (half_pos htBar_pos) (div_pos hA (by positivity))
    have h1 : |a| + 1 ≤ A / t := by
      rw [le_div_iff₀ ht_pos]
      have hm := mul_le_mul_of_nonneg_left (min_le_right (tBar / 2) (A / (|a| + 1)))
        (by positivity : 0 ≤ |a| + 1)
      have hc : (|a| + 1) * (A / (|a| + 1)) = A := by field_simp
      linarith
    linarith [hlb t ht_pos, mul_pos hB ht_pos]
  · set t := max (tBar + 1) ((|a| + 1) / B)
    have ht_pos : 0 < t := htBar_pos.trans ((lt_add_one tBar).trans_le (le_max_left _ _))
    have h1 : |a| + 1 ≤ B * t := by
      have hm := mul_le_mul_of_nonneg_left (le_max_right (tBar + 1) ((|a| + 1) / B)) hB.le
      have hc : B * ((|a| + 1) / B) = |a| + 1 := by field_simp [hB.ne']
      linarith
    linarith [hlb t ht_pos, div_pos hA ht_pos]

/-- Reduction of any nonzero root of `symmPhi N p a γ σ₀` to a positive root of `symmPhiReduced`. -/
theorem symmPhi_nonzero_root_to_reduced {N p : ℕ} (hN : 2 ≤ N) (hp1 : 1 ≤ p)
    (hpN : p ≤ N - 1) {a γ σ₀ k : ℝ} (ha : a ≠ 0) (hγ : 0 < γ) (hσ₀ : 0 < σ₀)
    (hk : k ≠ 0) (hphi : symmPhi N p a γ σ₀ k = 0) :
    0 < -Real.sign a * k ∧ symmPhiReduced N p a γ σ₀ (-Real.sign a * k) = 0 ∧
      k = -Real.sign a * (-Real.sign a * k) := by
  have hka : k * a < 0 := by
    by_contra! hnonneg; exact symmPhi_ne_zero_of_mul_nonneg hN hp1 hpN ha hγ hσ₀ hk hnonneg hphi
  set s : ℝ := Real.sign a
  have hs_sq : s * s = 1 := sign_sq_of_ne_zero ha
  have hsa : s * a = |a| := sign_mul_self_eq_abs ha
  have ht_pos : 0 < -s * k := by
    have h1 : 0 < -(k * a) := neg_pos.mpr hka
    have h2 : (-s * k) * |a| = -(k * a) := by
      calc (-s * k) * |a| = (-s * k) * (s * a) := by rw [hsa]
        _ = (s * s) * -(k * a) := by ring
        _ = -(k * a) := by rw [hs_sq, one_mul]
    nlinarith [abs_pos.mpr ha]
  have hk_eq : k = -s * (-s * k) := by
    calc k = (s * s) * k := by rw [hs_sq, one_mul]
      _ = -s * (-s * k) := by ring
  have hred : symmPhiReduced N p a γ σ₀ (-s * k) = 0 := by
    rw [← sign_mul_symmPhi_eq_symmPhiReduced N p ha hγ hσ₀ ht_pos, ← hk_eq, hphi, mul_zero]
  exact ⟨ht_pos, hred, hk_eq⟩

/-- Root trichotomy (positive critical value): when
$0 < \Phi_p(\bar{k}_p)\,\mathrm{sign}(-a)$, $\Phi_p$ admits exactly two distinct nonzero roots
$k_1 \ne k_2$ (ordered by $|k_1| < |\bar{k}_p| < |k_2|$). -/
theorem symmPhi_two_roots_of_crit_pos {N p : ℕ} (hp1 : 1 ≤ p) (hpN : p ≤ N - 1)
    {a γ σ₀ : ℝ} (ha : a ≠ 0) (hγ : 0 < γ) (hσ₀ : 0 < σ₀)
    (hcrit : 0 < symmPhi N p a γ σ₀ (symmPhiCritPt N p a γ σ₀) * Real.sign (-a)) :
    ∃ k₁ k₂ : ℝ, k₁ ≠ 0 ∧ k₂ ≠ 0 ∧ k₁ ≠ k₂ ∧
      |k₁| < |symmPhiCritPt N p a γ σ₀| ∧ |symmPhiCritPt N p a γ σ₀| < |k₂| ∧
      symmPhi N p a γ σ₀ k₁ = 0 ∧ symmPhi N p a γ σ₀ k₂ = 0 ∧
      ∀ k : ℝ, k ≠ 0 → symmPhi N p a γ σ₀ k = 0 → k = k₁ ∨ k = k₂ := by
  have hN : 2 ≤ N := by omega
  obtain ⟨tBar, htBar_pos, htBar_deriv, hkBar_eq⟩ :=
    symmPhiCritPt_eq_neg_sign_mul hp1 hpN ha hγ hσ₀
  have hred_bar : symmPhiReduced N p a γ σ₀ tBar < 0 := by
    rw [hkBar_eq, symmPhi_mul_sign_neg_eq_neg_symmPhiReduced N p ha hγ hσ₀ htBar_pos] at hcrit
    linarith
  obtain ⟨⟨t_low, ⟨ht_low_pos, ht_low_lt⟩, hred_low⟩, ⟨t_high, ht_high_gt, hred_high⟩⟩ :=
    exists_symmPhiReduced_pos_left_right hp1 hpN a hγ hσ₀ htBar_pos
  have hcont1 : ContinuousOn (symmPhiReduced N p a γ σ₀) (Set.Icc t_low tBar) := fun t ht ↦
    (hasDerivAt_symmPhiReduced N p a hγ hσ₀
      (ht_low_pos.trans_le ht.1)).continuousAt.continuousWithinAt
  have hcont2 : ContinuousOn (symmPhiReduced N p a γ σ₀) (Set.Icc tBar t_high) := fun t ht ↦
    (hasDerivAt_symmPhiReduced N p a hγ hσ₀
      (htBar_pos.trans_le ht.1)).continuousAt.continuousWithinAt
  obtain ⟨r₁, hr₁_mem, hr₁_eq⟩ :=
    intermediate_value_Icc' ht_low_lt.le hcont1 ⟨hred_bar.le, hred_low.le⟩
  obtain ⟨r₂, hr₂_mem, hr₂_eq⟩ :=
    intermediate_value_Icc ht_high_gt.le hcont2 ⟨hred_bar.le, hred_high.le⟩
  have hr₁_pos : 0 < r₁ := ht_low_pos.trans_le hr₁_mem.1
  have hr₁_lt : r₁ < tBar := lt_of_le_of_ne hr₁_mem.2 (fun h ↦ by rw [h] at hr₁_eq; linarith)
  have hr₂_gt : tBar < r₂ := lt_of_le_of_ne hr₂_mem.1 (fun h ↦ by rw [← h] at hr₂_eq; linarith)
  have hr₂_pos : 0 < r₂ := htBar_pos.trans hr₂_gt
  set s : ℝ := Real.sign a
  have hs_abs : |s| = 1 := by
    rcases lt_or_gt_of_ne ha with ha_neg | ha_pos <;>
      simp [s, Real.sign_of_neg, Real.sign_of_pos, *]
  have hs_ne : s ≠ 0 := abs_pos.mp (by rw [hs_abs]; exact zero_lt_one)
  refine ⟨-s * r₁, -s * r₂, mul_ne_zero (neg_ne_zero.mpr hs_ne) hr₁_pos.ne',
    mul_ne_zero (neg_ne_zero.mpr hs_ne) hr₂_pos.ne',
    fun h ↦ by have h' := mul_left_cancel₀ (neg_ne_zero.mpr hs_ne) h; linarith,
    ?_, ?_, ?_, ?_, fun k hk hphi ↦ ?_⟩
  · rw [hkBar_eq, abs_mul, abs_mul, abs_neg, hs_abs, one_mul, one_mul,
      abs_of_pos hr₁_pos, abs_of_pos htBar_pos]
    exact hr₁_lt
  · rw [hkBar_eq, abs_mul, abs_mul, abs_neg, hs_abs, one_mul, one_mul,
      abs_of_pos htBar_pos, abs_of_pos hr₂_pos]
    exact hr₂_gt
  · have hrel := sign_mul_symmPhi_eq_symmPhiReduced N p ha hγ hσ₀ hr₁_pos
    rw [hr₁_eq] at hrel; exact (mul_eq_zero.mp hrel).resolve_left hs_ne
  · have hrel := sign_mul_symmPhi_eq_symmPhiReduced N p ha hγ hσ₀ hr₂_pos
    rw [hr₂_eq] at hrel; exact (mul_eq_zero.mp hrel).resolve_left hs_ne
  · obtain ⟨ht_pos, ht_eq, hk_eq⟩ :=
      symmPhi_nonzero_root_to_reduced hN hp1 hpN ha hγ hσ₀ hk hphi
    rcases le_or_gt (-s * k) tBar with hle | hgt
    · have ht_r₁ : -s * k = r₁ :=
        (strictAntiOn_symmPhiReduced_Ioc hp1 hpN a hγ hσ₀ htBar_pos htBar_deriv).injOn
          ⟨ht_pos, hle⟩ ⟨hr₁_pos, hr₁_lt.le⟩ (ht_eq.trans hr₁_eq.symm)
      exact Or.inl (by rw [hk_eq, ht_r₁])
    · have ht_r₂ : -s * k = r₂ :=
        (strictMonoOn_symmPhiReduced_Ici hp1 hpN a hγ hσ₀ htBar_pos htBar_deriv).injOn
          hgt.le hr₂_gt.le (ht_eq.trans hr₂_eq.symm)
      exact Or.inr (by rw [hk_eq, ht_r₂])

/-- Root trichotomy (tangent critical value): when
$\Phi_p(\bar{k}_p)\,\mathrm{sign}(-a) = 0$, $\bar{k}_p$ is the unique nonzero root of $\Phi_p$. -/
theorem symmPhi_one_root_of_crit_eq_zero {N p : ℕ} (hp1 : 1 ≤ p) (hpN : p ≤ N - 1)
    {a γ σ₀ : ℝ} (ha : a ≠ 0) (hγ : 0 < γ) (hσ₀ : 0 < σ₀)
    (hcrit : symmPhi N p a γ σ₀ (symmPhiCritPt N p a γ σ₀) * Real.sign (-a) = 0) :
    ∀ k : ℝ, k ≠ 0 → (symmPhi N p a γ σ₀ k = 0 ↔ k = symmPhiCritPt N p a γ σ₀) := by
  have hN : 2 ≤ N := by omega
  obtain ⟨tBar, htBar_pos, htBar_deriv, hkBar_eq⟩ :=
    symmPhiCritPt_eq_neg_sign_mul hp1 hpN ha hγ hσ₀
  have hred_bar : symmPhiReduced N p a γ σ₀ tBar = 0 := by
    rw [hkBar_eq, symmPhi_mul_sign_neg_eq_neg_symmPhiReduced N p ha hγ hσ₀ htBar_pos] at hcrit
    linarith
  set s : ℝ := Real.sign a
  have hs_ne : s ≠ 0 := by
    rcases lt_or_gt_of_ne ha with ha_neg | ha_pos <;>
      simp [s, Real.sign_of_neg, Real.sign_of_pos, *]
  intro k hk
  refine ⟨fun hphi ↦ ?_, fun heq ↦ ?_⟩
  · obtain ⟨ht_pos, ht_eq, hk_eq⟩ :=
      symmPhi_nonzero_root_to_reduced hN hp1 hpN ha hγ hσ₀ hk hphi
    have ht_bar : -s * k = tBar := by
      by_contra! hne
      linarith [symmPhiReduced_crit_strict_min hp1 hpN a hγ hσ₀ htBar_pos htBar_deriv ht_pos hne]
    rw [hk_eq, ht_bar, hkBar_eq]
  · rw [heq, hkBar_eq]
    have hrel := sign_mul_symmPhi_eq_symmPhiReduced N p ha hγ hσ₀ htBar_pos
    rw [hred_bar] at hrel; exact (mul_eq_zero.mp hrel).resolve_left hs_ne

/-- Root trichotomy (negative critical value): when
$\Phi_p(\bar{k}_p)\,\mathrm{sign}(-a) < 0$, $\Phi_p$ has no nonzero roots. -/
theorem symmPhi_no_roots_of_crit_neg {N p : ℕ} (hp1 : 1 ≤ p) (hpN : p ≤ N - 1)
    {a γ σ₀ : ℝ} (ha : a ≠ 0) (hγ : 0 < γ) (hσ₀ : 0 < σ₀)
    (hcrit : symmPhi N p a γ σ₀ (symmPhiCritPt N p a γ σ₀) * Real.sign (-a) < 0) :
    ∀ k : ℝ, k ≠ 0 → symmPhi N p a γ σ₀ k ≠ 0 := by
  have hN : 2 ≤ N := by omega
  obtain ⟨tBar, htBar_pos, htBar_deriv, hkBar_eq⟩ :=
    symmPhiCritPt_eq_neg_sign_mul hp1 hpN ha hγ hσ₀
  have hred_bar : 0 < symmPhiReduced N p a γ σ₀ tBar := by
    rw [hkBar_eq, symmPhi_mul_sign_neg_eq_neg_symmPhiReduced N p ha hγ hσ₀ htBar_pos] at hcrit
    linarith
  intro k hk hphi
  obtain ⟨ht_pos, ht_eq, _⟩ :=
    symmPhi_nonzero_root_to_reduced hN hp1 hpN ha hγ hσ₀ hk hphi
  linarith [symmPhiReduced_crit_le hp1 hpN a hγ hσ₀ htBar_pos htBar_deriv ht_pos]

/-- Analytical proof of Assumption 1 (`\ref{ass:phi_roots}`) under the strict maximal
multiplicity bound $\sqrt{\sigma_0}(N - 1) + \sqrt{\sigma_0 + 1/\gamma} < |a|$: for every
$p \in \{1, \dots, N - 1\}$, $\Phi_p(k) = 0$ admits exactly two distinct nonzero roots $k_1 \ne k_2$
with $k_1^2 \ne \sigma_0$ and $k_2^2 \ne \sigma_0$, and when $N$ is even and $p = N / 2$,
$k_2 = \sigma_0 / k_1$ so both roots generate the same family of equilibria. -/
theorem assumption_phi_roots_of_strict_bound {N : ℕ} (hN : 2 ≤ N)
    {a γ σ₀ : ℝ} (ha : a ≠ 0) (hγ : 0 < γ) (hσ₀ : 0 < σ₀)
    (hbound : √σ₀ * ((N : ℝ) - 1) + √(σ₀ + 1 / γ) < |a|) :
    ∀ p ∈ Finset.Icc 1 (N - 1),
      ∃ k₁ k₂ : ℝ, k₁ ≠ 0 ∧ k₂ ≠ 0 ∧ k₁ ≠ k₂ ∧ k₁ ^ 2 ≠ σ₀ ∧ k₂ ^ 2 ≠ σ₀ ∧
        symmPhi N p a γ σ₀ k₁ = 0 ∧ symmPhi N p a γ σ₀ k₂ = 0 ∧
        (∀ k : ℝ, k ≠ 0 → symmPhi N p a γ σ₀ k = 0 → k = k₁ ∨ k = k₂) ∧
        (Even N → p = N / 2 → k₂ = σ₀ / k₁ ∧
          ∀ I : Finset (Fin N), I.card = p →
            symmBranchProfile N σ₀ I k₂ = symmBranchProfile N σ₀ (Finset.univ \ I) k₁) := by
  intro p hp_mem
  obtain ⟨hp1, hpN⟩ := Finset.mem_Icc.mp hp_mem
  obtain ⟨tBar, htBar_pos, htBar_deriv, hkBar_eq⟩ :=
    symmPhiCritPt_eq_neg_sign_mul hp1 hpN ha hγ hσ₀
  have hsqrt_pos : 0 < √σ₀ := Real.sqrt_pos.mpr hσ₀
  have hred_sqrt : symmPhiReduced N p a γ σ₀ (√σ₀) < 0 := by
    rw [symmPhiReduced_sqrt_sigma N p a hγ hσ₀]; linarith
  have hred_bar : symmPhiReduced N p a γ σ₀ tBar < 0 :=
    (symmPhiReduced_crit_le hp1 hpN a hγ hσ₀ htBar_pos htBar_deriv hsqrt_pos).trans_lt hred_sqrt
  have hcrit : 0 < symmPhi N p a γ σ₀ (symmPhiCritPt N p a γ σ₀) * Real.sign (-a) := by
    rw [hkBar_eq, symmPhi_mul_sign_neg_eq_neg_symmPhiReduced N p ha hγ hσ₀ htBar_pos]; linarith
  obtain ⟨k₁, k₂, hk₁_ne, hk₂_ne, hk₁₂, _, _, hk₁_phi, hk₂_phi, hk_uniq⟩ :=
    symmPhi_two_roots_of_crit_pos hp1 hpN ha hγ hσ₀ hcrit
  have hsq_ne : ∀ k : ℝ, k ≠ 0 → symmPhi N p a γ σ₀ k = 0 → k ^ 2 ≠ σ₀ := by
    intro k hk hphi hsq
    obtain ⟨ht_pos, ht_eq, _⟩ :=
      symmPhi_nonzero_root_to_reduced hN hp1 hpN ha hγ hσ₀ hk hphi
    have ht_sq : (-Real.sign a * k) ^ 2 = √σ₀ ^ 2 := by
      calc (-Real.sign a * k) ^ 2 = (Real.sign a * Real.sign a) * k ^ 2 := by ring
        _ = σ₀ := by rw [sign_sq_of_ne_zero ha, one_mul, hsq]
        _ = √σ₀ ^ 2 := (Real.sq_sqrt hσ₀.le).symm
    rw [(sq_eq_sq₀ ht_pos.le hsqrt_pos.le).mp ht_sq] at ht_eq; linarith
  refine ⟨k₁, k₂, hk₁_ne, hk₂_ne, hk₁₂, hsq_ne k₁ hk₁_ne hk₁_phi, hsq_ne k₂ hk₂_ne hk₂_phi,
    hk₁_phi, hk₂_phi, hk_uniq, fun heven hpmid ↦ ?_⟩
  have hNp : N - p = p := by obtain ⟨m, rfl⟩ := even_iff_two_dvd.mp heven; omega
  have hdiv_ne : σ₀ / k₁ ≠ 0 := div_ne_zero hσ₀.ne' hk₁_ne
  have hdiv_phi : symmPhi N p a γ σ₀ (σ₀ / k₁) = 0 := by
    rw [symmPhi_div_eq (by omega : p ≤ N) a hγ hσ₀ hk₁_ne, hNp, hk₁_phi]
  have hdiv_ne_k₁ : σ₀ / k₁ ≠ k₁ := fun heq ↦ hsq_ne k₁ hk₁_ne hk₁_phi <| by
    calc k₁ ^ 2 = k₁ * k₁ := by ring
      _ = k₁ * (σ₀ / k₁) := by rw [heq]
      _ = σ₀ := mul_div_cancel₀ σ₀ hk₁_ne
  have hk₂_eq : k₂ = σ₀ / k₁ :=
    ((hk_uniq (σ₀ / k₁) hdiv_ne hdiv_phi).resolve_left hdiv_ne_k₁).symm
  refine ⟨hk₂_eq, fun I _ ↦ ?_⟩
  rw [hk₂_eq, ← symmBranchProfile_compl N hσ₀.ne' (Finset.univ \ I) k₁,
    Finset.sdiff_sdiff_eq_self (Finset.subset_univ I)]

/-- Counterexample refuting unconditional Assumption 1 (`\ref{ass:phi_roots}`): for
$(N, p, a, \gamma, \sigma_0) = (4, 2, 1, 1, 1)$, $\Phi_2(k) = 0$ has no nonzero real roots. -/
theorem assumption_phi_roots_not_universal :
    ∀ k : ℝ, k ≠ 0 → symmPhi 4 2 1 1 1 k ≠ 0 := by
  intro k hk hzero
  rw [symmPhi_def, div_eq_zero_iff] at hzero
  rcases hzero with hnum | hden
  · push_cast at hnum
    nlinarith [sq_nonneg (k + 1 / 3),
      Real.sqrt_nonneg ((1 : ℝ) ^ 2 * (k ^ 2 + 1) ^ 2 + 4 * 1 * k ^ 2)]
  · exact absurd hden (mul_ne_zero (by norm_num) hk)

end StrictConvexity

end Papers.arxiv_2606_13087
