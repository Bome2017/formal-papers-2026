module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michel Planat, Patrick Solé, "Second-Level
   Concavity of the Riemann Ξ Kernel", arXiv:2608.19160, https://arxiv.org/abs/2608.19160.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.SpecialFunctions.OrdinaryHypergeometric
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2608_19160.ThetaElliptic

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Sqrt
import TauCeti.Analysis.SpecialFunctions.EllipticIntegral.Hypergeometric
import TauCeti.Analysis.SpecialFunctions.EllipticIntegral.ModulusDerivative
import TauCeti.Analysis.SpecialFunctions.OrdinaryHypergeometric

/-!
# Log-Concavity and Log-Convexity of Complete Elliptic Ratios

This module establishes the analytical convexity properties of the two normalized elliptic ratios
on $(0, 1)$:

- $\rho(m) = X(m) / (m K(m))$: hypergeometric representation, sharp linear bound
  $\rho(m) < \frac{1}{2} - \frac{m}{16}$, Riccati differential equation, and an elementary proof
  that $\log \rho$ is strictly concave on $(0, 1)$.
- $\sigma(m) = X(m) / m$: integral representation
  $\sigma(m) = \int_0^{\pi/2} \cos^2 \theta / \sqrt{1 - m \sin^2 \theta}\,\mathrm{d}\theta$,
  strict positivity of $\sigma'$, and strict log-convexity of $\sigma$ on $(0, 1)$ via
  Cauchy–Schwarz.

All proofs rely solely on standard Lean axioms.
-/

public section

namespace Papers.arxiv_2608_19160

open Filter Set Topology MeasureTheory
open scoped Real

/-! ### 1. Normalized Elliptic Ratios $\rho$ and $\sigma$ -/

/-- The normalized elliptic ratio $\rho(m) = X(m) / (m K(m))$. -/
noncomputable def ellipticRho (m : ℝ) : ℝ := ellipticX m / (m * ellipticK m)

/-- Definitional expansion of `ellipticRho`. -/
theorem ellipticRho_def (m : ℝ) : ellipticRho m = ellipticX m / (m * ellipticK m) := by rfl

/-- The second elliptic ratio $\sigma(m) = X(m) / m$. -/
noncomputable def ellipticSigma (m : ℝ) : ℝ := ellipticX m / m

/-- Definitional expansion of `ellipticSigma`. -/
theorem ellipticSigma_def (m : ℝ) : ellipticSigma m = ellipticX m / m := by rfl

/-- `ellipticRho` is strictly positive on $(0, 1)$. -/
theorem ellipticRho_pos {m : ℝ} (hm : m ∈ Set.Ioo 0 1) : 0 < ellipticRho m := by
  rw [ellipticRho_def]; exact div_pos (ellipticX_pos hm) (mul_pos hm.1 (ellipticK_pos hm))

/-- `ellipticRho` is smooth on $(0, 1)$. -/
theorem contDiffOn_ellipticRho : ContDiffOn ℝ ⊤ ellipticRho (Set.Ioo 0 1) := by
  rw [show ellipticRho = fun m ↦ ellipticX m / (m * ellipticK m) from funext ellipticRho_def]
  exact contDiffOn_ellipticX.div (contDiffOn_id.mul contDiffOn_ellipticK)
    fun m hm ↦ (mul_pos hm.1 (ellipticK_pos hm)).ne'

/-- `ellipticSigma` is strictly positive on $(0, 1)$. -/
theorem ellipticSigma_pos {m : ℝ} (hm : m ∈ Set.Ioo 0 1) : 0 < ellipticSigma m := by
  rw [ellipticSigma_def]; exact div_pos (ellipticX_pos hm) hm.1

/-- `ellipticSigma` is smooth on $(0, 1)$. -/
theorem contDiffOn_ellipticSigma : ContDiffOn ℝ ⊤ ellipticSigma (Set.Ioo 0 1) := by
  rw [show ellipticSigma = fun m ↦ ellipticX m / m from funext ellipticSigma_def]
  exact contDiffOn_ellipticX.div contDiffOn_id fun _ hm ↦ hm.1.ne'

/-! ### 2. Hypergeometric Formula and Riccati Proof of Strict Log-Concavity of $\rho$ -/

private lemma poch_one (n : ℕ) : (ascPochhammer ℝ n).eval (1 : ℝ) = (n.factorial : ℝ) := by
  induction n with
  | zero => simp
  | succ n ih => rw [ascPochhammer_succ_eval, ih, Nat.factorial_succ, Nat.cast_mul]; push_cast; ring

private lemma poch_two (n : ℕ) :
    (ascPochhammer ℝ n).eval (2 : ℝ) = ((n + 1 : ℕ) : ℝ) * (n.factorial : ℝ) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [ascPochhammer_succ_eval, ih, Nat.factorial_succ, Nat.cast_mul]; push_cast; ring

private lemma poch_half_pos (n : ℕ) : 0 < (ascPochhammer ℝ n).eval (1 / 2 : ℝ) := by
  induction n with
  | zero => simp
  | succ n ih => rw [ascPochhammer_succ_eval]; positivity

private lemma poch_neg_half (n : ℕ) :
    (ascPochhammer ℝ n).eval (-(1 / 2 : ℝ)) =
      -(ascPochhammer ℝ n).eval (1 / 2 : ℝ) / (2 * (n : ℝ) - 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [ascPochhammer_succ_eval, ascPochhammer_succ_eval, ih]
    have h1 : 2 * (n : ℝ) - 1 ≠ 0 := by
      cases n with
      | zero => norm_num
      | succ k => push_cast; linarith
    have h2 : 2 * ((n : ℝ) + 1) - 1 ≠ 0 := by linarith
    push_cast; field_simp [h1, h2]; ring

private noncomputable def hypCoeff (n : ℕ) : ℝ :=
  ((n.factorial : ℝ)⁻¹ * (ascPochhammer ℝ n).eval (1 / 2 : ℝ) *
    (ascPochhammer ℝ n).eval (1 / 2 : ℝ) * ((ascPochhammer ℝ n).eval (1 : ℝ))⁻¹)

private lemma hypCoeff_pos (n : ℕ) : 0 < hypCoeff n := by
  dsimp only [hypCoeff]; rw [poch_one]; positivity [poch_half_pos n, Nat.factorial_pos n]

private lemma hypCoeff_zero : hypCoeff 0 = 1 := by simp [hypCoeff]

private lemma hypCoeff_succ (n : ℕ) :
    hypCoeff (n + 1) = hypCoeff n * ((2 * (n : ℝ) + 1) ^ 2 / (4 * ((n : ℝ) + 1) ^ 2)) := by
  dsimp only [hypCoeff]
  rw [ascPochhammer_succ_eval, ascPochhammer_succ_eval, poch_one,
    Nat.factorial_succ, Nat.cast_mul]
  have hf : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  have hn1 : (n : ℝ) + 1 ≠ 0 := by positivity
  push_cast; field_simp [hf, hn1]; ring

private lemma summable_hypSeries (a b c : ℝ) {m : ℝ} (hm : m ∈ Set.Ioo 0 1) :
    Summable fun n : ℕ ↦
      ((n.factorial : ℝ)⁻¹ * (ascPochhammer ℝ n).eval a * (ascPochhammer ℝ n).eval b *
        ((ascPochhammer ℝ n).eval c)⁻¹) * m ^ n := by
  have hmem : m ∈ Metric.eball (0 : ℝ) (ordinaryHypergeometricSeries ℝ a b c).radius := by
    rw [Metric.mem_eball, edist_zero_right]
    refine lt_of_lt_of_le ?_ (TauCeti.one_le_radius_ordinaryHypergeometricSeries (𝔸 := ℝ) a b c)
    rw [Real.eNorm_eq_ofReal hm.1.le]
    exact ENNReal.ofReal_lt_one.mpr hm.2
  refine ((ordinaryHypergeometricSeries ℝ a b c).summable hmem).congr fun n ↦ ?_
  rw [ordinaryHypergeometricSeries_apply_eq, smul_eq_mul]

private lemma ellipticK_eq_tsum {m : ℝ} (hm : m ∈ Set.Ioo 0 1) :
    (2 / Real.pi) * ellipticK m = ∑' n : ℕ, hypCoeff n * m ^ n := by
  have hk2 : Real.sqrt m ^ 2 < 1 := by rw [Real.sq_sqrt hm.1.le]; exact hm.2
  rw [ellipticK_def, TauCeti.Real.legendreK_eq_ordinaryHypergeometric hk2, Real.sq_sqrt hm.1.le,
    ordinaryHypergeometric_eq_tsum]
  field_simp [Real.pi_ne_zero]
  exact tsum_congr fun n ↦ by dsimp only [hypCoeff]; rw [smul_eq_mul, div_eq_mul_inv, mul_inv]; ring

private lemma ellipticX_eq_tsum {m : ℝ} (hm : m ∈ Set.Ioo 0 1) :
    (2 / Real.pi) * ellipticX m = m * ∑' n : ℕ, (hypCoeff n / (2 * ((n : ℝ) + 1))) * m ^ n := by
  have hk2 : Real.sqrt m ^ 2 < 1 := by rw [Real.sq_sqrt hm.1.le]; exact hm.2
  have hK : (2 / Real.pi) * ellipticK m = ∑' n : ℕ, hypCoeff n * m ^ n := ellipticK_eq_tsum hm
  have hE : (2 / Real.pi) * ellipticE m =
      ∑' n : ℕ, (-hypCoeff n / (2 * (n : ℝ) - 1)) * m ^ n := by
    rw [ellipticE_def, TauCeti.Real.legendreEc_eq_ordinaryHypergeometric hk2, Real.sq_sqrt hm.1.le,
      ordinaryHypergeometric_eq_tsum]
    field_simp [Real.pi_ne_zero]
    refine tsum_congr fun n ↦ ?_
    rw [smul_eq_mul, poch_neg_half]; dsimp only [hypCoeff]; rw [div_eq_mul_inv, mul_inv]; ring
  have hsK : Summable fun n : ℕ ↦ hypCoeff n * m ^ n := summable_hypSeries (1 / 2) (1 / 2) 1 hm
  have hsE : Summable fun n : ℕ ↦ (-hypCoeff n / (2 * (n : ℝ) - 1)) * m ^ n := by
    refine (summable_hypSeries (-(1 / 2)) (1 / 2) 1 hm).congr fun n ↦ ?_
    rw [poch_neg_half]; dsimp only [hypCoeff]; ring
  have hsub : (2 / Real.pi) * ellipticX m =
      (∑' n : ℕ, (-hypCoeff n / (2 * (n : ℝ) - 1) - hypCoeff n) * m ^ n) +
        m * ∑' n : ℕ, hypCoeff n * m ^ n := by
    have h1 : (2 / Real.pi) * ellipticX m =
        (2 / Real.pi) * ellipticE m - (2 / Real.pi) * ellipticK m +
          m * ((2 / Real.pi) * ellipticK m) := by rw [ellipticX_def]; ring
    rw [h1, hE, hK, ← hsE.tsum_sub hsK]
    congr 1; exact tsum_congr fun n ↦ by ring
  have hsSub : Summable fun n : ℕ ↦ (-hypCoeff n / (2 * (n : ℝ) - 1) - hypCoeff n) * m ^ n :=
    (hsE.sub hsK).congr fun n ↦ by ring
  have hsSub1 : Summable fun n : ℕ ↦
      (-hypCoeff (n + 1) / (2 * ((n + 1 : ℕ) : ℝ) - 1) - hypCoeff (n + 1)) * m ^ (n + 1) :=
    hsSub.comp_injective Nat.succ_injective
  rw [hsub, hsSub.tsum_eq_zero_add, show (-hypCoeff 0 / (2 * ((0 : ℕ) : ℝ) - 1) - hypCoeff 0) *
      m ^ 0 = 0 by norm_num [hypCoeff_zero], zero_add, ← tsum_mul_left,
    ← hsSub1.tsum_add (hsK.mul_left m), ← tsum_mul_left]
  refine tsum_congr fun n ↦ ?_
  rw [hypCoeff_succ, pow_succ]
  have h2n1 : 2 * ((n : ℝ) + 1) - 1 ≠ 0 := by linarith
  have hn1 : (n : ℝ) + 1 ≠ 0 := by positivity
  push_cast; field_simp [h2n1, hn1]; ring

/-- Hypergeometric ratio formula:
$$\rho(m) = \frac{1}{2} \frac{{}_2F_1(\tfrac{1}{2}, \tfrac{1}{2}; 2; m)}
{{}_2F_1(\tfrac{1}{2}, \tfrac{1}{2}; 1; m)}.$$ -/
theorem ellipticRho_eq_hypergeometric {m : ℝ} (hm : m ∈ Set.Ioo 0 1) :
    ellipticRho m =
      (1 / 2 : ℝ) * ordinaryHypergeometric (1 / 2 : ℝ) (1 / 2) 2 m /
        ordinaryHypergeometric (1 / 2 : ℝ) (1 / 2) 1 m := by
  have h2F1_2 : (1 / 2 : ℝ) * ordinaryHypergeometric (1 / 2 : ℝ) (1 / 2) 2 m =
      ∑' n : ℕ, (hypCoeff n / (2 * ((n : ℝ) + 1))) * m ^ n := by
    rw [ordinaryHypergeometric_eq_tsum, ← tsum_mul_left]
    refine tsum_congr fun n ↦ ?_
    rw [smul_eq_mul, poch_two]; dsimp only [hypCoeff]; rw [poch_one]
    have hf : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
    have hn1 : (n : ℝ) + 1 ≠ 0 := by positivity
    push_cast; field_simp [hf, hn1]
  have h2F1_1 : ordinaryHypergeometric (1 / 2 : ℝ) (1 / 2) 1 m = (2 / Real.pi) * ellipticK m := by
    rw [ellipticK_eq_tsum hm, ordinaryHypergeometric_eq_tsum]
    exact tsum_congr fun n ↦ by dsimp only [hypCoeff]; rw [smul_eq_mul]
  rw [h2F1_2, h2F1_1, ellipticRho_def]
  have hX := ellipticX_eq_tsum hm
  have hKpos := (ellipticK_pos hm).ne'
  field_simp [hm.1.ne', hKpos, Real.pi_ne_zero] at hX ⊢
  linarith

/-- Sharp linear upper bound $\rho(m) < \frac{1}{2} - \frac{m}{16}$ on $(0, 1)$. -/
theorem ellipticRho_lt_half_sub_div_sixteen {m : ℝ} (hm : m ∈ Set.Ioo 0 1) :
    ellipticRho m < 1 / 2 - m / 16 := by
  have hsK : Summable fun n : ℕ ↦ hypCoeff n * m ^ n := summable_hypSeries (1 / 2) (1 / 2) 1 hm
  have hsX : Summable fun n : ℕ ↦ (hypCoeff n / (2 * ((n : ℝ) + 1))) * m ^ n := by
    refine ((summable_hypSeries (1 / 2) (1 / 2) 2 hm).mul_left (1 / 2)).congr fun n ↦ ?_
    rw [poch_two]; dsimp only [hypCoeff]; rw [poch_one]
    have hf : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
    have hn1 : (n : ℝ) + 1 ≠ 0 := by positivity
    push_cast; field_simp [hf, hn1]
  have hs1 : Summable fun n : ℕ ↦
      (1 / 2) * (hypCoeff n * m ^ n) - hypCoeff n / (2 * ((n : ℝ) + 1)) * m ^ n :=
    (hsK.mul_left (1 / 2)).sub hsX
  have hs1_shift : Summable fun n : ℕ ↦
      (1 / 2) * (hypCoeff (n + 1) * m ^ (n + 1)) -
        hypCoeff (n + 1) / (2 * (((n + 1 : ℕ) : ℝ) + 1)) * m ^ (n + 1) :=
    hs1.comp_injective Nat.succ_injective
  have hterm_eq : ∀ n : ℕ,
      ((1 / 2) * (hypCoeff (n + 1) * m ^ (n + 1)) -
          hypCoeff (n + 1) / (2 * (((n + 1 : ℕ) : ℝ) + 1)) * m ^ (n + 1)) -
        (m / 16) * (hypCoeff n * m ^ n) =
      hypCoeff n * ((n : ℝ) * (7 * (n : ℝ) + 5) /
        (16 * ((n : ℝ) + 1) * ((n : ℝ) + 2))) * m ^ (n + 1) := fun n ↦ by
    rw [hypCoeff_succ, pow_succ]
    have hn1 : (n : ℝ) + 1 ≠ 0 := by positivity
    have hn2 : (n : ℝ) + 2 ≠ 0 := by positivity
    push_cast; field_simp [hn1, hn2]; ring
  have hdiff : (1 / 2 - m / 16) * ((2 / Real.pi) * ellipticK m) -
      (2 / Real.pi) * (ellipticX m / m) =
      ∑' n : ℕ, hypCoeff n * ((n : ℝ) * (7 * (n : ℝ) + 5) /
        (16 * ((n : ℝ) + 1) * ((n : ℝ) + 2))) * m ^ (n + 1) := by
    have hXm : (2 / Real.pi) * (ellipticX m / m) =
        ∑' n : ℕ, (hypCoeff n / (2 * ((n : ℝ) + 1))) * m ^ n := by
      have h := ellipticX_eq_tsum hm; field_simp [hm.1.ne'] at h ⊢; linarith
    rw [ellipticK_eq_tsum hm, hXm, sub_mul, sub_right_comm, ← tsum_mul_left, ← tsum_mul_left,
      ← (hsK.mul_left (1 / 2)).tsum_sub hsX, hs1.tsum_eq_zero_add,
      show (1 / 2) * (hypCoeff 0 * m ^ 0) - hypCoeff 0 / (2 * (((0 : ℕ) : ℝ) + 1)) * m ^ 0 = 0
        from by norm_num [hypCoeff_zero], zero_add,
      ← hs1_shift.tsum_sub (hsK.mul_left (m / 16))]
    exact tsum_congr hterm_eq
  have hsPos : Summable fun n : ℕ ↦ hypCoeff n * ((n : ℝ) * (7 * (n : ℝ) + 5) /
      (16 * ((n : ℝ) + 1) * ((n : ℝ) + 2))) * m ^ (n + 1) :=
    (hs1_shift.sub (hsK.mul_left (m / 16))).congr hterm_eq
  have hpos : 0 < (1 / 2 - m / 16) * ((2 / Real.pi) * ellipticK m) -
      (2 / Real.pi) * (ellipticX m / m) := by
    rw [hdiff]
    have hterm1 : 0 < hypCoeff 1 * (((1 : ℕ) : ℝ) * (7 * ((1 : ℕ) : ℝ) + 5) /
        (16 * (((1 : ℕ) : ℝ) + 1) * (((1 : ℕ) : ℝ) + 2))) * m ^ (1 + 1) := by
      positivity [hypCoeff_pos 1, hm.1]
    exact lt_of_lt_of_le hterm1 (hsPos.le_tsum 1 fun n _ ↦ by
      positivity [hypCoeff_pos n, hm.1.le])
  rw [ellipticRho_def]
  have hdenom : 0 < (2 / Real.pi) * ellipticK m :=
    mul_pos (div_pos two_pos Real.pi_pos) (ellipticK_pos hm)
  have hdiv : ellipticX m / (m * ellipticK m) =
      ((2 / Real.pi) * (ellipticX m / m)) / ((2 / Real.pi) * ellipticK m) := by
    field_simp [hm.1.ne', (ellipticK_pos hm).ne', Real.pi_ne_zero]
  rw [hdiv, div_lt_iff₀ hdenom]; linarith

/-- Derivative of `ellipticRho` on $(0, 1)$ via the Riccati differential equation. -/
theorem hasDerivAt_ellipticRho {m : ℝ} (hm : m ∈ Set.Ioo 0 1) :
    HasDerivAt ellipticRho
      (((1 - m) * (1 - 2 * ellipticRho m) - m * ellipticRho m ^ 2) / (2 * m * (1 - m))) m := by
  rw [show ellipticRho = fun u ↦ ellipticX u / (u * ellipticK u) from funext ellipticRho_def]
  have hden := (hasDerivAt_id' m).fun_mul (hasDerivAt_ellipticK hm)
  refine ((hasDerivAt_ellipticX hm).fun_div hden (mul_pos hm.1 (ellipticK_pos hm)).ne').congr_deriv
    ?_
  dsimp only
  field_simp [hm.1.ne', sub_ne_zero.mpr hm.2.ne', (ellipticK_pos hm).ne']; ring

/-- Riccati ODE for $\rho(m)$ on $(0, 1)$:
$2 m (1 - m) \rho'(m) = (1 - m)(1 - 2\rho(m)) - m \rho(m)^2$. -/
theorem riccati_ellipticRho {m : ℝ} (hm : m ∈ Set.Ioo 0 1) :
    2 * m * (1 - m) * deriv ellipticRho m =
      (1 - m) * (1 - 2 * ellipticRho m) - m * ellipticRho m ^ 2 := by
  rw [(hasDerivAt_ellipticRho hm).deriv]
  field_simp [hm.1.ne', sub_ne_zero.mpr hm.2.ne']

private lemma riccati_poly_pos {m y : ℝ} (hm0 : 0 < m) (hm1 : m < 1)
    (hy0 : 0 < y) (hy : y < 1 / 2 - m / 16) :
    0 < (1 - m) ^ 2 * (1 - 4 * y ^ 2) + m * y ^ 3 * (4 * m - 2 - m * y) := by
  by_cases h47 : 4 / 7 ≤ m
  · have h1 : 0 < (1 - m) ^ 2 * (1 - 4 * y ^ 2) := by
      have h14 : 0 < 1 - 4 * y ^ 2 := by nlinarith
      have h1m : 0 < 1 - m := by linarith
      positivity
    have h2 : 0 < 4 * m - 2 - m * y := by nlinarith
    have h3 : 0 < m * y ^ 3 * (4 * m - 2 - m * y) := by positivity
    linarith
  · push Not at h47
    set y0 : ℝ := 1 / 2 - m / 16
    have hy0_lt : y0 < 1 / 2 := by dsimp [y0]; linarith
    have hy0_pos : 0 < y0 := by linarith
    have hdiff : ((1 - m) ^ 2 * (1 - 4 * y ^ 2) + m * y ^ 3 * (4 * m - 2 - m * y)) -
        ((1 - m) ^ 2 * (1 - 4 * y0 ^ 2) + m * y0 ^ 3 * (4 * m - 2 - m * y0)) =
        (y0 - y) * (4 * (1 - m) ^ 2 * (y0 + y) + m * (2 - 4 * m) * (y0 ^ 2 + y0 * y + y ^ 2) +
          m ^ 2 * (y0 + y) * (y0 ^ 2 + y ^ 2)) := by ring
    have hbrack : 0 < 4 * (1 - m) ^ 2 * (y0 + y) +
        m * (2 - 4 * m) * (y0 ^ 2 + y0 * y + y ^ 2) + m ^ 2 * (y0 + y) * (y0 ^ 2 + y ^ 2) := by
      have hsum_le : y0 ^ 2 + y0 * y + y ^ 2 < y0 + y := by nlinarith
      have hlin : 0 < 4 * (1 - m) ^ 2 * (y0 + y) +
          m * (2 - 4 * m) * (y0 ^ 2 + y0 * y + y ^ 2) := by
        by_cases hhalf : m ≤ 1 / 2
        · nlinarith [mul_pos (show 0 < (1 - m) ^ 2 by positivity) (show 0 < y0 + y by linarith),
            mul_nonneg (show 0 ≤ m * (2 - 4 * m) by nlinarith)
              (show 0 ≤ y0 ^ 2 + y0 * y + y ^ 2 by positivity)]
        · have hneg : m * (2 - 4 * m) < 0 := by nlinarith
          have hbound : m * (2 - 4 * m) * (y0 + y) <
              m * (2 - 4 * m) * (y0 ^ 2 + y0 * y + y ^ 2) :=
            mul_lt_mul_of_neg_left hsum_le hneg
          have hcoef : 0 < 4 * (1 - m) ^ 2 + m * (2 - 4 * m) := by linarith
          nlinarith [mul_pos hcoef (show 0 < y0 + y by linarith)]
      have hlast : 0 < m ^ 2 * (y0 + y) * (y0 ^ 2 + y ^ 2) := by positivity
      linarith
    have hbase : (1 - m) ^ 2 * (1 - 4 * y0 ^ 2) + m * y0 ^ 3 * (4 * m - 2 - m * y0) =
        m ^ 2 / 65536 * (1024 + 7424 * m + 160 * m ^ 2 - 32 * m ^ 3 - m ^ 4) := by
      dsimp [y0]; ring
    have hpoly : 0 < 1024 + 7424 * m + 160 * m ^ 2 - 32 * m ^ 3 - m ^ 4 := by
      have hm3 : m ^ 3 < 1 := by nlinarith [sq_nonneg m]
      have hm4 : m ^ 4 < 1 := by nlinarith [sq_nonneg m]
      nlinarith [sq_nonneg m]
    have hbase_pos : 0 < (1 - m) ^ 2 * (1 - 4 * y0 ^ 2) + m * y0 ^ 3 * (4 * m - 2 - m * y0) := by
      rw [hbase]; positivity
    nlinarith [mul_pos (show 0 < y0 - y by linarith) hbrack]

/-- Strict negativity of $(\log \rho)''(m)$ on $(0, 1)$. -/
theorem deriv_deriv_log_ellipticRho_neg {m : ℝ} (hm : m ∈ Set.Ioo 0 1) :
    deriv (deriv (fun u ↦ Real.log (ellipticRho u))) m < 0 := by
  have hcd_rho : ContDiffOn ℝ ⊤ ellipticRho (Set.Ioo 0 1) := contDiffOn_ellipticRho
  have hcd_drho : ContDiffOn ℝ ⊤ (deriv ellipticRho) (Set.Ioo 0 1) :=
    hcd_rho.deriv_of_isOpen isOpen_Ioo (by simp)
  have hd_rho : HasDerivAt ellipticRho (deriv ellipticRho m) m :=
    ((hcd_rho.differentiableOn (by simp)).differentiableAt (isOpen_Ioo.mem_nhds hm)).hasDerivAt
  have hd_drho : HasDerivAt (deriv ellipticRho) (deriv (deriv ellipticRho) m) m :=
    ((hcd_drho.differentiableOn (by simp)).differentiableAt (isOpen_Ioo.mem_nhds hm)).hasDerivAt
  have hlog1 : deriv (fun u ↦ Real.log (ellipticRho u)) =ᶠ[𝓝 m]
      fun u ↦ deriv ellipticRho u / ellipticRho u := by
    filter_upwards [isOpen_Ioo.mem_nhds hm] with u hu
    exact (((hcd_rho.differentiableOn (by simp)).differentiableAt
      (isOpen_Ioo.mem_nhds hu)).hasDerivAt.log (ellipticRho_pos hu).ne').deriv
  have hlog2 : deriv (deriv (fun u ↦ Real.log (ellipticRho u))) m =
      (ellipticRho m * deriv (deriv ellipticRho) m - deriv ellipticRho m ^ 2) /
        ellipticRho m ^ 2 := by
    rw [hlog1.deriv_eq, (hd_drho.fun_div hd_rho (ellipticRho_pos hm).ne').deriv]; ring
  have hlhs_d : HasDerivAt (fun u ↦ 2 * u * (1 - u) * deriv ellipticRho u)
      ((2 - 4 * m) * deriv ellipticRho m + 2 * m * (1 - m) * deriv (deriv ellipticRho) m) m := by
    have hq : HasDerivAt (fun u : ℝ ↦ 2 * u * (1 - u)) (2 - 4 * m) m :=
      (((hasDerivAt_id' m).const_mul 2).fun_mul
        ((hasDerivAt_const m (1 : ℝ)).fun_sub (hasDerivAt_id' m))).congr_deriv (by ring)
    exact (hq.fun_mul hd_drho).congr_deriv (by ring)
  have hrhs_d : HasDerivAt
      (fun u ↦ (1 - u) * (1 - 2 * ellipticRho u) - u * ellipticRho u ^ 2)
      (-(1 - 2 * ellipticRho m) - 2 * (1 - m) * deriv ellipticRho m -
        ellipticRho m ^ 2 - 2 * m * ellipticRho m * deriv ellipticRho m) m := by
    have h1 := ((hasDerivAt_const m (1 : ℝ)).fun_sub (hasDerivAt_id' m)).fun_mul
      ((hasDerivAt_const m (1 : ℝ)).fun_sub (hd_rho.const_mul 2))
    have h2 := (hasDerivAt_id' m).fun_mul (hd_rho.fun_pow 2)
    exact (h1.fun_sub h2).congr_deriv (by ring)
  have hric_eq : (fun u ↦ 2 * u * (1 - u) * deriv ellipticRho u) =ᶠ[𝓝 m]
      fun u ↦ (1 - u) * (1 - 2 * ellipticRho u) - u * ellipticRho u ^ 2 := by
    filter_upwards [isOpen_Ioo.mem_nhds hm] with u hu; exact riccati_ellipticRho hu
  have hd_ric : (2 - 4 * m) * deriv ellipticRho m +
      2 * m * (1 - m) * deriv (deriv ellipticRho) m =
      -(1 - 2 * ellipticRho m) - 2 * (1 - m) * deriv ellipticRho m -
        ellipticRho m ^ 2 - 2 * m * ellipticRho m * deriv ellipticRho m :=
    (hlhs_d.congr_of_eventuallyEq hric_eq.symm).unique hrhs_d
  have hric := riccati_ellipticRho hm
  have hident : 4 * m ^ 2 * (1 - m) ^ 2 *
      (ellipticRho m * deriv (deriv ellipticRho) m - deriv ellipticRho m ^ 2) =
      -((1 - m) ^ 2 * (1 - 4 * ellipticRho m ^ 2) +
        m * ellipticRho m ^ 3 * (4 * m - 2 - m * ellipticRho m)) := by
    set y := ellipticRho m
    set y' := deriv ellipticRho m
    set y'' := deriv (deriv ellipticRho) m
    have hA : 2 * m * (1 - m) * y'' =
        -(1 - 2 * y) - y ^ 2 + (-4 + 6 * m - 2 * m * y) * y' := by linarith
    have hB : 2 * m * (1 - m) * y' = (1 - m) * (1 - 2 * y) - m * y ^ 2 := hric
    calc 4 * m ^ 2 * (1 - m) ^ 2 * (y * y'' - y' ^ 2)
        = (2 * m * (1 - m)) * y * (2 * m * (1 - m) * y'') - (2 * m * (1 - m) * y') ^ 2 := by ring
      _ = (2 * m * (1 - m)) * y * (-(1 - 2 * y) - y ^ 2) +
            ((-4 + 6 * m - 2 * m * y) * y - (2 * m * (1 - m) * y')) *
              (2 * m * (1 - m) * y') := by rw [hA]; ring
      _ = -((1 - m) ^ 2 * (1 - 4 * y ^ 2) + m * y ^ 3 * (4 * m - 2 - m * y)) := by rw [hB]; ring
  have hfpos := riccati_poly_pos hm.1 hm.2 (ellipticRho_pos hm)
    (ellipticRho_lt_half_sub_div_sixteen hm)
  have hnum_neg : ellipticRho m * deriv (deriv ellipticRho) m - deriv ellipticRho m ^ 2 < 0 := by
    have hden_pos : 0 < 4 * m ^ 2 * (1 - m) ^ 2 := by
      have : 0 < 1 - m := by linarith [hm.2]
      positivity [hm.1]
    nlinarith
  rw [hlog2]
  exact div_neg_of_neg_of_pos hnum_neg (sq_pos_of_pos (ellipticRho_pos hm))

/-- $\log \rho$ is strictly concave on $(0, 1)$. -/
theorem strictConcaveOn_log_ellipticRho :
    StrictConcaveOn ℝ (Set.Ioo 0 1) (fun m ↦ Real.log (ellipticRho m)) := by
  refine strictConcaveOn_of_deriv2_neg' (convex_Ioo 0 1) ?_ fun m hm ↦ ?_
  · exact (contDiffOn_ellipticRho.continuousOn).log fun m hm ↦ (ellipticRho_pos hm).ne'
  · simpa [Function.iterate_succ_apply'] using deriv_deriv_log_ellipticRho_neg hm

/-! ### 3. Integral Representation and Strict Log-Convexity of $\sigma$ -/

private lemma one_sub_mul_sin_sq_pos {m : ℝ} (hm : m ∈ Set.Ioo 0 1) (θ : ℝ) :
    0 < 1 - m * Real.sin θ ^ 2 := by
  have hs : Real.sin θ ^ 2 ≤ 1 := Real.sin_sq_le_one θ
  nlinarith [hm.1, hm.2]

private lemma continuous_one_sub_mul_sin_sq_rpow {m : ℝ} (hm : m ∈ Set.Ioo 0 1) (p : ℝ) :
    Continuous fun θ : ℝ ↦ (1 - m * Real.sin θ ^ 2) ^ p :=
  ((continuous_const.sub (continuous_const.mul (Real.continuous_sin.pow 2))).rpow_const
    fun θ ↦ Or.inl (one_sub_mul_sin_sq_pos hm θ).ne')

private noncomputable def sinInt (p m : ℝ) : ℝ :=
  ∫ θ in (0 : ℝ)..(Real.pi / 2), (1 - m * Real.sin θ ^ 2) ^ p

private lemma hasDerivAt_sinInt {m : ℝ} (hm : m ∈ Set.Ioo 0 1) (p : ℝ) :
    HasDerivAt (sinInt p)
      (∫ θ in (0 : ℝ)..(Real.pi / 2),
        -p * Real.sin θ ^ 2 * (1 - m * Real.sin θ ^ 2) ^ (p - 1)) m := by
  have hk2 : Real.sqrt m ^ 2 < 1 := by rw [Real.sq_sqrt hm.1.le]; exact hm.2
  have hcomp0 := (TauCeti.Real.hasDerivAt_integral_one_sub_sq_mul_sin_sq_rpow hk2 p 0
    (Real.pi / 2)).comp m (Real.hasDerivAt_sqrt hm.1.ne')
  have hev : sinInt p =ᶠ[𝓝 m]
      (fun k ↦ ∫ θ in (0 : ℝ)..(Real.pi / 2), (1 - k ^ 2 * Real.sin θ ^ 2) ^ p) ∘ Real.sqrt := by
    filter_upwards [isOpen_Ioi.mem_nhds hm.1] with u hu
    simp only [sinInt, Function.comp_apply, Real.sq_sqrt hu.le]
  refine (hcomp0.congr_of_eventuallyEq hev).congr_deriv ?_
  rw [← intervalIntegral.integral_mul_const]
  refine intervalIntegral.integral_congr fun θ _ ↦ ?_
  rw [Real.sq_sqrt hm.1.le]
  field_simp [(Real.sqrt_pos.mpr hm.1).ne']

private lemma ellipticK_eq_sinInt {m : ℝ} (hm : m ∈ Set.Ioo 0 1) :
    ellipticK m = sinInt (-1 / 2) m := by
  rw [ellipticK_def, TauCeti.Real.legendreK_def, TauCeti.Real.legendreF_def, sinInt]
  exact intervalIntegral.integral_congr fun θ _ ↦ by rw [Real.sq_sqrt hm.1.le]

private lemma ellipticE_eq_sinInt {m : ℝ} (hm : m ∈ Set.Ioo 0 1) :
    ellipticE m = sinInt (1 / 2) m := by
  rw [ellipticE_def, TauCeti.Real.legendreEc_def, TauCeti.Real.legendreE_def, sinInt]
  exact intervalIntegral.integral_congr fun θ _ ↦ by rw [Real.sq_sqrt hm.1.le]

/-- Integral representation of $\sigma(m) = X(m) / m$ on $(0, 1)$:
$$\sigma(m) = \int_0^{\pi/2} \frac{\cos^2 \theta}{\sqrt{1 - m \sin^2 \theta}}\,
\mathrm{d}\theta.$$ -/
theorem ellipticSigma_eq_integral {m : ℝ} (hm : m ∈ Set.Ioo 0 1) :
    ellipticSigma m =
      ∫ θ in (0 : ℝ)..(Real.pi / 2), Real.cos θ ^ 2 / Real.sqrt (1 - m * Real.sin θ ^ 2) := by
  have hc1 := continuous_one_sub_mul_sin_sq_rpow hm (1 / 2 : ℝ)
  have hc2 := continuous_one_sub_mul_sin_sq_rpow hm (-1 / 2 : ℝ)
  rw [ellipticSigma_def, ellipticX_def, ellipticE_eq_sinInt hm, ellipticK_eq_sinInt hm,
    sinInt, sinInt, ← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_sub (hc1.intervalIntegrable _ _)
      ((by fun_prop : Continuous fun θ ↦ (1 - m) * (1 - m * Real.sin θ ^ 2) ^ (-1 / 2 : ℝ)
        ).intervalIntegrable _ _),
    ← intervalIntegral.integral_div]
  refine intervalIntegral.integral_congr fun θ _ ↦ ?_
  have hD := one_sub_mul_sin_sq_pos hm θ
  have h12 : (1 - m * Real.sin θ ^ 2) ^ (1 / 2 : ℝ) =
      (1 - m * Real.sin θ ^ 2) * (1 - m * Real.sin θ ^ 2) ^ (-1 / 2 : ℝ) := by
    conv_lhs => rw [show (1 / 2 : ℝ) = 1 + (-1 / 2 : ℝ) by norm_num]
    rw [Real.rpow_add hD, Real.rpow_one]
  have hinv : (1 - m * Real.sin θ ^ 2) ^ (-1 / 2 : ℝ) =
      (Real.sqrt (1 - m * Real.sin θ ^ 2))⁻¹ := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_neg hD.le]; congr 1; norm_num
  rw [h12, hinv, Real.cos_sq' θ, div_eq_mul_inv]
  field_simp [hm.1.ne', (Real.sqrt_pos.mpr hD).ne']; ring

private lemma deriv_ellipticSigma_eq_integral {m : ℝ} (hm : m ∈ Set.Ioo 0 1) :
    deriv ellipticSigma m =
      (1 / 2 : ℝ) * ∫ θ in (0 : ℝ)..(Real.pi / 2),
        Real.cos θ ^ 2 * Real.sin θ ^ 2 * (1 - m * Real.sin θ ^ 2) ^ (-3 / 2 : ℝ) := by
  have hev : ellipticSigma =ᶠ[𝓝 m]
      fun u ↦ (sinInt (1 / 2) u - (1 - u) * sinInt (-1 / 2) u) / u := by
    filter_upwards [isOpen_Ioo.mem_nhds hm] with u hu
    rw [ellipticSigma_def, ellipticX_def, ellipticE_eq_sinInt hu, ellipticK_eq_sinInt hu]
  have hnum := (hasDerivAt_sinInt hm (1 / 2)).fun_sub
    (((hasDerivAt_const m (1 : ℝ)).fun_sub (hasDerivAt_id' m)).fun_mul
      (hasDerivAt_sinInt hm (-1 / 2)))
  have hquot := (hnum.fun_div (hasDerivAt_id' m) hm.1.ne').congr_of_eventuallyEq hev
  rw [hquot.deriv]
  have hI1 : Continuous fun θ : ℝ ↦
      -(1 / 2 : ℝ) * Real.sin θ ^ 2 * (1 - m * Real.sin θ ^ 2) ^ ((1 / 2 : ℝ) - 1) := by
    have := continuous_one_sub_mul_sin_sq_rpow hm ((1 / 2 : ℝ) - 1); fun_prop
  have hI2 : Continuous fun θ : ℝ ↦
      -(-1 / 2 : ℝ) * Real.sin θ ^ 2 * (1 - m * Real.sin θ ^ 2) ^ ((-1 / 2 : ℝ) - 1) := by
    have := continuous_one_sub_mul_sin_sq_rpow hm ((-1 / 2 : ℝ) - 1); fun_prop
  have hI3 := continuous_one_sub_mul_sin_sq_rpow hm (1 / 2 : ℝ)
  have hI4 := continuous_one_sub_mul_sin_sq_rpow hm (-1 / 2 : ℝ)
  simp only [sinInt, mul_one]
  rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_add ((by fun_prop : Continuous _).intervalIntegrable _ _)
      ((by fun_prop : Continuous _).intervalIntegrable _ _),
    ← intervalIntegral.integral_sub ((by fun_prop : Continuous _).intervalIntegrable _ _)
      ((by fun_prop : Continuous _).intervalIntegrable _ _),
    ← intervalIntegral.integral_sub ((by fun_prop : Continuous _).intervalIntegrable _ _)
      ((by fun_prop : Continuous _).intervalIntegrable _ _),
    ← intervalIntegral.integral_mul_const,
    ← intervalIntegral.integral_sub ((by fun_prop : Continuous _).intervalIntegrable _ _)
      ((by fun_prop : Continuous _).intervalIntegrable _ _),
    ← intervalIntegral.integral_div, ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun θ _ ↦ ?_
  have hD := one_sub_mul_sin_sq_pos hm θ
  have h1 : (1 - m * Real.sin θ ^ 2) ^ ((1 / 2 : ℝ) - 1) =
      (1 - m * Real.sin θ ^ 2) * (1 - m * Real.sin θ ^ 2) ^ (-3 / 2 : ℝ) := by
    rw [show (1 / 2 : ℝ) - 1 = 1 + (-3 / 2 : ℝ) by norm_num, Real.rpow_add hD, Real.rpow_one]
  have h2 : (1 - m * Real.sin θ ^ 2) ^ ((-1 / 2 : ℝ) - 1) =
      (1 - m * Real.sin θ ^ 2) ^ (-3 / 2 : ℝ) := by congr 1; norm_num
  have h3 : (1 - m * Real.sin θ ^ 2) ^ (-1 / 2 : ℝ) =
      (1 - m * Real.sin θ ^ 2) * (1 - m * Real.sin θ ^ 2) ^ (-3 / 2 : ℝ) := by
    rw [show (-1 / 2 : ℝ) = 1 + (-3 / 2 : ℝ) by norm_num, Real.rpow_add hD, Real.rpow_one]
  have h4 : (1 - m * Real.sin θ ^ 2) ^ (1 / 2 : ℝ) =
      (1 - m * Real.sin θ ^ 2) ^ 2 * (1 - m * Real.sin θ ^ 2) ^ (-3 / 2 : ℝ) := by
    rw [show (1 / 2 : ℝ) = (2 : ℝ) + (-3 / 2 : ℝ) by norm_num, Real.rpow_add hD,
      show (1 - m * Real.sin θ ^ 2) ^ (2 : ℝ) = (1 - m * Real.sin θ ^ 2) ^ 2 by norm_cast]
  rw [h1, h2, h3, h4, Real.cos_sq' θ]
  field_simp [hm.1.ne']; ring

private lemma deriv_ellipticSigma_eq_sinInt {m : ℝ} (hm : m ∈ Set.Ioo 0 1) :
    deriv ellipticSigma m =
      (-(1 - m) * sinInt (-3 / 2) m + (2 - m) * sinInt (-1 / 2) m - sinInt (1 / 2) m) /
        (2 * m ^ 2) := by
  have hc1 := continuous_one_sub_mul_sin_sq_rpow hm (-3 / 2 : ℝ)
  have hc2 := continuous_one_sub_mul_sin_sq_rpow hm (-1 / 2 : ℝ)
  have hc3 := continuous_one_sub_mul_sin_sq_rpow hm (1 / 2 : ℝ)
  rw [deriv_ellipticSigma_eq_integral hm]
  simp only [sinInt]
  rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_add ((by fun_prop : Continuous _).intervalIntegrable _ _)
      ((by fun_prop : Continuous _).intervalIntegrable _ _),
    ← intervalIntegral.integral_sub ((by fun_prop : Continuous _).intervalIntegrable _ _)
      ((by fun_prop : Continuous _).intervalIntegrable _ _),
    ← intervalIntegral.integral_div]
  refine intervalIntegral.integral_congr fun θ _ ↦ ?_
  have hD := one_sub_mul_sin_sq_pos hm θ
  have h3 : (1 - m * Real.sin θ ^ 2) ^ (-1 / 2 : ℝ) =
      (1 - m * Real.sin θ ^ 2) * (1 - m * Real.sin θ ^ 2) ^ (-3 / 2 : ℝ) := by
    rw [show (-1 / 2 : ℝ) = 1 + (-3 / 2 : ℝ) by norm_num, Real.rpow_add hD, Real.rpow_one]
  have h4 : (1 - m * Real.sin θ ^ 2) ^ (1 / 2 : ℝ) =
      (1 - m * Real.sin θ ^ 2) ^ 2 * (1 - m * Real.sin θ ^ 2) ^ (-3 / 2 : ℝ) := by
    rw [show (1 / 2 : ℝ) = (2 : ℝ) + (-3 / 2 : ℝ) by norm_num, Real.rpow_add hD,
      show (1 - m * Real.sin θ ^ 2) ^ (2 : ℝ) = (1 - m * Real.sin θ ^ 2) ^ 2 by norm_cast]
  rw [h3, h4, Real.cos_sq' θ]
  field_simp [hm.1.ne']; ring

private lemma deriv2_ellipticSigma_eq_integral {m : ℝ} (hm : m ∈ Set.Ioo 0 1) :
    deriv (deriv ellipticSigma) m =
      (3 / 4 : ℝ) * ∫ θ in (0 : ℝ)..(Real.pi / 2),
        Real.cos θ ^ 2 * Real.sin θ ^ 4 * (1 - m * Real.sin θ ^ 2) ^ (-5 / 2 : ℝ) := by
  have hev : deriv ellipticSigma =ᶠ[𝓝 m] fun u ↦
      (-(1 - u) * sinInt (-3 / 2) u + (2 - u) * sinInt (-1 / 2) u - sinInt (1 / 2) u) /
        (2 * u ^ 2) := by
    filter_upwards [isOpen_Ioo.mem_nhds hm] with u hu; exact deriv_ellipticSigma_eq_sinInt hu
  have h1 : HasDerivAt (fun u : ℝ ↦ -(1 - u)) 1 m :=
    (((hasDerivAt_const m (1 : ℝ)).fun_sub (hasDerivAt_id' m)).fun_neg).congr_deriv (by ring)
  have h2 : HasDerivAt (fun u : ℝ ↦ 2 - u) (-1) m :=
    ((hasDerivAt_const m (2 : ℝ)).fun_sub (hasDerivAt_id' m)).congr_deriv (by ring)
  have hnum := ((h1.fun_mul (hasDerivAt_sinInt hm (-3 / 2))).fun_add
    (h2.fun_mul (hasDerivAt_sinInt hm (-1 / 2)))).fun_sub (hasDerivAt_sinInt hm (1 / 2))
  have hden : HasDerivAt (fun u : ℝ ↦ 2 * u ^ 2) (4 * m) m :=
    (((hasDerivAt_id' m).fun_pow 2).const_mul 2).congr_deriv (by ring)
  have hquot := (hnum.fun_div hden
    (by positivity [hm.1] : (2 * m ^ 2 : ℝ) ≠ 0)).congr_of_eventuallyEq hev
  rw [hquot.deriv]
  have hcA := continuous_one_sub_mul_sin_sq_rpow hm (-3 / 2 : ℝ)
  have hcB := continuous_one_sub_mul_sin_sq_rpow hm (-1 / 2 : ℝ)
  have hcC := continuous_one_sub_mul_sin_sq_rpow hm (1 / 2 : ℝ)
  have hcD := continuous_one_sub_mul_sin_sq_rpow hm ((-3 / 2 : ℝ) - 1)
  have hcE := continuous_one_sub_mul_sin_sq_rpow hm ((-1 / 2 : ℝ) - 1)
  have hcF := continuous_one_sub_mul_sin_sq_rpow hm ((1 / 2 : ℝ) - 1)
  simp only [sinInt, one_mul, neg_one_mul]
  rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_neg,
    ← intervalIntegral.integral_add ((by fun_prop : Continuous _).intervalIntegrable _ _)
      ((by fun_prop : Continuous _).intervalIntegrable _ _),
    ← intervalIntegral.integral_add ((by fun_prop : Continuous _).intervalIntegrable _ _)
      ((by fun_prop : Continuous _).intervalIntegrable _ _),
    ← intervalIntegral.integral_add ((by fun_prop : Continuous _).intervalIntegrable _ _)
      ((by fun_prop : Continuous _).intervalIntegrable _ _),
    ← intervalIntegral.integral_sub ((by fun_prop : Continuous _).intervalIntegrable _ _)
      ((by fun_prop : Continuous _).intervalIntegrable _ _),
    ← intervalIntegral.integral_add ((by fun_prop : Continuous _).intervalIntegrable _ _)
      ((by fun_prop : Continuous _).intervalIntegrable _ _),
    ← intervalIntegral.integral_sub ((by fun_prop : Continuous _).intervalIntegrable _ _)
      ((by fun_prop : Continuous _).intervalIntegrable _ _),
    ← intervalIntegral.integral_mul_const, ← intervalIntegral.integral_mul_const,
    ← intervalIntegral.integral_sub ((by fun_prop : Continuous _).intervalIntegrable _ _)
      ((by fun_prop : Continuous _).intervalIntegrable _ _),
    ← intervalIntegral.integral_div]
  refine intervalIntegral.integral_congr fun θ _ ↦ ?_
  have hD := one_sub_mul_sin_sq_pos hm θ
  have hp1 : (1 - m * Real.sin θ ^ 2) ^ ((-3 / 2 : ℝ) - 1) =
      (1 - m * Real.sin θ ^ 2) ^ (-5 / 2 : ℝ) := by congr 1; norm_num
  have hp2 : (1 - m * Real.sin θ ^ 2) ^ ((-1 / 2 : ℝ) - 1) =
      (1 - m * Real.sin θ ^ 2) * (1 - m * Real.sin θ ^ 2) ^ (-5 / 2 : ℝ) := by
    rw [show (-1 / 2 : ℝ) - 1 = 1 + (-5 / 2 : ℝ) by norm_num, Real.rpow_add hD, Real.rpow_one]
  have hp3 : (1 - m * Real.sin θ ^ 2) ^ ((1 / 2 : ℝ) - 1) =
      (1 - m * Real.sin θ ^ 2) ^ 2 * (1 - m * Real.sin θ ^ 2) ^ (-5 / 2 : ℝ) := by
    rw [show (1 / 2 : ℝ) - 1 = (2 : ℝ) + (-5 / 2 : ℝ) by norm_num, Real.rpow_add hD,
      show (1 - m * Real.sin θ ^ 2) ^ (2 : ℝ) = (1 - m * Real.sin θ ^ 2) ^ 2 by norm_cast]
  have hp4 : (1 - m * Real.sin θ ^ 2) ^ (-3 / 2 : ℝ) =
      (1 - m * Real.sin θ ^ 2) * (1 - m * Real.sin θ ^ 2) ^ (-5 / 2 : ℝ) := by
    rw [show (-3 / 2 : ℝ) = 1 + (-5 / 2 : ℝ) by norm_num, Real.rpow_add hD, Real.rpow_one]
  have hp5 : (1 - m * Real.sin θ ^ 2) ^ (-1 / 2 : ℝ) =
      (1 - m * Real.sin θ ^ 2) ^ 2 * (1 - m * Real.sin θ ^ 2) ^ (-5 / 2 : ℝ) := by
    rw [show (-1 / 2 : ℝ) = (2 : ℝ) + (-5 / 2 : ℝ) by norm_num, Real.rpow_add hD,
      show (1 - m * Real.sin θ ^ 2) ^ (2 : ℝ) = (1 - m * Real.sin θ ^ 2) ^ 2 by norm_cast]
  have hp6 : (1 - m * Real.sin θ ^ 2) ^ (1 / 2 : ℝ) =
      (1 - m * Real.sin θ ^ 2) ^ 3 * (1 - m * Real.sin θ ^ 2) ^ (-5 / 2 : ℝ) := by
    rw [show (1 / 2 : ℝ) = (3 : ℝ) + (-5 / 2 : ℝ) by norm_num, Real.rpow_add hD,
      show (1 - m * Real.sin θ ^ 2) ^ (3 : ℝ) = (1 - m * Real.sin θ ^ 2) ^ 3 by norm_cast]
  rw [hp1, hp2, hp3, hp4, hp5, hp6, Real.cos_sq' θ]
  field_simp [hm.1.ne']; ring

/-- Strict positivity of $\sigma'(m)$ on $(0, 1)$. -/
theorem deriv_ellipticSigma_pos {m : ℝ} (hm : m ∈ Set.Ioo 0 1) : 0 < deriv ellipticSigma m := by
  have hd : HasDerivAt ellipticSigma ((m * ellipticK m - 2 * ellipticX m) / (2 * m ^ 2)) m := by
    rw [show ellipticSigma = fun u ↦ ellipticX u / u from funext ellipticSigma_def]
    refine ((hasDerivAt_ellipticX hm).fun_div (hasDerivAt_id' m) hm.1.ne').congr_deriv ?_
    field_simp [hm.1.ne']
  rw [hd.deriv]
  exact div_pos (by linarith [two_mul_ellipticX_lt hm]) (by positivity [hm.1])

/-- Strict positivity of $(\log \sigma)''(m)$ on $(0, 1)$. -/
theorem deriv_deriv_log_ellipticSigma_pos {m : ℝ} (hm : m ∈ Set.Ioo 0 1) :
    0 < deriv (deriv (fun u ↦ Real.log (ellipticSigma u))) m := by
  have hcd := contDiffOn_ellipticSigma
  have hcd1 : ContDiffOn ℝ ⊤ (deriv ellipticSigma) (Set.Ioo 0 1) :=
    hcd.deriv_of_isOpen isOpen_Ioo (by simp)
  have hd0 : HasDerivAt ellipticSigma (deriv ellipticSigma m) m :=
    ((hcd.differentiableOn (by simp)).differentiableAt (isOpen_Ioo.mem_nhds hm)).hasDerivAt
  have hd1 : HasDerivAt (deriv ellipticSigma) (deriv (deriv ellipticSigma) m) m :=
    ((hcd1.differentiableOn (by simp)).differentiableAt (isOpen_Ioo.mem_nhds hm)).hasDerivAt
  have hlog1 : deriv (fun u ↦ Real.log (ellipticSigma u)) =ᶠ[𝓝 m]
      fun u ↦ deriv ellipticSigma u / ellipticSigma u := by
    filter_upwards [isOpen_Ioo.mem_nhds hm] with u hu
    exact (((hcd.differentiableOn (by simp)).differentiableAt
      (isOpen_Ioo.mem_nhds hu)).hasDerivAt.log (ellipticSigma_pos hu).ne').deriv
  have hlog2 : deriv (deriv (fun u ↦ Real.log (ellipticSigma u))) m =
      (ellipticSigma m * deriv (deriv ellipticSigma) m - deriv ellipticSigma m ^ 2) /
        ellipticSigma m ^ 2 := by
    rw [hlog1.deriv_eq, (hd1.fun_div hd0 (ellipticSigma_pos hm).ne').deriv]; ring
  let w : ℝ → ℝ := fun θ ↦ Real.cos θ ^ 2 * (1 - m * Real.sin θ ^ 2) ^ (-1 / 2 : ℝ)
  let u : ℝ → ℝ := fun θ ↦ Real.sin θ ^ 2 * (1 - m * Real.sin θ ^ 2)⁻¹
  have hw_cont : Continuous w := by
    have := continuous_one_sub_mul_sin_sq_rpow hm (-1 / 2 : ℝ); fun_prop
  have hu_cont : Continuous u :=
    (Real.continuous_sin.pow 2).mul
      ((continuous_const.sub (continuous_const.mul (Real.continuous_sin.pow 2))).inv₀
        fun θ ↦ (one_sub_mul_sin_sq_pos hm θ).ne')
  have hI0 : ellipticSigma m = ∫ θ in (0 : ℝ)..(Real.pi / 2), w θ := by
    rw [ellipticSigma_eq_integral hm]
    refine intervalIntegral.integral_congr fun θ _ ↦ ?_
    have hD := one_sub_mul_sin_sq_pos hm θ
    rw [Real.sqrt_eq_rpow, div_eq_mul_inv, ← Real.rpow_neg hD.le]; congr 2; norm_num
  have hI1 : deriv ellipticSigma m = (1 / 2 : ℝ) * ∫ θ in (0 : ℝ)..(Real.pi / 2), w θ * u θ := by
    rw [deriv_ellipticSigma_eq_integral hm]
    congr 1; refine intervalIntegral.integral_congr fun θ _ ↦ ?_
    have hD := one_sub_mul_sin_sq_pos hm θ
    dsimp only [w, u]
    rw [show (-3 / 2 : ℝ) = (-1 / 2 : ℝ) + (-1 : ℝ) by norm_num, Real.rpow_add hD,
      Real.rpow_neg_one]; ring
  have hI2 : deriv (deriv ellipticSigma) m =
      (3 / 4 : ℝ) * ∫ θ in (0 : ℝ)..(Real.pi / 2), w θ * u θ ^ 2 := by
    rw [deriv2_ellipticSigma_eq_integral hm]
    congr 1; refine intervalIntegral.integral_congr fun θ _ ↦ ?_
    have hD := one_sub_mul_sin_sq_pos hm θ
    dsimp only [w, u]
    rw [show (-5 / 2 : ℝ) = (-1 / 2 : ℝ) + (-2 : ℝ) by norm_num, Real.rpow_add hD,
      Real.rpow_neg hD.le, show (1 - m * Real.sin θ ^ 2) ^ (2 : ℝ) =
        (1 - m * Real.sin θ ^ 2) ^ 2 by norm_cast, ← inv_pow]; ring
  set J0 := ∫ θ in (0 : ℝ)..(Real.pi / 2), w θ
  set J1 := ∫ θ in (0 : ℝ)..(Real.pi / 2), w θ * u θ
  set J2 := ∫ θ in (0 : ℝ)..(Real.pi / 2), w θ * u θ ^ 2
  have hJ0_pos : 0 < J0 := hI0 ▸ ellipticSigma_pos hm
  set t := J1 / J0
  have hquad_nn : 0 ≤ ∫ θ in (0 : ℝ)..(Real.pi / 2), w θ * (u θ - t) ^ 2 :=
    intervalIntegral.integral_nonneg (by positivity) fun θ _ ↦
      mul_nonneg (mul_nonneg (sq_nonneg _) (Real.rpow_nonneg (one_sub_mul_sin_sq_pos hm θ).le _))
        (sq_nonneg _)
  have hexpand : ∫ θ in (0 : ℝ)..(Real.pi / 2), w θ * (u θ - t) ^ 2 =
      J2 - 2 * t * J1 + t ^ 2 * J0 := by
    have hcongr : (∫ θ in (0 : ℝ)..(Real.pi / 2), w θ * (u θ - t) ^ 2) =
        ∫ θ in (0 : ℝ)..(Real.pi / 2), (w θ * u θ ^ 2 - (2 * t) * (w θ * u θ)) + t ^ 2 * w θ :=
      intervalIntegral.integral_congr fun θ _ ↦ by ring
    rw [hcongr, intervalIntegral.integral_add
        ((by fun_prop : Continuous _).intervalIntegrable _ _)
        ((by fun_prop : Continuous _).intervalIntegrable _ _),
      intervalIntegral.integral_sub
        ((by fun_prop : Continuous _).intervalIntegrable _ _)
        ((by fun_prop : Continuous _).intervalIntegrable _ _),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
  have hcs : J1 ^ 2 ≤ J0 * J2 := by
    rw [hexpand] at hquad_nn
    have hmul := mul_nonneg hJ0_pos.le hquad_nn
    have heq : J0 * (J2 - 2 * t * J1 + t ^ 2 * J0) = J0 * J2 - J1 ^ 2 := by
      dsimp only [t]; field_simp [hJ0_pos.ne']; ring
    linarith
  have hnum_pos :
      0 < ellipticSigma m * deriv (deriv ellipticSigma) m - deriv ellipticSigma m ^ 2 := by
    rw [hI0, hI1, hI2]
    have hdp := deriv_ellipticSigma_pos hm
    rw [hI1] at hdp
    nlinarith [sq_pos_of_pos (show 0 < J1 by linarith)]
  rw [hlog2]
  exact div_pos hnum_pos (sq_pos_of_pos (ellipticSigma_pos hm))

/-- $\log \sigma$ is strictly convex on $(0, 1)$. -/
theorem strictConvexOn_log_ellipticSigma :
    StrictConvexOn ℝ (Set.Ioo 0 1) (fun m ↦ Real.log (ellipticSigma m)) := by
  refine strictConvexOn_of_deriv2_pos' (convex_Ioo 0 1) ?_ fun m hm ↦ ?_
  · exact (contDiffOn_ellipticSigma.continuousOn).log fun m hm ↦ (ellipticSigma_pos hm).ne'
  · simpa [Function.iterate_succ_apply'] using deriv_deriv_log_ellipticSigma_pos hm

end Papers.arxiv_2608_19160
