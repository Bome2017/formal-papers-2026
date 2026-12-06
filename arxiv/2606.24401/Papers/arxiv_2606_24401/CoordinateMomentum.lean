module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Luc Vinet, Alexei Zhedanov, "Morse momentum
   wavefunctions and rational functions", arXiv:2606.24401 (v1),
   https://arxiv.org/abs/2606.24401. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_24401.Defs

import PaperLib.Analysis.SpecialFunctions.Hypergeometric.Contiguous
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# Coordinate and Momentum Representations of the Morse Potential

Coordinate-space and momentum-space bound-state theory of the Morse potential (under standard Lean
axioms): asymptotics and minimum of $U(x)$, terminating ${}_1\mathrm{F}_1(-n; b; y)$, twice
differentiability and coordinate Schrödinger ODE for $\psi_n$, unitary Fourier transform
`morseFourier`, derivative and shift rules, $\mathcal{F}[\psi_n] = \Psi_n^{\mathrm{SD}}$, and the
momentum difference equation via Fourier transformation and directly on $\mathbb{C}$.
-/

public section

namespace Papers.arxiv_2606_24401

noncomputable section

open Filter Finset MeasureTheory
open scoped Nat Topology

/-! ### 1. Morse Potential Asymptotics and Global Minimum -/

/-- As $x \to +\infty$, the Morse potential $U(x) = g^2(e^{-2x} - 2e^{-x})$ tends to $0$. -/
theorem tendsto_morsePotential_atTop (g : ℝ) : Tendsto (morsePotential g) atTop (𝓝 0) := by
  have h1 : Tendsto (fun x : ℝ ↦ Real.exp (-2 * x)) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (by norm_num : (-2 : ℝ) < 0))
  have h2 : Tendsto (fun x : ℝ ↦ Real.exp (-x)) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot
  simpa only [morsePotential_def, mul_zero, sub_zero] using
    tendsto_const_nhds.mul (h1.sub (tendsto_const_nhds.mul h2))

/-- Global lower bound of the Morse potential: $-g^2 \le U(x)$ for all $x \in \mathbb{R}$. -/
theorem neg_sq_le_morsePotential (g x : ℝ) : -(g ^ 2) ≤ morsePotential g x := by
  rw [morsePotential_eq_sq_sub]; linarith [sq_nonneg (g * (Real.exp (-x) - 1))]

/-- For $g \ne 0$, the Morse potential attains its minimum $-g^2$ if and only if $x = 0$. -/
theorem morsePotential_eq_min_iff {g : ℝ} (hg : g ≠ 0) (x : ℝ) :
    morsePotential g x = -(g ^ 2) ↔ x = 0 := by
  rw [morsePotential_eq_sq_sub]; constructor
  · intro h; have hsq : (g * (Real.exp (-x) - 1)) ^ 2 = 0 := by linarith
    rwa [sq_eq_zero_iff, mul_eq_zero, or_iff_right hg, sub_eq_zero, Real.exp_eq_one_iff,
      neg_eq_zero] at hsq
  · rintro rfl; simp

/-! ### 2. Bound-State Parameters and Terminating Confluent Hypergeometric Sum -/

/-- For $1/2 \le g$ and $n \le \lfloor g - 1/2 \rfloor$, $2g - 2n + k > 0$ for every
$k \in \mathbb{N}$. -/
theorem boundState_two_sub_two_pos {g : ℝ} (hg : 1 / 2 ≤ g) {n : ℕ}
    (hn : n ≤ morseBoundCount g) (k : ℕ) : 0 < 2 * g - 2 * (n : ℝ) + (k : ℝ) := by
  have h := half_le_sub_of_le_morseBoundCount hg hn; have : (0 : ℝ) ≤ k := k.cast_nonneg; linarith

/-- For $1/2 \le g$ and $n \le \lfloor g - 1/2 \rfloor$, $2g - 2n + k \ne 0$ for every
$k \in \mathbb{N}$. -/
theorem boundState_two_sub_two_ne_zero {g : ℝ} (hg : 1 / 2 ≤ g) {n : ℕ}
    (hn : n ≤ morseBoundCount g) (k : ℕ) : 2 * g - 2 * (n : ℝ) + (k : ℝ) ≠ 0 :=
  (boundState_two_sub_two_pos hg hn k).ne'

private lemma confluentHypergeometricCoefficient_eq (a b : ℝ) (k : ℕ) :
    SpecialFunctions.confluentHypergeometricCoefficient a b k =
      (k !⁻¹ : ℝ) * (ascPochhammer ℝ k).eval a * ((ascPochhammer ℝ k).eval b)⁻¹ := rfl

/-- Finite-sum truncation of Kummer's confluent hypergeometric function
${}_1\mathrm{F}_1(-n; b; y)$ for non-positive integer first parameter $-n$. -/
theorem confluentHypergeometric_neg_natCast_eq_sum (n : ℕ) (b y : ℝ) :
    SpecialFunctions.confluentHypergeometric (-(n : ℝ)) b y = ∑ k ∈ Finset.range (n + 1),
      (ascPochhammer ℝ k).eval (-(n : ℝ)) / ((ascPochhammer ℝ k).eval b * (k ! : ℝ)) * y ^ k := by
  rw [SpecialFunctions.confluentHypergeometric_eq_tsum]; dsimp only
  rw [tsum_eq_sum (s := Finset.range (n + 1))]
  · refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [confluentHypergeometricCoefficient_eq, smul_eq_mul, div_eq_mul_inv, mul_inv]; ring
  · intro k hk; have hlt : n < k := by rw [Finset.mem_range, not_lt] at hk; omega
    rw [confluentHypergeometricCoefficient_eq, ascPochhammer_eval_neg_natCast_of_lt hlt,
      mul_zero, zero_mul, zero_smul]

/-! ### 3. Coordinate-Space Schrödinger Equation -/

private def kummerPolyCoeff (n : ℕ) (b : ℝ) (k : ℕ) : ℝ :=
  (ascPochhammer ℝ k).eval (-(n : ℝ)) / ((ascPochhammer ℝ k).eval b * (k ! : ℝ))

private def kummerPoly (n : ℕ) (b y : ℝ) : ℝ :=
  ∑ k ∈ Finset.range (n + 1), kummerPolyCoeff n b k * y ^ k

private def kummerPolyDeriv (n : ℕ) (b y : ℝ) : ℝ :=
  ∑ k ∈ Finset.range (n + 1), (k : ℝ) * kummerPolyCoeff n b k * y ^ (k - 1)

private def kummerPolyDeriv₂ (n : ℕ) (b y : ℝ) : ℝ :=
  ∑ k ∈ Finset.range (n + 1), (k : ℝ) * ((k : ℝ) - 1) * kummerPolyCoeff n b k * y ^ (k - 2)

private lemma hasDerivAt_kummerPoly (n : ℕ) (b y : ℝ) :
    HasDerivAt (kummerPoly n b) (kummerPolyDeriv n b y) y := by
  unfold kummerPoly kummerPolyDeriv
  simpa only [Finset.sum_fn] using HasDerivAt.sum fun k _ ↦
    ((hasDerivAt_pow k y).const_mul (kummerPolyCoeff n b k)).congr_deriv (by ring)

private lemma hasDerivAt_kummerPolyDeriv (n : ℕ) (b y : ℝ) :
    HasDerivAt (kummerPolyDeriv n b) (kummerPolyDeriv₂ n b y) y := by
  unfold kummerPolyDeriv kummerPolyDeriv₂
  simpa only [Finset.sum_fn] using HasDerivAt.sum fun k _ ↦ match k with
    | 0 => by simp only [Nat.cast_zero, zero_mul, Nat.zero_sub]; exact hasDerivAt_const y 0
    | m + 1 => ((hasDerivAt_pow m y).const_mul
        (((m + 1 : ℕ) : ℝ) * kummerPolyCoeff n b (m + 1))).congr_deriv
        (by rw [show m + 1 - 2 = m - 1 by omega]; push_cast; ring)

private lemma ascPochhammer_eval_ne_zero_of_lt {K : Type*} [Field K] {b : K} {n k : ℕ}
    (hk : k ≤ n) (hb : ∀ j < n, b + (j : K) ≠ 0) : (ascPochhammer K k).eval b ≠ 0 := by
  rw [Ne, ascPochhammer_eval_eq_zero_iff]
  rintro ⟨j, hj, hj_eq⟩; exact hb j (lt_of_lt_of_le hj hk) (by linear_combination hj_eq)

private lemma kummerPoly_ode (n : ℕ) {b : ℝ} (hb : ∀ k < n, b + (k : ℝ) ≠ 0) (y : ℝ) :
    y * kummerPolyDeriv₂ n b y + (b - y) * kummerPolyDeriv n b y +
      (n : ℝ) * kummerPoly n b y = 0 := by
  have h1 : y * kummerPolyDeriv₂ n b y + b * kummerPolyDeriv n b y = ∑ k ∈ Finset.range (n + 1),
      (k : ℝ) * (b + (k : ℝ) - 1) * kummerPolyCoeff n b k * y ^ (k - 1) := by
    simp only [kummerPolyDeriv₂, kummerPolyDeriv, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ match k with
      | 0 => by simp | 1 => by simp
      | m + 2 => by
        have hpow : y * y ^ (m + 2 - 2) = y ^ (m + 2 - 1) := by
          rw [show m + 2 - 2 = m by omega, show m + 2 - 1 = m + 1 by omega, pow_succ']
        linear_combination (↑(m + 2) : ℝ) * ((↑(m + 2) : ℝ) - 1) *
          kummerPolyCoeff n b (m + 2) * hpow
  have h2 : -y * kummerPolyDeriv n b y + (n : ℝ) * kummerPoly n b y =
      ∑ k ∈ Finset.range (n + 1), ((n : ℝ) - (k : ℝ)) * kummerPolyCoeff n b k * y ^ k := by
    simp only [kummerPolyDeriv, kummerPoly, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ match k with
      | 0 => by simp
      | m + 1 => by
        have hpow : y * y ^ (m + 1 - 1) = y ^ (m + 1) := by rw [Nat.add_sub_cancel, pow_succ']
        linear_combination -(((m + 1 : ℕ) : ℝ) * kummerPolyCoeff n b (m + 1)) * hpow
  have hshift : ∑ k ∈ Finset.range (n + 1), (k : ℝ) * (b + (k : ℝ) - 1) *
      kummerPolyCoeff n b k * y ^ (k - 1) = -∑ k ∈ Finset.range (n + 1),
        ((n : ℝ) - (k : ℝ)) * kummerPolyCoeff n b k * y ^ k := by
    rw [Finset.sum_range_succ']; simp only [Nat.cast_zero, zero_mul, add_zero]
    rw [Finset.sum_range_succ, show ((n : ℝ) - (n : ℝ)) * kummerPolyCoeff n b n * y ^ n = 0 by simp,
      add_zero, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hjn : j < n := Finset.mem_range.mp hj
    have hstep : ((j + 1 : ℕ) : ℝ) * (b + ((j + 1 : ℕ) : ℝ) - 1) * kummerPolyCoeff n b (j + 1) =
        -((n : ℝ) - (j : ℝ)) * kummerPolyCoeff n b j := by
      simp only [kummerPolyCoeff, ascPochhammer_succ_eval, Nat.factorial_succ]; push_cast
      field_simp [hb j hjn, ascPochhammer_eval_ne_zero_of_lt hjn.le hb,
        (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero j) : (j ! : ℝ) ≠ 0)]; ring
    rw [Nat.add_sub_cancel, ← neg_mul, ← neg_mul, ← hstep]
  linear_combination h1 + h2 + hshift

private def coordWeight (g : ℝ) (n : ℕ) (x : ℝ) : ℝ :=
  Real.exp (-(g * Real.exp (-x))) * (2 * g * Real.exp (-x)) ^ (g - (n : ℝ) - 1 / 2)

private lemma hasDerivAt_two_mul_exp_neg (c x : ℝ) :
    HasDerivAt (fun t ↦ c * Real.exp (-t)) (-(c * Real.exp (-x))) x :=
  (((Real.hasDerivAt_exp (-x)).comp x (hasDerivAt_neg x)).const_mul c).congr_deriv (by ring)

private lemma hasDerivAt_coordWeight {g : ℝ} (hg : 0 < g) (n : ℕ) (x : ℝ) :
    HasDerivAt (coordWeight g n)
      ((g * Real.exp (-x) - (g - (n : ℝ) - 1 / 2)) * coordWeight g n x) x := by
  let y : ℝ → ℝ := fun t ↦ 2 * g * Real.exp (-t)
  have hy_pos : ∀ t : ℝ, 0 < y t := fun t ↦ by dsimp only [y]; positivity
  have hg_deriv : HasDerivAt (fun t ↦ -(g * Real.exp (-t))) (g * Real.exp (-x)) x :=
    (hasDerivAt_two_mul_exp_neg g x).neg.congr_deriv (by ring)
  have hexp : HasDerivAt (fun t ↦ Real.exp (-(g * Real.exp (-t))))
      (g * Real.exp (-x) * Real.exp (-(g * Real.exp (-x)))) x :=
    ((Real.hasDerivAt_exp _).comp x hg_deriv).congr_deriv (by ring)
  have hpow : y x * (y x) ^ (g - (n : ℝ) - 1 / 2 - 1) = (y x) ^ (g - (n : ℝ) - 1 / 2) := by
    nth_rw 1 [← Real.rpow_one (y x)]; rw [← Real.rpow_add (hy_pos x)]; congr 1; ring
  have hrpow : HasDerivAt (fun t ↦ y t ^ (g - (n : ℝ) - 1 / 2))
      (-(g - (n : ℝ) - 1 / 2) * y x ^ (g - (n : ℝ) - 1 / 2)) x :=
    ((hasDerivAt_two_mul_exp_neg (2 * g) x).rpow_const (Or.inl (hy_pos x).ne')
      (p := g - (n : ℝ) - 1 / 2)).congr_deriv
      (by linear_combination -(g - (n : ℝ) - 1 / 2) * hpow)
  refine (hexp.mul hrpow).congr_deriv ?_; dsimp only [coordWeight, y]; ring

private lemma morseCoordPsi_eq_coordWeight_mul_kummerPoly (g G_n : ℝ) (n : ℕ) (x : ℝ) :
    morseCoordPsi g G_n n x =
      G_n * coordWeight g n x * kummerPoly n (2 * g - 2 * (n : ℝ)) (2 * g * Real.exp (-x)) := by
  rw [morseCoordPsi_apply, coordWeight, confluentHypergeometric_neg_natCast_eq_sum, kummerPoly]
  simp only [kummerPolyCoeff]; ring

private lemma hasDerivAt_morseCoordPsi_aux {g : ℝ} (hg : 0 < g) (G_n : ℝ) (n : ℕ) (x : ℝ) :
    HasDerivAt (morseCoordPsi g G_n n) (G_n * coordWeight g n x *
      ((g * Real.exp (-x) - (g - (n : ℝ) - 1 / 2)) *
          kummerPoly n (2 * g - 2 * (n : ℝ)) (2 * g * Real.exp (-x)) - 2 * g * Real.exp (-x) *
          kummerPolyDeriv n (2 * g - 2 * (n : ℝ)) (2 * g * Real.exp (-x)))) x := by
  rw [show morseCoordPsi g G_n n = fun t ↦ (G_n * coordWeight g n t) *
      kummerPoly n (2 * g - 2 * (n : ℝ)) (2 * g * Real.exp (-t)) from
    funext (morseCoordPsi_eq_coordWeight_mul_kummerPoly g G_n n)]
  have hf := (hasDerivAt_kummerPoly n (2 * g - 2 * (n : ℝ)) (2 * g * Real.exp (-x))).comp x
    (hasDerivAt_two_mul_exp_neg (2 * g) x)
  exact (((hasDerivAt_coordWeight hg n x).const_mul G_n).mul hf).congr_deriv
    (by dsimp only [Function.comp_def]; ring)

/-- Differentiability of the coordinate-space Morse wavefunction `morseCoordPsi` on $\mathbb{R}$. -/
theorem differentiable_morseCoordPsi {g : ℝ} (hg : 0 < g) (G_n : ℝ) (n : ℕ) :
    Differentiable ℝ (morseCoordPsi g G_n n) := fun x ↦
  (hasDerivAt_morseCoordPsi_aux hg G_n n x).differentiableAt

/-- First derivative property `HasDerivAt` for `morseCoordPsi`. -/
theorem hasDerivAt_morseCoordPsi {g : ℝ} (hg : 0 < g) (G_n : ℝ) (n : ℕ) (x : ℝ) :
    HasDerivAt (morseCoordPsi g G_n n) (deriv (morseCoordPsi g G_n n) x) x :=
  (differentiable_morseCoordPsi hg G_n n x).hasDerivAt

private lemma hasDerivAt_deriv_morseCoordPsi_aux {g : ℝ} (hg : 0 < g) (G_n : ℝ) (n : ℕ) (x : ℝ) :
    HasDerivAt (deriv (morseCoordPsi g G_n n)) (G_n * coordWeight g n x *
      (((g * Real.exp (-x) - (g - (n : ℝ) - 1 / 2)) ^ 2 - g * Real.exp (-x)) *
          kummerPoly n (2 * g - 2 * (n : ℝ)) (2 * g * Real.exp (-x)) +
        2 * g * Real.exp (-x) * (2 * g * Real.exp (-x)) *
          kummerPolyDeriv₂ n (2 * g - 2 * (n : ℝ)) (2 * g * Real.exp (-x)) +
        2 * g * Real.exp (-x) * (2 * g - 2 * (n : ℝ) - 2 * g * Real.exp (-x)) *
          kummerPolyDeriv n (2 * g - 2 * (n : ℝ)) (2 * g * Real.exp (-x)))) x := by
  rw [show deriv (morseCoordPsi g G_n n) = fun t ↦ (G_n * coordWeight g n t) *
      ((g * Real.exp (-t) - (g - (n : ℝ) - 1 / 2)) *
          kummerPoly n (2 * g - 2 * (n : ℝ)) (2 * g * Real.exp (-t)) -
        2 * g * Real.exp (-t) *
          kummerPolyDeriv n (2 * g - 2 * (n : ℝ)) (2 * g * Real.exp (-t))) from
    funext fun t ↦ (hasDerivAt_morseCoordPsi_aux hg G_n n t).deriv]
  have hy := hasDerivAt_two_mul_exp_neg (2 * g) x
  have hgy := (hasDerivAt_two_mul_exp_neg g x).sub_const (g - (n : ℝ) - 1 / 2)
  have hF : HasDerivAt (fun t ↦ kummerPoly n (2 * g - 2 * (n : ℝ)) (2 * g * Real.exp (-t)))
      (-(2 * g * Real.exp (-x)) * kummerPolyDeriv n (2 * g - 2 * (n : ℝ)) (2 * g * Real.exp (-x)))
      x := ((hasDerivAt_kummerPoly n (2 * g - 2 * (n : ℝ)) _).comp x hy).congr_deriv (by ring)
  have hFd : HasDerivAt (fun t ↦ kummerPolyDeriv n (2 * g - 2 * (n : ℝ)) (2 * g * Real.exp (-t)))
      (-(2 * g * Real.exp (-x)) * kummerPolyDeriv₂ n (2 * g - 2 * (n : ℝ)) (2 * g * Real.exp (-x)))
      x := ((hasDerivAt_kummerPolyDeriv n (2 * g - 2 * (n : ℝ)) _).comp x hy).congr_deriv (by ring)
  refine (((hasDerivAt_coordWeight hg n x).const_mul G_n).mul
    ((hgy.mul hF).sub (hy.mul hFd))).congr_deriv ?_
  simp only [Pi.sub_apply, Pi.mul_apply]; ring

/-- Differentiability of the first derivative of `morseCoordPsi` on $\mathbb{R}$. -/
theorem differentiable_deriv_morseCoordPsi {g : ℝ} (hg : 0 < g) (G_n : ℝ) (n : ℕ) :
    Differentiable ℝ (deriv (morseCoordPsi g G_n n)) := fun x ↦
  (hasDerivAt_deriv_morseCoordPsi_aux hg G_n n x).differentiableAt

/-- Second derivative property `HasDerivAt` for `morseCoordPsi`, showing
$\psi_n''(x) = (U(x) - E_n) \psi_n(x)$. -/
theorem hasDerivAt_deriv_morseCoordPsi {g : ℝ} (hg : 0 < g) (G_n : ℝ) {n : ℕ}
    (hb : ∀ k < n, 2 * g - 2 * (n : ℝ) + (k : ℝ) ≠ 0) (x : ℝ) :
    HasDerivAt (deriv (morseCoordPsi g G_n n))
      ((morsePotential g x - morseEnergy g n) * morseCoordPsi g G_n n x) x := by
  refine (hasDerivAt_deriv_morseCoordPsi_aux hg G_n n x).congr_deriv ?_
  rw [morseCoordPsi_eq_coordWeight_mul_kummerPoly, morsePotential_apply, morseEnergy_apply,
    show Real.exp (-2 * x) = Real.exp (-x) ^ 2 by rw [← Real.exp_nat_mul]; ring_nf]
  linear_combination (G_n * coordWeight g n x * (2 * g * Real.exp (-x))) *
    kummerPoly_ode n hb (2 * g * Real.exp (-x))

/-- Coordinate-space Schrödinger equation $-\psi_n''(x) + U(x)\psi_n(x) = E_n \psi_n(x)$ for the
Morse potential wavefunction $\psi_n$. -/
theorem morseCoordPsi_schrodinger {g : ℝ} (hg : 0 < g) (G_n : ℝ) {n : ℕ}
    (hb : ∀ k < n, 2 * g - 2 * (n : ℝ) + (k : ℝ) ≠ 0) (x : ℝ) :
    -deriv (deriv (morseCoordPsi g G_n n)) x + morsePotential g x * morseCoordPsi g G_n n x =
      morseEnergy g n * morseCoordPsi g G_n n x := by
  rw [(hasDerivAt_deriv_morseCoordPsi hg G_n hb x).deriv]; ring

/-- Coordinate-space Schrödinger equation for bound states $n \le \lfloor g - 1/2 \rfloor$ with
$1/2 \le g$. -/
theorem morseCoordPsi_schrodinger_boundState {g : ℝ} (hg : 1 / 2 ≤ g) (G_n : ℝ) {n : ℕ}
    (hn : n ≤ morseBoundCount g) (x : ℝ) :
    -deriv (deriv (morseCoordPsi g G_n n)) x + morsePotential g x * morseCoordPsi g G_n n x =
      morseEnergy g n * morseCoordPsi g G_n n x :=
  morseCoordPsi_schrodinger (by linarith) G_n (fun k _ ↦ boundState_two_sub_two_ne_zero hg hn k) x

/-! ### 4. Fourier Representation and Momentum Difference Equation -/

/-- Unitary Fourier transform $\mathcal{F}[f](p) = \frac{1}{\sqrt{2\pi}} \int_{-\infty}^{\infty}
e^{-\mathrm{i} p x} f(x)\,\mathrm{d}x$. -/
@[nolint defsWithUnderscore]
def morseFourier (f : ℝ → ℂ) (p : ℝ) : ℂ :=
  (Real.sqrt (2 * Real.pi) : ℂ)⁻¹ *
    ∫ x : ℝ, Complex.exp (-Complex.I * (p : ℂ) * (x : ℂ)) * f x

/-- Function-level unfolding of `morseFourier`. -/
theorem morseFourier_def : morseFourier = fun (f : ℝ → ℂ) (p : ℝ) ↦
    (Real.sqrt (2 * Real.pi) : ℂ)⁻¹ *
      ∫ x : ℝ, Complex.exp (-Complex.I * (p : ℂ) * (x : ℂ)) * f x := by rfl

/-- Pointwise evaluation formula for `morseFourier`. -/
@[simp]
theorem morseFourier_apply (f : ℝ → ℂ) (p : ℝ) : morseFourier f p =
    (Real.sqrt (2 * Real.pi) : ℂ)⁻¹ *
      ∫ x : ℝ, Complex.exp (-Complex.I * (p : ℂ) * (x : ℂ)) * f x := by rfl

/-- Left scalar linearity of `morseFourier`. -/
theorem morseFourier_const_mul (c : ℂ) (f : ℝ → ℂ) (p : ℝ) :
    morseFourier (fun x ↦ c * f x) p = c * morseFourier f p := by
  simp only [morseFourier_apply]
  rw [show (fun x : ℝ ↦ Complex.exp (-Complex.I * (p : ℂ) * (x : ℂ)) * (c * f x)) =
      fun x : ℝ ↦ c * (Complex.exp (-Complex.I * (p : ℂ) * (x : ℂ)) * f x) from
    funext fun x ↦ by ring, integral_const_mul]; ring

/-- Additivity of `morseFourier` on integrable functions. -/
theorem morseFourier_add {f g : ℝ → ℂ} {p : ℝ}
    (hf : Integrable (fun x : ℝ ↦ Complex.exp (-Complex.I * (p : ℂ) * (x : ℂ)) * f x))
    (hg : Integrable (fun x : ℝ ↦ Complex.exp (-Complex.I * (p : ℂ) * (x : ℂ)) * g x)) :
    morseFourier (fun x ↦ f x + g x) p = morseFourier f p + morseFourier g p := by
  simp only [morseFourier_apply, mul_add]; rw [integral_add hf hg]; ring

/-- Subtraction linearity of `morseFourier` on integrable functions. -/
theorem morseFourier_sub {f g : ℝ → ℂ} {p : ℝ}
    (hf : Integrable (fun x : ℝ ↦ Complex.exp (-Complex.I * (p : ℂ) * (x : ℂ)) * f x))
    (hg : Integrable (fun x : ℝ ↦ Complex.exp (-Complex.I * (p : ℂ) * (x : ℂ)) * g x)) :
    morseFourier (fun x ↦ f x - g x) p = morseFourier f p - morseFourier g p := by
  simp only [morseFourier_apply, mul_sub]; rw [integral_sub hf hg]; ring

/-- Negation linearity of `morseFourier`. -/
theorem morseFourier_neg (f : ℝ → ℂ) (p : ℝ) :
    morseFourier (fun x ↦ -f x) p = -morseFourier f p := by
  simp only [morseFourier_apply, mul_neg, integral_neg]

private lemma integrable_finset_sum_fun {ι : Type*} (s : Finset ι) {f : ι → ℝ → ℂ}
    (hf : ∀ i ∈ s, Integrable (f i)) : Integrable (fun x : ℝ ↦ ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma integral_finset_sum_fun {ι : Type*} (s : Finset ι) {f : ι → ℝ → ℂ}
    (hf : ∀ i ∈ s, Integrable (f i)) : (∫ x : ℝ, ∑ i ∈ s, f i x) = ∑ i ∈ s, ∫ x : ℝ, f i x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    rw [integral_add (hf a (Finset.mem_insert_self a s))
      (integrable_finset_sum_fun s fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)),
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

private lemma integrable_fourier_kernel_mul {f : ℝ → ℂ} (hf : Integrable f) (p : ℝ) :
    Integrable (fun x : ℝ ↦ Complex.exp (-Complex.I * (p : ℂ) * (x : ℂ)) * f x) := by
  refine hf.mono ((Continuous.aestronglyMeasurable (by fun_prop)).mul hf.aestronglyMeasurable)
    (Eventually.of_forall fun x ↦ ?_)
  rw [norm_mul, Complex.norm_exp, show (-Complex.I * (p : ℂ) * (x : ℂ)).re = 0 by simp,
    Real.exp_zero, one_mul]

/-- Integration-by-parts derivative identity for `morseFourier`:
$\mathcal{F}[f'](p) = \mathrm{i} p \mathcal{F}[f](p)$. -/
theorem morseFourier_deriv {f : ℝ → ℂ} (hf : Differentiable ℝ f) (hint₀ : Integrable f)
    (hint₁ : Integrable (deriv f)) (p : ℝ) :
    morseFourier (deriv f) p = Complex.I * (p : ℂ) * morseFourier f p := by
  let u : ℝ → ℂ := fun t ↦ Complex.exp (-Complex.I * (p : ℂ) * (t : ℂ))
  let u' : ℝ → ℂ := fun t ↦ (-Complex.I * (p : ℂ)) * u t
  have hu : ∀ x : ℝ, HasDerivAt u (u' x) x := fun x ↦ by
    have hlin : HasDerivAt (fun t : ℝ ↦ -Complex.I * (p : ℂ) * (t : ℂ))
        (-Complex.I * (p : ℂ)) x := by
      simpa using (Complex.ofRealCLM.hasDerivAt (x := x)).const_mul (-Complex.I * (p : ℂ))
    exact ((Complex.hasDerivAt_exp _).comp x hlin).congr_deriv (by dsimp [u, u']; ring)
  have hibp := MeasureTheory.integral_mul_deriv_eq_deriv_mul_of_integrable
    (u := u) (u' := u') (v := f) (v' := deriv f) (fun x _ ↦ hu x) (fun x _ ↦ (hf x).hasDerivAt)
    (integrable_fourier_kernel_mul hint₁ p)
    ((integrable_fourier_kernel_mul hint₀ p).const_mul (-Complex.I * (p : ℂ)) |>.congr
      (Eventually.of_forall fun x ↦ by dsimp [u, u']; ring))
    (integrable_fourier_kernel_mul hint₀ p)
  simp only [morseFourier_apply]
  change (Real.sqrt (2 * Real.pi) : ℂ)⁻¹ * ∫ x : ℝ, u x * deriv f x =
    Complex.I * (p : ℂ) * ((Real.sqrt (2 * Real.pi) : ℂ)⁻¹ * ∫ x : ℝ, u x * f x)
  rw [hibp, show (fun x : ℝ ↦ u' x * f x) = fun x : ℝ ↦ (-Complex.I * (p : ℂ)) * (u x * f x) from
    funext fun x ↦ by dsimp [u, u']; ring, integral_const_mul]; ring

/-- Integration-by-parts second-derivative identity for `morseFourier`:
$\mathcal{F}[-f''](p) = p^2 \mathcal{F}[f](p)$. -/
theorem morseFourier_neg_deriv_deriv {f : ℝ → ℂ} (hf₁ : Differentiable ℝ f)
    (hf₂ : Differentiable ℝ (deriv f)) (hint₀ : Integrable f) (hint₁ : Integrable (deriv f))
    (hint₂ : Integrable (deriv (deriv f))) (p : ℝ) :
    morseFourier (fun x ↦ -deriv (deriv f) x) p = (p : ℂ) ^ 2 * morseFourier f p := by
  rw [morseFourier_neg, morseFourier_deriv hf₂ hint₁ hint₂ p, morseFourier_deriv hf₁ hint₀ hint₁ p,
    show -(Complex.I * (p : ℂ) * (Complex.I * (p : ℂ) * morseFourier f p)) =
      -(Complex.I ^ 2) * (p : ℂ) ^ 2 * morseFourier f p by ring, Complex.I_sq]; ring

private lemma ascPochhammer_mul_Gamma_eq_Gamma_add (s : ℂ) {k : ℕ}
    (hs : ∀ j < k, s + (j : ℂ) ≠ 0) :
    (ascPochhammer ℂ k).eval s * Complex.Gamma s = Complex.Gamma (s + (k : ℂ)) := by
  induction k with
  | zero => simp
  | succ m ih =>
    rw [ascPochhammer_succ_eval, Nat.cast_succ, ← add_assoc,
      Complex.Gamma_add_one _ (hs m (Nat.lt_succ_self m)),
      ← ih (fun j hj ↦ hs j (Nat.lt_succ_of_lt hj))]; ring

private lemma real_two_mul_rpow_mul_pow {g : ℝ} (hg : 0 < g) (ν x : ℝ) (k : ℕ) :
    ((2 * g * Real.exp (-x)) ^ ν * (2 * g * Real.exp (-x)) ^ k : ℝ) =
      2 ^ (ν + (k : ℝ)) * (g * Real.exp (-x)) ^ (ν + (k : ℝ)) := by
  have h2gx : 0 < g * Real.exp (-x) := by positivity
  rw [← Real.rpow_natCast (2 * g * Real.exp (-x)) k,
    ← Real.rpow_add (by positivity : 0 < 2 * g * Real.exp (-x)),
    show 2 * g * Real.exp (-x) = 2 * (g * Real.exp (-x)) by ring,
    Real.mul_rpow (by norm_num) h2gx.le]

private lemma integrable_exp_rpow_of_pos {g α : ℝ} (hg : 0 < g) (q : ℂ)
    (hq : 0 < α + (Complex.I * q).re) :
    Integrable (fun x : ℝ ↦ Complex.exp (-Complex.I * q * (x : ℂ)) *
        ((Real.exp (-(g * Real.exp (-x))) * (g * Real.exp (-x)) ^ α : ℝ) : ℂ)) ∧
      (∫ x : ℝ, Complex.exp (-Complex.I * q * (x : ℂ)) *
        ((Real.exp (-(g * Real.exp (-x))) * (g * Real.exp (-x)) ^ α : ℝ) : ℂ)) =
        (g : ℂ) ^ (-Complex.I * q) * Complex.Gamma ((α : ℂ) + Complex.I * q) := by
  let a : ℂ := (α : ℂ) + Complex.I * q
  have ha_re : 0 < a.re := by simpa [a] using hq
  let G : ℝ → ℂ := fun t ↦
    (g : ℂ) ^ (α : ℂ) * (t : ℂ) ^ (a - 1) * Complex.exp (-(g : ℂ) * (t : ℂ))
  have hG_int : IntegrableOn G (Set.Ioi 0) := by
    have hgamma := (MeasureTheory.integrableOn_Ioi_comp_mul_left_iff
      (fun x : ℝ ↦ Real.exp (-x) * x ^ (a.re - 1)) 0 hg).mpr
      (by simpa [mul_zero] using Real.GammaIntegral_convergent ha_re)
    have hscale : IntegrableOn
        (fun t : ℝ ↦ (g ^ (a.re - 1))⁻¹ * (Real.exp (-(g * t)) * (g * t) ^ (a.re - 1)))
        (Set.Ioi 0) := hgamma.const_mul _
    have hdom : IntegrableOn (fun t : ℝ ↦ t ^ (a.re - 1) * Real.exp (-(g * t))) (Set.Ioi 0) := by
      refine hscale.congr_fun (fun t (ht : 0 < t) ↦ ?_) measurableSet_Ioi
      dsimp only; rw [Real.mul_rpow hg.le ht.le]; field_simp [(Real.rpow_pos_of_pos hg _).ne']
    refine (hdom.const_mul ‖(g : ℂ) ^ (α : ℂ)‖).mono' (ContinuousOn.aestronglyMeasurable
      ((continuousOn_const.mul (ContinuousOn.cpow_const Complex.continuous_ofReal.continuousOn
        fun t (ht : 0 < t) ↦ Or.inl (by simpa using ht))).mul (by fun_prop)) measurableSet_Ioi) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 0 < t)
    dsimp only [G]
    rw [norm_mul, norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos ht, Complex.sub_re,
      Complex.one_re, Complex.norm_exp, show (-(g : ℂ) * (t : ℂ)).re = -(g * t) by simp, mul_assoc]
  have hcomp_eq : (fun y : ℝ ↦ Real.exp y • G (Real.exp y)) = fun y : ℝ ↦
      Complex.exp (Complex.I * q * (y : ℂ)) *
        ((Real.exp (-(g * Real.exp y)) * (g * Real.exp y) ^ α : ℝ) : ℂ) := by
    ext y; dsimp only [G]
    have hexp_pos := Real.exp_pos y
    have hexp_ne : (Real.exp y : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hexp_pos.ne'
    rw [Complex.real_smul, show (Real.exp y : ℂ) * ((g : ℂ) ^ (α : ℂ) * (Real.exp y : ℂ) ^ (a - 1) *
        Complex.exp (-(g : ℂ) * (Real.exp y : ℂ))) = (g : ℂ) ^ (α : ℂ) * ((Real.exp y : ℂ) ^
          (1 : ℂ) * (Real.exp y : ℂ) ^ (a - 1)) * Complex.exp (-(g : ℂ) * (Real.exp y : ℂ)) by
        rw [Complex.cpow_one]; ring, ← Complex.cpow_add _ _ hexp_ne,
      show (1 : ℂ) + (a - 1) = a by ring, Complex.cpow_add _ _ hexp_ne,
      show (Real.exp y : ℂ) ^ (Complex.I * q) = Complex.exp (Complex.I * q * (y : ℂ)) from by
        rw [Complex.cpow_def_of_ne_zero hexp_ne, ← Complex.ofReal_log hexp_pos.le,
          Real.log_exp]; ring_nf,
      show Complex.exp (-(g : ℂ) * (Real.exp y : ℂ)) = ((Real.exp (-(g * Real.exp y)) : ℝ) : ℂ)
        from by rw [Complex.ofReal_exp]; push_cast; ring, Complex.ofReal_mul]
    have hg_pow : (g : ℂ) ^ (α : ℂ) * (Real.exp y : ℂ) ^ (α : ℂ) =
        (((g * Real.exp y) ^ α : ℝ) : ℂ) := by
      rw [← Complex.ofReal_cpow hg.le, ← Complex.ofReal_cpow hexp_pos.le, ← Complex.ofReal_mul,
        ← Real.mul_rpow hg.le hexp_pos.le]
    linear_combination Complex.exp (Complex.I * q * (y : ℂ)) *
      (Real.exp (-(g * Real.exp y)) : ℂ) * hg_pow
  have hint_pos : Integrable (fun y : ℝ ↦ Complex.exp (Complex.I * q * (y : ℂ)) *
      ((Real.exp (-(g * Real.exp y)) * (g * Real.exp y) ^ α : ℝ) : ℂ)) :=
    hcomp_eq ▸ (MeasureTheory.integrable_comp_exp G).mpr hG_int
  refine ⟨by simpa only [Complex.ofReal_neg, mul_neg, neg_mul, neg_neg] using hint_pos.comp_neg, ?_⟩
  rw [show (∫ x : ℝ, Complex.exp (-Complex.I * q * (x : ℂ)) *
        ((Real.exp (-(g * Real.exp (-x))) * (g * Real.exp (-x)) ^ α : ℝ) : ℂ)) =
      ∫ y : ℝ, Complex.exp (Complex.I * q * (y : ℂ)) *
        ((Real.exp (-(g * Real.exp y)) * (g * Real.exp y) ^ α : ℝ) : ℂ) from by
      rw [← MeasureTheory.integral_neg_eq_self]; congr 1 with y; simp [mul_neg, neg_mul],
    ← hcomp_eq, MeasureTheory.integral_comp_exp,
    show G = fun t : ℝ ↦ (g : ℂ) ^ (α : ℂ) * ((t : ℂ) ^ (a - 1) * Complex.exp (-((g : ℂ) * t)))
      from funext fun t ↦ by dsimp only [G]; ring, MeasureTheory.integral_const_mul,
    show (∫ t : ℝ in Set.Ioi 0, (t : ℂ) ^ (a - 1) * Complex.exp (-((g : ℂ) * (t : ℂ)))) =
      (1 / (g : ℂ)) ^ a * Complex.Gamma a from by
      simpa only [Complex.ofReal_mul] using Complex.integral_cpow_mul_exp_neg_mul_Ioi ha_re hg]
  have hg_ne : (g : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hg.ne'
  rw [show (1 / (g : ℂ)) ^ a = (g : ℂ) ^ (-a) from by
      rw [one_div, Complex.cpow_def_of_ne_zero (inv_ne_zero hg_ne),
        Complex.cpow_def_of_ne_zero hg_ne, ← Complex.ofReal_inv,
        ← Complex.ofReal_log (inv_pos.mpr hg).le, Real.log_inv, Complex.ofReal_neg,
        Complex.ofReal_log hg.le]; ring_nf,
    ← mul_assoc, ← Complex.cpow_add _ _ hg_ne, show (α : ℂ) + -a = -Complex.I * q by
      dsimp only [a]; ring]

private lemma ascPochhammer_ofReal_eval (m : ℕ) (r : ℝ) :
    (((ascPochhammer ℝ m).eval r : ℝ) : ℂ) = (ascPochhammer ℂ m).eval (r : ℂ) := by
  induction m with
  | zero => simp
  | succ j ih =>
    rw [ascPochhammer_succ_eval, ascPochhammer_succ_eval, Complex.ofReal_mul, ih]; push_cast; rfl

private lemma fourier_complex_morseCoordPsi {g : ℝ} (hg : 0 < g) (G_n : ℝ) (n : ℕ)
    {q : ℂ} (hq : 0 < g - (n : ℝ) - 1 / 2 + (Complex.I * q).re) :
    Integrable (fun x : ℝ ↦
      Complex.exp (-Complex.I * q * (x : ℂ)) * (morseCoordPsi g G_n n x : ℂ)) ∧
      (Real.sqrt (2 * Real.pi) : ℂ)⁻¹ *
        (∫ x : ℝ, Complex.exp (-Complex.I * q * (x : ℂ)) * (morseCoordPsi g G_n n x : ℂ)) =
        morseMomPsiSD (g : ℂ) ((G_n : ℂ) * (2 : ℂ) ^ ((g : ℂ) - (n : ℂ) - 1 / 2) /
          (Real.sqrt (2 * Real.pi) : ℂ)) n q := by
  let ν : ℝ := g - (n : ℝ) - 1 / 2
  let b : ℝ := 2 * g - 2 * (n : ℝ)
  let term : ℕ → ℝ → ℂ := fun k x ↦
    ((G_n : ℂ) * (kummerPolyCoeff n b k : ℂ) * ((2 : ℝ) : ℂ) ^ ((ν + (k : ℝ) : ℝ) : ℂ)) *
      (Complex.exp (-Complex.I * q * (x : ℂ)) *
        ((Real.exp (-(g * Real.exp (-x))) * (g * Real.exp (-x)) ^ (ν + (k : ℝ)) : ℝ) : ℂ))
  have hterm_prop : ∀ k : ℕ, Integrable (term k) ∧ (∫ x : ℝ, term k x) =
      ((G_n : ℂ) * (kummerPolyCoeff n b k : ℂ) * (2 : ℂ) ^ ((ν + (k : ℝ) : ℝ) : ℂ)) *
        ((g : ℂ) ^ (-Complex.I * q) *
          Complex.Gamma (((ν + (k : ℝ) : ℝ) : ℂ) + Complex.I * q)) := fun k ↦ by
    have hk0 : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
    obtain ⟨hint, heval⟩ :=
      integrable_exp_rpow_of_pos (α := ν + k) hg q (by dsimp only [ν]; linarith)
    exact ⟨hint.const_mul _, by rw [integral_const_mul, heval, Complex.ofReal_ofNat]⟩
  have hfun : (fun x : ℝ ↦ Complex.exp (-Complex.I * q * (x : ℂ)) *
      (morseCoordPsi g G_n n x : ℂ)) = fun x : ℝ ↦ ∑ k ∈ Finset.range (n + 1), term k x := by
    ext x; rw [morseCoordPsi_eq_coordWeight_mul_kummerPoly, coordWeight, kummerPoly]
    have hsum_r : G_n * (Real.exp (-(g * Real.exp (-x))) * (2 * g * Real.exp (-x)) ^ ν) *
        ∑ k ∈ Finset.range (n + 1), kummerPolyCoeff n b k * (2 * g * Real.exp (-x)) ^ k =
        ∑ k ∈ Finset.range (n + 1), (G_n * kummerPolyCoeff n b k * 2 ^ (ν + (k : ℝ))) *
          (Real.exp (-(g * Real.exp (-x))) * (g * Real.exp (-x)) ^ (ν + (k : ℝ))) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ ↦ ?_
      linear_combination (G_n * kummerPolyCoeff n b k * Real.exp (-(g * Real.exp (-x)))) *
        real_two_mul_rpow_mul_pow hg ν x k
    change Complex.exp (-Complex.I * q * (x : ℂ)) * ((G_n * (Real.exp (-(g * Real.exp (-x))) *
      (2 * g * Real.exp (-x)) ^ ν) * ∑ k ∈ Finset.range (n + 1),
        kummerPolyCoeff n b k * (2 * g * Real.exp (-x)) ^ k : ℝ) : ℂ) = _
    rw [hsum_r, Complex.ofReal_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_; dsimp only [term]
    rw [Complex.ofReal_mul, Complex.ofReal_mul, Complex.ofReal_mul,
      Complex.ofReal_cpow (by norm_num : (0 : ℝ) ≤ 2)]; ring
  rw [hfun]; refine ⟨integrable_finset_sum_fun _ fun k _ ↦ (hterm_prop k).1, ?_⟩
  rw [integral_finset_sum_fun _ fun k _ ↦ (hterm_prop k).1]; simp_rw [(hterm_prop _).2]
  rw [morseMomPsiSD_apply, Hypergeometric.ordinaryHypergeometric_neg_natCast_eq_sum_ascPochhammer]
  let s : ℂ := (ν : ℂ) + Complex.I * q
  have hs_pos : ∀ j : ℕ, s + (j : ℂ) ≠ 0 := fun j hj ↦ by
    have hre := congrArg Complex.re hj
    simp only [s, Complex.add_re, Complex.ofReal_re, Complex.natCast_re, Complex.zero_re] at hre
    have hj0 : (0 : ℝ) ≤ (j : ℝ) := Nat.cast_nonneg j; dsimp only [ν] at hre; linarith
  have hterm_eq (k : ℕ) : (G_n : ℂ) * (kummerPolyCoeff n b k : ℂ) *
      (2 : ℂ) ^ ((ν + (k : ℝ) : ℝ) : ℂ) * ((g : ℂ) ^ (-Complex.I * q) *
        Complex.Gamma (((ν + (k : ℝ) : ℝ) : ℂ) + Complex.I * q)) =
      (G_n : ℂ) * (2 : ℂ) ^ ((g : ℂ) - (n : ℂ) - 1 / 2) *
        Complex.Gamma ((g : ℂ) - (n : ℂ) - 1 / 2 + Complex.I * q) * (g : ℂ) ^ (-Complex.I * q) *
        (((ascPochhammer ℂ k).eval (-(n : ℂ)) *
          (ascPochhammer ℂ k).eval ((g : ℂ) - (n : ℂ) - 1 / 2 + Complex.I * q)) /
          ((k ! : ℂ) * (ascPochhammer ℂ k).eval (2 * (g : ℂ) - 2 * (n : ℂ))) * (2 : ℂ) ^ k) := by
    rw [show ((ν + (k : ℝ) : ℝ) : ℂ) + Complex.I * q = s + (k : ℂ) by
          dsimp only [s]; push_cast; ring,
      ← ascPochhammer_mul_Gamma_eq_Gamma_add s (fun j _ ↦ hs_pos j),
      show (2 : ℂ) ^ ((ν + (k : ℝ) : ℝ) : ℂ) = (2 : ℂ) ^ (ν : ℂ) * (2 : ℂ) ^ k by
        push_cast; rw [Complex.cpow_add _ _ (by norm_num : (2 : ℂ) ≠ 0), Complex.cpow_natCast],
      show (kummerPolyCoeff n b k : ℂ) = (ascPochhammer ℂ k).eval (-(n : ℂ)) /
          ((ascPochhammer ℂ k).eval (2 * (g : ℂ) - 2 * (n : ℂ)) * (k ! : ℂ)) by
        dsimp only [kummerPolyCoeff, b]; push_cast
        rw [ascPochhammer_ofReal_eval k (-(n : ℝ)),
          ascPochhammer_ofReal_eval k (2 * g - 2 * (n : ℝ))]; push_cast; rfl,
      show s = (g : ℂ) - (n : ℂ) - 1 / 2 + Complex.I * q by dsimp only [s, ν]; push_cast; ring,
      show (ν : ℂ) = (g : ℂ) - (n : ℂ) - 1 / 2 by dsimp only [ν]; push_cast; ring]; ring
  rw [Finset.sum_congr rfl fun k _ ↦ hterm_eq k, ← Finset.mul_sum]; ring

private lemma fourier_complex_morseCoordPsi_shift {g : ℝ} (hg : 0 < g) (G_n : ℝ) {n : ℕ}
    (hn : (n : ℝ) < g - 1 / 2) (j : ℕ) (p : ℝ) :
    Integrable (fun x : ℝ ↦ Complex.exp (-Complex.I * (p : ℂ) * (x : ℂ)) *
        ((Real.exp (-(j : ℝ) * x) * morseCoordPsi g G_n n x : ℝ) : ℂ)) ∧
      morseFourier (fun x ↦ ((Real.exp (-(j : ℝ) * x) * morseCoordPsi g G_n n x : ℝ) : ℂ)) p =
        shiftOp (j : ℤ) (fun q ↦ morseMomPsiSD (g : ℂ)
          ((G_n : ℂ) * (2 : ℂ) ^ ((g : ℂ) - (n : ℂ) - 1 / 2) /
            (Real.sqrt (2 * Real.pi) : ℂ)) n q) (p : ℂ) := by
  have hq : 0 < g - (n : ℝ) - 1 / 2 + (Complex.I * ((p : ℂ) - (j : ℂ) * Complex.I)).re := by
    rw [show (Complex.I * ((p : ℂ) - (j : ℂ) * Complex.I)).re = (j : ℝ) by simp]
    have hj0 : (0 : ℝ) ≤ (j : ℝ) := Nat.cast_nonneg j; linarith
  obtain ⟨hint, heval⟩ :=
    fourier_complex_morseCoordPsi hg G_n n (q := (p : ℂ) - (j : ℂ) * Complex.I) hq
  have hfn : (fun x : ℝ ↦ Complex.exp (-Complex.I * ((p : ℂ) - (j : ℂ) * Complex.I) * (x : ℂ)) *
        (morseCoordPsi g G_n n x : ℂ)) = fun x : ℝ ↦ Complex.exp (-Complex.I * (p : ℂ) * (x : ℂ)) *
        ((Real.exp (-(j : ℝ) * x) * morseCoordPsi g G_n n x : ℝ) : ℂ) := by
    ext x; have hI := Complex.I_sq
    rw [show Complex.exp (-Complex.I * ((p : ℂ) - (j : ℂ) * Complex.I) * (x : ℂ)) =
        Complex.exp (-Complex.I * (p : ℂ) * (x : ℂ)) * ((Real.exp (-(j : ℝ) * x) : ℝ) : ℂ) from
      by rw [Complex.ofReal_exp, ← Complex.exp_add]; congr 1; push_cast
         linear_combination ((j : ℂ) * (x : ℂ)) * hI, Complex.ofReal_mul]; ring
  refine ⟨hfn ▸ hint, ?_⟩; rw [morseFourier_apply, shiftOp_apply, Int.cast_natCast, ← heval, hfn]

/-- Integrability of $x \mapsto e^{-\mathrm{i} p x} \psi_n(x)$ on $\mathbb{R}$ for $0 < g$ and
$n < g - 1/2$. -/
theorem integrable_exp_mul_morseCoordPsi {g : ℝ} (hg : 0 < g) (G_n : ℝ) {n : ℕ}
    (hn : (n : ℝ) < g - 1 / 2) (p : ℝ) :
    Integrable (fun x : ℝ ↦
      Complex.exp (-Complex.I * (p : ℂ) * (x : ℂ)) * (morseCoordPsi g G_n n x : ℂ)) :=
  (fourier_complex_morseCoordPsi hg G_n n (q := (p : ℂ)) (by simp; linarith)).1

/-- Integrability of $x \mapsto e^{-\mathrm{i} p x} e^{-j x} \psi_n(x)$ on $\mathbb{R}$ for
$0 < g$, $n < g - 1/2$, and $j \in \mathbb{N}$. -/
theorem integrable_exp_neg_mul_morseCoordPsi {g : ℝ} (hg : 0 < g) (G_n : ℝ) {n : ℕ}
    (hn : (n : ℝ) < g - 1 / 2) (j : ℕ) (p : ℝ) :
    Integrable (fun x : ℝ ↦ Complex.exp (-Complex.I * (p : ℂ) * (x : ℂ)) *
        ((Real.exp (-(j : ℝ) * x) * morseCoordPsi g G_n n x : ℝ) : ℂ)) :=
  (fourier_complex_morseCoordPsi_shift hg G_n hn j p).1

/-- Exact Fourier transform of the coordinate-space Morse wavefunction:
$\mathcal{F}[\psi_n](p) = \Psi_n^{\mathrm{SD}}(p)$. -/
theorem morseFourier_morseCoordPsi {g : ℝ} (hg : 0 < g) (G_n : ℝ) {n : ℕ}
    (hn : (n : ℝ) < g - 1 / 2) (p : ℝ) :
    morseFourier (fun x ↦ (morseCoordPsi g G_n n x : ℂ)) p = morseMomPsiSD (g : ℂ)
      ((G_n : ℂ) * (2 : ℂ) ^ ((g : ℂ) - (n : ℂ) - 1 / 2) / (Real.sqrt (2 * Real.pi) : ℂ))
      n (p : ℂ) := by
  rw [morseFourier_apply]
  exact (fourier_complex_morseCoordPsi hg G_n n (q := (p : ℂ)) (by simp; linarith)).2

/-- Exponential shift rule in momentum space:
$\mathcal{F}[e^{-j x} \psi_n](p) = (T^j \Psi_n^{\mathrm{SD}})(p)$. -/
theorem morseFourier_exp_neg_mul_morseCoordPsi {g : ℝ} (hg : 0 < g) (G_n : ℝ) {n : ℕ}
    (hn : (n : ℝ) < g - 1 / 2) (j : ℕ) (p : ℝ) :
    morseFourier (fun x ↦ ((Real.exp (-(j : ℝ) * x) * morseCoordPsi g G_n n x : ℝ) : ℂ)) p =
      shiftOp (j : ℤ) (fun q ↦ morseMomPsiSD (g : ℂ)
        ((G_n : ℂ) * (2 : ℂ) ^ ((g : ℂ) - (n : ℂ) - 1 / 2) / (Real.sqrt (2 * Real.pi) : ℂ))
        n q) (p : ℂ) := (fourier_complex_morseCoordPsi_shift hg G_n hn j p).2

/-- Threshold sharpness for `integrable_exp_mul_morseCoordPsi` and `morseFourier_morseCoordPsi`:
at the zero-energy threshold $g = n + 1/2$ ($n \le \lfloor g - 1/2 \rfloor$ with
$\neg(n < g - 1/2)$), for any $G_n \ne 0$ and $p \in \mathbb{R}$, $\psi_n(x) \to G_n$ as
$x \to +\infty$, so $x \mapsto e^{-\mathrm{i} p x}\psi_n(x)$ is not Lebesgue integrable on
$\mathbb{R}$. -/
theorem not_integrable_exp_mul_morseCoordPsi_threshold (n : ℕ) {G_n : ℝ} (hG : G_n ≠ 0)
    (p : ℝ) :
    let g : ℝ := (n : ℝ) + 1 / 2
    n ≤ morseBoundCount g ∧ ¬ ((n : ℝ) < g - 1 / 2) ∧
      ¬ Integrable (fun x : ℝ ↦
        Complex.exp (-Complex.I * (p : ℂ) * (x : ℂ)) * (morseCoordPsi g G_n n x : ℂ)) := by
  intro g
  have hbc : morseBoundCount g = n := by
    have hfl : ⌊g - 1 / 2⌋ = (n : ℤ) := by
      have : g - 1 / 2 = (n : ℝ) := by dsimp [g]; ring
      rw [this, Int.floor_natCast]
    rw [morseBoundCount_apply, hfl, Int.toNat_natCast]
  refine ⟨hbc.symm.le, by dsimp [g]; linarith, fun hint ↦ ?_⟩
  have hexp0 : Tendsto (fun x : ℝ ↦ Real.exp (-x)) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot
  have hk0 : kummerPoly n (2 * g - 2 * (n : ℝ)) 0 = 1 := by
    rw [kummerPoly, Finset.sum_range_succ']
    have h0 : kummerPolyCoeff n (2 * g - 2 * (n : ℝ)) 0 * (0 : ℝ) ^ 0 = 1 := by
      simp [kummerPolyCoeff]
    have hsum0 : ∑ k ∈ Finset.range n,
        kummerPolyCoeff n (2 * g - 2 * (n : ℝ)) (k + 1) * (0 : ℝ) ^ (k + 1) = 0 :=
      Finset.sum_eq_zero fun k _ ↦ by simp [zero_pow (Nat.succ_ne_zero k)]
    rw [hsum0, h0, zero_add]
  have hcont_k : Continuous (fun y : ℝ ↦ kummerPoly n (2 * g - 2 * (n : ℝ)) y) := by
    unfold kummerPoly; fun_prop
  have hlim_k : Tendsto (fun x : ℝ ↦ kummerPoly n (2 * g - 2 * (n : ℝ)) (2 * g * Real.exp (-x)))
      atTop (𝓝 1) := by
    simpa only [Function.comp_def, mul_zero, hk0] using
      (hcont_k.continuousAt.tendsto).comp (tendsto_const_nhds.mul hexp0)
  have hlim_exp : Tendsto (fun x : ℝ ↦ Real.exp (-(g * Real.exp (-x)))) atTop (𝓝 1) := by
    simpa only [Function.comp_def, mul_zero, neg_zero, Real.exp_zero] using
      (Real.continuous_exp.continuousAt.tendsto).comp ((tendsto_const_nhds.mul hexp0).neg)
  have hlim_psi : Tendsto (fun x : ℝ ↦ morseCoordPsi g G_n n x) atTop (𝓝 G_n) := by
    have hfn : (fun x : ℝ ↦ morseCoordPsi g G_n n x) =
        fun x : ℝ ↦ G_n * Real.exp (-(g * Real.exp (-x))) *
          kummerPoly n (2 * g - 2 * (n : ℝ)) (2 * g * Real.exp (-x)) := by
      ext x
      rw [morseCoordPsi_eq_coordWeight_mul_kummerPoly, coordWeight]
      have hpow : (2 * g * Real.exp (-x)) ^ (g - (n : ℝ) - 1 / 2) = 1 := by
        have : g - (n : ℝ) - 1 / 2 = 0 := by dsimp [g]; ring
        rw [this, Real.rpow_zero]
      rw [hpow, mul_one]
    rw [hfn]
    simpa only [mul_one] using ((tendsto_const_nhds.mul hlim_exp).mul hlim_k)
  have hlim_norm : Tendsto (fun x : ℝ ↦
      ‖Complex.exp (-Complex.I * (p : ℂ) * (x : ℂ)) * (morseCoordPsi g G_n n x : ℂ)‖)
      atTop (𝓝 |G_n|) := by
    have hnorm : (fun x : ℝ ↦
        ‖Complex.exp (-Complex.I * (p : ℂ) * (x : ℂ)) * (morseCoordPsi g G_n n x : ℂ)‖) =
        fun x : ℝ ↦ |morseCoordPsi g G_n n x| := by
      ext x
      rw [norm_mul, Complex.norm_exp,
        show (-Complex.I * (p : ℂ) * (x : ℂ)).re = 0 by simp,
        Real.exp_zero, one_mul, Complex.norm_real, Real.norm_eq_abs]
    rw [hnorm]
    exact hlim_psi.abs
  obtain ⟨M, hM⟩ := eventually_atTop.mp
    (hlim_norm.eventually (le_mem_nhds (half_lt_self (abs_pos.mpr hG))))
  have hconst_int : IntegrableOn (fun _ : ℝ ↦ (|G_n| / 2 : ℝ)) (Set.Ici M) := by
    refine hint.norm.integrableOn.mono' aestronglyMeasurable_const ?_
    filter_upwards [ae_restrict_mem measurableSet_Ici] with x hx
    rw [Real.norm_of_nonneg (by positivity)]
    exact hM x hx
  rw [integrableOn_const_iff] at hconst_int
  rcases hconst_int with hzero | hvol
  · have hhalf : |G_n| / 2 = 0 := by simpa using hzero
    exact hG (abs_eq_zero.mp (by linarith))
  · exact absurd hvol (by simp [Real.volume_Ici])

private lemma integrable_morseCoordPsi_ofReal {g : ℝ} (hg : 0 < g) (G_n : ℝ) {n : ℕ}
    (hn : (n : ℝ) < g - 1 / 2) : Integrable (fun x : ℝ ↦ (morseCoordPsi g G_n n x : ℂ)) := by
  simpa only [Complex.ofReal_zero, mul_zero, neg_zero, zero_mul, Complex.exp_zero, one_mul] using
    integrable_exp_mul_morseCoordPsi hg G_n hn 0

private lemma integrable_exp_neg_nat_mul_morseCoordPsi_ofReal {g : ℝ} (hg : 0 < g) (G_n : ℝ)
    {n : ℕ} (hn : (n : ℝ) < g - 1 / 2) (j : ℕ) :
    Integrable (fun x : ℝ ↦ ((Real.exp (-(j : ℝ) * x) * morseCoordPsi g G_n n x : ℝ) : ℂ)) := by
  simpa only [Complex.ofReal_zero, mul_zero, neg_zero, zero_mul, Complex.exp_zero, one_mul] using
    integrable_exp_neg_mul_morseCoordPsi hg G_n hn j 0

private lemma integrable_deriv_morseCoordPsi_ofReal {g : ℝ} (hg : 0 < g) (G_n : ℝ) {n : ℕ}
    (hn : (n : ℝ) < g - 1 / 2) :
    Integrable (deriv (fun x : ℝ ↦ (morseCoordPsi g G_n n x : ℂ))) := by
  let ν : ℝ := g - (n : ℝ) - 1 / 2
  let b : ℝ := 2 * g - 2 * (n : ℝ)
  have hderiv_eq : deriv (fun x : ℝ ↦ (morseCoordPsi g G_n n x : ℂ)) = fun x : ℝ ↦
      (g : ℂ) * ((Real.exp (-(1 : ℕ) * x) * morseCoordPsi g G_n n x : ℝ) : ℂ) -
      (ν : ℂ) * (morseCoordPsi g G_n n x : ℂ) - ∑ k ∈ Finset.range (n + 1),
        ((G_n : ℂ) * (k : ℂ) * (kummerPolyCoeff n b k : ℂ) *
          ((2 : ℝ) : ℂ) ^ ((ν + (k : ℝ) : ℝ) : ℂ)) *
          ((Real.exp (-(g * Real.exp (-x))) * (g * Real.exp (-x)) ^ (ν + (k : ℝ)) : ℝ) : ℂ) := by
    ext x; rw [((hasDerivAt_morseCoordPsi hg G_n n x).ofReal_comp).deriv,
      (hasDerivAt_morseCoordPsi_aux hg G_n n x).deriv, morseCoordPsi_eq_coordWeight_mul_kummerPoly]
    have hsum2 : G_n * coordWeight g n x *
        (2 * g * Real.exp (-x) * kummerPolyDeriv n b (2 * g * Real.exp (-x))) =
        ∑ k ∈ Finset.range (n + 1), (G_n * (k : ℝ) * kummerPolyCoeff n b k * 2 ^ (ν + (k : ℝ))) *
          (Real.exp (-(g * Real.exp (-x))) * (g * Real.exp (-x)) ^ (ν + (k : ℝ))) := by
      rw [kummerPolyDeriv, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ match k with
        | 0 => by simp
        | m + 1 => by
          have hpow : (2 * g * Real.exp (-x)) * (2 * g * Real.exp (-x)) ^ (m + 1 - 1) =
              (2 * g * Real.exp (-x)) ^ (m + 1) := by rw [Nat.add_sub_cancel, pow_succ']
          rw [coordWeight]
          linear_combination (G_n * ((m + 1 : ℕ) : ℝ) * kummerPolyCoeff n b (m + 1) *
            Real.exp (-(g * Real.exp (-x))) * (2 * g * Real.exp (-x)) ^ ν) * hpow +
            (G_n * ((m + 1 : ℕ) : ℝ) * kummerPolyCoeff n b (m + 1) *
              Real.exp (-(g * Real.exp (-x)))) * real_two_mul_rpow_mul_pow hg ν x (m + 1)
    let P := kummerPoly n b (2 * g * Real.exp (-x))
    have hrew : G_n * coordWeight g n x * ((g * Real.exp (-x) - ν) * P - 2 * g * Real.exp (-x) *
        kummerPolyDeriv n b (2 * g * Real.exp (-x))) = g * (Real.exp (-(1 : ℕ) * x) *
          (G_n * coordWeight g n x * P)) - ν * (G_n * coordWeight g n x * P) -
        G_n * coordWeight g n x * (2 * g * Real.exp (-x) *
          kummerPolyDeriv n b (2 * g * Real.exp (-x))) := by
      simp only [Nat.cast_one, neg_mul, one_mul]; ring
    change ((G_n * coordWeight g n x * ((g * Real.exp (-x) - ν) * P - 2 * g * Real.exp (-x) *
      kummerPolyDeriv n b (2 * g * Real.exp (-x))) : ℝ) : ℂ) = _
    rw [hrew, hsum2]; push_cast
    refine congrArg₂ (· - ·) rfl (Finset.sum_congr rfl fun k _ ↦ ?_)
    rw [Complex.ofReal_cpow (by norm_num : (0 : ℝ) ≤ 2)]; push_cast; rfl
  rw [hderiv_eq]
  refine (((integrable_exp_neg_nat_mul_morseCoordPsi_ofReal hg G_n hn 1).const_mul (g : ℂ)).sub
    ((integrable_morseCoordPsi_ofReal hg G_n hn).const_mul (ν : ℂ))).sub
    (integrable_finset_sum_fun _ fun k _ ↦ ?_)
  have hk_pos : 0 < ν + (k : ℝ) := by
    have hk0 : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k; dsimp only [ν]; linarith
  exact ((integrable_exp_rpow_of_pos hg 0 (by simpa using hk_pos)).1.congr
    (Eventually.of_forall fun x ↦ by simp)).const_mul _

private lemma deriv_deriv_morseCoordPsi_ofReal {g : ℝ} (hg : 0 < g) (G_n : ℝ) (n : ℕ) (x : ℝ) :
    deriv (deriv (fun t : ℝ ↦ (morseCoordPsi g G_n n t : ℂ))) x =
      ((deriv (deriv (morseCoordPsi g G_n n)) x : ℝ) : ℂ) := by
  rw [show deriv (fun t : ℝ ↦ (morseCoordPsi g G_n n t : ℂ)) =
      fun t : ℝ ↦ ((deriv (morseCoordPsi g G_n n) t : ℝ) : ℂ) from
    funext fun t ↦ (hasDerivAt_morseCoordPsi hg G_n n t).ofReal_comp.deriv]
  exact ((differentiable_deriv_morseCoordPsi hg G_n n x).hasDerivAt).ofReal_comp.deriv

private lemma morsePotential_mul_morseCoordPsi_ofReal (g G_n : ℝ) (n : ℕ) (x : ℝ) :
    ((morsePotential g x * morseCoordPsi g G_n n x : ℝ) : ℂ) =
      (g : ℂ) ^ 2 * ((Real.exp (-(2 : ℕ) * x) * morseCoordPsi g G_n n x : ℝ) : ℂ) -
        (2 * (g : ℂ) ^ 2) * ((Real.exp (-(1 : ℕ) * x) * morseCoordPsi g G_n n x : ℝ) : ℂ) := by
  rw [morsePotential_apply, show Real.exp (-2 * x) = Real.exp (-(2 : ℕ) * x) by norm_num,
    show Real.exp (-x) = Real.exp (-(1 : ℕ) * x) by norm_num]; push_cast; ring

private lemma integrable_deriv_deriv_morseCoordPsi_ofReal {g : ℝ} (hg : 0 < g) (G_n : ℝ)
    {n : ℕ} (hn : (n : ℝ) < g - 1 / 2) :
    Integrable (deriv (deriv (fun x : ℝ ↦ (morseCoordPsi g G_n n x : ℂ)))) := by
  have hb : ∀ k < n, 2 * g - 2 * (n : ℝ) + (k : ℝ) ≠ 0 := fun k _ ↦ by linarith
  rw [show deriv (deriv (fun x : ℝ ↦ (morseCoordPsi g G_n n x : ℂ))) = fun x : ℝ ↦
      (g : ℂ) ^ 2 * ((Real.exp (-(2 : ℕ) * x) * morseCoordPsi g G_n n x : ℝ) : ℂ) -
      (2 * (g : ℂ) ^ 2) * ((Real.exp (-(1 : ℕ) * x) * morseCoordPsi g G_n n x : ℝ) : ℂ) -
      (morseEnergy g n : ℂ) * (morseCoordPsi g G_n n x : ℂ) from funext fun x ↦ by
    rw [deriv_deriv_morseCoordPsi_ofReal hg G_n n x,
      (hasDerivAt_deriv_morseCoordPsi hg G_n hb x).deriv, sub_mul, Complex.ofReal_sub,
      morsePotential_mul_morseCoordPsi_ofReal, Complex.ofReal_mul (morseEnergy g n)]]
  exact (((integrable_exp_neg_nat_mul_morseCoordPsi_ofReal hg G_n hn 2).const_mul _).sub
    ((integrable_exp_neg_nat_mul_morseCoordPsi_ofReal hg G_n hn 1).const_mul _)).sub
    ((integrable_morseCoordPsi_ofReal hg G_n hn).const_mul (morseEnergy g n : ℂ))

/-- Derivation of the momentum-space difference equation for `morseMomPsiSD` via the Fourier
transform of the coordinate-space Schrödinger equation. -/
theorem morseMomHam_morseMomPsiSD_of_fourier {g : ℝ} (hg : 0 < g) (G_n : ℝ) {n : ℕ}
    (hn : (n : ℝ) < g - 1 / 2) (p : ℝ) :
    morseMomHam (g : ℂ)
        (morseMomPsiSD (g : ℂ) ((G_n : ℂ) * (2 : ℂ) ^ ((g : ℂ) - (n : ℂ) - 1 / 2) /
          (Real.sqrt (2 * Real.pi) : ℂ)) n) (p : ℂ) =
      (morseEnergy g n : ℂ) * morseMomPsiSD (g : ℂ)
        ((G_n : ℂ) * (2 : ℂ) ^ ((g : ℂ) - (n : ℂ) - 1 / 2) /
          (Real.sqrt (2 * Real.pi) : ℂ)) n (p : ℂ) := by
  let ψ : ℝ → ℂ := fun x ↦ (morseCoordPsi g G_n n x : ℂ)
  let t1 : ℝ → ℂ := fun x ↦ ((Real.exp (-(1 : ℕ) * x) * morseCoordPsi g G_n n x : ℝ) : ℂ)
  let t2 : ℝ → ℂ := fun x ↦ ((Real.exp (-(2 : ℕ) * x) * morseCoordPsi g G_n n x : ℝ) : ℂ)
  let K_n : ℂ := (G_n : ℂ) * (2 : ℂ) ^ ((g : ℂ) - (n : ℂ) - 1 / 2) /
    (Real.sqrt (2 * Real.pi) : ℂ)
  have h1 : Differentiable ℝ ψ := fun x ↦
    ((hasDerivAt_morseCoordPsi hg G_n n x).ofReal_comp).differentiableAt
  have h2 : Differentiable ℝ (deriv ψ) := by
    rw [show deriv ψ = fun x : ℝ ↦ ((deriv (morseCoordPsi g G_n n) x : ℝ) : ℂ) from
      funext fun x ↦ ((hasDerivAt_morseCoordPsi hg G_n n x).ofReal_comp).deriv]
    exact fun x ↦
      ((differentiable_deriv_morseCoordPsi hg G_n n x).hasDerivAt).ofReal_comp.differentiableAt
  have hint2 := integrable_deriv_deriv_morseCoordPsi_ofReal hg G_n hn
  have hfour := congrArg (fun f : ℝ → ℂ ↦ morseFourier f p) (funext fun x ↦ by
    dsimp only [ψ]; rw [deriv_deriv_morseCoordPsi_ofReal hg G_n n x]
    exact_mod_cast morseCoordPsi_schrodinger hg G_n (fun k _ ↦ by linarith) x :
    (fun x : ℝ ↦ -deriv (deriv ψ) x + (morsePotential g x : ℂ) * ψ x) =
      fun x : ℝ ↦ (morseEnergy g n : ℂ) * ψ x)
  have hpot_fun : (fun x : ℝ ↦ (morsePotential g x : ℂ) * ψ x) =
      fun x : ℝ ↦ (g : ℂ) ^ 2 * (t2 x - 2 * t1 x) := funext fun x ↦ by
    dsimp only [ψ, t1, t2]; rw [← Complex.ofReal_mul, morsePotential_mul_morseCoordPsi_ofReal]; ring
  have hint_pot : Integrable (fun x : ℝ ↦
      Complex.exp (-Complex.I * (p : ℂ) * (x : ℂ)) * ((morsePotential g x : ℂ) * ψ x)) := by
    refine (((integrable_exp_neg_mul_morseCoordPsi hg G_n hn 2 p).const_mul ((g : ℂ) ^ 2)).sub
      ((integrable_exp_neg_mul_morseCoordPsi hg G_n hn 1 p).const_mul (2 * (g : ℂ) ^ 2))).congr
      (Eventually.of_forall fun x ↦ by
        simp only [Pi.sub_apply]; rw [congrFun hpot_fun x]; dsimp only [t1, t2]; ring)
  rw [morseFourier_add (integrable_fourier_kernel_mul (hint2.neg : Integrable
    (fun x ↦ -deriv (deriv ψ) x)) p) hint_pot] at hfour
  have hkin : morseFourier (fun x ↦ -deriv (deriv ψ) x) p =
      (p : ℂ) ^ 2 * morseMomPsiSD (g : ℂ) K_n n (p : ℂ) := by
    rw [morseFourier_neg_deriv_deriv h1 h2 (integrable_morseCoordPsi_ofReal hg G_n hn)
      (integrable_deriv_morseCoordPsi_ofReal hg G_n hn) hint2 p,
      morseFourier_morseCoordPsi hg G_n hn p]
  have hpot : morseFourier (fun x ↦ (morsePotential g x : ℂ) * ψ x) p = (g : ℂ) ^ 2 *
      (shiftOp 2 (morseMomPsiSD (g : ℂ) K_n n) (p : ℂ) -
        2 * shiftOp 1 (morseMomPsiSD (g : ℂ) K_n n) (p : ℂ)) := by
    rw [hpot_fun, morseFourier_const_mul,
      morseFourier_sub (integrable_exp_neg_mul_morseCoordPsi hg G_n hn 2 p)
        (((integrable_exp_neg_mul_morseCoordPsi hg G_n hn 1 p).const_mul 2).congr
          (Eventually.of_forall fun x ↦ by ring)),
      morseFourier_const_mul, morseFourier_exp_neg_mul_morseCoordPsi hg G_n hn 2 p,
      morseFourier_exp_neg_mul_morseCoordPsi hg G_n hn 1 p]; rfl
  have hrhs : morseFourier (fun x ↦ (morseEnergy g n : ℂ) * ψ x) p = (morseEnergy g n : ℂ) *
      morseMomPsiSD (g : ℂ) K_n n (p : ℂ) := by
    rw [morseFourier_const_mul, morseFourier_morseCoordPsi hg G_n hn p]
  rw [morseMomHam_apply]; dsimp only [K_n] at hkin hpot hrhs; rw [← hkin, ← hpot, hfour, hrhs]

private lemma complex_hypergeometric_sd_step (n : ℕ) {b : ℂ}
    (hb : ∀ k < n, b + (k : ℂ) ≠ 0) (s : ℂ) :
    (b - 1 - s) * ordinaryHypergeometric (-(n : ℂ)) s b 2 -
        (b + 2 * (n : ℂ)) * ordinaryHypergeometric (-(n : ℂ)) (s + 1) b 2 +
        (s + 1) * ordinaryHypergeometric (-(n : ℂ)) (s + 2) b 2 = 0 := by
  let d : ℕ → ℂ := fun k ↦
    (ascPochhammer ℂ k).eval (-(n : ℂ)) / ((k ! : ℂ) * (ascPochhammer ℂ k).eval b) * (2 : ℂ) ^ k
  have hsum_d (t : ℂ) : ordinaryHypergeometric (-(n : ℂ)) t b 2 =
      ∑ k ∈ Finset.range (n + 1), d k * (ascPochhammer ℂ k).eval t := by
    rw [Hypergeometric.ordinaryHypergeometric_neg_natCast_eq_sum_ascPochhammer]
    exact Finset.sum_congr rfl fun k _ ↦ by dsimp only [d]; ring
  let U : ℕ → ℂ := fun k ↦ match k with
    | 0 => 0
    | m + 1 => ((m + 1 : ℕ) : ℂ) * (b + (m : ℂ)) * d (m + 1) * (ascPochhammer ℂ m).eval (s + 1)
  have hd_step : ∀ m, m + 1 < n → ((m + 2 : ℕ) : ℂ) * (b + (m + 1 : ℂ)) * d (m + 2) =
      2 * (-(n : ℂ) + (m + 1 : ℂ)) * d (m + 1) := fun m hm ↦ by
    have hfm2 : (2 : ℂ) + (m : ℂ) ≠ 0 := by rw [add_comm]; exact_mod_cast Nat.succ_ne_zero (m + 1)
    dsimp only [d]
    rw [ascPochhammer_succ_eval (m + 1) (-(n : ℂ)), ascPochhammer_succ_eval (m + 1) b,
      show ((m + 2)! : ℂ) = (2 + (m : ℂ)) * ((m + 1)! : ℂ) by
        rw [Nat.factorial_succ]; push_cast; ring,
      pow_succ, show ((m + 2 : ℕ) : ℂ) = 2 + (m : ℂ) by push_cast; ring,
      show b + ((m + 1 : ℕ) : ℂ) = b + ((m : ℂ) + 1) by push_cast; ring]
    field_simp [(by simpa using hb (m + 1) hm : b + (m + 1 : ℂ) ≠ 0),
      ascPochhammer_eval_ne_zero_of_lt hm.le hb,
      (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (m + 1)) : ((m + 1)! : ℂ) ≠ 0), hfm2]
    push_cast; ring
  have hterm : ∀ k ∈ Finset.range (n + 1),
      (b - 1 - s) * (d k * (ascPochhammer ℂ k).eval s) -
        (b + 2 * (n : ℂ)) * (d k * (ascPochhammer ℂ k).eval (s + 1)) +
        (s + 1) * (d k * (ascPochhammer ℂ k).eval (s + 2)) = U (k + 1) - U k := fun k hk ↦ by
    have hkn : k < n + 1 := Finset.mem_range.mp hk
    cases k with
    | zero =>
      dsimp only [U]; simp only [ascPochhammer_zero, Polynomial.eval_one, mul_one,
        Nat.cast_zero, add_zero, sub_zero]
      have hU1 : b * d 1 = -2 * (n : ℂ) * d 0 := by
        cases n with
        | zero => simp [d]
        | succ n' =>
          simp only [d, ascPochhammer_zero, ascPochhammer_one, Polynomial.eval_one,
            Polynomial.eval_X, Nat.factorial_zero, Nat.factorial_one, Nat.cast_one,
            mul_one, one_mul, div_one, pow_zero, pow_one]
          field_simp [(by simpa using hb 0 (Nat.zero_lt_succ n') : b ≠ 0)]
      linear_combination -hU1
    | succ m =>
      have h1 : (Polynomial.X + 1 : Polynomial ℂ) =
          (Polynomial.X + 1 : Polynomial ℕ).map (algebraMap ℕ ℂ) := by simp
      have h_s : (ascPochhammer ℂ (m + 1)).eval s = s * (ascPochhammer ℂ m).eval (s + 1) := by
        rw [ascPochhammer_succ_left, Polynomial.eval_mul, Polynomial.eval_X, h1,
          ascPochhammer_eval_comp]; simp
      have h_s1 : (ascPochhammer ℂ (m + 1)).eval (s + 1) = (s + 1 + (m : ℂ)) *
          (ascPochhammer ℂ m).eval (s + 1) := by rw [ascPochhammer_succ_eval]; ring
      have h_s2 : (s + 1) * (ascPochhammer ℂ (m + 1)).eval (s + 2) =
          (s + 1 + (m : ℂ)) * (s + 2 + (m : ℂ)) * (ascPochhammer ℂ m).eval (s + 1) := by
        rw [show (s + 1) * (ascPochhammer ℂ (m + 1)).eval (s + 2) =
              (ascPochhammer ℂ (m + 2)).eval (s + 1) from by
            conv_rhs => rw [ascPochhammer_succ_left, Polynomial.eval_mul, Polynomial.eval_X, h1,
              ascPochhammer_eval_comp]
            simp [add_assoc, one_add_one_eq_two],
          ascPochhammer_succ_eval (m + 1) (s + 1), ascPochhammer_succ_eval m (s + 1)]
        push_cast; ring
      have hU_next : U (m + 2) = 2 * (((m + 1 : ℕ) : ℂ) - (n : ℂ)) * (s + 1 + (m : ℂ)) *
          d (m + 1) * (ascPochhammer ℂ m).eval (s + 1) := by
        dsimp only [U]; rw [ascPochhammer_succ_eval m (s + 1)]
        rcases eq_or_lt_of_le (by omega : m + 1 ≤ n) with hmn | hm_lt
        · rw [show d (m + 2) = 0 from by
            dsimp only [d]; rw [ascPochhammer_eval_neg_natCast_of_lt (by omega), zero_div,
              zero_mul], ← hmn]; simp
        · have hstep := hd_step m hm_lt; push_cast at hstep ⊢
          linear_combination ((ascPochhammer ℂ m).eval (s + 1) * (s + 1 + (m : ℂ))) * hstep
      dsimp only [U] at hU_next ⊢; rw [hU_next, h_s, h_s1]; push_cast
      linear_combination d (m + 1) * h_s2
  rw [hsum_d s, hsum_d (s + 1), hsum_d (s + 2), Finset.mul_sum, Finset.mul_sum, Finset.mul_sum,
    ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib, Finset.sum_congr rfl hterm,
    Finset.sum_range_sub U (n + 1)]
  dsimp only [U, d]; rw [ascPochhammer_eval_neg_natCast_of_lt (Nat.lt_succ_self n),
    zero_div, zero_mul, mul_zero, zero_mul, sub_zero]

/-- Momentum-space difference equation for `morseMomPsiSD` on $\mathbb{C}$ away from the
non-positive integer poles of $\Gamma$. -/
theorem morseMomHam_morseMomPsiSD {g K_n : ℂ} (hg : g ≠ 0) {n : ℕ}
    (hb : ∀ k < n, 2 * g - 2 * (n : ℂ) + (k : ℂ) ≠ 0) {p : ℂ}
    (hs : ∀ m : ℕ, g - (n : ℂ) - 1 / 2 + Complex.I * p ≠ -(m : ℂ)) :
    morseMomHam g (morseMomPsiSD g K_n n) p =
      -((g - (n : ℂ) - 1 / 2) ^ 2) * morseMomPsiSD g K_n n p := by
  let s : ℂ := g - (n : ℂ) - 1 / 2 + Complex.I * p
  let b : ℂ := 2 * g - 2 * (n : ℂ)
  have hgam1 : Complex.Gamma (s + 1) = s * Complex.Gamma s :=
    Complex.Gamma_add_one s (by simpa only [s, Nat.cast_zero, neg_zero] using hs 0)
  have hgam2 : Complex.Gamma (s + 2) = (s + 1) * s * Complex.Gamma s := by
    rw [show s + 2 = (s + 1) + 1 by ring,
      Complex.Gamma_add_one _ (fun h ↦ hs 1 (by linear_combination h)), hgam1]; ring
  have hI : Complex.I ^ 2 = -1 := Complex.I_sq
  have hgpow1 : g ^ (-Complex.I * (p - (1 : ℤ) * Complex.I)) = g⁻¹ * g ^ (-Complex.I * p) := by
    rw [show -Complex.I * (p - (1 : ℤ) * Complex.I) = -1 + (-Complex.I * p) by
      push_cast; linear_combination hI, Complex.cpow_add _ _ hg, Complex.cpow_neg_one]
  have hgpow2 : g ^ (-Complex.I * (p - (2 : ℤ) * Complex.I)) =
      (g ^ 2)⁻¹ * g ^ (-Complex.I * p) := by
    rw [show -Complex.I * (p - (2 : ℤ) * Complex.I) = -2 + (-Complex.I * p) by
      push_cast; linear_combination 2 * hI, Complex.cpow_add _ _ hg,
      show (-2 : ℂ) = -((2 : ℕ) : ℂ) by norm_num, Complex.cpow_neg, Complex.cpow_natCast]
  have hp2 : p ^ 2 + (g - (n : ℂ) - 1 / 2) ^ 2 = s * (b - 1 - s) := by
    have hIp : Complex.I * p = s - (g - (n : ℂ) - 1 / 2) := by dsimp only [s]; ring
    have hp_sq : p ^ 2 = -(s - (g - (n : ℂ) - 1 / 2)) ^ 2 := by
      linear_combination -(s - (g - (n : ℂ) - 1 / 2) + Complex.I * p) * hIp + p ^ 2 * hI
    dsimp only [b]; rw [hp_sq]; ring
  rw [morseMomHam_apply, shiftOp_apply, shiftOp_apply, morseMomPsiSD_apply, morseMomPsiSD_apply,
    morseMomPsiSD_apply,
    show g - (n : ℂ) - 1 / 2 + Complex.I * (p - (1 : ℤ) * Complex.I) = s + 1 by
      dsimp only [s]; push_cast; linear_combination -hI,
    show g - (n : ℂ) - 1 / 2 + Complex.I * (p - (2 : ℤ) * Complex.I) = s + 2 by
      dsimp only [s]; push_cast; linear_combination -(2 : ℂ) * hI,
    hgam1, hgam2, hgpow1, hgpow2]
  have hc2 : g ^ 2 * (g ^ 2)⁻¹ = 1 := mul_inv_cancel₀ (pow_ne_zero 2 hg)
  have hc1 : g ^ 2 * g⁻¹ = g := by rw [sq, mul_assoc, mul_inv_cancel₀ hg, mul_one]
  have hb_def : b + 2 * (n : ℂ) = 2 * g := by dsimp only [b]; ring
  exact sub_eq_zero.mp (by
    linear_combination (K_n * Complex.Gamma s * g ^ (-Complex.I * p) *
        ordinaryHypergeometric (-(n : ℂ)) s b 2) * hp2 +
      (K_n * Complex.Gamma s * g ^ (-Complex.I * p) * s) * complex_hypergeometric_sd_step n hb s -
      (K_n * Complex.Gamma s * g ^ (-Complex.I * p) * s *
        ordinaryHypergeometric (-(n : ℂ)) (s + 1) b 2) * hb_def +
      (K_n * ((s + 1) * s * Complex.Gamma s) * g ^ (-Complex.I * p) *
        ordinaryHypergeometric (-(n : ℂ)) (s + 2) b 2) * hc2 -
      (2 * (K_n * (s * Complex.Gamma s) * g ^ (-Complex.I * p) *
        ordinaryHypergeometric (-(n : ℂ)) (s + 1) b 2)) * hc1)

end

end Papers.arxiv_2606_24401
