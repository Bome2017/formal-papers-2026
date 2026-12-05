module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yan Ru Pei, "Uniform displacement bounds
   and Gibbs limits for periodic one-dimensional Riesz gases", arXiv:2609.28503 (v1),
   https://arxiv.org/abs/2609.28503. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Order.Round
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Topology.UniformSpace.UniformConvergence
public import Papers.arxiv_2609_28503.NetworkResistance

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import TauCeti.Analysis.Fourier.AddCircle
import TauCeti.Analysis.SpecialFunctions.Beta.Basic
import TauCeti.MeasureTheory.Integral.RpowLaplace

/-!
# Periodic One-Dimensional Riesz Kernels and Image Series Representation

This module formalizes the periodic one-dimensional Riesz kernel $g_N$ of period $N \ge 1$ and
exponent $a \in (0, 1)$, the full-line Riesz kernel $g(r) = -|r|^a$, the circle distance $d_N$ on
$\mathbb{T}_N = \mathbb{R} / (N \mathbb{Z})$ together with its compatibility with the discrete
cyclic distance `cycleNatDist`, and the equivalent uniformly convergent image-series
representation of $g_N(r) - g_N(0)$ from Yan Ru Pei, "Uniform displacement bounds and Gibbs
limits for periodic one-dimensional Riesz gases" (`arXiv:2609.28503v1`), under standard Lean
axioms.

## Main declarations

- `rieszConst`, `rieszConst_pos`: normalization constant
  $c_a = 2 \Gamma(1 + a) \sin(\pi a / 2) / (2 \pi)^{1 + a}$ and its positivity for $a \in (0, 1)$.
- `periodicKernel`, `periodicKernel_eq_tsum_int`: periodic Riesz kernel $g_N(r)$ and its symmetric
  complex Fourier series over $\mathbb{Z} \setminus \{0\}$.
- `lineKernel`: full-line Riesz kernel $g(r) = -|r|^a$.
- `circleDist`, `cycleNatDist_cast_eq_circleDist`: continuous circle distance $d_N(r, r')$ on
  $\mathbb{T}_N$ and agreement with `cycleNatDist` on $\{0, \dots, N - 1\}$.
- `continuous_periodicKernel`, `periodicKernel_neg`, `periodicKernel_add_intCast`,
  `periodicKernel_refl`, `integral_periodicKernel_eq_zero`: continuity, evenness, $N$-periodicity,
  reflection symmetry, and zero-mean property of $g_N$.
- `imagePairTerm`, `imageKernel`, `partialImageKernel`, `tendstoUniformlyOn_partialImageKernel`,
  `periodicKernel_sub_zero_eq_imageSeries`: truncated and full image-series kernels $K_{N, M}$ and
  $K_N$, compact uniform convergence, and the identity $g_N(r) - g_N(0) = K_N(r)$.

## Source correspondence

- : `rieszConst`, `periodicKernel`, `periodicKernel_eq_tsum_int`.
-  and Section 2.1 justification: `partialImageKernel`, `imageKernel`,
  `tendstoUniformlyOn_partialImageKernel`, `periodicKernel_sub_zero_eq_imageSeries`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2609_28503

open Filter MeasureTheory Set
open scoped Topology Interval

/-! ### Kernel definitions and circle distance -/

/-- Normalization constant $c_a = \frac{2\Gamma(1 + a)\sin(\pi a / 2)}{(2\pi)^{1 + a}}$ for the
one-dimensional periodic Riesz kernel. -/
noncomputable def rieszConst (a : ℝ) : ℝ :=
  2 * Real.Gamma (1 + a) * Real.sin (Real.pi * a / 2) / (2 * Real.pi) ^ (1 + a)

theorem rieszConst_def (a : ℝ) :
    rieszConst a =
      2 * Real.Gamma (1 + a) * Real.sin (Real.pi * a / 2) / (2 * Real.pi) ^ (1 + a) := by
  rfl

/-- Positivity of the Riesz normalization constant $c_a$ for $a \in (0, 1)$. -/
theorem rieszConst_pos {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1) : 0 < rieszConst a := by
  unfold rieszConst
  have := Real.Gamma_pos_of_pos (by linarith : 0 < 1 + a)
  have := Real.sin_pos_of_pos_of_lt_pi (by positivity)
    (by nlinarith [Real.pi_pos] : Real.pi * a / 2 < Real.pi)
  have := Real.rpow_pos_of_pos (by positivity : 0 < 2 * Real.pi) (1 + a)
  positivity

/-- Periodic one-dimensional Riesz kernel $g_N(r)$ of period $N$ and exponent $a \in (0, 1)$. -/
noncomputable def periodicKernel (a : ℝ) (N : ℕ) (r : ℝ) : ℝ :=
  2 * rieszConst a * (N : ℝ) ^ a *
    ∑' k : ℕ, Real.cos (2 * Real.pi * ((k + 1 : ℕ) : ℝ) * r / (N : ℝ)) /
      ((k + 1 : ℕ) : ℝ) ^ (1 + a)

theorem periodicKernel_def (a : ℝ) (N : ℕ) (r : ℝ) :
    periodicKernel a N r =
      2 * rieszConst a * (N : ℝ) ^ a *
        ∑' k : ℕ, Real.cos (2 * Real.pi * ((k + 1 : ℕ) : ℝ) * r / (N : ℝ)) /
          ((k + 1 : ℕ) : ℝ) ^ (1 + a) := by
  rfl

private abbrev shiftNode (N m : ℕ) : ℝ := ((m + 1 : ℕ) : ℝ) * (N : ℝ)

private lemma shiftNode_pos {N : ℕ} (hN : 1 ≤ N) (m : ℕ) : 0 < shiftNode N m := by
  dsimp [shiftNode]; positivity

private lemma summable_inv_nat_add_one_rpow {p : ℝ} (hp : 1 < p) :
    Summable fun k : ℕ ↦ (((k + 1 : ℕ) : ℝ) ^ p)⁻¹ := by
  simpa [Function.comp_def, add_comm] using
    (Real.summable_nat_rpow_inv.mpr hp).comp_injective (add_left_injective 1)

private lemma summable_two_sub_mul {a : ℝ} (ha1 : a < 1) (c : ℝ) :
    Summable fun m : ℕ ↦ c * (((m + 1 : ℕ) : ℝ) ^ (2 - a))⁻¹ :=
  Summable.mul_left c (summable_inv_nat_add_one_rpow (by linarith : 1 < 2 - a))

private noncomputable def cosRieszTerm (a : ℝ) (N k : ℕ) (r : ℝ) : ℝ :=
  Real.cos (2 * Real.pi * ((k + 1 : ℕ) : ℝ) * r / (N : ℝ)) / ((k + 1 : ℕ) : ℝ) ^ (1 + a)

private lemma norm_cosRieszTerm_le (a : ℝ) (N k : ℕ) (r : ℝ) :
    ‖cosRieszTerm a N k r‖ ≤ (((k + 1 : ℕ) : ℝ) ^ (1 + a))⁻¹ := by
  rw [cosRieszTerm, Real.norm_eq_abs, abs_div, div_eq_mul_inv,
    abs_of_pos (Real.rpow_pos_of_pos (by positivity : (0 : ℝ) < (k + 1 : ℕ)) _)]
  exact mul_le_of_le_one_left (by positivity) (Real.abs_cos_le_one _)

private lemma tsum_int_eq_zero_add_nat_pairs {E : Type*} [NormedAddCommGroup E] [CompleteSpace E]
    {f : ℤ → E} (hf : Summable f) :
    ∑' ℓ : ℤ, f ℓ = f 0 + ∑' m : ℕ, (f ((m + 1 : ℕ) : ℤ) + f (-((m + 1 : ℕ) : ℤ))) := by
  obtain ⟨hp, hn⟩ := summable_int_iff_summable_nat_and_neg.mp hf
  have hadd := (((summable_nat_add_iff 1).mpr hp).tsum_add
    ((summable_nat_add_iff 1).mpr hn)).symm
  rw [Summable.tsum_of_nat_of_neg hp hn, hp.tsum_eq_zero_add, hn.tsum_eq_zero_add, ← hadd]
  simp only [Nat.cast_zero, neg_zero]
  abel

private lemma tsum_subtype_ne_zero {E : Type*} [NormedAddCommGroup E]
    (f : ℤ → E) (hf0 : f 0 = 0) : ∑' k : {k : ℤ // k ≠ 0}, f k.1 = ∑' k : ℤ, f k :=
  tsum_subtype_eq_of_support_subset (s := {k : ℤ | k ≠ 0}) fun k hk ↦ by
    simp only [Set.mem_ofPred_eq, ne_eq]
    intro hk0
    exact Function.mem_support.mp hk (by rw [hk0, hf0])

private lemma summable_int_inv_rpow {p : ℝ} (hp : 1 < p) :
    Summable fun k : ℤ ↦ if k = 0 then (0 : ℝ) else ((|k| : ℝ) ^ p)⁻¹ := by
  rw [summable_int_iff_summable_nat_and_neg]
  refine ⟨?_, ?_⟩ <;> rw [← summable_nat_add_iff 1]
  · refine (summable_inv_nat_add_one_rpow hp).congr fun n ↦ ?_
    simp only [Nat.cast_add, Nat.cast_one, Int.cast_add, Int.cast_natCast, Int.cast_one,
      abs_of_pos (by positivity : (0 : ℝ) < (n : ℝ) + 1), right_eq_ite_iff]
    intro; linarith
  · refine (summable_inv_nat_add_one_rpow hp).congr fun n ↦ ?_
    rw [ite_eq_right_iff.mpr (by push_cast; omega)]
    simp [show |-1 + -(n : ℝ)| = (n : ℝ) + 1 by rw [abs_of_nonpos (by linarith)]; ring]

private noncomputable def intRieszTerm (a : ℝ) (N : ℕ) (r : ℝ) (k : ℤ) : ℂ :=
  if k = 0 then 0
  else Complex.exp (2 * Real.pi * Complex.I * k * r / (N : ℝ)) / ((|k| : ℝ) ^ (1 + a) : ℝ)

private lemma summable_intRieszTerm {a : ℝ} (ha0 : 0 < a) (N : ℕ) (r : ℝ) :
    Summable (intRieszTerm a N r) := by
  refine .of_norm_bounded (summable_int_inv_rpow (by linarith : 1 < 1 + a)) fun k ↦ ?_
  by_cases hk : k = 0
  · simp [intRieszTerm, hk]
  · conv_lhs => rw [intRieszTerm, ite_eq_right_iff.mpr fun h ↦ absurd h hk]
    rw [norm_div, Complex.norm_exp, show (2 * (Real.pi : ℂ) * Complex.I * (k : ℂ) * (r : ℂ) /
        ((N : ℝ) : ℂ)).re = 0 by simp [Complex.mul_re], Real.exp_zero, Complex.norm_real,
      Real.norm_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _), div_eq_mul_inv, one_mul,
      ite_eq_right_iff.mpr fun h ↦ absurd h hk]

/-- Equality between `periodicKernel` and its symmetric complex Fourier series over
$\mathbb{Z} \setminus \{0\}$. -/
theorem periodicKernel_eq_tsum_int {a : ℝ} (ha0 : 0 < a) (N : ℕ) (r : ℝ) :
    (periodicKernel a N r : ℂ) =
      (rieszConst a : ℂ) * ((N : ℝ) ^ a : ℝ) * ∑' k : {k : ℤ // k ≠ 0},
        Complex.exp (2 * Real.pi * Complex.I * k.1 * r / (N : ℝ)) /
          ((|k.1| : ℝ) ^ (1 + a) : ℝ) := by
  have h0 : intRieszTerm a N r 0 = 0 := by simp [intRieszTerm]
  have hsub : ∑' k : {k : ℤ // k ≠ 0},
      Complex.exp (2 * Real.pi * Complex.I * k.1 * r / (N : ℝ)) / ((|k.1| : ℝ) ^ (1 + a) : ℝ) =
      ∑' k : ℤ, intRieszTerm a N r k :=
    (tsum_congr fun k ↦ by simp [intRieszTerm, k.2]).trans (tsum_subtype_ne_zero _ h0)
  rw [hsub, tsum_int_eq_zero_add_nat_pairs (summable_intRieszTerm ha0 N r), h0, zero_add]
  have hcos : ∀ n : ℕ, intRieszTerm a N r (n + 1 : ℕ) + intRieszTerm a N r (-((n + 1 : ℕ) : ℤ)) =
      2 * (cosRieszTerm a N n r : ℂ) := fun n ↦ by
    have hp : intRieszTerm a N r (n + 1 : ℕ) =
        Complex.exp (2 * Real.pi * Complex.I * ((n + 1 : ℕ) : ℝ) * r / (N : ℝ)) /
          (((n + 1 : ℕ) : ℝ) ^ (1 + a) : ℝ) := by
      rw [intRieszTerm, ite_eq_right_iff.mpr (by omega)]; congr 2
      rw [Int.cast_natCast, abs_of_pos (by positivity)]
    have hn : intRieszTerm a N r (-((n + 1 : ℕ) : ℤ)) =
        Complex.exp (-2 * Real.pi * Complex.I * ((n + 1 : ℕ) : ℝ) * r / (N : ℝ)) /
          (((n + 1 : ℕ) : ℝ) ^ (1 + a) : ℝ) := by
      rw [intRieszTerm, ite_eq_right_iff.mpr (by omega)]; congr 1
      · congr 2; push_cast; ring
      · congr 2; rw [Int.cast_neg, Int.cast_natCast, abs_neg, abs_of_pos (by positivity)]
    set θ := Real.pi * ((n + 1 : ℕ) : ℝ) * r / (N : ℝ)
    rw [hp, hn, ← add_div, cosRieszTerm,
      show 2 * Real.pi * ((n + 1 : ℕ) : ℝ) * r / (N : ℝ) = θ * 2 by dsimp [θ]; ring,
      show 2 * (Real.pi : ℂ) * Complex.I * ((n + 1 : ℕ) : ℝ) * r / (N : ℝ) =
        ((θ * 2 : ℝ) : ℂ) * Complex.I by dsimp [θ]; push_cast; ring,
      show -2 * (Real.pi : ℂ) * Complex.I * ((n + 1 : ℕ) : ℝ) * r / (N : ℝ) =
        -((θ * 2 : ℝ) : ℂ) * Complex.I by dsimp [θ]; push_cast; ring,
      Complex.ofReal_div, Complex.ofReal_cos, Complex.cos, Complex.ofReal_mul]
    push_cast; ring
  simp_rw [hcos, tsum_mul_left, ← Complex.ofReal_tsum]
  unfold periodicKernel cosRieszTerm
  simp only [Complex.ofReal_mul, Complex.ofReal_ofNat]
  ring

/-- Full-line Riesz kernel $g(r) = -|r|^a$. -/
noncomputable def lineKernel (a r : ℝ) : ℝ := -|r| ^ a

theorem lineKernel_def (a r : ℝ) : lineKernel a r = -|r| ^ a := by rfl

@[simp]
theorem lineKernel_neg (a r : ℝ) : lineKernel a (-r) = lineKernel a r := by
  simp [lineKernel]

theorem lineKernel_zero {a : ℝ} (ha0 : 0 < a) : lineKernel a 0 = 0 := by
  simp [lineKernel, Real.zero_rpow ha0.ne']

/-- Circle distance $d_N(r, r')$ on $\mathbb{T}_N = \mathbb{R} / (N\mathbb{Z})$. -/
noncomputable def circleDist (N : ℕ) (r r' : ℝ) : ℝ :=
  |r - r' - (round ((r - r') / (N : ℝ)) : ℝ) * (N : ℝ)|

theorem circleDist_def (N : ℕ) (r r' : ℝ) :
    circleDist N r r' = |r - r' - (round ((r - r') / (N : ℝ)) : ℝ) * (N : ℝ)| := by
  rfl

@[simp]
theorem circleDist_self (N : ℕ) (r : ℝ) : circleDist N r r = 0 := by
  simp [circleDist]

/-- Nonnegativity of `circleDist`. -/
theorem circleDist_nonneg (N : ℕ) (r r' : ℝ) : 0 ≤ circleDist N r r' := abs_nonneg _

/-- The circle distance on $\mathbb{T}_N$ ($N \ge 1$) never exceeds $N / 2$. -/
theorem circleDist_le_half {N : ℕ} (hN : 1 ≤ N) (r r' : ℝ) :
    circleDist N r r' ≤ (N : ℝ) / 2 := by
  unfold circleDist
  have hNpos : (0 : ℝ) < N := by positivity
  rw [show r - r' - (round ((r - r') / (N : ℝ)) : ℝ) * (N : ℝ) =
      ((r - r') / (N : ℝ) - (round ((r - r') / (N : ℝ)) : ℝ)) * (N : ℝ) by
        field_simp [hNpos.ne'],
    abs_mul, abs_of_pos hNpos]
  nlinarith [abs_sub_round ((r - r') / (N : ℝ))]

/-- The circle distance is bounded above by the Euclidean distance $|r - r'|$. -/
theorem circleDist_le_abs (N : ℕ) (r r' : ℝ) : circleDist N r r' ≤ |r - r'| := by
  rcases eq_or_ne N 0 with rfl | hN
  · simp [circleDist]
  · have hN1 : 1 ≤ N := Nat.one_le_iff_ne_zero.mpr hN
    by_cases h : |r - r'| ≤ (N : ℝ) / 2
    · have hNpos : (0 : ℝ) < N := by positivity
      have hdiv : |(r - r') / (N : ℝ)| ≤ 1 / 2 := by
        rw [abs_div, abs_of_pos hNpos, div_le_div_iff₀ hNpos zero_lt_two]; linarith
      rcases eq_or_lt_of_le hdiv with heq | hlt
      · exact (circleDist_le_half hN1 r r').trans_eq
          (by rw [abs_div, abs_of_pos hNpos, div_eq_iff hNpos.ne'] at heq; linarith)
      · have hr0 : round ((r - r') / (N : ℝ)) = 0 := by
          rw [abs_lt] at hlt; rw [round_eq, Int.floor_eq_zero_iff]; constructor <;> linarith
        simp [circleDist, hr0]
    · push Not at h
      exact (circleDist_le_half hN1 r r').trans h.le

/-- When $|r - r'| \le N / 2$ ($N \ge 1$), `circleDist N r r'` equals $|r - r'|$. -/
theorem circleDist_eq_of_mem_Icc {N : ℕ} (hN : 1 ≤ N) {r r' : ℝ} (h : |r - r'| ≤ (N : ℝ) / 2) :
    circleDist N r r' = |r - r'| := by
  refine le_antisymm (circleDist_le_abs N r r') ?_
  unfold circleDist
  set k : ℤ := round ((r - r') / (N : ℝ))
  have hNpos : (0 : ℝ) < N := by positivity
  rcases eq_or_ne k 0 with hk | hk
  · simp [hk]
  · have hk1 : (1 : ℝ) ≤ |(k : ℝ)| := by exact_mod_cast Int.one_le_abs hk
    have habs : |(k : ℝ) * (N : ℝ)| - |r - r'| ≤ |r - r' - (k : ℝ) * (N : ℝ)| := by
      simpa [abs_sub_comm] using abs_sub_abs_le_abs_sub ((k : ℝ) * (N : ℝ)) (r - r')
    rw [abs_mul, abs_of_pos hNpos] at habs
    nlinarith

/-- Symmetry of `circleDist`. -/
theorem circleDist_comm (N : ℕ) (r r' : ℝ) : circleDist N r r' = circleDist N r' r := by
  unfold circleDist
  rcases eq_or_ne N 0 with rfl | hN
  · simp [abs_sub_comm]
  · have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hN)
    set x := (r - r') / (N : ℝ)
    have h1 : |r - r' - (round x : ℝ) * (N : ℝ)| = |x - (round x : ℝ)| * (N : ℝ) := by
      rw [show r - r' - (round x : ℝ) * (N : ℝ) = (x - (round x : ℝ)) * (N : ℝ) by
        dsimp [x]; field_simp [hNpos.ne'], abs_mul, abs_of_pos hNpos]
    have h2 : |r' - r - (round (-x) : ℝ) * (N : ℝ)| = |-x - (round (-x) : ℝ)| * (N : ℝ) := by
      rw [show r' - r - (round (-x) : ℝ) * (N : ℝ) = (-x - (round (-x) : ℝ)) * (N : ℝ) by
        dsimp [x]; field_simp [hNpos.ne']; ring, abs_mul, abs_of_pos hNpos]
    rw [show (r' - r) / (N : ℝ) = -x by dsimp [x]; ring, h1, h2,
      abs_sub_round_eq_min, abs_sub_round_eq_min]
    by_cases hfr : Int.fract x = 0
    · obtain ⟨k, hk⟩ := Int.fract_eq_zero_iff.mp hfr
      rw [show (-x) = ((-k : ℤ) : ℝ) by rw [← hk]; push_cast; ring, ← hk, Int.fract_intCast,
        sub_zero, min_eq_left zero_le_one, Int.fract_intCast, sub_zero, min_eq_left zero_le_one]
    · rw [Int.fract_neg hfr, sub_sub_cancel, min_comm]

/-- Invariance of `circleDist N` under integer multiples of the period $N$. -/
theorem circleDist_add_intCast (N : ℕ) (r r' : ℝ) (m : ℤ) :
    circleDist N (r + (m : ℝ) * (N : ℝ)) r' = circleDist N r r' := by
  unfold circleDist
  rcases eq_or_ne N 0 with rfl | hN
  · simp
  · have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hN)
    rw [show (r + (m : ℝ) * (N : ℝ) - r') / (N : ℝ) = (r - r') / (N : ℝ) + m by
      field_simp [hNpos.ne']; ring, round_add_intCast, Int.cast_add]
    congr 1; ring

/-- Invariance of `circleDist N` under natural-number multiples of the period $N$. -/
theorem circleDist_add_natCast (N : ℕ) (r r' : ℝ) (m : ℕ) :
    circleDist N (r + (m : ℝ) * (N : ℝ)) r' = circleDist N r r' := by
  simpa using circleDist_add_intCast N r r' (m : ℤ)

/-- Formula $d_N(r, 0) = \min(r, N - r)$ for $r \in [0, N]$. -/
theorem circleDist_zero_eq {N : ℕ} {r : ℝ} (hr0 : 0 ≤ r) (hrN : r ≤ (N : ℝ)) :
    circleDist N r 0 = min r ((N : ℝ) - r) := by
  rcases eq_or_ne N 0 with rfl | hN
  · have hr_eq : r = 0 := by simp at hrN; linarith
    subst hr_eq; simp [circleDist]
  · have hN1 : 1 ≤ N := Nat.one_le_iff_ne_zero.mpr hN
    by_cases hhalf : r ≤ (N : ℝ) / 2
    · rw [circleDist_eq_of_mem_Icc hN1 (by simpa [abs_of_nonneg hr0] using hhalf),
        sub_zero, abs_of_nonneg hr0, min_eq_left (by linarith)]
    · push Not at hhalf
      have hsub := circleDist_add_intCast N r 0 (-1)
      simp only [Int.cast_neg, Int.cast_one, neg_one_mul] at hsub
      rw [← hsub, circleDist_eq_of_mem_Icc hN1]
      · rw [sub_zero, abs_of_nonpos (by linarith), min_eq_right (by linarith)]; ring
      · rw [sub_zero, abs_of_nonpos (by linarith)]; linarith

/-- Compatibility between `cycleNatDist` on $\{0, \dots, N - 1\}$ and `circleDist`. -/
theorem cycleNatDist_cast_eq_circleDist {N i j : ℕ} (hi : i < N) (hj : j < N) :
    (cycleNatDist N i j : ℝ) = circleDist N (i : ℝ) (j : ℝ) := by
  set d : ℕ := Int.natAbs ((i : ℤ) - j)
  have hd_cast : (d : ℝ) = |(i : ℝ) - (j : ℝ)| := by
    exact_mod_cast (show ((d : ℤ) : ℝ) = |(i : ℝ) - (j : ℝ)| by
      simp only [d, Int.natCast_natAbs, Int.cast_abs, Int.cast_sub, Int.cast_natCast])
  have hd_lt : d < N := by dsimp [d]; omega
  have hdist : circleDist N (i : ℝ) (j : ℝ) = circleDist N (d : ℝ) 0 := by
    rcases le_total (j : ℝ) (i : ℝ) with hji | hij
    · simp [circleDist, (show (d : ℝ) = (i : ℝ) - (j : ℝ) by
        rw [hd_cast, abs_of_nonneg (by linarith)])]
    · rw [circleDist_comm]
      simp [circleDist, (show (d : ℝ) = (j : ℝ) - (i : ℝ) by
        rw [hd_cast, abs_of_nonpos (by linarith)]; ring)]
  have hcyc : cycleNatDist N i j = min d (N - d) := rfl
  rw [hdist, circleDist_zero_eq (Nat.cast_nonneg d) (by exact_mod_cast hd_lt.le),
    hcyc, Nat.cast_min, Nat.cast_sub hd_lt.le]

/-! ### Continuity, symmetry, periodicity, and zero mean -/

/-- Continuity of `periodicKernel a N` on $\mathbb{R}$ for $a > 0$. -/
theorem continuous_periodicKernel {a : ℝ} (ha0 : 0 < a) (N : ℕ) :
    Continuous (periodicKernel a N) := by
  change Continuous fun r ↦ 2 * rieszConst a * (N : ℝ) ^ a * ∑' k : ℕ, cosRieszTerm a N k r
  exact continuous_const.mul (continuous_tsum (fun k ↦ by unfold cosRieszTerm; fun_prop)
    (summable_inv_nat_add_one_rpow (by linarith : 1 < 1 + a)) (norm_cosRieszTerm_le a N))

/-- Evenness $g_N(-r) = g_N(r)$ of the periodic Riesz kernel. -/
@[simp]
theorem periodicKernel_neg (a : ℝ) (N : ℕ) (r : ℝ) :
    periodicKernel a N (-r) = periodicKernel a N r := by
  unfold periodicKernel
  congr 1
  refine tsum_congr fun k ↦ ?_
  rw [show 2 * Real.pi * ((k + 1 : ℕ) : ℝ) * (-r) / (N : ℝ) =
      -(2 * Real.pi * ((k + 1 : ℕ) : ℝ) * r / (N : ℝ)) by ring, Real.cos_neg]

/-- Periodicity $g_N(r + m N) = g_N(r)$ under integer shifts $m \in \mathbb{Z}$. -/
theorem periodicKernel_add_intCast (a : ℝ) (N : ℕ) (r : ℝ) (m : ℤ) :
    periodicKernel a N (r + (m : ℝ) * (N : ℝ)) = periodicKernel a N r := by
  rcases eq_or_ne N 0 with rfl | hN
  · simp [periodicKernel]
  · have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hN)
    unfold periodicKernel
    congr 1
    refine tsum_congr fun k ↦ ?_
    rw [show 2 * Real.pi * ((k + 1 : ℕ) : ℝ) * (r + (m : ℝ) * (N : ℝ)) / (N : ℝ) =
        2 * Real.pi * ((k + 1 : ℕ) : ℝ) * r / (N : ℝ) +
          (((k + 1 : ℕ) : ℤ) * m : ℤ) * (2 * Real.pi) by push_cast; field_simp [hNpos.ne'],
      Real.cos_add_int_mul_two_pi]

/-- Periodicity $g_N(r + m N) = g_N(r)$ under natural-number shifts $m \in \mathbb{N}$. -/
theorem periodicKernel_add_natCast (a : ℝ) (N : ℕ) (r : ℝ) (m : ℕ) :
    periodicKernel a N (r + (m : ℝ) * (N : ℝ)) = periodicKernel a N r := by
  simpa using periodicKernel_add_intCast a N r (m : ℤ)

/-- Reflection symmetry $g_N(N - r) = g_N(r)$ of the periodic Riesz kernel. -/
theorem periodicKernel_refl (a : ℝ) (N : ℕ) (r : ℝ) :
    periodicKernel a N ((N : ℝ) - r) = periodicKernel a N r := by
  have h1 := periodicKernel_add_intCast a N (-r) 1
  simp only [Int.cast_one, one_mul, periodicKernel_neg] at h1
  rw [← h1]; congr 1; ring

/-- Zero-mean identity $\int_0^N g_N(r)\,dr = 0$ for $a > 0$ and $N \ge 1$. -/
theorem integral_periodicKernel_eq_zero {a : ℝ} (ha0 : 0 < a) {N : ℕ} (hN : 1 ≤ N) :
    ∫ r in (0 : ℝ)..(N : ℝ), periodicKernel a N r = 0 := by
  have hNpos : (0 : ℝ) < N := by positivity
  change ∫ r in (0 : ℝ)..(N : ℝ),
    2 * rieszConst a * (N : ℝ) ^ a * ∑' k : ℕ, cosRieszTerm a N k r = 0
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_of_le hNpos.le]
  have hfin : ∑' k : ℕ, ENNReal.ofReal ((((k + 1 : ℕ) : ℝ) ^ (1 + a))⁻¹) ≠ ⊤ := by
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity)
      (summable_inv_nat_add_one_rpow (by linarith : 1 < 1 + a))]
    exact ENNReal.ofReal_ne_top
  rw [MeasureTheory.integral_tsum (fun k ↦ (by unfold cosRieszTerm; fun_prop :
      Measurable (cosRieszTerm a N k)).aestronglyMeasurable)
    (ne_top_of_le_ne_top (ENNReal.mul_ne_top (ENNReal.ofReal_ne_top (r := (N : ℝ))) hfin) (by
      rw [← ENNReal.tsum_mul_left]; refine tsum_le_tsum fun k ↦ ?_
      have hvol : ∫⁻ _ in Ioc (0 : ℝ) (N : ℝ), ENNReal.ofReal ((((k + 1 : ℕ) : ℝ) ^ (1 + a))⁻¹) =
          ENNReal.ofReal (N : ℝ) * ENNReal.ofReal ((((k + 1 : ℕ) : ℝ) ^ (1 + a))⁻¹) := by
        simp [Real.volume_Ioc, mul_comm]
      rw [← hvol]; refine lintegral_mono fun r ↦ ?_; rw [Real.eNorm_eq_ofReal_abs]
      exact ENNReal.ofReal_le_ofReal (norm_cosRieszTerm_le a N k r)))]
  suffices h0 : ∀ k : ℕ, ∫ r in Ioc (0 : ℝ) (N : ℝ), cosRieszTerm a N k r = 0 by
    simp_rw [h0]; simp
  intro k; unfold cosRieszTerm
  rw [← intervalIntegral.integral_of_le hNpos.le, intervalIntegral.integral_div,
    show (fun r : ℝ ↦ Real.cos (2 * Real.pi * ((k + 1 : ℕ) : ℝ) * r / (N : ℝ))) =
      fun r : ℝ ↦ Real.cos ((2 * Real.pi * ((k + 1 : ℕ) : ℝ) / (N : ℝ)) * r) from
      funext fun r ↦ by congr 1; ring,
    intervalIntegral.integral_comp_mul_left (fun u ↦ Real.cos u) (by positivity), integral_cos,
    show (2 * Real.pi * ((k + 1 : ℕ) : ℝ) / (N : ℝ)) * (N : ℝ) =
      (((k + 1) * 2 : ℕ) : ℝ) * Real.pi by push_cast; field_simp [hNpos.ne'],
    mul_zero, Real.sin_zero, sub_zero, Real.sin_nat_mul_pi, smul_zero, zero_div]

/-! ### Oscillatory Gamma-sine integral and image series representation -/

private lemma integral_exp_neg_mul_sin (s R : ℝ) :
    ∫ u in (0 : ℝ)..R, Real.exp (-s * u) * Real.sin u =
      (1 - Real.exp (-s * R) * (s * Real.sin R + Real.cos R)) / (1 + s ^ 2) := by
  have hden : 1 + s ^ 2 ≠ 0 := by positivity
  let F : ℝ → ℝ := fun u ↦ -Real.exp (-s * u) * (s * Real.sin u + Real.cos u) / (1 + s ^ 2)
  have hderiv : ∀ u ∈ [[(0 : ℝ), R]], HasDerivAt F (Real.exp (-s * u) * Real.sin u) u :=
    fun u _ ↦ by
      have h1 : HasDerivAt (fun x : ℝ ↦ -Real.exp (-s * x)) (s * Real.exp (-s * u)) u := by
        convert ((Real.hasDerivAt_exp (-s * u)).comp u ((hasDerivAt_id u).const_mul (-s))).neg
          using 1
        · ext x; simp
        · ring
      convert (h1.mul (((Real.hasDerivAt_sin u).const_mul s).add
        (Real.hasDerivAt_cos u))).div_const (1 + s ^ 2) using 1
      simp only [Pi.add_apply]; field_simp [hden]; ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    ((by fun_prop : Continuous fun u ↦ Real.exp (-s * u) * Real.sin u).intervalIntegrable 0 R)]
  simp only [F, mul_zero, Real.exp_zero, Real.sin_zero, Real.cos_zero]
  field_simp [hden]; ring

private lemma integrableOn_Ioc_rpow_of_lt_zero {p R : ℝ} (hp : -1 < p) (hR : 0 < R) :
    IntegrableOn (fun u : ℝ ↦ u ^ p) (Ioc 0 R) := by
  simpa [intervalIntegrable_iff_integrableOn_Ioc_of_le hR.le] using
    (intervalIntegral.intervalIntegrable_rpow' hp :
      IntervalIntegrable (fun u : ℝ ↦ u ^ p) volume 0 R)

private lemma tendsto_integral_rpow_sub_one_mul_sin {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1) :
    Tendsto (fun R : ℝ ↦ ∫ u in (0 : ℝ)..R, u ^ (a - 1) * Real.sin u)
      atTop (𝓝 (Real.Gamma a * Real.sin (Real.pi * a / 2))) := by
  have h1a0 : 0 < 1 - a := by linarith
  set Γ1 := Real.Gamma (1 - a)
  have hΓ1a : Γ1 ≠ 0 := (Real.Gamma_pos_of_pos h1a0).ne'
  have hrpow_gam : ∀ u : ℝ, 0 < u → (1 / u) ^ (1 - a) * Γ1 = Γ1 * u ^ (a - 1) := fun u hu0 ↦ by
    rw [one_div, Real.inv_rpow hu0.le, ← Real.rpow_neg hu0.le,
      show -(1 - a) = a - 1 by ring, mul_comm]
  let hR_fn : ℝ → ℝ → ℝ :=
    fun s R ↦ (1 - Real.exp (-s * R) * (s * Real.sin R + Real.cos R)) / (1 + s ^ 2)
  have hrepr : ∀ R : ℝ, 0 < R → ∫ u in (0 : ℝ)..R, u ^ (a - 1) * Real.sin u =
      Γ1⁻¹ * ∫ s in Ioi (0 : ℝ), s ^ (-a) * hR_fn s R := fun R hR ↦ by
    let g : ℝ × ℝ → ℝ := fun p ↦ p.2 ^ (1 - a - 1) * Real.exp (-(p.1 * p.2)) * Real.sin p.1
    rw [intervalIntegral.integral_of_le hR.le,
      setIntegral_congr_fun (g := fun u ↦ Γ1⁻¹ * ∫ s in Ioi (0 : ℝ), g (u, s)) measurableSet_Ioc
        (fun u hu ↦ by
          dsimp [g]
          rw [integral_mul_const, Real.integral_rpow_mul_exp_neg_mul_Ioi h1a0 hu.1,
            hrpow_gam u hu.1]
          field_simp [hΓ1a]),
      MeasureTheory.integral_const_mul]
    congr 1
    have hmeas : AEStronglyMeasurable g
        ((volume.restrict (Ioc 0 R)).prod (volume.restrict (Ioi 0))) :=
      (by fun_prop : Measurable g).aestronglyMeasurable
    rw [MeasureTheory.integral_integral_swap ((integrable_prod_iff hmeas).mpr ⟨
      by filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
         exact (TauCeti.integrableOn_rpow_mul_exp_neg_mul_Ioi h1a0 hu.1).mul_const (Real.sin u),
      ((integrableOn_Ioc_rpow_of_lt_zero (by linarith : -1 < a - 1) hR).const_mul Γ1).mono'
        hmeas.norm.integral_prod_right' (by
          filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
          rw [Real.norm_eq_abs,
            abs_of_nonneg (setIntegral_nonneg measurableSet_Ioi fun _ _ ↦ norm_nonneg _)]
          refine (setIntegral_mono_on
            ((TauCeti.integrableOn_rpow_mul_exp_neg_mul_Ioi h1a0 hu.1).mul_const (Real.sin u)).norm
            (TauCeti.integrableOn_rpow_mul_exp_neg_mul_Ioi h1a0 hu.1) measurableSet_Ioi
            fun s (hs : 0 < s) ↦ ?_).trans_eq
            (by rw [Real.integral_rpow_mul_exp_neg_mul_Ioi h1a0 hu.1, hrpow_gam u hu.1])
          simp only [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.rpow_pos_of_pos hs _),
            abs_of_pos (Real.exp_pos _)]
          exact mul_le_of_le_one_right (by positivity) (Real.abs_sin_le_one _))⟩)]
    refine setIntegral_congr_fun measurableSet_Ioi fun s _ ↦ ?_
    rw [setIntegral_congr_fun (g := fun u ↦ s ^ (-a) * (Real.exp (-s * u) * Real.sin u))
        measurableSet_Ioc (fun u _ ↦ by
          dsimp [g]; rw [show 1 - a - 1 = -a by ring, show -(u * s) = -s * u by ring]; ring),
      MeasureTheory.integral_const_mul, ← intervalIntegral.integral_of_le hR.le,
      integral_exp_neg_mul_sin]
  have hbeta := TauCeti.integral_rpow_div_one_add_sq h1a0 (by linarith : 1 - a < 2)
  have hbeta_int : IntegrableOn (fun s : ℝ ↦ s ^ (-a) / (1 + s ^ 2)) (Ioi 0) := by
    have hpos : 0 < ∫ s in Ioi (0 : ℝ), s ^ (1 - a - 1) / (1 + s ^ 2) := by
      rw [hbeta]
      have := Real.sin_pos_of_pos_of_lt_pi (by positivity)
        (by nlinarith [Real.pi_pos] : Real.pi * (1 - a) / 2 < Real.pi)
      positivity
    exact (Integrable.of_integral_ne_zero hpos.ne').congr
      (Eventually.of_forall fun _ ↦ by rw [show 1 - a - 1 = -a by ring])
  have hsc : ∀ (s R : ℝ), 0 < s → |s * Real.sin R + Real.cos R| ≤ s + 1 := fun s R hs ↦
    (abs_add_le _ _).trans (by
      rw [abs_mul, abs_of_pos hs]
      linarith [mul_le_mul_of_nonneg_left (Real.abs_sin_le_one R) hs.le, Real.abs_cos_le_one R])
  have hdom : Tendsto (fun R : ℝ ↦ ∫ s in Ioi (0 : ℝ), s ^ (-a) * hR_fn s R)
      atTop (𝓝 (∫ s in Ioi (0 : ℝ), s ^ (-a) / (1 + s ^ 2))) := by
    refine tendsto_integral_filter_of_dominated_convergence
      (fun s : ℝ ↦ 3 * (s ^ (-a) / (1 + s ^ 2))) (Eventually.of_forall fun _ ↦ by fun_prop) ?_
      (hbeta_int.const_mul 3) ?_
    · filter_upwards [eventually_ge_atTop (1 : ℝ)] with R hR
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with s (hs : 0 < s)
      dsimp [hR_fn]
      rw [abs_mul, abs_of_pos (Real.rpow_pos_of_pos hs _),
        abs_div, abs_of_pos (by positivity : 0 < 1 + s ^ 2)]
      have hexp1 : Real.exp (-s * R) * (s + 1) ≤ Real.exp (-s) * (s + 1) :=
        mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (by nlinarith)) (by positivity)
      have hexps : Real.exp (-s) * (s + 1) ≤ 1 := by
        rw [Real.exp_neg, inv_mul_le_iff₀ (Real.exp_pos s)]; linarith [Real.add_one_le_exp s]
      have := mul_le_mul_of_nonneg_left (hsc s R hs) (Real.exp_pos (-s * R)).le
      have hnum : |1 - Real.exp (-s * R) * (s * Real.sin R + Real.cos R)| ≤ 3 :=
        (abs_sub _ _).trans (by rw [abs_one, abs_mul, abs_of_pos (Real.exp_pos _)]; linarith)
      rw [show 3 * (s ^ (-a) / (1 + s ^ 2)) = s ^ (-a) * (3 / (1 + s ^ 2)) by ring]; gcongr
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with s (hs : 0 < s)
      have hterm0 : Tendsto (fun R : ℝ ↦ Real.exp (-s * R) * (s * Real.sin R + Real.cos R))
          atTop (𝓝 0) := tendsto_zero_iff_norm_tendsto_zero.mpr
        (squeeze_zero (g := fun R : ℝ ↦ Real.exp (-s * R) * (s + 1)) (fun _ ↦ norm_nonneg _)
          (fun R ↦ by
            rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
            exact mul_le_mul_of_nonneg_left (hsc s R hs) (Real.exp_pos _).le)
          (by simpa only [zero_mul, Function.comp_def, id_eq] using (Real.tendsto_exp_atBot.comp
            (tendsto_const_nhds.neg_mul_atTop (by linarith) tendsto_id)).mul_const (s + 1)))
      dsimp [hR_fn]
      simpa [div_eq_mul_inv] using (tendsto_const_nhds (x := s ^ (-a))).mul
        (((tendsto_const_nhds (x := (1 : ℝ))).sub hterm0).div_const (1 + s ^ 2))
  have hval : Γ1⁻¹ * ∫ s in Ioi (0 : ℝ), s ^ (-a) / (1 + s ^ 2) =
      Real.Gamma a * Real.sin (Real.pi * a / 2) := by
    rw [setIntegral_congr_fun measurableSet_Ioi
        (fun _ _ ↦ by rw [show (-a : ℝ) = 1 - a - 1 by ring]), hbeta,
      show Real.pi * (1 - a) / 2 = Real.pi / 2 - Real.pi * a / 2 by ring, Real.sin_pi_div_two_sub]
    have hsin_ne : Real.sin (Real.pi * a) ≠ 0 :=
      (Real.sin_pos_of_pos_of_lt_pi (by positivity)
        (by nlinarith [Real.pi_pos] : Real.pi * a < Real.pi)).ne'
    have hprod : Real.Gamma a * Γ1 *
        (2 * Real.sin (Real.pi * a / 2) * Real.cos (Real.pi * a / 2)) = Real.pi := by
      rw [show 2 * Real.sin (Real.pi * a / 2) * Real.cos (Real.pi * a / 2) = Real.sin (Real.pi * a)
          by convert (Real.sin_two_mul (Real.pi * a / 2)).symm using 2; ring,
        Real.Gamma_mul_Gamma_one_sub a, div_mul_cancel₀ _ hsin_ne]
    have hcos_pos : 0 < Real.cos (Real.pi * a / 2) :=
      Real.cos_pos_of_mem_Ioo ⟨by nlinarith [Real.pi_pos], by nlinarith [Real.pi_pos]⟩
    rw [show Real.pi / (2 * Real.cos (Real.pi * a / 2)) =
        Γ1 * (Real.Gamma a * Real.sin (Real.pi * a / 2)) by
        rw [div_eq_iff (by positivity)]; linear_combination -hprod, inv_mul_cancel_left₀ hΓ1a]
  refine Filter.Tendsto.congr' ?_ (by rw [← hval]; exact hdom.const_mul Γ1⁻¹)
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with R hR; exact (hrepr R hR).symm

private lemma hasDerivAt_rpow_add_const {a c t : ℝ} (ht : 0 < t + c) :
    HasDerivAt (fun x : ℝ ↦ (x + c) ^ a) (a * (t + c) ^ (a - 1)) t := by
  simpa [Function.comp_def] using (Real.hasDerivAt_rpow_const (p := a) (x := t + c)
    (Or.inl ht.ne')).comp t ((hasDerivAt_id t).add_const c)

private lemma hasDerivAt_rpow_const_sub {a c t : ℝ} (ht : 0 < c - t) :
    HasDerivAt (fun x : ℝ ↦ (c - x) ^ a) (-a * (c - t) ^ (a - 1)) t := by
  simpa [Function.comp_def, neg_mul] using (Real.hasDerivAt_rpow_const (p := a) (x := c - t)
    (Or.inl ht.ne')).comp t ((hasDerivAt_id t).const_sub c)

private lemma mvt_zero_bound {f f' : ℝ → ℝ} {C t : ℝ} (hf0 : f 0 = 0)
    (hd : ∀ x ∈ Icc (-|t|) |t|, HasDerivAt f (f' x) x)
    (hb : ∀ x ∈ Icc (-|t|) |t|, |f' x| ≤ C) : |f t| ≤ C * |t| := by
  have hm := (convex_Icc (-|t|) |t|).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun x hx ↦ (hd x hx).hasDerivWithinAt) (fun x hx ↦ by simpa [Real.norm_eq_abs] using hb x hx)
    ⟨by linarith [abs_nonneg t], abs_nonneg t⟩ ⟨neg_abs_le t, le_abs_self t⟩
  rwa [hf0, sub_zero, sub_zero, Real.norm_eq_abs, Real.norm_eq_abs] at hm

private lemma paired_rpow_bound {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1) {X r : ℝ} (hX : 0 < X)
    (hr : |r| ≤ X / 2) : |(|r + X| ^ a + |r - X| ^ a - 2 * X ^ a)| ≤
      2 * a * (1 - a) * (1 / 2 : ℝ) ^ (a - 2) * r ^ 2 * X ^ (a - 2) := by
  have hr_abs := abs_le.mp hr
  set h := r / X
  have hh_abs : |h| ≤ 1 / 2 := by
    rw [abs_div, abs_of_pos hX, div_le_div_iff₀ hX zero_lt_two]; linarith
  have hh_bounds := abs_le.mp hh_abs
  let φ : ℝ → ℝ := fun t ↦ (t + 1) ^ a + (1 - t) ^ a - 2
  let φ' : ℝ → ℝ := fun t ↦ a * (t + 1) ^ (a - 1) - a * (1 - t) ^ (a - 1)
  let φ'' : ℝ → ℝ := fun t ↦ a * (a - 1) * (t + 1) ^ (a - 2) + a * (a - 1) * (1 - t) ^ (a - 2)
  set C2 := 2 * a * (1 - a) * (1 / 2 : ℝ) ^ (a - 2)
  have hsub : ∀ t : ℝ, |t| ≤ 1 / 2 → Icc (-|t|) |t| ⊆ Icc (-(1 / 2 : ℝ)) (1 / 2) :=
    fun t ht x hx ↦ ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have hφ'_bound : ∀ t : ℝ, |t| ≤ 1 / 2 → |φ' t| ≤ C2 * |t| := fun t ht ↦
    mvt_zero_bound (f := φ') (f' := φ'') (by simp [φ']) (fun x hx ↦ by
      obtain ⟨hx1, hx2⟩ := hsub t ht hx
      convert ((hasDerivAt_rpow_add_const (a := a - 1) (c := 1) (by linarith)).const_mul a).sub
        ((hasDerivAt_rpow_const_sub (a := a - 1) (c := 1) (t := x) (by linarith)).const_mul a)
        using 1
      dsimp [φ'']; rw [show a - 1 - 1 = a - 2 by ring]; ring) (fun x hx ↦ by
      obtain ⟨hx1, hx2⟩ := hsub t ht hx
      have ha_neg : a * (a - 1) ≤ 0 := by nlinarith
      have h1 := mul_le_mul_of_nonpos_left (Real.rpow_le_rpow_of_nonpos (by norm_num)
        (by linarith : 1 / 2 ≤ x + 1) (by linarith : a - 2 ≤ 0)) ha_neg
      have h2 := mul_le_mul_of_nonpos_left (Real.rpow_le_rpow_of_nonpos (by norm_num)
        (by linarith : 1 / 2 ≤ 1 - x) (by linarith : a - 2 ≤ 0)) ha_neg
      rw [abs_of_nonpos (by
        dsimp [φ'']
        nlinarith [Real.rpow_pos_of_pos (by linarith : 0 < x + 1) (a - 2),
          Real.rpow_pos_of_pos (by linarith : 0 < 1 - x) (a - 2)])]
      dsimp [φ'', C2]; ring_nf at h1 h2 ⊢; linarith)
  have hφ_bound : |φ h| ≤ C2 * h ^ 2 := by
    refine (mvt_zero_bound (f := φ) (f' := φ') (by simp [φ]; norm_num) (fun x hx ↦ by
      obtain ⟨hx1, hx2⟩ := hsub h hh_abs hx
      convert ((hasDerivAt_rpow_add_const (a := a) (c := 1) (by linarith)).add
        (hasDerivAt_rpow_const_sub (a := a) (c := 1) (t := x) (by linarith))).sub_const 2 using 1
      dsimp [φ']; ring)
      (fun x hx ↦ (hφ'_bound x (abs_le.mpr (hsub h hh_abs hx))).trans
        (mul_le_mul_of_nonneg_left (abs_le.mpr hx) (by positivity [C2])))).trans_eq ?_
    rw [mul_assoc, ← sq, sq_abs]
  rw [show |r + X| ^ a + |r - X| ^ a - 2 * X ^ a = X ^ a * φ h by
      rw [abs_of_pos (by linarith : 0 < r + X), abs_of_nonpos (by linarith : r - X ≤ 0), neg_sub,
        show r + X = X * (h + 1) by dsimp [h]; field_simp [hX.ne'],
        show X - r = X * (1 - h) by dsimp [h]; field_simp [hX.ne'],
        Real.mul_rpow hX.le (by linarith [hh_bounds.1]),
        Real.mul_rpow hX.le (by linarith [hh_bounds.2])]
      dsimp [φ]; ring,
    abs_mul, abs_of_pos (Real.rpow_pos_of_pos hX a),
    (show C2 * r ^ 2 * X ^ (a - 2) = X ^ a * (C2 * h ^ 2) by
      dsimp [h]; rw [div_pow, show a - 2 = a - (2 : ℕ) by norm_num, Real.rpow_sub hX,
        Real.rpow_natCast]; field_simp [hX.ne'])]
  exact mul_le_mul_of_nonneg_left hφ_bound (Real.rpow_nonneg hX.le a)

private lemma rpow_sub_two_nat_mul_eq (a : ℝ) (m : ℕ) {N : ℕ} (hN : 1 ≤ N) :
    (shiftNode N m) ^ (a - 2) = (N : ℝ) ^ (a - 2) * (((m + 1 : ℕ) : ℝ) ^ (2 - a))⁻¹ := by
  have hm1 : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
  have hNpos : (0 : ℝ) < (N : ℝ) := by positivity
  dsimp [shiftNode]
  rw [Real.mul_rpow hm1.le hNpos.le, ← Real.rpow_neg hm1.le,
    show -(2 - a) = a - 2 by ring, mul_comm]

/-- Paired image summand $|r + (m + 1) N|^a + |r - (m + 1) N|^a - 2 ((m + 1) N)^a$ in the image
series representation of $g_N(r) - g_N(0)$. -/
noncomputable def imagePairTerm (a : ℝ) (N m : ℕ) (r : ℝ) : ℝ :=
  |r + ((m + 1 : ℕ) : ℝ) * (N : ℝ)| ^ a +
    |r - ((m + 1 : ℕ) : ℝ) * (N : ℝ)| ^ a -
    2 * (((m + 1 : ℕ) : ℝ) * (N : ℝ)) ^ a

theorem imagePairTerm_def (a : ℝ) (N m : ℕ) (r : ℝ) :
    imagePairTerm a N m r =
      |r + ((m + 1 : ℕ) : ℝ) * (N : ℝ)| ^ a +
        |r - ((m + 1 : ℕ) : ℝ) * (N : ℝ)| ^ a -
        2 * (((m + 1 : ℕ) : ℝ) * (N : ℝ)) ^ a := by
  rfl

/-- Second-order Taylor bound on the paired image summand `imagePairTerm` whenever
$|r| \le (m + 1) N / 2$. -/
theorem abs_imagePairTerm_le {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1) {N : ℕ} (hN : 1 ≤ N) (m : ℕ)
    {r : ℝ} (hr : |r| ≤ ((m + 1 : ℕ) : ℝ) * (N : ℝ) / 2) :
    |imagePairTerm a N m r| ≤
      2 * a * (1 - a) * (1 / 2 : ℝ) ^ (a - 2) * r ^ 2 * (N : ℝ) ^ (a - 2) *
        (((m + 1 : ℕ) : ℝ) ^ (2 - a))⁻¹ := by
  unfold imagePairTerm
  refine (paired_rpow_bound ha0 ha1 (shiftNode_pos hN m) hr).trans_eq ?_
  rw [rpow_sub_two_nat_mul_eq a m hN, ← mul_assoc]

/-- Full image-series kernel $K_N(r) = -|r|^a - \sum_{m \ge 0} \text{`imagePairTerm`}(a, N, m, r)$
representing $g_N(r) - g_N(0)$. -/
noncomputable def imageKernel (a : ℝ) (N : ℕ) (r : ℝ) : ℝ :=
  -|r| ^ a - ∑' m : ℕ, imagePairTerm a N m r

theorem imageKernel_def (a : ℝ) (N : ℕ) (r : ℝ) :
    imageKernel a N r = -|r| ^ a - ∑' m : ℕ, imagePairTerm a N m r := by
  rfl

/-- Symmetric truncated image-series kernel
$K_{N, M}(r) = -\sum_{\ell = -M}^{M} (|r + \ell N|^a - |\ell N|^a)$. -/
noncomputable def partialImageKernel (a : ℝ) (N M : ℕ) (r : ℝ) : ℝ :=
  -∑ ℓ ∈ Finset.Icc (-(M : ℤ)) (M : ℤ), (|r + (ℓ : ℝ) * (N : ℝ)| ^ a - |(ℓ : ℝ) * (N : ℝ)| ^ a)

theorem partialImageKernel_def (a : ℝ) (N M : ℕ) (r : ℝ) :
    partialImageKernel a N M r =
      -∑ ℓ ∈ Finset.Icc (-(M : ℤ)) (M : ℤ),
        (|r + (ℓ : ℝ) * (N : ℝ)| ^ a - |(ℓ : ℝ) * (N : ℝ)| ^ a) := by
  rfl

private lemma Icc_int_succ (M : ℕ) : Finset.Icc (-((M + 1 : ℕ) : ℤ)) ((M + 1 : ℕ) : ℤ) =
    insert (-((M + 1 : ℕ) : ℤ)) (insert ((M + 1 : ℕ) : ℤ) (Finset.Icc (-(M : ℤ)) (M : ℤ))) := by
  ext x; simp only [Finset.mem_Icc, Finset.mem_insert, Nat.cast_add, Nat.cast_one]; omega

private lemma partialImageKernel_eq_range {a : ℝ} (ha0 : 0 < a) (N M : ℕ) (r : ℝ) :
    partialImageKernel a N M r = -|r| ^ a - ∑ m ∈ Finset.range M, imagePairTerm a N m r := by
  induction M with
  | zero => simp [partialImageKernel, abs_zero, Real.zero_rpow ha0.ne']
  | succ M ih =>
    unfold partialImageKernel at ih ⊢
    rw [Icc_int_succ, Finset.sum_insert (by simp; omega), Finset.sum_insert (by simp),
      neg_add, neg_add, ← add_assoc, ih, Finset.sum_range_succ]
    simp only [Int.cast_neg, Int.cast_natCast, neg_mul, ← sub_eq_add_neg, abs_neg,
      abs_of_nonneg (by positivity : 0 ≤ ((M + 1 : ℕ) : ℝ) * (N : ℝ))]
    unfold imagePairTerm; push_cast; ring

/-- Absolute summability of the paired image series `imagePairTerm a N · r` for $a \in (0, 1)$
and $N \ge 1$. -/
theorem summable_imageSeries {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1)
    {N : ℕ} (hN : 1 ≤ N) (r : ℝ) : Summable fun m : ℕ ↦ imagePairTerm a N m r := by
  obtain ⟨M₀, hM₀⟩ := exists_nat_gt (2 * |r|)
  rw [← summable_nat_add_iff M₀]
  set C := 2 * a * (1 - a) * (1 / 2 : ℝ) ^ (a - 2) * r ^ 2 * (N : ℝ) ^ (a - 2)
  refine .of_norm_bounded (summable_two_sub_mul ha1 C) fun m ↦ ?_
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hrX : |r| ≤ shiftNode N (m + M₀) / 2 := by
    have : 2 * |r| ≤ ((m + M₀ + 1 : ℕ) : ℝ) := by
      push_cast; linarith [(Nat.cast_nonneg m : (0 : ℝ) ≤ m)]
    dsimp [shiftNode]; nlinarith
  rw [Real.norm_eq_abs]
  have hb := abs_imagePairTerm_le ha0 ha1 hN (m + M₀) hrX
  have hpow : (((m + M₀ + 1 : ℕ) : ℝ) ^ (2 - a))⁻¹ ≤ (((m + 1 : ℕ) : ℝ) ^ (2 - a))⁻¹ :=
    inv_anti₀ (by positivity) (Real.rpow_le_rpow (by positivity)
      (by push_cast; linarith [(Nat.cast_nonneg M₀ : (0 : ℝ) ≤ M₀)]) (by linarith))
  exact hb.trans (mul_le_mul_of_nonneg_left hpow (by positivity))

/-- Uniform convergence of the truncated image kernels `partialImageKernel a N M` to
`imageKernel a N` on every compact interval $[-R, R]$. -/
theorem tendstoUniformlyOn_partialImageKernel {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1)
    {N : ℕ} (hN : 1 ≤ N) (R : ℝ) :
    TendstoUniformlyOn (fun M r ↦ partialImageKernel a N M r) (imageKernel a N) atTop
      (Icc (-R) R) := by
  set R₀ := max R 0
  obtain ⟨M₀, hM₀⟩ := exists_nat_gt (2 * R₀)
  set C := 2 * a * (1 - a) * (1 / 2 : ℝ) ^ (a - 2) * R₀ ^ 2 * (N : ℝ) ^ (a - 2)
  let u : ℕ → ℝ := fun m ↦ if m < M₀ then
    2 * (R₀ + shiftNode N m) ^ a + 2 * (shiftNode N m) ^ a
    else C * (((m + 1 : ℕ) : ℝ) ^ (2 - a))⁻¹
  have hu_sum : Summable u := by
    rw [← summable_nat_add_iff M₀]
    exact ((summable_nat_add_iff M₀).mpr (summable_two_sub_mul ha1 C)).congr fun m ↦ by simp [u]
  have hunif := Metric.tendstoUniformlyOn_iff.mp
    (tendstoUniformlyOn_tsum (f := fun m r ↦ imagePairTerm a N m r) (s := Icc (-R) R) hu_sum
      fun m r hr ↦ by
        have hr_max : |r| ≤ R₀ := abs_le.mpr
          ⟨by linarith [hr.1, le_max_left R 0, le_max_right R 0], hr.2.trans (le_max_left R 0)⟩
        have hmN : 0 ≤ shiftNode N m := (shiftNode_pos hN m).le
        rw [Real.norm_eq_abs]
        by_cases hm : m < M₀
        · simp only [u, hm, ↓reduceIte]
          have h1 : |r + shiftNode N m| ^ a ≤ (R₀ + shiftNode N m) ^ a := Real.rpow_le_rpow
            (abs_nonneg _) ((abs_add_le r _).trans (by rw [abs_of_nonneg hmN]; linarith)) ha0.le
          have h2 : |r - shiftNode N m| ^ a ≤ (R₀ + shiftNode N m) ^ a := Real.rpow_le_rpow
            (abs_nonneg _) ((abs_sub r _).trans (by rw [abs_of_nonneg hmN]; linarith)) ha0.le
          have := Real.rpow_nonneg (abs_nonneg (r + shiftNode N m)) a
          have := Real.rpow_nonneg (abs_nonneg (r - shiftNode N m)) a
          have := Real.rpow_nonneg hmN a
          unfold imagePairTerm
          rw [abs_le]
          constructor <;> linarith
        · simp only [u, hm, ↓reduceIte]
          have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
          have hrX : |r| ≤ shiftNode N m / 2 := by
            have : (M₀ : ℝ) ≤ (m : ℝ) := by exact_mod_cast (not_lt.mp hm)
            have : 2 * |r| ≤ ((m + 1 : ℕ) : ℝ) := by push_cast; linarith
            dsimp [shiftNode]; nlinarith
          have hb := abs_imagePairTerm_le ha0 ha1 hN m hrX
          have : r ^ 2 ≤ R₀ ^ 2 := by nlinarith [abs_nonneg r, sq_abs r]
          refine hb.trans ?_
          dsimp [C]
          nlinarith [show 0 ≤ 2 * a * (1 - a) * (1 / 2 : ℝ) ^ (a - 2) *
            ((N : ℝ) ^ (a - 2) * (((m + 1 : ℕ) : ℝ) ^ (2 - a))⁻¹) by positivity])
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  filter_upwards [tendsto_finset_range.eventually (hunif ε hε)] with M hM r hr
  rw [partialImageKernel_eq_range ha0]; dsimp [imageKernel]
  rw [dist_eq_norm, show (-|r| ^ a - ∑' m : ℕ, imagePairTerm a N m r) -
      (-|r| ^ a - ∑ m ∈ Finset.range M, imagePairTerm a N m r) =
      (∑ m ∈ Finset.range M, imagePairTerm a N m r) - ∑' m : ℕ, imagePairTerm a N m r by ring,
    ← dist_eq_norm, dist_comm]
  exact hM r hr

private lemma continuous_imageKernel {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1)
    {N : ℕ} (hN : 1 ≤ N) : Continuous (imageKernel a N) := by
  refine continuousOn_univ.mp fun r _ ↦ ?_
  have hcont_on := (tendstoUniformlyOn_partialImageKernel ha0 ha1 hN (|r| + 1)).continuousOn
    (Eventually.of_forall fun M ↦ (by
      unfold partialImageKernel; fun_prop : Continuous (partialImageKernel a N M)).continuousOn
      ).frequently
  exact (hcont_on.continuousAt
    (Icc_mem_nhds (by linarith [neg_abs_le r]) (by linarith [le_abs_self r]))).continuousWithinAt

private lemma imageKernel_neg (a : ℝ) (N : ℕ) (r : ℝ) :
    imageKernel a N (-r) = imageKernel a N r := by
  unfold imageKernel imagePairTerm
  rw [abs_neg]
  congr 1
  refine tsum_congr fun m ↦ ?_
  rw [show |-r + shiftNode N m| = |r - shiftNode N m| by rw [← abs_neg]; congr 1; ring,
    show |-r - shiftNode N m| = |r + shiftNode N m| by rw [← abs_neg]; congr 1; ring]
  ring

private lemma imageKernel_zero {a : ℝ} (ha0 : 0 < a) (N : ℕ) : imageKernel a N 0 = 0 := by
  have h0 : ∀ m : ℕ, imagePairTerm a N m 0 = 0 := fun m ↦ by
    dsimp [imagePairTerm]
    rw [zero_add, zero_sub, abs_neg,
      abs_of_nonneg (by positivity : 0 ≤ ((m + 1 : ℕ) : ℝ) * (N : ℝ))]
    ring
  simp [imageKernel, h0, abs_zero, Real.zero_rpow ha0.ne']

private lemma imageKernel_periodic {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1) {N : ℕ} (hN : 1 ≤ N) :
    Function.Periodic (imageKernel a N) (N : ℝ) := by
  intro r
  have h1 := (tendstoUniformlyOn_partialImageKernel ha0 ha1 hN (|r + (N : ℝ)|)).tendsto_at
    ⟨neg_abs_le _, le_abs_self _⟩
  have h2 := (tendstoUniformlyOn_partialImageKernel ha0 ha1 hN (|r|)).tendsto_at
    ⟨neg_abs_le _, le_abs_self _⟩
  have hdiff_id : ∀ M : ℕ, partialImageKernel a N M (r + (N : ℝ)) - partialImageKernel a N M r =
      -|r + shiftNode N M| ^ a + |r - (M : ℝ) * (N : ℝ)| ^ a := fun M ↦ by
    unfold partialImageKernel shiftNode; simp only [Finset.sum_sub_distrib]
    rw [show ∑ ℓ ∈ Finset.Icc (-(M : ℤ)) (M : ℤ), |r + (N : ℝ) + (ℓ : ℝ) * (N : ℝ)| ^ a =
          ∑ ℓ ∈ Finset.Icc (-(M : ℤ) + 1) ((M : ℤ) + 1), |r + (ℓ : ℝ) * (N : ℝ)| ^ a from
        Finset.sum_bij (fun ℓ _ ↦ ℓ + 1)
          (fun ℓ hℓ ↦ Finset.mem_Icc.mpr ⟨by linarith [(Finset.mem_Icc.mp hℓ).1],
            by linarith [(Finset.mem_Icc.mp hℓ).2]⟩) (fun _ _ _ _ h ↦ by omega)
          (fun ℓ hℓ ↦ ⟨ℓ - 1, Finset.mem_Icc.mpr ⟨by linarith [(Finset.mem_Icc.mp hℓ).1],
            by linarith [(Finset.mem_Icc.mp hℓ).2]⟩, by ring⟩)
          (fun ℓ _ ↦ by congr 2; push_cast; ring),
      show Finset.Icc (-(M : ℤ) + 1) ((M : ℤ) + 1) =
          insert ((M : ℤ) + 1) (Finset.Icc (-(M : ℤ) + 1) (M : ℤ)) from by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega,
      Finset.sum_insert (by simp only [Finset.mem_Icc]; omega),
      show Finset.Icc (-(M : ℤ)) (M : ℤ) =
          insert (-(M : ℤ)) (Finset.Icc (-(M : ℤ) + 1) (M : ℤ)) from by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega]
    have hsum_ins2 : ∑ x ∈ insert (-(M : ℤ)) (Finset.Icc (-(M : ℤ) + 1) (M : ℤ)),
        |r + (x : ℝ) * (N : ℝ)| ^ a = |r + ((-(M : ℤ) : ℤ) : ℝ) * (N : ℝ)| ^ a +
        ∑ x ∈ Finset.Icc (-(M : ℤ) + 1) (M : ℤ), |r + (x : ℝ) * (N : ℝ)| ^ a :=
      Finset.sum_insert (by simp only [Finset.mem_Icc]; omega)
    rw [hsum_ins2]; simp only [Int.cast_neg, Int.cast_add, Int.cast_one, Int.cast_natCast, neg_mul]
    rw [show |r + -((M : ℝ) * (N : ℝ))| ^ a = |r - (M : ℝ) * (N : ℝ)| ^ a by congr 1]
    push_cast; ring
  have hdiff0 : Tendsto (fun M : ℕ ↦ -|r + shiftNode N M| ^ a + |r - (M : ℝ) * (N : ℝ)| ^ a)
      atTop (𝓝 0) := by
    refine tendsto_zero_iff_norm_tendsto_zero.mpr ?_
    obtain ⟨M₀, hM₀⟩ := exists_nat_gt ((|r| + (N : ℝ)) / (N : ℝ))
    have hNpos : (0 : ℝ) < (N : ℝ) := by positivity
    refine squeeze_zero_norm' ?_ (by
      simpa [Function.comp_def, sub_eq_add_neg] using
        (((tendsto_rpow_neg_atTop (by linarith : 0 < 1 - a)).comp
          (tendsto_atTop_add_const_right atTop (-|r|)
            (tendsto_natCast_atTop_atTop.atTop_mul_const hNpos))).const_mul a).mul_const
          (2 * |r| + (N : ℝ)))
    filter_upwards [eventually_ge_atTop (M₀ + 1)] with M hM
    have hMN : |r| + (N : ℝ) < (M : ℝ) * (N : ℝ) :=
      (div_lt_iff₀ hNpos).mp (hM₀.trans (by exact_mod_cast (by omega : M₀ < M)))
    set x₁ := (M : ℝ) * (N : ℝ) - r; set x₂ := r + shiftNode N M
    have hlow : ∀ t ∈ uIcc x₁ x₂, (M : ℝ) * (N : ℝ) - |r| ≤ t := fun t ht ↦ by
      have : (M : ℝ) * (N : ℝ) - |r| ≤ x₁ := by dsimp [x₁]; linarith [le_abs_self r]
      have : (M : ℝ) * (N : ℝ) - |r| ≤ x₂ := by
        dsimp [x₂, shiftNode]; push_cast; linarith [neg_abs_le r]
      rcases mem_uIcc.mp ht with h | h <;> linarith [h.1]
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_abs,
      show |r - (M : ℝ) * (N : ℝ)| = x₁ by
        rw [abs_of_nonpos (by linarith [le_abs_self r])]; dsimp [x₁]; ring,
      show |r + shiftNode N M| = x₂ by
        exact abs_of_pos (by dsimp [shiftNode]; push_cast; linarith [neg_abs_le r, hNpos])]
    have hmvt := (convex_uIcc x₁ x₂).norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := fun t : ℝ ↦ t ^ a) (f' := fun t : ℝ ↦ a * t ^ (a - 1))
      (fun t ht ↦ (Real.hasDerivAt_rpow_const
        (Or.inl (lt_of_lt_of_le (by linarith) (hlow t ht)).ne')).hasDerivWithinAt)
      (fun t ht ↦ by
        rw [Real.norm_eq_abs, abs_of_pos (mul_pos ha0 (Real.rpow_pos_of_pos
          (lt_of_lt_of_le (by linarith) (hlow t ht)) _))]
        exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos (by linarith) (hlow t ht)
          (by linarith : a - 1 ≤ 0)) ha0.le) left_mem_uIcc right_mem_uIcc
    rw [Real.norm_eq_abs, Real.norm_eq_abs] at hmvt
    have hlen : |x₂ - x₁| ≤ 2 * |r| + (N : ℝ) := by
      rw [show x₂ - x₁ = 2 * r + (N : ℝ) by dsimp [x₁, x₂, shiftNode]; push_cast; ring]
      exact (abs_add_le _ _).trans (by rw [abs_mul, abs_of_pos zero_lt_two, abs_of_pos hNpos])
    rw [show |-x₂ ^ a + x₁ ^ a| = |x₂ ^ a - x₁ ^ a| by rw [← abs_neg]; congr 1; ring,
      show a * ((M : ℝ) * (N : ℝ) + -|r|) ^ (a + -1) = a * ((M : ℝ) * (N : ℝ) - |r|) ^ (a - 1) by
        ring_nf]
    nlinarith [mul_nonneg ha0.le
      (Real.rpow_nonneg (by linarith : 0 ≤ (M : ℝ) * (N : ℝ) - |r|) (a - 1))]
  exact sub_eq_zero.mp (tendsto_nhds_unique ((h1.sub h2).congr hdiff_id) hdiff0)

private lemma intervalIntegral_finset_sum {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℂ)
    (a b : ℝ) (hf : ∀ i ∈ s, IntervalIntegrable (f i) volume a b) :
    ∫ r in a..b, ∑ i ∈ s, f i r = ∑ i ∈ s, ∫ r in a..b, f i r := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]; simp_rw [← Finset.sum_apply]
    rw [intervalIntegral.integral_add (hf i (Finset.mem_insert_self i s))
      (IntervalIntegrable.sum s fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))]
    simp_rw [Finset.sum_apply]; exact congrArg _ (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

private lemma integral_rpow_mul_cos_ibp {a ω L : ℝ} (ha0 : 0 < a) (hω : 0 < ω) (hL : 0 < L)
    (hsinL : Real.sin (ω * L) = 0) :
    ∫ t in (0 : ℝ)..L, t ^ a * Real.cos (ω * t) =
      -(a / ω) * ∫ t in (0 : ℝ)..L, t ^ (a - 1) * Real.sin (ω * t) := by
  have h_int2 : IntervalIntegrable (fun t : ℝ ↦ t ^ (a - 1) * Real.sin (ω * t)) volume 0 L :=
    (((intervalIntegrable_iff_integrableOn_Ioc_of_le hL.le).mpr
      (integrableOn_Ioc_rpow_of_lt_zero (by linarith : -1 < a - 1) hL)).continuousOn_mul
      (by fun_prop : Continuous fun t : ℝ ↦ Real.sin (ω * t)).continuousOn).congr_ae
      (Eventually.of_forall fun _ ↦ mul_comm _ _)
  have ht1 : Tendsto (fun ε : ℝ ↦ ∫ t in ε..L, t ^ a * Real.cos (ω * t)) (𝓝[>] 0)
      (𝓝 (∫ t in (0 : ℝ)..L, t ^ a * Real.cos (ω * t))) := by
    have hc := ((intervalIntegral.continuous_primitive (((Continuous.rpow_const continuous_id
      fun _ ↦ Or.inr ha0.le).mul
      (by fun_prop : Continuous fun t : ℝ ↦ Real.cos (ω * t))).intervalIntegrable (μ := volume))
      L).tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
    rw [intervalIntegral.integral_symm 0 L] at hc
    simp_rw [intervalIntegral.integral_symm _ L] at hc; simpa using hc.neg
  have ht2_int : Tendsto (fun ε : ℝ ↦ ∫ t in ε..L, t ^ (a - 1) * Real.sin (ω * t)) (𝓝[>] 0)
      (𝓝 (∫ t in (0 : ℝ)..L, t ^ (a - 1) * Real.sin (ω * t))) := by
    have h0 := ((intervalIntegral.continuousOn_primitive_Icc
      ((intervalIntegrable_iff_integrableOn_Icc_of_le hL.le).mp h_int2)) 0
      ⟨le_rfl, hL.le⟩).tendsto.mono_left (nhdsWithin_mono 0 Ioc_subset_Icc_self)
    rw [nhdsWithin_Ioc_eq_nhdsGT hL] at h0
    refine (((tendsto_const_nhds (x := ∫ t in (0 : ℝ)..L, t ^ (a - 1) * Real.sin (ω * t))).sub
      h0).congr' ?_).trans_eq (by simp)
    filter_upwards [Ioo_mem_nhdsGT hL] with ε hε
    rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hε.1.le]
    linarith [intervalIntegral.integral_add_adjacent_intervals (h_int2.mono_set (by
      rw [uIcc_of_le hε.1.le, uIcc_of_le hL.le]; exact Icc_subset_Icc_right hε.2.le))
      (h_int2.mono_set (by
        rw [uIcc_of_le hε.2.le, uIcc_of_le hL.le]; exact Icc_subset_Icc_left hε.1.le))]
  have ht0 : Tendsto (fun ε : ℝ ↦ -(ε ^ a * (Real.sin (ω * ε) / ω))) (𝓝[>] 0) (𝓝 0) := by
    simpa [Real.zero_rpow ha0.ne'] using ((((Continuous.rpow_const continuous_id
      fun _ ↦ Or.inr ha0.le).tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))).mul
      (((by fun_prop : Continuous fun ε : ℝ ↦ Real.sin (ω * ε) / ω).tendsto 0).mono_left
        (nhdsWithin_le_nhds (s := Ioi 0)))).neg
  have hlim := ht0.sub (ht2_int.const_mul (a / ω)); rw [zero_sub, ← neg_mul] at hlim
  refine tendsto_nhds_unique ht1 (hlim.congr' ?_)
  filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Iio_mem_nhds hL)] with ε hε0 hεL
  have hε0' : 0 < ε := hε0
  have hεL' : ε < L := hεL
  have hu_cont : ContinuousOn (fun t : ℝ ↦ a * t ^ (a - 1)) [[ε, L]] := by
    rw [uIcc_of_le hεL'.le]
    exact continuousOn_const.mul
      (ContinuousOn.rpow_const continuousOn_id fun t ht ↦ Or.inl (by linarith [ht.1]))
  have h := intervalIntegral.integral_mul_deriv_eq_deriv_mul (a := ε) (b := L)
    (u := fun t : ℝ ↦ t ^ a) (u' := fun t : ℝ ↦ a * t ^ (a - 1))
    (v := fun t : ℝ ↦ Real.sin (ω * t) / ω) (v' := fun t : ℝ ↦ Real.cos (ω * t))
    (fun t ht ↦ by
      rw [uIcc_of_le hεL'.le] at ht
      exact Real.hasDerivAt_rpow_const (Or.inl (by linarith [ht.1])))
    (fun t _ ↦ by
      have hd := ((Real.hasDerivAt_sin (ω * t)).comp t ((hasDerivAt_id t).const_mul ω)).div_const ω
      rwa [mul_one, mul_div_cancel_right₀ _ hω.ne'] at hd)
    hu_cont.intervalIntegrable
    ((by fun_prop : Continuous fun t : ℝ ↦ Real.cos (ω * t)).intervalIntegrable ε L)
  simp only [hsinL, zero_div, mul_zero, zero_sub] at h
  rw [h, ← intervalIntegral.integral_const_mul]; symm; congr 1
  exact intervalIntegral.integral_congr fun _ _ ↦ by ring

private lemma partialImageKernel_fourier_integral {a : ℝ} (ha0 : 0 < a) {N : ℕ} (hN : 1 ≤ N)
    (M : ℕ) {k : ℕ} (hk : 1 ≤ k) :
    (1 / (N : ℝ)) * ∫ r in (-(N : ℝ) / 2)..((N : ℝ) / 2), (partialImageKernel a N M r : ℂ) *
        Complex.exp (-2 * Real.pi * Complex.I * (k : ℝ) * r / (N : ℝ)) =
      ((2 * a / ((N : ℝ) * (2 * Real.pi * (k : ℝ) / (N : ℝ)))) *
        ∫ t in (0 : ℝ)..(((M : ℝ) + 1 / 2) * (N : ℝ)),
          t ^ (a - 1) * Real.sin ((2 * Real.pi * (k : ℝ) / (N : ℝ)) * t) : ℝ) := by
  have hNpos : (0 : ℝ) < (N : ℝ) := by positivity
  have hNneC : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  set ω := 2 * Real.pi * (k : ℝ) / (N : ℝ); have hω : 0 < ω := by positivity
  set c_exp : ℂ := -2 * (Real.pi : ℂ) * Complex.I * (k : ℝ) / (N : ℝ)
  set f : ℝ → ℂ := fun t ↦ ((|t| ^ a : ℝ) : ℂ) * Complex.exp (-((ω * t : ℝ) : ℂ) * Complex.I)
  set L := ((M : ℝ) + 1 / 2) * (N : ℝ)
  have hf_int : ∀ x y : ℝ, IntervalIntegrable f volume x y :=
    fun x y ↦ (by fun_prop : Continuous f).intervalIntegrable x y
  have hzero_const : ∀ c : ℂ, ∫ r in (-(N : ℝ) / 2)..((N : ℝ) / 2),
      c * Complex.exp (-2 * Real.pi * Complex.I * (k : ℝ) * r / (N : ℝ)) = 0 := fun c ↦ by
    rw [intervalIntegral.integral_const_mul,
      show (fun r : ℝ ↦ Complex.exp (-2 * Real.pi * Complex.I * (k : ℝ) * r / (N : ℝ))) =
        fun r : ℝ ↦ Complex.exp (c_exp * (r : ℂ)) from
          funext fun r ↦ by dsimp [c_exp]; congr 1; ring,
      integral_exp_mul_complex (by dsimp [c_exp]; simp [Complex.I_ne_zero, Real.pi_ne_zero,
        show k ≠ 0 by omega, show N ≠ 0 by omega]),
      show Complex.exp (c_exp * (((N : ℝ) / 2 : ℝ) : ℂ)) =
        Complex.exp (c_exp * ((-(N : ℝ) / 2 : ℝ) : ℂ)) by
          rw [show c_exp * (((N : ℝ) / 2 : ℝ) : ℂ) = c_exp * ((-(N : ℝ) / 2 : ℝ) : ℂ) +
              (-((k : ℤ)) : ℤ) * (2 * Real.pi * Complex.I) by
              dsimp [c_exp]; push_cast; field_simp [hNneC]; ring,
            Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one],
      sub_self, zero_div, mul_zero]
  have hsum_cells : ∫ r in (-(N : ℝ) / 2)..((N : ℝ) / 2), (partialImageKernel a N M r : ℂ) *
        Complex.exp (-2 * Real.pi * Complex.I * (k : ℝ) * r / (N : ℝ)) = -∫ t in (-L)..L, f t := by
    unfold partialImageKernel
    simp only [Complex.ofReal_neg, Complex.ofReal_sum, Complex.ofReal_sub, neg_mul,
      Finset.sum_mul, sub_mul]
    rw [intervalIntegral.integral_neg, intervalIntegral_finset_sum]
    swap; · intro ℓ _; exact (by fun_prop : Continuous _).intervalIntegrable _ _
    congr 1
    rw [Finset.sum_congr rfl (g := fun ℓ : ℤ ↦
        ∫ t in (-(N : ℝ) / 2 + (ℓ : ℝ) * (N : ℝ))..((N : ℝ) / 2 + (ℓ : ℝ) * (N : ℝ)), f t)
      fun ℓ _ ↦ by
        have hz : ∫ r in (-(N : ℝ) / 2)..((N : ℝ) / 2), ((|(ℓ : ℝ) * (N : ℝ)| ^ a : ℝ) : ℂ) *
            Complex.exp (-(2 * Real.pi * Complex.I * (k : ℝ) * r) / (N : ℝ)) = 0 := by
          simpa only [neg_mul] using hzero_const ((|(ℓ : ℝ) * (N : ℝ)| ^ a : ℝ) : ℂ)
        rw [intervalIntegral.integral_sub ((by fun_prop : Continuous _).intervalIntegrable _ _)
            ((by fun_prop : Continuous _).intervalIntegrable _ _), hz, sub_zero,
          ← intervalIntegral.integral_comp_add_right f ((ℓ : ℝ) * (N : ℝ))]
        refine intervalIntegral.integral_congr fun r _ ↦ ?_
        dsimp [f]; congr 1
        rw [← mul_one (Complex.exp (-((ω * (r + (ℓ : ℝ) * (N : ℝ)) : ℝ) : ℂ) * Complex.I)),
          ← Complex.exp_int_mul_two_pi_mul_I ((k : ℤ) * ℓ), ← Complex.exp_add]
        congr 1; dsimp [ω]; push_cast; field_simp [hNneC]; ring]
    dsimp [L]
    induction M with
    | zero =>
      simp only [Nat.cast_zero, neg_zero, Finset.Icc_self, Finset.sum_singleton,
        Int.cast_zero, zero_mul, add_zero, zero_add]
      congr 1 <;> ring
    | succ M ih =>
      rw [Icc_int_succ, Finset.sum_insert (by simp; omega), Finset.sum_insert (by simp), ih]
      simp only [Int.cast_neg, Int.cast_natCast]
      set A := -((((M + 1 : ℕ) : ℝ) + 1 / 2) * (N : ℝ)); set B := -(((M : ℝ) + 1 / 2) * (N : ℝ))
      set C := ((M : ℝ) + 1 / 2) * (N : ℝ); set D := (((M + 1 : ℕ) : ℝ) + 1 / 2) * (N : ℝ)
      rw [show -(N : ℝ) / 2 + -((M + 1 : ℕ) : ℝ) * (N : ℝ) = A by dsimp [A]; push_cast; ring,
        show (N : ℝ) / 2 + -((M + 1 : ℕ) : ℝ) * (N : ℝ) = B by dsimp [B]; push_cast; ring,
        show -(N : ℝ) / 2 + ((M + 1 : ℕ) : ℝ) * (N : ℝ) = C by dsimp [C]; push_cast; ring,
        show (N : ℝ) / 2 + ((M + 1 : ℕ) : ℝ) * (N : ℝ) = D by dsimp [D]; push_cast; ring,
        show (∫ t in A..B, f t) + ((∫ t in C..D, f t) + ∫ t in B..C, f t) =
          (∫ t in A..B, f t) + (∫ t in B..C, f t) + (∫ t in C..D, f t) by ring,
        intervalIntegral.integral_add_adjacent_intervals (hf_int A B) (hf_int B C),
        intervalIntegral.integral_add_adjacent_intervals (hf_int A C) (hf_int C D)]
  have hsymm : ∫ t in (-L)..L, f t =
      ((2 * ∫ t in (0 : ℝ)..L, t ^ a * Real.cos (ω * t) : ℝ) : ℂ) := by
    have hneg : ∫ t in (-L)..0, f t = ∫ t in (0 : ℝ)..L, f (-t) := by
      have h := (intervalIntegral.integral_comp_neg f (a := 0) (b := L)).symm; rwa [neg_zero] at h
    rw [(intervalIntegral.integral_add_adjacent_intervals (hf_int (-L) 0) (hf_int 0 L)).symm, hneg,
      ← intervalIntegral.integral_add
        ((by fun_prop : Continuous fun t : ℝ ↦ f (-t)).intervalIntegrable 0 L) (hf_int 0 L),
      intervalIntegral.integral_congr fun t ht ↦
        show f (-t) + f t = ((2 * (t ^ a * Real.cos (ω * t)) : ℝ) : ℂ) by
          rw [uIcc_of_le (by positivity : (0 : ℝ) ≤ L)] at ht; dsimp [f]
          simp only [abs_neg, abs_of_nonneg ht.1, Complex.ofReal_mul, Complex.ofReal_neg,
            Complex.ofReal_cos, Complex.cos]; norm_num; ring]
    simp_rw [Complex.ofReal_mul (2 : ℝ), Complex.ofReal_ofNat]
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_ofReal]
  rw [hsum_cells, hsymm, integral_rpow_mul_cos_ibp ha0 hω (by positivity) (by
    rw [show ω * L = ((k * (2 * M + 1) : ℕ) : ℝ) * Real.pi by
      dsimp [ω, L]; push_cast; field_simp [hNpos.ne'], Real.sin_nat_mul_pi])]; push_cast; ring

private lemma imageKernel_fourierCoeff_pos {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1) {N : ℕ} (hN : 1 ≤ N)
    [Fact (0 < (N : ℝ))] {k : ℕ} (hk : 1 ≤ k) :
    fourierCoeff (T := (N : ℝ))
      (fun x : AddCircle (N : ℝ) ↦ ((imageKernel_periodic ha0 ha1 hN).lift x : ℂ)) (k : ℤ) =
      ((rieszConst a * (N : ℝ) ^ a / ((k : ℝ) ^ (1 + a)) : ℝ) : ℂ) := by
  have hNpos : (0 : ℝ) < (N : ℝ) := by positivity
  set e : ℝ → ℂ := fun r ↦ Complex.exp (-2 * Real.pi * Complex.I * (k : ℝ) * r / (N : ℝ))
  have he_norm : ∀ r : ℝ, ‖e r‖ = 1 := fun r ↦ by
    dsimp [e]; rw [Complex.norm_exp, ← Real.exp_zero]; congr 1; simp [Complex.mul_re]
  rw [fourierCoeff_eq_intervalIntegral (T := (N : ℝ))
      (fun x : AddCircle (N : ℝ) ↦ ((imageKernel_periodic ha0 ha1 hN).lift x : ℂ)) (k : ℤ)
      (-(N : ℝ) / 2), show -(N : ℝ) / 2 + (N : ℝ) = (N : ℝ) / 2 by ring,
    intervalIntegral.integral_congr (g := fun r ↦ (imageKernel a N r : ℂ) * e r) fun r _ ↦ by
      rw [fourier_coe_apply, smul_eq_mul, mul_comm]; dsimp [e]; congr 2; push_cast; ring,
    Complex.real_smul]
  have hunif_c : TendstoUniformlyOn (fun M r ↦ (partialImageKernel a N M r : ℂ) * e r)
      (fun r ↦ (imageKernel a N r : ℂ) * e r) atTop (Icc (-(N : ℝ) / 2) ((N : ℝ) / 2)) := by
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    filter_upwards [Metric.tendstoUniformlyOn_iff.mp
      (tendstoUniformlyOn_partialImageKernel ha0 ha1 hN ((N : ℝ) / 2)) ε hε] with M hM r hr
    rw [dist_eq_norm, ← sub_mul, norm_mul, he_norm, mul_one, ← Complex.ofReal_sub,
      Complex.norm_real, ← dist_eq_norm]
    exact hM r ⟨by linarith [hr.1], hr.2⟩
  have htend_int : Tendsto (fun M : ℕ ↦ ((1 / (N : ℝ) : ℝ) : ℂ) *
        ∫ r in (-(N : ℝ) / 2)..((N : ℝ) / 2), (partialImageKernel a N M r : ℂ) * e r)
      atTop (𝓝 (((1 / (N : ℝ) : ℝ) : ℂ) * ∫ r in (-(N : ℝ) / 2)..((N : ℝ) / 2),
        (imageKernel a N r : ℂ) * e r)) := by
    simp_rw [intervalIntegral.integral_of_le (by linarith : -(N : ℝ) / 2 ≤ (N : ℝ) / 2)]
    refine tendsto_const_nhds.mul (tendsto_integral_filter_of_dominated_convergence
      (fun r : ℝ ↦ ‖imageKernel a N r‖ + 1)
      (Eventually.of_forall fun M ↦ ((Complex.continuous_ofReal.comp
        (by unfold partialImageKernel; fun_prop : Continuous (partialImageKernel a N M))).mul
        (by dsimp [e]; fun_prop)).aestronglyMeasurable) ?_
      ((continuous_imageKernel ha0 ha1 hN).norm.add continuous_const).integrableOn_Ioc ?_)
    · filter_upwards [Metric.tendstoUniformlyOn_iff.mp hunif_c 1 zero_lt_one] with M hM
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
      have hd := hM r ⟨hr.1.le, hr.2⟩; rw [dist_eq_norm] at hd
      have hlim_n : ‖(imageKernel a N r : ℂ) * e r‖ = ‖imageKernel a N r‖ := by
        rw [norm_mul, he_norm, mul_one, Complex.norm_real]
      have hrev := (norm_sub_norm_le ((partialImageKernel a N M r : ℂ) * e r)
        ((imageKernel a N r : ℂ) * e r)).trans_eq (norm_sub_rev _ _); linarith
    · filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
      exact hunif_c.tendsto_at ⟨hr.1.le, hr.2⟩
  set ω := 2 * Real.pi * (k : ℝ) / (N : ℝ); have hω : 0 < ω := by positivity
  set L : ℕ → ℝ := fun M ↦ ((M : ℝ) + 1 / 2) * (N : ℝ); set C := 2 * a / ((N : ℝ) * ω)
  have htend_rhs : Tendsto (fun M : ℕ ↦ ((C *
        ∫ t in (0 : ℝ)..(L M), t ^ (a - 1) * Real.sin (ω * t) : ℝ) : ℂ))
      atTop (𝓝 ((rieszConst a * (N : ℝ) ^ a / ((k : ℝ) ^ (1 + a)) : ℝ) : ℂ)) := by
    refine Complex.continuous_ofReal.continuousAt.tendsto.comp ?_
    simp_rw [show ∀ M : ℕ, ∫ t in (0 : ℝ)..(L M), t ^ (a - 1) * Real.sin (ω * t) =
        ω ^ (-a) * ∫ u in (0 : ℝ)..(ω * L M), u ^ (a - 1) * Real.sin u from fun M ↦ by
      have h := intervalIntegral.integral_comp_mul_left (fun u : ℝ ↦ u ^ (a - 1) * Real.sin u)
        hω.ne' (a := 0) (b := L M)
      have hmul : ∫ x in (0 : ℝ)..(L M), (ω * x) ^ (a - 1) * Real.sin (ω * x) =
          ω ^ (a - 1) * ∫ x in (0 : ℝ)..(L M), x ^ (a - 1) * Real.sin (ω * x) := by
        rw [← intervalIntegral.integral_const_mul]
        refine intervalIntegral.integral_congr fun x hx ↦ ?_
        rw [uIcc_of_le (by dsimp [L]; positivity)] at hx; rw [Real.mul_rpow hω.le hx.1]; ring
      rw [mul_zero, smul_eq_mul, hmul] at h; have h' := congrArg (ω ^ (-(a - 1)) * ·) h
      rw [← mul_assoc, ← Real.rpow_add hω, show -(a - 1) + (a - 1) = 0 by ring, Real.rpow_zero,
        one_mul, ← mul_assoc, ← Real.rpow_neg_one ω, ← Real.rpow_add hω,
        show -(a - 1) + (-1 : ℝ) = -a by ring] at h'; exact h']
    have hgam := (tendsto_integral_rpow_sub_one_mul_sin ha0 ha1).comp
      (Filter.Tendsto.const_mul_atTop hω ((tendsto_atTop_add_const_right atTop (1 / 2 : ℝ)
        tendsto_natCast_atTop_atTop).atTop_mul_const hNpos))
    have hval : C * (ω ^ (-a) * (Real.Gamma a * Real.sin (Real.pi * a / 2))) =
        rieszConst a * (N : ℝ) ^ a / ((k : ℝ) ^ (1 + a)) := by
      have hω_comb : ω⁻¹ * ω ^ (-a) =
          ((2 * Real.pi) ^ (1 + a) * (k : ℝ) ^ (1 + a) / (N : ℝ) ^ (1 + a))⁻¹ := by
        rw [← Real.rpow_neg_one, ← Real.rpow_add hω, show -1 + -a = -(1 + a) by ring,
          Real.rpow_neg hω.le, show ω = 2 * Real.pi * (k : ℝ) / (N : ℝ) from rfl,
          Real.div_rpow (by positivity) hNpos.le, Real.mul_rpow (by positivity) (by positivity)]
      dsimp [C]; unfold rieszConst
      rw [add_comm 1 a, Real.Gamma_add_one ha0.ne', add_comm a 1, div_eq_mul_inv (2 * a), mul_inv,
        show 2 * a * ((N : ℝ)⁻¹ * ω⁻¹) * (ω ^ (-a) * (Real.Gamma a * Real.sin (Real.pi * a / 2))) =
          2 * (a * Real.Gamma a) * Real.sin (Real.pi * a / 2) * (N : ℝ)⁻¹ * (ω⁻¹ * ω ^ (-a))
          by ring, hω_comb, inv_div, Real.rpow_add hNpos, Real.rpow_one]; field_simp [hNpos.ne']
    rw [← hval]; dsimp [L]; simpa [mul_assoc] using (hgam.const_mul (ω ^ (-a))).const_mul C
  rw [show (fun M : ℕ ↦ ((1 / (N : ℝ) : ℝ) : ℂ) * ∫ r in (-(N : ℝ) / 2)..((N : ℝ) / 2),
        (partialImageKernel a N M r : ℂ) * e r) =
      fun M : ℕ ↦ ((C * ∫ t in (0 : ℝ)..(L M), t ^ (a - 1) * Real.sin (ω * t) : ℝ) : ℂ) from
    funext fun M ↦ by simpa [e, ω, L, C, Complex.ofReal_mul] using
      partialImageKernel_fourier_integral ha0 hN M hk] at htend_int
  simpa using tendsto_nhds_unique htend_int htend_rhs

private lemma imageKernel_eq_periodicKernel_sub_zero_aux {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1)
    {N : ℕ} (hN : 1 ≤ N) [Fact (0 < (N : ℝ))] (r : ℝ) :
    imageKernel a N r = periodicKernel a N r - periodicKernel a N 0 := by
  let gFun : ℝ → ℝ := fun x ↦ periodicKernel a N x - periodicKernel a N 0
  have gPer : Function.Periodic gFun (N : ℝ) := fun x ↦ by
    simpa [gFun] using congrArg (· - periodicKernel a N 0) (periodicKernel_add_natCast a N x 1)
  let fK : C(AddCircle (N : ℝ), ℂ) := ⟨fun x ↦ ((imageKernel_periodic ha0 ha1 hN).lift x : ℂ),
    Complex.continuous_ofReal.comp
      (continuous_coinduced_dom.mpr (continuous_imageKernel ha0 ha1 hN))⟩
  let fG : C(AddCircle (N : ℝ), ℂ) := ⟨fun x ↦ (gPer.lift x : ℂ), Complex.continuous_ofReal.comp
    (continuous_coinduced_dom.mpr ((continuous_periodicKernel ha0 N).sub continuous_const))⟩
  let fC : C(AddCircle (N : ℝ), ℂ) :=
    ContinuousMap.const _ (fourierCoeff (⇑fK) 0 - fourierCoeff (⇑fG) 0)
  set A := rieszConst a * (N : ℝ) ^ a
  have hcoeff_eq : ∀ n : ℤ, fourierCoeff (⇑(fK - fG - fC)) n = 0 := by
    have hcoeff_G : ∀ n : ℤ, n ≠ 0 →
        fourierCoeff (⇑fG) n = ((A / ((|n| : ℝ) ^ (1 + a)) : ℝ) : ℂ) := by
      intro n hn
      let c : ℤ → ℂ := fun m ↦ if m = 0 then (-periodicKernel a N 0 : ℂ) else
        ((A / ((|m| : ℝ) ^ (1 + a)) : ℝ) : ℂ)
      have hc_norm : Summable fun m : ℤ ↦ ‖c m‖ := by
        refine (Summable.mul_left (|A|)
          (summable_int_inv_rpow (by linarith : 1 < 1 + a))).congr_cofinite
          (Filter.eventually_cofinite.mpr ((Set.finite_singleton (0 : ℤ)).subset fun m hm ↦ ?_))
        simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff] at hm ⊢
        by_contra hm0; apply hm
        have hA : 0 < A := mul_pos (rieszConst_pos ha0 ha1) (by positivity)
        simp only [c, hm0, ↓reduceIte, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hA,
          div_eq_mul_inv,
          abs_of_nonneg (mul_nonneg hA.le (inv_nonneg.mpr (Real.rpow_nonneg (abs_nonneg _) _)))]
      rw [show (⇑fG : AddCircle (N : ℝ) → ℂ) = fun x ↦ ∑' m : ℤ, fourier m x • c m from by
        ext x; induction x using QuotientAddGroup.induction_on with
        | H y =>
          change ((periodicKernel a N y - periodicKernel a N 0 : ℝ) : ℂ) = _
          rw [Complex.ofReal_sub, periodicKernel_eq_tsum_int ha0 N y]
          set yC : AddCircle (N : ℝ) := (y : AddCircle (N : ℝ))
          rw [(Summable.of_norm (by simpa [norm_smul, fourier_coe_apply, Complex.norm_exp] using
              hc_norm) : Summable fun m : ℤ ↦ fourier m yC • c m).tsum_eq_add_tsum_ite (0 : ℤ),
            ← tsum_subtype_ne_zero (fun m : ℤ ↦ if m = 0 then 0 else fourier m yC • c m) (by simp)]
          dsimp only [c]; rw [fourier_zero, one_smul, sub_eq_add_neg, add_comm]
          congr 1; simp_rw [show ∀ m : {m : ℤ // m ≠ 0},
            (if m.1 = 0 then (0 : ℂ) else fourier m.1 yC •
              (if m.1 = 0 then (-periodicKernel a N 0 : ℂ)
               else ((A / ((|m.1| : ℝ) ^ (1 + a)) : ℝ) : ℂ))) =
            (A : ℂ) * (Complex.exp (2 * Real.pi * Complex.I * m.1 * y / (N : ℝ)) /
              ((|m.1| : ℝ) ^ (1 + a) : ℝ)) from fun m ↦ by
            rw [ite_eq_right_iff.mpr fun h ↦ absurd h m.2,
              ite_eq_right_iff.mpr fun h ↦ absurd h m.2]
            simp only [yC, fourier_coe_apply, smul_eq_mul, Complex.ofReal_div]; ring, tsum_mul_left]
          dsimp [A]; push_cast; ring,
        fourierCoeff_tsum_fourier_smul hc_norm]; simp [c, hn]
    have hcoeff_K : ∀ n : ℤ, n ≠ 0 →
        fourierCoeff (⇑fK) n = ((A / ((|n| : ℝ) ^ (1 + a)) : ℝ) : ℂ) := by
      intro n hn; set k := n.natAbs - 1; rcases le_or_gt 0 n with hn0 | hn0
      · rw [show n = ((k + 1 : ℕ) : ℤ) by omega]
        exact (imageKernel_fourierCoeff_pos ha0 ha1 hN (by omega : 1 ≤ k + 1)).trans
          (by simp [A, abs_of_pos (by positivity : (0 : ℝ) < (k : ℝ) + 1)])
      · have hneg_coeff := TauCeti.fourierCoeff_comp_neg (⇑fK) ((k + 1 : ℕ) : ℤ)
        have hfK_even : (fun x : AddCircle (N : ℝ) ↦ (⇑fK) (-x)) = ⇑fK := by
          ext x; induction x using QuotientAddGroup.induction_on with
          | H y =>
            change (imageKernel a N (-y) : ℂ) = (imageKernel a N y : ℂ)
            rw [imageKernel_neg]
        rw [hfK_even] at hneg_coeff
        rw [show n = -((k + 1 : ℕ) : ℤ) by omega, ← hneg_coeff]
        exact (imageKernel_fourierCoeff_pos ha0 ha1 hN (by omega : 1 ≤ k + 1)).trans (by simp [A,
          show |-1 + -(k : ℝ)| = (k : ℝ) + 1 by rw [abs_of_nonpos (by linarith)]; ring])
    have hsub_fc : ∀ (F G : C(AddCircle (N : ℝ), ℂ)) (n : ℤ),
        fourierCoeff (⇑(F - G)) n = fourierCoeff (⇑F) n - fourierCoeff (⇑G) n := fun F G n ↦ by
      rw [sub_eq_add_neg, ContinuousMap.coe_add,
        congrFun (fourierCoeff.add
          (F.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
          ((-G).continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)))
          n,
        Pi.add_apply, show (⇑(-G) : AddCircle (N : ℝ) → ℂ) = (-1 : ℂ) • ⇑G by ext; simp,
        fourierCoeff.const_smul, neg_one_smul, sub_eq_add_neg]
    intro n
    rw [hsub_fc, hsub_fc,
      show fourierCoeff (⇑fC) n =
        fourierCoeff (fun _ : AddCircle (N : ℝ) ↦ fourierCoeff (⇑fK) 0 - fourierCoeff (⇑fG) 0) n
        from rfl, congrFun (fourierCoeff_const (T := (N : ℝ)) _) n]
    rcases eq_or_ne n 0 with rfl | hn
    · simp
    · simp [hn, Pi.single_eq_of_ne, hcoeff_K, hcoeff_G]
  have hzero_map := ContinuousMap.eq_zero_of_forall_fourierCoeff_eq_zero _ hcoeff_eq
  have heval0 := congrArg Complex.re (DFunLike.congr_fun hzero_map (0 : AddCircle (N : ℝ)))
  rw [← (@QuotientAddGroup.mk_zero ℝ _ (AddSubgroup.zmultiples (N : ℝ)))] at heval0
  simp only [ContinuousMap.coe_sub, Pi.sub_apply, ContinuousMap.coe_zero, Pi.zero_apply, fK, fG,
    fC, ContinuousMap.coe_mk, ContinuousMap.const_apply, Function.Periodic.lift_coe, gFun,
    imageKernel_zero ha0 N, sub_self, Complex.ofReal_zero, zero_sub, Complex.zero_re,
    Complex.neg_re, neg_eq_zero] at heval0
  simpa only [ContinuousMap.coe_sub, Pi.sub_apply, ContinuousMap.coe_zero, Pi.zero_apply, fK, fG,
    fC, ContinuousMap.coe_mk, ContinuousMap.const_apply, Function.Periodic.lift_coe, gFun,
    Complex.sub_re, Complex.ofReal_re, Complex.zero_re, heval0, sub_zero, sub_eq_zero] using
    congrArg Complex.re (DFunLike.congr_fun hzero_map (r : AddCircle (N : ℝ)))

/-- Identification of the image-series kernel `imageKernel a N r` with
`periodicKernel a N r - periodicKernel a N 0` for $a \in (0, 1)$ and $N \ge 1$. -/
theorem imageKernel_eq_periodicKernel_sub_zero {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1)
    {N : ℕ} (hN : 1 ≤ N) (r : ℝ) :
    imageKernel a N r = periodicKernel a N r - periodicKernel a N 0 :=
  @imageKernel_eq_periodicKernel_sub_zero_aux a ha0 ha1 N hN ⟨by positivity⟩ r

/-- Image-series representation of $g_N(r) - g_N(0)$ for $a \in (0, 1)$ and $N \ge 1$. -/
theorem periodicKernel_sub_zero_eq_imageSeries {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1)
    {N : ℕ} (hN : 1 ≤ N) (r : ℝ) :
    periodicKernel a N r - periodicKernel a N 0 = -|r| ^ a - ∑' m : ℕ,
        (|r + ((m + 1 : ℕ) : ℝ) * (N : ℝ)| ^ a +
         |r - ((m + 1 : ℕ) : ℝ) * (N : ℝ)| ^ a -
         2 * (((m + 1 : ℕ) : ℝ) * (N : ℝ)) ^ a) :=
  (imageKernel_eq_periodicKernel_sub_zero ha0 ha1 hN r).symm

end Papers.arxiv_2609_28503
