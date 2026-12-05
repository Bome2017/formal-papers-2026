module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Buxin Su, Weijie Su, Chendi Wang, "A
   Sieve-Accelerated Quadrature Method for Exact Privacy Accounting in the 2020 U.S. Decennial
   Census", arXiv:2606.29835 (v1), https://arxiv.org/abs/2606.29835v1. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.Quadrature.PeriodicAnalyticTrapezoid
public import Papers.arxiv_2606_29835.LatticeSieve

import PaperLib.Probability.Distributions.DiscreteGaussianSubgaussian
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex
import Mathlib.Basic.Real.Basic
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import TauCeti.Probability.Moments.SubGaussian

/-!
# Analytic Trapezoidal Quadrature, Characteristic-Function Sieve, and Complete Method

Formalizes Steps 3–4 of Section 4 (`arxiv_sections/04_numerical.tex`), Appendices A.1 and C.2–C.3
(`arxiv_sections/08_appendix.tex`), and negative-threshold symmetry (`eqn:conv`) of Su, Su, and
Wang (`arXiv:2606.29835v1`): `lemma_trapezoidal_error`, `lemma_trapezoidal_error_optimal`, `dOpt`,
`practicalNLowerBound`, `one_le_of_le_practicalNLowerBound`, `norm_F_complex_le_on_strip`,
`prop_choice_N`, `lemma_char_property`, `sieveRadiusPow`, `sieveRadius`, `charFilterCandidateSet`,
`charFilterCandidateSetGrouped`, `prop_C`, `prop_C_grouped`, `F_real_eq_grouped`, `weightTrig_eq`,
`F_real_eq_trig`, `F_real_eq_zero_of_ge`, `thm_method`, `thm_method_grouped`, and
`prob_weightedSum_gt_symm`.

Source: `arxiv_sections/04_numerical.tex`, `arxiv_sections/03_foundation.tex` (`eqn:conv`),
`arxiv_sections/08_appendix.tex` (App. A.1, C.2–C.3).
Source discrepancies: See `README.md#formalization-notes` Items 1–2 (repaired lower summation index
$\lfloor t_0 L \rfloor + 1$, explicit threshold lower bound $-(U : \mathbb{R}) \le t_0 L$ in
`prop_choice_N`, `prop_C`, and `thm_method` with $t_0 L < -U$ handled via
`prob_weightedSum_gt_symm`, and $t_0 L < U$ vs $U \le t_0 L$ split for the trigonometric weight
formula).
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2606_29835

open Filter MeasureTheory ProbabilityTheory Real Set TauCeti.Probability
open scoped BigOperators Topology

/-! ### Periodic analytic trapezoidal error bridge (`lemma:trapezoidal_error`) -/

/-- **Periodic analytic trapezoidal error bound (`lemma:trapezoidal_error`, upper bound)**: for a
$2\pi$-periodic function analytic and bounded by $M \ge 0$ on `Quadrature.openStrip a` ($a > 0$),
the $N$-point trapezoidal error ($N \ge 1$) on $[0, 2\pi]$ and $[-\pi, \pi]$ is at most
$4\pi M / (\exp(a N) - 1)$. Optimality of the constant $4\pi$ is established in
`lemma_trapezoidal_error_optimal`. -/
theorem lemma_trapezoidal_error {a M : ℝ} {N : ℕ} {F : ℂ → ℂ}
    (ha : 0 < a) (hM : 0 ≤ M) (hN : 1 ≤ N)
    (hper : Function.Periodic F (2 * Real.pi : ℂ))
    (hdiff : DifferentiableOn ℂ F (Quadrature.openStrip a))
    (hbound : ∀ z ∈ Quadrature.openStrip a, ‖F z‖ ≤ M) :
    |Quadrature.periodicTrapezoidalSumReal (fun x ↦ (F x).re) N -
        ∫ x in (0 : ℝ)..2 * Real.pi, (F x).re| ≤ 4 * Real.pi * M / (Real.exp (a * N) - 1) ∧
      |Quadrature.periodicTrapezoidalSumReal (fun x ↦ (F x).re) N -
        ∫ x in (-Real.pi)..Real.pi, (F x).re| ≤ 4 * Real.pi * M / (Real.exp (a * N) - 1) :=
  ⟨Quadrature.abs_periodicTrapezoidalSum_sub_integral_re_le ha hM hN hper hdiff hbound,
    Quadrature.abs_periodicTrapezoidalSum_sub_integral_re_neg_pi_pi_le
      ha hM hN hper hdiff hbound⟩

/-- **Optimality of the constant $4\pi$ in `lemma:trapezoidal_error`**: no smaller constant
$C < 4\pi$ satisfies the periodic analytic trapezoidal error bound across all $a > 0$, $M \ge 0$,
$N \ge 1$, and $2\pi$-periodic functions analytic and bounded by $M$ on `Quadrature.openStrip a`. -/
theorem lemma_trapezoidal_error_optimal {C : ℝ} (hC : C < 4 * Real.pi) :
    ∃ (F : ℂ → ℂ) (a M : ℝ) (N : ℕ),
      0 < a ∧ 0 ≤ M ∧ 1 ≤ N ∧
        Function.Periodic F (2 * Real.pi : ℂ) ∧
        DifferentiableOn ℂ F (Quadrature.openStrip a) ∧
        (∀ z ∈ Quadrature.openStrip a, ‖F z‖ ≤ M) ∧
        C * M / (Real.exp (a * N) - 1) <
          |Quadrature.periodicTrapezoidalSumReal (fun x ↦ (F x).re) N -
            ∫ x in (0 : ℝ)..2 * Real.pi, (F x).re| ∧
        C * M / (Real.exp (a * N) - 1) <
          |Quadrature.periodicTrapezoidalSumReal (fun x ↦ (F x).re) N -
            ∫ x in (-Real.pi)..Real.pi, (F x).re| := by
  obtain ⟨F, a, M, N, ha, hM, hN, hper, hdiff, hbound, _, h0, hpi⟩ :=
    Quadrature.periodicTrapezoidalSum_constant_optimal hC
  exact ⟨F, a, M, N, ha, hM, hN, hper, hdiff, hbound, h0, hpi⟩

/-! ### Practical quadrature node count `N` (`prop:choice_N`, `eqn:choice_N`) -/

/-- Optimal strip parameter $d = \sqrt{-(\sum_i a_i^2 \sigma_i^2) / (2 \log(\Delta / 8))}$
(`eqn:choice_N`). -/
def dOpt {m : ℕ} (a σ : Fin m → ℝ) (Δ : ℝ) : ℝ :=
  Real.sqrt (-(∑ i, a i ^ 2 * σ i ^ 2) / (2 * Real.log (Δ / 8)))

/-- Definitional formula for `dOpt`. -/
lemma dOpt_def {m : ℕ} (a σ : Fin m → ℝ) (Δ : ℝ) :
    dOpt a σ Δ = Real.sqrt (-(∑ i, a i ^ 2 * σ i ^ 2) / (2 * Real.log (Δ / 8))) := rfl

/-- Nonnegativity of `dOpt`. -/
theorem dOpt_nonneg {m : ℕ} (a σ : Fin m → ℝ) (Δ : ℝ) : 0 ≤ dOpt a σ Δ := Real.sqrt_nonneg _

/-- Strict positivity of `dOpt` when $0 < \Delta < 8$ and $0 < \sum_i a_i^2 \sigma_i^2$. -/
theorem dOpt_pos {m : ℕ} {a σ : Fin m → ℝ} {Δ : ℝ} (hΔ0 : 0 < Δ) (hΔ8 : Δ < 8)
    (hV : 0 < ∑ i, a i ^ 2 * σ i ^ 2) : 0 < dOpt a σ Δ := by
  rw [dOpt_def, Real.sqrt_pos]
  exact div_pos_of_neg_of_neg (neg_lt_zero.mpr hV)
    (mul_neg_of_pos_of_neg two_pos (Real.log_neg (by positivity) (by linarith)))

/-- Squared value of `dOpt` when $0 < \Delta < 8$. -/
theorem sq_dOpt {m : ℕ} (a σ : Fin m → ℝ) {Δ : ℝ} (hΔ0 : 0 < Δ) (hΔ8 : Δ < 8) :
    dOpt a σ Δ ^ 2 = -(∑ i, a i ^ 2 * σ i ^ 2) / (2 * Real.log (Δ / 8)) := by
  rw [dOpt_def, Real.sq_sqrt (div_nonneg_of_nonpos (neg_nonpos.mpr
    (Finset.sum_nonneg fun _ _ ↦ mul_nonneg (sq_nonneg _) (sq_nonneg _)))
    (mul_nonpos_of_nonneg_of_nonpos two_pos.le (Real.log_neg (by positivity) (by linarith)).le))]

/-- Practical lower bound $2(U + 1) + d L \log(2 d L)$ on the node count $N$ (`eqn:choice_N`). -/
def practicalNLowerBound {m : ℕ} (a σ : Fin m → ℝ) (L Δ : ℝ) (U : ℕ) : ℝ :=
  2 * ((U : ℝ) + 1) + dOpt a σ Δ * L * Real.log (2 * dOpt a σ Δ * L)

/-- Definitional formula for `practicalNLowerBound`. -/
lemma practicalNLowerBound_def {m : ℕ} (a σ : Fin m → ℝ) (L Δ : ℝ) (U : ℕ) :
    practicalNLowerBound a σ L Δ U =
      2 * ((U : ℝ) + 1) + dOpt a σ Δ * L * Real.log (2 * dOpt a σ Δ * L) := rfl

/-- Any $N \ge \mathrm{practicalNLowerBound}(a, \sigma, L, \Delta, U)$ satisfies $1 \le N$
for $0 < L$, $0 < \Delta < 8$, and $0 < \sum_i a_i^2 \sigma_i^2$. -/
theorem one_le_of_le_practicalNLowerBound {m : ℕ} {a σ : Fin m → ℝ} {L Δ : ℝ}
    (hL : 0 < L) (hΔ0 : 0 < Δ) (hΔ8 : Δ < 8) (hV : 0 < ∑ i, a i ^ 2 * σ i ^ 2)
    {U N : ℕ} (hN : practicalNLowerBound a σ L Δ U ≤ (N : ℝ)) : 1 ≤ N := by
  have hd : 0 < dOpt a σ Δ := dOpt_pos hΔ0 hΔ8 hV
  let y : ℝ := 2 * dOpt a σ Δ * L; have hy : 0 < y := by positivity
  have hexp := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (-Real.log y - 1)) hy.le
  rw [sub_eq_add_neg, Real.exp_add, Real.exp_neg, Real.exp_neg, Real.exp_log hy,
    show y * ((y⁻¹ : ℝ) * (Real.exp 1)⁻¹) = 1 / Real.exp 1 by field_simp [hy.ne']] at hexp
  have hinv_e : 1 / Real.exp 1 < 1 / 2 :=
    one_div_lt_one_div_of_lt two_pos (Real.exp_one_gt_d9.trans' (by norm_num))
  rw [practicalNLowerBound_def] at hN
  have hy_log : dOpt a σ Δ * L * Real.log (2 * dOpt a σ Δ * L) = (1 / 2 : ℝ) * (y * Real.log y) :=
    by dsimp [y]; ring
  exact (by exact_mod_cast (by linarith [(Nat.cast_nonneg U : (0 : ℝ) ≤ U),
    show y * (-Real.log y - 1 + 1) = -(y * Real.log y) by ring] : (1 : ℝ) < N) : 1 < N).le

private lemma norm_discreteGaussianCharFun_le {s : ℝ} (hs : 0 < s) (u : ℂ) :
    ‖discreteGaussianCharFun s u‖ ≤ Real.exp (u.im ^ 2 * s ^ 2 / 2) := by
  let term : ℤ → ℂ := fun k ↦
    ((Real.exp (-(k : ℝ) ^ 2 / (2 * s ^ 2)) : ℝ) : ℂ) * Complex.exp (Complex.I * u * (k : ℂ))
  have hnorm_term (k : ℤ) : ‖term k‖ = Real.exp (s ^ 2 * u.im ^ 2 / 2) *
      Real.exp (-((k : ℝ) - (s ^ 2 * (-u.im))) ^ 2 / (2 * s ^ 2)) := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le, Complex.norm_exp,
      show (Complex.I * u * (k : ℂ)).re = -u.im * (k : ℝ) by
        simp [Complex.mul_re, Complex.I_re, Complex.I_im], ← Real.exp_add, ← Real.exp_add]
    congr 1; field_simp [hs.ne']; ring
  have hZpos : 0 < Real.gaussianLatticeSum 0 s := Real.gaussianLatticeSum_pos 0 hs.ne'
  simp only [discreteGaussianCharFun_def, hs, ↓reduceIte, norm_div, Complex.norm_real,
    Real.norm_of_nonneg hZpos.le]
  calc ‖∑' k : ℤ, term k‖ / Real.gaussianLatticeSum 0 s
      ≤ (∑' k : ℤ, ‖term k‖) / Real.gaussianLatticeSum 0 s :=
        div_le_div_of_nonneg_right (norm_tsum_le_tsum_norm (by simp_rw [hnorm_term]; exact
          (hasSum_gaussianLatticeSum (s ^ 2 * (-u.im)) hs.ne').summable.mul_left _)) hZpos.le
    _ = mgf (Int.cast : ℤ → ℝ) (discreteGaussianMeasure 0 s) (-u.im) := by
        simp_rw [hnorm_term, tsum_mul_left, ← Real.gaussianLatticeSum_def]
        rw [mgf_intCast_discreteGaussianMeasure 0 hs (-u.im), zero_mul, zero_add, zero_add,
          neg_sq]
    _ ≤ Real.exp ((-u.im) ^ 2 * s ^ 2 / 2) := prop_subgaussian_mgf hs.le (-u.im)
    _ = Real.exp (u.im ^ 2 * s ^ 2 / 2) := by rw [neg_sq]

private lemma sum_Icc_neg_to_natAbs_pow_le (r : ℝ) (U : ℕ) :
    ∑ t ∈ Finset.Icc (-(U : ℤ)) (U : ℤ), r ^ t.natAbs ≤
      2 * ∑ k ∈ Finset.range (U + 1), r ^ k := by
  induction U with
  | zero => simp
  | succ U ih =>
    rw [show Finset.Icc (-((U + 1 : ℕ) : ℤ)) ((U + 1 : ℕ) : ℤ) = insert ((U + 1 : ℕ) : ℤ)
        (insert (-((U + 1 : ℕ) : ℤ)) (Finset.Icc (-(U : ℤ)) (U : ℤ))) by
        ext t; simp only [Finset.mem_Icc, Finset.mem_insert]; omega,
      Finset.sum_insert (by simp only [Finset.mem_insert, Finset.mem_Icc]; omega),
      Finset.sum_insert (by simp only [Finset.mem_Icc]; omega), Int.natAbs_natCast,
      Int.natAbs_neg, Int.natAbs_natCast, Finset.sum_range_succ]; linarith

private lemma norm_F_complex_le_strip {m : ℕ} {a σ : Fin m → ℝ} (hσ : ∀ i, 0 < σ i)
    {t₀ L d : ℝ} (hL : 0 < L) (hd : 0 < d) {w : Fin m → ℕ}
    (hw : ∀ i, a i * L = (w i : ℝ)) {U : ℕ} (ht₀ : -(U : ℝ) ≤ t₀ * L)
    {z : ℂ} (hz : z ∈ Quadrature.openStrip (1 / (d * L))) :
    ‖F_complex w σ t₀ L U z‖ ≤ (d * L / Real.pi) *
      Real.exp (((U : ℝ) + 1) / (d * L) + (∑ i, a i ^ 2 * σ i ^ 2) / (2 * d ^ 2)) := by
  have him : |z.im| < 1 / (d * L) := Quadrature.mem_openStrip_iff.mp hz
  let r : ℝ := Real.exp (1 / (d * L))
  have hr_gt : 1 < r := Real.one_lt_exp_iff.mpr (by positivity)
  have hcos_norm : ‖∑ t ∈ Finset.Icc (⌊t₀ * L⌋ + 1) (U : ℤ), Complex.cos (z * (t : ℂ))‖ ≤
      2 * d * L * Real.exp (((U : ℝ) + 1) / (d * L)) := by
    have hlow : -(U : ℤ) ≤ ⌊t₀ * L⌋ + 1 := by
      linarith [Int.le_floor.mpr (show ((-(U : ℤ) : ℤ) : ℝ) ≤ t₀ * L by simpa using ht₀)]
    have hterm (t : ℤ) : ‖Complex.cos (z * (t : ℂ))‖ ≤ r ^ t.natAbs := by
      have him_t : |z.im * (t : ℝ)| ≤ (1 / (d * L)) * (t.natAbs : ℝ) := by
        rw [abs_mul, ← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
        exact mul_le_mul_of_nonneg_right him.le (Nat.cast_nonneg _)
      have hpow : Real.exp ((1 / (d * L)) * (t.natAbs : ℝ)) = r ^ t.natAbs := by
        dsimp only [r]; rw [← Real.exp_nat_mul]; congr 1; ring
      rw [Complex.cos, norm_div, Complex.norm_ofNat]
      refine (div_le_div_of_nonneg_right ((norm_add_le _ _).trans ?_) zero_le_two).trans_eq
        (add_self_div_two (r ^ t.natAbs))
      rw [Complex.norm_exp, Complex.norm_exp, ← hpow,
        show (z * (t : ℂ) * Complex.I).re = -z.im * (t : ℝ) by
          simp [Complex.mul_re, Complex.I_re, Complex.I_im],
        show (-(z * (t : ℂ)) * Complex.I).re = z.im * (t : ℝ) by
          simp [Complex.mul_re, Complex.I_re, Complex.I_im]]
      have him_neg : -z.im * (t : ℝ) ≤ (1 / (d * L)) * (t.natAbs : ℝ) := by
        simpa only [neg_mul] using (neg_le_abs (z.im * (t : ℝ))).trans him_t
      exact add_le_add (Real.exp_le_exp.mpr him_neg)
        (Real.exp_le_exp.mpr ((le_abs_self _).trans him_t))
    have hinv_le : 1 / (r - 1) ≤ d * L := by
      have hexp := Real.add_one_lt_exp (show (1 / (d * L) : ℝ) ≠ 0 by positivity)
      dsimp only [r]; rw [div_le_iff₀ (by linarith)]
      nlinarith [mul_le_mul_of_nonneg_right (by linarith :
        1 / (d * L) ≤ Real.exp (1 / (d * L)) - 1) (by positivity : 0 ≤ d * L),
        show (1 / (d * L)) * (d * L) = 1 by field_simp [hd.ne', hL.ne']]
    have hgeom_le : ∑ k ∈ Finset.range (U + 1), r ^ k ≤
        d * L * Real.exp (((U : ℝ) + 1) / (d * L)) := by
      rw [geom_sum_eq hr_gt.ne' (U + 1), show Real.exp (((U : ℝ) + 1) / (d * L)) = r ^ (U + 1) by
        dsimp only [r]; rw [← Real.exp_nat_mul]; congr 1; push_cast; ring]
      exact ((div_le_div_of_nonneg_right (sub_le_self _ zero_le_one) (by linarith)).trans_eq
        (one_div_mul_eq_div _ _).symm).trans (mul_le_mul_of_nonneg_right hinv_le (by positivity))
    exact ((norm_sum_le _ _).trans ((Finset.sum_le_sum fun t _ ↦ hterm t).trans
      (Finset.sum_le_sum_of_subset_of_nonneg (fun _ ht ↦ Finset.mem_Icc.mpr
        ⟨hlow.trans (Finset.mem_Icc.mp ht).1, (Finset.mem_Icc.mp ht).2⟩) fun _ _ _ ↦ by
        positivity))).trans ((sum_Icc_neg_to_natAbs_pow_le r U).trans (by linarith))
  have him_L : (z.im * L) ^ 2 ≤ 1 / d ^ 2 := by
    have habs : |z.im * L| ≤ 1 / d := by
      rw [abs_mul, abs_of_pos hL]
      exact (mul_le_mul_of_nonneg_right him.le hL.le).trans_eq (by field_simp [hd.ne', hL.ne'])
    simpa only [sq_abs, one_div_pow] using pow_le_pow_left₀ (abs_nonneg _) habs 2
  have hprod_norm : ‖∏ i : Fin m, discreteGaussianCharFun (σ i) ((w i : ℂ) * z)‖ ≤
      Real.exp ((∑ i, a i ^ 2 * σ i ^ 2) / (2 * d ^ 2)) := by
    rw [norm_prod]
    refine (Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) fun i _ ↦
      (norm_discreteGaussianCharFun_le (hσ i) _).trans_eq (by
        rw [show ((w i : ℂ) * z).im ^ 2 * σ i ^ 2 / 2 =
            (z.im * L) ^ 2 * (a i ^ 2 * σ i ^ 2) / 2 by
          simp only [Complex.mul_im, Complex.natCast_re, Complex.natCast_im, zero_mul, add_zero,
            ← hw i]; ring])).trans ((Real.exp_sum _ _).symm.trans_le (Real.exp_le_exp.mpr ?_))
    rw [← Finset.sum_div, ← Finset.mul_sum]
    exact (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right him_L
      (Finset.sum_nonneg fun _ _ ↦ mul_nonneg (sq_nonneg _) (sq_nonneg _)))
      zero_le_two).trans_eq (by ring)
  rw [F_complex_apply, norm_mul, norm_mul, norm_mul, norm_inv, norm_inv, Complex.norm_real,
    Real.norm_of_nonneg Real.pi_pos.le, Complex.norm_ofNat]
  refine (mul_le_mul (mul_le_mul_of_nonneg_left hcos_norm (by positivity)) hprod_norm
    (norm_nonneg _) (by positivity)).trans_eq ?_
  rw [Real.exp_add]; field_simp [Real.pi_ne_zero]

/-- **Strip uniform bound for `F_complex`**: on `Quadrature.openStrip (1 / (dOpt a σ Δ * L))`
under $-(U : \mathbb{R}) \le t_0 L$, $0 < \Delta < 8$, and $0 < \sum_i a_i^2 \sigma_i^2$,
$\|F_{\mathrm{complex}}(z)\| \le \frac{d L}{\pi} \exp\!\left(\frac{U + 1}{d L} +
\frac{\sum_i a_i^2 \sigma_i^2}{2 d^2}\right)$. -/
theorem norm_F_complex_le_on_strip {m : ℕ} {a σ : Fin m → ℝ} (hσ : ∀ i, 0 < σ i)
    {t₀ L Δ : ℝ} (hL : 0 < L) (hΔ0 : 0 < Δ) (hΔ8 : Δ < 8)
    (hV : 0 < ∑ i, a i ^ 2 * σ i ^ 2) {w : Fin m → ℕ} (hw : ∀ i, a i * L = (w i : ℝ))
    {U : ℕ} (ht₀ : -(U : ℝ) ≤ t₀ * L)
    {z : ℂ} (hz : z ∈ Quadrature.openStrip (1 / (dOpt a σ Δ * L))) :
    ‖F_complex w σ t₀ L U z‖ ≤ (dOpt a σ Δ * L / Real.pi) *
      Real.exp (((U : ℝ) + 1) / (dOpt a σ Δ * L) +
        (∑ i, a i ^ 2 * σ i ^ 2) / (2 * dOpt a σ Δ ^ 2)) :=
  norm_F_complex_le_strip hσ hL (dOpt_pos hΔ0 hΔ8 hV) hw ht₀ hz

/-- **Repaired practical node count `N` (`prop:choice_N`, `eqn:choice_N`)**: for $\sigma_i > 0$,
$L > 0$, $0 < \Delta < 8$, $0 < \sum_i a_i^2 \sigma_i^2$, $w_i = a_i L$,
$U \ge \mathrm{truncationThresholdReal}(a, \sigma, L, \Delta)$, $-(U : \mathbb{R}) \le t_0 L$, and
$N \ge \mathrm{practicalNLowerBound}(a, \sigma, L, \Delta, U)$, the trapezoidal error on
$[0, 2\pi]$ and $[-\pi, \pi]$ is $\le \Delta / 4$. -/
theorem prop_choice_N {m : ℕ} {a σ : Fin m → ℝ} (hσ : ∀ i, 0 < σ i) {t₀ L Δ : ℝ}
    (hL : 0 < L) (hΔ0 : 0 < Δ) (hΔ8 : Δ < 8) (hV : 0 < ∑ i, a i ^ 2 * σ i ^ 2)
    {w : Fin m → ℕ} (hw : ∀ i, a i * L = (w i : ℝ)) {U N : ℕ}
    (hU : truncationThresholdReal a σ L Δ ≤ (U : ℝ)) (ht₀ : -(U : ℝ) ≤ t₀ * L)
    (hN : practicalNLowerBound a σ L Δ U ≤ (N : ℝ)) :
    |Quadrature.periodicTrapezoidalSumReal (F_real w σ t₀ L U) N -
        ∫ ζ in (0 : ℝ)..2 * Real.pi, F_real w σ t₀ L U ζ| ≤ Δ / 4 ∧
      |Quadrature.periodicTrapezoidalSumReal (F_real w σ t₀ L U) N -
          ∫ ζ in (-Real.pi)..Real.pi, F_real w σ t₀ L U ζ| ≤ Δ / 4 := by
  let d : ℝ := dOpt a σ Δ; let V : ℝ := ∑ i, a i ^ 2 * σ i ^ 2
  have hd : 0 < d := dOpt_pos hΔ0 hΔ8 hV
  have hlog : Real.log (Δ / 8) < 0 := Real.log_neg (by positivity) (by linarith)
  have hV_eq : V = (-2 * Real.log (Δ / 8)) * d ^ 2 := by
    have hsq := sq_dOpt a σ hΔ0 hΔ8; change d ^ 2 = -V / (2 * Real.log (Δ / 8)) at hsq
    calc V = -(2 * Real.log (Δ / 8) * (-V / (2 * Real.log (Δ / 8)))) := by
          rw [mul_div_cancel₀ _ (by linarith), neg_neg]
      _ = (-2 * Real.log (Δ / 8)) * d ^ 2 := by rw [← hsq]; ring
  have hU_rel : L * V / (2 * d) - d * L * Real.log (Δ / 8) ≤ (U : ℝ) := (by
    rw [truncationThresholdReal_def, show -2 * V * Real.log (Δ / 8) =
      (-2 * Real.log (Δ / 8) * d) ^ 2 by rw [hV_eq]; ring,
      Real.sqrt_sq (mul_nonneg (by linarith) hd.le), hV_eq]; field_simp [hd.ne']; ring :
    L * V / (2 * d) - d * L * Real.log (Δ / 8) = truncationThresholdReal a σ L Δ) ▸ hU
  have hdiv_N : ((U : ℝ) + 1) / (d * L) + 1 / (d * L) + V / (2 * d ^ 2) +
      Real.log (16 * d * L / Δ) ≤ 1 / (d * L) * (N : ℝ) := by
    have hlog_split : Real.log (16 * d * L / Δ) = Real.log (2 * d * L) - Real.log (Δ / 8) := by
      rw [show 16 * d * L / Δ = (2 * d * L) / (Δ / 8) by ring, Real.log_div (by positivity)
        (by positivity)]
    rw [practicalNLowerBound_def] at hN
    rw [show ((U : ℝ) + 1) / (d * L) + 1 / (d * L) + V / (2 * d ^ 2) + Real.log (16 * d * L / Δ) =
        ((U : ℝ) + 2 + L * V / (2 * d) + d * L * Real.log (16 * d * L / Δ)) / (d * L) by
      field_simp [hd.ne', hL.ne']; ring, show 1 / (d * L) * (N : ℝ) = (N : ℝ) / (d * L) by ring]
    exact div_le_div_of_nonneg_right (by rw [hlog_split]; linarith) (by positivity)
  let A : ℝ := ((U : ℝ) + 1) / (d * L) + V / (2 * d ^ 2)
  let X : ℝ := (16 * d * L / Δ) * Real.exp A
  let M : ℝ := (d * L / Real.pi) * Real.exp A
  have hX_pos : 0 < X := by positivity
  have hexp_N : Real.exp (1 / (d * L)) * X ≤ Real.exp (1 / (d * L) * (N : ℝ)) := by
    have hX_eq : X = Real.exp (A + Real.log (16 * d * L / Δ)) := by
      dsimp only [X]; conv_rhs => rw [Real.exp_add, Real.exp_log (by positivity), mul_comm]
    rw [hX_eq, ← Real.exp_add]
    exact Real.exp_le_exp.mpr (by dsimp only [A] at hdiv_N ⊢; linarith)
  have hexp_diff : 1 < (Real.exp (1 / (d * L)) - 1) * X := by
    have hexp_gt := Real.add_one_lt_exp (show (1 / (d * L) : ℝ) ≠ 0 by positivity)
    have h1 := mul_lt_mul_of_pos_right (by linarith : 1 / (d * L) < Real.exp (1 / (d * L)) - 1)
      hX_pos
    have h2 : (1 : ℝ) / (d * L) * X = (16 / Δ) * Real.exp A := by
      dsimp only [X]; field_simp [hd.ne', hL.ne']
    nlinarith [(lt_div_iff₀ hΔ0).mpr (by linarith : 2 * Δ < 16),
      Real.one_lt_exp_iff.mpr (by positivity : 0 < A)]
  have herr_le : 4 * Real.pi * M / (Real.exp (1 / (d * L) * (N : ℝ)) - 1) ≤ Δ / 4 := by
    have h4M : 4 * Real.pi * M = (Δ / 4) * X := by
      dsimp only [M, X]; field_simp [Real.pi_ne_zero, hΔ0.ne']; norm_num
    rw [h4M, div_le_iff₀ (by nlinarith : 0 < Real.exp (1 / (d * L) * (N : ℝ)) - 1)]
    exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have htrap := lemma_trapezoidal_error (by positivity : 0 < 1 / (d * L)) (by positivity : 0 ≤ M)
    (one_le_of_le_practicalNLowerBound hL hΔ0 hΔ8 hV hN) (periodic_F_complex w σ t₀ L U)
    (differentiable_F_complex w hσ t₀ L U).differentiableOn
    fun z hz ↦ norm_F_complex_le_on_strip hσ hL hΔ0 hΔ8 hV hw ht₀ hz
  simp_rw [← F_real_apply w σ t₀ L U] at htrap
  exact ⟨htrap.1.trans herr_le, htrap.2.trans herr_le⟩

/-! ### Discrete Gaussian characteristic-function properties (`lemma:char_property`) -/

/-- **Characteristic-function properties (`lemma:char_property`)**: for $\sigma > 0$ and
$w \in \mathbb{N}_{>0}$, $\varphi_{\mathcal{N}_{\mathbb{Z}}(0, \sigma^2)}$ has modulus $\le 1$
with $\varphi(0) = 1$, $2\pi$- and $(2\pi/w)$-periodicity, and strict monotonicity of
$\mathrm{Re}\,\varphi$ on $[-\pi, 0]$ and $[0, \pi]$. -/
theorem lemma_char_property {σ : ℝ} (hσ : 0 < σ) {w : ℕ} (hw : 0 < w) :
    (∀ ζ : ℝ, ‖discreteGaussianCharFun σ (ζ : ℂ)‖ ≤ 1 ∧
        discreteGaussianCharFun σ 0 = 1) ∧
      Function.Periodic (fun ζ : ℝ ↦ discreteGaussianCharFun σ (ζ : ℂ)) (2 * Real.pi) ∧
      Function.Periodic (fun ζ : ℝ ↦ discreteGaussianCharFun σ ((w : ℂ) * (ζ : ℂ)))
        (2 * Real.pi / (w : ℝ)) ∧
      StrictMonoOn (fun ζ : ℝ ↦ (discreteGaussianCharFun σ (ζ : ℂ)).re)
        (Set.Icc (-Real.pi) 0) ∧
      StrictAntiOn (fun ζ : ℝ ↦ (discreteGaussianCharFun σ (ζ : ℂ)).re)
        (Set.Icc 0 Real.pi) := by
  refine ⟨fun ζ ↦ ⟨norm_discreteGaussianCharFun_le_one hσ ζ, discreteGaussianCharFun_zero hσ⟩,
    discreteGaussianCharFun_real_periodic σ, fun ζ ↦ by
      dsimp only; rw [show (w : ℂ) * ((ζ + 2 * Real.pi / (w : ℝ) : ℝ) : ℂ) =
        (w : ℂ) * (ζ : ℂ) + 2 * (Real.pi : ℂ) by
          push_cast; rw [mul_add, mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr hw.ne')]]
      exact discreteGaussianCharFun_periodic σ _,
    discreteGaussianCharFun_strictMonoOn_Icc hσ, discreteGaussianCharFun_strictAntiOn_Icc hσ⟩

/-! ### Characteristic-function sieve truncation (`alg:char_filter`, `prop:C`) -/

/-- Sieve half-width $\zeta^{(i)} \in [0, \pi / w]$ for `r` copies of
$\mathcal{N}_{\mathbb{Z}}(0, \sigma^2)$ with weight $w$ (`alg:char_filter`). -/
def sieveRadiusPow (w r : ℕ) (σ Δ : ℝ) (U : ℕ) : ℝ :=
  if 0 < w ∧ 0 < σ ∧ |(discreteGaussianCharFun σ (Real.pi : ℂ)).re| ^ r < Δ / (8 * (U : ℝ)) then
    sInf {ζ ∈ Set.Icc (0 : ℝ) (Real.pi / (w : ℝ)) |
      |(discreteGaussianCharFun σ ((w : ℂ) * (ζ : ℂ))).re| ^ r ≤ Δ / (8 * (U : ℝ))}
  else Real.pi / (w : ℝ)

/-- Definitional formula for `sieveRadiusPow`. -/
lemma sieveRadiusPow_def (w r : ℕ) (σ Δ : ℝ) (U : ℕ) :
    sieveRadiusPow w r σ Δ U =
      if 0 < w ∧ 0 < σ ∧ |(discreteGaussianCharFun σ (Real.pi : ℂ)).re| ^ r < Δ / (8 * (U : ℝ))
      then sInf {ζ ∈ Set.Icc (0 : ℝ) (Real.pi / (w : ℝ)) |
        |(discreteGaussianCharFun σ ((w : ℂ) * (ζ : ℂ))).re| ^ r ≤ Δ / (8 * (U : ℝ))}
      else Real.pi / (w : ℝ) := rfl

/-- Sieve half-width $\zeta^{(i)} \in [0, \pi / w]$ for a single factor (`alg:char_filter`). -/
def sieveRadius (w : ℕ) (σ Δ : ℝ) (U : ℕ) : ℝ :=
  if 0 < w ∧ 0 < σ ∧ (discreteGaussianCharFun σ (Real.pi : ℂ)).re < Δ / (8 * (U : ℝ)) then
    sInf {ζ ∈ Set.Icc (0 : ℝ) (Real.pi / (w : ℝ)) |
      (discreteGaussianCharFun σ ((w : ℂ) * (ζ : ℂ))).re ≤ Δ / (8 * (U : ℝ))}
  else Real.pi / (w : ℝ)

/-- Definitional formula for `sieveRadius`. -/
lemma sieveRadius_def (w : ℕ) (σ Δ : ℝ) (U : ℕ) :
    sieveRadius w σ Δ U =
      if 0 < w ∧ 0 < σ ∧ (discreteGaussianCharFun σ (Real.pi : ℂ)).re < Δ / (8 * (U : ℝ)) then
        sInf {ζ ∈ Set.Icc (0 : ℝ) (Real.pi / (w : ℝ)) |
          (discreteGaussianCharFun σ ((w : ℂ) * (ζ : ℂ))).re ≤ Δ / (8 * (U : ℝ))}
      else Real.pi / (w : ℝ) := rfl

/-- `sieveRadius` coincides with the multiplicity-1 sieve radius `sieveRadiusPow w 1`. -/
theorem sieveRadius_eq_sieveRadiusPow_one (w : ℕ) (σ Δ : ℝ) (U : ℕ) :
    sieveRadius w σ Δ U = sieveRadiusPow w 1 σ Δ U := by
  rw [sieveRadius_def, sieveRadiusPow_def]
  by_cases h : 0 < w ∧ 0 < σ
  · have hpi : |(discreteGaussianCharFun σ (Real.pi : ℂ)).re| ^ 1 =
        (discreteGaussianCharFun σ (Real.pi : ℂ)).re :=
      (pow_one _).trans (abs_of_pos (discreteGaussianCharFun_re_pos h.2 Real.pi))
    have hval (ζ : ℝ) : |(discreteGaussianCharFun σ ((w : ℂ) * (ζ : ℂ))).re| ^ 1 =
        (discreteGaussianCharFun σ ((w : ℂ) * (ζ : ℂ))).re := by
      rw [pow_one, show (w : ℂ) * (ζ : ℂ) = (((w : ℝ) * ζ : ℝ) : ℂ) by push_cast; rfl,
        abs_of_pos (discreteGaussianCharFun_re_pos h.2 ((w : ℝ) * ζ))]
    simp only [h.1, h.2, true_and, hpi, hval]
  · simp only [show ¬(0 < w ∧ 0 < σ ∧ (discreteGaussianCharFun σ (Real.pi : ℂ)).re <
        Δ / (8 * (U : ℝ))) from fun hc ↦ h ⟨hc.1, hc.2.1⟩, show ¬(0 < w ∧ 0 < σ ∧
        |(discreteGaussianCharFun σ (Real.pi : ℂ)).re| ^ 1 < Δ / (8 * (U : ℝ))) from
        fun hc ↦ h ⟨hc.1, hc.2.1⟩, ite_false]

private lemma sieveRadiusPow_mem_Icc {w r : ℕ} (hw : 0 < w) {σ Δ : ℝ} (hσ : 0 < σ) {U : ℕ}
    (hcond : |(discreteGaussianCharFun σ (Real.pi : ℂ)).re| ^ r < Δ / (8 * (U : ℝ))) :
    sieveRadiusPow w r σ Δ U ∈ {ζ ∈ Set.Icc (0 : ℝ) (Real.pi / (w : ℝ)) |
      |(discreteGaussianCharFun σ ((w : ℂ) * (ζ : ℂ))).re| ^ r ≤ Δ / (8 * (U : ℝ))} := by
  have hS_ne : {ζ ∈ Set.Icc (0 : ℝ) (Real.pi / (w : ℝ)) |
      |(discreteGaussianCharFun σ ((w : ℂ) * (ζ : ℂ))).re| ^ r ≤ Δ / (8 * (U : ℝ))}.Nonempty :=
    ⟨Real.pi / (w : ℝ), ⟨div_nonneg Real.pi_pos.le (Nat.cast_nonneg w), le_rfl⟩, by
      rw [show (w : ℂ) * ((Real.pi / (w : ℝ) : ℝ) : ℂ) = (Real.pi : ℂ) by
        push_cast; exact mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr hw.ne')]; exact hcond.le⟩
  simp only [sieveRadiusPow_def, show 0 < w ∧ 0 < σ ∧
    |(discreteGaussianCharFun σ (Real.pi : ℂ)).re| ^ r < Δ / (8 * (U : ℝ)) from ⟨hw, hσ, hcond⟩]
  exact (isClosed_Icc.inter (isClosed_le ((Complex.continuous_re.comp
    ((differentiable_discreteGaussianCharFun hσ).continuous.comp
      (continuous_const.mul Complex.continuous_ofReal))).abs.pow r) continuous_const)).csInf_mem
    hS_ne ⟨0, fun _ hζ ↦ hζ.1.1⟩

/-- Nonnegativity of `sieveRadiusPow`. -/
theorem sieveRadiusPow_nonneg (w r : ℕ) (σ Δ : ℝ) (U : ℕ) :
    0 ≤ sieveRadiusPow w r σ Δ U := by
  rw [sieveRadiusPow_def]; split_ifs
  exacts [Real.sInf_nonneg fun _ h ↦ h.1.1, div_nonneg Real.pi_pos.le (Nat.cast_nonneg w)]

/-- Strict positivity of `sieveRadius` for `0 < w`, `0 < σ`, `Δ < 8`, and `1 ≤ U`. -/
theorem sieveRadius_pos {w : ℕ} (hw : 0 < w) {σ Δ : ℝ} (hσ : 0 < σ) (hΔ8 : Δ < 8)
    {U : ℕ} (hU : 1 ≤ U) : 0 < sieveRadius w σ Δ U := by
  rw [sieveRadius_eq_sieveRadiusPow_one]
  by_cases hcond : |(discreteGaussianCharFun σ (Real.pi : ℂ)).re| ^ 1 < Δ / (8 * (U : ℝ))
  · have hmem := sieveRadiusPow_mem_Icc hw hσ hcond
    refine lt_of_le_of_ne hmem.1.1 fun h0 ↦ ?_
    have hval := hmem.2
    rw [← h0, Complex.ofReal_zero, mul_zero, discreteGaussianCharFun_zero hσ,
      Complex.one_re, abs_one, one_pow] at hval
    have : (1 : ℝ) ≤ U := by exact_mod_cast hU
    linarith [show Δ / (8 * (U : ℝ)) < 1 by rw [div_lt_one (by positivity)]; nlinarith]
  · simp only [sieveRadiusPow_def, show ¬(0 < w ∧ 0 < σ ∧ |(discreteGaussianCharFun σ
      (Real.pi : ℂ)).re| ^ 1 < Δ / (8 * (U : ℝ))) from fun h ↦ hcond h.2.2, ite_false]
    exact div_pos Real.pi_pos (Nat.cast_pos.mpr hw)

private lemma pow_abs_charFun_lt_of_not_mem {w r : ℕ} (hw : 0 < w) (hr : 1 ≤ r)
    {σ Δ : ℝ} (hσ : 0 < σ) {U : ℕ} {ζ : ℝ} (hζ : ζ ∈ Set.Icc 0 (2 * Real.pi))
    (hout : ¬ ∃ j ∈ Finset.range (w + 1),
      ζ ∈ Set.Icc (2 * Real.pi * (j : ℝ) / (w : ℝ) - sieveRadiusPow w r σ Δ U)
        (2 * Real.pi * (j : ℝ) / (w : ℝ) + sieveRadiusPow w r σ Δ U)) :
    |(discreteGaussianCharFun σ ((w : ℂ) * (ζ : ℂ))).re| ^ r < Δ / (8 * (U : ℝ)) := by
  let R : ℝ := sieveRadiusPow w r σ Δ U
  let x : ℝ := (w : ℝ) * ζ / (2 * Real.pi); let j : ℕ := Nat.floor (x + 1 / 2)
  have hw_pos : (0 : ℝ) < (w : ℝ) := Nat.cast_pos.mpr hw
  have hx_le : x ≤ w :=
    (div_le_iff₀ (by positivity)).mpr (mul_le_mul_of_nonneg_left hζ.2 hw_pos.le)
  have hj_lt : j < w + 1 := (Nat.floor_lt (by positivity [hζ.1])).mpr (by push_cast; linarith)
  have hj_le : (j : ℝ) ≤ x + 1 / 2 := Nat.floor_le (by positivity [hζ.1])
  have hj_gt : x + 1 / 2 < (j : ℝ) + 1 := Nat.lt_floor_add_one _
  let δ : ℝ := ζ - 2 * Real.pi * (j : ℝ) / (w : ℝ)
  have hδ_le : |δ| ≤ Real.pi / (w : ℝ) := by
    rw [show δ = (2 * Real.pi / (w : ℝ)) * (x - (j : ℝ)) by
        dsimp only [δ, x]; field_simp [hw_pos.ne', Real.pi_ne_zero],
      abs_mul, abs_of_pos (by positivity : 0 < 2 * Real.pi / (w : ℝ))]
    exact (mul_le_mul_of_nonneg_left (show |x - (j : ℝ)| ≤ 1 / 2 from
      abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩) (by positivity)).trans_eq (by ring)
  have hR_lt : R < |δ| := by
    by_contra hle; have := abs_le.mp (not_lt.mp hle)
    exact hout ⟨j, Finset.mem_range.mpr hj_lt, ⟨by linarith, by linarith⟩⟩
  have hcond : |(discreteGaussianCharFun σ (Real.pi : ℂ)).re| ^ r < Δ / (8 * (U : ℝ)) := by
    by_contra hnot
    simp only [R, sieveRadiusPow_def, show ¬(0 < w ∧ 0 < σ ∧ |(discreteGaussianCharFun σ
      (Real.pi : ℂ)).re| ^ r < Δ / (8 * (U : ℝ))) from fun h ↦ hnot h.2.2, ite_false] at hR_lt
    linarith [hR_lt.trans_le hδ_le]
  have hR_mem := sieveRadiusPow_mem_Icc hw hσ hcond; let u : ℝ := (w : ℝ) * |δ|
  have hu_gt : (w : ℝ) * R < u := mul_lt_mul_of_pos_left hR_lt hw_pos
  have hu_le : u ≤ Real.pi := by dsimp only [u]; rwa [← le_div_iff₀' hw_pos]
  have hanti := discreteGaussianCharFun_strictAntiOn_Icc hσ
    ⟨mul_nonneg hw_pos.le hR_mem.1.1, hu_gt.le.trans hu_le⟩
    ⟨(mul_nonneg hw_pos.le hR_mem.1.1).trans hu_gt.le, hu_le⟩ hu_gt
  have hpos_u : 0 < (discreteGaussianCharFun σ (u : ℂ)).re := discreteGaussianCharFun_re_pos hσ u
  have hper : (discreteGaussianCharFun σ ((w : ℂ) * (ζ : ℂ))).re =
      (discreteGaussianCharFun σ (u : ℂ)).re := by
    rw [show (w : ℂ) * (ζ : ℂ) = (((w : ℝ) * δ : ℝ) : ℂ) + (j : ℕ) * (2 * Real.pi : ℂ) by
        dsimp only [δ]; push_cast
        field_simp [(Nat.cast_ne_zero.mpr hw.ne' : (w : ℂ) ≠ 0)]; ring,
      (discreteGaussianCharFun_periodic σ).nat_mul j]
    rcases le_total 0 δ with hδ | hδ
    · rw [show u = (w : ℝ) * δ from by simp [u, abs_of_nonneg hδ]]
    · rw [show u = -((w : ℝ) * δ) from by simp [u, abs_of_nonpos hδ], Complex.ofReal_neg,
        discreteGaussianCharFun_neg]
  rw [hper, abs_of_pos hpos_u]
  refine (pow_lt_pow_left₀ hanti hpos_u.le (by omega)).trans_le ?_
  dsimp only; rw [← abs_of_pos (discreteGaussianCharFun_re_pos hσ ((w : ℝ) * R))]
  simpa only [show ((w : ℝ) * R : ℝ) = (w : ℂ) * (R : ℂ) by push_cast; rfl] using hR_mem.2

/-- Sieve-filtered candidate quadrature node set $\mathcal{C} \subseteq \{1, \dots, N\}$ from
Algorithm 1 (`alg:char_filter`). -/
def charFilterCandidateSet {m : ℕ} (w : Fin m → ℕ) (σ : Fin m → ℝ)
    (N U : ℕ) (Δ : ℝ) : Finset ℕ :=
  (Finset.Icc 1 N).filter fun k : ℕ ↦ ∀ i : Fin m, ∃ j ∈ Finset.range (w i + 1),
    (2 * Real.pi * (k : ℝ) / (N : ℝ)) ∈
      Set.Icc (2 * Real.pi * (j : ℝ) / (w i : ℝ) - sieveRadius (w i) (σ i) Δ U)
        (2 * Real.pi * (j : ℝ) / (w i : ℝ) + sieveRadius (w i) (σ i) Δ U)

/-- Definitional formula for `charFilterCandidateSet`. -/
lemma charFilterCandidateSet_def {m : ℕ} (w : Fin m → ℕ) (σ : Fin m → ℝ) (N U : ℕ) (Δ : ℝ) :
    charFilterCandidateSet w σ N U Δ =
      (Finset.Icc 1 N).filter fun k : ℕ ↦ ∀ i : Fin m, ∃ j ∈ Finset.range (w i + 1),
        (2 * Real.pi * (k : ℝ) / (N : ℝ)) ∈
          Set.Icc (2 * Real.pi * (j : ℝ) / (w i : ℝ) - sieveRadius (w i) (σ i) Δ U)
            (2 * Real.pi * (j : ℝ) / (w i : ℝ) + sieveRadius (w i) (σ i) Δ U) := rfl

/-- Membership characterization for `charFilterCandidateSet`. -/
@[simp]
lemma mem_charFilterCandidateSet {m : ℕ} (w : Fin m → ℕ) (σ : Fin m → ℝ)
    (N U : ℕ) (Δ : ℝ) {k : ℕ} :
    k ∈ charFilterCandidateSet w σ N U Δ ↔
      k ∈ Finset.Icc 1 N ∧ ∀ i : Fin m, ∃ j ∈ Finset.range (w i + 1),
        (2 * Real.pi * (k : ℝ) / (N : ℝ)) ∈
          Set.Icc (2 * Real.pi * (j : ℝ) / (w i : ℝ) - sieveRadius (w i) (σ i) Δ U)
            (2 * Real.pi * (j : ℝ) / (w i : ℝ) + sieveRadius (w i) (σ i) Δ U) := by
  rw [charFilterCandidateSet_def]; exact Finset.mem_filter

/-- `charFilterCandidateSet` is a subset of `Finset.Icc 1 N`. -/
theorem charFilterCandidateSet_subset {m : ℕ} (w : Fin m → ℕ) (σ : Fin m → ℝ)
    (N U : ℕ) (Δ : ℝ) : charFilterCandidateSet w σ N U Δ ⊆ Finset.Icc 1 N :=
  Finset.filter_subset _ _

/-- **Repaired sieve truncation error bound (`prop:C`, `alg:char_filter`)**: for $\sigma_i > 0$,
$w_i > 0$, $N \ge 1$, $U \ge 1$, $\Delta > 0$, and $-(U : \mathbb{R}) \le t_0 L$, restricting the
$N$-point trapezoidal sum to `charFilterCandidateSet` incurs error at most $\Delta / 4$. -/
theorem prop_C {m : ℕ} {w : Fin m → ℕ} {σ : Fin m → ℝ} (hσ : ∀ i, 0 < σ i)
    (hw : ∀ i, 0 < w i) (t₀ L : ℝ) {U N : ℕ} (hN : 1 ≤ N) (hU : 1 ≤ U) {Δ : ℝ} (hΔ : 0 < Δ)
    (ht₀ : -(U : ℝ) ≤ t₀ * L) :
    |(2 * Real.pi / (N : ℝ)) * ∑ k ∈ Finset.Icc 1 N,
        F_real w σ t₀ L U (2 * Real.pi * (k : ℝ) / (N : ℝ)) -
      (2 * Real.pi / (N : ℝ)) * ∑ k ∈ charFilterCandidateSet w σ N U Δ,
        F_real w σ t₀ L U (2 * Real.pi * (k : ℝ) / (N : ℝ))| ≤ Δ / 4 := by
  let C : Finset ℕ := charFilterCandidateSet w σ N U Δ; have hN_pos : (0 : ℝ) < N := by positivity
  have hcard_le : (Finset.Icc (⌊t₀ * L⌋ + 1) (U : ℤ)).card ≤ 2 * U := by
    have hlow : -(U : ℤ) + 1 ≤ ⌊t₀ * L⌋ + 1 := by
      linarith [Int.le_floor.mpr (show ((-(U : ℤ) : ℤ) : ℝ) ≤ t₀ * L by simpa using ht₀)]
    exact (Finset.card_le_card fun _ ht ↦ Finset.mem_Icc.mpr ⟨hlow.trans
      (Finset.mem_Icc.mp ht).1, (Finset.mem_Icc.mp ht).2⟩).trans_eq (by rw [Int.card_Icc]; omega)
  have hterm_le (k : ℕ) (hk : k ∈ Finset.Icc 1 N \ C) :
      2 * Real.pi * |F_real w σ t₀ L U (2 * Real.pi * (k : ℝ) / (N : ℝ))| ≤ Δ / 4 := by
    rw [Finset.mem_sdiff, mem_charFilterCandidateSet] at hk
    obtain ⟨i, hi⟩ : ∃ i : Fin m, ∀ j ∈ Finset.range (w i + 1),
        (2 * Real.pi * (k : ℝ) / (N : ℝ)) ∉
          Set.Icc (2 * Real.pi * (j : ℝ) / (w i : ℝ) - sieveRadius (w i) (σ i) Δ U)
            (2 * Real.pi * (j : ℝ) / (w i : ℝ) + sieveRadius (w i) (σ i) Δ U) := by
      by_contra h; push Not at h; exact hk.2 ⟨hk.1, h⟩
    let ζk : ℝ := 2 * Real.pi * (k : ℝ) / (N : ℝ)
    have hi_pow := pow_abs_charFun_lt_of_not_mem (hw i) le_rfl (hσ i) ⟨by positivity,
      (div_le_iff₀ hN_pos).mpr (by
        have hkN : (k : ℝ) ≤ N := by exact_mod_cast (Finset.mem_Icc.mp hk.1).2
        nlinarith [Real.pi_pos])⟩
      fun ⟨j, hjr, hjm⟩ ↦ hi j hjr (sieveRadius_eq_sieveRadiusPow_one (w i) (σ i) Δ U ▸ hjm)
    let f : Fin m → ℝ := fun j ↦ (discreteGaussianCharFun (σ j) ((w j : ℂ) * (ζk : ℂ))).re
    have harg (j : Fin m) : (w j : ℂ) * (ζk : ℂ) = (((w j : ℝ) * ζk : ℝ) : ℂ) := by push_cast; rfl
    have hpos (j : Fin m) : 0 < f j := by
      simpa only [f, harg j] using discreteGaussianCharFun_re_pos (hσ j) _
    have hprod_le : |∏ j : Fin m, f j| ≤ Δ / (8 * (U : ℝ)) := by
      rw [abs_of_pos (Finset.prod_pos fun j _ ↦ hpos j),
        ← Finset.mul_prod_erase Finset.univ f (Finset.mem_univ i)]
      have hrest := Finset.prod_le_one₀ (s := Finset.univ.erase i) (fun j _ ↦ (hpos j).le)
        fun j _ ↦ by simpa only [f, harg j] using discreteGaussianCharFun_re_le_one (hσ j) _
      exact (mul_le_of_le_one_right (hpos i).le hrest).trans
        ((le_abs_self _).trans (by simpa only [pow_one] using hi_pow.le))
    have hcos_le : |∑ t ∈ Finset.Icc (⌊t₀ * L⌋ + 1) (U : ℤ), Real.cos (ζk * (t : ℝ))| ≤ 2 * U :=
      ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun _ _ ↦
        Real.abs_cos_le_one _)).trans (by simpa using (Nat.cast_le (α := ℝ)).mpr hcard_le)
    rw [F_real_eq w σ t₀ L U ζk, abs_mul, abs_mul,
      abs_of_pos (by positivity : 0 < 1 / (2 * Real.pi)),
      show 2 * Real.pi * (1 / (2 * Real.pi) * |∑ t ∈ Finset.Icc (⌊t₀ * L⌋ + 1) (U : ℤ),
          Real.cos (ζk * (t : ℝ))| * |∏ j : Fin m, f j|) =
        |∑ t ∈ Finset.Icc (⌊t₀ * L⌋ + 1) (U : ℤ), Real.cos (ζk * (t : ℝ))| *
          |∏ j : Fin m, f j| by field_simp [Real.pi_ne_zero]]
    exact (mul_le_mul hcos_le hprod_le (abs_nonneg _) (by positivity)).trans_eq
      (by field_simp [Nat.cast_ne_zero.mpr (by omega : U ≠ 0)]; ring)
  rw [← mul_sub, ← Finset.sum_sdiff_eq_sub (charFilterCandidateSet_subset w σ N U Δ),
    abs_mul, abs_of_pos (by positivity : 0 < 2 * Real.pi / (N : ℝ))]
  calc (2 * Real.pi / (N : ℝ)) *
        |∑ k ∈ Finset.Icc 1 N \ C, F_real w σ t₀ L U (2 * Real.pi * (k : ℝ) / (N : ℝ))|
      ≤ (1 / (N : ℝ)) * ∑ k ∈ Finset.Icc 1 N \ C,
          (2 * Real.pi * |F_real w σ t₀ L U (2 * Real.pi * (k : ℝ) / (N : ℝ))|) :=
        (mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (by positivity)).trans_eq
          (by rw [Finset.mul_sum, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring)
    _ ≤ (1 / (N : ℝ)) * ∑ _k ∈ Finset.Icc 1 N \ C, (Δ / 4) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum hterm_le) (by positivity)
    _ ≤ Δ / 4 := by
        rw [Finset.sum_const, nsmul_eq_mul, ← mul_assoc, div_mul_eq_mul_div, one_mul]
        exact mul_le_of_le_one_left (by positivity) ((div_le_one hN_pos).mpr (by
          exact_mod_cast (Finset.card_le_card Finset.sdiff_subset).trans_eq (by simp)))

/-- Multiplicity-grouped candidate quadrature node set $\mathcal{C} \subseteq \{1, \dots, N\}$
from Algorithm 1 (`alg:char_filter`) when distinct factor `i : ι` appears with `r i` i.i.d.\
copies and threshold $|f_{X_{(i)}}(w_i \zeta^{(i)})|^{r_i} < \Delta / (8 U)$. -/
def charFilterCandidateSetGrouped {ι : Type*} [Fintype ι] (w r : ι → ℕ) (σ : ι → ℝ)
    (N U : ℕ) (Δ : ℝ) : Finset ℕ :=
  (Finset.Icc 1 N).filter fun k : ℕ ↦ ∀ i : ι, ∃ j ∈ Finset.range (w i + 1),
    (2 * Real.pi * (k : ℝ) / (N : ℝ)) ∈
      Set.Icc (2 * Real.pi * (j : ℝ) / (w i : ℝ) - sieveRadiusPow (w i) (r i) (σ i) Δ U)
        (2 * Real.pi * (j : ℝ) / (w i : ℝ) + sieveRadiusPow (w i) (r i) (σ i) Δ U)

/-- Definitional formula for `charFilterCandidateSetGrouped`. -/
lemma charFilterCandidateSetGrouped_def {ι : Type*} [Fintype ι] (w r : ι → ℕ) (σ : ι → ℝ)
    (N U : ℕ) (Δ : ℝ) :
    charFilterCandidateSetGrouped w r σ N U Δ =
      (Finset.Icc 1 N).filter fun k : ℕ ↦ ∀ i : ι, ∃ j ∈ Finset.range (w i + 1),
        (2 * Real.pi * (k : ℝ) / (N : ℝ)) ∈
          Set.Icc (2 * Real.pi * (j : ℝ) / (w i : ℝ) - sieveRadiusPow (w i) (r i) (σ i) Δ U)
            (2 * Real.pi * (j : ℝ) / (w i : ℝ) + sieveRadiusPow (w i) (r i) (σ i) Δ U) := rfl

/-- Membership characterization for `charFilterCandidateSetGrouped`. -/
@[simp]
lemma mem_charFilterCandidateSetGrouped {ι : Type*} [Fintype ι] (w r : ι → ℕ) (σ : ι → ℝ)
    (N U : ℕ) (Δ : ℝ) {k : ℕ} :
    k ∈ charFilterCandidateSetGrouped w r σ N U Δ ↔
      k ∈ Finset.Icc 1 N ∧ ∀ i : ι, ∃ j ∈ Finset.range (w i + 1),
        (2 * Real.pi * (k : ℝ) / (N : ℝ)) ∈
          Set.Icc (2 * Real.pi * (j : ℝ) / (w i : ℝ) - sieveRadiusPow (w i) (r i) (σ i) Δ U)
            (2 * Real.pi * (j : ℝ) / (w i : ℝ) + sieveRadiusPow (w i) (r i) (σ i) Δ U) := by
  rw [charFilterCandidateSetGrouped_def]; exact Finset.mem_filter

/-- `charFilterCandidateSetGrouped` is a subset of `Finset.Icc 1 N`. -/
theorem charFilterCandidateSetGrouped_subset {ι : Type*} [Fintype ι] (w r : ι → ℕ) (σ : ι → ℝ)
    (N U : ℕ) (Δ : ℝ) : charFilterCandidateSetGrouped w r σ N U Δ ⊆ Finset.Icc 1 N :=
  Finset.filter_subset _ _

/-- **Multiplicity-grouped sieve truncation error bound (`prop:C`, `alg:char_filter`)**: when each
distinct component `i : ι` has `r i ≥ 1` i.i.d.\ copies and sieve threshold
$|f_{X_{(i)}}(w_i \zeta^{(i)})|^{r_i} < \Delta / (8 U)$, restricting the $N$-point trapezoidal sum
to `charFilterCandidateSetGrouped` incurs error $\le \Delta / 4$. -/
theorem prop_C_grouped {ι : Type*} [Fintype ι] {w r : ι → ℕ} {σ : ι → ℝ} (hσ : ∀ i, 0 < σ i)
    (hw : ∀ i, 0 < w i) (hr : ∀ i, 1 ≤ r i) (t₀ L : ℝ) {U N : ℕ} (hN : 1 ≤ N) (hU : 1 ≤ U)
    {Δ : ℝ} (hΔ : 0 < Δ) (ht₀ : -(U : ℝ) ≤ t₀ * L) :
    let Fg : ℝ → ℝ := fun ζ ↦ (1 / (2 * Real.pi)) *
      (∑ t ∈ Finset.Icc (⌊t₀ * L⌋ + 1) (U : ℤ), Real.cos (ζ * (t : ℝ))) *
      ∏ i : ι, (discreteGaussianCharFun (σ i) ((w i : ℂ) * (ζ : ℂ))).re ^ r i
    |(2 * Real.pi / (N : ℝ)) * ∑ k ∈ Finset.Icc 1 N, Fg (2 * Real.pi * (k : ℝ) / (N : ℝ)) -
      (2 * Real.pi / (N : ℝ)) * ∑ k ∈ charFilterCandidateSetGrouped w r σ N U Δ,
        Fg (2 * Real.pi * (k : ℝ) / (N : ℝ))| ≤ Δ / 4 := by
  intro Fg
  classical
  let C : Finset ℕ := charFilterCandidateSetGrouped w r σ N U Δ
  have hN_pos : (0 : ℝ) < N := by positivity
  have hcard_le : (Finset.Icc (⌊t₀ * L⌋ + 1) (U : ℤ)).card ≤ 2 * U := by
    have hlow : -(U : ℤ) + 1 ≤ ⌊t₀ * L⌋ + 1 := by
      linarith [Int.le_floor.mpr (show ((-(U : ℤ) : ℤ) : ℝ) ≤ t₀ * L by simpa using ht₀)]
    exact (Finset.card_le_card fun _ ht ↦ Finset.mem_Icc.mpr ⟨hlow.trans
      (Finset.mem_Icc.mp ht).1, (Finset.mem_Icc.mp ht).2⟩).trans_eq (by rw [Int.card_Icc]; omega)
  have hterm_le (k : ℕ) (hk : k ∈ Finset.Icc 1 N \ C) :
      2 * Real.pi * |Fg (2 * Real.pi * (k : ℝ) / (N : ℝ))| ≤ Δ / 4 := by
    rw [Finset.mem_sdiff, mem_charFilterCandidateSetGrouped] at hk
    obtain ⟨i, hi⟩ : ∃ i : ι, ∀ j ∈ Finset.range (w i + 1),
        (2 * Real.pi * (k : ℝ) / (N : ℝ)) ∉
          Set.Icc (2 * Real.pi * (j : ℝ) / (w i : ℝ) - sieveRadiusPow (w i) (r i) (σ i) Δ U)
            (2 * Real.pi * (j : ℝ) / (w i : ℝ) + sieveRadiusPow (w i) (r i) (σ i) Δ U) := by
      by_contra h; push Not at h; exact hk.2 ⟨hk.1, h⟩
    let ζk : ℝ := 2 * Real.pi * (k : ℝ) / (N : ℝ)
    have hi_pow := pow_abs_charFun_lt_of_not_mem (hw i) (hr i) (hσ i) ⟨by positivity,
      (div_le_iff₀ hN_pos).mpr (by
        have hkN : (k : ℝ) ≤ N := by exact_mod_cast (Finset.mem_Icc.mp hk.1).2
        nlinarith [Real.pi_pos])⟩
      fun ⟨j, hjr, hjm⟩ ↦ hi j hjr hjm
    let f : ι → ℝ := fun j ↦ (discreteGaussianCharFun (σ j) ((w j : ℂ) * (ζk : ℂ))).re ^ r j
    have harg (j : ι) : (w j : ℂ) * (ζk : ℂ) = (((w j : ℝ) * ζk : ℝ) : ℂ) := by push_cast; rfl
    have hpos_base (j : ι) :
        0 < (discreteGaussianCharFun (σ j) ((w j : ℂ) * (ζk : ℂ))).re := by
      simpa only [harg j] using discreteGaussianCharFun_re_pos (hσ j) _
    have hpos (j : ι) : 0 < f j := pow_pos (hpos_base j) _
    have hle1 (j : ι) : f j ≤ 1 := pow_le_one₀ (hpos_base j).le
      (by simpa only [harg j] using discreteGaussianCharFun_re_le_one (hσ j) _)
    have hfi : f i ≤ Δ / (8 * (U : ℝ)) := by
      dsimp only [f]
      rw [← abs_of_pos (hpos_base i)]
      exact hi_pow.le
    have hprod_le : |∏ j : ι, f j| ≤ Δ / (8 * (U : ℝ)) := by
      rw [abs_of_pos (Finset.prod_pos fun j _ ↦ hpos j),
        ← Finset.mul_prod_erase Finset.univ f (Finset.mem_univ i)]
      have hrest := Finset.prod_le_one₀ (s := Finset.univ.erase i) (fun j _ ↦ (hpos j).le)
        fun j _ ↦ hle1 j
      exact (mul_le_of_le_one_right (hpos i).le hrest).trans hfi
    have hcos_le : |∑ t ∈ Finset.Icc (⌊t₀ * L⌋ + 1) (U : ℤ), Real.cos (ζk * (t : ℝ))| ≤ 2 * U :=
      ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun _ _ ↦
        Real.abs_cos_le_one _)).trans (by simpa using (Nat.cast_le (α := ℝ)).mpr hcard_le)
    change 2 * Real.pi * |(1 / (2 * Real.pi)) *
        (∑ t ∈ Finset.Icc (⌊t₀ * L⌋ + 1) (U : ℤ), Real.cos (ζk * (t : ℝ))) * ∏ j : ι, f j| ≤
      Δ / 4
    rw [abs_mul, abs_mul, abs_of_pos (by positivity : 0 < 1 / (2 * Real.pi)),
      show 2 * Real.pi * (1 / (2 * Real.pi) * |∑ t ∈ Finset.Icc (⌊t₀ * L⌋ + 1) (U : ℤ),
          Real.cos (ζk * (t : ℝ))| * |∏ j : ι, f j|) =
        |∑ t ∈ Finset.Icc (⌊t₀ * L⌋ + 1) (U : ℤ), Real.cos (ζk * (t : ℝ))| *
          |∏ j : ι, f j| by field_simp [Real.pi_ne_zero]]
    exact (mul_le_mul hcos_le hprod_le (abs_nonneg _) (by positivity)).trans_eq
      (by field_simp [Nat.cast_ne_zero.mpr (by omega : U ≠ 0)]; ring)
  rw [← mul_sub, ← Finset.sum_sdiff_eq_sub (charFilterCandidateSetGrouped_subset w r σ N U Δ),
    abs_mul, abs_of_pos (by positivity : 0 < 2 * Real.pi / (N : ℝ))]
  calc (2 * Real.pi / (N : ℝ)) * |∑ k ∈ Finset.Icc 1 N \ C, Fg (2 * Real.pi * (k : ℝ) / (N : ℝ))|
      ≤ (1 / (N : ℝ)) * ∑ k ∈ Finset.Icc 1 N \ C,
          (2 * Real.pi * |Fg (2 * Real.pi * (k : ℝ) / (N : ℝ))|) :=
        (mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (by positivity)).trans_eq
          (by rw [Finset.mul_sum, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring)
    _ ≤ (1 / (N : ℝ)) * ∑ _k ∈ Finset.Icc 1 N \ C, (Δ / 4) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum hterm_le) (by positivity)
    _ ≤ Δ / 4 := by
        rw [Finset.sum_const, nsmul_eq_mul, ← mul_assoc, div_mul_eq_mul_div, one_mul]
        exact mul_le_of_le_one_left (by positivity) ((div_le_one hN_pos).mpr (by
          exact_mod_cast (Finset.card_le_card Finset.sdiff_subset).trans_eq (by simp)))

/-- Factoring `F_real` across i.i.d.\ groups indexed by `g : Fin m → ι` with group
multiplicities `r i` (`alg:char_filter`). -/
theorem F_real_eq_grouped {m : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    {w : Fin m → ℕ} {σ : Fin m → ℝ} (g : Fin m → ι) {wg r : ι → ℕ} {σg : ι → ℝ}
    (hwg : ∀ j, w j = wg (g j)) (hσg : ∀ j, σ j = σg (g j))
    (hcard : ∀ i, (Finset.univ.filter fun j ↦ g j = i).card = r i)
    (t₀ L : ℝ) (U : ℕ) (ζ : ℝ) :
    F_real w σ t₀ L U ζ = (1 / (2 * Real.pi)) *
      (∑ t ∈ Finset.Icc (⌊t₀ * L⌋ + 1) (U : ℤ), Real.cos (ζ * (t : ℝ))) *
      ∏ i : ι, (discreteGaussianCharFun (σg i) ((wg i : ℂ) * (ζ : ℂ))).re ^ r i := by
  rw [F_real_eq]
  congr 1
  have hfib : (∏ j : Fin m, (discreteGaussianCharFun (σ j) ((w j : ℂ) * (ζ : ℂ))).re) =
      ∏ i : ι, ∏ j ∈ Finset.univ.filter (fun j ↦ g j = i),
        (discreteGaussianCharFun (σ j) ((w j : ℂ) * (ζ : ℂ))).re := by
    simpa using (Finset.prod_fiberwise_of_maps_to (s := Finset.univ) (t := Finset.univ)
      (g := g) (fun _ _ ↦ Finset.mem_univ _)
      (fun j ↦ (discreteGaussianCharFun (σ j) ((w j : ℂ) * (ζ : ℂ))).re)).symm
  rw [hfib]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  have hconst : ∏ j ∈ Finset.univ.filter (fun j ↦ g j = i),
        (discreteGaussianCharFun (σ j) ((w j : ℂ) * (ζ : ℂ))).re =
      ∏ _j ∈ Finset.univ.filter (fun j ↦ g j = i),
        (discreteGaussianCharFun (σg i) ((wg i : ℂ) * (ζ : ℂ))).re := by
    refine Finset.prod_congr rfl fun j hj ↦ ?_
    have hgi : g j = i := (Finset.mem_filter.mp hj).2
    rw [hwg j, hσg j, hgi]
  rw [hconst, Finset.prod_const, hcard i]

/-! ### Closed-form Dirichlet cosine weight, complete error guarantee, and symmetry -/

/-- **Closed-form Dirichlet cosine weight (`thm:method`)**: for $a \le b$ and
$\sin(\zeta/2) \ne 0$, $\sum_{t=a}^b \cos(\zeta t) = \frac{1}{2}[\cos(a\zeta) + \cos(b\zeta) +
\frac{\cos(\zeta/2)}{\sin(\zeta/2)}(\sin(b\zeta) - \sin(a\zeta))]$. -/
theorem weightTrig_eq {a b : ℤ} (hab : a ≤ b) {ζ : ℝ} (hsin : Real.sin (ζ / 2) ≠ 0) :
    ∑ t ∈ Finset.Icc a b, Real.cos (ζ * (t : ℝ)) =
      (1 / 2 : ℝ) * (Real.cos ((a : ℝ) * ζ) + Real.cos ((b : ℝ) * ζ) +
        (Real.cos (ζ / 2) / Real.sin (ζ / 2)) *
          (Real.sin ((b : ℝ) * ζ) - Real.sin ((a : ℝ) * ζ))) := by
  have hprod (t : ℤ) : 2 * Real.sin (ζ / 2) * Real.cos (ζ * (t : ℝ)) =
      Real.sin (((t : ℝ) + 1 / 2) * ζ) - Real.sin (((t : ℝ) - 1 / 2) * ζ) := by
    rw [show ((t : ℝ) + 1 / 2) * ζ = (t : ℝ) * ζ + ζ / 2 by ring,
      show ((t : ℝ) - 1 / 2) * ζ = (t : ℝ) * ζ - ζ / 2 by ring,
      show ζ * (t : ℝ) = (t : ℝ) * ζ by ring, Real.sin_add, Real.sin_sub]; ring
  have hteles (n : ℕ) : ∑ t ∈ Finset.Icc a (a + (n : ℤ)),
      (Real.sin (((t : ℝ) + 1 / 2) * ζ) - Real.sin (((t : ℝ) - 1 / 2) * ζ)) =
      Real.sin (((a + (n : ℤ) : ℤ) : ℝ) * ζ + ζ / 2) - Real.sin ((a : ℝ) * ζ - ζ / 2) := by
    induction n with
    | zero => simp only [Nat.cast_zero, add_zero, Finset.Icc_self, Finset.sum_singleton]; ring_nf
    | succ n ih =>
      have hsplit : Finset.Icc a (a + ((n + 1 : ℕ) : ℤ)) =
          insert (a + ((n + 1 : ℕ) : ℤ)) (Finset.Icc a (a + (n : ℤ))) := by
        ext t; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hsplit, Finset.sum_insert (by simp only [Finset.mem_Icc]; omega), ih,
        show (((a + ((n + 1 : ℕ) : ℤ) : ℤ) : ℝ) + 1 / 2) * ζ =
          ((a + ((n + 1 : ℕ) : ℤ) : ℤ) : ℝ) * ζ + ζ / 2 by push_cast; ring,
        show (((a + ((n + 1 : ℕ) : ℤ) : ℤ) : ℝ) - 1 / 2) * ζ =
          ((a + (n : ℤ) : ℤ) : ℝ) * ζ + ζ / 2 by push_cast; ring]; ring
  have hba : a + ((b - a).toNat : ℤ) = b := by
    rw [Int.toNat_of_nonneg (sub_nonneg.mpr hab)]; ring
  apply mul_left_cancel₀ (mul_ne_zero two_ne_zero hsin)
  rw [Finset.mul_sum]; simp_rw [hprod]; conv_lhs => rw [← hba]
  rw [hteles (b - a).toNat, hba, Real.sin_add, Real.sin_sub]; field_simp [hsin]; ring

/-- Closed-form trigonometric expression for `F_real` when $t_0 L < U$ and
$\sin(\zeta / 2) \ne 0$ (`thm:method`). -/
theorem F_real_eq_trig {m : ℕ} (w : Fin m → ℕ) (σ : Fin m → ℝ) {t₀ L : ℝ} {U : ℕ}
    (htU : t₀ * L < (U : ℝ)) {ζ : ℝ} (hsin : Real.sin (ζ / 2) ≠ 0) :
    F_real w σ t₀ L U ζ = (1 / (4 * Real.pi)) *
      (Real.cos (((⌊t₀ * L⌋ + 1 : ℤ) : ℝ) * ζ) + Real.cos ((U : ℝ) * ζ) +
        (Real.cos (ζ / 2) / Real.sin (ζ / 2)) *
          (Real.sin ((U : ℝ) * ζ) - Real.sin (((⌊t₀ * L⌋ + 1 : ℤ) : ℝ) * ζ))) *
      ∏ i : Fin m, (discreteGaussianCharFun (σ i) ((w i : ℂ) * (ζ : ℂ))).re := by
  rw [F_real_eq, weightTrig_eq (Int.add_one_le_iff.mpr (Int.floor_lt.mpr (by exact_mod_cast htU)))
    hsin]; push_cast; ring

/-- When $U \le t_0 L$, the discrete truncation interval $[\lfloor t_0 L \rfloor + 1, U]$ is
empty and `F_real` vanishes identically (`thm:method`). -/
theorem F_real_eq_zero_of_ge {m : ℕ} (w : Fin m → ℕ) (σ : Fin m → ℝ) {t₀ L : ℝ} {U : ℕ}
    (htU : (U : ℝ) ≤ t₀ * L) (ζ : ℝ) :
    F_real w σ t₀ L U ζ = 0 := by
  have hemp : Finset.Icc (⌊t₀ * L⌋ + 1) (U : ℤ) = ∅ := by
    apply Finset.Icc_eq_empty_of_lt
    have hle : (U : ℤ) ≤ ⌊t₀ * L⌋ := Int.le_floor.mpr (by exact_mod_cast htU)
    omega
  rw [F_real_eq, hemp, Finset.sum_empty, mul_zero, zero_mul]

/-- **Complete error guarantee for sieve-accelerated quadrature (`thm:method`)**: under
$\sigma_i > 0$, $L > 0$, $0 < \Delta < 8$, $0 < \sum_i a_i^2 \sigma_i^2$, $w_i = a_i L > 0$,
$U \ge \mathrm{truncationThresholdReal}(a, \sigma, L, \Delta)$, $-(U : \mathbb{R}) \le t_0 L$, and
$N \ge \mathrm{practicalNLowerBound}(a, \sigma, L, \Delta, U)$, the sieved trapezoidal sum over
`charFilterCandidateSet` approximates $\mathbb{P}(\sum_i a_i X_i > t_0)$ within $\Delta$. -/
theorem thm_method {m : ℕ} {a σ : Fin m → ℝ} (hσ : ∀ i, 0 < σ i) {t₀ L Δ : ℝ}
    (hL : 0 < L) (hΔ0 : 0 < Δ) (hΔ8 : Δ < 8) (hV : 0 < ∑ i, a i ^ 2 * σ i ^ 2)
    {w : Fin m → ℕ} (hw : ∀ i, a i * L = (w i : ℝ)) (hw_pos : ∀ i, 0 < w i) {U N : ℕ}
    (hU : truncationThresholdReal a σ L Δ ≤ (U : ℝ)) (ht₀ : -(U : ℝ) ≤ t₀ * L)
    (hN : practicalNLowerBound a σ L Δ U ≤ (N : ℝ)) :
    |(censusNullMeasure σ).real {x | t₀ < ∑ i, a i * (x i : ℝ)} -
      (2 * Real.pi / (N : ℝ)) * ∑ k ∈ charFilterCandidateSet w σ N U Δ,
        F_real w σ t₀ L U (2 * Real.pi * (k : ℝ) / (N : ℝ))| ≤ Δ := by
  have hthresh_pos : 0 < truncationThresholdReal a σ L Δ := by
    rw [truncationThresholdReal_def]
    exact mul_pos hL (Real.sqrt_pos.mpr (mul_pos_of_neg_of_neg (by linarith)
      (Real.log_neg (by positivity) (by linarith))))
  have h1 := prop_choice_U hσ (t₀ := t₀) hL hΔ0 hΔ8 hw hU
  have h3 := (prop_choice_N hσ hL hΔ0 hΔ8 hV hw hU ht₀ hN).2
  have h4 := prop_C hσ hw_pos t₀ L (one_le_of_le_practicalNLowerBound hL hΔ0 hΔ8 hV hN)
    (Nat.succ_le_of_lt (by exact_mod_cast hthresh_pos.trans_le hU)) hΔ0 ht₀
  rw [Quadrature.periodicTrapezoidalSumReal_def] at h3; rw [prop_fourier w hσ t₀ L U] at h1
  let P0 := (censusNullMeasure σ).real {x | t₀ < ∑ i, a i * (x i : ℝ)}
  let I0 := ∫ ζ in (-Real.pi)..Real.pi, F_real w σ t₀ L U ζ
  let QN := (2 * Real.pi / (N : ℝ)) * ∑ k ∈ Finset.Icc 1 N,
    F_real w σ t₀ L U (2 * Real.pi * (k : ℝ) / (N : ℝ))
  let QC := (2 * Real.pi / (N : ℝ)) * ∑ k ∈ charFilterCandidateSet w σ N U Δ,
    F_real w σ t₀ L U (2 * Real.pi * (k : ℝ) / (N : ℝ))
  rw [abs_sub_comm QN I0] at h3
  have htri := (abs_sub_le P0 I0 QC).trans (add_le_add le_rfl (abs_sub_le I0 QN QC))
  linarith

/-- **Multiplicity-grouped complete error guarantee (`thm:method`, `alg:char_filter`)**: when the
$m$ summands partition via `g : Fin m → ι` into groups of `r i ≥ 1` i.i.d.\ copies with shared
integer weight `wg (g j)` and noise scale `σg (g j)`, summing over `charFilterCandidateSetGrouped`
approximates $\mathbb{P}(\sum_j a_j X_j > t_0)$ within $\Delta$. -/
theorem thm_method_grouped {m : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    {a σ : Fin m → ℝ} {t₀ L Δ : ℝ} (hL : 0 < L) (hΔ0 : 0 < Δ) (hΔ8 : Δ < 8)
    (hV : 0 < ∑ i, a i ^ 2 * σ i ^ 2) {w : Fin m → ℕ} (hw : ∀ i, a i * L = (w i : ℝ))
    (g : Fin m → ι) {wg r : ι → ℕ} {σg : ι → ℝ} (hwg : ∀ j, w j = wg (g j))
    (hσg : ∀ j, σ j = σg (g j)) (hcard : ∀ i, (Finset.univ.filter fun j ↦ g j = i).card = r i)
    (hσg_pos : ∀ i, 0 < σg i) (hwg_pos : ∀ i, 0 < wg i) (hr : ∀ i, 1 ≤ r i)
    {U N : ℕ} (hU : truncationThresholdReal a σ L Δ ≤ (U : ℝ)) (ht₀ : -(U : ℝ) ≤ t₀ * L)
    (hN : practicalNLowerBound a σ L Δ U ≤ (N : ℝ)) :
    |(censusNullMeasure σ).real {x | t₀ < ∑ i, a i * (x i : ℝ)} -
      (2 * Real.pi / (N : ℝ)) * ∑ k ∈ charFilterCandidateSetGrouped wg r σg N U Δ,
        F_real w σ t₀ L U (2 * Real.pi * (k : ℝ) / (N : ℝ))| ≤ Δ := by
  have hσ : ∀ j, 0 < σ j := fun j ↦ hσg j ▸ hσg_pos (g j)
  have hthresh_pos : 0 < truncationThresholdReal a σ L Δ := by
    rw [truncationThresholdReal_def]
    exact mul_pos hL (Real.sqrt_pos.mpr (mul_pos_of_neg_of_neg (by linarith)
      (Real.log_neg (by positivity) (by linarith))))
  have h1 := prop_choice_U hσ (t₀ := t₀) hL hΔ0 hΔ8 hw hU
  have h3 := (prop_choice_N hσ hL hΔ0 hΔ8 hV hw hU ht₀ hN).2
  have h4 := prop_C_grouped hσg_pos hwg_pos hr t₀ L
    (one_le_of_le_practicalNLowerBound hL hΔ0 hΔ8 hV hN)
    (Nat.succ_le_of_lt (by exact_mod_cast hthresh_pos.trans_le hU)) hΔ0 ht₀
  dsimp only at h4
  simp_rw [← F_real_eq_grouped g hwg hσg hcard t₀ L U] at h4
  rw [Quadrature.periodicTrapezoidalSumReal_def] at h3; rw [prop_fourier w hσ t₀ L U] at h1
  let P0 := (censusNullMeasure σ).real {x | t₀ < ∑ i, a i * (x i : ℝ)}
  let I0 := ∫ ζ in (-Real.pi)..Real.pi, F_real w σ t₀ L U ζ
  let QN := (2 * Real.pi / (N : ℝ)) * ∑ k ∈ Finset.Icc 1 N,
    F_real w σ t₀ L U (2 * Real.pi * (k : ℝ) / (N : ℝ))
  let QC := (2 * Real.pi / (N : ℝ)) * ∑ k ∈ charFilterCandidateSetGrouped wg r σg N U Δ,
    F_real w σ t₀ L U (2 * Real.pi * (k : ℝ) / (N : ℝ))
  rw [abs_sub_comm QN I0] at h3
  have htri := (abs_sub_le P0 I0 QC).trans (add_le_add le_rfl (abs_sub_le I0 QN QC))
  linarith

private lemma map_neg_censusNullMeasure {m : ℕ} {σ : Fin m → ℝ} (hσ : ∀ i, 0 < σ i) :
    (censusNullMeasure σ).map (Neg.neg : (Fin m → ℤ) → (Fin m → ℤ)) = censusNullMeasure σ := by
  have (i : Fin m) := isProbabilityMeasure_discreteGaussianMeasure 0 (hσ i)
  rw [show censusNullMeasure σ = Measure.pi fun i ↦ discreteGaussianMeasure 0 (σ i) from rfl,
    show (Neg.neg : (Fin m → ℤ) → (Fin m → ℤ)) = fun x i ↦ -(x i) from rfl,
    Measure.pi_map_pi fun _ ↦ measurable_neg.aemeasurable]
  exact congrArg Measure.pi (funext fun i ↦ by simp [map_neg_discreteGaussianMeasure])

/-- **Reflection symmetry for negative thresholds (`eqn:conv`)**: for $\sigma_i > 0$,
$\mathbb{P}(\sum_i a_i X_i > t_0) = 1 - \mathbb{P}(\sum_i a_i X_i > -t_0) -
\mathbb{P}(\sum_i a_i X_i = -t_0)$, reducing $t_0 L < -U$ to positive thresholds. -/
theorem prob_weightedSum_gt_symm {m : ℕ} {σ : Fin m → ℝ} (hσ : ∀ i, 0 < σ i)
    (a : Fin m → ℝ) (t₀ : ℝ) :
    (censusNullMeasure σ).real {x | t₀ < ∑ i, a i * (x i : ℝ)} =
      1 - (censusNullMeasure σ).real {x | -t₀ < ∑ i, a i * (x i : ℝ)} -
        (censusNullMeasure σ).real {x | ∑ i, a i * (x i : ℝ) = -t₀} := by
  have : IsProbabilityMeasure (censusNullMeasure σ) := by
    rw [show censusNullMeasure σ = Measure.pi fun i ↦ discreteGaussianMeasure 0 (σ i) from rfl]
    have (i : Fin m) := isProbabilityMeasure_discreteGaussianMeasure 0 (hσ i); infer_instance
  let S : (Fin m → ℤ) → ℝ := fun x ↦ ∑ i, a i * (x i : ℝ)
  have hsymm : (censusNullMeasure σ).real {x | t₀ < S x} =
      1 - (censusNullMeasure σ).real {x | -t₀ ≤ S x} := by
    conv_lhs => rw [← map_neg_censusNullMeasure hσ]
    rw [map_measureReal_apply measurable_neg MeasurableSet.of_discrete,
      show (Neg.neg : (Fin m → ℤ) → (Fin m → ℤ)) ⁻¹' {x | t₀ < S x} = {x | -t₀ ≤ S x}ᶜ from by
        ext x; simp [S, lt_neg], measureReal_compl MeasurableSet.of_discrete, probReal_univ]
  rw [hsymm, show {x | -t₀ ≤ S x} = {x | -t₀ < S x} ∪ {x | S x = -t₀} from by
      ext x; simp [le_iff_lt_or_eq, eq_comm],
    measureReal_union (Set.disjoint_left.mpr fun _ hx1 hx2 ↦ by simp at hx1 hx2; linarith)
      MeasurableSet.of_discrete]; ring

end Papers.arxiv_2606_29835

end
