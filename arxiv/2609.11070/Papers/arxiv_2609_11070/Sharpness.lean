module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nicolas Robles, "Effective estimates for
   exponential sums with multiplicative coefficients", arXiv:2609.11070v1,
   https://arxiv.org/abs/2609.11070v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_11070.Defs

import PaperLib.Analysis.SpecialFunctions.FresnelTransition
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Sharpness of the Displacement Exponent via Stationary Phase

Sharpness of the displacement exponent $B^{-1/2}$ in the effective exponential-sum bound for
multiplicative functions under standard Lean axioms, formalizing Section 8 of Nicolas Robles,
*Effective estimates for exponential sums with multiplicative coefficients* (`arXiv:2609.11070`):

- The completely multiplicative unimodular family $f_N(n) = n^{-i\pi \log N}$ (`sharpnessCoeff`)
  in $\mathcal{F}_1$ (`isMontgomeryVaughanClass_one_sharpnessCoeff`) and the displacement phase
  $\alpha_N = (\log N)/N$ (`sharpnessPhase`), together with verification of the rational
  approximation conditions around $0/1$ (`sharpness_approx_hypotheses`).
- Quantitative stationary-phase expansion (`exists_sharpness_expSum_sub_asymptotic_le`) of
  $S_{f_N}(N, (\log N)/N)$ with main term
  $\frac{N}{\sqrt{2 \log N}} \exp(i((\log N)(\pi + \pi \log 2) - \pi (\log N)^2 + \pi/4))$ and
  error $O(N/\log N + (\log N)^2 + 1)$, yielding the asymptotic equivalence
  $|S_{f_N}(N, (\log N)/N)| \sim N / \sqrt{2 \log N}$ (`tendsto_norm_sharpness_expSum_div_atTop`).
- Uniform refutation of any stronger displacement exponent $B^{-1/2 - \varepsilon}$
  ($\varepsilon > 0$) over $\mathcal{F}_A$ ($A \ge 1$), even when $r = 1$
  (`not_exists_stronger_displacement_exponent_r_eq_one`,
  `not_exists_stronger_displacement_exponent`, `not_exists_stronger_displacement_exponent_sqrt`).

## Main declarations

- `Papers.«arxiv-2609.11070».sharpnessPhase`, `Papers.«arxiv-2609.11070».sharpnessCoeff`
- `Papers.«arxiv-2609.11070».isMultiplicativeOnPos_sharpnessCoeff`,
  `Papers.«arxiv-2609.11070».isMontgomeryVaughanClass_one_sharpnessCoeff`
- `Papers.«arxiv-2609.11070».sharpness_approx_hypotheses`,
  `Papers.«arxiv-2609.11070».eventually_one_le_div_log_cube`,
  `Papers.«arxiv-2609.11070».one_le_div_log_cube_of_le`
- `Papers.«arxiv-2609.11070».exists_sharpness_expSum_sub_asymptotic_le`,
  `Papers.«arxiv-2609.11070».tendsto_norm_sharpness_expSum_div_atTop`
- `Papers.«arxiv-2609.11070».not_exists_stronger_displacement_exponent_r_eq_one`,
  `Papers.«arxiv-2609.11070».not_exists_stronger_displacement_exponent`,
  `Papers.«arxiv-2609.11070».not_exists_stronger_displacement_exponent_sqrt`

## Source correspondence

`mv_bachman_exp_sum.tex`:
- `\label{sec:sharpness}`, `\label{prop:sharpness}`: `sharpnessPhase`, `sharpnessPhase_def`,
  `sharpnessCoeff`, `sharpnessCoeff_def`, `norm_sharpnessCoeff`, `sharpnessCoeff_mul`,
  `isMultiplicativeOnPos_sharpnessCoeff`, `isMontgomeryVaughanClass_one_sharpnessCoeff`,
  `tendsto_div_log_cube_atTop`, `eventually_one_le_div_log_cube`, `one_le_div_log_cube_of_le`,
  `sharpness_approx_hypotheses`, `not_exists_stronger_displacement_exponent_r_eq_one`,
  `not_exists_stronger_displacement_exponent`, `not_exists_stronger_displacement_exponent_sqrt`.
- `\label{eq:sharpness-expansion}`, `\label{eq:sharpness}`:
  `exists_sharpness_expSum_sub_asymptotic_le`, `tendsto_norm_sharpness_expSum_div_atTop`.

-/

public section

namespace Papers.arxiv_2609_11070

open scoped Finset

/-! ### Sharpness family $f_N(n) = n^{-i\pi \log N}$ and phase $\alpha_N = (\log N)/N$ -/

/-- The displacement phase $\alpha_N = (\log N) / N$ of the stationary-phase sharpness family. -/
noncomputable def sharpnessPhase (N : ℕ) : ℝ :=
  Real.log (N : ℝ) / (N : ℝ)

/-- Definitional equality for `sharpnessPhase`. -/
theorem sharpnessPhase_def (N : ℕ) : sharpnessPhase N = Real.log (N : ℝ) / (N : ℝ) := by rfl

/-- Evaluation of `sharpnessPhase` at $0$. -/
@[simp, grind =]
theorem sharpnessPhase_zero : sharpnessPhase 0 = 0 := by simp [sharpnessPhase]

/-- Evaluation of `sharpnessPhase` at $1$. -/
@[simp, grind =]
theorem sharpnessPhase_one : sharpnessPhase 1 = 0 := by simp [sharpnessPhase]

/-- Nonnegativity of `sharpnessPhase N` for every $N \in \mathbb{N}$. -/
theorem sharpnessPhase_nonneg (N : ℕ) : 0 ≤ sharpnessPhase N := by
  rcases eq_or_ne N 0 with rfl | hN
  · simp
  · exact div_nonneg (Real.log_nonneg (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hN))
      (by positivity)

/-- Strict positivity of `sharpnessPhase N` for $N \ge 2$. -/
theorem sharpnessPhase_pos {N : ℕ} (hN : 2 ≤ N) : 0 < sharpnessPhase N :=
  div_pos (Real.log_pos (by exact_mod_cast (by omega : 1 < N))) (by positivity)

/-- The completely multiplicative unimodular coefficient family $f_N(n) = n^{-i\pi \log N}$ for
$n \ge 1$ (and $0$ at $n = 0$). -/
noncomputable def sharpnessCoeff (N n : ℕ) : ℂ :=
  if n = 0 then 0 else ((n : ℂ)) ^ (-Complex.I * Real.pi * (Real.log (N : ℝ) : ℂ))

/-- Definitional equality for `sharpnessCoeff`. -/
theorem sharpnessCoeff_def (N n : ℕ) :
    sharpnessCoeff N n =
      if n = 0 then 0 else ((n : ℂ)) ^ (-Complex.I * Real.pi * (Real.log (N : ℝ) : ℂ)) := by rfl

/-- Evaluation of `sharpnessCoeff` at $n = 0$. -/
@[simp, grind =]
theorem sharpnessCoeff_zero (N : ℕ) : sharpnessCoeff N 0 = 0 := by simp [sharpnessCoeff]

/-- Evaluation of `sharpnessCoeff` at $n = 1$. -/
@[simp, grind =]
theorem sharpnessCoeff_one (N : ℕ) : sharpnessCoeff N 1 = 1 := by simp [sharpnessCoeff]

/-- Formula for `sharpnessCoeff N n` on positive integers $n \ge 1$. -/
theorem sharpnessCoeff_of_pos (N : ℕ) {n : ℕ} (hn : 1 ≤ n) :
    sharpnessCoeff N n = ((n : ℂ)) ^ (-Complex.I * Real.pi * (Real.log (N : ℝ) : ℂ)) :=
  ite_eq_right_iff.mpr fun h ↦ absurd h (by omega)

/-- Exponential representation $f_N(n) = \exp(-i\pi (\log N)(\log n))$ for $n \ge 1$. -/
theorem sharpnessCoeff_eq_exp (N : ℕ) {n : ℕ} (hn : 1 ≤ n) :
    sharpnessCoeff N n =
      Complex.exp (-Complex.I * ((Real.pi * Real.log (N : ℝ) * Real.log (n : ℝ) : ℝ) : ℂ)) := by
  rw [sharpnessCoeff_of_pos N hn, Complex.cpow_def_of_ne_zero (Nat.cast_ne_zero.mpr (by omega)),
    show (n : ℂ) = ((n : ℝ) : ℂ) by norm_cast, ← Complex.ofReal_log (by positivity)]
  congr 1; push_cast; ring

/-- Every positive-index value $f_N(n)$ ($n \ge 1$) has modulus $1$. -/
theorem norm_sharpnessCoeff (N : ℕ) {n : ℕ} (hn : 1 ≤ n) : ‖sharpnessCoeff N n‖ = 1 := by
  rw [sharpnessCoeff_of_pos N hn, show (n : ℂ) = ((n : ℝ) : ℂ) by norm_cast,
    Complex.norm_cpow_eq_rpow_re_of_pos (by exact_mod_cast hn)]
  have hre : (-Complex.I * (Real.pi : ℂ) * (Real.log (N : ℝ) : ℂ)).re = 0 := by
    simp only [Complex.mul_re, Complex.mul_im, Complex.neg_re, Complex.neg_im,
      Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im,
      mul_zero, zero_mul, sub_zero, neg_zero]
  rw [hre, Real.rpow_zero]

/-- Complete multiplicativity $f_N(mn) = f_N(m) f_N(n)$ for all $m, n \ge 1$. -/
theorem sharpnessCoeff_mul (N : ℕ) {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) :
    sharpnessCoeff N (m * n) = sharpnessCoeff N m * sharpnessCoeff N n := by
  rw [sharpnessCoeff_eq_exp N (Nat.mul_pos hm hn), sharpnessCoeff_eq_exp N hm,
    sharpnessCoeff_eq_exp N hn, ← Complex.exp_add, Nat.cast_mul,
    Real.log_mul (Nat.cast_ne_zero.mpr (by omega)) (Nat.cast_ne_zero.mpr (by omega))]
  congr 1; push_cast; ring

/-- Multiplicativity of `sharpnessCoeff N` on positive integers. -/
theorem isMultiplicativeOnPos_sharpnessCoeff (N : ℕ) :
    IsMultiplicativeOnPos (sharpnessCoeff N) :=
  isMultiplicativeOnPos_iff_pos.mpr ⟨sharpnessCoeff_one N,
    fun _ _ hm hn _ ↦ sharpnessCoeff_mul N hm hn⟩

/-- Membership $f_N \in \mathcal{F}_1$ for every $N \in \mathbb{N}$. -/
theorem isMontgomeryVaughanClass_one_sharpnessCoeff (N : ℕ) :
    IsMontgomeryVaughanClass 1 (sharpnessCoeff N) :=
  isMontgomeryVaughanClass_of_norm_le_one (isMultiplicativeOnPos_sharpnessCoeff N)
    (fun _ hn ↦ (norm_sharpnessCoeff N hn).le)

/-! ### Auxiliary rational approximation $0/1$ -/

private lemma le_of_hasDerivAt_nonneg (f f' : ℝ → ℝ) {a b : ℝ} (hab : a ≤ b)
    (hd : ∀ x ∈ Set.Icc a b, HasDerivAt f (f' x) x) (hf' : ContinuousOn f' (Set.Icc a b))
    (hnn : ∀ x ∈ Set.Icc a b, 0 ≤ f' x) : f a ≤ f b := by
  have huIcc : Set.uIcc a b = Set.Icc a b := Set.uIcc_of_le hab
  have hsub := intervalIntegral.integral_eq_sub_of_hasDerivAt (huIcc ▸ hd)
    (huIcc ▸ hf').intervalIntegrable
  linarith [intervalIntegral.integral_nonneg (μ := MeasureTheory.volume) hab hnn]

private lemma hasDerivAt_ofReal_comp {f : ℝ → ℝ} {f' x : ℝ} (h : HasDerivAt f f' x) :
    HasDerivAt (fun t : ℝ ↦ (f t : ℂ)) (f' : ℂ) x := by
  simpa [Function.comp_def, Complex.real_smul] using
    (Complex.ofRealCLM.hasDerivAt (x := f x)).scomp x h

private lemma one_lt_log_of_three_le {N : ℕ} (hN : 3 ≤ N) : 1 < Real.log (N : ℝ) := by
  have hexp : Real.exp 1 < (N : ℝ) := by
    linarith [Real.exp_one_lt_d9, (show (3 : ℝ) ≤ (N : ℝ) by exact_mod_cast hN)]
  simpa using Real.log_lt_log (Real.exp_pos 1) hexp

private lemma isLittleO_log_cube_id :
    (fun x : ℝ ↦ Real.log x ^ 3) =o[Filter.atTop] (fun x : ℝ ↦ x) := by
  have hlog : (fun x : ℝ ↦ Real.log x) =o[Filter.atTop] (fun x : ℝ ↦ x ^ ((1 : ℝ) / 3)) :=
    isLittleO_log_rpow_atTop (by norm_num)
  refine (hlog.pow (by decide : 0 < 3)).congr' Filter.EventuallyEq.rfl ?_
  filter_upwards [Filter.eventually_ge_atTop (0 : ℝ)] with x hx
  rw [← Real.rpow_natCast, ← Real.rpow_mul hx]; norm_num

/-- Divergence $N / (\log N)^3 \to \infty$ as $N \to \infty$. -/
theorem tendsto_div_log_cube_atTop :
    Filter.Tendsto (fun N : ℕ ↦ (N : ℝ) / Real.log (N : ℝ) ^ 3) Filter.atTop Filter.atTop := by
  have hinv : Filter.Tendsto (fun x : ℝ ↦ (Real.log x ^ 3 / x)⁻¹) Filter.atTop Filter.atTop := by
    refine Filter.Tendsto.inv_tendsto_nhdsGT_zero (tendsto_nhdsWithin_iff.mpr
      ⟨isLittleO_log_cube_id.tendsto_div_nhds_zero, ?_⟩)
    filter_upwards [Filter.eventually_gt_atTop (1 : ℝ)] with x hx
    exact Set.mem_Ioi.mpr (div_pos (pow_pos (Real.log_pos hx) 3) (by positivity))
  exact (hinv.congr fun x ↦ inv_div (Real.log x ^ 3) x).comp tendsto_natCast_atTop_atTop

/-- For all sufficiently large $N$, the major-arc scale $Q_0 = N / (\log N)^3$ satisfies
$1 \le Q_0$. -/
theorem eventually_one_le_div_log_cube :
    ∀ᶠ N : ℕ in Filter.atTop, 1 ≤ (N : ℝ) / Real.log (N : ℝ) ^ 3 :=
  tendsto_div_log_cube_atTop.eventually_ge_atTop 1

/-- Explicit threshold: for every integer $N \ge 256$, $1 \le N / (\log N)^3$. -/
theorem one_le_div_log_cube_of_le {N : ℕ} (hN : 256 ≤ N) :
    1 ≤ (N : ℝ) / Real.log (N : ℝ) ^ 3 := by
  have hNx : (256 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hcube_ge : ∀ c x : ℝ, 0 ≤ c → c ^ 3 ≤ x → c ≤ x ^ ((1 : ℝ) / 3) := fun c x hc hcx ↦ by
    by_contra! hlt
    have hx0 : 0 ≤ x := (pow_nonneg hc 3).trans hcx
    have h1 : (x ^ ((1 : ℝ) / 3)) ^ 3 < c ^ 3 :=
      pow_lt_pow_left₀ hlt (Real.rpow_nonneg hx0 _) (by decide)
    rw [← Real.rpow_natCast, ← Real.rpow_mul hx0] at h1; norm_num at h1; linarith
  have h256 : Real.log (256 : ℝ) ≤ (256 : ℝ) ^ ((1 : ℝ) / 3) := by
    have hlog256 : Real.log (256 : ℝ) < 6 := by
      rw [show (256 : ℝ) = (2 : ℝ) ^ 8 by norm_num, Real.log_pow]
      have h2 := Real.log_two_lt_d9; norm_num at h2 ⊢; linarith
    exact hlog256.le.trans (hcube_ge 6 256 (by norm_num) (by norm_num))
  have hg_le : (256 : ℝ) ^ ((1 : ℝ) / 3) - Real.log (256 : ℝ) ≤
      (N : ℝ) ^ ((1 : ℝ) / 3) - Real.log (N : ℝ) := by
    refine le_of_hasDerivAt_nonneg (fun t ↦ t ^ ((1 : ℝ) / 3) - Real.log t)
      (fun t ↦ ((1 : ℝ) / 3) * t ^ (-(2 : ℝ) / 3) - t⁻¹) hNx (fun t ht ↦ ?_) ?_ (fun t ht ↦ ?_)
    · have ht0 : (0 : ℝ) < t := by linarith [ht.1]
      exact ((Real.hasDerivAt_rpow_const (p := (1 : ℝ) / 3) (Or.inl ht0.ne')).congr_deriv
        (by norm_num)).sub (Real.hasDerivAt_log ht0.ne')
    · exact (continuousOn_const.mul (continuousOn_id.rpow_const
        fun t ht ↦ Or.inl (by dsimp; linarith [ht.1]))).sub
        (continuousOn_id.inv₀ fun t ht ↦ by dsimp; linarith [ht.1])
    · have ht0 : (0 : ℝ) < t := by linarith [ht.1]
      have h3 := hcube_ge 3 t (by norm_num) (by norm_num; linarith [ht.1])
      have hprod : t ^ (-(2 : ℝ) / 3) * t = t ^ ((1 : ℝ) / 3) := by
        rw [mul_comm, ← Real.rpow_one_add' ht0.le (by norm_num)]; norm_num
      rw [sub_nonneg, inv_eq_one_div, div_le_iff₀ ht0, mul_assoc, hprod]; linarith
  have hlogN : Real.log (N : ℝ) ≤ (N : ℝ) ^ ((1 : ℝ) / 3) := by linarith
  have hlog0 : 0 < Real.log (N : ℝ) := Real.log_pos (by linarith)
  have hcube : Real.log (N : ℝ) ^ 3 ≤ (N : ℝ) := by
    refine (pow_le_pow_left₀ hlog0.le hlogN 3).trans_eq ?_
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; norm_num
  exact (one_le_div (pow_pos hlog0 3)).mpr hcube

/-- For $N \ge 3$, the displacement scale $\max(1, N |\alpha_N|)$ equals $\log N$. -/
theorem max_one_mul_abs_sharpnessPhase {N : ℕ} (hN : 3 ≤ N) :
    max 1 ((N : ℝ) * |sharpnessPhase N|) = Real.log (N : ℝ) := by
  have hN0 : (N : ℝ) ≠ 0 := by positivity
  rw [abs_of_nonneg (sharpnessPhase_nonneg N), sharpnessPhase_def, mul_div_cancel₀ _ hN0]
  exact max_eq_right (one_lt_log_of_three_le hN).le

/-- For $N \ge 3$, $|\alpha_N| \le 1 / (N / (\log N)^3)$. -/
theorem abs_sharpnessPhase_le_inv_div_log_cube {N : ℕ} (hN : 3 ≤ N) :
    |sharpnessPhase N| ≤ 1 / ((N : ℝ) / Real.log (N : ℝ) ^ 3) := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hlog1 : 1 ≤ Real.log (N : ℝ) := (one_lt_log_of_three_le hN).le
  rw [abs_of_nonneg (sharpnessPhase_nonneg N), sharpnessPhase_def, one_div_div]
  exact div_le_div_of_nonneg_right (by nlinarith [sq_nonneg (Real.log (N : ℝ) - 1)]) hN_pos.le

/-- Verification of the major-arc rational approximation conditions around $a/r = 0/1$ for
$\alpha_N = (\log N)/N$ whenever $N \ge 3$ and $1 \le N / (\log N)^3$. -/
theorem sharpness_approx_hypotheses {N : ℕ} (hN : 3 ≤ N)
    (hQ0 : 1 ≤ (N : ℝ) / Real.log (N : ℝ) ^ 3) :
    IsCoprime (0 : ℤ) ((1 : ℕ) : ℤ) ∧
      (1 : ℝ) ≤ (N : ℝ) / Real.log (N : ℝ) ^ 3 ∧
      ((0 : ℤ) : ℝ) / ((1 : ℕ) : ℝ) + sharpnessPhase N = sharpnessPhase N ∧
      |sharpnessPhase N| ≤ 1 / (((1 : ℕ) : ℝ) * ((N : ℝ) / Real.log (N : ℝ) ^ 3)) ∧
      max 1 ((N : ℝ) * |sharpnessPhase N|) = Real.log (N : ℝ) :=
  ⟨isCoprime_zero_left.mpr isUnit_one, hQ0, by simp,
    by simpa using abs_sharpnessPhase_le_inv_div_log_cube hN,
    max_one_mul_abs_sharpnessPhase hN⟩

/-! ### Stationary-phase analysis of $\int_{1/N}^1 \exp(i B \psi(u))\,du$ -/

private noncomputable def psiPhase (u : ℝ) : ℝ := 2 * Real.pi * u - Real.pi * Real.log u
private noncomputable def psiDeriv (u : ℝ) : ℝ := Real.pi * (2 - u⁻¹)
private noncomputable def psiSecondDeriv (u : ℝ) : ℝ := Real.pi / u ^ 2

private lemma psiPhase_half : psiPhase (1 / 2) = Real.pi + Real.pi * Real.log 2 := by
  dsimp [psiPhase]; rw [show (1 / 2 : ℝ) = (2 : ℝ)⁻¹ by norm_num, Real.log_inv]; ring

private lemma hasDerivAt_psiPhase {u : ℝ} (hu : 0 < u) :
    HasDerivAt psiPhase (psiDeriv u) u :=
  (((hasDerivAt_id u).const_mul (2 * Real.pi)).sub
    ((Real.hasDerivAt_log hu.ne').const_mul Real.pi)).congr_deriv (by dsimp [psiDeriv]; ring)

private lemma hasDerivAt_psiDeriv {u : ℝ} (hu : 0 < u) :
    HasDerivAt psiDeriv (psiSecondDeriv u) u :=
  (((hasDerivAt_const u (2 : ℝ)).sub (hasDerivAt_inv hu.ne')).const_mul Real.pi).congr_deriv
    (by dsimp [psiSecondDeriv]; ring)

private lemma continuousOn_exp_psi_sub (B c : ℝ) {a b : ℝ} (ha : 0 < a) :
    ContinuousOn (fun u : ℝ ↦ Complex.exp (Complex.I * ((B * (psiPhase u - c) : ℝ) : ℂ)))
      (Set.Icc a b) :=
  Complex.continuous_exp.comp_continuousOn (continuousOn_const.mul
    (Complex.continuous_ofReal.comp_continuousOn (continuousOn_const.mul
      (((continuousOn_const.mul (continuousOn_id' (Set.Icc a b))).sub (continuousOn_const.mul
        ((continuousOn_id' (Set.Icc a b)).log fun _ hu ↦ (ha.trans_le hu.1).ne'))).sub
          continuousOn_const))))

private noncomputable def phiLogQuad (t : ℝ) : ℝ := 2 * (t - Real.log (1 + t))

private lemma hasDerivAt_phiLogQuad {t : ℝ} (ht : -1 < t) :
    HasDerivAt phiLogQuad (2 * t / (1 + t)) t := by
  have ht0 : 1 + t ≠ 0 := by linarith
  refine (((hasDerivAt_id t).sub (((hasDerivAt_id t).const_add 1).log ht0)).const_mul 2
    |>.congr_deriv ?_)
  dsimp [id]; field_simp [ht0]; ring

private lemma phiLogQuad_mono_aux {a b : ℝ} (hab : a ≤ b) (ha : -1 / 2 ≤ a) :
    (phiLogQuad a - a ^ 2 / (1 + a) ≤ phiLogQuad b - b ^ 2 / (1 + b)) ∧
      (a ^ 2 - phiLogQuad a ≤ b ^ 2 - phiLogQuad b) := by
  constructor
  · refine le_of_hasDerivAt_nonneg (fun s ↦ phiLogQuad s - s ^ 2 / (1 + s))
      (fun s ↦ s ^ 2 / (1 + s) ^ 2) hab (fun s hs ↦ ?_) ?_
      (fun s _ ↦ div_nonneg (sq_nonneg s) (sq_nonneg (1 + s)))
    · have hs1 : 1 + s ≠ 0 := by linarith [ha, hs.1]
      have hd_sq : HasDerivAt (fun r : ℝ ↦ r ^ 2) (2 * s) s := by simpa using hasDerivAt_pow 2 s
      have hd_rat := hd_sq.div ((hasDerivAt_id s).const_add 1) hs1
      refine ((hasDerivAt_phiLogQuad (by linarith [ha, hs.1])).sub hd_rat).congr_deriv ?_
      dsimp [id]; field_simp [hs1]; ring
    · exact ContinuousOn.div (continuousOn_pow 2)
        ((continuousOn_const.add continuousOn_id).pow 2)
        (fun s hs ↦ pow_ne_zero 2 (by linarith [ha, hs.1]))
  · refine le_of_hasDerivAt_nonneg (fun s ↦ s ^ 2 - phiLogQuad s)
      (fun s ↦ 2 * s ^ 2 / (1 + s)) hab (fun s hs ↦ ?_) ?_
      (fun s hs ↦ div_nonneg (by positivity) (by linarith [ha, hs.1]))
    · have hs1 : 1 + s ≠ 0 := by linarith [ha, hs.1]
      have hd_sq : HasDerivAt (fun r : ℝ ↦ r ^ 2) (2 * s) s := by simpa using hasDerivAt_pow 2 s
      refine (hd_sq.sub (hasDerivAt_phiLogQuad (by linarith [ha, hs.1]))).congr_deriv ?_
      field_simp [hs1]; ring
    · exact ContinuousOn.div (continuousOn_const.mul (continuousOn_pow 2))
        (continuousOn_const.add continuousOn_id) (fun s hs ↦ by linarith [ha, hs.1])

private lemma phiLogQuad_nonneg_bounds {t : ℝ} (ht0 : 0 ≤ t) :
    t ^ 2 / (1 + t) ≤ phiLogQuad t ∧ phiLogQuad t ≤ t ^ 2 := by
  obtain ⟨h1, h2⟩ := phiLogQuad_mono_aux ht0 (by norm_num)
  have hz : phiLogQuad 0 = 0 := by simp [phiLogQuad]
  rw [hz] at h1 h2; norm_num at h1 h2; exact ⟨by linarith, by linarith⟩

private lemma phiLogQuad_nonpos_bounds {t : ℝ} (ht0 : -1 / 2 ≤ t) (ht1 : t ≤ 0) :
    t ^ 2 ≤ phiLogQuad t ∧ phiLogQuad t ≤ t ^ 2 / (1 + t) := by
  obtain ⟨h1, h2⟩ := phiLogQuad_mono_aux ht1 ht0
  have hz : phiLogQuad 0 = 0 := by simp [phiLogQuad]
  rw [hz] at h1 h2; norm_num at h1 h2; exact ⟨by linarith, by linarith⟩

private lemma rpow_two_thirds_le_linear {s : ℝ} (hs : -1 / 2 ≤ s) :
    (1 + s) ^ ((2 : ℝ) / 3) ≤ 1 + (2 / 3 : ℝ) * s := by
  have hs_pos : 0 < 1 + s := by linarith
  set a : ℝ := (1 + s) ^ ((2 : ℝ) / 3)
  set b : ℝ := 1 + (2 / 3 : ℝ) * s
  have hb0 : 0 ≤ b := by dsimp [b]; linarith
  have ha3 : a ^ 3 = (1 + s) ^ 2 := by
    dsimp [a]; rw [← Real.rpow_natCast, ← Real.rpow_mul hs_pos.le, ← Real.rpow_natCast]; norm_num
  have hnn : 0 ≤ b ^ 3 - a ^ 3 := by
    rw [show b ^ 3 - a ^ 3 = s ^ 2 * (9 + 8 * s) / 27 by rw [ha3]; dsimp [b]; ring]
    exact div_nonneg (mul_nonneg (sq_nonneg s) (by linarith)) (by positivity)
  by_contra! hlt
  linarith [pow_lt_pow_left₀ hlt hb0 (by decide : 3 ≠ 0)]

private lemma phiLogQuad_cube_mul_sq_le {t : ℝ} (ht : t ∈ Set.Icc (-1 / 2 : ℝ) (1 / 2)) :
    (1 + t) ^ 2 * phiLogQuad t ^ 3 ≤ t ^ 6 := by
  let h : ℝ → ℝ := fun s ↦ s ^ 2 * (1 + s) ^ (-(2 : ℝ) / 3) - phiLogQuad s
  let h' : ℝ → ℝ := fun s ↦
    2 * s * (1 + s) ^ (-(5 : ℝ) / 3) * (1 + (2 / 3 : ℝ) * s - (1 + s) ^ ((2 : ℝ) / 3))
  have hd_h : ∀ s ∈ Set.Icc (-1 / 2 : ℝ) (1 / 2), HasDerivAt h (h' s) s := by
    intro s hs
    have hs_pos : 0 < 1 + s := by linarith [hs.1]
    have hd_rpow : HasDerivAt (fun r : ℝ ↦ (1 + r) ^ (-(2 : ℝ) / 3))
        ((-(2 : ℝ) / 3) * (1 + s) ^ (-(5 : ℝ) / 3)) s :=
      (((hasDerivAt_id s).const_add 1).rpow_const (p := -(2 : ℝ) / 3)
        (Or.inl hs_pos.ne')).congr_deriv (by norm_num)
    have hd_sq : HasDerivAt (fun r : ℝ ↦ r ^ 2) (2 * s) s := by simpa using hasDerivAt_pow 2 s
    refine ((hd_sq.mul hd_rpow).sub (hasDerivAt_phiLogQuad (by linarith [hs.1]))).congr_deriv ?_
    dsimp [h']
    have hr1 : (1 + s) ^ (-(2 : ℝ) / 3) = (1 + s) * (1 + s) ^ (-(5 : ℝ) / 3) := by
      rw [← Real.rpow_one_add' hs_pos.le (by norm_num)]; norm_num
    have hr2 : 2 * s / (1 + s) =
        2 * s * (1 + s) ^ ((2 : ℝ) / 3) * (1 + s) ^ (-(5 : ℝ) / 3) := by
      rw [mul_assoc, ← Real.rpow_add hs_pos, show (2 : ℝ) / 3 + -(5 : ℝ) / 3 = -1 by norm_num,
        Real.rpow_neg_one, div_eq_mul_inv]
    rw [hr1, hr2]; ring
  have hcont_h' : ContinuousOn h' (Set.Icc (-1 / 2 : ℝ) (1 / 2)) :=
    ((continuousOn_const.mul continuousOn_id).mul
      ((continuousOn_const.add continuousOn_id).rpow_const
        fun s hs ↦ Or.inl (by dsimp; linarith [hs.1]))).mul
      ((continuousOn_const.add (continuousOn_const.mul continuousOn_id)).sub
        ((continuousOn_const.add continuousOn_id).rpow_const
          fun s hs ↦ Or.inl (by dsimp; linarith [hs.1])))
  have hh_nonneg : 0 ≤ h t := by
    rcases le_or_gt 0 t with ht0 | ht0
    · have h0 := le_of_hasDerivAt_nonneg h h' ht0
        (fun s hs ↦ hd_h s ⟨by linarith [hs.1], hs.2.trans ht.2⟩)
        (hcont_h'.mono fun s hs ↦ ⟨by linarith [hs.1], hs.2.trans ht.2⟩) (fun s hs ↦
          mul_nonneg (mul_nonneg (mul_nonneg (by positivity) hs.1)
            (Real.rpow_nonneg (by linarith [hs.1]) _))
            (sub_nonneg.mpr (rpow_two_thirds_le_linear (by linarith [hs.1]))))
      dsimp [h, phiLogQuad] at h0 ⊢; norm_num at h0; linarith
    · have h0 := le_of_hasDerivAt_nonneg (-h) (-h') ht0.le
        (fun s hs ↦ (hd_h s ⟨ht.1.trans hs.1, by linarith [hs.2]⟩).neg)
        (hcont_h'.neg.mono fun s hs ↦ ⟨ht.1.trans hs.1, by linarith [hs.2]⟩) (fun s hs ↦ by
          dsimp [h']
          have hp1 : 0 ≤ (1 + s) ^ (-(5 : ℝ) / 3) := Real.rpow_nonneg (by linarith [ht.1, hs.1]) _
          have hp2 := sub_nonneg.mpr (rpow_two_thirds_le_linear (ht.1.trans hs.1))
          nlinarith [mul_nonpos_of_nonpos_of_nonneg (by linarith [hs.2] : 2 * s ≤ 0)
            (mul_nonneg hp1 hp2)])
      dsimp [h, phiLogQuad] at h0 ⊢; norm_num at h0; linarith
  have hphi_le : phiLogQuad t ≤ t ^ 2 * (1 + t) ^ (-(2 : ℝ) / 3) := by
    dsimp [h] at hh_nonneg; linarith
  have hphi_nn : 0 ≤ phiLogQuad t := by
    rcases le_or_gt 0 t with ht0 | ht0
    · exact (div_nonneg (sq_nonneg t) (by linarith [ht.1])).trans (phiLogQuad_nonneg_bounds ht0).1
    · exact (sq_nonneg t).trans (phiLogQuad_nonpos_bounds ht.1 ht0.le).1
  have ht1_pos : 0 < 1 + t := by linarith [ht.1]
  calc (1 + t) ^ 2 * phiLogQuad t ^ 3
      ≤ (1 + t) ^ 2 * (t ^ 2 * (1 + t) ^ (-(2 : ℝ) / 3)) ^ 3 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hphi_nn hphi_le 3) (sq_nonneg _)
    _ = t ^ 6 * ((1 + t) ^ 2 * ((1 + t) ^ (-(2 : ℝ) / 3)) ^ 3) := by ring
    _ = t ^ 6 := by
        rw [← Real.rpow_natCast (1 + t) 2, ← Real.rpow_natCast _ 3, ← Real.rpow_mul ht1_pos.le,
          ← Real.rpow_add ht1_pos]
        norm_num

private lemma norm_integral_exp_psi_outer_le {B a b : ℝ} (hB : 0 < B) (ha : 0 < a) (hab : a ≤ b)
    (hpsi : ∀ u ∈ Set.Icc a b, psiDeriv u ≠ 0) :
    ‖∫ u in a..b, Complex.exp (Complex.I * ((B * psiPhase u : ℝ) : ℂ))‖ ≤
      2 / (B * |psiDeriv a|) + 2 / (B * |psiDeriv b|) := by
  have huIcc : Set.uIcc a b = Set.Icc a b := Set.uIcc_of_le hab
  let e : ℝ → ℂ := fun u ↦ Complex.exp (Complex.I * ((B * psiPhase u : ℝ) : ℂ))
  let F : ℝ → ℂ := fun u ↦ e u / (Complex.I * ((B * psiDeriv u : ℝ) : ℂ))
  let R : ℝ → ℂ := fun u ↦
    (((psiSecondDeriv u / (B * psiDeriv u ^ 2) : ℝ) : ℂ) / Complex.I) * e u
  have hd_F : ∀ u ∈ Set.Icc a b, HasDerivAt F (e u - R u) u := by
    intro u hu
    have harg := (hasDerivAt_ofReal_comp
      ((hasDerivAt_psiPhase (ha.trans_le hu.1)).const_mul B)).const_mul Complex.I
    have hd_e := harg.cexp.congr_deriv (by ring :
      Complex.exp (Complex.I * ((B * psiPhase u : ℝ) : ℂ)) *
        (Complex.I * ((B * psiDeriv u : ℝ) : ℂ)) =
      Complex.I * ((B * psiDeriv u : ℝ) : ℂ) * e u)
    have hden_ne : Complex.I * ((B * psiDeriv u : ℝ) : ℂ) ≠ 0 :=
      mul_ne_zero Complex.I_ne_zero
        (Complex.ofReal_ne_zero.mpr (mul_ne_zero hB.ne' (hpsi u hu)))
    have hd_den := (hasDerivAt_ofReal_comp
      ((hasDerivAt_psiDeriv (ha.trans_le hu.1)).const_mul B)).const_mul Complex.I
    refine (hd_e.div hd_den hden_ne).congr_deriv ?_
    dsimp [R, e]
    have hB_c : (B : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hB.ne'
    have hp_c : (psiDeriv u : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hpsi u hu)
    push_cast; field_simp [Complex.I_ne_zero, hB_c, hp_c]
  have hcont_e : ContinuousOn e (Set.Icc a b) := by
    simpa [e] using continuousOn_exp_psi_sub B 0 ha
  have hcont_g : ContinuousOn (fun u ↦ psiSecondDeriv u / (B * psiDeriv u ^ 2)) (Set.Icc a b) :=
    ((continuousOn_const (s := Set.Icc a b)).div ((continuousOn_id' (Set.Icc a b)).pow 2)
      fun u hu ↦ pow_ne_zero 2 (ha.trans_le hu.1).ne').div
      (continuousOn_const.mul ((continuousOn_const.mul (continuousOn_const.sub
        ((continuousOn_id' (Set.Icc a b)).inv₀ fun u hu ↦ (ha.trans_le hu.1).ne'))).pow 2))
      (fun u hu ↦ mul_ne_zero hB.ne' (pow_ne_zero 2 (hpsi u hu)))
  have hcont_R : ContinuousOn R (Set.Icc a b) :=
    ((Complex.continuous_ofReal.comp_continuousOn hcont_g).div_const Complex.I).mul hcont_e
  have hint_e : IntervalIntegrable e MeasureTheory.volume a b :=
    (huIcc ▸ hcont_e).intervalIntegrable
  have hint_R : IntervalIntegrable R MeasureTheory.volume a b :=
    (huIcc ▸ hcont_R).intervalIntegrable
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (huIcc ▸ hd_F) (hint_e.sub hint_R)
  rw [intervalIntegral.integral_sub hint_e hint_R] at hftc
  have hnorm_e : ∀ u : ℝ, ‖e u‖ = 1 := fun u ↦ by
    dsimp [e]; rw [mul_comm, Complex.norm_exp_ofReal_mul_I]
  have hnorm_F : ∀ u : ℝ, ‖F u‖ = 1 / (B * |psiDeriv u|) := fun u ↦ by
    dsimp [F]
    rw [norm_div, hnorm_e u, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
      Real.norm_eq_abs, abs_mul, abs_of_pos hB]
  have hR_bound : ‖∫ u in a..b, R u‖ ≤ 1 / (B * |psiDeriv a|) + 1 / (B * |psiDeriv b|) := by
    let g : ℝ → ℝ := fun u ↦ psiSecondDeriv u / (B * psiDeriv u ^ 2)
    have hint_g : IntervalIntegrable g MeasureTheory.volume a b :=
      (huIcc ▸ hcont_g).intervalIntegrable
    have hd_G : ∀ u ∈ Set.Icc a b, HasDerivAt (fun s : ℝ ↦ -(B * psiDeriv s)⁻¹) (g u) u :=
      fun u hu ↦ (((hasDerivAt_psiDeriv (ha.trans_le hu.1)).const_mul B).inv
        (mul_ne_zero hB.ne' (hpsi u hu))).neg.congr_deriv
        (by dsimp [g]; field_simp [hB.ne', hpsi u hu])
    have hg_int := intervalIntegral.integral_eq_sub_of_hasDerivAt (huIcc ▸ hd_G) hint_g
    have hle1 : ‖∫ u in a..b, R u‖ ≤ ∫ u in a..b, g u := by
      refine intervalIntegral.norm_integral_le_of_norm_le hab
        (Filter.Eventually.of_forall fun u _ ↦ ?_) hint_g
      have hg_nn : 0 ≤ g u := div_nonneg (div_nonneg Real.pi_pos.le (sq_nonneg u))
        (mul_nonneg hB.le (sq_nonneg _))
      dsimp [R]
      rw [norm_mul, norm_div, Complex.norm_I, div_one, hnorm_e u, mul_one,
        Complex.norm_real, Real.norm_of_nonneg hg_nn]
    calc ‖∫ u in a..b, R u‖ ≤ ∫ u in a..b, g u := hle1
      _ = (B * psiDeriv a)⁻¹ - (B * psiDeriv b)⁻¹ := by rw [hg_int]; ring
      _ ≤ |(B * psiDeriv a)⁻¹| + |(B * psiDeriv b)⁻¹| := (le_abs_self _).trans (abs_sub _ _)
      _ = 1 / (B * |psiDeriv a|) + 1 / (B * |psiDeriv b|) := by
          simp [abs_mul, abs_of_pos hB, one_div]
  have heq : ∫ u in a..b, e u = (F b - F a) + ∫ u in a..b, R u := by
    rw [← hftc, sub_add_cancel]
  rw [heq]
  calc ‖(F b - F a) + ∫ u in a..b, R u‖
      ≤ (‖F b‖ + ‖F a‖) + (1 / (B * |psiDeriv a|) + 1 / (B * |psiDeriv b|)) :=
        (norm_add_le _ _).trans (add_le_add (norm_sub_le _ _) hR_bound)
    _ = 2 / (B * |psiDeriv a|) + 2 / (B * |psiDeriv b|) := by rw [hnorm_F b, hnorm_F a]; ring

private noncomputable def fresnelTailC (a : ℝ) : ℂ :=
  (Real.fresnelCosTail a : ℂ) + Complex.I * (Real.fresnelSinTail a : ℂ)

private lemma hasDerivAt_fresnelTailC (a : ℝ) :
    HasDerivAt fresnelTailC (-Complex.exp (Complex.I * (a : ℂ) ^ 2)) a := by
  refine ((hasDerivAt_ofReal_comp (Real.hasDerivAt_fresnelCosTail a)).add
    ((hasDerivAt_ofReal_comp (Real.hasDerivAt_fresnelSinTail a)).const_mul Complex.I)
    |>.congr_deriv ?_)
  rw [show Complex.I * (a : ℂ) ^ 2 = ((a ^ 2 : ℝ) : ℂ) * Complex.I by push_cast; ring,
    Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  push_cast; ring

private lemma norm_fresnelTailC_sub_zero_le {a : ℝ} (ha : 0 ≤ a) :
    ‖fresnelTailC a - fresnelTailC 0‖ ≤ a := by
  have hint : IntervalIntegrable (fun t : ℝ ↦ -Complex.exp (Complex.I * (t : ℂ) ^ 2))
      MeasureTheory.volume 0 a :=
    (by fun_prop : Continuous fun t : ℝ ↦
      -Complex.exp (Complex.I * (t : ℂ) ^ 2)).intervalIntegrable 0 a
  rw [← intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦ hasDerivAt_fresnelTailC t) hint]
  refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := 1) fun t _ ↦ ?_).trans ?_
  · rw [norm_neg, show Complex.I * (t : ℂ) ^ 2 = ((t ^ 2 : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.norm_exp_ofReal_mul_I]
  · rw [one_mul, sub_zero, abs_of_nonneg ha]

private lemma norm_fresnelTailC_sub_zero_div_le {K s : ℝ} (hK : 0 < K) (hs : 0 ≤ s) :
    ‖(fresnelTailC (K * s) - fresnelTailC 0) / (K : ℂ)‖ ≤ s := by
  rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hK.le]
  exact (div_le_div_of_nonneg_right (norm_fresnelTailC_sub_zero_le (mul_nonneg hK.le hs))
    hK.le).trans_eq (mul_div_cancel_left₀ s hK.ne')

private lemma norm_fresnelTailC_le {a : ℝ} (ha : 0 < a) :
    ‖fresnelTailC a‖ ≤ 1 / (2 * a) + 1 / (2 * a ^ 3) := by
  let asymp : ℂ := -Complex.exp (Complex.I * (a : ℂ) ^ 2) / (2 * Complex.I * (a : ℂ))
  have hrem : ‖fresnelTailC a - asymp‖ ≤ 1 / (2 * a ^ 3) :=
    Real.norm_fresnelCosTail_add_im_fresnelSinTail_sub_le ha
  have hasymp : ‖asymp‖ = 1 / (2 * a) := by
    dsimp [asymp]; rw [norm_div, norm_neg,
      show Complex.I * (a : ℂ) ^ 2 = ((a ^ 2 : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.norm_exp_ofReal_mul_I, norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_I,
      mul_one, Complex.norm_real, Real.norm_of_nonneg ha.le]
  calc ‖fresnelTailC a‖ = ‖asymp + (fresnelTailC a - asymp)‖ := by rw [add_sub_cancel]
    _ ≤ ‖asymp‖ + ‖fresnelTailC a - asymp‖ := norm_add_le _ _
    _ ≤ 1 / (2 * a) + 1 / (2 * a ^ 3) := by linarith [hasymp, hrem]

private lemma two_mul_fresnelTailC_zero_div {B : ℝ} (hB : 0 < B) :
    (2 * fresnelTailC 0) / ((Real.sqrt (2 * Real.pi * B) : ℝ) : ℂ) =
      ((1 / Real.sqrt (2 * B) : ℝ) : ℂ) * Complex.exp (Complex.I * ((Real.pi / 4 : ℝ) : ℂ)) := by
  have hT0 : 2 * fresnelTailC 0 = ((Real.sqrt (Real.pi / 2) : ℝ) : ℂ) * (1 + Complex.I) := by
    dsimp [fresnelTailC]; rw [Real.fresnelCosTail_zero, Real.fresnelSinTail_zero]; push_cast; ring
  have hexp : Complex.exp (Complex.I * ((Real.pi / 4 : ℝ) : ℂ)) =
      ((Real.sqrt 2 / 2 : ℝ) : ℂ) * (1 + Complex.I) := by
    rw [mul_comm, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
      Real.cos_pi_div_four, Real.sin_pi_div_four]; push_cast; ring
  have hscalar : Real.sqrt (Real.pi / 2) / Real.sqrt (2 * Real.pi * B) =
      (1 / Real.sqrt (2 * B)) * (Real.sqrt 2 / 2) := by
    have h4 : Real.sqrt 4 = 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    rw [show 2 * Real.pi * B = (4 * (Real.pi / 2)) * B by ring,
      Real.sqrt_mul (by positivity), Real.sqrt_mul (by norm_num), h4,
      Real.sqrt_mul (by norm_num) B]
    field_simp [(Real.sqrt_pos.mpr (by positivity : 0 < Real.pi / 2)).ne',
      (Real.sqrt_pos.mpr hB).ne', (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)).ne']
  rw [hT0, hexp, mul_div_right_comm, ← Complex.ofReal_div, hscalar, Complex.ofReal_mul, mul_assoc]

private noncomputable def wPhase (u : ℝ) : ℝ := psiPhase u - psiPhase (1 / 2)
private noncomputable def sCoord (u : ℝ) : ℝ := Real.sqrt (phiLogQuad (2 * u - 1)) / 2
private noncomputable def sCoordDeriv (u : ℝ) : ℝ :=
  (2 * u - 1) / (2 * u * Real.sqrt (phiLogQuad (2 * u - 1)))

private lemma wPhase_eq_phiLogQuad {u : ℝ} (hu : 0 < u) :
    wPhase u = (Real.pi / 2) * phiLogQuad (2 * u - 1) := by
  dsimp [wPhase, phiLogQuad]; rw [psiPhase_half]; dsimp [psiPhase]
  rw [show 1 + (2 * u - 1) = 2 * u by ring, Real.log_mul (by norm_num) hu.ne']; ring

private lemma sCoord_sq_mul_two_pi {u : ℝ} (hu : 1 / 4 ≤ u) :
    2 * Real.pi * sCoord u ^ 2 = wPhase u := by
  have hphi_nn : 0 ≤ phiLogQuad (2 * u - 1) := by
    rcases le_or_gt 0 (2 * u - 1) with h0 | h0
    · exact (div_nonneg (sq_nonneg _) (by linarith)).trans (phiLogQuad_nonneg_bounds h0).1
    · exact (sq_nonneg _).trans (phiLogQuad_nonpos_bounds (by linarith) h0.le).1
  dsimp [sCoord]; rw [div_pow, Real.sq_sqrt hphi_nn, wPhase_eq_phiLogQuad (by linarith)]; ring

private lemma phiLogQuad_pos_of_ne_half {u : ℝ} (hu1 : 1 / 4 ≤ u) (hne : u ≠ 1 / 2) :
    0 < phiLogQuad (2 * u - 1) := by
  have ht_ne : 2 * u - 1 ≠ 0 := by intro h; apply hne; linarith
  rcases lt_or_gt_of_ne ht_ne with hlt | hgt
  · exact (sq_pos_of_ne_zero ht_ne).trans_le (phiLogQuad_nonpos_bounds (by linarith) hlt.le).1
  · exact (div_pos (sq_pos_of_ne_zero ht_ne) (by linarith)).trans_le
      (phiLogQuad_nonneg_bounds hgt.le).1

private lemma hasDerivAt_sqrt_phiLogQuad {u : ℝ} (hu1 : 1 / 4 ≤ u) (hne : u ≠ 1 / 2) :
    HasDerivAt (fun s : ℝ ↦ Real.sqrt (phiLogQuad (2 * s - 1)))
      ((2 * u - 1) / (u * Real.sqrt (phiLogQuad (2 * u - 1)))) u := by
  have hu0 : u ≠ 0 := by linarith
  have hphi_pos := phiLogQuad_pos_of_ne_half hu1 hne
  have hd_lin : HasDerivAt (fun s : ℝ ↦ 2 * s - 1) 2 u := by
    simpa using ((hasDerivAt_id u).const_mul 2).sub_const 1
  have hd_phi : HasDerivAt (fun s : ℝ ↦ phiLogQuad (2 * s - 1)) (2 * (2 * u - 1) / u) u :=
    (((hasDerivAt_phiLogQuad (by linarith)).comp u hd_lin).congr_deriv
      (by rw [show 1 + (2 * u - 1) = 2 * u by ring]; field_simp [hu0]))
  exact (hd_phi.sqrt hphi_pos.ne').congr_deriv
    (by field_simp [hu0, (Real.sqrt_pos.mpr hphi_pos).ne'])

private lemma hasDerivAt_sCoord {u : ℝ} (hu1 : 1 / 4 ≤ u) (hne : u ≠ 1 / 2) :
    HasDerivAt sCoord (sCoordDeriv u) u := by
  dsimp [sCoord, sCoordDeriv]
  exact ((hasDerivAt_sqrt_phiLogQuad hu1 hne).div_const 2).congr_deriv
    (by field_simp [(by linarith : u ≠ 0),
      (Real.sqrt_pos.mpr (phiLogQuad_pos_of_ne_half hu1 hne)).ne'])

private noncomputable def qSigned (sgn u : ℝ) : ℝ :=
  (2 * Real.pi)⁻¹ * (1 + (2 * u - 1)⁻¹ - sgn * (Real.sqrt (phiLogQuad (2 * u - 1)))⁻¹)

private noncomputable def qSignedDeriv (sgn u : ℝ) : ℝ :=
  (sgn * (2 * u - 1) ^ 3 - 2 * u * Real.sqrt (phiLogQuad (2 * u - 1)) ^ 3) /
    (Real.pi * (2 * u - 1) ^ 2 * (2 * u) * Real.sqrt (phiLogQuad (2 * u - 1)) ^ 3)

private lemma qSigned_mul_psiDeriv (sgn : ℝ) {u : ℝ} (hu1 : 1 / 4 ≤ u) (hne : u ≠ 1 / 2) :
    qSigned sgn u * psiDeriv u = 1 - sgn * sCoordDeriv u := by
  have hu0 : u ≠ 0 := by linarith
  have ht0 : 2 * u - 1 ≠ 0 := by intro h; apply hne; linarith
  have hsq := (Real.sqrt_pos.mpr (phiLogQuad_pos_of_ne_half hu1 hne)).ne'
  dsimp [qSigned, psiDeriv, sCoordDeriv]; field_simp [Real.pi_ne_zero, hu0, ht0, hsq]; ring

private lemma hasDerivAt_qSigned (sgn : ℝ) {u : ℝ} (hu1 : 1 / 4 ≤ u) (hne : u ≠ 1 / 2) :
    HasDerivAt (qSigned sgn) (qSignedDeriv sgn u) u := by
  have hu0 : u ≠ 0 := by linarith
  have ht0 : 2 * u - 1 ≠ 0 := by intro h; apply hne; linarith
  have hsq := (Real.sqrt_pos.mpr (phiLogQuad_pos_of_ne_half hu1 hne)).ne'
  have hd_lin : HasDerivAt (fun s : ℝ ↦ 2 * s - 1) 2 u := by
    simpa using ((hasDerivAt_id u).const_mul 2).sub_const 1
  dsimp [qSigned, qSignedDeriv]
  refine (((hasDerivAt_const u (1 : ℝ)).add (hd_lin.inv ht0)).sub
    (((hasDerivAt_sqrt_phiLogQuad hu1 hne).inv hsq).const_mul sgn)
    |>.const_mul (2 * Real.pi)⁻¹ |>.congr_deriv ?_)
  field_simp [Real.pi_ne_zero, hu0, ht0, hsq]; ring

private lemma qSignedDeriv_nonneg {sgn u : ℝ} (hsgn : sgn = 1 ∨ sgn = -1)
    (hu1 : 1 / 4 ≤ u) (hu2 : u ≤ 3 / 4) (ht_pos : 0 < sgn * (2 * u - 1)) :
    0 ≤ qSignedDeriv sgn u := by
  have hne : u ≠ 1 / 2 := by intro h; rw [h] at ht_pos; norm_num at ht_pos
  have hphi_pos := phiLogQuad_pos_of_ne_half hu1 hne
  set t : ℝ := 2 * u - 1
  have hsgn_cube : sgn * t ^ 3 = (sgn * t) ^ 3 := by rcases hsgn with rfl | rfl <;> ring
  have hsgn_sq : (sgn * t) ^ 6 = t ^ 6 := by rcases hsgn with rfl | rfl <;> ring
  have hcube_sq : (2 * u * Real.sqrt (phiLogQuad t) ^ 3) ^ 2 ≤ ((sgn * t) ^ 3) ^ 2 := by
    calc (2 * u * Real.sqrt (phiLogQuad t) ^ 3) ^ 2
        = (1 + t) ^ 2 * (Real.sqrt (phiLogQuad t) ^ 2) ^ 3 := by
            rw [show 2 * u = 1 + t by dsimp [t]; ring]; ring
      _ = (1 + t) ^ 2 * phiLogQuad t ^ 3 := by rw [Real.sq_sqrt hphi_pos.le]
      _ ≤ t ^ 6 := phiLogQuad_cube_mul_sq_le ⟨by dsimp [t]; linarith, by dsimp [t]; linarith⟩
      _ = ((sgn * t) ^ 3) ^ 2 := by rw [← hsgn_sq]; ring
  have hnum : 2 * u * Real.sqrt (phiLogQuad t) ^ 3 ≤ (sgn * t) ^ 3 := by
    by_contra! hlt; linarith [pow_lt_pow_left₀ hlt (by positivity) (by decide : 2 ≠ 0)]
  have ht_ne : t ≠ 0 := by intro h; rw [h, mul_zero] at ht_pos; exact lt_irrefl 0 ht_pos
  dsimp [qSignedDeriv]
  exact div_nonneg (by rw [show 2 * u - 1 = t from rfl, hsgn_cube]; linarith)
    (mul_pos (mul_pos (mul_pos Real.pi_pos (sq_pos_of_ne_zero ht_ne)) (by linarith))
      (pow_pos (Real.sqrt_pos.mpr hphi_pos) 3)).le

private lemma continuousOn_qSignedDeriv (sgn : ℝ) {a b : ℝ} (ha : 1 / 4 ≤ a)
    (hne : ∀ s ∈ Set.Icc a b, s ≠ 1 / 2) :
    ContinuousOn (qSignedDeriv sgn) (Set.Icc a b) := by
  have hlin : ContinuousOn (fun s : ℝ ↦ 2 * s - 1) (Set.Icc a b) :=
    (continuousOn_const.mul continuousOn_id).sub continuousOn_const
  have hphi_cont : ContinuousOn (fun s : ℝ ↦ Real.sqrt (phiLogQuad (2 * s - 1)) ^ 3)
      (Set.Icc a b) :=
    (Real.continuous_sqrt.comp_continuousOn (continuousOn_const.mul (hlin.sub
      ((continuousOn_const.add hlin).log fun s hs ↦ by dsimp; linarith [ha, hs.1])))).pow 3
  refine ((continuousOn_const.mul (hlin.pow 3)).sub
    ((continuousOn_const.mul continuousOn_id).mul hphi_cont)).div
    (((continuousOn_const.mul (hlin.pow 2)).mul (continuousOn_const.mul continuousOn_id)).mul
      hphi_cont) (fun s hs ↦ ?_)
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero Real.pi_ne_zero
    (pow_ne_zero 2 (by intro h; apply hne s hs; linarith))) (by linarith [ha, hs.1]))
    (pow_ne_zero 3 (Real.sqrt_pos.mpr (phiLogQuad_pos_of_ne_half (ha.trans hs.1) (hne s hs))).ne')

private lemma norm_integral_exp_wPhase_side_sub_le {B sgn a b Q : ℝ} (hB : 0 < B)
    (hsgn : sgn = 1 ∨ sgn = -1) (hab : a ≤ b) (ha : 1 / 4 ≤ a) (hb : b ≤ 3 / 4)
    (ht_pos : ∀ u ∈ Set.Icc a b, 0 < sgn * (2 * u - 1))
    (hqa : 0 ≤ qSigned sgn a) (hqb : qSigned sgn b ≤ Q) :
    ‖(∫ u in a..b, Complex.exp (Complex.I * ((B * wPhase u : ℝ) : ℂ))) -
      (-((sgn : ℂ) * (fresnelTailC (Real.sqrt (2 * Real.pi * B) * sCoord b) -
        fresnelTailC (Real.sqrt (2 * Real.pi * B) * sCoord a)) /
          ((Real.sqrt (2 * Real.pi * B) : ℝ) : ℂ)))‖ ≤ 3 * Q / B := by
  have huIcc : Set.uIcc a b = Set.Icc a b := Set.uIcc_of_le hab
  have hne : ∀ u ∈ Set.Icc a b, u ≠ 1 / 2 := by
    intro u hu h; have := ht_pos u hu; rw [h] at this; norm_num at this
  set K : ℝ := Real.sqrt (2 * Real.pi * B)
  have hK_pos : 0 < K := Real.sqrt_pos.mpr (by positivity)
  let ew : ℝ → ℂ := fun u ↦ Complex.exp (Complex.I * ((B * wPhase u : ℝ) : ℂ))
  let H : ℝ → ℂ := fun u ↦
    -((sgn : ℂ) * fresnelTailC (K * sCoord u) / (K : ℂ)) +
      ((qSigned sgn u : ℝ) : ℂ) / (Complex.I * (B : ℂ)) * ew u
  let R : ℝ → ℂ := fun u ↦ (((qSignedDeriv sgn u / B : ℝ) : ℂ) / Complex.I) * ew u
  have hd_H : ∀ u ∈ Set.Icc a b, HasDerivAt H (ew u + R u) u := by
    intro u hu
    have hu1 : 1 / 4 ≤ u := ha.trans hu.1
    have hu_ne := hne u hu
    have hd_w : HasDerivAt wPhase (psiDeriv u) u :=
      (hasDerivAt_psiPhase (by linarith)).sub_const _
    have hd_ew : HasDerivAt ew (Complex.I * ((B * psiDeriv u : ℝ) : ℂ) * ew u) u :=
      ((hasDerivAt_ofReal_comp (hd_w.const_mul B)).const_mul Complex.I).cexp.congr_deriv (by ring)
    have hd_T : HasDerivAt (fun v : ℝ ↦ -((sgn : ℂ) * fresnelTailC (K * sCoord v) / (K : ℂ)))
        (((sgn * sCoordDeriv u : ℝ) : ℂ) * ew u) u := by
      have hd_ks := (hasDerivAt_sCoord hu1 hu_ne).const_mul K
      have hd_comp := (hasDerivAt_fresnelTailC (K * sCoord u)).scomp u hd_ks
      refine (((hd_comp.const_mul (sgn : ℂ)).div_const (K : ℂ)).neg).congr_deriv ?_
      have hK_c : (K : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hK_pos.ne'
      have hKs_sq : (K * sCoord u) ^ 2 = B * wPhase u := by
        dsimp [K]; rw [mul_pow, Real.sq_sqrt (by positivity), ← sCoord_sq_mul_two_pi hu1]; ring
      have hexp_eq : Complex.exp (Complex.I * ((K * sCoord u : ℝ) : ℂ) ^ 2) = ew u := by
        dsimp [ew]; congr 2; exact_mod_cast hKs_sq
      rw [Complex.real_smul, hexp_eq]; push_cast; field_simp [hK_c]
    have hd_Q : HasDerivAt (fun v : ℝ ↦ ((qSigned sgn v : ℝ) : ℂ) / (Complex.I * (B : ℂ)) * ew v)
        (((qSigned sgn u * psiDeriv u : ℝ) : ℂ) * ew u + R u) u := by
      have hd_q := (hasDerivAt_ofReal_comp (hasDerivAt_qSigned sgn hu1 hu_ne)).div_const
        (Complex.I * (B : ℂ))
      refine (hd_q.mul hd_ew).congr_deriv ?_
      dsimp [R]
      have hB_c : (B : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hB.ne'
      push_cast; field_simp [Complex.I_ne_zero, hB_c]; ring
    refine (hd_T.add hd_Q).congr_deriv ?_
    have hqs := qSigned_mul_psiDeriv sgn hu1 hu_ne
    calc ((sgn * sCoordDeriv u : ℝ) : ℂ) * ew u +
          (((qSigned sgn u * psiDeriv u : ℝ) : ℂ) * ew u + R u)
        = ((sgn * sCoordDeriv u + qSigned sgn u * psiDeriv u : ℝ) : ℂ) * ew u + R u := by
          push_cast; ring
      _ = ew u + R u := by rw [hqs]; push_cast; ring
  have hcont_ew : ContinuousOn ew (Set.Icc a b) :=
    continuousOn_exp_psi_sub B (psiPhase (1 / 2)) (by linarith)
  have hcont_g : ContinuousOn (fun u ↦ qSignedDeriv sgn u / B) (Set.Icc a b) :=
    (continuousOn_qSignedDeriv sgn ha hne).div_const B
  have hint_ew : IntervalIntegrable ew MeasureTheory.volume a b :=
    (huIcc ▸ hcont_ew).intervalIntegrable
  have hint_R : IntervalIntegrable R MeasureTheory.volume a b :=
    (huIcc ▸ (((Complex.continuous_ofReal.comp_continuousOn hcont_g).div_const Complex.I).mul
      hcont_ew)).intervalIntegrable
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (huIcc ▸ hd_H) (hint_ew.add hint_R)
  rw [intervalIntegral.integral_add hint_ew hint_R] at hftc
  have hnorm_ew : ∀ u : ℝ, ‖ew u‖ = 1 := fun u ↦ by
    dsimp [ew]; rw [mul_comm, Complex.norm_exp_ofReal_mul_I]
  have hq_mono : qSigned sgn a ≤ qSigned sgn b :=
    le_of_hasDerivAt_nonneg (qSigned sgn) (qSignedDeriv sgn) hab
      (fun u hu ↦ hasDerivAt_qSigned sgn (ha.trans hu.1) (hne u hu))
      (continuousOn_qSignedDeriv sgn ha hne)
      (fun u hu ↦ qSignedDeriv_nonneg hsgn (ha.trans hu.1) (hu.2.trans hb) (ht_pos u hu))
  have hnorm_q : ∀ u : ℝ, 0 ≤ qSigned sgn u → qSigned sgn u ≤ Q →
      ‖((qSigned sgn u : ℝ) : ℂ) / (Complex.I * (B : ℂ)) * ew u‖ ≤ Q / B := fun u hu0 huhi ↦ by
    rw [norm_mul, norm_div, hnorm_ew u, mul_one, Complex.norm_real, Real.norm_of_nonneg hu0,
      norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_of_nonneg hB.le]
    exact div_le_div_of_nonneg_right huhi hB.le
  have hp_bd : ‖((qSigned sgn b : ℝ) : ℂ) / (Complex.I * (B : ℂ)) * ew b -
      ((qSigned sgn a : ℝ) : ℂ) / (Complex.I * (B : ℂ)) * ew a‖ ≤ 2 * Q / B :=
    ((norm_sub_le _ _).trans (add_le_add (hnorm_q b (hqa.trans hq_mono) hqb)
      (hnorm_q a hqa (hq_mono.trans hqb)))).trans_eq (by ring)
  have hp_int : ‖∫ u in a..b, R u‖ ≤ Q / B := by
    have hint_g : IntervalIntegrable (fun u ↦ qSignedDeriv sgn u / B) MeasureTheory.volume a b :=
      (huIcc ▸ hcont_g).intervalIntegrable
    have hg_ftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun u hu ↦ (hasDerivAt_qSigned sgn (ha.trans (huIcc ▸ hu).1)
        (hne u (huIcc ▸ hu))).div_const B) hint_g
    have hleR : ‖∫ u in a..b, R u‖ ≤ ∫ u in a..b, (qSignedDeriv sgn u / B) := by
      refine intervalIntegral.norm_integral_le_of_norm_le hab
        (Filter.Eventually.of_forall fun u hu ↦ ?_) hint_g
      have hg_nn : 0 ≤ qSignedDeriv sgn u / B :=
        div_nonneg (qSignedDeriv_nonneg hsgn (ha.trans hu.1.le) (hu.2.trans hb)
          (ht_pos u ⟨hu.1.le, hu.2⟩)) hB.le
      dsimp [R]
      rw [norm_mul, norm_div, Complex.norm_I, div_one, hnorm_ew u, mul_one,
        Complex.norm_real, Real.norm_of_nonneg hg_nn]
    calc ‖∫ u in a..b, R u‖ ≤ qSigned sgn b / B - qSigned sgn a / B := hleR.trans_eq hg_ftc
      _ ≤ qSigned sgn b / B := by linarith [div_nonneg hqa hB.le]
      _ ≤ Q / B := div_le_div_of_nonneg_right hqb hB.le
  have hdecomp : (∫ u in a..b, ew u) -
        (-((sgn : ℂ) * (fresnelTailC (K * sCoord b) - fresnelTailC (K * sCoord a)) / (K : ℂ))) =
      (((qSigned sgn b : ℝ) : ℂ) / (Complex.I * (B : ℂ)) * ew b -
        ((qSigned sgn a : ℝ) : ℂ) / (Complex.I * (B : ℂ)) * ew a) - ∫ u in a..b, R u := by
    have h1 : ∫ u in a..b, ew u = (H b - H a) - ∫ u in a..b, R u := by rw [← hftc]; abel
    rw [h1]; dsimp [H]; ring
  rw [hdecomp]
  exact ((norm_sub_le _ _).trans (add_le_add hp_bd hp_int)).trans_eq (by ring)

private lemma norm_fresnelTailC_div_sqrt_le {B s : ℝ} (hB : 2 ≤ B) (hs : 1 / 5 ≤ s) :
    ‖fresnelTailC (Real.sqrt (2 * Real.pi * B) * s) /
      ((Real.sqrt (2 * Real.pi * B) : ℝ) : ℂ)‖ ≤ 2 / B := by
  have hB_pos : 0 < B := by linarith
  have hpi3 : 3 < Real.pi := Real.pi_gt_three
  have hs_pos : 0 < s := by linarith
  set K : ℝ := Real.sqrt (2 * Real.pi * B)
  have hK_pos : 0 < K := Real.sqrt_pos.mpr (by positivity)
  have hKs_pos : 0 < K * s := mul_pos hK_pos hs_pos
  have hKs_sq : 2 / 5 ≤ (K * s) ^ 2 := by
    have hs_sq : 1 / 25 ≤ s ^ 2 := by
      have h1 : (1 / 5 : ℝ) ^ 2 ≤ s ^ 2 := pow_le_pow_left₀ (by norm_num) hs 2
      norm_num at h1; exact h1
    dsimp [K]; rw [mul_pow, Real.sq_sqrt (by positivity)]
    nlinarith [show 12 ≤ 2 * Real.pi * B by nlinarith]
  have hcube_le : 1 / (2 * (K * s) ^ 3) ≤ (5 / 4) / (K * s) := by
    rw [div_le_div_iff₀ (by positivity) hKs_pos]; nlinarith
  rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hK_pos.le]
  have htail := norm_fresnelTailC_le hKs_pos
  have htail2 : ‖fresnelTailC (K * s)‖ ≤ 2 / (K * s) := by
    have h74 : (7 / 4) / (K * s) ≤ 2 / (K * s) :=
      div_le_div_of_nonneg_right (by norm_num) hKs_pos.le
    have hsum : 1 / (2 * (K * s)) + (5 / 4) / (K * s) = (7 / 4) / (K * s) := by ring
    linarith
  have hpiBs : 3 * B * (1 / 5) ≤ Real.pi * B * s := by
    nlinarith [mul_le_mul_of_nonneg_right hpi3.le hB_pos.le]
  calc ‖fresnelTailC (K * s)‖ / K
      ≤ (2 / (K * s)) / K := div_le_div_of_nonneg_right htail2 hK_pos.le
    _ = 1 / (Real.pi * B * s) := by
        have hK2 : K ^ 2 = 2 * Real.pi * B := Real.sq_sqrt (by positivity)
        field_simp [hK_pos.ne', hs_pos.ne', Real.pi_ne_zero, hB_pos.ne']; rw [hK2]
    _ ≤ 1 / (3 * B * (1 / 5)) := div_le_div_of_nonneg_left (by norm_num) (by positivity) hpiBs
    _ = (5 / 3) / B := by ring
    _ ≤ 2 / B := div_le_div_of_nonneg_right (by norm_num) hB_pos.le

private lemma qSigned_one_bounds {u : ℝ} (hu1 : 1 / 2 < u) :
    0 ≤ qSigned 1 u ∧ qSigned 1 (3 / 4) ≤ 1 / 2 := by
  have hpi3 : 3 < Real.pi := Real.pi_gt_three
  constructor
  · set t : ℝ := 2 * u - 1
    have ht_pos : 0 < t := by dsimp [t]; linarith
    have hb := (phiLogQuad_nonneg_bounds ht_pos.le).1
    have hphi_pos : 0 < phiLogQuad t := (div_pos (sq_pos_of_pos ht_pos) (by linarith)).trans_le hb
    have hsq_pos : 0 < Real.sqrt (phiLogQuad t) := Real.sqrt_pos.mpr hphi_pos
    have hmul : t ≤ (1 + t) * Real.sqrt (phiLogQuad t) := by
      have hsq : t ^ 2 ≤ ((1 + t) * Real.sqrt (phiLogQuad t)) ^ 2 := by
        calc t ^ 2 ≤ (1 + t) * t ^ 2 := by nlinarith
          _ = (1 + t) ^ 2 * (t ^ 2 / (1 + t)) := by field_simp [show 1 + t ≠ 0 by linarith]
          _ ≤ (1 + t) ^ 2 * phiLogQuad t := mul_le_mul_of_nonneg_left hb (sq_nonneg _)
          _ = ((1 + t) * Real.sqrt (phiLogQuad t)) ^ 2 := by
              rw [mul_pow, Real.sq_sqrt hphi_pos.le]
      by_contra! hlt; linarith [pow_lt_pow_left₀ hlt (by positivity) (by decide : 2 ≠ 0)]
    have hsub : 0 ≤ 1 + t⁻¹ - (Real.sqrt (phiLogQuad t))⁻¹ := by
      rw [sub_nonneg, show 1 + t⁻¹ = (1 + t) / t by field_simp [ht_pos.ne']; ring,
        inv_eq_one_div, div_le_div_iff₀ hsq_pos ht_pos]; linarith
    dsimp [qSigned]; rw [one_mul]; exact mul_nonneg (by positivity) hsub
  · dsimp [qSigned]
    have hnn : 0 ≤ (Real.sqrt (phiLogQuad (2 * (3 / 4 : ℝ) - 1)))⁻¹ := by positivity
    have hnum : 1 + (2 * (3 / 4 : ℝ) - 1)⁻¹ -
        1 * (Real.sqrt (phiLogQuad (2 * (3 / 4 : ℝ) - 1)))⁻¹ ≤ 3 := by
      rw [show (2 * (3 / 4 : ℝ) - 1)⁻¹ = 2 by norm_num]; linarith
    calc (2 * Real.pi)⁻¹ * (1 + (2 * (3 / 4 : ℝ) - 1)⁻¹ -
            1 * (Real.sqrt (phiLogQuad (2 * (3 / 4 : ℝ) - 1)))⁻¹)
        ≤ (2 * Real.pi)⁻¹ * 3 := mul_le_mul_of_nonneg_left hnum (by positivity)
      _ = 3 / (2 * Real.pi) := by ring
      _ ≤ 3 / (2 * 3) := div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by linarith)
      _ = 1 / 2 := by norm_num

private lemma qSigned_neg_one_bounds {u : ℝ} (hu1 : 1 / 4 ≤ u) (hu2 : u < 1 / 2) :
    0 ≤ qSigned (-1) (1 / 4) ∧ qSigned (-1) u ≤ 1 / 6 := by
  have hpi3 : 3 < Real.pi := Real.pi_gt_three
  constructor
  · have hb14 := phiLogQuad_nonpos_bounds (t := -1 / 2) le_rfl (by norm_num)
    have hp14 : 0 < phiLogQuad (-1 / 2) := (by norm_num : (0 : ℝ) < (-1 / 2) ^ 2).trans_le hb14.1
    have hsq_le1 : Real.sqrt (phiLogQuad (-1 / 2)) ≤ 1 :=
      Real.sqrt_le_iff.mpr ⟨zero_le_one, hb14.2.trans (by norm_num)⟩
    have hinv_ge1 : 1 ≤ (Real.sqrt (phiLogQuad (-1 / 2)))⁻¹ := by
      rw [inv_eq_one_div]; exact (one_le_div (Real.sqrt_pos.mpr hp14)).mpr hsq_le1
    dsimp [qSigned]
    rw [show 2 * (1 / 4 : ℝ) - 1 = -1 / 2 by norm_num, show (-1 / 2 : ℝ)⁻¹ = -2 by norm_num]
    exact mul_nonneg (by positivity) (by linarith)
  · set t : ℝ := 2 * u - 1
    have ht_neg : t < 0 := by dsimp [t]; linarith
    have hb := (phiLogQuad_nonpos_bounds (by dsimp [t]; linarith) ht_neg.le).1
    have hsq_ge : -t ≤ Real.sqrt (phiLogQuad t) := by
      rw [← Real.sqrt_sq (by linarith : 0 ≤ -t), show (-t) ^ 2 = t ^ 2 by ring]
      exact Real.sqrt_le_sqrt hb
    have hinv_le : (Real.sqrt (phiLogQuad t))⁻¹ ≤ (-t)⁻¹ := inv_anti₀ (by linarith) hsq_ge
    have hnum : 1 + t⁻¹ - (-1) * (Real.sqrt (phiLogQuad t))⁻¹ ≤ 1 := by
      have hcancel : t⁻¹ + (-t)⁻¹ = 0 := by field_simp [ht_neg.ne]; ring
      linarith
    dsimp [qSigned]
    calc (2 * Real.pi)⁻¹ * (1 + t⁻¹ - (-1) * (Real.sqrt (phiLogQuad t))⁻¹)
        ≤ (2 * Real.pi)⁻¹ * 1 := mul_le_mul_of_nonneg_left hnum (by positivity)
      _ = 1 / (2 * Real.pi) := by ring
      _ ≤ 1 / (2 * 3) := div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by linarith)
      _ = 1 / 6 := by norm_num

private lemma intervalIntegrable_subinterval {E : Type*} [NormedAddCommGroup E]
    {f : ℝ → E} {a b : ℝ} (hf : ContinuousOn f (Set.Icc a b)) (x y : ℝ)
    (hx : a ≤ x) (hxy : x ≤ y) (hy : y ≤ b) :
    IntervalIntegrable f MeasureTheory.volume x y := by
  refine ContinuousOn.intervalIntegrable ?_
  rw [Set.uIcc_of_le hxy]; exact hf.mono fun _ hu ↦ ⟨hx.trans hu.1, hu.2.trans hy⟩

private lemma norm_integral_exp_psi_sub_le {N : ℕ} {B : ℝ} (hN : 10 ≤ N) (hB : 2 ≤ B) :
    ‖(∫ u in ((N : ℝ)⁻¹)..1, Complex.exp (Complex.I * ((B * psiPhase u : ℝ) : ℂ))) -
      ((1 / Real.sqrt (2 * B) : ℝ) : ℂ) *
        Complex.exp (Complex.I * ((B * psiPhase (1 / 2) + Real.pi / 4 : ℝ) : ℂ))‖ ≤ 11 / B := by
  have hB_pos : 0 < B := by linarith
  have hpi3 : 3 < Real.pi := Real.pi_gt_three
  have hNR : (10 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hN_inv_pos : 0 < (N : ℝ)⁻¹ := by positivity
  have hN_inv_le : (N : ℝ)⁻¹ ≤ 1 / 4 := by
    rw [inv_eq_one_div]; exact one_div_le_one_div_of_le (by norm_num) (by linarith)
  set r0 : ℝ := 1 / (8 * B)
  have hr0_pos : 0 < r0 := by positivity
  have hr0_le : r0 ≤ 1 / 16 := one_div_le_one_div_of_le (by norm_num) (by linarith)
  let e : ℝ → ℂ := fun u ↦ Complex.exp (Complex.I * ((B * psiPhase u : ℝ) : ℂ))
  let ew : ℝ → ℂ := fun u ↦ Complex.exp (Complex.I * ((B * wPhase u : ℝ) : ℂ))
  have hcont_e : ContinuousOn e (Set.Icc ((N : ℝ)⁻¹) 1) := by
    simpa [e] using continuousOn_exp_psi_sub B 0 hN_inv_pos
  have hsplit_outer : ∫ u in ((N : ℝ)⁻¹)..1, e u =
      ((∫ u in ((N : ℝ)⁻¹)..(1 / 4), e u) + ∫ u in (1 / 4)..(3 / 4), e u) +
        ∫ u in (3 / 4)..1, e u := by
    have h1 := intervalIntegral.integral_add_adjacent_intervals
      (intervalIntegrable_subinterval hcont_e ((N : ℝ)⁻¹) (1 / 4) le_rfl hN_inv_le (by norm_num))
      (intervalIntegrable_subinterval hcont_e (1 / 4) (3 / 4) hN_inv_le (by norm_num)
        (by norm_num))
    have h2 := intervalIntegral.integral_add_adjacent_intervals
      (intervalIntegrable_subinterval hcont_e ((N : ℝ)⁻¹) (3 / 4) le_rfl
        (hN_inv_le.trans (by norm_num)) (by norm_num))
      (intervalIntegrable_subinterval hcont_e (3 / 4) 1
        (hN_inv_le.trans (by norm_num)) (by norm_num) le_rfl)
    rw [← h2, ← h1]
  have houter1 : ‖∫ u in ((N : ℝ)⁻¹)..(1 / 4), e u‖ ≤ 1 / B := by
    have hpsi1 : ∀ u ∈ Set.Icc ((N : ℝ)⁻¹) (1 / 4), psiDeriv u ≠ 0 := fun u hu ↦ by
      have hinv : 4 ≤ u⁻¹ := by simpa using inv_anti₀ (hN_inv_pos.trans_le hu.1) hu.2
      dsimp [psiDeriv]; exact mul_ne_zero Real.pi_ne_zero (by linarith)
    have hb1 := norm_integral_exp_psi_outer_le hB_pos hN_inv_pos hN_inv_le hpsi1
    have hd_lo : 2 * Real.pi ≤ |psiDeriv ((N : ℝ)⁻¹)| := by
      dsimp [psiDeriv]
      rw [inv_inv, abs_mul, abs_of_pos Real.pi_pos, abs_sub_comm, abs_of_nonneg (by linarith)]
      nlinarith
    have hd_hi : |psiDeriv (1 / 4)| = 2 * Real.pi := by
      dsimp [psiDeriv]; rw [abs_mul, abs_of_pos Real.pi_pos,
        show |(2 : ℝ) - (1 / 4 : ℝ)⁻¹| = 2 by norm_num, mul_comm]
    calc ‖∫ u in ((N : ℝ)⁻¹)..(1 / 4), e u‖
        ≤ 2 / (B * (2 * Real.pi)) + 2 / (B * (2 * Real.pi)) := by
          refine hb1.trans ?_; rw [hd_hi]
          exact add_le_add (div_le_div_of_nonneg_left (by norm_num)
            (mul_pos hB_pos Real.two_pi_pos) (mul_le_mul_of_nonneg_left hd_lo hB_pos.le)) le_rfl
      _ = 2 / (Real.pi * B) := by ring
      _ ≤ 2 / (3 * B) := div_le_div_of_nonneg_left (by norm_num) (by positivity) (by nlinarith)
      _ ≤ 1 / B := (by ring : 2 / (3 * B) = (2 / 3) / B) ▸
          div_le_div_of_nonneg_right (by norm_num) hB_pos.le
  have houter2 : ‖∫ u in (3 / 4)..1, e u‖ ≤ 2 / B := by
    have hpsi2 : ∀ u ∈ Set.Icc (3 / 4 : ℝ) 1, psiDeriv u ≠ 0 := fun u hu ↦ by
      have hinv : u⁻¹ ≤ 4 / 3 := by
        have h := inv_anti₀ (by norm_num : (0 : ℝ) < 3 / 4) hu.1; norm_num at h; exact h
      dsimp [psiDeriv]; exact mul_ne_zero Real.pi_ne_zero (by linarith)
    have hb2 := norm_integral_exp_psi_outer_le hB_pos (by norm_num) (by norm_num) hpsi2
    have hd_lo : |psiDeriv (3 / 4)| = 2 * Real.pi / 3 := by
      dsimp [psiDeriv]; rw [abs_mul, abs_of_pos Real.pi_pos,
        show |(2 : ℝ) - (3 / 4 : ℝ)⁻¹| = 2 / 3 by norm_num]; ring
    have hd_hi : |psiDeriv 1| = Real.pi := by
      dsimp [psiDeriv]; rw [inv_one, show (2 : ℝ) - 1 = 1 by norm_num, mul_one,
        abs_of_pos Real.pi_pos]
    calc ‖∫ u in (3 / 4)..1, e u‖
        ≤ 5 / (Real.pi * B) :=
          hb2.trans_eq (by rw [hd_lo, hd_hi]; field_simp [Real.pi_ne_zero, hB_pos.ne']; ring)
      _ ≤ 5 / (3 * B) := div_le_div_of_nonneg_left (by norm_num) (by positivity) (by nlinarith)
      _ ≤ 2 / B := (by ring : 5 / (3 * B) = (5 / 3) / B) ▸
          div_le_div_of_nonneg_right (by norm_num) hB_pos.le
  let c0 : ℂ := Complex.exp (Complex.I * ((B * psiPhase (1 / 2) : ℝ) : ℂ))
  have hc0_norm : ‖c0‖ = 1 := by dsimp [c0]; rw [mul_comm, Complex.norm_exp_ofReal_mul_I]
  have he_eq_ew : ∀ u : ℝ, e u = c0 * ew u := fun u ↦ by
    dsimp [e, ew, c0, wPhase]; rw [← Complex.exp_add]; congr 1; push_cast; ring
  have hcont_ew : ContinuousOn ew (Set.Icc (1 / 4) (3 / 4)) :=
    continuousOn_exp_psi_sub B (psiPhase (1 / 2)) (by norm_num)
  have hsplit_mid : ∫ u in (1 / 4)..(3 / 4), ew u =
      ((∫ u in (1 / 4)..(1 / 2 - r0), ew u) + ∫ u in (1 / 2 - r0)..(1 / 2 + r0), ew u) +
        ∫ u in (1 / 2 + r0)..(3 / 4), ew u := by
    have h1 := intervalIntegral.integral_add_adjacent_intervals
      (intervalIntegrable_subinterval hcont_ew (1 / 4) (1 / 2 - r0) le_rfl
        (by linarith) (by linarith))
      (intervalIntegrable_subinterval hcont_ew (1 / 2 - r0) (1 / 2 + r0)
        (by linarith) (by linarith) (by linarith))
    have h2 := intervalIntegral.integral_add_adjacent_intervals
      (intervalIntegrable_subinterval hcont_ew (1 / 4) (1 / 2 + r0) le_rfl
        (by linarith) (by linarith))
      (intervalIntegrable_subinterval hcont_ew (1 / 2 + r0) (3 / 4)
        (by linarith) (by linarith) le_rfl)
    rw [← h2, ← h1]
  have hmid_tiny : ‖∫ u in (1 / 2 - r0)..(1 / 2 + r0), ew u‖ ≤ 1 / (4 * B) := by
    refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := 1) fun u _ ↦ ?_).trans ?_
    · dsimp [ew]; rw [mul_comm, Complex.norm_exp_ofReal_mul_I]
    · rw [one_mul, show (1 / 2 + r0) - (1 / 2 - r0) = 2 * r0 by ring, abs_of_pos (by positivity)]
      dsimp [r0]; exact le_of_eq (by ring)
  set K : ℝ := Real.sqrt (2 * Real.pi * B)
  have hK_pos : 0 < K := Real.sqrt_pos.mpr (by positivity)
  have hright : ‖(∫ u in (1 / 2 + r0)..(3 / 4), ew u) - fresnelTailC 0 / (K : ℂ)‖ ≤ 4 / B := by
    have hq1 := qSigned_one_bounds (u := 1 / 2 + r0) (by linarith)
    have hside := norm_integral_exp_wPhase_side_sub_le (sgn := 1) (a := 1 / 2 + r0) (b := 3 / 4)
      (Q := 1 / 2) hB_pos (Or.inl rfl) (by linarith) (by linarith) le_rfl
      (fun u hu ↦ by linarith [hu.1]) hq1.1 hq1.2
    have hsa : sCoord (1 / 2 + r0) ≤ 1 / (8 * B) := by
      have hphi := (phiLogQuad_nonneg_bounds (t := 2 * r0) (by positivity)).2
      have hsq : Real.sqrt (phiLogQuad (2 * r0)) ≤ 2 * r0 :=
        Real.sqrt_le_iff.mpr ⟨by positivity, hphi⟩
      dsimp [sCoord]; rw [show 2 * (1 / 2 + r0) - 1 = 2 * r0 by ring]; linarith
    have hp_a := (norm_fresnelTailC_sub_zero_div_le hK_pos (by dsimp [sCoord]; positivity)).trans
      hsa
    have hsb : 1 / 5 ≤ sCoord (3 / 4) := by
      have hsq : 2 / 5 ≤ Real.sqrt (phiLogQuad (1 / 2)) := by
        rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2 / 5)]
        exact Real.sqrt_le_sqrt ((by norm_num : (2 / 5 : ℝ) ^ 2 ≤ (1 / 2) ^ 2 / (1 + 1 / 2)).trans
          (phiLogQuad_nonneg_bounds (by norm_num)).1)
      dsimp [sCoord]; rw [show 2 * (3 / 4 : ℝ) - 1 = 1 / 2 by norm_num]; linarith
    have hp_b := norm_fresnelTailC_div_sqrt_le hB hsb
    have harr : (∫ u in (1 / 2 + r0)..(3 / 4), ew u) - fresnelTailC 0 / (K : ℂ) =
        ((∫ u in (1 / 2 + r0)..(3 / 4), ew u) -
          (-((1 : ℂ) * (fresnelTailC (K * sCoord (3 / 4)) -
            fresnelTailC (K * sCoord (1 / 2 + r0))) / (K : ℂ)))) +
        ((fresnelTailC (K * sCoord (1 / 2 + r0)) - fresnelTailC 0) / (K : ℂ) -
          fresnelTailC (K * sCoord (3 / 4)) / (K : ℂ)) := by ring
    rw [harr]
    exact (((norm_add_le _ _).trans (add_le_add hside ((norm_sub_le _ _).trans
      (add_le_add hp_a hp_b)))).trans_eq
      (by ring : 3 * (1 / 2) / B + (1 / (8 * B) + 2 / B) = (29 / 8) / B)).trans
      (div_le_div_of_nonneg_right (by norm_num) hB_pos.le)
  have hleft : ‖(∫ u in (1 / 4)..(1 / 2 - r0), ew u) - fresnelTailC 0 / (K : ℂ)‖ ≤ 3 / B := by
    have hqm := qSigned_neg_one_bounds (u := 1 / 2 - r0) (by linarith) (by linarith)
    have hside := norm_integral_exp_wPhase_side_sub_le (sgn := -1) (a := 1 / 4) (b := 1 / 2 - r0)
      (Q := 1 / 6) hB_pos (Or.inr rfl) (by linarith) le_rfl (by linarith)
      (fun u hu ↦ by linarith [hu.2]) hqm.1 hqm.2
    have hsb : sCoord (1 / 2 - r0) ≤ 3 / (16 * B) := by
      have hphi := (phiLogQuad_nonpos_bounds (t := -2 * r0) (by linarith) (by linarith)).2
      have hle : phiLogQuad (-2 * r0) ≤ (3 * r0) ^ 2 := by
        have hfrac : (-2 * r0) ^ 2 / (1 + (-2 * r0)) ≤ (-2 * r0) ^ 2 / (1 / 2) :=
          div_le_div_of_nonneg_left (sq_nonneg _) (by norm_num) (by linarith)
        nlinarith
      have hsq : Real.sqrt (phiLogQuad (-2 * r0)) ≤ 3 * r0 :=
        Real.sqrt_le_iff.mpr ⟨by positivity, hle⟩
      dsimp [sCoord]; rw [show 2 * (1 / 2 - r0) - 1 = -2 * r0 by ring]
      have : 3 * r0 / 2 = 3 / (16 * B) := by dsimp [r0]; ring
      linarith
    have hp_b := (norm_fresnelTailC_sub_zero_div_le hK_pos (by dsimp [sCoord]; positivity)).trans
      hsb
    have hsa : 1 / 5 ≤ sCoord (1 / 4) := by
      have hsq : 1 / 2 ≤ Real.sqrt (phiLogQuad (-1 / 2)) := by
        rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1 / 2)]
        exact Real.sqrt_le_sqrt ((by norm_num : (1 / 2 : ℝ) ^ 2 ≤ (-1 / 2) ^ 2).trans
          (phiLogQuad_nonpos_bounds le_rfl (by norm_num)).1)
      dsimp [sCoord]; rw [show 2 * (1 / 4 : ℝ) - 1 = -1 / 2 by norm_num]; linarith
    have hp_a := norm_fresnelTailC_div_sqrt_le hB hsa
    have harr : (∫ u in (1 / 4)..(1 / 2 - r0), ew u) - fresnelTailC 0 / (K : ℂ) =
        ((∫ u in (1 / 4)..(1 / 2 - r0), ew u) -
          (-(((-1 : ℝ) : ℂ) * (fresnelTailC (K * sCoord (1 / 2 - r0)) -
            fresnelTailC (K * sCoord (1 / 4))) / (K : ℂ)))) +
        ((fresnelTailC (K * sCoord (1 / 2 - r0)) - fresnelTailC 0) / (K : ℂ) -
          fresnelTailC (K * sCoord (1 / 4)) / (K : ℂ)) := by push_cast; ring
    rw [harr]
    exact (((norm_add_le _ _).trans (add_le_add hside ((norm_sub_le _ _).trans
      (add_le_add hp_b hp_a)))).trans_eq
      (by ring : 3 * (1 / 6) / B + (3 / (16 * B) + 2 / B) = (43 / 16) / B)).trans
      (div_le_div_of_nonneg_right (by norm_num) hB_pos.le)
  have hmain_eq : c0 * ((2 * fresnelTailC 0) / (K : ℂ)) =
      ((1 / Real.sqrt (2 * B) : ℝ) : ℂ) *
        Complex.exp (Complex.I * ((B * psiPhase (1 / 2) + Real.pi / 4 : ℝ) : ℂ)) := by
    rw [two_mul_fresnelTailC_zero_div hB_pos]; dsimp [c0]
    rw [mul_left_comm, ← Complex.exp_add]; congr 2; push_cast; ring
  have hmid_total : ‖(∫ u in (1 / 4)..(3 / 4), e u) -
      ((1 / Real.sqrt (2 * B) : ℝ) : ℂ) *
        Complex.exp (Complex.I * ((B * psiPhase (1 / 2) + Real.pi / 4 : ℝ) : ℂ))‖ ≤ 8 / B := by
    have hint_e_mid : ∫ u in (1 / 4)..(3 / 4), e u = c0 * ∫ u in (1 / 4)..(3 / 4), ew u := by
      simp_rw [he_eq_ew, intervalIntegral.integral_const_mul]
    rw [hint_e_mid, ← hmain_eq, ← mul_sub, norm_mul, hc0_norm, one_mul, hsplit_mid]
    have hrew : (((∫ u in (1 / 4)..(1 / 2 - r0), ew u) +
          ∫ u in (1 / 2 - r0)..(1 / 2 + r0), ew u) +
          ∫ u in (1 / 2 + r0)..(3 / 4), ew u) - (2 * fresnelTailC 0) / (K : ℂ) =
        (((∫ u in (1 / 4)..(1 / 2 - r0), ew u) - fresnelTailC 0 / (K : ℂ)) +
          ∫ u in (1 / 2 - r0)..(1 / 2 + r0), ew u) +
          ((∫ u in (1 / 2 + r0)..(3 / 4), ew u) - fresnelTailC 0 / (K : ℂ)) := by ring
    rw [hrew]
    exact (((norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans
      (add_le_add hleft hmid_tiny)) hright)).trans_eq
      (by ring : (3 / B + 1 / (4 * B)) + 4 / B = (29 / 4) / B)).trans
      (div_le_div_of_nonneg_right (by norm_num) hB_pos.le)
  rw [hsplit_outer]
  set M : ℂ := ((1 / Real.sqrt (2 * B) : ℝ) : ℂ) *
    Complex.exp (Complex.I * ((B * psiPhase (1 / 2) + Real.pi / 4 : ℝ) : ℂ))
  have harr : ((∫ u in ((N : ℝ)⁻¹)..(1 / 4), e u) + ∫ u in (1 / 4)..(3 / 4), e u) +
        (∫ u in (3 / 4)..1, e u) - M =
      ((∫ u in ((N : ℝ)⁻¹)..(1 / 4), e u) + ((∫ u in (1 / 4)..(3 / 4), e u) - M)) +
        ∫ u in (3 / 4)..1, e u := by ring
  rw [harr]
  exact ((norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans
    (add_le_add houter1 hmid_total)) houter2)).trans_eq (by ring)

/-! ### Unit-interval comparison and stationary-phase asymptotic expansion -/

private lemma norm_apply_sub_integral_unit_le (G G' : ℝ → ℂ) (m : ℝ)
    (hd : ∀ x ∈ Set.Icc m (m + 1), HasDerivAt G (G' x) x)
    (hcont : ContinuousOn G' (Set.Icc m (m + 1))) :
    ‖G m - ∫ x in m..(m + 1), G x‖ ≤ ∫ x in m..(m + 1), ‖G' x‖ := by
  have hm_le : m ≤ m + 1 := by linarith
  have hcont_G : ContinuousOn G (Set.Icc m (m + 1)) := fun x hx ↦
    (hd x hx).continuousAt.continuousWithinAt
  have hint_G := intervalIntegrable_subinterval hcont_G m (m + 1) le_rfl hm_le le_rfl
  rw [← (by simp : ∫ _x in m..(m + 1), G m = G m),
    ← intervalIntegral.integral_sub intervalIntegrable_const hint_G]
  set C : ℝ := ∫ t in m..(m + 1), ‖G' t‖
  refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := C) fun x hx ↦ ?_).trans ?_
  · rw [Set.uIoc_of_le hm_le] at hx
    have hx_lo : m ≤ x := hx.1.le
    have hx_hi : x ≤ m + 1 := hx.2
    have hsub1 : Set.Icc m x ⊆ Set.Icc m (m + 1) := fun t ht ↦ ⟨ht.1, ht.2.trans hx_hi⟩
    have hint1 := intervalIntegrable_subinterval hcont m x le_rfl hx_lo hx_hi
    have hint_n1 := intervalIntegrable_subinterval hcont.norm m x le_rfl hx_lo hx_hi
    have hint_n2 := intervalIntegrable_subinterval hcont.norm x (m + 1) hx_lo hx_hi le_rfl
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun t ht ↦ hd t (hsub1 (Set.uIcc_of_le hx_lo ▸ ht))) hint1
    rw [norm_sub_rev, ← hftc]
    have hsplit := intervalIntegral.integral_add_adjacent_intervals hint_n1 hint_n2
    have hrem_nn := intervalIntegral.integral_nonneg (μ := MeasureTheory.volume) hx_hi
      fun t _ ↦ norm_nonneg (G' t)
    linarith [intervalIntegral.norm_integral_le_integral_norm (μ := MeasureTheory.volume) hx_lo
      (f := G')]
  · rw [show (m + 1) - m = 1 by ring, abs_one, mul_one]

private lemma norm_sum_Ico_sub_integral_le (G G' : ℝ → ℂ) :
    ∀ M : ℕ, 1 ≤ M →
      (∀ x ∈ Set.Icc (1 : ℝ) (M : ℝ), HasDerivAt G (G' x) x) →
      ContinuousOn G' (Set.Icc (1 : ℝ) (M : ℝ)) →
      ‖(∑ n ∈ Finset.Ico 1 M, G (n : ℝ)) - ∫ x in (1 : ℝ)..(M : ℝ), G x‖ ≤
        ∫ x in (1 : ℝ)..(M : ℝ), ‖G' x‖ := by
  refine Nat.le_induction (by simp) fun M hM ih hd hcont ↦ ?_
  have hM_le : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
  have hM_succ : (M : ℝ) ≤ ((M + 1 : ℕ) : ℝ) := by push_cast; linarith
  have hsub1 : Set.Icc (1 : ℝ) (M : ℝ) ⊆ Set.Icc (1 : ℝ) ((M + 1 : ℕ) : ℝ) :=
    fun x hx ↦ ⟨hx.1, hx.2.trans hM_succ⟩
  have hsub2 : Set.Icc (M : ℝ) ((M : ℝ) + 1) ⊆ Set.Icc (1 : ℝ) ((M + 1 : ℕ) : ℝ) :=
    fun x hx ↦ ⟨hM_le.trans hx.1, by push_cast; exact hx.2⟩
  have hcont_G : ContinuousOn G (Set.Icc (1 : ℝ) ((M + 1 : ℕ) : ℝ)) := fun x hx ↦
    (hd x hx).continuousAt.continuousWithinAt
  have hint_G1 := intervalIntegrable_subinterval hcont_G 1 (M : ℝ) le_rfl hM_le hM_succ
  have hint_G2 := intervalIntegrable_subinterval hcont_G (M : ℝ) ((M + 1 : ℕ) : ℝ)
    hM_le hM_succ le_rfl
  have hint_n1 := intervalIntegrable_subinterval hcont.norm 1 (M : ℝ) le_rfl hM_le hM_succ
  have hint_n2 := intervalIntegrable_subinterval hcont.norm (M : ℝ) ((M + 1 : ℕ) : ℝ)
    hM_le hM_succ le_rfl
  have hIco : Finset.Ico 1 (M + 1) = insert M (Finset.Ico 1 M) := by
    ext k; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
  rw [hIco, Finset.sum_insert (by simp),
    ← intervalIntegral.integral_add_adjacent_intervals hint_G1 hint_G2,
    ← intervalIntegral.integral_add_adjacent_intervals hint_n1 hint_n2,
    show (G (M : ℝ) + ∑ n ∈ Finset.Ico 1 M, G (n : ℝ)) -
        ((∫ x in (1 : ℝ)..(M : ℝ), G x) + ∫ x in (M : ℝ)..((M + 1 : ℕ) : ℝ), G x) =
      ((∑ n ∈ Finset.Ico 1 M, G (n : ℝ)) - ∫ x in (1 : ℝ)..(M : ℝ), G x) +
        (G (M : ℝ) - ∫ x in (M : ℝ)..((M + 1 : ℕ) : ℝ), G x) by ring,
    show ((M + 1 : ℕ) : ℝ) = (M : ℝ) + 1 by push_cast; ring]
  exact (norm_add_le _ _).trans (add_le_add
    (ih (fun x hx ↦ hd x (hsub1 hx)) (hcont.mono hsub1))
    (norm_apply_sub_integral_unit_le G G' (M : ℝ) (fun x hx ↦ hd x (hsub2 hx))
      (hcont.mono hsub2)))

private lemma norm_sum_Icc_sub_integral_le (G G' : ℝ → ℂ) {N : ℕ} (hN : 1 ≤ N)
    (hd : ∀ x ∈ Set.Icc (1 : ℝ) (N : ℝ), HasDerivAt G (G' x) x)
    (hcont : ContinuousOn G' (Set.Icc (1 : ℝ) (N : ℝ))) (hGN : ‖G (N : ℝ)‖ ≤ 1) :
    ‖(∑ n ∈ Finset.Icc 1 N, G (n : ℝ)) - ∫ x in (1 : ℝ)..(N : ℝ), G x‖ ≤
      1 + ∫ x in (1 : ℝ)..(N : ℝ), ‖G' x‖ := by
  have hIcc : Finset.Icc 1 N = insert N (Finset.Ico 1 N) := by
    ext k; simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_Ico]; omega
  rw [hIcc, Finset.sum_insert (by simp), add_sub_assoc]
  exact (norm_add_le _ _).trans
    (add_le_add hGN (norm_sum_Ico_sub_integral_le G G' N hN hd hcont))

/-- Quantitative stationary-phase expansion of $S_{f_N}(N, (\log N)/N)$ for all integers
$N \ge 3$, with main term $\frac{N}{\sqrt{2 \log N}} \exp(i((\log N)(\pi + \pi \log 2) -
\pi (\log N)^2 + \pi/4))$ and error $O(N/\log N + (\log N)^2 + 1)$. -/
theorem exists_sharpness_expSum_sub_asymptotic_le :
    ∃ C > 0, ∀ ⦃N : ℕ⦄, 3 ≤ N →
      ‖multExpSum (sharpnessCoeff N) N (sharpnessPhase N) -
          (((N : ℝ) / Real.sqrt (2 * Real.log (N : ℝ)) : ℝ) : ℂ) *
            Complex.exp (Complex.I * ((Real.log (N : ℝ) * (Real.pi + Real.pi * Real.log 2) -
              Real.pi * Real.log (N : ℝ) ^ 2 + Real.pi / 4 : ℝ) : ℂ))‖ ≤
        C * ((N : ℝ) / Real.log (N : ℝ) + Real.log (N : ℝ) ^ 2 + 1) := by
  refine ⟨20, by positivity, fun {N} hN3 ↦ ?_⟩
  set B : ℝ := Real.log (N : ℝ)
  have hB_gt1 : 1 < B := one_lt_log_of_three_le hN3
  have hB_pos : 0 < B := by linarith
  have hNR_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  set mainTerm : ℂ := (((N : ℝ) / Real.sqrt (2 * B) : ℝ) : ℂ) *
    Complex.exp (Complex.I * ((B * (Real.pi + Real.pi * Real.log 2) -
      Real.pi * B ^ 2 + Real.pi / 4 : ℝ) : ℂ))
  rcases lt_or_ge N 10 with hN10 | hN10
  · have hNR_le9 : (N : ℝ) ≤ 9 := by exact_mod_cast (by omega : N ≤ 9)
    have hsum_le : ‖multExpSum (sharpnessCoeff N) N (sharpnessPhase N)‖ ≤ 9 := by
      linarith [(isMontgomeryVaughanClass_one_sharpnessCoeff N).norm_multExpSum_le
        (x := (N : ℝ)) (by exact_mod_cast (by omega : 1 ≤ N)) (sharpnessPhase N)]
    have hmain_le : ‖mainTerm‖ ≤ 9 := by
      dsimp [mainTerm]; rw [norm_mul,
        show Complex.I * ((B * (Real.pi + Real.pi * Real.log 2) - Real.pi * B ^ 2 +
            Real.pi / 4 : ℝ) : ℂ) =
          ((B * (Real.pi + Real.pi * Real.log 2) - Real.pi * B ^ 2 + Real.pi / 4 : ℝ) : ℂ) *
            Complex.I by ring,
        Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
        Real.norm_of_nonneg (by positivity)]
      have hsq1 : 1 ≤ Real.sqrt (2 * B) := by
        rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by linarith)
      exact (div_le_self hNR_pos.le hsq1).trans hNR_le9
    have hrhs_nn : 0 ≤ (N : ℝ) / B + B ^ 2 := by positivity
    exact ((norm_sub_le _ _).trans (add_le_add hsum_le hmain_le)).trans (by linarith)
  · have hB_ge2 : 2 ≤ B := by
      have hexp2 : Real.exp 2 < (N : ℝ) := by
        have he2 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
        have h10 : (10 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN10
        nlinarith [Real.exp_one_lt_d9, Real.exp_pos 1]
      simpa using (Real.log_lt_log (Real.exp_pos 2) hexp2).le
    let G : ℝ → ℂ := fun x ↦
      Complex.exp (Complex.I * ((2 * Real.pi * B * x / (N : ℝ) -
        Real.pi * B * Real.log x : ℝ) : ℂ))
    let G' : ℝ → ℂ := fun x ↦
      Complex.I * ((2 * Real.pi * B / (N : ℝ) - Real.pi * B * x⁻¹ : ℝ) : ℂ) * G x
    have hexpSum_eq : multExpSum (sharpnessCoeff N) N (sharpnessPhase N) =
        ∑ n ∈ Finset.Icc 1 N, G (n : ℝ) := by
      rw [multExpSum_def, Nat.floor_natCast]
      refine Finset.sum_congr rfl fun _ hn ↦ ?_
      rw [sharpnessCoeff_eq_exp N (Finset.mem_Icc.mp hn).1, CircleMethod.stdExp_def,
        sharpnessPhase_def, ← Complex.exp_add]
      dsimp [G, B]; congr 1; push_cast; ring
    have hd_G : ∀ x ∈ Set.Icc (1 : ℝ) (N : ℝ), HasDerivAt G (G' x) x := fun x hx ↦ by
      have hd_phase : HasDerivAt
          (fun t : ℝ ↦ 2 * Real.pi * B * t / (N : ℝ) - Real.pi * B * Real.log t)
          (2 * Real.pi * B / (N : ℝ) - Real.pi * B * x⁻¹) x :=
        (((hasDerivAt_id x).const_mul (2 * Real.pi * B) |>.div_const (N : ℝ)).sub
          ((Real.hasDerivAt_log (zero_lt_one.trans_le hx.1).ne').const_mul
            (Real.pi * B))).congr_deriv (by ring)
      exact ((hasDerivAt_ofReal_comp hd_phase).const_mul Complex.I).cexp.congr_deriv (by ring)
    have hcont_G' : ContinuousOn G' (Set.Icc (1 : ℝ) (N : ℝ)) :=
      (continuousOn_const.mul (Complex.continuous_ofReal.comp_continuousOn
        (continuousOn_const.sub (continuousOn_const.mul
          ((continuousOn_id' (Set.Icc 1 (N : ℝ))).inv₀
            fun _ hx ↦ (zero_lt_one.trans_le hx.1).ne'))))).mul
        (Complex.continuous_exp.comp_continuousOn (continuousOn_const.mul
          (Complex.continuous_ofReal.comp_continuousOn
            (((continuousOn_const.mul
              (continuousOn_id' (Set.Icc 1 (N : ℝ)))).div_const (N : ℝ)).sub
              (continuousOn_const.mul ((continuousOn_id' (Set.Icc 1 (N : ℝ))).log
                fun _ hx ↦ (zero_lt_one.trans_le hx.1).ne'))))))
    have hnorm_G : ∀ x : ℝ, ‖G x‖ = 1 := fun x ↦ by
      dsimp [G]; rw [mul_comm, Complex.norm_exp_ofReal_mul_I]
    have hem := norm_sum_Icc_sub_integral_le G G' (by omega) hd_G hcont_G' (hnorm_G (N : ℝ)).le
    have hint_G'_le : ∫ x in (1 : ℝ)..(N : ℝ), ‖G' x‖ ≤ 3 * Real.pi * B ^ 2 := by
      have h1N : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (by omega : 1 ≤ N)
      have hu1N : Set.uIcc (1 : ℝ) (N : ℝ) = Set.Icc 1 (N : ℝ) := Set.uIcc_of_le h1N
      let ub : ℝ → ℝ := fun x ↦ 2 * Real.pi * B / (N : ℝ) + Real.pi * B * x⁻¹
      have hcont_ub : ContinuousOn ub (Set.Icc 1 (N : ℝ)) :=
        continuousOn_const.add (continuousOn_const.mul
          ((continuousOn_id' (Set.Icc 1 (N : ℝ))).inv₀
            fun _ hx ↦ (zero_lt_one.trans_le hx.1).ne'))
      have hint_ub := intervalIntegrable_subinterval hcont_ub 1 (N : ℝ) le_rfl h1N le_rfl
      have hint_nG' := intervalIntegrable_subinterval hcont_G'.norm 1 (N : ℝ) le_rfl h1N le_rfl
      have hpt : ∀ x ∈ Set.Icc (1 : ℝ) (N : ℝ), ‖G' x‖ ≤ ub x := fun x hx ↦ by
        have hx0 : 0 < x := zero_lt_one.trans_le hx.1
        dsimp [G', ub]
        rw [norm_mul, norm_mul, Complex.norm_I, one_mul, hnorm_G x, mul_one,
          Complex.norm_real, Real.norm_eq_abs]
        exact (abs_sub _ _).trans_eq (by rw [abs_of_pos (by positivity),
          abs_of_pos (by positivity)])
      have hub_ftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun x hx ↦ (((hasDerivAt_id x).const_mul (2 * Real.pi * B / (N : ℝ))).add
          ((Real.hasDerivAt_log (zero_lt_one.trans_le (hu1N ▸ hx).1).ne').const_mul
            (Real.pi * B))).congr_deriv (by dsimp [ub]; ring)) hint_ub
      have hfrac : 2 * Real.pi * B * (((N : ℝ) - 1) / (N : ℝ)) ≤ 2 * Real.pi * B * 1 :=
        mul_le_mul_of_nonneg_left ((div_le_one hNR_pos).mpr (by linarith)) (by positivity)
      have hB_sq_ge : 2 * Real.pi * B ≤ 2 * Real.pi * B ^ 2 :=
        mul_le_mul_of_nonneg_left (by nlinarith) (by positivity)
      calc ∫ x in (1 : ℝ)..(N : ℝ), ‖G' x‖
          ≤ ∫ x in (1 : ℝ)..(N : ℝ), ub x :=
            intervalIntegral.integral_mono_on h1N hint_nG' hint_ub hpt
        _ = 2 * Real.pi * B * (((N : ℝ) - 1) / (N : ℝ)) + Real.pi * B ^ 2 := by
            rw [hub_ftc]; simp only [Pi.add_apply, id_eq, Real.log_one]; dsimp [B]; ring
        _ ≤ 3 * Real.pi * B ^ 2 := by linarith
    have hrescale : ∫ x in (1 : ℝ)..(N : ℝ), G x =
        ((N : ℝ) : ℂ) * Complex.exp (-Complex.I * ((Real.pi * B ^ 2 : ℝ) : ℂ)) *
          ∫ u in ((N : ℝ)⁻¹)..1, Complex.exp (Complex.I * ((B * psiPhase u : ℝ) : ℂ)) := by
      have hsmul := intervalIntegral.smul_integral_comp_mul_left (c := (N : ℝ))
        (a := (N : ℝ)⁻¹) (b := 1) (f := G)
      rw [mul_inv_cancel₀ hNR_pos.ne', mul_one, Complex.real_smul] at hsmul
      rw [← hsmul, mul_assoc]; congr 1
      have hcongr : ∫ u in ((N : ℝ)⁻¹)..1, G ((N : ℝ) * u) =
          ∫ u in ((N : ℝ)⁻¹)..1,
            Complex.exp (-Complex.I * ((Real.pi * B ^ 2 : ℝ) : ℂ)) *
              Complex.exp (Complex.I * ((B * psiPhase u : ℝ) : ℂ)) := by
        refine intervalIntegral.integral_congr fun u hu ↦ ?_
        have hle_inv : (N : ℝ)⁻¹ ≤ 1 :=
          inv_le_one_of_one_le₀ (by exact_mod_cast (by omega : 1 ≤ N))
        rw [Set.uIcc_of_le hle_inv] at hu
        have hu0 : 0 < u := (inv_pos.mpr hNR_pos).trans_le hu.1
        dsimp [G, psiPhase]
        rw [← Complex.exp_add, show 2 * Real.pi * B * ((N : ℝ) * u) / (N : ℝ) =
          2 * Real.pi * B * u by field_simp [hNR_pos.ne'], Real.log_mul hNR_pos.ne' hu0.ne']
        congr 1; dsimp [B]; push_cast; ring
      rw [hcongr, intervalIntegral.integral_const_mul]
    have hmain_factor : mainTerm =
        ((N : ℝ) : ℂ) * Complex.exp (-Complex.I * ((Real.pi * B ^ 2 : ℝ) : ℂ)) *
          (((1 / Real.sqrt (2 * B) : ℝ) : ℂ) *
            Complex.exp (Complex.I * ((B * psiPhase (1 / 2) + Real.pi / 4 : ℝ) : ℂ))) := by
      dsimp [mainTerm]
      rw [psiPhase_half, show (((N : ℝ) / Real.sqrt (2 * B) : ℝ) : ℂ) =
        ((N : ℝ) : ℂ) * ((1 / Real.sqrt (2 * B) : ℝ) : ℂ) by push_cast; ring,
        mul_mul_mul_comm, ← Complex.exp_add]
      congr 2; push_cast; ring
    have hsp_scaled : ‖(∫ x in (1 : ℝ)..(N : ℝ), G x) - mainTerm‖ ≤ 11 * ((N : ℝ) / B) := by
      rw [hrescale, hmain_factor, ← mul_sub, norm_mul, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg hNR_pos.le,
        show -Complex.I * ((Real.pi * B ^ 2 : ℝ) : ℂ) =
          ((-Real.pi * B ^ 2 : ℝ) : ℂ) * Complex.I by push_cast; ring,
        Complex.norm_exp_ofReal_mul_I, mul_one]
      exact (mul_le_mul_of_nonneg_left (norm_integral_exp_psi_sub_le hN10 hB_ge2)
        hNR_pos.le).trans_eq (by ring)
    have hpi4 : Real.pi < 4 := Real.pi_lt_four
    rw [hexpSum_eq]
    calc ‖(∑ n ∈ Finset.Icc 1 N, G (n : ℝ)) - mainTerm‖
        = ‖((∑ n ∈ Finset.Icc 1 N, G (n : ℝ)) - ∫ x in (1 : ℝ)..(N : ℝ), G x) +
            ((∫ x in (1 : ℝ)..(N : ℝ), G x) - mainTerm)‖ := by rw [sub_add_sub_cancel]
      _ ≤ (1 + 3 * Real.pi * B ^ 2) + 11 * ((N : ℝ) / B) :=
          (norm_add_le _ _).trans (add_le_add (hem.trans (add_le_add le_rfl hint_G'_le))
            hsp_scaled)
      _ ≤ 20 * ((N : ℝ) / B + B ^ 2 + 1) := by
          have : 0 ≤ (N : ℝ) / B := by positivity
          nlinarith [sq_nonneg B]

private lemma tendsto_sqrt_two_div_sqrt_log_atTop :
    Filter.Tendsto (fun N : ℕ ↦ Real.sqrt 2 / Real.sqrt (Real.log (N : ℝ)))
      Filter.atTop (nhds 0) := by
  simpa [div_eq_mul_inv] using tendsto_const_nhds.mul (tendsto_inv_atTop_zero.comp
    (Real.tendsto_sqrt_atTop.comp (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)))

/-- Asymptotic equivalence $|S_{f_N}(N, (\log N)/N)| \sim N / \sqrt{2 \log N}$ as
$N \to \infty$. -/
theorem tendsto_norm_sharpness_expSum_div_atTop :
    Filter.Tendsto
      (fun N : ℕ ↦
        ‖multExpSum (sharpnessCoeff N) N (sharpnessPhase N)‖ /
          ((N : ℝ) / Real.sqrt (2 * Real.log (N : ℝ))))
      Filter.atTop (nhds 1) := by
  obtain ⟨C, hC_pos, hC⟩ := exists_sharpness_expSum_sub_asymptotic_le
  have ht_log3 : Filter.Tendsto (fun N : ℕ ↦ Real.log (N : ℝ) ^ 3 / (N : ℝ))
      Filter.atTop (nhds 0) :=
    isLittleO_log_cube_id.tendsto_div_nhds_zero.comp tendsto_natCast_atTop_atTop
  have ht2 : Filter.Tendsto
      (fun N : ℕ ↦ C * (Real.sqrt 2 / Real.sqrt (Real.log (N : ℝ)) +
        4 * (Real.log (N : ℝ) ^ 3 / (N : ℝ)))) Filter.atTop (nhds 0) := by
    simpa using tendsto_const_nhds.mul
      (tendsto_sqrt_two_div_sqrt_log_atTop.add (tendsto_const_nhds.mul ht_log3))
  have hsub0 : Filter.Tendsto
      (fun N : ℕ ↦ ‖multExpSum (sharpnessCoeff N) N (sharpnessPhase N)‖ /
        ((N : ℝ) / Real.sqrt (2 * Real.log (N : ℝ))) - 1) Filter.atTop (nhds 0) := by
    refine squeeze_zero_norm' ?_ ht2
    filter_upwards [Filter.eventually_ge_atTop 3] with N hN
    set B : ℝ := Real.log (N : ℝ)
    have hB1 : 1 < B := one_lt_log_of_three_le hN
    have hB_pos : 0 < B := by linarith
    have hNR_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
    set M : ℝ := (N : ℝ) / Real.sqrt (2 * B)
    have hM_pos : 0 < M := by positivity
    set Z : ℂ := (M : ℂ) * Complex.exp (Complex.I *
      ((B * (Real.pi + Real.pi * Real.log 2) - Real.pi * B ^ 2 + Real.pi / 4 : ℝ) : ℂ))
    have hZ_norm : ‖Z‖ = M := by
      dsimp [Z]
      rw [norm_mul,
        show Complex.I * ((B * (Real.pi + Real.pi * Real.log 2) - Real.pi * B ^ 2 +
            Real.pi / 4 : ℝ) : ℂ) =
          ((B * (Real.pi + Real.pi * Real.log 2) - Real.pi * B ^ 2 + Real.pi / 4 : ℝ) : ℂ) *
            Complex.I by ring,
        Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real, Real.norm_of_nonneg hM_pos.le]
    have hdiff : |‖multExpSum (sharpnessCoeff N) N (sharpnessPhase N)‖ - M| ≤
        C * ((N : ℝ) / B + B ^ 2 + 1) := by
      rw [← hZ_norm]; exact (abs_norm_sub_norm_le _ _).trans (hC hN)
    rw [Real.norm_eq_abs, show ‖multExpSum (sharpnessCoeff N) N (sharpnessPhase N)‖ / M - 1 =
      (‖multExpSum (sharpnessCoeff N) N (sharpnessPhase N)‖ - M) / M by field_simp [hM_pos.ne'],
      abs_div, abs_of_pos hM_pos]
    refine ((div_le_div_of_nonneg_right hdiff hM_pos.le).trans_eq
      (by ring : (C * ((N : ℝ) / B + B ^ 2 + 1)) / M =
        C * (((N : ℝ) / B) / M + (B ^ 2 / M + 1 / M)))).trans
      (mul_le_mul_of_nonneg_left ?_ hC_pos.le)
    have h1 : ((N : ℝ) / B) / M = Real.sqrt 2 / Real.sqrt B := by
      dsimp [M]; rw [Real.sqrt_mul (by norm_num) B]
      field_simp [hNR_pos.ne', hB_pos.ne', (Real.sqrt_pos.mpr hB_pos).ne']
      exact Real.sq_sqrt hB_pos.le
    have hsq2B : Real.sqrt (2 * B) ≤ 2 * B := by
      simpa [Real.sqrt_sq (by positivity : 0 ≤ 2 * B)] using
        Real.sqrt_le_sqrt (by nlinarith : 2 * B ≤ (2 * B) ^ 2)
    have h2 : B ^ 2 / M + 1 / M ≤ 4 * (B ^ 3 / (N : ℝ)) := by
      dsimp [M]
      rw [div_div_eq_mul_div, one_div_div, ← add_div,
        show 4 * (B ^ 3 / (N : ℝ)) = (4 * B ^ 3) / (N : ℝ) by ring]
      exact div_le_div_of_nonneg_right (by nlinarith [sq_nonneg (B - 1)]) hNR_pos.le
    linarith
  simpa using hsub0.add_const (1 : ℝ)

/-! ### Uniform refutation of stronger displacement exponents $B^{-1/2 - \varepsilon}$ -/

/-- For every $A \ge 1$ and every $\varepsilon > 0$, no uniform bound of the form
$|S_f(N, a + \beta)| \le C (N/\log N + N / \max(1, N|\beta|)^{1/2 + \varepsilon})$ holds across
$f \in \mathcal{F}_A$, integers $N \ge 3$ with $1 \le N / (\log N)^3$, $a \in \mathbb{Z}$, and
$|\beta| \le (\log N)^3 / N$ (corresponding to $r = 1$). -/
theorem not_exists_stronger_displacement_exponent_r_eq_one {A ε : ℝ} (hA : 1 ≤ A) (hε : 0 < ε) :
    ¬ ∃ C > 0, ∀ ⦃f : ℕ → ℂ⦄ ⦃N : ℕ⦄ ⦃a : ℤ⦄ ⦃β : ℝ⦄,
      IsMontgomeryVaughanClass A f → 3 ≤ N →
      1 ≤ (N : ℝ) / Real.log (N : ℝ) ^ 3 →
      |β| ≤ 1 / ((N : ℝ) / Real.log (N : ℝ) ^ 3) →
      ‖multExpSum f N ((a : ℝ) + β)‖ ≤
        C * ((N : ℝ) / Real.log (N : ℝ) +
          (N : ℝ) / max 1 ((N : ℝ) * |β|) ^ ((1 : ℝ) / 2 + ε)) := by
  rintro ⟨C, hC_pos, hbound⟩
  have h2 : Filter.Tendsto (fun N : ℕ ↦ Real.sqrt 2 / Real.log (N : ℝ) ^ ε)
      Filter.atTop (nhds 0) := by
    simpa [div_eq_mul_inv] using tendsto_const_nhds.mul (tendsto_inv_atTop_zero.comp
      ((tendsto_rpow_atTop hε).comp (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)))
  have hrhs_lim : Filter.Tendsto
      (fun N : ℕ ↦ C * (Real.sqrt 2 / Real.sqrt (Real.log (N : ℝ)) +
        Real.sqrt 2 / Real.log (N : ℝ) ^ ε)) Filter.atTop (nhds 0) := by
    simpa using tendsto_const_nhds.mul (tendsto_sqrt_two_div_sqrt_log_atTop.add h2)
  have hev_lhs := tendsto_norm_sharpness_expSum_div_atTop.eventually
    (Ioi_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1))
  have hev_rhs := hrhs_lim.eventually (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))
  obtain ⟨N, ⟨⟨⟨hlhs, hrhs⟩, hQ0⟩, hN3⟩⟩ :=
    (((hev_lhs.and hev_rhs).and eventually_one_le_div_log_cube).and
      (Filter.eventually_ge_atTop 3)).exists
  have hspec := hbound ((isMontgomeryVaughanClass_one_sharpnessCoeff N).mono hA) hN3 hQ0
    (abs_sharpnessPhase_le_inv_div_log_cube hN3) (a := 0)
  rw [Int.cast_zero, zero_add, max_one_mul_abs_sharpnessPhase hN3] at hspec
  set B : ℝ := Real.log (N : ℝ)
  have hB_pos : 0 < B := zero_lt_one.trans (one_lt_log_of_three_le hN3)
  have hNR_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  set M : ℝ := (N : ℝ) / Real.sqrt (2 * B)
  have hM_pos : 0 < M := by positivity
  have hdiv := div_le_div_of_nonneg_right hspec hM_pos.le
  have hrhs_eq : (C * ((N : ℝ) / B + (N : ℝ) / B ^ ((1 : ℝ) / 2 + ε))) / M =
      C * (Real.sqrt 2 / Real.sqrt B + Real.sqrt 2 / B ^ ε) := by
    dsimp [M]
    rw [Real.sqrt_mul (by norm_num) B, Real.rpow_add hB_pos, ← Real.sqrt_eq_rpow]
    have hsqB_ne : Real.sqrt B ≠ 0 := (Real.sqrt_pos.mpr hB_pos).ne'
    have hrpow_ne : B ^ ε ≠ 0 := (Real.rpow_pos_of_pos hB_pos ε).ne'
    field_simp [hNR_pos.ne', hB_pos.ne', hsqB_ne, hrpow_ne]
    calc Real.sqrt B * (Real.sqrt B * B ^ ε + B)
        = (Real.sqrt B * Real.sqrt B) * B ^ ε + Real.sqrt B * B := by ring
      _ = B * (B ^ ε + Real.sqrt B) := by rw [Real.mul_self_sqrt hB_pos.le]; ring
  rw [hrhs_eq] at hdiv
  linarith

/-- Uniform refutation of replacing $B^{-1/2}$ by $B^{-1/2 - \varepsilon}$ ($\varepsilon > 0$) in
the main effective exponential-sum bound over $\mathcal{F}_1$. -/
theorem not_exists_stronger_displacement_exponent {ε : ℝ} (hε : 0 < ε) :
    ¬ ∃ C > 0, ∀ ⦃f : ℕ → ℂ⦄ ⦃N : ℕ⦄ ⦃a : ℤ⦄ ⦃r : ℕ⦄ ⦃β : ℝ⦄,
      IsMontgomeryVaughanClass 1 f → 3 ≤ N →
      IsCoprime a (r : ℤ) → 1 ≤ r → (r : ℝ) ≤ (N : ℝ) / Real.log (N : ℝ) ^ 3 →
      |β| ≤ 1 / ((r : ℝ) * ((N : ℝ) / Real.log (N : ℝ) ^ 3)) →
      ‖multExpSum f N ((a : ℝ) / (r : ℝ) + β)‖ ≤
        C * ((N : ℝ) / Real.log (N : ℝ) +
          (N : ℝ) / (Real.sqrt (r.totient : ℝ) *
            max 1 ((N : ℝ) * |β|) ^ ((1 : ℝ) / 2 + ε))) := by
  intro ⟨C, hC_pos, h⟩
  refine not_exists_stronger_displacement_exponent_r_eq_one (A := 1) le_rfl hε
    ⟨C, hC_pos, fun {f N a β} hf hN hQ0 hβ ↦ ?_⟩
  have hspec := @h f N a 1 β hf hN isCoprime_one_right le_rfl (by simpa using hQ0)
    (by simpa using hβ)
  simpa using hspec

/-- Equivalent square-root formulation of `not_exists_stronger_displacement_exponent` refuting
$\sqrt{\varphi(r) B^{1 + 2\varepsilon}}$ in the denominator for every $\varepsilon > 0$. -/
theorem not_exists_stronger_displacement_exponent_sqrt {ε : ℝ} (hε : 0 < ε) :
    ¬ ∃ C > 0, ∀ ⦃f : ℕ → ℂ⦄ ⦃N : ℕ⦄ ⦃a : ℤ⦄ ⦃r : ℕ⦄ ⦃β : ℝ⦄,
      IsMontgomeryVaughanClass 1 f → 3 ≤ N →
      IsCoprime a (r : ℤ) → 1 ≤ r → (r : ℝ) ≤ (N : ℝ) / Real.log (N : ℝ) ^ 3 →
      |β| ≤ 1 / ((r : ℝ) * ((N : ℝ) / Real.log (N : ℝ) ^ 3)) →
      ‖multExpSum f N ((a : ℝ) / (r : ℝ) + β)‖ ≤
        C * ((N : ℝ) / Real.log (N : ℝ) +
          (N : ℝ) / Real.sqrt ((r.totient : ℝ) * max 1 ((N : ℝ) * |β|) ^ (1 + 2 * ε))) := by
  intro ⟨C, hC_pos, h⟩
  refine not_exists_stronger_displacement_exponent hε ⟨C, hC_pos, fun {f N a r β} hf hN hc hr
    hrQ hβ ↦ ?_⟩
  set B : ℝ := max 1 ((N : ℝ) * |β|)
  have hB_pos : 0 < B := zero_lt_one.trans_le (le_max_left _ _)
  have hsqrt_eq : Real.sqrt ((r.totient : ℝ) * B ^ (1 + 2 * ε)) =
      Real.sqrt (r.totient : ℝ) * B ^ ((1 : ℝ) / 2 + ε) := by
    rw [Real.sqrt_mul (Nat.cast_nonneg _), Real.sqrt_eq_rpow (B ^ (1 + 2 * ε)),
      ← Real.rpow_mul hB_pos.le]
    congr 2; ring
  simpa [B, hsqrt_eq] using h hf hN hc hr hrQ hβ

end Papers.arxiv_2609_11070

end
