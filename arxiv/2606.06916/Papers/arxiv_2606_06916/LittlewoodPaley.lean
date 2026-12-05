module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nicholas Gismondi, Kunyi, Ma, Mandon
   Pathak, Alexandru F. Radu, "Non-unique solutions to the periodic gKdV equation",
   arXiv:2606.06916, https://arxiv.org/abs/2606.06916. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Topology.Algebra.Support
public import Papers.arxiv_2606_06916.Defs

import Mathlib.Analysis.Calculus.BumpFunction.Basic
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Fourier.PoissonSummation
import Mathlib.Analysis.PSeries
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Function.LpSpace.Indicator
import Mathlib.MeasureTheory.Group.Integral
import TauCeti.Analysis.Convolution.Young
import TauCeti.Analysis.Fourier.AddCircle

/-!
# Periodic Littlewood–Paley Projectors and Uniform $L^p$ Bounds

Smooth radial bump, dyadic shells, spatial/spacetime Littlewood–Paley projectors on
$\mathbb{T} = \mathbb{R}/\mathbb{Z}$ (`gkdv.tex`, `\label{def:projs}` L505–528), uniform $L^p$
bounds (`\label{lem:proj}` L534–536 via Poisson summation and Young's inequality), strong $L^p$
convergence ($1 \le p < \infty$), super-polynomial decay of smooth high-frequency tails, and
formal witness for the L520 erratum (summing from $k = 1$ annihilates $|\xi| = 1$).
-/

public section
noncomputable section

open Complex MeasureTheory AddCircle Set Filter Topology TauCeti
open scoped ContDiff ENNReal FourierTransform SchwartzMap Convolution

namespace Papers.arxiv_2606_06916

private theorem cont_int {E : Type*} [NormedAddCommGroup E]
    {f : UnitCircle → E} (hf : Continuous f) : Integrable f circleMeasure :=
  hf.integrable_of_hasCompactSupport (.of_compactSpace _)
private theorem realFourierCoeff_sub_of_int {f g : UnitCircle → ℝ}
    (hf : Integrable f circleMeasure) (hg : Integrable g circleMeasure) (ξ : ℤ) :
    realFourierCoeff (fun x ↦ f x - g x) ξ = realFourierCoeff f ξ - realFourierCoeff g ξ := by
  simpa [sub_eq_add_neg, neg_one_mul] using
    (realFourierCoeff_add hf (hg.const_mul (-1)) ξ).trans
      (by rw [realFourierCoeff_smul (-1) g ξ]; simp)
private theorem eq_of_realFourierCoeff_eq {f g : UnitCircle → ℝ} (hf : Continuous f)
    (hg : Continuous g) (h : ∀ ξ, realFourierCoeff f ξ = realFourierCoeff g ξ) : f = g := by
  have h0 : ContinuousMap.mk (fun x : UnitCircle ↦ ((f x - g x : ℝ) : ℂ))
      (Complex.continuous_ofReal.comp (hf.sub hg)) = 0 :=
    ContinuousMap.eq_zero_of_forall_fourierCoeff_eq_zero _ fun ξ ↦ by
      change fourierCoeff (fun x : UnitCircle ↦ ((f x - g x : ℝ) : ℂ)) ξ = 0
      rw [← realFourierCoeff_apply, realFourierCoeff_sub_of_int (cont_int hf) (cont_int hg), h,
        sub_self]
  ext x; simpa [sub_eq_zero] using congrArg (fun F : C(UnitCircle, ℂ) ↦ F x) h0
private theorem ofReal_re_eq (z : ℂ) :
    (z.re : ℂ) = (1 / 2 : ℂ) * z + (1 / 2 : ℂ) * starRingEnd ℂ z := by
  have h := Complex.add_conj z; rw [Complex.ofReal_mul, Complex.ofReal_ofNat] at h
  linear_combination (1 / 2 : ℂ) * h.symm

/-! ### 1. Smooth Radial Bump, Dyadic Shells, and Cutoff Multipliers (`def:projs`) -/

private def lpBaseBump : ContDiffBump (0 : ℝ) := ⟨6 / 7, 1, by norm_num, by norm_num⟩

/-- Smooth even radial bump $\chi \colon \mathbb{R} \to [0, 1]$ with $\chi = 1$ on $[-6/7, 6/7]$
and $\chi = 0$ outside $(-1, 1)$. -/
def lpRadialBump (ξ : ℝ) : ℝ := lpBaseBump ξ
theorem lpRadialBump_smooth : ContDiff ℝ ∞ lpRadialBump := lpBaseBump.contDiff
theorem lpRadialBump_hasCompactSupport : HasCompactSupport lpRadialBump :=
  lpBaseBump.hasCompactSupport
theorem lpRadialBump_even (ξ : ℝ) : lpRadialBump (-ξ) = lpRadialBump ξ := lpBaseBump.neg ξ
theorem lpRadialBump_nonneg (ξ : ℝ) : 0 ≤ lpRadialBump ξ := lpBaseBump.nonneg
theorem lpRadialBump_le_one (ξ : ℝ) : lpRadialBump ξ ≤ 1 := lpBaseBump.le_one
theorem lpRadialBump_eq_one {ξ : ℝ} (h : |ξ| ≤ 6 / 7) : lpRadialBump ξ = 1 :=
  lpBaseBump.one_of_mem_closedBall (by simpa [Metric.mem_closedBall, Real.dist_eq, lpBaseBump])
theorem lpRadialBump_eq_zero {ξ : ℝ} (h : 1 ≤ |ξ|) : lpRadialBump ξ = 0 :=
  lpBaseBump.zero_of_le_dist (by simpa [Real.dist_eq, lpBaseBump] using h)

/-- Smooth even dyadic shell bump $\varphi(\xi) = \chi(\xi/2) - \chi(\xi)$. -/
def lpShellBump (ξ : ℝ) : ℝ := lpRadialBump (ξ / 2) - lpRadialBump ξ
theorem lpShellBump_def (ξ : ℝ) : lpShellBump ξ = lpRadialBump (ξ / 2) - lpRadialBump ξ := by rfl
theorem lpShellBump_smooth : ContDiff ℝ ∞ lpShellBump :=
  (lpRadialBump_smooth.comp (contDiff_id.div_const 2)).sub lpRadialBump_smooth
theorem lpShellBump_even (ξ : ℝ) : lpShellBump (-ξ) = lpShellBump ξ := by
  simp only [lpShellBump_def, neg_div, lpRadialBump_even]
theorem lpShellBump_nonneg (ξ : ℝ) : 0 ≤ lpShellBump ξ := by
  rw [lpShellBump_def]; rcases le_total |ξ| (12 / 7) with h | h
  · rw [lpRadialBump_eq_one (by rw [abs_div, abs_two]; linarith)]; linarith [lpRadialBump_le_one ξ]
  · rw [lpRadialBump_eq_zero (ξ := ξ) (by linarith), sub_zero]; exact lpRadialBump_nonneg _
theorem lpShellBump_le_one (ξ : ℝ) : lpShellBump ξ ≤ 1 := by
  rw [lpShellBump_def]; linarith [lpRadialBump_le_one (ξ / 2), lpRadialBump_nonneg ξ]
theorem lpShellBump_eq_zero_of_le {ξ : ℝ} (h : |ξ| ≤ 6 / 7) : lpShellBump ξ = 0 := by
  rw [lpShellBump_def, lpRadialBump_eq_one (by rw [abs_div, abs_two]; linarith),
    lpRadialBump_eq_one h, sub_self]
theorem lpShellBump_eq_zero_of_ge {ξ : ℝ} (h : 2 ≤ |ξ|) : lpShellBump ξ = 0 := by
  rw [lpShellBump_def, lpRadialBump_eq_zero (by rw [abs_div, abs_two]; linarith),
    lpRadialBump_eq_zero (by linarith), sub_self]
theorem lpShellBump_eq_one {ξ : ℝ} (h1 : 1 ≤ |ξ|) (h2 : |ξ| ≤ 12 / 7) : lpShellBump ξ = 1 := by
  rw [lpShellBump_def, lpRadialBump_eq_one (by rw [abs_div, abs_two]; linarith),
    lpRadialBump_eq_zero h1, sub_zero]
theorem lpShellBump_hasCompactSupport : HasCompactSupport lpShellBump :=
  HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := (-2 : ℝ)) (b := 2))
    fun _ hξ ↦ abs_le.1 (lt_of_not_ge fun hge ↦ hξ (lpShellBump_eq_zero_of_ge hge)).le

/-- Dyadic shell multiplier $\varphi_j(\xi) = \varphi(2^{-j} \xi)$. -/
def lpShellMult (j : ℕ) (ξ : ℤ) : ℝ := lpShellBump ((2 : ℝ) ^ (-(j : ℤ)) * (ξ : ℝ))
theorem lpShellMult_def (j : ℕ) (ξ : ℤ) :
    lpShellMult j ξ = lpShellBump ((2 : ℝ) ^ (-(j : ℤ)) * (ξ : ℝ)) := by rfl
theorem lpShellMult_eq_div (j : ℕ) (ξ : ℤ) :
    lpShellMult j ξ = lpShellBump ((ξ : ℝ) / (2 : ℝ) ^ j) := by
  rw [lpShellMult_def, zpow_neg, zpow_natCast, inv_mul_eq_div]
theorem lpShellMult_nonneg (j : ℕ) (ξ : ℤ) : 0 ≤ lpShellMult j ξ := lpShellBump_nonneg _
theorem lpShellMult_le_one (j : ℕ) (ξ : ℤ) : lpShellMult j ξ ≤ 1 := lpShellBump_le_one _
theorem lpShellMult_even (j : ℕ) (ξ : ℤ) : lpShellMult j (-ξ) = lpShellMult j ξ := by
  simp only [lpShellMult_eq_div, Int.cast_neg, neg_div, lpShellBump_even]

/-- Disjointness of non-adjacent dyadic shells. -/
theorem lpShellMult_mul_eq_zero {j j' : ℕ} (h : 2 ≤ Int.natAbs ((j : ℤ) - j')) (ξ : ℤ) :
    lpShellMult j ξ * lpShellMult j' ξ = 0 := by
  suffices ∀ a b : ℕ, a + 2 ≤ b → lpShellMult a ξ * lpShellMult b ξ = 0 by
    rcases le_total j j' with _ | _ <;> [exact this j j' (by omega);
      (rw [mul_comm]; exact this j' j (by omega))]
  intro a b hab; by_contra hne
  have ha := lt_of_not_ge fun hge ↦
    left_ne_zero_of_mul hne (by rw [lpShellMult_eq_div]; exact lpShellBump_eq_zero_of_ge hge)
  have hb := lt_of_not_ge fun hle ↦
    right_ne_zero_of_mul hne (by rw [lpShellMult_eq_div]; exact lpShellBump_eq_zero_of_le hle)
  rw [abs_div, abs_of_pos (pow_pos (zero_lt_two (α := ℝ)) a),
    div_lt_iff₀ (pow_pos (zero_lt_two (α := ℝ)) a)] at ha
  rw [abs_div, abs_of_pos (pow_pos (zero_lt_two (α := ℝ)) b),
    lt_div_iff₀ (pow_pos (zero_lt_two (α := ℝ)) b)] at hb
  have hpow : (2 : ℝ) ^ (a + 2) ≤ 2 ^ b := pow_le_pow_right₀ (by norm_num) hab
  rw [pow_add] at hpow; norm_num at hpow
  have hpos : (0 : ℝ) < 2 ^ a := by positivity
  linarith [show (2 : ℝ) ^ a * 4 ≤ (2 : ℝ) ^ b from hpow]

/-- Repaired telescoping sum starting at $k = 0$:
$\mathbf{1}_{\xi = 0} + \sum_{k=0}^j \varphi_k(\xi) = \chi(\xi / (2 \cdot 2^j))$. -/
theorem lpShellMult_telescoping (j : ℕ) (ξ : ℤ) :
    (if ξ = 0 then (1 : ℝ) else 0) + ∑ k ∈ Finset.range (j + 1), lpShellMult k ξ =
      lpRadialBump ((ξ : ℝ) / (2 * (2 : ℝ) ^ j)) := by
  by_cases hξ : ξ = 0
  · subst hξ
    have hsum0 : ∑ k ∈ Finset.range (j + 1), lpShellMult k 0 = 0 :=
      Finset.sum_eq_zero fun k _ ↦ by
        rw [lpShellMult_eq_div, Int.cast_zero, zero_div]
        exact lpShellBump_eq_zero_of_le (by norm_num)
    simp [hsum0, lpRadialBump_eq_one (by norm_num : |(0 : ℝ)| ≤ 6 / 7)]
  · simp only [hξ, ↓reduceIte, zero_add]
    have hterm (k : ℕ) : lpShellMult k ξ =
        lpRadialBump ((ξ : ℝ) / 2 ^ (k + 1)) - lpRadialBump ((ξ : ℝ) / 2 ^ k) := by
      rw [lpShellMult_eq_div, lpShellBump_def, div_div, pow_succ]
    have h0 : lpRadialBump ((ξ : ℝ) / (2 : ℝ) ^ 0) = 0 := by
      rw [pow_zero, div_one]; exact lpRadialBump_eq_zero (by exact_mod_cast Int.one_le_abs hξ)
    simp_rw [hterm, Finset.sum_range_sub (fun k ↦ lpRadialBump ((ξ : ℝ) / (2 : ℝ) ^ k))]
    rw [h0, sub_zero, pow_succ']

/-- Dyadic partition of unity on nonzero frequencies: $\sum_{j \ge 0} \varphi_j(\xi) = 1$. -/
theorem hasSum_lpShellMult {ξ : ℤ} (hξ : ξ ≠ 0) : HasSum (fun j : ℕ ↦ lpShellMult j ξ) 1 := by
  let N : ℕ := ξ.natAbs + 1
  have hle_pow : |(ξ : ℝ)| ≤ (6 / 7 : ℝ) * (2 * (2 : ℝ) ^ N) := by
    have hnat : (ξ.natAbs : ℝ) < (2 : ℝ) ^ ξ.natAbs := by exact_mod_cast Nat.lt_two_pow_self
    rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast, show (2 : ℝ) ^ N = 2 * 2 ^ ξ.natAbs
      from pow_succ' 2 ξ.natAbs]; linarith
  have hsum_val : ∑ k ∈ Finset.range (N + 1), lpShellMult k ξ = 1 := by
    have ht := lpShellMult_telescoping N ξ; simp only [hξ, ↓reduceIte, zero_add] at ht
    rw [ht]; apply lpRadialBump_eq_one
    have hden : 0 < (2 : ℝ) * (2 : ℝ) ^ N :=
      mul_pos (zero_lt_two (α := ℝ)) (pow_pos (zero_lt_two (α := ℝ)) N)
    rwa [abs_div, abs_of_pos hden, div_le_iff₀ hden]
  rw [← hsum_val]; refine hasSum_sum_of_ne_finset_zero fun j hj ↦ ?_
  rw [Finset.mem_range, not_lt] at hj; rw [lpShellMult_eq_div]; apply lpShellBump_eq_zero_of_le
  have hpow : 2 * (2 : ℝ) ^ N ≤ 2 ^ j :=
    (pow_succ' (2 : ℝ) N).symm.trans_le (pow_le_pow_right₀ (by norm_num) hj)
  rw [abs_div, abs_of_pos (pow_pos (zero_lt_two (α := ℝ)) j),
    div_le_iff₀ (pow_pos (zero_lt_two (α := ℝ)) j)]; linarith

theorem tsum_abs_lpShellMult {ξ : ℤ} (hξ : ξ ≠ 0) : ∑' j : ℕ, |lpShellMult j ξ| = 1 := by
  simp_rw [abs_of_nonneg (lpShellMult_nonneg _ ξ)]; exact (hasSum_lpShellMult hξ).tsum_eq

/-- Smooth frequency cutoff multiplier $m_{\le \Lambda}(\xi) = \chi(\xi/(2\Lambda))$ for
$\Lambda > 0$ (and $\mathbf{1}_{\xi = 0}$ for $\Lambda \le 0$). -/
def lpCutoffMult (Λ : ℝ) (ξ : ℤ) : ℝ :=
  if Λ ≤ 0 then (if ξ = 0 then 1 else 0) else lpRadialBump ((ξ : ℝ) / (2 * Λ))
theorem lpCutoffMult_nonneg (Λ : ℝ) (ξ : ℤ) : 0 ≤ lpCutoffMult Λ ξ := by
  unfold lpCutoffMult
  split_ifs <;> first | exact zero_le_one | exact le_rfl | exact lpRadialBump_nonneg _
theorem lpCutoffMult_le_one (Λ : ℝ) (ξ : ℤ) : lpCutoffMult Λ ξ ≤ 1 := by
  unfold lpCutoffMult
  split_ifs <;> first | exact le_rfl | exact zero_le_one | exact lpRadialBump_le_one _
@[simp] theorem lpCutoffMult_zero (Λ : ℝ) : lpCutoffMult Λ 0 = 1 := by
  unfold lpCutoffMult
  by_cases h : Λ ≤ 0 <;> simp [h, lpRadialBump_eq_one (by norm_num : |(0 : ℝ)| ≤ 6 / 7)]
theorem lpCutoffMult_even (Λ : ℝ) (ξ : ℤ) : lpCutoffMult Λ (-ξ) = lpCutoffMult Λ ξ := by
  unfold lpCutoffMult
  split_ifs <;> first | rfl | omega | simp only [Int.cast_neg, neg_div, lpRadialBump_even]
theorem lpCutoffMult_eq_one {Λ : ℝ} (hΛ : 0 < Λ) {ξ : ℤ} (hξ : |(ξ : ℝ)| ≤ (12 / 7 : ℝ) * Λ) :
    lpCutoffMult Λ ξ = 1 := by
  simp only [lpCutoffMult, not_le.2 hΛ, ↓reduceIte]; apply lpRadialBump_eq_one
  rw [abs_div, abs_of_pos (mul_pos zero_lt_two hΛ), div_le_iff₀ (mul_pos zero_lt_two hΛ)]; linarith
theorem lpCutoffMult_eq_one_of_le {Λ : ℝ} (hΛ : 0 < Λ) {ξ : ℤ} (hξ : |(ξ : ℝ)| ≤ Λ) :
    lpCutoffMult Λ ξ = 1 := lpCutoffMult_eq_one hΛ (by linarith)
theorem lpCutoffMult_eq_zero {Λ : ℝ} (hΛ : 0 < Λ) {ξ : ℤ} (hξ : 2 * Λ ≤ |(ξ : ℝ)|) :
    lpCutoffMult Λ ξ = 0 := by
  simp only [lpCutoffMult, not_le.2 hΛ, ↓reduceIte]; apply lpRadialBump_eq_zero
  rw [abs_div, abs_of_pos (mul_pos zero_lt_two hΛ), le_div_iff₀ (mul_pos zero_lt_two hΛ)]; linarith
theorem lpCutoffMult_two_pow (j : ℕ) (ξ : ℤ) :
    lpCutoffMult ((2 : ℝ) ^ j) ξ =
      (if ξ = 0 then (1 : ℝ) else 0) + ∑ k ∈ Finset.range (j + 1), lpShellMult k ξ := by
  have hpos : (0 : ℝ) < (2 : ℝ) ^ j := pow_pos (zero_lt_two (α := ℝ)) j
  rw [lpCutoffMult, ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.2 hpos)]
  exact (lpShellMult_telescoping j ξ).symm

/-- Symmetric finite integer box containing the support of `lpCutoffMult Λ`. -/
def lpCutoffSupport (Λ : ℝ) : Finset ℤ := Finset.Icc (-⌈2 * max Λ 0⌉) ⌈2 * max Λ 0⌉
theorem mem_lpCutoffSupport_neg {Λ : ℝ} {ξ : ℤ} :
    -ξ ∈ lpCutoffSupport Λ ↔ ξ ∈ lpCutoffSupport Λ := by
  simp only [lpCutoffSupport, Finset.mem_Icc]; omega
theorem lpCutoffMult_eq_zero_of_notMem_support {Λ : ℝ} {ξ : ℤ} (hξ : ξ ∉ lpCutoffSupport Λ) :
    lpCutoffMult Λ ξ = 0 := by
  simp only [lpCutoffSupport, Finset.mem_Icc, not_and_or, not_le] at hξ
  by_cases hΛ : Λ ≤ 0
  · rw [max_eq_right hΛ, mul_zero, Int.ceil_zero, neg_zero] at hξ
    simp [lpCutoffMult, hΛ, (show ξ ≠ 0 by omega)]
  · push Not at hΛ; rw [max_eq_left hΛ.le] at hξ; apply lpCutoffMult_eq_zero hΛ
    have habs : ((⌈2 * Λ⌉ : ℤ) : ℝ) < |(ξ : ℝ)| := by
      rw [← Int.cast_abs]; exact_mod_cast (by
        rcases hξ with hlt | hgt <;> [exact lt_of_lt_of_le (by omega) (neg_le_abs ξ);
          exact lt_of_lt_of_le hgt (le_abs_self ξ)] : (⌈2 * Λ⌉ : ℤ) < |ξ|)
    linarith [Int.le_ceil (2 * Λ)]
theorem finite_support_lpCutoffMult (Λ : ℝ) : (Function.support (lpCutoffMult Λ)).Finite :=
  (lpCutoffSupport Λ).finite_toSet.subset fun _ hξ ↦
    by_contra fun hnot ↦ hξ (lpCutoffMult_eq_zero_of_notMem_support hnot)
theorem tendsto_lpCutoffMult (ξ : ℤ) :
    Tendsto (fun N : ℕ ↦ (lpCutoffMult (N : ℝ) ξ : ℂ)) atTop (𝓝 (1 : ℂ)) := by
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_ge_atTop (ξ.natAbs + 1)] with N hN
  have hle : |(ξ : ℝ)| ≤ (N : ℝ) := by
    rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]; exact_mod_cast Nat.le_of_succ_le hN
  simp [lpCutoffMult_eq_one_of_le (by exact_mod_cast (show 0 < N by omega)) hle]
theorem isChristCutoffSeq_lpCutoffMult :
    IsChristCutoffSeq (fun N ξ ↦ (lpCutoffMult (N : ℝ) ξ : ℂ)) := by
  rw [isChristCutoffSeq_def]
  exact ⟨fun N ↦ (finite_support_lpCutoffMult (N : ℝ)).subset fun _ h ↦ by simpa using h,
    ⟨1, fun _ _ ↦ by
      rw [Complex.norm_real, Real.norm_of_nonneg (lpCutoffMult_nonneg _ _)]
      exact lpCutoffMult_le_one _ _⟩, tendsto_lpCutoffMult⟩

/-! ### 2. Spatial Projectors and Errata Witness for `def:projs` (`gkdv.tex`, L520) -/

private theorem ofReal_re_sum_symm {s : Finset ℤ} (hs : ∀ ξ, -ξ ∈ s ↔ ξ ∈ s)
    {a : ℤ → ℂ} (ha : ∀ ξ, starRingEnd ℂ (a ξ) = a (-ξ)) :
    (((∑ ξ ∈ s, a ξ).re : ℝ) : ℂ) = ∑ ξ ∈ s, a ξ := by
  rw [← Complex.conj_eq_iff_re, map_sum]
  exact Finset.sum_equiv (Equiv.neg ℤ) (fun ξ ↦ by simp [hs]) (fun ξ _ ↦ ha ξ)

/-- Spatial smooth Littlewood–Paley low-pass projector $\mathbb{P}_{\le \Lambda} f$. -/
def lpProj (Λ : ℝ) (f : UnitCircle → ℝ) (x : UnitCircle) : ℝ :=
  (∑ ξ ∈ lpCutoffSupport Λ, (lpCutoffMult Λ ξ : ℂ) * realFourierCoeff f ξ * fourier ξ x).re
theorem ofReal_lpProj (Λ : ℝ) (f : UnitCircle → ℝ) (x : UnitCircle) :
    (lpProj Λ f x : ℂ) =
      ∑ ξ ∈ lpCutoffSupport Λ, (lpCutoffMult Λ ξ : ℂ) * realFourierCoeff f ξ * fourier ξ x :=
  ofReal_re_sum_symm (fun _ ↦ mem_lpCutoffSupport_neg) fun _ ↦ by
    simp only [map_mul, Complex.conj_ofReal, lpCutoffMult_even, ← realFourierCoeff_neg,
      ← fourier_neg]
theorem realFourierCoeff_lpProj (Λ : ℝ) (f : UnitCircle → ℝ) (ξ : ℤ) :
    realFourierCoeff (lpProj Λ f) ξ = (lpCutoffMult Λ ξ : ℂ) * realFourierCoeff f ξ := by
  rw [realFourierCoeff_apply, show (fun x : UnitCircle ↦ (lpProj Λ f x : ℂ)) =
      ∑ η ∈ lpCutoffSupport Λ,
        fun x ↦ ((lpCutoffMult Λ η : ℂ) * realFourierCoeff f η) * fourier η x from
    funext fun x ↦ by rw [ofReal_lpProj, Finset.sum_apply], fourierCoeff.sum]
  · simp only [Finset.sum_apply, fourierCoeff.const_mul, fourierCoeff_fourier, Pi.single_apply,
      mul_ite, mul_one, mul_zero, Finset.sum_ite_eq]
    split_ifs with hmem <;> [rfl; simp [lpCutoffMult_eq_zero_of_notMem_support hmem]]
  · exact fun η _ ↦ cont_int (continuous_const.mul (fourier η).continuous)
private theorem lpProj_coe_eq_exp_sum (Λ : ℝ) (f : UnitCircle → ℝ) (x : ℝ) :
    lpProj Λ f (x : UnitCircle) = (∑ ξ ∈ lpCutoffSupport Λ,
      (lpCutoffMult Λ ξ : ℂ) * realFourierCoeff f ξ *
        Complex.exp (2 * Real.pi * I * (ξ : ℂ) * (x : ℂ))).re := by
  unfold lpProj; congr 1
  exact Finset.sum_congr rfl fun _ _ ↦ by rw [fourier_coe_apply, Complex.ofReal_one, div_one]

/-- `lpProj Λ f` bundled as a `SmoothPeriodicFun`. -/
def lpProjSmooth (Λ : ℝ) (f : UnitCircle → ℝ) : SmoothPeriodicFun where
  liftFun x := lpProj Λ f (x : UnitCircle)
  smooth := by
    rw [show (fun x : ℝ ↦ lpProj Λ f (x : UnitCircle)) = fun x : ℝ ↦
        Complex.reCLM (∑ ξ ∈ lpCutoffSupport Λ, (lpCutoffMult Λ ξ : ℂ) * realFourierCoeff f ξ *
          Complex.exp (2 * Real.pi * I * (ξ : ℂ) * (x : ℂ))) from
      funext (lpProj_coe_eq_exp_sum Λ f)]
    exact Complex.reCLM.contDiff.comp (ContDiff.sum fun _ _ ↦
      contDiff_const.mul ((contDiff_const.mul Complex.ofRealCLM.contDiff).cexp))
  periodic x := by dsimp only; rw [AddCircle.coe_add_period]
@[simp] theorem lpProjSmooth_eval (Λ : ℝ) (f : UnitCircle → ℝ) :
    (lpProjSmooth Λ f).eval = lpProj Λ f := by
  ext x; induction x using QuotientAddGroup.induction_on with
  | H r => exact (lpProjSmooth Λ f).eval_coe r
theorem continuous_lpProj (Λ : ℝ) (f : UnitCircle → ℝ) : Continuous (lpProj Λ f) := by
  rw [← lpProjSmooth_eval Λ f]; exact (lpProjSmooth Λ f).continuous_eval
theorem lpProj_eq_self_of_coeff_support {Λ : ℝ} {f : UnitCircle → ℝ} (hf : Continuous f)
    (h : ∀ ξ : ℤ, realFourierCoeff f ξ ≠ 0 → lpCutoffMult Λ ξ = 1) : lpProj Λ f = f :=
  eq_of_realFourierCoeff_eq (continuous_lpProj Λ f) hf fun ξ ↦ by
    rw [realFourierCoeff_lpProj]; by_cases h0 : realFourierCoeff f ξ = 0 <;> simp [h0, h]

/-- Frequency cutoff multiplier printed in `gkdv.tex` (L520), summing shells from $k = 1$ to $j$. -/
def lpCutoffPaperMult (j : ℕ) (ξ : ℤ) : ℝ :=
  (if ξ = 0 then 1 else 0) + ∑ k ∈ Finset.Icc 1 j, lpShellMult k ξ
theorem lpCutoffPaperMult_one_eq_zero (j : ℕ) : lpCutoffPaperMult j 1 = 0 := by
  unfold lpCutoffPaperMult; simp only [one_ne_zero, ↓reduceIte, zero_add]
  refine Finset.sum_eq_zero fun k hk ↦ ?_
  rw [lpShellMult_eq_div]; apply lpShellBump_eq_zero_of_le
  have h2k : (2 : ℝ) ≤ 2 ^ k :=
    (pow_one (2 : ℝ)).symm.trans_le (pow_le_pow_right₀ (by norm_num) (Finset.mem_Icc.1 hk).1)
  rw [Int.cast_one, abs_div, abs_one, abs_of_pos (pow_pos zero_lt_two k),
    div_le_iff₀ (pow_pos zero_lt_two k)]; linarith
theorem lpCutoffMult_two_pow_one (j : ℕ) : lpCutoffMult ((2 : ℝ) ^ j) 1 = 1 :=
  lpCutoffMult_eq_one_of_le (pow_pos zero_lt_two j)
    (by simpa using (one_le_pow₀ (by norm_num) : (1 : ℝ) ≤ 2 ^ j))

/-- Smooth real periodic cosine mode $x \mapsto \cos(2\pi x)$ on $\mathbb{T}$. -/
def unitCircleCos (x : UnitCircle) : ℝ := (fourier 1 x).re
theorem unitCircleCos_coe (t : ℝ) :
    unitCircleCos (t : UnitCircle) = Real.cos (2 * Real.pi * t) := by
  rw [unitCircleCos, TauCeti.fourier_one_coe_apply, div_one]
  simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.I_im,
    Complex.ofReal_im]; ring
theorem realFourierCoeff_unitCircleCos (ξ : ℤ) :
    realFourierCoeff unitCircleCos ξ =
      if ξ = 1 then (1 / 2 : ℂ) else if ξ = -1 then (1 / 2 : ℂ) else 0 := by
  rw [realFourierCoeff_apply, show (fun x : UnitCircle ↦ (unitCircleCos x : ℂ)) =
      (fun x ↦ (1 / 2 : ℂ) * fourier 1 x) + (fun x ↦ (1 / 2 : ℂ) * fourier (-1) x) from
    funext fun x ↦ by simp only [unitCircleCos, Pi.add_apply, fourier_neg, ofReal_re_eq],
    fourierCoeff.add]
  · simp only [Pi.add_apply, fourierCoeff.const_mul, fourierCoeff_fourier, Pi.single_apply]
    split_ifs <;> first | omega | norm_num
  · exact cont_int (continuous_const.mul (fourier 1).continuous)
  · exact cont_int (continuous_const.mul (fourier (-1)).continuous)

/-- Printed projector of `gkdv.tex` (L520) with $k$ starting at $1$. -/
def lpProjPaperDef (j : ℕ) (f : UnitCircle → ℝ) (x : UnitCircle) : ℝ :=
  (∑ ξ ∈ lpCutoffSupport ((2 : ℝ) ^ j),
    (lpCutoffPaperMult j ξ : ℂ) * realFourierCoeff f ξ * fourier ξ x).re
theorem lpProjPaperDef_unitCircleCos (j : ℕ) : lpProjPaperDef j unitCircleCos = 0 := by
  ext x; simp only [lpProjPaperDef, Pi.zero_apply]
  have hneg1 : lpCutoffPaperMult j (-1) = 0 := by
    rw [show lpCutoffPaperMult j (-1) = lpCutoffPaperMult j 1 by
      unfold lpCutoffPaperMult; simp only [neg_eq_zero, one_ne_zero, ↓reduceIte, lpShellMult_even],
      lpCutoffPaperMult_one_eq_zero]
  rw [Finset.sum_eq_zero fun ξ _ ↦ by
    rw [realFourierCoeff_unitCircleCos]
    split_ifs with h1 h2 <;> [ (subst h1; simp [lpCutoffPaperMult_one_eq_zero]);
      (subst h2; simp [hneg1]); simp ], Complex.zero_re]
theorem lpProjPaperDef_unitCircleCos_ne (j : ℕ) :
    lpProjPaperDef j unitCircleCos ≠ unitCircleCos := fun h ↦ by
  have h0 := congrFun h (0 : UnitCircle)
  rw [lpProjPaperDef_unitCircleCos, Pi.zero_apply, unitCircleCos, fourier_eval_zero,
    Complex.one_re] at h0; norm_num at h0
theorem lpProj_two_pow_unitCircleCos (j : ℕ) : lpProj ((2 : ℝ) ^ j) unitCircleCos = unitCircleCos :=
  lpProj_eq_self_of_coeff_support (Complex.continuous_re.comp (fourier 1).continuous) fun ξ hξ ↦ by
    rw [realFourierCoeff_unitCircleCos] at hξ
    split_ifs at hξ with h1 h2 <;> [ (subst h1; exact lpCutoffMult_two_pow_one j);
      (subst h2; rw [lpCutoffMult_even]; exact lpCutoffMult_two_pow_one j); exact absurd rfl hξ ]

/-! ### 3. Spacetime Projector, Derivatives, and High-Frequency Complement -/

private theorem volume_Ioc_ne_top : (volume : Measure ℝ) (Set.Ioc (0 : ℝ) 1) ≠ ⊤ := by
  rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top
private def stIntegrand (u : SmoothSpacetimeFun) (ξ : ℤ) (t x : ℝ) : ℂ :=
  Complex.exp (2 * Real.pi * I * ((-ξ : ℤ) : ℂ) * (x : ℂ)) * (u.liftFun t x : ℂ)
private theorem contDiff_stIntegrand (u : SmoothSpacetimeFun) (ξ : ℤ) :
    ContDiff ℝ ∞ (Function.uncurry (stIntegrand u ξ)) :=
  ((contDiff_const.mul (Complex.ofRealCLM.contDiff.comp contDiff_snd)).cexp).mul
    (Complex.ofRealCLM.contDiff.comp u.smooth)
private theorem realFourierCoeff_st_eq (u : SmoothSpacetimeFun) (ξ : ℤ) (t : ℝ) :
    realFourierCoeff (u.eval t) ξ = ∫ x in Set.Ioc (0 : ℝ) 1, stIntegrand u ξ t x := by
  rw [realFourierCoeff_apply, fourierCoeff_eq_intervalIntegral _ ξ 0, div_one, one_smul, zero_add,
    intervalIntegral.integral_of_le zero_le_one]
  refine setIntegral_congr_fun measurableSet_Ioc fun x _ ↦ ?_
  rw [smul_eq_mul, fourier_coe_apply, Complex.ofReal_one, div_one, u.eval_coe]; rfl
private theorem hasDerivAt_realFourierCoeff_st (u : SmoothSpacetimeFun) (ξ : ℤ) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ realFourierCoeff (u.eval s) ξ) (realFourierCoeff (u.dt t) ξ) t := by
  have hF := contDiff_stIntegrand u ξ
  have hderiv := (hasFDerivAt_integral_of_contDiffOn (μ := volume) (f := stIntegrand u ξ) (x₀ := t)
    (u := Set.univ) Filter.univ_mem isCompact_Icc volume_Ioc_ne_top Set.Ioc_subset_Icc_self
    ((hF.of_le (by simp)).contDiffOn)).hasDerivAt
  rw [funext (realFourierCoeff_st_eq u ξ)]; convert hderiv using 1
  rw [ContinuousLinearMap.integral_apply]
  · rw [realFourierCoeff_apply, fourierCoeff_eq_intervalIntegral _ ξ 0, div_one, one_smul,
      zero_add, intervalIntegral.integral_of_le zero_le_one]
    refine setIntegral_congr_fun measurableSet_Ioc fun x _ ↦ ?_
    rw [smul_eq_mul, fourier_coe_apply, Complex.ofReal_one, div_one, u.dt_coe]
    have hd : DifferentiableAt ℝ (fun s ↦ u.liftFun s x) t :=
      ((u.smooth.comp (contDiff_id.prodMk contDiff_const)).differentiable
        (by simp)).differentiableAt
    have hFc := (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t hd.hasDerivAt).const_mul
      (Complex.exp (2 * Real.pi * I * ((-ξ : ℤ) : ℂ) * (x : ℂ)))
    rw [show (fun s ↦ stIntegrand u ξ s x) = fun s ↦
      Complex.exp (2 * Real.pi * I * ((-ξ : ℤ) : ℂ) * (x : ℂ)) *
        (Complex.ofRealCLM ∘ fun y ↦ u.liftFun y x) s from rfl, hFc.hasFDerivAt.fderiv]; simp
  · have h2 := (((hF.of_le (by simp)).contDiffOn
      (s := Set.univ ×ˢ Set.Icc (0 : ℝ) 1)).fderiv_left isOpen_univ (n := 0)).continuousOn
    exact ((h2.comp (continuous_const.prodMk continuous_id).continuousOn fun _ hx ↦
      ⟨trivial, hx⟩).integrableOn_compact isCompact_Icc).mono_set Set.Ioc_subset_Icc_self

/-- Spacetime Littlewood–Paley low-pass projector $\mathbb{P}_{\le \Lambda} u$. -/
def lpProjSpacetime (Λ : ℝ) (u : SmoothSpacetimeFun) : SmoothSpacetimeFun where
  liftFun t x := lpProj Λ (u.eval t) (x : UnitCircle)
  smooth := by
    rw [show Function.uncurry (fun t x : ℝ ↦ lpProj Λ (u.eval t) (x : UnitCircle)) =
        fun p : ℝ × ℝ ↦ Complex.reCLM (∑ ξ ∈ lpCutoffSupport Λ,
          (lpCutoffMult Λ ξ : ℂ) * realFourierCoeff (u.eval p.1) ξ *
            Complex.exp (2 * Real.pi * I * (ξ : ℂ) * (p.2 : ℂ))) from
      funext fun p ↦ lpProj_coe_eq_exp_sum Λ (u.eval p.1) p.2]
    refine Complex.reCLM.contDiff.comp (ContDiff.sum fun ξ _ ↦ ?_)
    have hcd : ContDiff ℝ ∞ (fun t : ℝ ↦ realFourierCoeff (u.eval t) ξ) := by
      rw [funext (realFourierCoeff_st_eq u ξ)]
      exact ContDiff.parametric_integral (k := Set.Icc (0 : ℝ) 1) isCompact_Icc
        Set.Ioc_subset_Icc_self volume_Ioc_ne_top (contDiff_stIntegrand u ξ)
    exact (contDiff_const.mul (hcd.comp contDiff_fst)).mul
      ((contDiff_const.mul (Complex.ofRealCLM.contDiff.comp contDiff_snd)).cexp)
  periodic_x t x := by rw [AddCircle.coe_add_period]
@[simp] theorem lpProjSpacetime_eval (Λ : ℝ) (u : SmoothSpacetimeFun) (t : ℝ) :
    (lpProjSpacetime Λ u).eval t = lpProj Λ (u.eval t) := by
  ext x; induction x using QuotientAddGroup.induction_on with
  | H r => exact (lpProjSpacetime Λ u).eval_coe t r
theorem lpProjSpacetime_dt (Λ : ℝ) (u : SmoothSpacetimeFun) (t : ℝ) :
    (lpProjSpacetime Λ u).dt t = lpProj Λ (u.dt t) := by
  ext x; induction x using QuotientAddGroup.induction_on with
  | H r =>
    rw [(lpProjSpacetime Λ u).dt_coe]
    exact (Complex.reCLM.hasFDerivAt.comp_hasDerivAt t (HasDerivAt.fun_sum fun ξ _ ↦
      ((hasDerivAt_realFourierCoeff_st u ξ t).const_mul _).mul_const _)).deriv

private theorem dx_eq_slice_derivN (u : SmoothSpacetimeFun) (n : ℕ) (t : ℝ) :
    u.dx n t = ((u.slice t).derivN n).eval := by
  have hlift : (u.slice t).liftFun = u.liftFun t := funext fun r ↦ by
    rw [← (u.slice t).eval_coe, u.slice_eval, u.eval_coe]
  ext x; induction x using QuotientAddGroup.induction_on with
  | H r => rw [u.dx_coe, (u.slice t).derivN_eval_coe, hlift]
private theorem realFourierCoeff_dx (u : SmoothSpacetimeFun) (n : ℕ) (t : ℝ) (ξ : ℤ) :
    realFourierCoeff (u.dx n t) ξ =
      (2 * Real.pi * I * (ξ : ℂ)) ^ n * realFourierCoeff (u.eval t) ξ := by
  rw [dx_eq_slice_derivN, (u.slice t).realFourierCoeff_derivN n ξ, u.slice_eval]
theorem lpProjSpacetime_dx (Λ : ℝ) (u : SmoothSpacetimeFun) (n : ℕ) (t : ℝ) :
    (lpProjSpacetime Λ u).dx n t = lpProj Λ (u.dx n t) :=
  eq_of_realFourierCoeff_eq
    (by rw [dx_eq_slice_derivN]; exact (((lpProjSpacetime Λ u).slice t).derivN n).continuous_eval)
    (continuous_lpProj Λ _) fun ξ ↦ by
      rw [realFourierCoeff_dx, lpProjSpacetime_eval, realFourierCoeff_lpProj,
        realFourierCoeff_lpProj, realFourierCoeff_dx]; ring
theorem lpProjSpacetime_eval_eq_zero_of_eq_zero (Λ : ℝ) (u : SmoothSpacetimeFun) {t : ℝ}
    (ht : u.eval t = 0) : (lpProjSpacetime Λ u).eval t = 0 := by
  ext x; rw [lpProjSpacetime_eval, ht, Pi.zero_apply, lpProj]
  rw [Finset.sum_eq_zero fun _ _ ↦ by simp [realFourierCoeff_apply, fourierCoeff], Complex.zero_re]

/-- High-frequency spatial projection $\mathbb{P}_{> \Lambda} f = f - \mathbb{P}_{\le \Lambda} f$.
-/
def lpProjHigh (Λ : ℝ) (f : UnitCircle → ℝ) (x : UnitCircle) : ℝ := f x - lpProj Λ f x
theorem lpProjHigh_def (Λ : ℝ) (f : UnitCircle → ℝ) (x : UnitCircle) :
    lpProjHigh Λ f x = f x - lpProj Λ f x := by rfl

/-- Spacetime high-frequency projector $\mathbb{P}_{> \Lambda} u = u - \mathbb{P}_{\le \Lambda} u$.
-/
def lpProjHighSpacetime (Λ : ℝ) (u : SmoothSpacetimeFun) : SmoothSpacetimeFun where
  liftFun t x := u.liftFun t x - (lpProjSpacetime Λ u).liftFun t x
  smooth := u.smooth.sub (lpProjSpacetime Λ u).smooth
  periodic_x t x := by rw [u.periodic_x, (lpProjSpacetime Λ u).periodic_x]
@[simp] theorem lpProjHighSpacetime_eval (Λ : ℝ) (u : SmoothSpacetimeFun) (t : ℝ)
    (x : UnitCircle) : (lpProjHighSpacetime Λ u).eval t x = lpProjHigh Λ (u.eval t) x := by
  induction x using QuotientAddGroup.induction_on with
  | H r => rw [(lpProjHighSpacetime Λ u).eval_coe, lpProjHigh_def, u.eval_coe]; rfl

/-! ### 4. Convolution Kernel, Poisson Summation, and Lemma 2.1 (`lem:proj`) -/

/-- Periodic convolution kernel $K_\Lambda(x) = \sum_\xi m_{\le \Lambda}(\xi) e^{2\pi i \xi x}$. -/
def lpKernel (Λ : ℝ) (x : UnitCircle) : ℝ :=
  (∑ ξ ∈ lpCutoffSupport Λ, (lpCutoffMult Λ ξ : ℂ) * fourier ξ x).re
theorem ofReal_lpKernel (Λ : ℝ) (x : UnitCircle) :
    (lpKernel Λ x : ℂ) = ∑ ξ ∈ lpCutoffSupport Λ, (lpCutoffMult Λ ξ : ℂ) * fourier ξ x :=
  ofReal_re_sum_symm (fun _ ↦ mem_lpCutoffSupport_neg) fun _ ↦ by
    simp only [map_mul, Complex.conj_ofReal, lpCutoffMult_even, ← fourier_neg]
theorem continuous_lpKernel (Λ : ℝ) : Continuous (lpKernel Λ) := by unfold lpKernel; fun_prop

theorem lpProj_eq_integral_lpKernel (Λ : ℝ) {f : UnitCircle → ℝ}
    (hf : Integrable f circleMeasure) (x : UnitCircle) :
    lpProj Λ f x = ∫ y : UnitCircle, lpKernel Λ (x - y) * f y ∂circleMeasure := by
  apply Complex.ofReal_injective; rw [ofReal_lpProj]
  calc ∑ ξ ∈ lpCutoffSupport Λ, (lpCutoffMult Λ ξ : ℂ) * realFourierCoeff f ξ * fourier ξ x
      = ∑ ξ ∈ lpCutoffSupport Λ, ∫ y : UnitCircle,
          (lpCutoffMult Λ ξ : ℂ) * fourier ξ x * (fourier (-ξ) y * (f y : ℂ)) ∂circleMeasure :=
        Finset.sum_congr rfl fun _ _ ↦ by
          rw [realFourierCoeff_apply, fourierCoeff, integral_const_mul]; simp_rw [smul_eq_mul]; ring
    _ = ∫ y : UnitCircle, ∑ ξ ∈ lpCutoffSupport Λ,
          (lpCutoffMult Λ ξ : ℂ) * fourier ξ x * (fourier (-ξ) y * (f y : ℂ)) ∂circleMeasure :=
        (integral_finsetSum _ fun ξ _ ↦
          ((Complex.ofRealCLM.integrable_comp hf).fourier_smul (-ξ)).const_mul _).symm
    _ = ∫ y : UnitCircle, ((lpKernel Λ (x - y) * f y : ℝ) : ℂ) ∂circleMeasure :=
        integral_congr_ae (Eventually.of_forall fun y ↦ by
          dsimp only; rw [Complex.ofReal_mul, ofReal_lpKernel, Finset.sum_mul]
          refine Finset.sum_congr rfl fun ξ _ ↦ ?_
          have hchar : fourier ξ (x - y) = fourier ξ x * fourier (-ξ) y := by
            simp only [fourier_apply, sub_eq_add_neg, smul_add, smul_neg, toCircle_add,
              Circle.coe_mul, neg_smul]
          rw [hchar]; ring)
    _ = _ := _root_.integral_ofReal

private def lpRadialSchwartz : 𝓢(ℝ, ℂ) :=
  (lpRadialBump_hasCompactSupport.comp_left Complex.ofReal_zero).toSchwartzMap
    (Complex.ofRealCLM.contDiff.comp lpRadialBump_smooth)

/-- Explicit uniform $L^1$ bound constant
$C_{\mathrm{LP}} = \|\mathcal{F}^{-1}\chi\|_{L^1(\mathbb{R})} + 1 > 0$. -/
def lpKernelBound : ℝ := (∫ u : ℝ, ‖(𝓕⁻ lpRadialSchwartz) u‖) + 1
theorem lpKernelBound_pos : 0 < lpKernelBound := by
  have h0 : 0 ≤ ∫ u : ℝ, ‖(𝓕⁻ lpRadialSchwartz) u‖ := integral_nonneg fun _ ↦ norm_nonneg _
  unfold lpKernelBound; linarith

/-- Uniform $L^1$ kernel estimate via Poisson summation. -/
theorem integral_abs_lpKernel_le {Λ : ℝ} (hΛ : 0 < Λ) :
    ∫ x : UnitCircle, |lpKernel Λ x| ∂circleMeasure ≤ lpKernelBound := by
  let φ : 𝓢(ℝ, ℂ) := 𝓕⁻ lpRadialSchwartz; let a : ℝ := 2 * Λ; have ha : 0 < a := by positivity
  let φΛ : 𝓢(ℝ, ℂ) := (a : ℂ) • SchwartzMap.compCLMOfContinuousLinearEquiv ℂ
    (LinearEquiv.smulOfNeZero ℝ ℝ a ha.ne').toContinuousLinearEquiv φ
  have hF_φΛ (ξ : ℝ) : 𝓕 (φΛ : ℝ → ℂ) ξ = (lpRadialBump (ξ / a) : ℂ) := by
    let E (u η : ℝ) : ℂ := Complex.exp (↑(-2 * Real.pi * u * η) * I)
    rw [Real.fourier_real_eq_integral_exp_smul,
      show (fun v : ℝ ↦ E v ξ • φΛ v) = fun v : ℝ ↦ (a : ℂ) * (E (a * v) (ξ / a) * φ (a * v)) from
      funext fun v ↦ by
        have he : -2 * Real.pi * v * ξ = -2 * Real.pi * (a * v) * (ξ / a) := by field_simp [ha.ne']
        simp only [E, he, smul_eq_mul]; change _ * ((a : ℂ) * φ (a * v)) = _; ring,
      integral_const_mul, Measure.integral_comp_mul_left (fun u ↦ E u (ξ / a) * φ u) a,
      abs_of_pos (inv_pos.2 ha), Complex.real_smul, Complex.ofReal_inv, ← mul_assoc,
      mul_inv_cancel₀ (Complex.ofReal_ne_zero.2 ha.ne'), one_mul,
      show (∫ u : ℝ, E u (ξ / a) * φ u) = (𝓕 φ : 𝓢(ℝ, ℂ)) (ξ / a) by
        rw [SchwartzMap.fourier_coe, Real.fourier_real_eq_integral_exp_smul]
        simp_rw [smul_eq_mul]; rfl,
      FourierInvPair.fourier_fourierInv_eq lpRadialSchwartz]; rfl
  have hkern_eq (x : ℝ) : (lpKernel Λ (x : UnitCircle) : ℂ) = ∑' n : ℤ, φΛ (x + n) := by
    rw [SchwartzMap.tsum_eq_tsum_fourier φΛ x, ofReal_lpKernel,
      tsum_eq_sum (s := lpCutoffSupport Λ)]
    · exact Finset.sum_congr rfl fun n _ ↦ by
        rw [SchwartzMap.fourier_coe, hF_φΛ (n : ℝ), lpCutoffMult]; simp [not_le.2 hΛ, a]
    · intro n hn; have hz := lpCutoffMult_eq_zero_of_notMem_support hn
      simp only [lpCutoffMult, not_le.2 hΛ, ↓reduceIte] at hz
      rw [SchwartzMap.fourier_coe, hF_φΛ (n : ℝ)]; simp [a, hz]
  let g : C(ℝ, ℝ) := ⟨fun y ↦ ‖φΛ y‖, φΛ.continuous.norm⟩
  have hg_norm (K : TopologicalSpace.Compacts ℝ) :
      Summable fun n : ℤ ↦ ‖(g.comp (ContinuousMap.addRight n)).restrict K‖ :=
    (summable_of_isBigO (Real.summable_abs_int_rpow one_lt_two)
      ((isBigO_norm_restrict_cocompact ⟨_, φΛ.continuous⟩ (by norm_num)
        (φΛ.isBigO_cocompact_rpow (-2)) K).comp_tendsto Int.tendsto_coe_cofinite)).congr fun _ ↦ by
      simp only [ContinuousMap.norm_eq_iSup_norm, ContinuousMap.restrict_apply,
        ContinuousMap.comp_apply, ContinuousMap.coe_addRight, ContinuousMap.coe_mk, g, norm_norm]
      rfl
  have hpt (x : ℝ) : |lpKernel Λ (x : UnitCircle)| ≤ ∑' n : ℤ, g (x + n) := by
    let Kx : TopologicalSpace.Compacts ℝ := ⟨{x}, isCompact_singleton⟩
    rw [show |lpKernel Λ (x : UnitCircle)| = ‖(lpKernel Λ (x : UnitCircle) : ℂ)‖ by
      rw [Complex.norm_real, Real.norm_eq_abs], hkern_eq x]
    exact norm_tsum_le_tsum_norm (Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun n ↦ by
      simpa [g, Kx] using ContinuousMap.norm_coe_le_norm
        ((g.comp (ContinuousMap.addRight n)).restrict Kx) ⟨x, Set.mem_singleton x⟩) (hg_norm Kx))
  have hsum_cont : Continuous fun x : ℝ ↦ ∑' n : ℤ, g (x + n) :=
    (∑' n : ℤ, g.comp (ContinuousMap.addRight n)).continuous.congr fun x ↦ by
      simpa using (ContinuousMap.tsum_apply
        (ContinuousMap.summable_of_locally_summable_norm hg_norm) x).symm
  rw [AddCircle.integral_haarAddCircle, inv_one, one_smul,
    ← AddCircle.intervalIntegral_preimage (T := (1 : ℝ)) 0 (fun x : UnitCircle ↦ |lpKernel Λ x|),
    zero_add]
  calc ∫ x in (0 : ℝ)..1, |lpKernel Λ (x : UnitCircle)|
      ≤ ∫ x in (0 : ℝ)..1, ∑' n : ℤ, g (x + n) := intervalIntegral.integral_mono_on zero_le_one
          (((continuous_lpKernel Λ).abs.comp (AddCircle.continuous_mk' 1)).intervalIntegrable 0 1)
          (hsum_cont.intervalIntegrable 0 1) (fun x _ ↦ hpt x)
    _ = ∑' n : ℤ, ∫ x in (0 : ℝ)..1, g (x + n) := by
        simpa [ContinuousMap.comp_apply, ContinuousMap.coe_addRight] using
          (intervalIntegral.tsum_intervalIntegral_eq_of_summable_norm (a := (0 : ℝ)) (b := 1)
            (hg_norm ⟨Set.uIcc 0 1, isCompact_uIcc⟩)).symm
    _ = ∫ y : ℝ, g y := φΛ.integrable.norm.hasSum_intervalIntegral_comp_add_int.tsum_eq
    _ = ∫ u : ℝ, ‖φ u‖ := by
        rw [show (fun y : ℝ ↦ g y) = fun y : ℝ ↦ a * ‖φ (a * y)‖ from funext fun y ↦ by
            change ‖(a : ℂ) * φ (a * y)‖ = _; simp [Complex.norm_real, Real.norm_of_nonneg ha.le],
          integral_const_mul, Measure.integral_comp_mul_left (fun u : ℝ ↦ ‖φ u‖) a,
          abs_of_pos (inv_pos.2 ha), smul_eq_mul, mul_inv_cancel_left₀ ha.ne']
    _ ≤ lpKernelBound := by unfold lpKernelBound; linarith

/-- Explicit uniform $L^p$ boundedness of `lpProj`. -/
theorem lpProj_eLpNorm_le_bound {Λ : ℝ} (hΛ : 0 < Λ) {p : ℝ≥0∞} (hp : 1 ≤ p)
    {f : UnitCircle → ℝ} (hf : AEStronglyMeasurable f circleMeasure) :
    eLpNorm (lpProj Λ f) p circleMeasure ≤
      ENNReal.ofReal lpKernelBound * eLpNorm f p circleMeasure := by
  by_cases htop : eLpNorm f p circleMeasure = ⊤
  · rw [htop, ENNReal.mul_top (ENNReal.ofReal_pos.2 lpKernelBound_pos).ne']; exact le_top
  have hmem : MemLp f p circleMeasure := lt_top_iff_ne_top.2 htop
  have hint : Integrable f circleMeasure := memLp_one_iff_integrable.1 (hmem.mono_exponent hp)
  have hconv : lpProj Λ f = (lpKernel Λ) ⋆[ContinuousLinearMap.mul ℝ ℝ, circleMeasure] f := by
    ext x; rw [lpProj_eq_integral_lpKernel Λ hint x, MeasureTheory.convolution_def]
    simpa [ContinuousLinearMap.mul_apply', sub_sub_cancel] using
      integral_sub_left_eq_self (fun t ↦ lpKernel Λ t * f (x - t)) circleMeasure x
  have hL : ‖ContinuousLinearMap.mul ℝ ℝ‖ₑ ≤ 1 := by
    rw [← ofReal_norm, ← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal (ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun _ ↦
      ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun _ ↦ by simp [norm_mul, one_mul])
  have hk1 : eLpNorm (lpKernel Λ) 1 circleMeasure ≤ ENNReal.ofReal lpKernelBound := by
    have hki := cont_int (continuous_lpKernel Λ)
    rw [eLpNorm_one_eq_lintegral_eNorm hki.aestronglyMeasurable,
      ← ofReal_integral_norm_eq_lintegral_eNorm hki]
    exact ENNReal.ofReal_le_ofReal (by simpa [Real.norm_eq_abs] using integral_abs_lpKernel_le hΛ)
  rw [hconv]
  calc eLpNorm _ p circleMeasure
      ≤ ‖ContinuousLinearMap.mul ℝ ℝ‖ₑ * eLpNorm (lpKernel Λ) 1 circleMeasure *
          eLpNorm f p circleMeasure :=
        MeasureTheory.eLpNorm_convolution_le _ (continuous_lpKernel Λ).aestronglyMeasurable hf hp
    _ ≤ 1 * ENNReal.ofReal lpKernelBound * eLpNorm f p circleMeasure := by gcongr
    _ = ENNReal.ofReal lpKernelBound * eLpNorm f p circleMeasure := by rw [one_mul]

/-- **Lemma 2.1:** $\mathbb{P}_{\le \Lambda}$ is uniformly bounded on
$L^p(\mathbb{T})$ for all $1 \le p \le \infty$ with constant independent of $\Lambda$ and $p$. -/
theorem lpProj_eLpNorm_le :
    ∃ C > 0, ∀ Λ > 0, ∀ (p : ℝ≥0∞), 1 ≤ p → ∀ f : UnitCircle → ℝ,
      AEStronglyMeasurable f circleMeasure →
      eLpNorm (lpProj Λ f) p circleMeasure ≤ ENNReal.ofReal C * eLpNorm f p circleMeasure :=
  ⟨lpKernelBound, lpKernelBound_pos, fun _ hΛ _ hp _ hf ↦ lpProj_eLpNorm_le_bound hΛ hp hf⟩

theorem lpProj_sup_le {Λ : ℝ} (hΛ : 0 < Λ) {f : UnitCircle → ℝ}
    (hf : Integrable f circleMeasure) {M : ℝ} (hM : 0 ≤ M) (hfM : ∀ x, |f x| ≤ M)
    (x : UnitCircle) : |lpProj Λ f x| ≤ lpKernelBound * M := by
  rw [lpProj_eq_integral_lpKernel Λ hf x]
  have hkc : Continuous fun y : UnitCircle ↦ lpKernel Λ (x - y) :=
    (continuous_lpKernel Λ).comp (continuous_const.sub continuous_id)
  have hki := cont_int hkc.abs
  have hbd (y : UnitCircle) : |lpKernel Λ (x - y) * f y| ≤ |lpKernel Λ (x - y)| * M := by
    rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hfM y) (abs_nonneg _)
  have hfi : Integrable (fun y ↦ |lpKernel Λ (x - y) * f y|) circleMeasure :=
    (hki.mul_const M).mono' (hkc.aestronglyMeasurable.mul hf.aestronglyMeasurable).norm
      (Eventually.of_forall fun y ↦ by simpa [Real.norm_eq_abs] using hbd y)
  calc |∫ y, lpKernel Λ (x - y) * f y ∂circleMeasure|
      ≤ ∫ y, |lpKernel Λ (x - y) * f y| ∂circleMeasure := by
        simpa only [Real.norm_eq_abs] using
          norm_integral_le_integral_norm (fun y : UnitCircle ↦ lpKernel Λ (x - y) * f y)
    _ ≤ ∫ y, |lpKernel Λ (x - y)| * M ∂circleMeasure := integral_mono hfi (hki.mul_const M) hbd
    _ = (∫ t, |lpKernel Λ t| ∂circleMeasure) * M := by
        rw [integral_mul_const, integral_sub_left_eq_self (fun t ↦ |lpKernel Λ t|) circleMeasure x]
    _ ≤ lpKernelBound * M := mul_le_mul_of_nonneg_right (integral_abs_lpKernel_le hΛ) hM

/-- The `Lp` realization of $\mathbb{P}_{\le \Lambda}$ on `Lp ℝ p circleMeasure`. -/
def lpProjLp (Λ : ℝ) (p : ℝ≥0∞) (f : Lp ℝ p circleMeasure) : Lp ℝ p circleMeasure :=
  ((continuous_lpProj Λ (f : UnitCircle → ℝ)).memLp_of_hasCompactSupport
    (.of_compactSpace _)).toLp (lpProj Λ (f : UnitCircle → ℝ))
theorem lpProjLp_coeFn (Λ : ℝ) (p : ℝ≥0∞) (f : Lp ℝ p circleMeasure) :
    (lpProjLp Λ p f : UnitCircle → ℝ) =ᵐ[circleMeasure] lpProj Λ (f : UnitCircle → ℝ) :=
  MemLp.coeFn_toLp _
theorem lpProjLp_norm_le {Λ : ℝ} (hΛ : 0 < Λ) {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (f : Lp ℝ p circleMeasure) : ‖lpProjLp Λ p f‖ ≤ lpKernelBound * ‖f‖ := by
  rw [Lp.norm_def, Lp.norm_def, eLpNorm_congr_ae (lpProjLp_coeFn Λ p f)]
  have hle := lpProj_eLpNorm_le_bound hΛ (Fact.out (p := 1 ≤ p)) (Lp.aestronglyMeasurable f)
  have hfin := ENNReal.mul_ne_top (ENNReal.ofReal_ne_top (r := lpKernelBound)) (Lp.eLpNorm_ne_top f)
  exact (ENNReal.toReal_mono hfin hle).trans_eq
    (by rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal lpKernelBound_pos.le])
theorem lpProjLp_sub (Λ : ℝ) {p : ℝ≥0∞} [Fact (1 ≤ p)] (f g : Lp ℝ p circleMeasure) :
    lpProjLp Λ p (f - g) = lpProjLp Λ p f - lpProjLp Λ p g := by
  have hf1 := memLp_one_iff_integrable.1 ((Lp.memLp f).mono_exponent (Fact.out (p := 1 ≤ p)))
  have hg1 := memLp_one_iff_integrable.1 ((Lp.memLp g).mono_exponent (Fact.out (p := 1 ≤ p)))
  have hrc (ξ : ℤ) : realFourierCoeff ((f - g : Lp ℝ p circleMeasure) : UnitCircle → ℝ) ξ =
      realFourierCoeff (f : UnitCircle → ℝ) ξ - realFourierCoeff (g : UnitCircle → ℝ) ξ := by
    rw [realFourierCoeff_congr_ae (Lp.coeFn_sub f g) ξ]; exact realFourierCoeff_sub_of_int hf1 hg1 ξ
  ext1; filter_upwards [lpProjLp_coeFn Λ p (f - g), Lp.coeFn_sub (lpProjLp Λ p f) (lpProjLp Λ p g),
    lpProjLp_coeFn Λ p f, lpProjLp_coeFn Λ p g] with x h1 h2 h3 h4
  rw [h1, h2, Pi.sub_apply, h3, h4]
  unfold lpProj; simp only [hrc, mul_sub, sub_mul, Finset.sum_sub_distrib, Complex.sub_re]

/-- Strong $L^p$ convergence $\mathbb{P}_{\le N} f \to f$ in $L^p(\mathbb{T})$ for
$1 \le p < \infty$. -/
theorem lpProj_lp_tendsto {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ⊤)
    (f : Lp ℝ p circleMeasure) : Tendsto (fun N : ℕ ↦ lpProjLp (N : ℝ) p f) atTop (𝓝 f) := by
  rw [Metric.tendsto_atTop]; intro ε hε
  have hC : 0 < lpKernelBound + 1 := by linarith [lpKernelBound_pos]
  let δ : ℝ := ε / (lpKernelBound + 1); have hδ : 0 < δ := div_pos hε hC
  let Tlp : C(UnitCircle, ℝ) →L[ℝ] Lp ℝ p circleMeasure :=
    ContinuousMap.toLp (E := ℝ) p circleMeasure ℝ
  obtain ⟨_, ⟨h, rfl⟩, hh⟩ := Metric.mem_closure_iff.1
    (ContinuousMap.toLp_denseRange (E := ℝ) (p := p) circleMeasure ℝ hp f) (δ / 2) (half_pos hδ)
  let hc : C(UnitCircle, ℂ) := ⟨fun x ↦ (h x : ℂ), Complex.continuous_ofReal.comp h.continuous⟩
  obtain ⟨q, hq_mem, hq_dist⟩ := Metric.mem_closure_iff.1
    (by rw [span_fourier_closure_eq_top]; trivial :
      hc ∈ (Submodule.span ℂ (Set.range (fourier (T := (1 : ℝ))))).topologicalClosure)
    (δ / 2) (half_pos hδ)
  have hq_span : q ∈ Submodule.span ℂ (Set.range (fourier (T := (1 : ℝ)))) := hq_mem
  rw [Finsupp.mem_span_range_iff_exists_finsupp] at hq_span
  obtain ⟨c, rfl⟩ := hq_span
  let Q : C(UnitCircle, ℂ) := c.sum fun ξ a ↦ a • fourier ξ
  let qRe : C(UnitCircle, ℝ) := ⟨fun x ↦ (Q x).re, Complex.continuous_re.comp Q.continuous⟩
  let g : Lp ℝ p circleMeasure := Tlp qRe
  have hfg : ‖f - g‖ < δ := by
    have h1 : ‖f - Tlp h‖ < δ / 2 := by simpa [Tlp, dist_eq_norm] using hh
    have hle_op : ‖Tlp‖ ≤ 1 := by
      simpa [Tlp, measureUnivNNReal, measure_univ] using
        ContinuousMap.toLp_norm_le (p := p) (E := ℝ) (𝕜 := ℝ) circleMeasure
    have h2 : ‖Tlp h - g‖ ≤ ‖hc - Q‖ := by
      rw [← map_sub Tlp h qRe]
      exact (Tlp.le_opNorm _).trans ((mul_le_of_le_one_left (norm_nonneg _) hle_op).trans
        ((ContinuousMap.norm_le _ (norm_nonneg _)).2 fun x ↦
          (show ‖(h - qRe) x‖ = |(hc x - Q x).re| by simp [hc, qRe, Real.norm_eq_abs]).le.trans
            ((Complex.abs_re_le_norm _).trans (ContinuousMap.norm_coe_le_norm (hc - Q) x))))
    have hlt : ‖hc - Q‖ < δ / 2 := by simpa [Q, dist_eq_norm] using hq_dist
    linarith [show ‖f - g‖ ≤ ‖f - Tlp h‖ + ‖Tlp h - g‖ by
      simpa [sub_add_sub_cancel] using norm_add_le (f - Tlp h) (Tlp h - g)]
  refine ⟨c.support.sup Int.natAbs + 1, fun N hN ↦ ?_⟩
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hqRe_eq : (fun x : UnitCircle ↦ (qRe x : ℂ)) = ∑ ξ ∈ c.support,
      ((fun x ↦ ((1 / 2 : ℂ) * c ξ) * fourier ξ x) +
        (fun x ↦ ((1 / 2 : ℂ) * starRingEnd ℂ (c ξ)) * fourier (-ξ) x)) := by
    ext x; rw [show (qRe x : ℂ) = ((Q x).re : ℂ) from rfl, ofReal_re_eq]
    simp only [Q, Finsupp.sum, ContinuousMap.coe_sum, Finset.sum_apply, ContinuousMap.coe_smul,
      Pi.smul_apply, Pi.add_apply, smul_eq_mul, map_sum, map_mul, ← fourier_neg, Finset.mul_sum,
      ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have hfix : lpProjLp (N : ℝ) p g = g := by
    have hpt_eq : lpProj (N : ℝ) qRe = qRe := by
      refine lpProj_eq_self_of_coeff_support qRe.continuous fun η hη ↦ ?_
      have hmem : η ∈ c.support ∨ -η ∈ c.support := by
        by_contra hnot; push Not at hnot; apply hη
        rw [realFourierCoeff_apply, hqRe_eq, fourierCoeff.sum, Finset.sum_apply]
        · refine Finset.sum_eq_zero fun ξ hξ ↦ ?_
          rw [fourierCoeff.add]
          · have hne1 : ξ ≠ η := fun h ↦ hnot.1 (h.symm ▸ hξ)
            have hne2 : -ξ ≠ η := fun h ↦ hnot.2 (by rw [← h, neg_neg]; exact hξ)
            rw [Pi.add_apply, fourierCoeff.const_mul, fourierCoeff.const_mul,
              fourierCoeff_fourier, fourierCoeff_fourier,
              Pi.single_eq_of_ne hne1.symm, Pi.single_eq_of_ne hne2.symm,
              mul_zero, mul_zero, add_zero]
          · exact cont_int (continuous_const.mul (fourier ξ).continuous)
          · exact cont_int (continuous_const.mul (fourier (-ξ)).continuous)
        · exact fun ξ _ ↦ cont_int ((continuous_const.mul (fourier ξ).continuous).add
            (continuous_const.mul (fourier (-ξ)).continuous))
      have hnat : η.natAbs ≤ N := by
        rcases hmem with h1 | h2
        · exact (Finset.le_sup (f := Int.natAbs) h1).trans (by omega)
        · have := Finset.le_sup (f := Int.natAbs) h2; rw [Int.natAbs_neg] at this; omega
      exact lpCutoffMult_eq_one_of_le hNpos
        (by rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]; exact_mod_cast hnat)
    have hg_eq : (g : UnitCircle → ℝ) =ᵐ[circleMeasure] qRe :=
      ContinuousMap.coeFn_toLp circleMeasure qRe
    ext1; filter_upwards [lpProjLp_coeFn (N : ℝ) p g, hg_eq] with x hx1 hx2
    rw [hx1, hx2, show lpProj (N : ℝ) (g : UnitCircle → ℝ) x = lpProj (N : ℝ) qRe x by
      unfold lpProj; simp_rw [realFourierCoeff_congr_ae hg_eq], hpt_eq]
  rw [dist_eq_norm, show lpProjLp (N : ℝ) p f - f = lpProjLp (N : ℝ) p (f - g) - (f - g) by
    rw [lpProjLp_sub, hfix]; abel_nf]
  calc ‖lpProjLp (N : ℝ) p (f - g) - (f - g)‖
      ≤ (lpKernelBound + 1) * ‖f - g‖ := by
        linarith [norm_sub_le (lpProjLp (N : ℝ) p (f - g)) (f - g), lpProjLp_norm_le hNpos (f - g)]
    _ < (lpKernelBound + 1) * δ := mul_lt_mul_of_pos_left hfg hC
    _ = ε := mul_div_cancel₀ ε hC.ne'

/-! ### 5. Super-Polynomial Uniform Decay of Smooth High-Frequency Tails -/

private theorem iteratedDeriv_liftFun_eq (u : SmoothSpacetimeFun) (N : ℕ) (t x : ℝ) :
    iteratedDeriv N (u.liftFun t) x =
      iteratedFDeriv ℝ N (Function.uncurry u.liftFun) (t, x) (fun _ ↦ ((0 : ℝ), (1 : ℝ))) := by
  induction N generalizing x with
  | zero => simp [iteratedDeriv_zero, iteratedFDeriv_zero_apply]
  | succ k ih =>
    rw [iteratedDeriv_succ, funext ih]
    let evalv : ContinuousMultilinearMap ℝ (fun _ : Fin k ↦ ℝ × ℝ) ℝ →L[ℝ] ℝ :=
      ContinuousMultilinearMap.apply ℝ (fun _ : Fin k ↦ ℝ × ℝ) ℝ (fun _ ↦ (0, 1))
    have hg : DifferentiableAt ℝ (iteratedFDeriv ℝ k (Function.uncurry u.liftFun)) (t, x) :=
      (u.smooth.differentiable_iteratedFDeriv (m := k)
        (WithTop.coe_lt_coe.2 (ENat.natCast_lt_top k))).differentiableAt
    have hpair : HasDerivAt (fun y : ℝ ↦ (t, y)) ((0 : ℝ), (1 : ℝ)) x :=
      (hasDerivAt_const x t).prodMk (hasDerivAt_id x)
    exact ((evalv.hasFDerivAt.comp (t, x) hg.hasFDerivAt).comp_hasDerivAt x hpair).deriv.trans
      (by rw [iteratedFDeriv_succ_apply_left]; rfl)

/-- Super-polynomial uniform decay of smooth high-frequency tails
$\|\mathbb{P}_{> \Lambda} u\|_{C^0([0, 1] \times \mathbb{T})} \lesssim_{u, M} \Lambda^{-M}$. -/
theorem lpProjHighSpacetime_sup_decay (u : SmoothSpacetimeFun) (M : ℕ) :
    ∃ C ≥ 0, ∀ Λ ≥ (1 : ℝ), ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ x : UnitCircle,
      |(lpProjHighSpacetime Λ u).eval t x| ≤ C * Λ ^ (-(M : ℝ)) := by
  let N : ℕ := M + 2
  have hcont_dx : Continuous fun p : ℝ × ℝ ↦ iteratedDeriv N (u.liftFun p.1) p.2 := by
    rw [show (fun p : ℝ × ℝ ↦ iteratedDeriv N (u.liftFun p.1) p.2) = fun p : ℝ × ℝ ↦
        ContinuousMultilinearMap.apply ℝ (fun _ : Fin N ↦ ℝ × ℝ) ℝ (fun _ ↦ (0, 1))
          (iteratedFDeriv ℝ N (Function.uncurry u.liftFun) p) from
      funext fun p ↦ iteratedDeriv_liftFun_eq u N p.1 p.2]
    exact (ContinuousMultilinearMap.apply ℝ _ ℝ _).continuous.comp
      (u.smooth.continuous_iteratedFDeriv (by simp))
  obtain ⟨B₀, hB₀⟩ := (isCompact_Icc.prod isCompact_Icc).bddAbove_image hcont_dx.abs.continuousOn
  let B : ℝ := max B₀ 0; have hB : 0 ≤ B := le_max_right _ _
  have hdx_bound (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) (x : UnitCircle) : |u.dx N t x| ≤ B := by
    induction x using QuotientAddGroup.induction_on with
    | H r =>
      rw [u.dx_coe, show iteratedDeriv N (u.liftFun t) r =
          iteratedDeriv N (u.liftFun t) (Int.fract r) by
        conv_lhs => rw [show r = Int.fract r + (⌊r⌋ : ℝ) * 1 by rw [mul_one, Int.fract_add_floor]]
        exact (Function.Periodic.iteratedDeriv (u.periodic_x t) N).int_mul ⌊r⌋ (Int.fract r)]
      exact (hB₀ ⟨(t, Int.fract r), ⟨ht, Int.fract_nonneg r, (Int.fract_lt_one r).le⟩, rfl⟩).trans
        (le_max_left _ _)
  have hcoeff_decay (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) (ξ : ℤ) (hξ : ξ ≠ 0) :
      ‖realFourierCoeff (u.eval t) ξ‖ ≤ B / |(ξ : ℝ)| ^ N := by
    have hcont_N : Continuous (fun x ↦ |u.dx N t x|) := by
      rw [dx_eq_slice_derivN]
      exact ((u.slice t).derivN N).continuous_eval.abs
    have hleB : ‖realFourierCoeff (u.dx N t) ξ‖ ≤ B :=
      (norm_realFourierCoeff_le _ _).trans <|
        (integral_mono (cont_int hcont_N) (integrable_const B) (hdx_bound t ht)).trans_eq
          (by simp)
    rw [realFourierCoeff_dx u N t ξ, norm_mul, norm_pow,
      show ‖(2 * Real.pi * I * (ξ : ℂ))‖ = 2 * Real.pi * |(ξ : ℝ)| by
        simp [abs_of_pos Real.pi_pos]] at hleB
    rw [le_div_iff₀ (pow_pos (abs_pos.2 (Int.cast_ne_zero.2 hξ)) N), mul_comm]
    exact (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _)
      (by nlinarith [Real.two_le_pi, abs_nonneg (ξ : ℝ)]) N) (norm_nonneg _)).trans hleB
  have hsum2 : Summable fun ξ : ℤ ↦ |(ξ : ℝ)| ^ (-2 : ℝ) := Real.summable_abs_int_rpow one_lt_two
  let S : ℝ := ∑' ξ : ℤ, |(ξ : ℝ)| ^ (-2 : ℝ)
  refine ⟨B * S, mul_nonneg hB (tsum_nonneg fun _ ↦ by positivity), fun Λ hΛ t ht x ↦ ?_⟩
  have hΛpos : 0 < Λ := lt_of_lt_of_le zero_lt_one hΛ
  let term (ξ : ℤ) : ℂ :=
    ((1 - lpCutoffMult Λ ξ : ℝ) : ℂ) * realFourierCoeff (u.eval t) ξ * fourier ξ x
  have hsum_fc : Summable fun ξ : ℤ ↦ realFourierCoeff (u.eval t) ξ := by
    refine Summable.of_norm_bounded_eventually (hsum2.mul_left B) ?_
    filter_upwards [Filter.eventually_cofinite.2 ((Set.finite_singleton (0 : ℤ)).subset
      fun ξ (h : ¬ ξ ≠ 0) ↦ by simpa using h)] with ξ hξ
    have h2N : |(ξ : ℝ)| ^ (2 : ℕ) ≤ |(ξ : ℝ)| ^ N :=
      pow_le_pow_right₀ (by exact_mod_cast Int.one_le_abs hξ) (by omega)
    refine (hcoeff_decay t ht ξ hξ).trans
      ((div_le_div_of_nonneg_left hB (by positivity) h2N).trans_eq ?_)
    rw [div_eq_mul_inv, ← Real.rpow_natCast, ← Real.rpow_neg (abs_nonneg _)]; norm_num
  have hhasSum_high : HasSum term ((lpProjHighSpacetime Λ u).eval t x : ℂ) := by
    let fc : C(UnitCircle, ℂ) := ⟨fun y ↦ (u.eval t y : ℂ),
      Complex.continuous_ofReal.comp (by rw [← u.slice_eval]; exact (u.slice t).continuous_eval)⟩
    have hhasSum_u : HasSum (fun ξ : ℤ ↦ realFourierCoeff (u.eval t) ξ * fourier ξ x)
        (u.eval t x : ℂ) := by
      have hfc : fourierCoeff ⇑fc = fun ξ ↦ realFourierCoeff (u.eval t) ξ :=
        funext fun ξ ↦ (realFourierCoeff_apply (u.eval t) ξ).symm
      convert has_pointwise_sum_fourier_series_of_summable (f := fc) (hfc ▸ hsum_fc) x using 1
      ext ξ; rw [realFourierCoeff_apply, smul_eq_mul]; rfl
    have hhasSum_p : HasSum (fun ξ : ℤ ↦
        (lpCutoffMult Λ ξ : ℂ) * realFourierCoeff (u.eval t) ξ * fourier ξ x)
        (lpProj Λ (u.eval t) x : ℂ) := by
      rw [ofReal_lpProj]
      exact hasSum_sum_of_ne_finset_zero fun _ hξ ↦ by
        simp [lpCutoffMult_eq_zero_of_notMem_support hξ]
    rw [lpProjHighSpacetime_eval, lpProjHigh_def, Complex.ofReal_sub]
    convert hhasSum_u.sub hhasSum_p using 1; ext ξ; simp only [term]; push_cast; ring
  have hterm_le (ξ : ℤ) : ‖term ξ‖ ≤ B * Λ ^ (-(M : ℝ)) * |(ξ : ℝ)| ^ (-2 : ℝ) := by
    dsimp only [term]; by_cases hle : |(ξ : ℝ)| ≤ Λ
    · rw [lpCutoffMult_eq_one_of_le hΛpos hle]
      simp only [sub_self, Complex.ofReal_zero, zero_mul, norm_zero]
      positivity
    · push Not at hle
      have hξ : ξ ≠ 0 := fun h0 ↦ by subst h0; simp at hle; linarith
      have hm : |(1 : ℝ) - lpCutoffMult Λ ξ| ≤ 1 := by
        rw [abs_of_nonneg (sub_nonneg.2 (lpCutoffMult_le_one _ _))]
        linarith [lpCutoffMult_nonneg Λ ξ]
      have h1 : ‖((1 - lpCutoffMult Λ ξ : ℝ) : ℂ) * realFourierCoeff (u.eval t) ξ *
          fourier ξ x‖ ≤ B / |(ξ : ℝ)| ^ N := by
        simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs,
          show ‖fourier ξ x‖ = 1 by simp [fourier_apply], mul_one]
        simpa using mul_le_mul hm (hcoeff_decay t ht ξ hξ) (norm_nonneg _) zero_le_one
      have hdiv : B / |(ξ : ℝ)| ^ N ≤ B / (Λ ^ M * |(ξ : ℝ)| ^ 2) := by
        rw [show N = M + 2 from rfl, pow_add]
        exact div_le_div_of_nonneg_left hB (by positivity)
          (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hΛpos.le hle.le M) (sq_nonneg _))
      exact (h1.trans hdiv).trans_eq (by
        rw [div_eq_mul_inv, mul_inv, ← mul_assoc, ← Real.rpow_natCast Λ M,
          ← Real.rpow_neg hΛpos.le, ← Real.rpow_natCast |(ξ : ℝ)| 2,
          ← Real.rpow_neg (abs_nonneg _)]; norm_num)
  have hnorm_sum : Summable fun ξ : ℤ ↦ ‖term ξ‖ :=
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hterm_le (hsum2.mul_left _)
  rw [show |(lpProjHighSpacetime Λ u).eval t x| = ‖((lpProjHighSpacetime Λ u).eval t x : ℂ)‖ by
      rw [Complex.norm_real, Real.norm_eq_abs], ← hhasSum_high.tsum_eq]
  exact (norm_tsum_le_tsum_norm hnorm_sum).trans
    ((Summable.tsum_le_tsum hterm_le hnorm_sum (hsum2.mul_left _)).trans_eq
      (by rw [tsum_mul_left]; dsimp [S]; ring))

end Papers.arxiv_2606_06916
