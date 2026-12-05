module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhaoyang Chu, Hongwei Liu, Yakui Huang,
   "Parameter-Free Adaptive Extragradient Methods for Generalized-Smooth Variational
   Inequalities", arXiv:2610.14839 (v1), https://arxiv.org/abs/2610.14839. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Basic.Real.Sign
public import Mathlib.Probability.Distributions.Bernoulli
public import Mathlib.Probability.Distributions.Uniform
public import Mathlib.Probability.Independence.InfinitePi
public import Papers.arxiv_2610_14839.AEGVRRates
public import Papers.arxiv_2610_14839.Basic
public import Papers.arxiv_2610_14839.PFAEGRates

import Mathlib.Analysis.Calculus.FDeriv.Extend
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Synthetic $2n$-Dimensional Non-Lipschitz Variational Inequality and Product Sample Space

Concrete problem instances and sample space constructions for Chu–Liu–Huang, *"Parameter-Free
Adaptive Extragradient Methods for Generalized-Smooth Variational Inequalities"*
(`arXiv:2610.14839v1`):

1. **Synthetic $2n$-dimensional non-Lipschitz variational inequality**: definition of the
   $2 \times 2$-block skew-coupled power operator `syntheticOp` on
   `EuclideanSpace ℝ (Fin (2 * n))` for $p > 2$, its decomposition `syntheticOp = diagPow +
   skewLinear` into diagonal power and skew-symmetric linear parts, continuity
   (`continuous_syntheticOp`), unique solution set $\{0\}$ (`viSolSet_syntheticOp`), exact
   solution distance `‖u‖` (`infDist_viSolSet_syntheticOp`), $p$-quasi-sharpness with constant
   $(2n)^{-p/2}$ (`isQuasiSharpVI_syntheticOp`), $\alpha$-symmetric generalized smoothness with
   $\alpha = (p - 2)/(p - 1)$ (`isAlphaSmoothOperator_syntheticOp`), failure of global Lipschitz
   continuity (`not_lipschitz_syntheticOp`), and the 2-component finite-sum representation
   `syntheticFiniteSum` (`finiteSumOperator_syntheticFiniteSum`,
   `isFiniteSumAlphaSmooth_syntheticFiniteSum`).
2. **Product probability space for variance-reduced extragradient**: the infinite product space
   `CanonicalOmega N := Π _k : ℕ, Fin N × Bool` equipped with `canonicalProb`, the i.i.d. product
   of the uniform distribution on `Fin N` and the Bernoulli distribution with parameter $P_1$,
   together with measurability (`measurable_canonicalXi`, `measurable_canonicalZeta`), coordinate
   independence (`iIndepFun_canonicalCoord`), exact marginal laws (`prob_canonicalXi_eq`,
   `prob_canonicalZeta_eq`), and filtration/enlarged-$\sigma$-algebra independence
   (`indep_canonicalXi_aegvrFiltration`, `indep_canonicalZeta_aegvrSigmaG`).
3. **Joint non-vacuity instantiations**: concrete verification that PF-AEG and AEG-VR theorems
   (`th61_iii_convergence`, `th33_i_exists`, `th33_ii_sublinear`, `th41_iii_convergence`, and
   `lem_vr_eventual_stability`) apply simultaneously on `syntheticOp`, `syntheticFiniteSum`, the
   strongly monotone linear operator `id`, and `(CanonicalOmega 2, canonicalProb 2 P₁)`.

## Main declarations

- `Papers.arxiv_2610_14839.diagPow`, `Papers.arxiv_2610_14839.skewLinear`,
  `Papers.arxiv_2610_14839.syntheticOp`, `Papers.arxiv_2610_14839.continuous_syntheticOp`,
  `Papers.arxiv_2610_14839.viSolSet_syntheticOp`,
  `Papers.arxiv_2610_14839.infDist_viSolSet_syntheticOp`,
  `Papers.arxiv_2610_14839.isQuasiSharpVI_syntheticOp`,
  `Papers.arxiv_2610_14839.isAlphaSmoothOperator_syntheticOp`,
  `Papers.arxiv_2610_14839.not_lipschitz_syntheticOp`,
  `Papers.arxiv_2610_14839.syntheticFiniteSum`,
  `Papers.arxiv_2610_14839.finiteSumOperator_syntheticFiniteSum`,
  `Papers.arxiv_2610_14839.isFiniteSumAlphaSmooth_syntheticFiniteSum`.
- `Papers.arxiv_2610_14839.CanonicalOmega`,
  `Papers.arxiv_2610_14839.canonicalStepMeasure`,
  `Papers.arxiv_2610_14839.isProbabilityMeasure_canonicalStepMeasure`,
  `Papers.arxiv_2610_14839.canonicalProb`,
  `Papers.arxiv_2610_14839.isProbabilityMeasure_canonicalProb`,
  `Papers.arxiv_2610_14839.canonicalXi`,
  `Papers.arxiv_2610_14839.canonicalZeta`,
  `Papers.arxiv_2610_14839.measurable_canonicalXi`,
  `Papers.arxiv_2610_14839.measurable_canonicalZeta`,
  `Papers.arxiv_2610_14839.iIndepFun_canonicalCoord`,
  `Papers.arxiv_2610_14839.prob_canonicalXi_eq`,
  `Papers.arxiv_2610_14839.prob_canonicalZeta_eq`,
  `Papers.arxiv_2610_14839.indep_canonicalXi_aegvrFiltration`,
  `Papers.arxiv_2610_14839.indep_canonicalZeta_aegvrSigmaG`.
- `Papers.arxiv_2610_14839.syntheticOp_pfaeg_convergence_and_sublinear_rate`,
  `Papers.arxiv_2610_14839.identityVI_pfaeg_linear_rate`,
  `Papers.arxiv_2610_14839.syntheticFiniteSum_aegvr_convergence_and_stability`.

## Source correspondence

Anchored to `AEG-20261004-article.tex` (`arXiv:2610.14839v1`):
- Section 5.1 (`\label{ex:2n_non_lipschitz_vi}`, `\eqref{eq:synthetic-vi}`–
  `\eqref{eq:synthetic-operator}`): `syntheticOp`, `continuous_syntheticOp`,
  `viSolSet_syntheticOp`, `infDist_viSolSet_syntheticOp`, `isQuasiSharpVI_syntheticOp`,
  `isAlphaSmoothOperator_syntheticOp`, `not_lipschitz_syntheticOp`, `syntheticFiniteSum`,
  `finiteSumOperator_syntheticFiniteSum`, `isFiniteSumAlphaSmooth_syntheticFiniteSum`.
- Section 4: `CanonicalOmega`, `canonicalStepMeasure`,
  `canonicalProb`, `canonicalXi`, `canonicalZeta`, `measurable_canonicalXi`,
  `measurable_canonicalZeta`, `iIndepFun_canonicalCoord`, `prob_canonicalXi_eq`,
  `prob_canonicalZeta_eq`, `indep_canonicalXi_aegvrFiltration`,
  `indep_canonicalZeta_aegvrSigmaG`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter Finset MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal InnerProductSpace NNReal Topology

namespace Papers.arxiv_2610_14839

section SyntheticExample

private noncomputable def signedRpow (q t : ℝ) : ℝ :=
  Real.sign t * |t| ^ q

private lemma signedRpow_zero (q : ℝ) : signedRpow q 0 = 0 := by
  simp [signedRpow]

private lemma abs_signedRpow {q : ℝ} (hq : q ≠ 0) (t : ℝ) :
    |signedRpow q t| = |t| ^ q := by
  rw [signedRpow, abs_mul, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg t) q)]
  rcases lt_trichotomy t 0 with ht | rfl | ht
  · rw [Real.sign_of_neg ht, abs_neg, abs_one, one_mul]
  · simp [hq]
  · rw [Real.sign_of_pos ht, abs_one, one_mul]

private lemma signedRpow_mul_self {q : ℝ} (hq : 0 < q) (t : ℝ) :
    signedRpow q t * t = |t| ^ (q + 1) := by
  rcases lt_trichotomy t 0 with ht | rfl | ht
  · have hnt : 0 < -t := neg_pos.mpr ht
    rw [signedRpow, Real.sign_of_neg ht, abs_of_neg ht]
    calc (-1 : ℝ) * (-t) ^ q * t
        = (-t) ^ q * (-t) := by ring
      _ = (-t) ^ q * (-t) ^ (1 : ℝ) := by rw [Real.rpow_one]
      _ = (-t) ^ (q + 1) := (Real.rpow_add hnt q 1).symm
  · have hq1 : q + 1 ≠ 0 := by linarith
    simp [signedRpow, hq1]
  · rw [signedRpow, Real.sign_of_pos ht, abs_of_pos ht, one_mul]
    nth_rw 2 [← Real.rpow_one t]
    exact (Real.rpow_add ht q 1).symm

private lemma hasDerivAt_signedRpow_ne {q : ℝ} {x : ℝ} (hx : x ≠ 0) :
    HasDerivAt (signedRpow q) (q * |x| ^ (q - 1)) x := by
  rcases hx.lt_or_gt with hneg | hpos
  · have hev : (fun y : ℝ ↦ -((-y) ^ q)) =ᶠ[𝓝 x] signedRpow q := by
      filter_upwards [Iio_mem_nhds hneg] with y (hy : y < 0)
      rw [signedRpow, Real.sign_of_neg hy, abs_of_neg hy, neg_one_mul]
    have hd1 : HasDerivAt (fun y : ℝ ↦ -y) (-1) x := hasDerivAt_neg x
    have hd2 : HasDerivAt (fun z : ℝ ↦ z ^ q) (q * (-x) ^ (q - 1)) (-x) :=
      Real.hasDerivAt_rpow_const (Or.inl (neg_ne_zero.mpr hx))
    have hd3 : HasDerivAt (fun y : ℝ ↦ -((-y) ^ q)) (-(q * (-x) ^ (q - 1) * (-1))) x :=
      (hd2.comp x hd1).neg
    refine (hd3.congr_of_eventuallyEq hev.symm).congr_deriv ?_
    rw [abs_of_neg hneg]
    ring
  · have hev : (fun y : ℝ ↦ y ^ q) =ᶠ[𝓝 x] signedRpow q := by
      filter_upwards [Ioi_mem_nhds hpos] with y (hy : 0 < y)
      rw [signedRpow, Real.sign_of_pos hy, abs_of_pos hy, one_mul]
    have hd : HasDerivAt (fun y : ℝ ↦ y ^ q) (q * x ^ (q - 1)) x :=
      Real.hasDerivAt_rpow_const (Or.inl hx)
    refine (hd.congr_of_eventuallyEq hev.symm).congr_deriv ?_
    rw [abs_of_pos hpos]

private lemma hasDerivAt_signedRpow {q : ℝ} (hq : 1 < q) (t : ℝ) :
    HasDerivAt (signedRpow q) (q * |t| ^ (q - 1)) t := by
  rcases eq_or_ne t 0 with rfl | ht
  · refine hasDerivAt_of_hasDerivAt_of_ne (fun _ hx ↦ hasDerivAt_signedRpow_ne hx) ?_ ?_
    · rw [Metric.continuousAt_iff]
      intro ε hε
      refine ⟨min ε 1, lt_min hε zero_lt_one, fun {y} hy ↦ ?_⟩
      rw [Real.dist_eq, sub_zero] at hy
      rw [Real.dist_eq, signedRpow_zero, sub_zero, abs_signedRpow (by linarith)]
      rcases eq_or_ne y 0 with rfl | hy0
      · simpa [show q ≠ 0 by linarith] using hε
      · have h1 : |y| ^ q ≤ |y| ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_ge (abs_pos.mpr hy0)
            (hy.trans_le (min_le_right ε 1)).le hq.le
        rw [Real.rpow_one] at h1
        exact h1.trans_lt (hy.trans_le (min_le_left ε 1))
    · have hcont : Continuous (fun y : ℝ ↦ q * |y| ^ (q - 1)) :=
        continuous_const.mul (continuous_abs.rpow_const fun _ ↦ Or.inr (by linarith))
      exact hcont.continuousAt
  · exact hasDerivAt_signedRpow_ne ht

private lemma continuous_signedRpow {q : ℝ} (hq : 1 < q) :
    Continuous (signedRpow q) :=
  continuous_iff_continuousAt.mpr fun t ↦ (hasDerivAt_signedRpow hq t).continuousAt

private lemma abs_signedRpow_sub_le {q : ℝ} (hq : 1 < q) (a b : ℝ) :
    |signedRpow q a - signedRpow q b| ≤ q * (max |a| |b|) ^ (q - 1) * |a - b| := by
  have hdiff : ∀ x ∈ Set.uIcc b a, DifferentiableAt ℝ (signedRpow q) x :=
    fun x _ ↦ (hasDerivAt_signedRpow hq x).differentiableAt
  have hbound : ∀ x ∈ Set.uIcc b a, ‖deriv (signedRpow q) x‖ ≤ q * (max |a| |b|) ^ (q - 1) := by
    intro x hx
    rw [(hasDerivAt_signedRpow hq x).deriv, Real.norm_of_nonneg (by positivity)]
    have hx_abs : |x| ≤ max |a| |b| := by
      rw [Set.uIcc, Set.mem_Icc] at hx
      refine abs_le.mpr ⟨?_, ?_⟩
      · have hmin : -(max |a| |b|) ≤ min b a := by
          refine le_min ?_ ?_
          · linarith [neg_le_abs b, le_max_right |a| |b|]
          · linarith [neg_le_abs a, le_max_left |a| |b|]
        linarith [hx.1]
      · have hmax : max b a ≤ max |a| |b| := by
          rw [max_comm]
          exact max_le_max (le_abs_self a) (le_abs_self b)
        linarith [hx.2]
    have hpow : |x| ^ (q - 1) ≤ (max |a| |b|) ^ (q - 1) :=
      Real.rpow_le_rpow (abs_nonneg x) hx_abs (by linarith)
    exact mul_le_mul_of_nonneg_left hpow (by positivity)
  simpa only [Real.norm_eq_abs] using
    (convex_uIcc b a).norm_image_sub_le_of_norm_deriv_le hdiff hbound
      Set.left_mem_uIcc Set.right_mem_uIcc

private lemma rpow_add_le_two_rpow_mul {u v q : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) (hq : 0 ≤ q) :
    (u + v) ^ q ≤ (2 : ℝ) ^ q * (u ^ q + v ^ q) := by
  have huv : u + v ≤ 2 * max u v := by linarith [le_max_left u v, le_max_right u v]
  calc (u + v) ^ q
      ≤ (2 * max u v) ^ q := Real.rpow_le_rpow (add_nonneg hu hv) huv hq
    _ = (2 : ℝ) ^ q * (max u v) ^ q := Real.mul_rpow zero_le_two (le_max_of_le_left hu)
    _ ≤ (2 : ℝ) ^ q * (u ^ q + v ^ q) := by
      refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg zero_le_two q)
      rcases le_total u v with h | h
      · rw [max_eq_right h]
        linarith [Real.rpow_nonneg hu q]
      · rw [max_eq_left h]
        linarith [Real.rpow_nonneg hv q]

private lemma even_add_one_lt {n : ℕ} {j : Fin (2 * n)} (hj : j.val % 2 = 0) :
    j.val + 1 < 2 * n := by
  obtain ⟨k, hk⟩ := Nat.dvd_of_mod_eq_zero hj
  have hlt : 2 * k < 2 * n := hk ▸ j.isLt
  omega

private lemma sub_one_lt {n : ℕ} (j : Fin (2 * n)) :
    j.val - 1 < 2 * n :=
  Nat.lt_of_le_of_lt (Nat.sub_le j.val 1) j.isLt

private noncomputable def partnerEquiv (n : ℕ) : Equiv.Perm (Fin (2 * n)) where
  toFun j :=
    if hj : j.val % 2 = 0 then ⟨j.val + 1, even_add_one_lt hj⟩
    else ⟨j.val - 1, sub_one_lt j⟩
  invFun j :=
    if hj : j.val % 2 = 0 then ⟨j.val + 1, even_add_one_lt hj⟩
    else ⟨j.val - 1, sub_one_lt j⟩
  left_inv j := by
    dsimp only
    ext
    by_cases hj : j.val % 2 = 0
    · rw [dite_eq_left hj]
      have hj1 : ((⟨j.val + 1, even_add_one_lt hj⟩ : Fin (2 * n)).val) % 2 ≠ 0 := by
        change (j.val + 1) % 2 ≠ 0
        omega
      rw [dite_eq_right hj1]
      change (j.val + 1) - 1 = j.val
      omega
    · rw [dite_eq_right hj]
      have hj1 : ((⟨j.val - 1, sub_one_lt j⟩ : Fin (2 * n)).val) % 2 = 0 := by
        change (j.val - 1) % 2 = 0
        omega
      rw [dite_eq_left hj1]
      change (j.val - 1) + 1 = j.val
      omega
  right_inv j := by
    dsimp only
    ext
    by_cases hj : j.val % 2 = 0
    · rw [dite_eq_left hj]
      have hj1 : ((⟨j.val + 1, even_add_one_lt hj⟩ : Fin (2 * n)).val) % 2 ≠ 0 := by
        change (j.val + 1) % 2 ≠ 0
        omega
      rw [dite_eq_right hj1]
      change (j.val + 1) - 1 = j.val
      omega
    · rw [dite_eq_right hj]
      have hj1 : ((⟨j.val - 1, sub_one_lt j⟩ : Fin (2 * n)).val) % 2 = 0 := by
        change (j.val - 1) % 2 = 0
        omega
      rw [dite_eq_left hj1]
      change (j.val - 1) + 1 = j.val
      omega

private lemma partnerEquiv_apply_even {n : ℕ} {j : Fin (2 * n)} (hj : j.val % 2 = 0) :
    partnerEquiv n j = ⟨j.val + 1, even_add_one_lt hj⟩ :=
  dite_eq_left hj

private lemma partnerEquiv_apply_odd {n : ℕ} {j : Fin (2 * n)} (hj : j.val % 2 ≠ 0) :
    partnerEquiv n j = ⟨j.val - 1, sub_one_lt j⟩ :=
  dite_eq_right hj

private lemma partnerEquiv_mod_ne {n : ℕ} (j : Fin (2 * n)) :
    (partnerEquiv n j).val % 2 ≠ j.val % 2 := by
  by_cases hj : j.val % 2 = 0
  · rw [partnerEquiv_apply_even hj, Fin.val_mk]
    omega
  · rw [partnerEquiv_apply_odd hj, Fin.val_mk]
    omega

/-- Diagonal signed-power component `u ↦ (sign(u_j) |u_j|^(p - 1))_{j=1}^{2n}` of the
synthetic $2n$-dimensional variational inequality operator. -/
noncomputable def diagPow (n : ℕ) (p : ℝ)
    (u : EuclideanSpace ℝ (Fin (2 * n))) : EuclideanSpace ℝ (Fin (2 * n)) :=
  WithLp.toLp 2 fun j : Fin (2 * n) ↦ Real.sign (u j) * |u j| ^ (p - 1)

/-- Coordinate evaluation of `diagPow`. -/
@[simp]
theorem diagPow_apply (n : ℕ) (p : ℝ)
    (u : EuclideanSpace ℝ (Fin (2 * n))) (j : Fin (2 * n)) :
    diagPow n p u j = Real.sign (u j) * |u j| ^ (p - 1) :=
  rfl

/-- Block-diagonal skew-symmetric linear component `u ↦ (u_2, -u_1, ..., u_{2n}, -u_{2n-1})` of
the synthetic $2n$-dimensional variational inequality operator. -/
noncomputable def skewLinear (n : ℕ)
    (u : EuclideanSpace ℝ (Fin (2 * n))) : EuclideanSpace ℝ (Fin (2 * n)) :=
  WithLp.toLp 2 fun j : Fin (2 * n) ↦
    if hj : j.val % 2 = 0 then
      u ⟨j.val + 1, by
        obtain ⟨k, hk⟩ := Nat.dvd_of_mod_eq_zero hj
        have hlt : 2 * k < 2 * n := hk ▸ j.isLt
        omega⟩
    else -(u ⟨j.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le j.val 1) j.isLt⟩)

/-- Coordinate evaluation of `skewLinear` at an even index. -/
theorem skewLinear_apply_even {n : ℕ} (u : EuclideanSpace ℝ (Fin (2 * n)))
    {j : Fin (2 * n)} (hj : j.val % 2 = 0) (h : j.val + 1 < 2 * n) :
    skewLinear n u j = u ⟨j.val + 1, h⟩ :=
  dite_eq_left hj

/-- Coordinate evaluation of `skewLinear` at an odd index. -/
theorem skewLinear_apply_odd {n : ℕ} (u : EuclideanSpace ℝ (Fin (2 * n)))
    {j : Fin (2 * n)} (hj : j.val % 2 ≠ 0) (h : j.val - 1 < 2 * n) :
    skewLinear n u j = -(u ⟨j.val - 1, h⟩) :=
  dite_eq_right hj

private noncomputable def skewSign (n : ℕ) (j : Fin (2 * n)) : ℝ :=
  if j.val % 2 = 0 then 1 else -1

private lemma skewLinear_eq_skewSign_mul (n : ℕ)
    (u : EuclideanSpace ℝ (Fin (2 * n))) (j : Fin (2 * n)) :
    skewLinear n u j = skewSign n j * u (partnerEquiv n j) := by
  by_cases hj : j.val % 2 = 0
  · rw [skewLinear_apply_even u hj (even_add_one_lt hj), skewSign, ite_eq_left hj, one_mul,
      partnerEquiv_apply_even hj]
  · rw [skewLinear_apply_odd u hj (sub_one_lt j), skewSign, ite_eq_right hj, neg_one_mul,
      partnerEquiv_apply_odd hj]

/-- Synthetic $2n$-dimensional non-Lipschitz operator with $2 \times 2$ skew-coupled blocks and
diagonal power growth of order $p - 1$. -/
noncomputable def syntheticOp (n : ℕ) (p : ℝ)
    (u : EuclideanSpace ℝ (Fin (2 * n))) : EuclideanSpace ℝ (Fin (2 * n)) :=
  WithLp.toLp 2 fun j : Fin (2 * n) ↦
    if hj : j.val % 2 = 0 then
      Real.sign (u j) * |u j| ^ (p - 1) +
        u ⟨j.val + 1, by
          obtain ⟨k, hk⟩ := Nat.dvd_of_mod_eq_zero hj
          have hlt : 2 * k < 2 * n := hk ▸ j.isLt
          omega⟩
    else
      Real.sign (u j) * |u j| ^ (p - 1) -
        u ⟨j.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le j.val 1) j.isLt⟩

/-- Coordinate evaluation of `syntheticOp` at an even index. -/
theorem syntheticOp_apply_even {n : ℕ} (p : ℝ) (u : EuclideanSpace ℝ (Fin (2 * n)))
    {j : Fin (2 * n)} (hj : j.val % 2 = 0) (h : j.val + 1 < 2 * n) :
    syntheticOp n p u j =
      Real.sign (u j) * |u j| ^ (p - 1) + u ⟨j.val + 1, h⟩ :=
  dite_eq_left hj

/-- Coordinate evaluation of `syntheticOp` at an odd index. -/
theorem syntheticOp_apply_odd {n : ℕ} (p : ℝ) (u : EuclideanSpace ℝ (Fin (2 * n)))
    {j : Fin (2 * n)} (hj : j.val % 2 ≠ 0) (h : j.val - 1 < 2 * n) :
    syntheticOp n p u j =
      Real.sign (u j) * |u j| ^ (p - 1) - u ⟨j.val - 1, h⟩ :=
  dite_eq_right hj

/-- Additive decomposition `syntheticOp n p u = diagPow n p u + skewLinear n u`. -/
theorem syntheticOp_eq_diagPow_add_skewLinear (n : ℕ) (p : ℝ)
    (u : EuclideanSpace ℝ (Fin (2 * n))) :
    syntheticOp n p u = diagPow n p u + skewLinear n u := by
  ext j
  rw [PiLp.add_apply, diagPow_apply]
  by_cases hj : j.val % 2 = 0
  · rw [syntheticOp_apply_even p u hj (even_add_one_lt hj),
      skewLinear_apply_even u hj (even_add_one_lt hj)]
  · rw [syntheticOp_apply_odd p u hj (sub_one_lt j),
      skewLinear_apply_odd u hj (sub_one_lt j), sub_eq_add_neg]

private lemma continuous_diagPow (n : ℕ) (p : ℝ) (hp : 2 < p) :
    Continuous (diagPow n p) := by
  refine (PiLp.uniformContinuous_toLp 2 _).continuous.comp (continuous_pi fun j ↦ ?_)
  have hc : Continuous (fun u : EuclideanSpace ℝ (Fin (2 * n)) ↦ u j) :=
    (continuous_apply j).comp (PiLp.uniformContinuous_ofLp 2 _).continuous
  exact (continuous_signedRpow (by linarith)).comp hc

private lemma continuous_skewLinear (n : ℕ) :
    Continuous (skewLinear n) := by
  have heq : skewLinear n =
      fun u ↦ WithLp.toLp 2 fun j : Fin (2 * n) ↦ skewSign n j * u (partnerEquiv n j) := by
    ext u j
    rw [skewLinear_eq_skewSign_mul]
  rw [heq]
  refine (PiLp.uniformContinuous_toLp 2 _).continuous.comp (continuous_pi fun j ↦ ?_)
  exact continuous_const.mul
    ((continuous_apply (partnerEquiv n j)).comp (PiLp.uniformContinuous_ofLp 2 _).continuous)

/-- Global continuity of `syntheticOp n p` for `p > 2`. -/
theorem continuous_syntheticOp (n : ℕ) (p : ℝ) (hp : 2 < p) :
    Continuous (syntheticOp n p) := by
  have heq : syntheticOp n p = fun u ↦ diagPow n p u + skewLinear n u :=
    funext (syntheticOp_eq_diagPow_add_skewLinear n p)
  rw [heq]
  exact (continuous_diagPow n p hp).add (continuous_skewLinear n)

private lemma inner_skewLinear_self (n : ℕ) (u : EuclideanSpace ℝ (Fin (2 * n))) :
    inner ℝ (skewLinear n u) u = 0 := by
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
  set S : ℝ := ∑ j : Fin (2 * n), u j * skewLinear n u j
  have hS_perm : S = ∑ j : Fin (2 * n),
      u (partnerEquiv n j) * skewLinear n u (partnerEquiv n j) :=
    (Equiv.sum_comp (partnerEquiv n) (fun j ↦ u j * skewLinear n u j)).symm
  have hpair : ∀ j : Fin (2 * n),
      u j * skewLinear n u j +
        u (partnerEquiv n j) * skewLinear n u (partnerEquiv n j) = 0 := by
    intro j
    have hinv : partnerEquiv n (partnerEquiv n j) = j := (partnerEquiv n).left_inv j
    rw [skewLinear_eq_skewSign_mul, skewLinear_eq_skewSign_mul, hinv]
    have hne := partnerEquiv_mod_ne j
    have hsign : skewSign n j + skewSign n (partnerEquiv n j) = 0 := by
      by_cases hj : j.val % 2 = 0
      · have hj' : (partnerEquiv n j).val % 2 ≠ 0 := by omega
        simp [skewSign, hj, hj']
      · have hj' : (partnerEquiv n j).val % 2 = 0 := by omega
        simp [skewSign, hj, hj']
    calc u j * (skewSign n j * u (partnerEquiv n j)) +
          u (partnerEquiv n j) * (skewSign n (partnerEquiv n j) * u j)
        = u j * u (partnerEquiv n j) * (skewSign n j + skewSign n (partnerEquiv n j)) := by ring
      _ = 0 := by rw [hsign, mul_zero]
  have h2S : S + S = 0 := by
    calc S + S
        = (∑ j : Fin (2 * n), u j * skewLinear n u j) +
            ∑ j : Fin (2 * n), u (partnerEquiv n j) * skewLinear n u (partnerEquiv n j) := by
          nth_rw 2 [hS_perm]
      _ = ∑ j : Fin (2 * n),
            (u j * skewLinear n u j +
              u (partnerEquiv n j) * skewLinear n u (partnerEquiv n j)) :=
          (Finset.sum_add_distrib).symm
      _ = 0 := Finset.sum_eq_zero fun j _ ↦ hpair j
  linarith

private lemma inner_syntheticOp_self (n : ℕ) {p : ℝ} (hp : 1 < p)
    (u : EuclideanSpace ℝ (Fin (2 * n))) :
    inner ℝ (syntheticOp n p u) u = ∑ j : Fin (2 * n), |u j| ^ p := by
  rw [syntheticOp_eq_diagPow_add_skewLinear, inner_add_left, inner_skewLinear_self, add_zero]
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, diagPow_apply]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [mul_comm (u j)]
  simpa [signedRpow, sub_add_cancel] using signedRpow_mul_self (sub_pos.mpr hp) (u j)

@[simp]
private lemma syntheticOp_zero (n : ℕ) (p : ℝ) :
    syntheticOp n p 0 = 0 := by
  ext j
  by_cases hj : j.val % 2 = 0
  · simp [syntheticOp_apply_even p 0 hj (even_add_one_lt hj)]
  · simp [syntheticOp_apply_odd p 0 hj (sub_one_lt j)]

/-- The unique solution of the unconstrained synthetic variational inequality on
`EuclideanSpace ℝ (Fin (2 * n))` for `p > 2` is `0`. -/
theorem viSolSet_syntheticOp (n : ℕ) (p : ℝ) (hp : 2 < p) :
    viSolSet Set.univ (syntheticOp n p) = {0} := by
  ext x
  rw [mem_viSolSet_iff, Set.mem_singleton_iff]
  refine ⟨fun ⟨_, hvi⟩ ↦ ?_, ?_⟩
  · have h0 := hvi 0 (Set.mem_univ 0)
    rw [zero_sub, inner_neg_right, inner_syntheticOp_self n (by linarith) x] at h0
    have hsum_zero : ∑ j : Fin (2 * n), |x j| ^ p = 0 :=
      le_antisymm (by linarith)
        (Finset.sum_nonneg fun j _ ↦ Real.rpow_nonneg (abs_nonneg (x j)) p)
    have hterm_zero : ∀ j ∈ (Finset.univ : Finset (Fin (2 * n))), |x j| ^ p = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ Real.rpow_nonneg (abs_nonneg (x j)) p).mp
        hsum_zero
    ext j
    have hj : |x j| ^ p = 0 := hterm_zero j (Finset.mem_univ j)
    rw [Real.rpow_eq_zero (abs_nonneg (x j)) (by linarith)] at hj
    exact abs_eq_zero.mp hj
  · rintro rfl
    refine ⟨Set.mem_univ 0, fun u _ ↦ ?_⟩
    rw [syntheticOp_zero, inner_zero_left]

/-- Exact distance `Metric.infDist u (viSolSet Set.univ (syntheticOp n p)) = ‖u‖` for `p > 2`. -/
theorem infDist_viSolSet_syntheticOp (n : ℕ) (p : ℝ) (hp : 2 < p)
    (u : EuclideanSpace ℝ (Fin (2 * n))) :
    Metric.infDist u (viSolSet Set.univ (syntheticOp n p)) = ‖u‖ := by
  rw [viSolSet_syntheticOp n p hp, Metric.infDist_singleton, dist_zero_right]

/-- For `n ≥ 1` and `p > 2`, `syntheticOp n p` is `p`-quasi-sharp on `Set.univ` with modulus
`(2 * n) ^ (-p / 2)`. -/
theorem isQuasiSharpVI_syntheticOp (n : ℕ) (p : ℝ) (hn : n ≥ 1) (hp : 2 < p) :
    IsQuasiSharpVI Set.univ (syntheticOp n p) p ((2 * (n : ℝ)) ^ (-p / 2)) := by
  refine ⟨⟨0, by rw [viSolSet_syntheticOp n p hp]; exact Set.mem_singleton 0⟩, ?_⟩
  intro u _ u_star hu_star
  change u_star ∈ viSolSet Set.univ (syntheticOp n p) at hu_star
  rw [viSolSet_syntheticOp n p hp, Set.mem_singleton_iff] at hu_star
  subst hu_star
  have hinf : Metric.infDist u {x | GameTheory.IsVariationalInequalitySol Set.univ
      (syntheticOp n p) x} = ‖u‖ :=
    infDist_viSolSet_syntheticOp n p hp u
  rw [hinf, sub_zero, inner_syntheticOp_self n (by linarith) u]
  have hne : (Finset.univ : Finset (Fin (2 * n))).Nonempty :=
    ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
  obtain ⟨j₀, _, hj₀⟩ := Finset.exists_max_image Finset.univ (fun j : Fin (2 * n) ↦ |u j|) hne
  have h2n_pos : (0 : ℝ) < 2 * (n : ℝ) := by positivity
  have hnorm_sq : ‖u‖ ^ 2 ≤ (2 * (n : ℝ)) * |u j₀| ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2]
    calc ∑ j : Fin (2 * n), ‖u j‖ ^ 2
        ≤ ∑ _j : Fin (2 * n), |u j₀| ^ 2 := by
          refine Finset.sum_le_sum fun j _ ↦ ?_
          rw [Real.norm_eq_abs]
          exact sq_le_sq' (by linarith [abs_nonneg (u j), hj₀ j (Finset.mem_univ j)])
            (hj₀ j (Finset.mem_univ j))
      _ = (2 * (n : ℝ)) * |u j₀| ^ 2 := by
          simp [Finset.sum_const, nsmul_eq_mul, Nat.cast_mul]
  have hdiv_le : (2 * (n : ℝ))⁻¹ * ‖u‖ ^ 2 ≤ |u j₀| ^ 2 := by
    rw [inv_mul_le_iff₀ h2n_pos]
    exact hnorm_sq
  have hrpow := Real.rpow_le_rpow (by positivity) hdiv_le (by positivity : 0 ≤ p / 2)
  have hp2_mul : ((2 : ℕ) : ℝ) * (p / 2) = p := by norm_num; ring
  have hlhs : ((2 * (n : ℝ))⁻¹ * ‖u‖ ^ 2) ^ (p / 2) = (2 * (n : ℝ)) ^ (-p / 2) * ‖u‖ ^ p := by
    rw [Real.mul_rpow (inv_nonneg.mpr h2n_pos.le) (sq_nonneg ‖u‖),
      Real.inv_rpow h2n_pos.le, ← Real.rpow_neg h2n_pos.le, neg_div]
    congr 1
    rw [← Real.rpow_natCast ‖u‖ 2, ← Real.rpow_mul (norm_nonneg u), hp2_mul]
  have hrhs : (|u j₀| ^ 2) ^ (p / 2) = |u j₀| ^ p := by
    rw [← Real.rpow_natCast |u j₀| 2, ← Real.rpow_mul (abs_nonneg (u j₀)), hp2_mul]
  rw [hlhs, hrhs] at hrpow
  exact hrpow.trans (Finset.single_le_sum (fun j _ ↦ Real.rpow_nonneg (abs_nonneg (u j)) p)
    (Finset.mem_univ j₀))

private lemma norm_skewLinear (n : ℕ) (v : EuclideanSpace ℝ (Fin (2 * n))) :
    ‖skewLinear n v‖ = ‖v‖ := by
  rw [PiLp.norm_eq_of_L2, PiLp.norm_eq_of_L2]
  congr 1
  have hsq : ∀ j : Fin (2 * n), ‖skewLinear n v j‖ ^ 2 = ‖v (partnerEquiv n j)‖ ^ 2 := by
    intro j
    rw [skewLinear_eq_skewSign_mul, norm_mul, mul_pow]
    have hs : ‖skewSign n j‖ ^ 2 = 1 := by
      by_cases hj : j.val % 2 = 0 <;> simp [skewSign, hj]
    rw [hs, one_mul]
  simp_rw [hsq]
  exact Equiv.sum_comp (partnerEquiv n) (fun j ↦ ‖v j‖ ^ 2)

private lemma norm_diagPow_sub_le (n : ℕ) {p : ℝ} (hp : 2 < p)
    (y y' : EuclideanSpace ℝ (Fin (2 * n))) :
    ‖diagPow n p y - diagPow n p y'‖ ≤
      (p - 1) * (2 : ℝ) ^ (p - 2) *
        (‖diagPow n p y'‖ ^ ((p - 2) / (p - 1)) + ‖y - y'‖ ^ (p - 2)) * ‖y - y'‖ := by
  set α : ℝ := (p - 2) / (p - 1)
  have hp1 : 0 < p - 1 := by linarith
  have hp2 : 0 < p - 2 := by linarith
  have hα_pos : 0 < α := div_pos hp2 hp1
  set M : ℝ := (p - 1) * (2 : ℝ) ^ (p - 2) * (‖diagPow n p y'‖ ^ α + ‖y - y'‖ ^ (p - 2))
  have hM_nonneg : 0 ≤ M := by positivity
  have hcoord : ∀ j : Fin (2 * n), ‖(diagPow n p y - diagPow n p y') j‖ ≤ M * ‖(y - y') j‖ := by
    intro j
    rw [PiLp.sub_apply, PiLp.sub_apply, diagPow_apply, diagPow_apply, Real.norm_eq_abs,
      Real.norm_eq_abs]
    have h1 : |signedRpow (p - 1) (y j) - signedRpow (p - 1) (y' j)| ≤
        (p - 1) * (max |y j| |y' j|) ^ (p - 2) * |y j - y' j| := by
      have hsub := abs_signedRpow_sub_le (by linarith : 1 < p - 1) (y j) (y' j)
      rwa [show (p - 1) - 1 = p - 2 by ring] at hsub
    have hmax : max |y j| |y' j| ≤ |y' j| + |y j - y' j| := by
      refine max_le ?_ (le_add_of_nonneg_right (abs_nonneg _))
      calc |y j| = |y' j + (y j - y' j)| := by ring_nf
        _ ≤ |y' j| + |y j - y' j| := abs_add_le _ _
    have h2 : (max |y j| |y' j|) ^ (p - 2) ≤
        (2 : ℝ) ^ (p - 2) * (|y' j| ^ (p - 2) + |y j - y' j| ^ (p - 2)) := by
      calc (max |y j| |y' j|) ^ (p - 2)
          ≤ (|y' j| + |y j - y' j|) ^ (p - 2) :=
            Real.rpow_le_rpow (le_max_of_le_left (abs_nonneg _)) hmax hp2.le
        _ ≤ (2 : ℝ) ^ (p - 2) * (|y' j| ^ (p - 2) + |y j - y' j| ^ (p - 2)) :=
            rpow_add_le_two_rpow_mul (abs_nonneg _) (abs_nonneg _) hp2.le
    have hy'_pow : |y' j| ^ (p - 2) ≤ ‖diagPow n p y'‖ ^ α := by
      have hle : |y' j| ^ (p - 1) ≤ ‖diagPow n p y'‖ := by
        have hdist : |Real.sign (y' j) * |y' j| ^ (p - 1)| ≤ ‖diagPow n p y'‖ := by
          simpa only [diagPow_apply, PiLp.zero_apply, Real.norm_eq_abs, dist_zero_right] using
            PiLp.dist_apply_le (diagPow n p y') 0 j
        exact (abs_signedRpow hp1.ne' (y' j)).symm.trans_le hdist
      calc |y' j| ^ (p - 2)
          = (|y' j| ^ (p - 1)) ^ α := by
            rw [← Real.rpow_mul (abs_nonneg (y' j)),
              mul_div_cancel₀ (p - 2) hp1.ne']
        _ ≤ ‖diagPow n p y'‖ ^ α :=
            Real.rpow_le_rpow (Real.rpow_nonneg (abs_nonneg _) _) hle hα_pos.le
    have hdiff_pow : |y j - y' j| ^ (p - 2) ≤ ‖y - y'‖ ^ (p - 2) := by
      have hle : |y j - y' j| ≤ ‖y - y'‖ := by
        simpa only [PiLp.sub_apply, PiLp.zero_apply, Real.norm_eq_abs, dist_zero_right] using
          PiLp.dist_apply_le (y - y') 0 j
      exact Real.rpow_le_rpow (abs_nonneg _) hle hp2.le
    have hcomb : (p - 1) * (max |y j| |y' j|) ^ (p - 2) ≤ M := by
      dsimp only [M]
      have h2' : (max |y j| |y' j|) ^ (p - 2) ≤
          (2 : ℝ) ^ (p - 2) * (‖diagPow n p y'‖ ^ α + ‖y - y'‖ ^ (p - 2)) :=
        h2.trans (mul_le_mul_of_nonneg_left (add_le_add hy'_pow hdiff_pow)
          (Real.rpow_nonneg zero_le_two _))
      calc (p - 1) * (max |y j| |y' j|) ^ (p - 2)
          ≤ (p - 1) * ((2 : ℝ) ^ (p - 2) * (‖diagPow n p y'‖ ^ α + ‖y - y'‖ ^ (p - 2))) :=
            mul_le_mul_of_nonneg_left h2' hp1.le
        _ = (p - 1) * (2 : ℝ) ^ (p - 2) * (‖diagPow n p y'‖ ^ α + ‖y - y'‖ ^ (p - 2)) := by ring
    exact h1.trans (mul_le_mul_of_nonneg_right hcomb (abs_nonneg _))
  rw [PiLp.norm_eq_of_L2, PiLp.norm_eq_of_L2]
  calc √(∑ j : Fin (2 * n), ‖(diagPow n p y - diagPow n p y') j‖ ^ 2)
      ≤ √(∑ j : Fin (2 * n), (M * ‖(y - y') j‖) ^ 2) := by
        refine Real.sqrt_le_sqrt (Finset.sum_le_sum fun j _ ↦ ?_)
        exact sq_le_sq' (by linarith [norm_nonneg ((diagPow n p y - diagPow n p y') j), hcoord j])
          (hcoord j)
    _ = √(M ^ 2 * ∑ j : Fin (2 * n), ‖(y - y') j‖ ^ 2) := by
        congr 1
        simp_rw [mul_pow, ← Finset.mul_sum]
    _ = M * √(∑ j : Fin (2 * n), ‖(y - y') j‖ ^ 2) := by
        rw [Real.sqrt_mul (sq_nonneg M), Real.sqrt_sq hM_nonneg]

private lemma norm_diagPow_le_syntheticOp {n : ℕ} {p : ℝ} (hp : 2 < p)
    (u : EuclideanSpace ℝ (Fin (2 * n))) :
    ‖diagPow n p u‖ ^ ((p - 2) / (p - 1)) ≤
      (2 * (n : ℝ)) ^ ((p - 2) / (2 * (p - 1))) *
        (2 + (2 : ℝ) ^ ((p - 2) / (p - 1)) * ‖syntheticOp n p u‖ ^ ((p - 2) / (p - 1))) := by
  have hp1 : 0 < p - 1 := by linarith
  have hp2 : 0 < p - 2 := by linarith
  rcases eq_or_ne n 0 with rfl | hn0
  · have hu0 : diagPow 0 p u = 0 := by ext j; exact j.elim0
    have h0a : (0 : ℝ) ^ ((p - 2) / (p - 1)) = 0 := Real.zero_rpow (by positivity)
    have h0b : (0 : ℝ) ^ ((p - 2) / (2 * (p - 1))) = 0 := Real.zero_rpow (by positivity)
    have h20 : (2 * ((0 : ℕ) : ℝ)) = 0 := by norm_num
    rw [hu0, norm_zero, h0a, h20, h0b, zero_mul]
  · set α : ℝ := (p - 2) / (p - 1)
    have hα_pos : 0 < α := div_pos hp2 hp1
    have hcoord : ∀ j : Fin (2 * n),
        |u j| ^ (p - 2) ≤ 2 + (2 : ℝ) ^ α * ‖syntheticOp n p u‖ ^ α := by
      intro j
      set j' : Fin (2 * n) := partnerEquiv n j
      set r : ℝ := max |u j| |u j'|
      have hr_nonneg : 0 ≤ r := le_max_of_le_left (abs_nonneg _)
      have hbound_pair : ∀ k : Fin (2 * n),
          |u k| ^ (p - 1) ≤ ‖syntheticOp n p u‖ + |u (partnerEquiv n k)| := by
        intro k
        have hF_k : |syntheticOp n p u k| ≤ ‖syntheticOp n p u‖ := by
          simpa only [PiLp.zero_apply, Real.norm_eq_abs, dist_zero_right] using
            PiLp.dist_apply_le (syntheticOp n p u) 0 k
        by_cases hk : k.val % 2 = 0
        · have hFk_eq : syntheticOp n p u k =
              signedRpow (p - 1) (u k) + u (partnerEquiv n k) := by
            rw [syntheticOp_apply_even p u hk (even_add_one_lt hk), partnerEquiv_apply_even hk,
              signedRpow]
          have htri : |signedRpow (p - 1) (u k)| ≤
              |syntheticOp n p u k| + |u (partnerEquiv n k)| := by
            calc |signedRpow (p - 1) (u k)|
                = |syntheticOp n p u k - u (partnerEquiv n k)| := by
                  rw [hFk_eq, add_sub_cancel_right]
              _ ≤ |syntheticOp n p u k| + |u (partnerEquiv n k)| := abs_sub _ _
          rw [abs_signedRpow hp1.ne'] at htri
          linarith
        · have hFk_eq : syntheticOp n p u k =
              signedRpow (p - 1) (u k) - u (partnerEquiv n k) := by
            rw [syntheticOp_apply_odd p u hk (sub_one_lt k), partnerEquiv_apply_odd hk,
              signedRpow]
          have htri : |signedRpow (p - 1) (u k)| ≤
              |syntheticOp n p u k| + |u (partnerEquiv n k)| := by
            calc |signedRpow (p - 1) (u k)|
                = |syntheticOp n p u k + u (partnerEquiv n k)| := by rw [hFk_eq, sub_add_cancel]
              _ ≤ |syntheticOp n p u k| + |u (partnerEquiv n k)| := abs_add_le _ _
          rw [abs_signedRpow hp1.ne'] at htri
          linarith
      have hr_pow : r ^ (p - 1) ≤ ‖syntheticOp n p u‖ + r := by
        have hj1 : |u j| ^ (p - 1) ≤ ‖syntheticOp n p u‖ + r := by
          calc |u j| ^ (p - 1)
              ≤ ‖syntheticOp n p u‖ + |u (partnerEquiv n j)| := hbound_pair j
            _ ≤ ‖syntheticOp n p u‖ + r := add_le_add le_rfl (le_max_right |u j| |u j'|)
        have hj2 : |u j'| ^ (p - 1) ≤ ‖syntheticOp n p u‖ + r := by
          have hpart : partnerEquiv n j' = j := (partnerEquiv n).left_inv j
          calc |u j'| ^ (p - 1)
              ≤ ‖syntheticOp n p u‖ + |u (partnerEquiv n j')| := hbound_pair j'
            _ = ‖syntheticOp n p u‖ + |u j| := by rw [hpart]
            _ ≤ ‖syntheticOp n p u‖ + r := add_le_add le_rfl (le_max_left |u j| |u j'|)
        rcases le_total |u j| |u j'| with hij | hij
        · have hr_eq : r = |u j'| := max_eq_right hij
          rw [hr_eq] at hj2 ⊢
          exact hj2
        · have hr_eq : r = |u j| := max_eq_left hij
          rw [hr_eq] at hj1 ⊢
          exact hj1
      have hr_p2 : r ^ (p - 2) ≤ 2 + (2 : ℝ) ^ α * ‖syntheticOp n p u‖ ^ α := by
        set r₀ : ℝ := (2 : ℝ) ^ (1 / (p - 2))
        have hr₀_pos : 0 < r₀ := Real.rpow_pos_of_pos zero_lt_two _
        have hr₀_pow : r₀ ^ (p - 2) = 2 := by
          dsimp only [r₀]
          rw [← Real.rpow_mul zero_le_two, one_div_mul_cancel hp2.ne', Real.rpow_one]
        rcases le_total r r₀ with hle | hgt
        · calc r ^ (p - 2) ≤ r₀ ^ (p - 2) := Real.rpow_le_rpow hr_nonneg hle hp2.le
            _ = 2 := hr₀_pow
            _ ≤ 2 + (2 : ℝ) ^ α * ‖syntheticOp n p u‖ ^ α :=
              le_add_of_nonneg_right (by positivity)
        · have hr_pos : 0 < r := hr₀_pos.trans_le hgt
          have h2_le : 2 ≤ r ^ (p - 2) := by
            calc (2 : ℝ) = r₀ ^ (p - 2) := hr₀_pow.symm
              _ ≤ r ^ (p - 2) := Real.rpow_le_rpow hr₀_pos.le hgt hp2.le
          have hr_mul : r ^ (p - 1) = r ^ (p - 2) * r := by
            rw [show p - 1 = (p - 2) + 1 by ring, Real.rpow_add hr_pos, Real.rpow_one]
          have h2r_le : 2 * r ≤ r ^ (p - 1) := by
            rw [hr_mul]
            exact mul_le_mul_of_nonneg_right h2_le hr_nonneg
          have hr_le_norm : r ≤ ‖syntheticOp n p u‖ := by linarith
          have hrp1_le : r ^ (p - 1) ≤ 2 * ‖syntheticOp n p u‖ := by linarith
          have hrp2_eq : r ^ (p - 2) = (r ^ (p - 1)) ^ α := by
            rw [← Real.rpow_mul hr_nonneg, mul_div_cancel₀ (p - 2) hp1.ne']
          rw [hrp2_eq]
          calc (r ^ (p - 1)) ^ α
              ≤ (2 * ‖syntheticOp n p u‖) ^ α :=
                Real.rpow_le_rpow (Real.rpow_nonneg hr_nonneg _) hrp1_le hα_pos.le
            _ = (2 : ℝ) ^ α * ‖syntheticOp n p u‖ ^ α :=
                Real.mul_rpow zero_le_two (norm_nonneg _)
            _ ≤ 2 + (2 : ℝ) ^ α * ‖syntheticOp n p u‖ ^ α := by linarith
      exact (Real.rpow_le_rpow (abs_nonneg _) (le_max_left _ _) hp2.le).trans hr_p2
    set B : ℝ := 2 + (2 : ℝ) ^ α * ‖syntheticOp n p u‖ ^ α
    have hB_nonneg : 0 ≤ B := by positivity
    have hexp2 : ((2 * (p - 1)) / (p - 2)) * ((p - 2) / (2 * (p - 1))) = 1 := by
      field_simp [hp1.ne', hp2.ne']
    have hexp3 : ((2 : ℕ) : ℝ) * ((p - 2) / (2 * (p - 1))) = α := by
      dsimp only [α]
      push_cast
      field_simp [hp1.ne']
    have hdiag_sq : ‖diagPow n p u‖ ^ 2 ≤ (2 * (n : ℝ)) * B ^ ((2 * (p - 1)) / (p - 2)) := by
      rw [PiLp.norm_sq_eq_of_L2]
      calc ∑ j : Fin (2 * n), ‖diagPow n p u j‖ ^ 2
          ≤ ∑ _j : Fin (2 * n), B ^ ((2 * (p - 1)) / (p - 2)) := by
            refine Finset.sum_le_sum fun j _ ↦ ?_
            rw [Real.norm_eq_abs, diagPow_apply, ← signedRpow, abs_signedRpow hp1.ne']
            have h1 : (|u j| ^ (p - 2)) ^ ((p - 1) / (p - 2)) ≤ B ^ ((p - 1) / (p - 2)) :=
              Real.rpow_le_rpow (Real.rpow_nonneg (abs_nonneg _) _) (hcoord j)
                (div_nonneg hp1.le hp2.le)
            have h2 : (|u j| ^ (p - 2)) ^ ((p - 1) / (p - 2)) = |u j| ^ (p - 1) := by
              rw [← Real.rpow_mul (abs_nonneg _), mul_div_cancel₀ (p - 1) hp2.ne']
            rw [h2] at h1
            calc (|u j| ^ (p - 1)) ^ 2
                ≤ (B ^ ((p - 1) / (p - 2))) ^ 2 :=
                  sq_le_sq' (by linarith [Real.rpow_nonneg (abs_nonneg (u j)) (p - 1), h1]) h1
              _ = B ^ ((2 * (p - 1)) / (p - 2)) := by
                  rw [← Real.rpow_natCast (B ^ _), ← Real.rpow_mul hB_nonneg]
                  congr 1
                  push_cast
                  ring
        _ = (2 * (n : ℝ)) * B ^ ((2 * (p - 1)) / (p - 2)) := by
            simp [Finset.sum_const, nsmul_eq_mul, Nat.cast_mul]
    have hexp_nonneg : 0 ≤ (p - 2) / (2 * (p - 1)) := by positivity
    have hpow := Real.rpow_le_rpow (sq_nonneg _) hdiag_sq hexp_nonneg
    have hlhs : (‖diagPow n p u‖ ^ 2) ^ ((p - 2) / (2 * (p - 1))) = ‖diagPow n p u‖ ^ α := by
      rw [← Real.rpow_natCast ‖diagPow n p u‖ 2, ← Real.rpow_mul (norm_nonneg _), hexp3]
    have hrhs : ((2 * (n : ℝ)) * B ^ ((2 * (p - 1)) / (p - 2))) ^ ((p - 2) / (2 * (p - 1))) =
        (2 * (n : ℝ)) ^ ((p - 2) / (2 * (p - 1))) * B := by
      rw [Real.mul_rpow (by positivity) (Real.rpow_nonneg hB_nonneg _),
        ← Real.rpow_mul hB_nonneg, hexp2, Real.rpow_one]
    rwa [hlhs, hrhs] at hpow

/-- For `p > 2`, `syntheticOp n p` is `α`-symmetric generalized smooth on `Set.univ` with
`α = (p - 2) / (p - 1)`. -/
theorem isAlphaSmoothOperator_syntheticOp (n : ℕ) (p : ℝ) (hp : 2 < p) :
    ∃ L₀ ≥ 0, ∃ L₁ ≥ 0,
      IsAlphaSmoothOperator Set.univ (syntheticOp n p) L₀ L₁ ((p - 2) / (p - 1)) := by
  set α : ℝ := (p - 2) / (p - 1)
  have hp1 : 0 < p - 1 := by linarith
  have hp2 : 0 < p - 2 := by linarith
  have hα0 : 0 < α := div_pos hp2 hp1
  have hα1 : α < 1 := by rw [div_lt_one hp1]; linarith
  set C : ℝ := (p - 1) * (2 : ℝ) ^ (p - 2)
  set D : ℝ := (2 * (n : ℝ)) ^ ((p - 2) / (2 * (p - 1)))
  set K₀ : ℝ := 1 + C * D * 2
  set K₁ : ℝ := C * D * (2 : ℝ) ^ α
  set K₂ : ℝ := C
  have hC : 0 ≤ C := by positivity
  have hD : 0 ≤ D := by positivity
  have hK₀ : 0 ≤ K₀ := by positivity
  have hK₁ : 0 ≤ K₁ := by positivity
  have hK₂ : 0 ≤ K₂ := hC
  refine ⟨K₀, hK₀, K₁, hK₁, (continuous_syntheticOp n p hp).continuousOn, ?_⟩
  refine prop3_1_i_converse_inflated (K₀ := K₀) (K₁ := K₁) (K₂ := K₂) (α := α)
    convex_univ (continuous_syntheticOp n p hp).continuousOn
    hK₁ hα0 hα1 fun y _ y' _ ↦ ?_
  have hdiag := norm_diagPow_sub_le n hp y y'
  have hskew : ‖skewLinear n y - skewLinear n y'‖ = ‖y - y'‖ := by
    have hlin : skewLinear n y - skewLinear n y' = skewLinear n (y - y') := by
      ext j
      rw [PiLp.sub_apply]
      by_cases hj : j.val % 2 = 0
      · simp_rw [skewLinear_apply_even _ hj (even_add_one_lt hj), PiLp.sub_apply]
      · simp_rw [skewLinear_apply_odd _ hj (sub_one_lt j), PiLp.sub_apply]
        ring
    rw [hlin, norm_skewLinear]
  have hop_sub : syntheticOp n p y - syntheticOp n p y' =
      (diagPow n p y - diagPow n p y') + (skewLinear n y - skewLinear n y') := by
    rw [syntheticOp_eq_diagPow_add_skewLinear, syntheticOp_eq_diagPow_add_skewLinear]
    abel
  have hdiag_norm : ‖diagPow n p y'‖ ^ α ≤ D * (2 + (2 : ℝ) ^ α * ‖syntheticOp n p y'‖ ^ α) :=
    norm_diagPow_le_syntheticOp hp y'
  have hexp : α / (1 - α) = p - 2 := by
    dsimp only [α]
    field_simp [hp1.ne']
    ring
  rw [hexp]
  calc ‖syntheticOp n p y - syntheticOp n p y'‖
      ≤ ‖diagPow n p y - diagPow n p y'‖ + ‖skewLinear n y - skewLinear n y'‖ := by
        rw [hop_sub]; exact norm_add_le _ _
    _ ≤ C * (‖diagPow n p y'‖ ^ α + ‖y - y'‖ ^ (p - 2)) * ‖y - y'‖ + ‖y - y'‖ := by
        rw [hskew]
        exact add_le_add hdiag le_rfl
    _ ≤ C * (D * (2 + (2 : ℝ) ^ α * ‖syntheticOp n p y'‖ ^ α) + ‖y - y'‖ ^ (p - 2)) *
          ‖y - y'‖ + ‖y - y'‖ := by
        gcongr
    _ = ‖y - y'‖ * (K₀ + K₁ * ‖syntheticOp n p y'‖ ^ α + K₂ * ‖y - y'‖ ^ (p - 2)) := by
        dsimp only [K₀, K₁, K₂]
        ring

/-- For `n ≥ 1` and `p > 2`, `syntheticOp n p` is not globally Lipschitz continuous on
`EuclideanSpace ℝ (Fin (2 * n))`. -/
theorem not_lipschitz_syntheticOp (n : ℕ) (p : ℝ) (hn : n ≥ 1) (hp : 2 < p) (L : ℝ) :
    ¬ ∀ u v : EuclideanSpace ℝ (Fin (2 * n)),
      ‖syntheticOp n p u - syntheticOp n p v‖ ≤ L * ‖u - v‖ := by
  intro hL
  have hp2 : 0 < p - 2 := by linarith
  obtain ⟨N, hN⟩ := exists_nat_gt (1 / (p - 2))
  set M : ℝ := max L 1 + 1
  have hM_gt_one : 1 < M := by dsimp only [M]; linarith [le_max_right L 1]
  have hM_gt_L : L < M := by dsimp only [M]; linarith [le_max_left L 1]
  set t : ℝ := M ^ (N : ℝ)
  have ht_pos : 0 < t := Real.rpow_pos_of_pos (by linarith) _
  let j₀ : Fin (2 * n) := ⟨0, by omega⟩
  let e₀ : EuclideanSpace ℝ (Fin (2 * n)) := PiLp.single 2 j₀ (1 : ℝ)
  have he₀_norm : ‖e₀‖ = 1 := by
    rw [PiLp.norm_eq_of_L2]
    have hsum : ∑ j : Fin (2 * n), ‖e₀ j‖ ^ 2 = 1 := by
      rw [Finset.sum_eq_single j₀]
      · simp [e₀]
      · intro j _ hj
        simp [e₀, hj]
      · intro hmem
        exact absurd (Finset.mem_univ j₀) hmem
    rw [hsum, Real.sqrt_one]
  have hbound := hL (t • e₀) 0
  rw [syntheticOp_zero, sub_zero, sub_zero, norm_smul, Real.norm_of_nonneg ht_pos.le,
    he₀_norm, mul_one] at hbound
  have hcoord0 : t ^ (p - 1) ≤ ‖syntheticOp n p (t • e₀)‖ := by
    have hle : |syntheticOp n p (t • e₀) j₀| ≤ ‖syntheticOp n p (t • e₀)‖ := by
      simpa only [PiLp.zero_apply, Real.norm_eq_abs, dist_zero_right] using
        PiLp.dist_apply_le (syntheticOp n p (t • e₀)) 0 j₀
    have hj0_even : j₀.val % 2 = 0 := rfl
    have hj1 : (⟨j₀.val + 1, even_add_one_lt hj0_even⟩ : Fin (2 * n)) ≠ j₀ := by
      intro heq
      have hval : j₀.val + 1 = j₀.val := congrArg Fin.val heq
      omega
    have heq : syntheticOp n p (t • e₀) j₀ = t ^ (p - 1) := by
      rw [syntheticOp_apply_even p (t • e₀) hj0_even (even_add_one_lt hj0_even)]
      simp only [e₀, PiLp.smul_apply, smul_eq_mul, PiLp.single_apply, ↓reduceIte, hj1,
        mul_one, mul_zero, add_zero, Real.sign_of_pos ht_pos, abs_of_pos ht_pos, one_mul]
    rwa [heq, abs_of_nonneg (Real.rpow_nonneg ht_pos.le _)] at hle
  have htp1 : t ^ (p - 1) = t ^ (p - 2) * t := by
    rw [show p - 1 = (p - 2) + 1 by ring, Real.rpow_add ht_pos, Real.rpow_one]
  have htp2_ge : M ≤ t ^ (p - 2) := by
    dsimp only [t]
    rw [← Real.rpow_mul (by linarith)]
    have hexp : (1 : ℝ) ≤ (N : ℝ) * (p - 2) := by
      rw [div_lt_iff₀ hp2] at hN
      linarith
    calc M = M ^ (1 : ℝ) := (Real.rpow_one M).symm
      _ ≤ M ^ ((N : ℝ) * (p - 2)) := Real.rpow_le_rpow_of_exponent_le hM_gt_one.le hexp
  have hlt : L * t < t ^ (p - 1) := by
    rw [htp1]
    exact mul_lt_mul_of_pos_right (hM_gt_L.trans_le htp2_ge) ht_pos
  linarith

/-- Two-component finite-sum decomposition of `syntheticOp n p`: component `0` is `2 • diagPow n p`
and component `1` is `2 • skewLinear n`. -/
noncomputable def syntheticFiniteSum (n : ℕ) (p : ℝ) :
    Fin 2 → EuclideanSpace ℝ (Fin (2 * n)) → EuclideanSpace ℝ (Fin (2 * n)) :=
  Fin.cases ((2 : ℝ) • diagPow n p) (fun _ ↦ (2 : ℝ) • skewLinear n)

/-- Component `0` of `syntheticFiniteSum n p` is `2 • diagPow n p`. -/
@[simp]
theorem syntheticFiniteSum_zero (n : ℕ) (p : ℝ) :
    syntheticFiniteSum n p 0 = (2 : ℝ) • diagPow n p :=
  rfl

/-- Component `1` of `syntheticFiniteSum n p` is `2 • skewLinear n`. -/
@[simp]
theorem syntheticFiniteSum_one (n : ℕ) (p : ℝ) :
    syntheticFiniteSum n p 1 = (2 : ℝ) • skewLinear n :=
  rfl

/-- Averaging the two components of `syntheticFiniteSum n p` recovers `syntheticOp n p`. -/
theorem finiteSumOperator_syntheticFiniteSum (n : ℕ) (p : ℝ) :
    finiteSumOperator (syntheticFiniteSum n p) = syntheticOp n p := by
  ext u j
  rw [finiteSumOperator_def, Fin.sum_univ_two, syntheticFiniteSum_zero, syntheticFiniteSum_one]
  simp only [Nat.cast_ofNat, one_div, Pi.smul_apply, PiLp.smul_apply, PiLp.add_apply, smul_eq_mul,
    syntheticOp_eq_diagPow_add_skewLinear]
  ring

/-- For `p > 2`, the 2-component finite-sum operator `syntheticFiniteSum n p` satisfies
componentwise `α`-symmetric generalized smoothness on `Set.univ` with `α = (p - 2) / (p - 1)`. -/
theorem isFiniteSumAlphaSmooth_syntheticFiniteSum (n : ℕ) (p : ℝ) (hp : 2 < p) :
    ∃ L₀ L₁ : Fin 2 → ℝ,
      (∀ i, 0 ≤ L₀ i) ∧ (∀ i, 0 ≤ L₁ i) ∧
        IsFiniteSumAlphaSmooth Set.univ (syntheticFiniteSum n p) L₀ L₁ ((p - 2) / (p - 1)) := by
  set α : ℝ := (p - 2) / (p - 1)
  have hp1 : 0 < p - 1 := by linarith
  have hp2 : 0 < p - 2 := by linarith
  have hα0 : 0 < α := div_pos hp2 hp1
  have hα1 : α < 1 := by rw [div_lt_one hp1]; linarith
  set C : ℝ := (p - 1) * (2 : ℝ) ^ (p - 2)
  have hC : 0 ≤ C := by positivity
  let L₀ : Fin 2 → ℝ := fun i ↦ if i = 0 then 0 else 2
  let L₁ : Fin 2 → ℝ := fun i ↦ if i = 0 then 2 * C else 0
  refine ⟨L₀, L₁, fun i ↦ ?_, fun i ↦ ?_, fun i ↦ ?_⟩
  · fin_cases i <;> simp [L₀]
  · fin_cases i <;> simp [L₁, hC]
  · fin_cases i
    · have hcont0 : Continuous ((2 : ℝ) • diagPow n p) :=
        continuous_const.smul (continuous_diagPow n p hp)
      refine ⟨hcont0.continuousOn, ?_⟩
      refine prop3_1_i_converse_inflated (K₀ := 0) (K₁ := 2 * C) (K₂ := 2 * C) (α := α)
        convex_univ hcont0.continuousOn (by positivity) hα0 hα1 fun y _ y' _ ↦ ?_
      have hdiag := norm_diagPow_sub_le n hp y y'
      have hnorm_le : ‖diagPow n p y'‖ ≤ ‖(2 : ℝ) • diagPow n p y'‖ := by
        rw [norm_smul, Real.norm_of_nonneg zero_le_two]
        linarith [norm_nonneg (diagPow n p y')]
      have hpow_le : ‖diagPow n p y'‖ ^ α ≤ ‖(2 : ℝ) • diagPow n p y'‖ ^ α :=
        Real.rpow_le_rpow (norm_nonneg _) hnorm_le hα0.le
      have hexp : α / (1 - α) = p - 2 := by
        dsimp only [α]
        field_simp [hp1.ne']
        ring
      simp only [Pi.smul_apply, hexp]
      calc ‖(2 : ℝ) • diagPow n p y - (2 : ℝ) • diagPow n p y'‖
          = 2 * ‖diagPow n p y - diagPow n p y'‖ := by
            rw [← smul_sub, norm_smul, Real.norm_of_nonneg zero_le_two]
        _ ≤ 2 * (C * (‖diagPow n p y'‖ ^ α + ‖y - y'‖ ^ (p - 2)) * ‖y - y'‖) :=
            mul_le_mul_of_nonneg_left hdiag zero_le_two
        _ ≤ 2 * (C * (‖(2 : ℝ) • diagPow n p y'‖ ^ α + ‖y - y'‖ ^ (p - 2)) * ‖y - y'‖) := by
            gcongr
        _ = ‖y - y'‖ * (0 + 2 * C * ‖(2 : ℝ) • diagPow n p y'‖ ^ α +
              (2 * C) * ‖y - y'‖ ^ (p - 2)) := by ring
    · have hcont1 : Continuous ((2 : ℝ) • skewLinear n) :=
        continuous_const.smul (continuous_skewLinear n)
      refine ⟨hcont1.continuousOn, ?_⟩
      refine prop3_1_i_converse_inflated (K₀ := 2) (K₁ := 0) (K₂ := 0) (α := α)
        convex_univ hcont1.continuousOn le_rfl hα0 hα1 fun y _ y' _ ↦ ?_
      have hlin : skewLinear n y - skewLinear n y' = skewLinear n (y - y') := by
        ext j
        rw [PiLp.sub_apply]
        by_cases hj : j.val % 2 = 0
        · simp_rw [skewLinear_apply_even _ hj (even_add_one_lt hj), PiLp.sub_apply]
        · simp_rw [skewLinear_apply_odd _ hj (sub_one_lt j), PiLp.sub_apply]
          ring
      have h1 : ‖((2 : ℝ) • skewLinear n) y - ((2 : ℝ) • skewLinear n) y'‖ = 2 * ‖y - y'‖ := by
        simp only [Pi.smul_apply]
        rw [← smul_sub, norm_smul, Real.norm_of_nonneg zero_le_two, hlin, norm_skewLinear]
      have h2 : 2 * ‖y - y'‖ =
          ‖y - y'‖ * (2 + 0 * ‖((2 : ℝ) • skewLinear n) y'‖ ^ α +
            0 * ‖y - y'‖ ^ (α / (1 - α))) := by
        ring
      exact (h1.trans h2).le

end SyntheticExample

section ProductSampleSpace

/-- Canonical infinite product sample space `Π _k : ℕ, Fin N × Bool` carrying the independent
component index sequence `ξ_k` and snapshot refresh indicator sequence `ζ_k`. -/
@[reducible]
def CanonicalOmega (N : ℕ) : Type :=
  Π _k : ℕ, Fin N × Bool

/-- One-step product probability measure on `Fin N × Bool` pairing the uniform distribution on
`Fin N` with the Bernoulli distribution on `Bool` of parameter `P₁ ∈ [0, 1]`. -/
noncomputable def canonicalStepMeasure (N : ℕ) (P₁ : ℝ)
    (hP₀ : 0 ≤ P₁) (hP₁ : P₁ ≤ 1) : Measure (Fin N × Bool) :=
  (Measure.uniformOfFinset (Finset.univ : Finset (Fin N))).prod
    (ProbabilityTheory.bernoulliMeasure true false ⟨P₁, ⟨hP₀, hP₁⟩⟩)

/-- The one-step measure `canonicalStepMeasure N P₁ hP₀ hP₁` is a probability measure. -/
instance isProbabilityMeasure_canonicalStepMeasure (N : ℕ) [NeZero N] (P₁ : ℝ)
    (hP₀ : 0 ≤ P₁) (hP₁ : P₁ ≤ 1) :
    IsProbabilityMeasure (canonicalStepMeasure N P₁ hP₀ hP₁) := by
  have hunif : IsProbabilityMeasure (Measure.uniformOfFinset (Finset.univ : Finset (Fin N))) := by
    refine ⟨?_⟩
    rw [Measure.uniformOfFinset_apply]
    have hN : (N : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
    simp [ENNReal.div_self hN (ENNReal.natCast_ne_top N)]
  rw [canonicalStepMeasure]
  exact @Measure.prod.instIsProbabilityMeasure _ _ _ _ _ _ hunif inferInstance

/-- Infinite product probability measure `Measure.infinitePi` on `CanonicalOmega N` generated by
i.i.d. copies of `canonicalStepMeasure N P₁ hP₀ hP₁`. -/
noncomputable def canonicalProb (N : ℕ) (P₁ : ℝ)
    (hP₀ : 0 ≤ P₁) (hP₁ : P₁ ≤ 1) : Measure (CanonicalOmega N) :=
  Measure.infinitePi (fun _ : ℕ ↦ canonicalStepMeasure N P₁ hP₀ hP₁)

/-- `canonicalProb N P₁ hP₀ hP₁` is a probability measure on `CanonicalOmega N`. -/
instance isProbabilityMeasure_canonicalProb (N : ℕ) [NeZero N] (P₁ : ℝ)
    (hP₀ : 0 ≤ P₁) (hP₁ : P₁ ≤ 1) :
    IsProbabilityMeasure (canonicalProb N P₁ hP₀ hP₁) := by
  rw [canonicalProb]
  infer_instance

/-- Component index coordinate `ξ_k(ω) = (ω k).1 : Fin N` at step `k : ℕ`. -/
def canonicalXi (N : ℕ) (k : ℕ) (ω : CanonicalOmega N) : Fin N :=
  (ω k).1

/-- Snapshot refresh indicator coordinate `ζ_k(ω) = (ω k).2 : Bool` at step `k : ℕ`. -/
def canonicalZeta (N : ℕ) (k : ℕ) (ω : CanonicalOmega N) : Bool :=
  (ω k).2

/-- Measurability of the step-`k` component index coordinate `canonicalXi N k`. -/
@[fun_prop]
theorem measurable_canonicalXi (N k : ℕ) : Measurable (canonicalXi N k) :=
  measurable_fst.comp (measurable_pi_apply k)

/-- Measurability of the step-`k` snapshot refresh coordinate `canonicalZeta N k`. -/
@[fun_prop]
theorem measurable_canonicalZeta (N k : ℕ) : Measurable (canonicalZeta N k) :=
  measurable_snd.comp (measurable_pi_apply k)

/-- Mutual independence of the coordinate process `k ↦ ω k` under `canonicalProb N P₁ hP₀ hP₁`. -/
theorem iIndepFun_canonicalCoord (N : ℕ) [NeZero N] (P₁ : ℝ)
    (hP₀ : 0 ≤ P₁) (hP₁ : P₁ ≤ 1) :
    ProbabilityTheory.iIndepFun (fun k (ω : CanonicalOmega N) ↦ ω k)
      (canonicalProb N P₁ hP₀ hP₁) :=
  ProbabilityTheory.iIndepFun_infinitePi (fun _ ↦ measurable_id)

/-- Marginal distribution of `canonicalXi N k`: each index `i : Fin N` has probability `N⁻¹`. -/
theorem prob_canonicalXi_eq (N : ℕ) (P₁ : ℝ) (hP₀ : 0 ≤ P₁) (hP₁ : P₁ ≤ 1) :
    ∀ k (i : Fin N),
      canonicalProb N P₁ hP₀ hP₁ {ω | canonicalXi N k ω = i} = (N : ℝ≥0∞)⁻¹ := by
  intro k i
  have : NeZero N := ⟨by have := i.isLt; omega⟩
  have hev : {ω : CanonicalOmega N | canonicalXi N k ω = i} =
      (fun ω : CanonicalOmega N ↦ ω k) ⁻¹' ({i} ×ˢ Set.univ) := by
    ext ω
    simp [canonicalXi]
  have hmeas : MeasurableSet (({i} : Set (Fin N)) ×ˢ (Set.univ : Set Bool)) :=
    (measurableSet_singleton i).prod MeasurableSet.univ
  rw [hev, ← Measure.map_apply (measurable_pi_apply k) hmeas, canonicalProb,
    Measure.infinitePi_map_eval (fun _ : ℕ ↦ canonicalStepMeasure N P₁ hP₀ hP₁) k,
    canonicalStepMeasure, Measure.prod_prod, measure_univ, mul_one,
    Measure.uniformOfFinset_apply_singleton_of_mem (Finset.mem_univ i), Finset.card_univ,
    Fintype.card_fin]

/-- Marginal distribution of `canonicalZeta N k`: `canonicalZeta N k ω = true` has probability
`ENNReal.ofReal P₁`. -/
theorem prob_canonicalZeta_eq (N : ℕ) [NeZero N] (P₁ : ℝ) (hP₀ : 0 ≤ P₁) (hP₁ : P₁ ≤ 1) :
    ∀ k,
      canonicalProb N P₁ hP₀ hP₁ {ω | canonicalZeta N k ω = true} = ENNReal.ofReal P₁ := by
  intro k
  have hev : {ω : CanonicalOmega N | canonicalZeta N k ω = true} =
      (fun ω : CanonicalOmega N ↦ ω k) ⁻¹' (Set.univ ×ˢ {true}) := by
    ext ω
    simp [canonicalZeta]
  have hmeas : MeasurableSet ((Set.univ : Set (Fin N)) ×ˢ ({true} : Set Bool)) :=
    MeasurableSet.univ.prod (measurableSet_singleton true)
  have hunif_univ :
      Measure.uniformOfFinset (Finset.univ : Finset (Fin N)) Set.univ = 1 := by
    rw [Measure.uniformOfFinset_apply]
    have hN : (N : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
    simp [ENNReal.div_self hN (ENNReal.natCast_ne_top N)]
  rw [hev, ← Measure.map_apply (measurable_pi_apply k) hmeas, canonicalProb,
    Measure.infinitePi_map_eval (fun _ : ℕ ↦ canonicalStepMeasure N P₁ hP₀ hP₁) k,
    canonicalStepMeasure, Measure.prod_prod, hunif_univ, one_mul,
    ProbabilityTheory.bernoulliMeasure_apply_of_mem_of_notMem _ (measurableSet_singleton true)
      (Set.mem_singleton true) (by simp)]
  exact (ENNReal.ofReal_eq_coe_nnreal hP₀).symm

/-- Step-`k` component index `canonicalXi N k` is independent of the past filtration
`aegvrFiltration (canonicalXi N) (canonicalZeta N) ... k` under `canonicalProb N P₁`. -/
theorem indep_canonicalXi_aegvrFiltration (N : ℕ) [NeZero N] (P₁ : ℝ)
    (hP₀ : 0 ≤ P₁) (hP₁ : P₁ ≤ 1) (k : ℕ) :
    Indep (MeasurableSpace.comap (canonicalXi N k) inferInstance)
      (aegvrFiltration (canonicalXi N) (canonicalZeta N)
        (measurable_canonicalXi N) (measurable_canonicalZeta N) k)
      (canonicalProb N P₁ hP₀ hP₁) := by
  let m : ℕ → MeasurableSpace (CanonicalOmega N) := fun r ↦
    MeasurableSpace.comap (fun ω : CanonicalOmega N ↦ ω r)
      (inferInstance : MeasurableSpace (Fin N × Bool))
  have hm_le : ∀ r, m r ≤ (inferInstance : MeasurableSpace (CanonicalOmega N)) :=
    fun r ↦ (measurable_pi_apply r).comap_le
  have hm_ind : iIndep m (canonicalProb N P₁ hP₀ hP₁) :=
    (iIndepFun_canonicalCoord N P₁ hP₀ hP₁).iIndep
  have hST : Disjoint ({k} : Set ℕ) {r : ℕ | r < k} := by
    rw [Set.disjoint_singleton_left]
    exact lt_irrefl k
  have hsup := indep_iSup_of_disjoint hm_le hm_ind hST
  have hleft :
      MeasurableSpace.comap (canonicalXi N k) inferInstance ≤ ⨆ r ∈ ({k} : Set ℕ), m r := by
    have h1 : MeasurableSpace.comap (canonicalXi N k) inferInstance ≤ m k := by
      change MeasurableSpace.comap (Prod.fst ∘ fun ω : CanonicalOmega N ↦ ω k) inferInstance ≤
        MeasurableSpace.comap (fun ω : CanonicalOmega N ↦ ω k)
          (inferInstance : MeasurableSpace (Fin N × Bool))
      rw [← MeasurableSpace.comap_comp]
      exact MeasurableSpace.comap_mono measurable_fst.comap_le
    exact h1.trans (le_biSup m (Set.mem_singleton k))
  have hright : aegvrFiltration (canonicalXi N) (canonicalZeta N)
      (measurable_canonicalXi N) (measurable_canonicalZeta N) k ≤ ⨆ r ∈ {r : ℕ | r < k}, m r := by
    refine iSup_le fun ⟨r, hr⟩ ↦ sup_le ?_ ?_
    · have h1 : MeasurableSpace.comap (canonicalXi N r) inferInstance ≤ m r := by
        change MeasurableSpace.comap (Prod.fst ∘ fun ω : CanonicalOmega N ↦ ω r) inferInstance ≤
          MeasurableSpace.comap (fun ω : CanonicalOmega N ↦ ω r)
            (inferInstance : MeasurableSpace (Fin N × Bool))
        rw [← MeasurableSpace.comap_comp]
        exact MeasurableSpace.comap_mono measurable_fst.comap_le
      exact h1.trans (le_biSup m hr)
    · have h1 : MeasurableSpace.comap (canonicalZeta N r) inferInstance ≤ m r := by
        change MeasurableSpace.comap (Prod.snd ∘ fun ω : CanonicalOmega N ↦ ω r) inferInstance ≤
          MeasurableSpace.comap (fun ω : CanonicalOmega N ↦ ω r)
            (inferInstance : MeasurableSpace (Fin N × Bool))
        rw [← MeasurableSpace.comap_comp]
        exact MeasurableSpace.comap_mono measurable_snd.comap_le
      exact h1.trans (le_biSup m hr)
  exact indep_of_indep_of_le hsup hleft hright

private lemma canonicalProb_zeta_inter_xi (N : ℕ) [NeZero N] (P₁ : ℝ)
    (hP₀ : 0 ≤ P₁) (hP₁ : P₁ ≤ 1) (k : ℕ) {U : Set Bool} {V : Set (Fin N)}
    (hU : MeasurableSet U) (hV : MeasurableSet V) :
    canonicalProb N P₁ hP₀ hP₁ (canonicalZeta N k ⁻¹' U ∩ canonicalXi N k ⁻¹' V) =
      canonicalProb N P₁ hP₀ hP₁ (canonicalZeta N k ⁻¹' U) *
        canonicalProb N P₁ hP₀ hP₁ (canonicalXi N k ⁻¹' V) := by
  let P := canonicalProb N P₁ hP₀ hP₁
  have hmap : P.map (fun ω : CanonicalOmega N ↦ ω k) = canonicalStepMeasure N P₁ hP₀ hP₁ :=
    Measure.infinitePi_map_eval (fun _ : ℕ ↦ canonicalStepMeasure N P₁ hP₀ hP₁) k
  have hhunif : Measure.uniformOfFinset (Finset.univ : Finset (Fin N)) Set.univ = 1 := by
    rw [Measure.uniformOfFinset_apply]
    have hN : (N : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
    simp [ENNReal.div_self hN (ENNReal.natCast_ne_top N)]
  have hbern : ProbabilityTheory.bernoulliMeasure true false ⟨P₁, ⟨hP₀, hP₁⟩⟩ Set.univ = 1 :=
    measure_univ
  have hs_eq : P (canonicalZeta N k ⁻¹' U) =
      ProbabilityTheory.bernoulliMeasure true false ⟨P₁, ⟨hP₀, hP₁⟩⟩ U := by
    have hev : canonicalZeta N k ⁻¹' U = (fun ω : CanonicalOmega N ↦ ω k) ⁻¹' (Set.univ ×ˢ U) := by
      ext ω; simp [canonicalZeta]
    rw [hev, ← Measure.map_apply (measurable_pi_apply k) (MeasurableSet.univ.prod hU), hmap,
      canonicalStepMeasure, Measure.prod_prod, hhunif, one_mul]
  have hB_eq : P (canonicalXi N k ⁻¹' V) =
      Measure.uniformOfFinset (Finset.univ : Finset (Fin N)) V := by
    have hev : canonicalXi N k ⁻¹' V = (fun ω : CanonicalOmega N ↦ ω k) ⁻¹' (V ×ˢ Set.univ) := by
      ext ω; simp [canonicalXi]
    rw [hev, ← Measure.map_apply (measurable_pi_apply k) (hV.prod MeasurableSet.univ), hmap,
      canonicalStepMeasure, Measure.prod_prod, hbern, mul_one]
  have hev : canonicalZeta N k ⁻¹' U ∩ canonicalXi N k ⁻¹' V =
      (fun ω : CanonicalOmega N ↦ ω k) ⁻¹' (V ×ˢ U) := by
    ext ω; simp [canonicalZeta, canonicalXi, and_comm]
  change P (canonicalZeta N k ⁻¹' U ∩ canonicalXi N k ⁻¹' V) =
    P (canonicalZeta N k ⁻¹' U) * P (canonicalXi N k ⁻¹' V)
  rw [hev, ← Measure.map_apply (measurable_pi_apply k) (hV.prod hU), hmap,
    canonicalStepMeasure, Measure.prod_prod, hs_eq, hB_eq, mul_comm]

/-- Step-`k` Bernoulli refresh indicator `canonicalZeta N k` is independent of the enlarged
$\sigma$-algebra `aegvrSigmaG (canonicalXi N) (canonicalZeta N) ... k` under
`canonicalProb N P₁`. -/
theorem indep_canonicalZeta_aegvrSigmaG (N : ℕ) [NeZero N] (P₁ : ℝ)
    (hP₀ : 0 ≤ P₁) (hP₁ : P₁ ≤ 1) (k : ℕ) :
    Indep (MeasurableSpace.comap (canonicalZeta N k) inferInstance)
      (aegvrSigmaG (canonicalXi N) (canonicalZeta N)
        (measurable_canonicalXi N) (measurable_canonicalZeta N) k)
      (canonicalProb N P₁ hP₀ hP₁) := by
  let P := canonicalProb N P₁ hP₀ hP₁
  let m₁ : MeasurableSpace (CanonicalOmega N) :=
    MeasurableSpace.comap (canonicalZeta N k) inferInstance
  let mF : MeasurableSpace (CanonicalOmega N) :=
    aegvrFiltration (canonicalXi N) (canonicalZeta N)
      (measurable_canonicalXi N) (measurable_canonicalZeta N) k
  let mX : MeasurableSpace (CanonicalOmega N) :=
    MeasurableSpace.comap (canonicalXi N k) inferInstance
  let m : ℕ → MeasurableSpace (CanonicalOmega N) := fun r ↦
    MeasurableSpace.comap (fun ω : CanonicalOmega N ↦ ω r)
      (inferInstance : MeasurableSpace (Fin N × Bool))
  have hm_le : ∀ r, m r ≤ (MeasurableSpace.pi : MeasurableSpace (CanonicalOmega N)) :=
    fun r ↦ (measurable_pi_apply r).comap_le
  have hST : Disjoint ({k} : Set ℕ) {r : ℕ | r < k} := by
    rw [Set.disjoint_singleton_left]
    exact lt_irrefl k
  have hsup : Indep (m k) mF P := by
    have h0 := indep_iSup_of_disjoint hm_le (iIndepFun_canonicalCoord N P₁ hP₀ hP₁).iIndep hST
    have h1 : m k ≤ ⨆ r ∈ ({k} : Set ℕ), m r := le_biSup m (Set.mem_singleton k)
    have h2 : mF ≤ ⨆ r ∈ {r : ℕ | r < k}, m r := by
      refine iSup_le fun ⟨r, hr⟩ ↦ sup_le ?_ ?_
      · change MeasurableSpace.comap (Prod.fst ∘ fun ω : CanonicalOmega N ↦ ω r) inferInstance ≤ _
        rw [← MeasurableSpace.comap_comp]
        exact (MeasurableSpace.comap_mono measurable_fst.comap_le).trans (le_biSup m hr)
      · change MeasurableSpace.comap (Prod.snd ∘ fun ω : CanonicalOmega N ↦ ω r) inferInstance ≤ _
        rw [← MeasurableSpace.comap_comp]
        exact (MeasurableSpace.comap_mono measurable_snd.comap_le).trans (le_biSup m hr)
    exact indep_of_indep_of_le h0 h1 h2
  let p₁ : Set (Set (CanonicalOmega N)) := {s | MeasurableSet[m₁] s}
  let p₂ : Set (Set (CanonicalOmega N)) :=
    {t | ∃ A B, MeasurableSet[mF] A ∧ MeasurableSet[mX] B ∧ t = A ∩ B}
  have hp₁ : IsPiSystem p₁ := fun _ hs _ ht _ ↦ @MeasurableSet.inter _ m₁ _ _ hs ht
  have hp₂ : IsPiSystem p₂ := by
    rintro _ ⟨A₁, B₁, hA₁, hB₁, rfl⟩ _ ⟨A₂, B₂, hA₂, hB₂, rfl⟩ _
    refine ⟨A₁ ∩ A₂, B₁ ∩ B₂, @MeasurableSet.inter _ mF _ _ hA₁ hA₂,
      @MeasurableSet.inter _ mX _ _ hB₁ hB₂, ?_⟩
    ext ω; simp only [Set.mem_inter_iff]; tauto
  have hm₁_gen : m₁ = MeasurableSpace.generateFrom p₁ :=
    (@MeasurableSpace.generateFrom_measurableSet _ m₁).symm
  have hm₂_gen : aegvrSigmaG (canonicalXi N) (canonicalZeta N)
      (measurable_canonicalXi N) (measurable_canonicalZeta N) k =
      MeasurableSpace.generateFrom p₂ := by
    refine le_antisymm (sup_le ?_ ?_) (MeasurableSpace.generateFrom_le ?_)
    · intro A hA
      exact MeasurableSpace.measurableSet_generateFrom
        ⟨A, Set.univ, hA, @MeasurableSet.univ _ mX, (Set.inter_univ A).symm⟩
    · intro B hB
      exact MeasurableSpace.measurableSet_generateFrom
        ⟨Set.univ, B, @MeasurableSet.univ _ mF, hB, (Set.univ_inter B).symm⟩
    · rintro _ ⟨A, B, hA, hB, rfl⟩
      exact @MeasurableSet.inter _ (mF ⊔ mX) _ _
        ((le_sup_left : mF ≤ mF ⊔ mX) _ hA) ((le_sup_right : mX ≤ mF ⊔ mX) _ hB)
  have h1_le : m₁ ≤ (MeasurableSpace.pi : MeasurableSpace (CanonicalOmega N)) :=
    (measurable_canonicalZeta N k).comap_le
  have h2_le : aegvrSigmaG (canonicalXi N) (canonicalZeta N)
      (measurable_canonicalXi N) (measurable_canonicalZeta N) k ≤
      (MeasurableSpace.pi : MeasurableSpace (CanonicalOmega N)) :=
    aegvrSigmaG_le (canonicalXi N) (canonicalZeta N)
      (measurable_canonicalXi N) (measurable_canonicalZeta N) k
  refine IndepSets.indep h1_le h2_le hp₁ hp₂ hm₁_gen hm₂_gen ((IndepSets_iff _ _ _).mpr ?_)
  intro s t hs ht
  rcases ht with ⟨A, B, hA, hB, rfl⟩
  have hs' : MeasurableSet[m₁] s := hs
  rcases hs' with ⟨U, hU, rfl⟩
  rcases hB with ⟨V, hV, rfl⟩
  have hs_mk : MeasurableSet[m k] (canonicalZeta N k ⁻¹' U) := by
    have hev : canonicalZeta N k ⁻¹' U = (fun ω : CanonicalOmega N ↦ ω k) ⁻¹' (Set.univ ×ˢ U) := by
      ext ω; simp [canonicalZeta]
    rw [hev]
    exact ⟨Set.univ ×ˢ U, MeasurableSet.univ.prod hU, rfl⟩
  have hB_mk : MeasurableSet[m k] (canonicalXi N k ⁻¹' V) := by
    have hev : canonicalXi N k ⁻¹' V = (fun ω : CanonicalOmega N ↦ ω k) ⁻¹' (V ×ˢ Set.univ) := by
      ext ω; simp [canonicalXi]
    rw [hev]
    exact ⟨V ×ˢ Set.univ, hV.prod MeasurableSet.univ, rfl⟩
  have hsB_mk : MeasurableSet[m k] (canonicalZeta N k ⁻¹' U ∩ canonicalXi N k ⁻¹' V) :=
    @MeasurableSet.inter _ (m k) _ _ hs_mk hB_mk
  have heq_inter1 : canonicalZeta N k ⁻¹' U ∩ (A ∩ canonicalXi N k ⁻¹' V) =
      (canonicalZeta N k ⁻¹' U ∩ canonicalXi N k ⁻¹' V) ∩ A := by
    ext ω; simp only [Set.mem_inter_iff]; tauto
  have heq_inter2 : A ∩ canonicalXi N k ⁻¹' V = canonicalXi N k ⁻¹' V ∩ A := Set.inter_comm _ _
  have hind1 : P ((canonicalZeta N k ⁻¹' U ∩ canonicalXi N k ⁻¹' V) ∩ A) =
      P (canonicalZeta N k ⁻¹' U ∩ canonicalXi N k ⁻¹' V) * P A :=
    (Indep_iff _ _ _).mp hsup _ _ hsB_mk hA
  have hind2 : P (canonicalXi N k ⁻¹' V ∩ A) = P (canonicalXi N k ⁻¹' V) * P A :=
    (Indep_iff _ _ _).mp hsup _ _ hB_mk hA
  have hsB_eq : P (canonicalZeta N k ⁻¹' U ∩ canonicalXi N k ⁻¹' V) =
      P (canonicalZeta N k ⁻¹' U) * P (canonicalXi N k ⁻¹' V) :=
    canonicalProb_zeta_inter_xi N P₁ hP₀ hP₁ k hU hV
  rw [heq_inter1, hind1, hsB_eq, heq_inter2, hind2, mul_assoc]

end ProductSampleSpace

section NonVacuityInstantiation

/-- Joint non-vacuity of PF-AEG convergence (`th61_iii_convergence`) and sublinear rate
(`th33_ii_sublinear`) on the unconstrained non-Lipschitz synthetic operator `syntheticOp n p` for
every `n ≥ 1`, `p > 2`, starting point `z₀`, and initial stepsize `lam₀ > 0`. -/
theorem syntheticOp_pfaeg_convergence_and_sublinear_rate (n : ℕ) (hn : n ≥ 1) (p : ℝ) (hp : 2 < p)
    (z₀ : EuclideanSpace ℝ (Fin (2 * n))) {lam₀ : ℝ} (hlam₀ : 0 < lam₀) :
    (∃ t_bar ∈ viSolSet Set.univ (syntheticOp n p),
      Tendsto (pfaegZ Set.univ Set.univ_nonempty isClosed_univ convex_univ
        (syntheticOp n p) z₀ lam₀) atTop (𝓝 t_bar) ∧
      Tendsto (pfaegT Set.univ Set.univ_nonempty isClosed_univ convex_univ
        (syntheticOp n p) z₀ lam₀) atTop (𝓝 t_bar)) ∧
    (∃ c_p > 0, ∀ k : ℕ,
      Metric.infDist (pfaegZ Set.univ Set.univ_nonempty isClosed_univ convex_univ
        (syntheticOp n p) z₀ lam₀ k) (viSolSet Set.univ (syntheticOp n p)) ^ 2 ≤
        c_p / ((k : ℝ) + 1) ^ (2 / (p - 2))) := by
  have hU : IsVIDomain (Set.univ : Set (EuclideanSpace ℝ (Fin (2 * n)))) :=
    ⟨Set.univ_nonempty, isClosed_univ, convex_univ⟩
  obtain ⟨L₀, hL₀, L₁, hL₁, hF⟩ := isAlphaSmoothOperator_syntheticOp n p hp
  have hp1 : 0 < p - 1 := by linarith
  have hp2 : 0 < p - 2 := by linarith
  have hα0 : 0 < (p - 2) / (p - 1) := div_pos hp2 hp1
  have hα1 : (p - 2) / (p - 1) ≤ 1 := by rw [div_le_one hp1]; linarith
  have hsol := isQuasiSharpVI_syntheticOp n p hn hp
  have hμ : 0 < (2 * (n : ℝ)) ^ (-p / 2) := by positivity
  refine ⟨th61_iii_convergence hU hL₀ hL₁ hα0 hα1 hF (by linarith) hμ hsol z₀ hlam₀,
    th33_ii_sublinear hU hL₀ hL₁ hα0 hα1 hF hp hμ hsol z₀ hlam₀⟩

/-- Joint non-vacuity of the PF-AEG linear convergence rate (`th33_i_exists`) for `p = 2` on the
unconstrained identity operator `id : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1)`. -/
theorem identityVI_pfaeg_linear_rate (z₀ : EuclideanSpace ℝ (Fin 1)) {lam₀ : ℝ} (hlam₀ : 0 < lam₀) :
    ∃ B > 0, (∀ k, Metric.infDist
        (pfaegT Set.univ Set.univ_nonempty isClosed_univ convex_univ id z₀ lam₀ k)
        (viSolSet Set.univ id) ≤ B) ∧
      ∃ ρ ∈ Set.Ioo (0 : ℝ) 1, ∃ c > 0, ∀ k : ℕ,
        Metric.infDist (pfaegZ Set.univ Set.univ_nonempty isClosed_univ convex_univ id z₀ lam₀ k)
          (viSolSet Set.univ id) ^ 2 ≤ c * ρ ^ k := by
  let F : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) := id
  have hU : IsVIDomain (Set.univ : Set (EuclideanSpace ℝ (Fin 1))) :=
    ⟨Set.univ_nonempty, isClosed_univ, convex_univ⟩
  have hF : IsAlphaSmoothOperator Set.univ F 1 0 1 := by
    refine ⟨continuous_id.continuousOn, fun u _ v _ ↦ ?_⟩
    simp [F]
  have hsol : IsQuasiSharpVI Set.univ F 2 1 := by
    refine ⟨⟨0, Set.mem_univ 0, fun v _ ↦ by simp [F]⟩, fun u _ u_star hu_star ↦ ?_⟩
    have hu0 : u_star = 0 := by
      have h := hu_star.2 (-u_star) (Set.mem_univ _)
      simp only [F, id_eq] at h
      have h1 : inner ℝ u_star (-u_star - u_star) = -2 * ‖u_star‖ ^ 2 := by
        rw [show (-u_star - u_star : EuclideanSpace ℝ (Fin 1)) = (-2 : ℝ) • u_star by
          ext i; simp; ring, inner_smul_right, real_inner_self_eq_norm_sq]
      rw [h1] at h
      exact norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm (by linarith) (sq_nonneg _)))
    subst hu0
    have hinf : Metric.infDist u (viSolSet Set.univ F) ≤ ‖u - 0‖ := by
      rw [← dist_eq_norm]
      exact Metric.infDist_le_dist_of_mem ⟨Set.mem_univ 0, fun v _ ↦ by simp [F]⟩
    have hsq : Metric.infDist u (viSolSet Set.univ F) ^ 2 ≤ ‖u‖ ^ 2 := by
      simpa using pow_le_pow_left₀ Metric.infDist_nonneg hinf 2
    change (1 : ℝ) * Metric.infDist u (viSolSet Set.univ F) ^ (2 : ℝ) ≤ inner ℝ (F u) (u - 0)
    simpa [F, real_inner_self_eq_norm_sq, Real.rpow_two] using hsq
  obtain ⟨B, hB_pos, hB, hrho, c, hc, hrate⟩ :=
    th33_i_exists hU zero_le_one le_rfl zero_lt_one le_rfl hF zero_lt_two le_rfl zero_lt_one hsol
      z₀ hlam₀
  exact ⟨B, hB_pos, hB, _, hrho, c, hc, hrate⟩

/-- Joint non-vacuity of AEG-VR almost-sure convergence (`th41_iii_convergence`) and eventual
stability (`lem_vr_eventual_stability`) for the 2-component finite-sum decomposition
`syntheticFiniteSum n p` on the canonical product space `(CanonicalOmega 2, canonicalProb 2 P₁)`
for every `n ≥ 1`, `p > 2`, arbitrary initial point `t₀`, and valid step/safeguard parameters. -/
theorem syntheticFiniteSum_aegvr_convergence_and_stability (n : ℕ) (hn : n ≥ 1) (p : ℝ)
    (hp : 2 < p) (t₀ : EuclideanSpace ℝ (Fin (2 * n))) {lam₀ β P₁ w : ℝ}
    (hlam₀ : 0 < lam₀) (hβ0 : 0 < β) (hβ1 : β < 1 / 2)
    (hP₁0 : 0 < P₁) (hP₁1 : P₁ < 1)
    (hw : ((1 + β) / (1 - β - β ^ 2)) * Real.sqrt (aegvrLambdaBar lam₀) < w) :
    let P := canonicalProb 2 P₁ hP₁0.le hP₁1.le
    (∃ t_bar : CanonicalOmega 2 → EuclideanSpace ℝ (Fin (2 * n)), Measurable t_bar ∧
      ∀ᵐ ω ∂P,
        t_bar ω ∈ viSolSet Set.univ (syntheticOp n p) ∧
        Tendsto (fun k ↦ aegvrT Set.univ Set.univ_nonempty isClosed_univ convex_univ
          (syntheticFiniteSum n p) t₀ lam₀ β w (canonicalXi 2) (canonicalZeta 2) k ω)
          atTop (𝓝 (t_bar ω)) ∧
        Tendsto (fun k ↦ aegvrS Set.univ Set.univ_nonempty isClosed_univ convex_univ
          (syntheticFiniteSum n p) t₀ lam₀ β w (canonicalXi 2) (canonicalZeta 2) k ω)
          atTop (𝓝 (t_bar ω))) ∧
    (∀ᵐ ω ∂P,
      (∀ k ≥ aegvrStabilityIndex Set.univ Set.univ_nonempty isClosed_univ convex_univ
        (syntheticFiniteSum n p) t₀ lam₀ β w (canonicalXi 2) (canonicalZeta 2) ω,
        ‖aegvrT Set.univ Set.univ_nonempty isClosed_univ convex_univ
            (syntheticFiniteSum n p) t₀ lam₀ β w (canonicalXi 2) (canonicalZeta 2) (k + 1) ω -
          aegvrS Set.univ Set.univ_nonempty isClosed_univ convex_univ
            (syntheticFiniteSum n p) t₀ lam₀ β w (canonicalXi 2) (canonicalZeta 2) k ω‖ ≤ w ∧
        (1 - 2 * β) / 2 ≤ 1 - β - β *
          (aegvrStep Set.univ Set.univ_nonempty isClosed_univ convex_univ
              (syntheticFiniteSum n p) t₀ lam₀ β w (canonicalXi 2) (canonicalZeta 2) k ω ^ 2 /
            aegvrStep Set.univ Set.univ_nonempty isClosed_univ convex_univ
              (syntheticFiniteSum n p) t₀ lam₀ β w (canonicalXi 2) (canonicalZeta 2)
              (k + 1) ω ^ 2)) ∧
      BddAbove (Set.range fun k : ℕ ↦
        Metric.infDist
          (aegvrTHalf Set.univ Set.univ_nonempty isClosed_univ convex_univ
            (syntheticFiniteSum n p) t₀ lam₀ β w (canonicalXi 2) (canonicalZeta 2) k ω)
          (viSolSet Set.univ (syntheticOp n p)))) := by
  intro P
  have hU : IsVIDomain (Set.univ : Set (EuclideanSpace ℝ (Fin (2 * n)))) :=
    ⟨Set.univ_nonempty, isClosed_univ, convex_univ⟩
  obtain ⟨L₀, L₁, hL₀, hL₁, hF⟩ := isFiniteSumAlphaSmooth_syntheticFiniteSum n p hp
  have hp1 : 0 < p - 1 := by linarith
  have hp2 : 0 < p - 2 := by linarith
  have hα0 : 0 < (p - 2) / (p - 1) := div_pos hp2 hp1
  have hα1 : (p - 2) / (p - 1) ≤ 1 := by rw [div_le_one hp1]; linarith
  have hsol : IsQuasiSharpVI Set.univ (finiteSumOperator (syntheticFiniteSum n p)) p
      ((2 * (n : ℝ)) ^ (-p / 2)) := by
    rw [finiteSumOperator_syntheticFiniteSum]
    exact isQuasiSharpVI_syntheticOp n p hn hp
  have hμ : 0 < (2 * (n : ℝ)) ^ (-p / 2) := by positivity
  refine ⟨?_, ?_⟩
  · simpa only [finiteSumOperator_syntheticFiniteSum] using
      th41_iii_convergence hU hL₀ hL₁ hα0 hα1 hF (by linarith) hμ hsol (Set.mem_univ t₀) hlam₀
        hβ0 hβ1 hP₁0 hP₁1 hw (canonicalXi 2) (canonicalZeta 2) (measurable_canonicalXi 2)
        (measurable_canonicalZeta 2) (indep_canonicalXi_aegvrFiltration 2 P₁ hP₁0.le hP₁1.le)
        (prob_canonicalXi_eq 2 P₁ hP₁0.le hP₁1.le)
        (indep_canonicalZeta_aegvrSigmaG 2 P₁ hP₁0.le hP₁1.le)
        (prob_canonicalZeta_eq 2 P₁ hP₁0.le hP₁1.le)
  · simpa only [finiteSumOperator_syntheticFiniteSum] using
      lem_vr_eventual_stability hU hL₀ hL₁ hα0 hα1 hF (by linarith) hμ hsol (Set.mem_univ t₀)
        hlam₀ hβ0 hβ1 hP₁0 hP₁1 hw (canonicalXi 2) (canonicalZeta 2) (measurable_canonicalXi 2)
        (measurable_canonicalZeta 2) (indep_canonicalXi_aegvrFiltration 2 P₁ hP₁0.le hP₁1.le)
        (prob_canonicalXi_eq 2 P₁ hP₁0.le hP₁1.le)
        (indep_canonicalZeta_aegvrSigmaG 2 P₁ hP₁0.le hP₁1.le)
        (prob_canonicalZeta_eq 2 P₁ hP₁0.le hP₁1.le)

end NonVacuityInstantiation

end Papers.arxiv_2610_14839
