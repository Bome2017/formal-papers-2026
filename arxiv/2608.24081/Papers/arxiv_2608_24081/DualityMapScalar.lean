module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matthieu Fradelizi, Auttawich Manui,
   Cheikh Saliou Ndiaye, and Artem Zvavitch, "Volume and Projection Inequalities II: Determinants
   and $L_p$-Sums", arXiv:2608.24081, https://arxiv.org/abs/2608.24081. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Basic.Real.ConjExponents

import PaperLib.Analysis.Convex.IntegralInequalities
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Scalar Mazur–Duality Inequalities

This module formalizes the scalar signed-power function $\phi_p(t) = |t|^{p-2}t$ and the core
one-dimensional inequalities from Appendix A (`app:duality-map`) of
*Volume and Projection Inequalities II: Determinants and $L_p$-Sums* (`arXiv:2608.24081`):

1. **Signed power map (`signedPower`)**: definition $\phi_p(t) = |t|^{p-2}t$ for $t \neq 0$ and
   $\phi_p(0) = 0$, sign symmetry (`signedPower_neg`), absolute value (`abs_signedPower`),
   scaling (`signedPower_div_of_pos`), and conjugate-exponent power identity
   (`abs_signedPower_rpow_conj`).
2. **Inhomogeneous one-dimensional bounds (`scalar_mazur_ineq_ge_one`,
   `scalar_mazur_ineq_le_neg_one`)**: for $1 < p \le 2$, $1/p + 1/q = 1$, $\lambda \in [0, 1]$, and
   $|s| \ge 1$, the bound
   $|\phi_p(s) - 1|^q \le 2^q |\lambda(s + 1) - 1|^p + 2^{q-1}(1 - 2\lambda)(|s|^p - 1)$.
3. **Homogeneous two-variable inequality (`scalar_mazur_ineq`)**: for $1 < p \le 2$,
   $1/p + 1/q = 1$, $\lambda, \mu \ge 0$ with $\lambda + \mu = 1$, and $s, t \in \mathbb{R}$,
   $|\phi_p(s) - \phi_p(t)|^q \le
   2^q |\lambda s - \mu t|^p + 2^{q-1}(\mu - \lambda)(|s|^p - |t|^p)$.

## Main declarations

- `Papers.arxiv_2608_24081.signedPower`
- `Papers.arxiv_2608_24081.scalar_mazur_ineq_ge_one`
- `Papers.arxiv_2608_24081.scalar_mazur_ineq_le_neg_one`
- `Papers.arxiv_2608_24081.scalar_mazur_ineq`

## Source correspondence

- Appendix A (L1846–2046): `signedPower`, `scalar_mazur_ineq_ge_one`,
  `scalar_mazur_ineq_le_neg_one`, `scalar_mazur_ineq`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter Set

namespace Papers.arxiv_2608_24081

section SignedPower

/-- The signed power map $\phi_p(t) = |t|^{p-2} t$ for $t \ne 0$ and $\phi_p(0) = 0$. -/
def signedPower (p t : ℝ) : ℝ :=
  if t = 0 then 0 else |t| ^ (p - 2) * t

/-- Definitional unfolding of `signedPower`. -/
theorem signedPower_def (p t : ℝ) :
    signedPower p t = if t = 0 then 0 else |t| ^ (p - 2) * t := by rfl

/-- Evaluating `signedPower` at `0` yields `0`. -/
@[simp, grind =]
theorem signedPower_zero (p : ℝ) : signedPower p 0 = 0 := by simp [signedPower_def]

/-- For `0 < t`, `signedPower p t` equals `t ^ (p - 1)`. -/
@[simp]
theorem signedPower_of_pos (p : ℝ) {t : ℝ} (ht : 0 < t) : signedPower p t = t ^ (p - 1) := by
  simp only [signedPower_def, ht.ne', ↓reduceIte, abs_of_pos ht]
  rw [show p - 1 = (p - 2) + 1 by ring, Real.rpow_add ht (p - 2) 1, Real.rpow_one]

/-- Evaluating `signedPower` at `1` yields `1`. -/
theorem signedPower_one (p : ℝ) : signedPower p 1 = 1 := by
  rw [signedPower_of_pos p zero_lt_one, Real.one_rpow]

/-- For `t < 0`, `signedPower p t` equals `-((-t) ^ (p - 1))`. -/
@[simp]
theorem signedPower_of_neg (p : ℝ) {t : ℝ} (ht : t < 0) :
    signedPower p t = -((-t) ^ (p - 1)) := by
  have hnt : 0 < -t := neg_pos.mpr ht
  simp only [signedPower_def, ht.ne, ↓reduceIte, abs_of_neg ht]
  rw [show p - 1 = (p - 2) + 1 by ring, Real.rpow_add hnt (p - 2) 1, Real.rpow_one]
  ring

/-- `signedPower` is an odd function of `t`. -/
@[simp]
theorem signedPower_neg (p t : ℝ) : signedPower p (-t) = -signedPower p t := by
  rcases lt_trichotomy t 0 with ht | rfl | ht
  · rw [signedPower_of_neg p ht, signedPower_of_pos p (neg_pos.mpr ht), neg_neg]
  · simp
  · rw [signedPower_of_pos p ht, signedPower_of_neg p (neg_lt_zero.mpr ht), neg_neg]

/-- For nonzero `t`, `|signedPower p t| = |t| ^ (p - 1)`. -/
theorem abs_signedPower_of_ne_zero (p : ℝ) {t : ℝ} (ht : t ≠ 0) :
    |signedPower p t| = |t| ^ (p - 1) := by
  rcases ht.lt_or_gt with hlt | hgt
  · rw [signedPower_of_neg p hlt, abs_neg, abs_of_pos (Real.rpow_pos_of_pos (neg_pos.mpr hlt) _),
      abs_of_neg hlt]
  · rw [signedPower_of_pos p hgt, abs_of_pos (Real.rpow_pos_of_pos hgt _), abs_of_pos hgt]

/-- For `1 < p` and any `t : ℝ`, `|signedPower p t| = |t| ^ (p - 1)`. -/
@[simp]
theorem abs_signedPower {p : ℝ} (hp : 1 < p) (t : ℝ) :
    |signedPower p t| = |t| ^ (p - 1) := by
  by_cases ht : t = 0
  · subst ht
    rw [signedPower_zero, abs_zero, Real.zero_rpow (by linarith : p - 1 ≠ 0)]
  · exact abs_signedPower_of_ne_zero p ht

/-- For `1 < p`, `signedPower p t * t = |t| ^ p`. -/
theorem signedPower_mul_self {p : ℝ} (hp : 1 < p) (t : ℝ) :
    signedPower p t * t = |t| ^ p := by
  rcases lt_trichotomy t 0 with ht | rfl | ht
  · rw [signedPower_of_neg p ht, abs_of_neg ht]
    have hnt : 0 < -t := neg_pos.mpr ht
    calc -((-t) ^ (p - 1)) * t = (-t) ^ (p - 1) * (-t) := by ring
      _ = (-t) ^ ((p - 1) + 1) := by rw [Real.rpow_add hnt (p - 1) 1, Real.rpow_one]
      _ = (-t) ^ p := by ring_nf
  · simp [Real.zero_rpow (by linarith : p ≠ 0)]
  · rw [signedPower_of_pos p ht, abs_of_pos ht]
    conv_rhs => rw [show p = (p - 1) + 1 by ring, Real.rpow_add ht (p - 1) 1, Real.rpow_one]

/-- Scaling a real argument by a positive constant `c` scales `signedPower p` by `c ^ (p - 1)`. -/
theorem signedPower_div_of_pos (p t : ℝ) {c : ℝ} (hc : 0 < c) :
    signedPower p (t / c) = signedPower p t / c ^ (p - 1) := by
  rcases lt_trichotomy t 0 with ht | rfl | ht
  · have htc : t / c < 0 := div_neg_of_neg_of_pos ht hc
    rw [signedPower_of_neg p htc, signedPower_of_neg p ht, ← neg_div,
      Real.div_rpow (neg_nonneg.mpr ht.le) hc.le, neg_div]
  · simp
  · have htc : 0 < t / c := div_pos ht hc
    rw [signedPower_of_pos p htc, signedPower_of_pos p ht, Real.div_rpow ht.le hc.le]

/-- Raising `|signedPower p t|` to the Hölder conjugate exponent `q` recovers `|t| ^ p`. -/
theorem abs_signedPower_rpow_conj {p q : ℝ} (hpq : Real.HolderConjugate p q) (t : ℝ) :
    |signedPower p t| ^ q = |t| ^ p := by
  rw [abs_signedPower hpq.lt t, ← Real.rpow_mul (abs_nonneg t), hpq.sub_one_mul_conj]

end SignedPower

section PrivateHelpers

private lemma young_rpow_sub_ge {p q : ℝ} (hpq : Real.HolderConjugate p q)
    (u u₀ : ℝ) (hu₀ : 0 ≤ u₀) :
    (1 - p) * u₀ ^ p ≤ |u| ^ p - p * u₀ ^ (p - 1) * u := by
  rcases hu₀.eq_or_lt with rfl | hu₀_pos
  · simp [Real.zero_rpow hpq.ne_zero, Real.zero_rpow hpq.sub_one_ne_zero,
      Real.rpow_nonneg (abs_nonneg u) p]
  · have hyoung := Real.geom_mean_le_arith_mean2_weighted
      (one_div_nonneg.mpr hpq.nonneg) (one_div_nonneg.mpr hpq.symm.nonneg)
      (Real.rpow_nonneg (abs_nonneg u) p) (Real.rpow_nonneg hu₀_pos.le p)
      (by simpa using hpq.one_div_add_one_div)
    rw [← Real.rpow_mul (abs_nonneg u), mul_one_div_cancel hpq.ne_zero, Real.rpow_one,
      ← Real.rpow_mul hu₀_pos.le, one_div, ← div_eq_mul_inv, hpq.div_conj_eq_sub_one,
      ← one_div] at hyoung
    have hmul : p * (|u| * u₀ ^ (p - 1)) ≤ p * (1 / p * |u| ^ p + 1 / q * u₀ ^ p) :=
      mul_le_mul_of_nonneg_left hyoung hpq.nonneg
    have hsimp : p * (1 / p * |u| ^ p + 1 / q * u₀ ^ p) = |u| ^ p + (p - 1) * u₀ ^ p := by
      have hpq_id : p * (1 / q) = p - 1 := by
        rw [one_div, ← div_eq_mul_inv, hpq.div_conj_eq_sub_one]
      calc p * (1 / p * |u| ^ p + 1 / q * u₀ ^ p)
          = (p * (1 / p)) * |u| ^ p + (p * (1 / q)) * u₀ ^ p := by ring
        _ = |u| ^ p + (p - 1) * u₀ ^ p := by
            rw [mul_one_div_cancel hpq.ne_zero, one_mul, hpq_id]
    have hub : p * u₀ ^ (p - 1) * u ≤ p * (|u| * u₀ ^ (p - 1)) := by
      have hpos : 0 ≤ p * u₀ ^ (p - 1) :=
        mul_nonneg hpq.nonneg (Real.rpow_nonneg hu₀_pos.le _)
      calc p * u₀ ^ (p - 1) * u ≤ p * u₀ ^ (p - 1) * |u| :=
            mul_le_mul_of_nonneg_left (le_abs_self u) hpos
        _ = p * (|u| * u₀ ^ (p - 1)) := by ring
    linarith

private lemma convexOn_Icc_rpow_of_mul_nonneg {x γ : ℝ} (hγ : 0 ≤ γ * (γ - 1)) :
    ConvexOn ℝ (Icc 1 x) (fun t : ℝ ↦ t ^ γ) := by
  have h1 : ConvexOn ℝ (Ioi (0 : ℝ)) (fun t : ℝ ↦ t ^ γ) := by
    refine convexOn_of_hasDerivWithinAt2_nonneg (convex_Ioi (0 : ℝ))
      (f := fun t : ℝ ↦ t ^ γ) (f' := fun t : ℝ ↦ γ * t ^ (γ - 1))
      (f'' := fun t : ℝ ↦ γ * ((γ - 1) * t ^ (γ - 1 - 1)))
      (fun t ht ↦
        (Real.continuousAt_rpow_const t γ (Or.inl (mem_Ioi.mp ht).ne')).continuousWithinAt)
      (fun t ht ↦ by
        rw [interior_Ioi, mem_Ioi] at ht
        exact (Real.hasDerivAt_rpow_const (Or.inl ht.ne')).hasDerivWithinAt)
      (fun t ht ↦ ?_) (fun t ht ↦ ?_)
    · rw [interior_Ioi, mem_Ioi] at ht
      simpa [mul_assoc] using
        ((Real.hasDerivAt_rpow_const (Or.inl ht.ne')).const_mul γ).hasDerivWithinAt
    · rw [interior_Ioi, mem_Ioi] at ht
      convert mul_nonneg hγ (Real.rpow_nonneg ht.le (γ - 1 - 1)) using 1; ring
  exact h1.subset (fun t ht ↦ zero_lt_one.trans_le ht.1) (convex_Icc 1 x)

private lemma convexOn_Icc_neg_rpow_of_mul_nonpos {x γ : ℝ} (hγ : γ * (γ - 1) ≤ 0) :
    ConvexOn ℝ (Icc 1 x) (fun t : ℝ ↦ -(t ^ γ)) := by
  have h1 : ConvexOn ℝ (Ioi (0 : ℝ)) (fun t : ℝ ↦ -(t ^ γ)) := by
    refine convexOn_of_hasDerivWithinAt2_nonneg (convex_Ioi (0 : ℝ))
      (f := fun t : ℝ ↦ -(t ^ γ)) (f' := fun t : ℝ ↦ -(γ * t ^ (γ - 1)))
      (f'' := fun t : ℝ ↦ -(γ * ((γ - 1) * t ^ (γ - 1 - 1))))
      (fun t ht ↦
        (Real.continuousAt_rpow_const t γ (Or.inl (mem_Ioi.mp ht).ne')).neg.continuousWithinAt)
      (fun t ht ↦ by
        rw [interior_Ioi, mem_Ioi] at ht
        exact (Real.hasDerivAt_rpow_const (Or.inl ht.ne')).neg.hasDerivWithinAt)
      (fun t ht ↦ ?_) (fun t ht ↦ ?_)
    · rw [interior_Ioi, mem_Ioi] at ht
      have hd := ((Real.hasDerivAt_rpow_const (p := γ - 1) (Or.inl ht.ne')).const_mul γ).neg
      convert hd.hasDerivWithinAt using 1
    · rw [interior_Ioi, mem_Ioi] at ht
      convert mul_nonneg (neg_nonneg.mpr hγ) (Real.rpow_nonneg ht.le (γ - 1 - 1)) using 1; ring
  exact h1.subset (fun t ht ↦ zero_lt_one.trans_le ht.1) (convex_Icc 1 x)

private lemma rpow_mean_bounds {p x : ℝ} (hp : 1 < p) (hp2 : p ≤ 2) (hx : 1 < x) :
    (1 + x ^ (p - 1)) / 2 ≤ (x ^ p - 1) / (p * (x - 1)) ∧
      (x ^ p - 1) / (p * (x - 1)) ≤ ((x + 1) / 2) ^ (p - 1) := by
  have hconv : ConvexOn ℝ (Icc 1 x) (fun t : ℝ ↦ -(t ^ (p - 1))) :=
    convexOn_Icc_neg_rpow_of_mul_nonpos
      (mul_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith))
  have hcont : ContinuousOn (fun t : ℝ ↦ -(t ^ (p - 1))) (Icc 1 x) :=
    fun t ht ↦ (Real.continuousAt_rpow_const t (p - 1)
      (Or.inl (zero_lt_one.trans_le ht.1).ne')).neg.continuousWithinAt
  obtain ⟨hlow, hupp⟩ := TauCeti.hermiteHadamard_bounds_of_continuousOn hx hconv hcont
  have hint : ∫ t in (1 : ℝ)..x, t ^ (p - 1) = (x ^ p - 1) / p := by
    rw [integral_rpow (Or.inl (by linarith : (-1 : ℝ) < p - 1))]; simp [sub_add_cancel]
  have hint_neg : (x - 1)⁻¹ * ∫ t in (1 : ℝ)..x, -(t ^ (p - 1)) =
      -((x ^ p - 1) / (p * (x - 1))) := by
    rw [intervalIntegral.integral_neg, hint]
    field_simp [(by linarith : p ≠ 0), (by linarith : x - 1 ≠ 0)]
  rw [hint_neg] at hlow hupp; rw [Real.one_rpow (p - 1)] at hupp
  refine ⟨by linarith, ?_⟩
  rw [add_comm 1 x] at hlow; linarith

private lemma rpow_sub_one_mean_le {p s : ℝ} (hp : 1 < p) (hp2 : p ≤ 2) (hs : 1 < s) :
    (s ^ (p - 1) - 1) / ((p - 1) * (s - 1)) ≤ (s ^ (p - 2) + 1) / 2 := by
  have hconv : ConvexOn ℝ (Icc 1 s) (fun t : ℝ ↦ t ^ (p - 2)) :=
    convexOn_Icc_rpow_of_mul_nonneg (mul_nonneg_of_nonpos_of_nonpos (by linarith) (by linarith))
  have hcont : ContinuousOn (fun t : ℝ ↦ t ^ (p - 2)) (Icc 1 s) :=
    fun t ht ↦ (Real.continuousAt_rpow_const t (p - 2)
      (Or.inl (zero_lt_one.trans_le ht.1).ne')).continuousWithinAt
  have hupp := (TauCeti.hermiteHadamard_bounds_of_continuousOn hs hconv hcont).2
  have hint : ∫ t in (1 : ℝ)..s, t ^ (p - 2) = (s ^ (p - 1) - 1) / (p - 1) := by
    rw [integral_rpow (Or.inl (by linarith : (-1 : ℝ) < p - 2))]
    simp [show p - 2 + 1 = p - 1 by ring]
  rw [hint, Real.one_rpow (p - 2)] at hupp
  have heq : (s - 1)⁻¹ * ((s ^ (p - 1) - 1) / (p - 1)) =
      (s ^ (p - 1) - 1) / ((p - 1) * (s - 1)) := by
    field_simp [(by linarith : p - 1 ≠ 0), (by linarith : s - 1 ≠ 0)]
  linarith

private lemma one_add_rpow_le {x α : ℝ} (hx : 0 ≤ x) (hα0 : 0 ≤ α) (hα1 : α ≤ 1) :
    1 + x ^ α ≤ 2 ^ (1 - α) * (1 + x) ^ α := by
  rcases hx.eq_or_lt with rfl | hx_pos
  · rcases hα0.eq_or_lt with rfl | hα_pos
    · norm_num
    · rw [Real.zero_rpow hα_pos.ne', add_zero, Real.one_rpow, mul_one]
      exact Real.one_le_rpow one_le_two (by linarith)
  · have hm : 0 < (1 + x) / 2 := by linarith
    have hs1 : (-1 : ℝ) ≤ (1 - x) / (1 + x) := by rw [le_div_iff₀ (by linarith)]; linarith
    have hs2 : (-1 : ℝ) ≤ (x - 1) / (1 + x) := by rw [le_div_iff₀ (by linarith)]; linarith
    have hb1 := rpow_one_add_le_one_add_mul_self hs1 hα0 hα1
    have hb2 := rpow_one_add_le_one_add_mul_self hs2 hα0 hα1
    have h1_eq : 1 + (1 - x) / (1 + x) = 1 / ((1 + x) / 2) := by
      field_simp [(by linarith : 1 + x ≠ 0)]; ring
    have h2_eq : 1 + (x - 1) / (1 + x) = x / ((1 + x) / 2) := by
      field_simp [(by linarith : 1 + x ≠ 0)]; ring
    rw [h1_eq, Real.div_rpow zero_le_one hm.le, Real.one_rpow] at hb1
    rw [h2_eq, Real.div_rpow hx_pos.le hm.le] at hb2
    have hsum : (1 + x ^ α) / ((1 + x) / 2) ^ α ≤ 2 := by
      rw [add_div]
      have hzero : α * ((1 - x) / (1 + x)) + α * ((x - 1) / (1 + x)) = 0 := by
        field_simp [(by linarith : 1 + x ≠ 0)]; ring
      linarith
    have hmul : 1 + x ^ α ≤ 2 * ((1 + x) / 2) ^ α :=
      (div_le_iff₀ (Real.rpow_pos_of_pos hm α)).mp hsum
    have hpow : 2 * ((1 + x) / 2) ^ α = 2 ^ (1 - α) * (1 + x) ^ α := by
      rw [Real.div_rpow (by linarith) zero_le_two, show (1 - α : ℝ) = 1 + -α by ring,
        Real.rpow_add zero_lt_two 1 (-α), Real.rpow_one, Real.rpow_neg zero_le_two]
      ring
    linarith

private lemma two_le_conj_and_div_le {p q : ℝ} (hp : 1 < p) (hp2 : p ≤ 2)
    (hpq : Real.HolderConjugate p q) :
    2 ≤ q ∧ 1 ≤ 2 ^ (q - 1) / p := by
  have h2q : 2 ≤ q := by
    have hinv : p⁻¹ + q⁻¹ = 1 := hpq.inv_add_inv_eq_one
    have hp_inv : (2 : ℝ)⁻¹ ≤ p⁻¹ := inv_anti₀ (by linarith) hp2
    have hq_inv : q⁻¹ ≤ (2 : ℝ)⁻¹ := by linarith
    have h := mul_le_mul_of_nonneg_left hq_inv (mul_nonneg zero_le_two hpq.symm.nonneg)
    rw [show 2 * q * q⁻¹ = 2 * (q * q⁻¹) by ring, mul_inv_cancel₀ hpq.symm.ne_zero,
      mul_one, show 2 * q * 2⁻¹ = q * (2 * 2⁻¹) by ring, mul_inv_cancel₀ two_ne_zero,
      mul_one] at h
    exact h
  refine ⟨h2q, ?_⟩
  have h2le : (2 : ℝ) ≤ 2 ^ (q - 1) := by
    have h := Real.rpow_le_rpow_of_exponent_le one_le_two (by linarith : (1 : ℝ) ≤ q - 1)
    rwa [Real.rpow_one] at h
  exact (one_le_div (zero_lt_one.trans hp)).mpr (hp2.trans h2le)

private lemma case1_ratio_ge_one {p q s : ℝ} (hp : 1 < p) (hp2 : p ≤ 2)
    (hpq : Real.HolderConjugate p q) (hs : 1 < s) :
    1 ≤ 2 ^ (q - 1) * (s ^ p - 1) * (s - 1) / (p * (s + 1) * (s ^ (p - 1) - 1) ^ q) := by
  let G : ℝ → ℝ := fun x ↦
    2 ^ (q - 1) * (x ^ p - 1) * (x - 1) / (p * (x + 1) * (x ^ (p - 1) - 1) ^ q)
  let L : ℝ → ℝ := fun x ↦ Real.log (G x)
  have hG_pos : ∀ x > 1, 0 < G x := fun x hx ↦ by
    have h1 : 0 < x ^ p - 1 := sub_pos.mpr (Real.one_lt_rpow hx (by linarith))
    have h2 : 0 < x ^ (p - 1) - 1 := sub_pos.mpr (Real.one_lt_rpow hx (by linarith))
    dsimp only [G]; positivity
  have hL_eq : ∀ x > 1, L x = (q - 1) * Real.log 2 + Real.log (x ^ p - 1) + Real.log (x - 1) -
      Real.log p - Real.log (x + 1) - q * Real.log (x ^ (p - 1) - 1) := fun x hx ↦ by
    have h1 : 0 < x ^ p - 1 := sub_pos.mpr (Real.one_lt_rpow hx (by linarith))
    have h2 : 0 < x ^ (p - 1) - 1 := sub_pos.mpr (Real.one_lt_rpow hx (by linarith))
    have h2p : (0 : ℝ) < 2 ^ (q - 1) := Real.rpow_pos_of_pos zero_lt_two _
    have hqpow : 0 < (x ^ (p - 1) - 1) ^ q := Real.rpow_pos_of_pos h2 q
    dsimp only [L, G]
    rw [Real.log_div (by positivity) (by positivity),
      Real.log_mul (by positivity) (by linarith), Real.log_mul h2p.ne' h1.ne',
      Real.log_rpow zero_lt_two, Real.log_mul (by positivity) hqpow.ne',
      Real.log_mul (by linarith) (by linarith), Real.log_rpow h2]
    ring
  have hL_deriv : ∀ x ∈ Ioi (1 : ℝ), HasDerivAt L
      (2 / (x ^ 2 - 1) - p * x ^ (p - 2) * (x - 1) / ((x ^ p - 1) * (x ^ (p - 1) - 1))) x := by
    intro x hx
    rw [mem_Ioi] at hx
    have hx0 : 0 < x := by linarith
    have h1 : x ^ p - 1 ≠ 0 := ne_of_gt (sub_pos.mpr (Real.one_lt_rpow hx (by linarith)))
    have h2 : x ^ (p - 1) - 1 ≠ 0 :=
      ne_of_gt (sub_pos.mpr (Real.one_lt_rpow hx (by linarith)))
    have hd1 : HasDerivAt (fun t : ℝ ↦ Real.log (t ^ p - 1)) (p * x ^ (p - 1) / (x ^ p - 1)) x :=
      ((Real.hasDerivAt_rpow_const (Or.inl hx0.ne')).sub_const 1).log h1
    have hd2 : HasDerivAt (fun t : ℝ ↦ Real.log (t - 1)) (1 / (x - 1)) x := by
      simpa using ((hasDerivAt_id x).sub_const (1 : ℝ)).log (by dsimp; linarith)
    have hd3 : HasDerivAt (fun t : ℝ ↦ Real.log (t + 1)) (1 / (x + 1)) x := by
      simpa using ((hasDerivAt_id x).add_const (1 : ℝ)).log (by dsimp; linarith)
    have hd4 : HasDerivAt (fun t : ℝ ↦ q * Real.log (t ^ (p - 1) - 1))
        (p * x ^ (p - 2) / (x ^ (p - 1) - 1)) x := by
      have hsub := ((Real.hasDerivAt_rpow_const (Or.inl hx0.ne')).sub_const 1).log h2
      convert hsub.const_mul q using 1
      have hqp : q * (p - 1) = p := mul_comm q (p - 1) ▸ hpq.sub_one_mul_conj
      rw [show p - 1 - 1 = p - 2 by ring]
      calc p * x ^ (p - 2) / (x ^ (p - 1) - 1)
          = (q * (p - 1)) * x ^ (p - 2) / (x ^ (p - 1) - 1) := by rw [hqp]
        _ = q * ((p - 1) * x ^ (p - 2) / (x ^ (p - 1) - 1)) := by ring
    have hsum := (((((hasDerivAt_const x ((q - 1) * Real.log 2)).add hd1).add hd2).sub
      (hasDerivAt_const x (Real.log p))).sub hd3).sub hd4
    have hcongr : L =ᶠ[nhds x] fun t : ℝ ↦ (q - 1) * Real.log 2 + Real.log (t ^ p - 1) +
        Real.log (t - 1) - Real.log p - Real.log (t + 1) - q * Real.log (t ^ (p - 1) - 1) :=
      Filter.eventuallyEq_of_mem (Ioi_mem_nhds hx) fun t ht ↦ hL_eq t ht
    refine (hsum.congr_of_eventuallyEq hcongr).congr_deriv ?_
    have hx_pow : x ^ (p - 1) = x ^ (p - 2) * x := by
      conv_lhs => rw [show p - 1 = (p - 2) + 1 by ring, Real.rpow_add hx0 (p - 2) 1,
        Real.rpow_one]
    have hx_pow_p : x ^ p = x ^ (p - 2) * x ^ 2 := by
      conv_lhs => rw [show p = (p - 2) + 2 by ring, Real.rpow_add hx0 (p - 2) 2, Real.rpow_two]
    have hx2_ne : x ^ 2 - 1 ≠ 0 := by intro h0; nlinarith
    have hpart1 : 1 / (x - 1) - 1 / (x + 1) = 2 / (x ^ 2 - 1) := by
      field_simp [(by linarith : x - 1 ≠ 0), (by linarith : x + 1 ≠ 0), hx2_ne]; ring
    have hpart2 : p * x ^ (p - 1) / (x ^ p - 1) - p * x ^ (p - 2) / (x ^ (p - 1) - 1) =
        -(p * x ^ (p - 2) * (x - 1) / ((x ^ p - 1) * (x ^ (p - 1) - 1))) := by
      rw [div_sub_div _ _ h1 h2, ← neg_div]; congr 1; rw [hx_pow, hx_pow_p]; ring
    linarith
  have hL_anti : AntitoneOn L (Ioi (1 : ℝ)) := by
    refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ioi (1 : ℝ))
      (fun y hy ↦ (hL_deriv y hy).continuousAt.continuousWithinAt)
      (fun y hy ↦ (hL_deriv y (by rwa [interior_Ioi] at hy)).hasDerivWithinAt)
      (fun y hy ↦ ?_)
    rw [interior_Ioi, mem_Ioi] at hy
    have hy0 : 0 < y := by linarith
    have h1 : 0 < y ^ p - 1 := sub_pos.mpr (Real.one_lt_rpow hy (by linarith))
    have h2 : 0 < y ^ (p - 1) - 1 := sub_pos.mpr (Real.one_lt_rpow hy (by linarith))
    have hb1 := (rpow_mean_bounds hp hp2 hy).2
    have hb2 := rpow_sub_one_mean_le hp hp2 hy
    have hb3 := one_add_rpow_le hy0.le (by linarith : 0 ≤ 2 - p) (by linarith : 2 - p ≤ 1)
    have hprod : 2 * ((y ^ p - 1) * (y ^ (p - 1) - 1) / (p * (y - 1) ^ 2)) ≤
        y ^ (p - 2) * (y + 1) := by
      have hid : 2 * ((y ^ p - 1) * (y ^ (p - 1) - 1) / (p * (y - 1) ^ 2)) =
          2 * (p - 1) * ((y ^ p - 1) / (p * (y - 1))) *
            ((y ^ (p - 1) - 1) / ((p - 1) * (y - 1))) := by
        field_simp [(by linarith : p ≠ 0), (by linarith : p - 1 ≠ 0), (by linarith : y - 1 ≠ 0)]
      rw [hid]
      have hnonneg1 : 0 ≤ 2 * (p - 1) := by linarith
      have hnonneg2 : 0 ≤ (y ^ p - 1) / (p * (y - 1)) := by positivity
      have hnonneg3 : 0 ≤ (y ^ (p - 1) - 1) / ((p - 1) * (y - 1)) := by positivity
      calc 2 * (p - 1) * ((y ^ p - 1) / (p * (y - 1))) *
              ((y ^ (p - 1) - 1) / ((p - 1) * (y - 1)))
          ≤ 2 * (p - 1) * ((y + 1) / 2) ^ (p - 1) * ((y ^ (p - 2) + 1) / 2) := by gcongr
        _ ≤ 2 * 1 * ((y + 1) / 2) ^ (p - 1) * ((y ^ (p - 2) + 1) / 2) := by gcongr; linarith
        _ = 2 ^ (1 - p) * y ^ (p - 2) * (y + 1) ^ (p - 1) * (1 + y ^ (2 - p)) := by
            rw [Real.div_rpow (by linarith) zero_le_two,
              show y ^ (p - 2) + 1 = y ^ (p - 2) * (1 + y ^ (2 - p)) from by
                rw [mul_add, mul_one, ← Real.rpow_add hy0, show p - 2 + (2 - p) = 0 by ring,
                  Real.rpow_zero, add_comm],
              show (1 - p : ℝ) = -(p - 1) by ring, Real.rpow_neg zero_le_two]
            field_simp [Real.rpow_pos_of_pos zero_lt_two (p - 1)]
        _ ≤ 2 ^ (1 - p) * y ^ (p - 2) * (y + 1) ^ (p - 1) *
              (2 ^ (1 - (2 - p)) * (1 + y) ^ (2 - p)) := by gcongr
        _ = y ^ (p - 2) * (y + 1) := by
            have h2canc : (2 : ℝ) ^ (1 - p) * 2 ^ (1 - (2 - p)) = 1 := by
              rw [← Real.rpow_add zero_lt_two, show 1 - p + (1 - (2 - p)) = 0 by ring,
                Real.rpow_zero]
            have hycanc : (y + 1) ^ (p - 1) * (1 + y) ^ (2 - p) = y + 1 := by
              rw [add_comm 1 y, ← Real.rpow_add (by linarith), show p - 1 + (2 - p) = 1 by ring,
                Real.rpow_one]
            calc 2 ^ (1 - p) * y ^ (p - 2) * (y + 1) ^ (p - 1) *
                    (2 ^ (1 - (2 - p)) * (1 + y) ^ (2 - p))
                = (2 ^ (1 - p) * 2 ^ (1 - (2 - p))) * y ^ (p - 2) *
                    ((y + 1) ^ (p - 1) * (1 + y) ^ (2 - p)) := by ring
              _ = y ^ (p - 2) * (y + 1) := by rw [h2canc, one_mul, hycanc]
    rw [sub_nonpos, div_le_div_iff₀ (by nlinarith) (mul_pos h1 h2)]
    have hstep := mul_le_mul_of_nonneg_right hprod (by positivity : 0 ≤ (y - 1) ^ 2 * p)
    have hl : 2 * ((y ^ p - 1) * (y ^ (p - 1) - 1) / (p * (y - 1) ^ 2)) * ((y - 1) ^ 2 * p) =
        2 * ((y ^ p - 1) * (y ^ (p - 1) - 1)) := by
      field_simp [(by linarith : p ≠ 0), (by linarith : y - 1 ≠ 0)]
    have hr : y ^ (p - 2) * (y + 1) * ((y - 1) ^ 2 * p) =
        p * y ^ (p - 2) * (y - 1) * (y ^ 2 - 1) := by ring
    linarith
  have hG_tendsto : Tendsto G atTop (nhds (2 ^ (q - 1) / p)) := by
    have hfactor : ∀ᶠ x in atTop,
        (2 ^ (q - 1) / p) *
          (((1 - x ^ (-p)) * (1 - x⁻¹)) / ((1 + x⁻¹) * (1 - x ^ (-(p - 1))) ^ q)) = G x := by
      filter_upwards [eventually_gt_atTop (1 : ℝ)] with x hx
      have hx0 : 0 < x := by linarith
      have hx1 : x ^ p - 1 = x ^ p * (1 - x ^ (-p)) := by
        rw [mul_sub, mul_one, ← Real.rpow_add hx0, add_neg_cancel, Real.rpow_zero]
      have hx2 : x - 1 = x * (1 - x⁻¹) := by field_simp [hx0.ne']
      have hx3 : x + 1 = x * (1 + x⁻¹) := by field_simp [hx0.ne']
      have hx4 : (x ^ (p - 1) - 1) ^ q = x ^ p * (1 - x ^ (-(p - 1))) ^ q := by
        have hsub : x ^ (p - 1) - 1 = x ^ (p - 1) * (1 - x ^ (-(p - 1))) := by
          rw [mul_sub, mul_one, ← Real.rpow_add hx0, add_neg_cancel, Real.rpow_zero]
        rw [hsub, Real.mul_rpow (Real.rpow_nonneg hx0.le _)
          (sub_nonneg.mpr (Real.rpow_le_one_of_one_le_of_nonpos hx.le (by linarith))),
          ← Real.rpow_mul hx0.le, hpq.sub_one_mul_conj]
      dsimp only [G]; rw [hx1, hx2, hx3, hx4]
      field_simp [(Real.rpow_pos_of_pos hx0 p).ne', hx0.ne', (by linarith : p ≠ 0)]
    have ht1 : Tendsto (fun x : ℝ ↦ x ^ (-p)) atTop (nhds 0) :=
      tendsto_rpow_neg_atTop (by linarith)
    have ht2 : Tendsto (fun x : ℝ ↦ x⁻¹) atTop (nhds 0) := tendsto_inv_atTop_zero
    have ht3 : Tendsto (fun x : ℝ ↦ x ^ (-(p - 1))) atTop (nhds 0) :=
      tendsto_rpow_neg_atTop (by linarith)
    have hnum : Tendsto (fun x : ℝ ↦ (1 - x ^ (-p)) * (1 - x⁻¹)) atTop (nhds 1) := by
      simpa using (tendsto_const_nhds (x := (1 : ℝ)).sub ht1).mul
        (tendsto_const_nhds (x := (1 : ℝ)).sub ht2)
    have hpow_t : Tendsto (fun x : ℝ ↦ (1 - x ^ (-(p - 1))) ^ q) atTop (nhds 1) := by
      simpa using ((tendsto_const_nhds (x := (1 : ℝ)).sub ht3).rpow_const (Or.inl (by norm_num)))
    have hden : Tendsto (fun x : ℝ ↦ (1 + x⁻¹) * (1 - x ^ (-(p - 1))) ^ q) atTop (nhds 1) := by
      simpa using (tendsto_const_nhds (x := (1 : ℝ)).add ht2).mul hpow_t
    have hprod_t := (tendsto_const_nhds (x := 2 ^ (q - 1) / p)).mul (hnum.div hden one_ne_zero)
    rw [div_one, mul_one] at hprod_t
    exact hprod_t.congr' hfactor
  have hL_tendsto : Tendsto L atTop (nhds (Real.log (2 ^ (q - 1) / p))) :=
    (Real.continuousAt_log (by positivity)).tendsto.comp hG_tendsto
  have hL_ge : Real.log (2 ^ (q - 1) / p) ≤ L s := by
    refine le_of_tendsto hL_tendsto ?_
    filter_upwards [eventually_ge_atTop s] with x hx
    exact hL_anti hs (lt_of_lt_of_le hs hx) hx
  exact (Real.log_nonneg_iff (hG_pos s hs)).mp
    ((Real.log_nonneg (two_le_conj_and_div_le hp hp2 hpq).2).trans hL_ge)

private lemma young_affine_rpow_lower {p q A B u : ℝ} (hpq : Real.HolderConjugate p q)
    (hA : 0 < A) (hu₀ : (A / p) ^ (1 / (p - 1)) ≤ B / 2) :
    2 ^ (q - 1) * (A * B / p) ≤ 2 ^ q * |u| ^ p + 2 ^ (q - 1) * A * (B - 2 * u) := by
  have hp : 1 < p := hpq.lt
  set u₀ : ℝ := (A / p) ^ (1 / (p - 1))
  have hu₀_pos : 0 < u₀ := Real.rpow_pos_of_pos (by positivity) _
  have hu₀_pow : u₀ ^ (p - 1) = A / p := by
    dsimp only [u₀]
    rw [← Real.rpow_mul (by positivity), one_div_mul_cancel (by linarith), Real.rpow_one]
  have hu₀_p : u₀ ^ p = (A / p) * u₀ := by
    conv_lhs => rw [show p = (p - 1) + 1 by ring, Real.rpow_add hu₀_pos (p - 1) 1, Real.rpow_one]
    rw [hu₀_pow]
  have h2q_eq : (2 : ℝ) ^ q = 2 ^ (q - 1) * 2 := by
    conv_lhs => rw [show q = (q - 1) + 1 by ring, Real.rpow_add zero_lt_two (q - 1) 1,
      Real.rpow_one]
  have hy := young_rpow_sub_ge hpq u u₀ hu₀_pos.le
  have hmul := mul_le_mul_of_nonneg_left hy (Real.rpow_nonneg zero_le_two q)
  have hF_id : 2 ^ q * |u| ^ p + 2 ^ (q - 1) * A * (B - 2 * u) =
      2 ^ q * (|u| ^ p - p * u₀ ^ (p - 1) * u) + 2 ^ (q - 1) * A * B := by
    rw [hu₀_pow, h2q_eq]; field_simp [(by linarith : p ≠ 0)]; ring
  have hsimp : 2 ^ q * ((1 - p) * u₀ ^ p) + 2 ^ (q - 1) * A * B =
      2 ^ (q - 1) * A * (B - 2 * (p - 1) / p * u₀) := by
    rw [hu₀_p, h2q_eq]; field_simp [(by linarith : p ≠ 0)]; ring
  have hinner : B / p ≤ B - 2 * (p - 1) / p * u₀ := by
    have hstep : 2 * (p - 1) / p * u₀ ≤ 2 * (p - 1) / p * (B / 2) :=
      mul_le_mul_of_nonneg_left hu₀ (by positivity)
    have hcalc : B - 2 * (p - 1) / p * (B / 2) = B / p := by
      field_simp [(by linarith : p ≠ 0)]; ring
    linarith
  rw [hF_id]
  calc 2 ^ (q - 1) * (A * B / p) = 2 ^ (q - 1) * A * (B / p) := by ring
    _ ≤ 2 ^ (q - 1) * A * (B - 2 * (p - 1) / p * u₀) :=
        mul_le_mul_of_nonneg_left hinner (by positivity)
    _ = 2 ^ q * ((1 - p) * u₀ ^ p) + 2 ^ (q - 1) * A * B := hsimp.symm
    _ ≤ 2 ^ q * (|u| ^ p - p * u₀ ^ (p - 1) * u) + 2 ^ (q - 1) * A * B := by linarith

end PrivateHelpers

section ScalarInequalities

/-- Case 1 (`s ≥ 1`) of the inhomogeneous scalar Mazur–Duality inequality (Appendix A):
for `1 < p ≤ 2`, Hölder conjugate `q`, `1 ≤ s`, and `lam ∈ [0, 1]`,
`|signedPower p s - 1| ^ q ≤
2 ^ q * |lam * (s + 1) - 1| ^ p + 2 ^ (q - 1) * (1 - 2 * lam) * (|s| ^ p - 1)`. -/
theorem scalar_mazur_ineq_ge_one {p q s lam : ℝ} (hp : 1 < p) (hp2 : p ≤ 2)
    (hpq : Real.HolderConjugate p q) (hs : 1 ≤ s) (hlam : lam ∈ Icc (0 : ℝ) 1) :
    |signedPower p s - 1| ^ q ≤
      2 ^ q * |lam * (s + 1) - 1| ^ p + 2 ^ (q - 1) * (1 - 2 * lam) * (|s| ^ p - 1) := by
  rcases hs.eq_or_lt with rfl | hs_gt
  · simp only [signedPower_one, sub_self, abs_zero, Real.zero_rpow hpq.symm.ne_zero, abs_one,
      Real.one_rpow, mul_zero, add_zero]
    positivity
  · have hs_pos : 0 < s := by linarith
    have hsp1 : 0 < s + 1 := by linarith
    have hsp_gt : 1 < s ^ p := Real.one_lt_rpow hs_gt (by linarith)
    have hsp1_gt : 0 < s ^ (p - 1) - 1 := sub_pos.mpr (Real.one_lt_rpow hs_gt (by linarith))
    have hG := case1_ratio_ge_one hp hp2 hpq hs_gt
    rw [one_le_div (by positivity), mul_comm (p * (s + 1)),
      ← le_div_iff₀ (by positivity : 0 < p * (s + 1))] at hG
    rw [signedPower_of_pos p hs_pos, abs_of_pos hsp1_gt, abs_of_pos hs_pos]
    refine hG.trans ?_
    rcases le_or_gt (lam * (s + 1)) 1 with hlam_le | hlam_gt
    · rw [abs_of_nonpos (by linarith : lam * (s + 1) - 1 ≤ 0), neg_sub]
      have hu_mem : 1 - lam * (s + 1) ∈ Icc (0 : ℝ) 1 :=
        ⟨by linarith, sub_le_self 1 (mul_nonneg hlam.1 hsp1.le)⟩
      have hterm1 : 0 ≤ 2 ^ q * (1 - lam * (s + 1)) ^ p :=
        mul_nonneg (Real.rpow_nonneg zero_le_two q) (Real.rpow_nonneg hu_mem.1 p)
      have hlam_bound : (s - 1) / (p * (s + 1)) ≤ 1 - 2 * lam := by
        have h1 : lam ≤ 1 / (s + 1) := (le_div_iff₀ hsp1).mpr hlam_le
        have h2 : (s - 1) / (p * (s + 1)) ≤ (s - 1) / (s + 1) :=
          div_le_div_of_nonneg_left (by linarith) hsp1 (by nlinarith)
        have h3 : (s - 1) / (s + 1) = 1 - 2 * (1 / (s + 1)) := by
          field_simp [hsp1.ne']; ring
        linarith
      have hterm2 : 2 ^ (q - 1) * (s ^ p - 1) * (s - 1) / (p * (s + 1)) ≤
          2 ^ (q - 1) * (1 - 2 * lam) * (s ^ p - 1) := by
        calc 2 ^ (q - 1) * (s ^ p - 1) * (s - 1) / (p * (s + 1))
            = 2 ^ (q - 1) * ((s - 1) / (p * (s + 1))) * (s ^ p - 1) := by ring
          _ ≤ 2 ^ (q - 1) * (1 - 2 * lam) * (s ^ p - 1) := by gcongr
      linarith
    · set A : ℝ := (s ^ p - 1) / (s + 1)
      have hA : 0 < A := by positivity
      have hu₀_le : (A / p) ^ (1 / (p - 1)) ≤ (s - 1) / 2 := by
        rw [← Real.rpow_le_rpow_iff (Real.rpow_nonneg (by positivity) _) (by linarith)
            (by linarith : 0 < p - 1),
          ← Real.rpow_mul (by positivity), one_div_mul_cancel (by linarith), Real.rpow_one]
        have hmean := (rpow_mean_bounds hp hp2 hs_gt).2
        have hratio : (s - 1) / (s + 1) ≤ ((s - 1) / (s + 1)) ^ (p - 1) := by
          have h := Real.rpow_le_rpow_of_exponent_ge (x := (s - 1) / (s + 1)) (by positivity)
            ((div_le_one hsp1).mpr (by linarith)) (by linarith : p - 1 ≤ 1)
          rwa [Real.rpow_one] at h
        have hdiv : ((s - 1) / (s + 1)) ^ (p - 1) * ((s + 1) / 2) ^ (p - 1) =
            ((s - 1) / 2) ^ (p - 1) := by
          rw [← Real.mul_rpow (by positivity) (by positivity)]; congr 1; field_simp [hsp1.ne']
        calc A / p = ((s - 1) / (s + 1)) * ((s ^ p - 1) / (p * (s - 1))) := by
              dsimp only [A]
              field_simp [hsp1.ne', (by linarith : s - 1 ≠ 0), (by linarith : p ≠ 0)]
          _ ≤ ((s - 1) / (s + 1)) * ((s + 1) / 2) ^ (p - 1) :=
              mul_le_mul_of_nonneg_left hmean (by positivity)
          _ ≤ ((s - 1) / (s + 1)) ^ (p - 1) * ((s + 1) / 2) ^ (p - 1) :=
              mul_le_mul_of_nonneg_right hratio (Real.rpow_nonneg (by positivity) _)
          _ = ((s - 1) / 2) ^ (p - 1) := hdiv
      have hF_low := young_affine_rpow_lower hpq hA (B := s - 1) (u := lam * (s + 1) - 1) hu₀_le
      have hF_rew : 2 ^ (q - 1) * (A * (s - 1) / p) =
          2 ^ (q - 1) * (s ^ p - 1) * (s - 1) / (p * (s + 1)) := by
        dsimp only [A]; field_simp [hsp1.ne', (by linarith : p ≠ 0)]
      have hF_rhs : 2 ^ q * |lam * (s + 1) - 1| ^ p +
          2 ^ (q - 1) * A * (s - 1 - 2 * (lam * (s + 1) - 1)) =
          2 ^ q * |lam * (s + 1) - 1| ^ p + 2 ^ (q - 1) * (1 - 2 * lam) * (s ^ p - 1) := by
        dsimp only [A]; field_simp [hsp1.ne']; ring
      rw [hF_rew, hF_rhs] at hF_low
      exact hF_low

/-- Case 2 (`s ≤ -1`) of the inhomogeneous scalar Mazur–Duality inequality (Appendix A):
for `1 < p ≤ 2`, Hölder conjugate `q`, `s ≤ -1`, and `lam ∈ [0, 1]`,
`|signedPower p s - 1| ^ q ≤
2 ^ q * |lam * (s + 1) - 1| ^ p + 2 ^ (q - 1) * (1 - 2 * lam) * (|s| ^ p - 1)`. -/
theorem scalar_mazur_ineq_le_neg_one {p q s lam : ℝ} (hp : 1 < p) (hp2 : p ≤ 2)
    (hpq : Real.HolderConjugate p q) (hs : s ≤ -1) (hlam : lam ∈ Icc (0 : ℝ) 1) :
    |signedPower p s - 1| ^ q ≤
      2 ^ q * |lam * (s + 1) - 1| ^ p + 2 ^ (q - 1) * (1 - 2 * lam) * (|s| ^ p - 1) := by
  set r : ℝ := -s
  have hr : 1 ≤ r := by linarith
  have hs_neg : s < 0 := by linarith
  have h1 : |signedPower p s - 1| = r ^ (p - 1) + 1 := by
    have hrp_pos : 0 < r ^ (p - 1) := Real.rpow_pos_of_pos (by linarith) _
    rw [signedPower_of_neg p hs_neg, abs_of_neg (by linarith)]
    ring
  have h2 : |lam * (s + 1) - 1| = 1 + lam * (r - 1) := by
    have hnonneg : 0 ≤ 1 + lam * (r - 1) := by nlinarith [hlam.1]
    rw [show lam * (s + 1) - 1 = -(1 + lam * (r - 1)) from by dsimp only [r]; ring,
      abs_neg, abs_of_nonneg hnonneg]
  have h3 : |s| = r := abs_of_neg hs_neg
  rw [h1, h2, h3]
  rcases hr.eq_or_lt with hr1 | hr_gt
  · rw [← hr1]; norm_num [Real.one_rpow]
  · have hrp_gt : 1 < r ^ p := Real.one_lt_rpow hr_gt (by linarith)
    set A : ℝ := (r ^ p - 1) / (r - 1)
    have hA : 0 < A := by positivity
    have hv₀_le : (A / p) ^ (1 / (p - 1)) ≤ (r + 1) / 2 := by
      have hv₀_pos : 0 < (A / p) ^ (1 / (p - 1)) := Real.rpow_pos_of_pos (by positivity) _
      rw [← Real.rpow_le_rpow_iff hv₀_pos.le (by linarith) (by linarith : 0 < p - 1),
        ← Real.rpow_mul (by positivity), one_div_mul_cancel (by linarith), Real.rpow_one]
      have hdiv_eq : A / p = (r ^ p - 1) / (p * (r - 1)) := by
        dsimp only [A]; field_simp [(by linarith : r - 1 ≠ 0), (by linarith : p ≠ 0)]
      rw [hdiv_eq]
      exact (rpow_mean_bounds hp hp2 hr_gt).2
    set v : ℝ := 1 + lam * (r - 1)
    have hF_mid := young_affine_rpow_lower hpq hA (u := v) hv₀_le
    have hF_rew : 2 ^ (q - 1) * (A * (r + 1) / p) =
        2 ^ (q - 1) * ((r ^ p - 1) / (p * (r - 1))) * (r + 1) := by
      dsimp only [A]; field_simp [(by linarith : r - 1 ≠ 0), (by linarith : p ≠ 0)]
    have hF_rhs : 2 ^ q * |v| ^ p + 2 ^ (q - 1) * A * (r + 1 - 2 * v) =
        2 ^ q * v ^ p + 2 ^ (q - 1) * (1 - 2 * lam) * (r ^ p - 1) := by
      rw [abs_of_nonneg (by dsimp only [v]; nlinarith [hlam.1])]
      dsimp only [A, v]; field_simp [(by linarith : r - 1 ≠ 0)]; ring
    rw [hF_rew, hF_rhs] at hF_mid
    have hhh := (rpow_mean_bounds hp hp2 hr_gt).1
    have hF_low : 2 ^ (q - 2) * (1 + r ^ (p - 1)) * (r + 1) ≤
        2 ^ q * v ^ p + 2 ^ (q - 1) * (1 - 2 * lam) * (r ^ p - 1) := by
      have h2pow : (2 : ℝ) ^ (q - 1) * ((1 + r ^ (p - 1)) / 2) =
          2 ^ (q - 2) * (1 + r ^ (p - 1)) := by
        conv_lhs => rw [show q - 1 = (q - 2) + 1 by ring, Real.rpow_add zero_lt_two (q - 2) 1,
          Real.rpow_one]
        ring
      calc 2 ^ (q - 2) * (1 + r ^ (p - 1)) * (r + 1)
          = 2 ^ (q - 1) * ((1 + r ^ (p - 1)) / 2) * (r + 1) := by rw [h2pow]
        _ ≤ 2 ^ (q - 1) * ((r ^ p - 1) / (p * (r - 1))) * (r + 1) := by gcongr
        _ ≤ 2 ^ q * v ^ p + 2 ^ (q - 1) * (1 - 2 * lam) * (r ^ p - 1) := hF_mid
    have hhold := one_add_rpow_le (by linarith : 0 ≤ r) (by linarith : 0 ≤ p - 1)
      (by linarith : p - 1 ≤ 1)
    have h2q : 2 ≤ q := (two_le_conj_and_div_le hp hp2 hpq).1
    have hpow_q1 : (1 + r ^ (p - 1)) ^ (q - 1) ≤ 2 ^ (q - 2) * (r + 1) := by
      have h1 := Real.rpow_le_rpow (by positivity) hhold (by linarith : 0 ≤ q - 1)
      rw [Real.mul_rpow (Real.rpow_nonneg zero_le_two _) (Real.rpow_nonneg (by linarith) _),
        ← Real.rpow_mul zero_le_two, ← Real.rpow_mul (by linarith),
        show (1 - (p - 1)) * (q - 1) = q - 2 by linear_combination -hpq.mul_eq_add,
        show (p - 1) * (q - 1) = 1 by linear_combination hpq.mul_eq_add,
        Real.rpow_one, add_comm 1 r] at h1
      exact h1
    have hfinal : (r ^ (p - 1) + 1) ^ q ≤ 2 ^ (q - 2) * (1 + r ^ (p - 1)) * (r + 1) := by
      have hpos : 0 < 1 + r ^ (p - 1) := by positivity
      calc (r ^ (p - 1) + 1) ^ q
          = (1 + r ^ (p - 1)) * (1 + r ^ (p - 1)) ^ (q - 1) := by
            conv_lhs => rw [add_comm (r ^ (p - 1)) 1, show q = 1 + (q - 1) by ring,
              Real.rpow_add hpos 1 (q - 1), Real.rpow_one]
        _ ≤ (1 + r ^ (p - 1)) * (2 ^ (q - 2) * (r + 1)) :=
            mul_le_mul_of_nonneg_left hpow_q1 hpos.le
        _ = 2 ^ (q - 2) * (1 + r ^ (p - 1)) * (r + 1) := by ring
    exact hfinal.trans hF_low

private lemma scalar_mazur_ineq_zero_right {p q lam : ℝ} (hp : 1 < p) (hp2 : p ≤ 2)
    (hpq : Real.HolderConjugate p q) (hlam : lam ∈ Icc (0 : ℝ) 1) (s : ℝ) :
    |signedPower p s - signedPower p 0| ^ q ≤
      2 ^ q * |lam * s - (1 - lam) * 0| ^ p +
        2 ^ (q - 1) * (1 - lam - lam) * (|s| ^ p - |0| ^ p) := by
  simp only [signedPower_zero, sub_zero, mul_zero, abs_zero, Real.zero_rpow hpq.ne_zero]
  rw [abs_signedPower_rpow_conj hpq s, abs_mul, abs_of_nonneg hlam.1,
    Real.mul_rpow hlam.1 (abs_nonneg s)]
  have hsp_nonneg : 0 ≤ |s| ^ p := Real.rpow_nonneg (abs_nonneg s) p
  suffices hcoeff : 1 ≤ 2 ^ q * lam ^ p + 2 ^ (q - 1) * (1 - 2 * lam) by
    calc |s| ^ p = 1 * |s| ^ p := (one_mul _).symm
      _ ≤ (2 ^ q * lam ^ p + 2 ^ (q - 1) * (1 - 2 * lam)) * |s| ^ p :=
          mul_le_mul_of_nonneg_right hcoeff hsp_nonneg
      _ = 2 ^ q * (lam ^ p * |s| ^ p) + 2 ^ (q - 1) * (1 - lam - lam) * |s| ^ p := by ring
  have h2q : 2 ≤ q := (two_le_conj_and_div_le hp hp2 hpq).1
  have h2qp : 1 ≤ (2 : ℝ) ^ (q - p) := Real.one_le_rpow one_le_two (by linarith)
  have h2q1 : 2 ≤ (2 : ℝ) ^ (q - 1) := by
    have h := Real.rpow_le_rpow_of_exponent_le one_le_two (by linarith : (1 : ℝ) ≤ q - 1)
    rwa [Real.rpow_one] at h
  rcases le_or_gt lam (1 / 2) with hle | hgt
  · set θ : ℝ := 1 - 2 * lam
    have hθ0 : 0 ≤ θ := by dsimp only [θ]; linarith
    have hθ1 : θ ≤ 1 := by dsimp only [θ]; linarith [hlam.1]
    have hlam_eq : lam = (1 - θ) / 2 := by dsimp only [θ]; ring
    rw [hlam_eq, Real.div_rpow (by linarith) zero_le_two]
    have hpow_eq : 2 ^ q * ((1 - θ) ^ p / 2 ^ p) = 2 ^ (q - p) * (1 - θ) ^ p := by
      rw [show q - p = q + -p by ring, Real.rpow_add zero_lt_two q (-p),
        Real.rpow_neg zero_le_two]
      ring
    rw [hpow_eq]
    rcases hθ1.eq_or_lt with hθ_eq | hθ1_lt
    · rw [hθ_eq]
      simp only [sub_self, Real.zero_rpow (by linarith : p ≠ 0), mul_zero, zero_add, mul_one]
      linarith
    · have hsq : (1 - θ) ^ (2 : ℝ) ≤ (1 - θ) ^ p :=
        Real.rpow_le_rpow_of_exponent_ge (x := 1 - θ) (by linarith) (by linarith) hp2
      rw [Real.rpow_two] at hsq
      have h1 : (1 - θ) ^ p ≤ 2 ^ (q - p) * (1 - θ) ^ p :=
        le_mul_of_one_le_left (Real.rpow_nonneg (by linarith) p) h2qp
      have h2 : 2 * θ ≤ 2 ^ (q - 1) * θ := mul_le_mul_of_nonneg_right h2q1 hθ0
      nlinarith
  · set θ : ℝ := 2 * lam - 1
    have hθ0 : 0 ≤ θ := by dsimp only [θ]; linarith
    have hlam_eq : lam = (1 + θ) / 2 := by dsimp only [θ]; ring
    rw [hlam_eq, Real.div_rpow (by linarith) zero_le_two]
    have hpow_eq : 2 ^ q * ((1 + θ) ^ p / 2 ^ p) = 2 ^ (q - 1) * (2 ^ (1 - p) * (1 + θ) ^ p) := by
      have h1 : (2 : ℝ) ^ q = 2 ^ (q - 1) * 2 ^ p * 2 ^ (1 - p) := by
        rw [← Real.rpow_add zero_lt_two, ← Real.rpow_add zero_lt_two,
          show q - 1 + p + (1 - p) = q by ring]
      rw [h1]; field_simp [(Real.rpow_pos_of_pos zero_lt_two p).ne']
    rw [hpow_eq, show 1 - 2 * ((1 + θ) / 2) = -θ by ring]
    have hbern : 1 + p * θ ≤ (1 + θ) ^ p :=
      one_add_mul_self_le_rpow_one_add (by linarith) hp.le
    have hp2_ge : 1 ≤ p * 2 ^ (1 - p) := by
      have h2p1 : (2 : ℝ) ^ (p - 1) ≤ p := by
        have h := rpow_one_add_le_one_add_mul_self (s := (1 : ℝ)) (by norm_num)
          (by linarith : 0 ≤ p - 1) (by linarith : p - 1 ≤ 1)
        norm_num at h; linarith
      calc (1 : ℝ) = 2 ^ (p - 1) * 2 ^ (1 - p) := by
            rw [← Real.rpow_add zero_lt_two, show p - 1 + (1 - p) = 0 by ring, Real.rpow_zero]
        _ ≤ p * 2 ^ (1 - p) := mul_le_mul_of_nonneg_right h2p1 (Real.rpow_nonneg zero_le_two _)
    have hinner : 2 ^ (1 - p) ≤ 2 ^ (1 - p) * (1 + θ) ^ p - θ := by
      have hmul : 2 ^ (1 - p) * (1 + p * θ) ≤ 2 ^ (1 - p) * (1 + θ) ^ p :=
        mul_le_mul_of_nonneg_left hbern (Real.rpow_nonneg zero_le_two _)
      have hlin : 2 ^ (1 - p) * (1 + p * θ) - θ = 2 ^ (1 - p) + (p * 2 ^ (1 - p) - 1) * θ := by
        ring
      nlinarith
    have htot : 2 ^ (q - 1) * 2 ^ (1 - p) ≤
        2 ^ (q - 1) * (2 ^ (1 - p) * (1 + θ) ^ p) + 2 ^ (q - 1) * (-θ) := by
      have hmul := mul_le_mul_of_nonneg_left hinner (Real.rpow_nonneg zero_le_two (q - 1))
      linarith
    have h2qp' : (2 : ℝ) ^ (q - 1) * 2 ^ (1 - p) = 2 ^ (q - p) := by
      rw [← Real.rpow_add zero_lt_two, show q - 1 + (1 - p) = q - p by ring]
    linarith

private lemma scalar_mazur_ineq_of_le_abs {p q lam mu s t : ℝ} (hp : 1 < p) (hp2 : p ≤ 2)
    (hpq : Real.HolderConjugate p q) (hlam : 0 ≤ lam) (hmu : 0 ≤ mu) (hsum : lam + mu = 1)
    (hst : |t| ≤ |s|) :
    |signedPower p s - signedPower p t| ^ q ≤
      2 ^ q * |lam * s - mu * t| ^ p + 2 ^ (q - 1) * (mu - lam) * (|s| ^ p - |t| ^ p) := by
  have hmu_eq : mu = 1 - lam := by linarith
  have hlam_mem : lam ∈ Icc (0 : ℝ) 1 := ⟨hlam, by linarith⟩
  rw [hmu_eq]
  by_cases ht : t = 0
  · subst ht; exact scalar_mazur_ineq_zero_right hp hp2 hpq hlam_mem s
  · suffices hpos_t : ∀ s' t' : ℝ, 0 < t' → t' ≤ |s'| →
        |signedPower p s' - signedPower p t'| ^ q ≤
          2 ^ q * |lam * s' - (1 - lam) * t'| ^ p +
            2 ^ (q - 1) * (1 - lam - lam) * (|s'| ^ p - |t'| ^ p) by
      rcases lt_trichotomy t 0 with ht_neg | rfl | ht_pos
      · have hle_neg : -t ≤ |-s| := by rw [abs_neg, ← abs_of_neg ht_neg]; exact hst
        have hneg := hpos_t (-s) (-t) (neg_pos.mpr ht_neg) hle_neg
        simpa only [signedPower_neg, abs_neg, mul_neg, sub_neg_eq_add,
          show -signedPower p s - -signedPower p t = -(signedPower p s - signedPower p t) by ring,
          show -(lam * s) + (1 - lam) * t = -(lam * s - (1 - lam) * t) by ring] using hneg
      · exact absurd rfl ht
      · exact hpos_t s t ht_pos (by rwa [abs_of_pos ht_pos] at hst)
    intro s' t' ht'_pos hts'
    have hdiv_ge : 1 ≤ |s' / t'| := by
      rw [abs_div, abs_of_pos ht'_pos, one_le_div ht'_pos]; exact hts'
    have hbase : |signedPower p (s' / t') - 1| ^ q ≤
        2 ^ q * |lam * (s' / t' + 1) - 1| ^ p +
          2 ^ (q - 1) * (1 - 2 * lam) * (|s' / t'| ^ p - 1) := by
      rcases le_abs.mp hdiv_ge with hge1 | hle_neg1
      · exact scalar_mazur_ineq_ge_one hp hp2 hpq hge1 hlam_mem
      · exact scalar_mazur_ineq_le_neg_one hp hp2 hpq (by linarith) hlam_mem
    have htp_pos : 0 < t' ^ p := Real.rpow_pos_of_pos ht'_pos p
    have hmul := mul_le_mul_of_nonneg_left hbase htp_pos.le
    have hlhs : t' ^ p * |signedPower p (s' / t') - 1| ^ q =
        |signedPower p s' - signedPower p t'| ^ q := by
      rw [signedPower_div_of_pos p s' ht'_pos, signedPower_of_pos p ht'_pos]
      have htp_eq : t' ^ p = (t' ^ (p - 1)) ^ q := by
        rw [← Real.rpow_mul ht'_pos.le, hpq.sub_one_mul_conj]
      have hc_pos : 0 < t' ^ (p - 1) := Real.rpow_pos_of_pos ht'_pos _
      rw [htp_eq, ← Real.mul_rpow hc_pos.le (abs_nonneg _), ← abs_of_pos hc_pos, ← abs_mul,
        abs_of_pos hc_pos]
      congr 2; field_simp [hc_pos.ne']
    have hrhs1 : t' ^ p * (2 ^ q * |lam * (s' / t' + 1) - 1| ^ p) =
        2 ^ q * |lam * s' - (1 - lam) * t'| ^ p := by
      have hscale : t' ^ p * |lam * (s' / t' + 1) - 1| ^ p =
          |lam * s' - (1 - lam) * t'| ^ p := by
        rw [← Real.mul_rpow ht'_pos.le (abs_nonneg _), ← abs_of_pos ht'_pos, ← abs_mul,
          abs_of_pos ht'_pos]
        congr 2; field_simp [ht'_pos.ne']; ring
      calc t' ^ p * (2 ^ q * |lam * (s' / t' + 1) - 1| ^ p)
          = 2 ^ q * (t' ^ p * |lam * (s' / t' + 1) - 1| ^ p) := by ring
        _ = 2 ^ q * |lam * s' - (1 - lam) * t'| ^ p := by rw [hscale]
    have hrhs2 : t' ^ p * (2 ^ (q - 1) * (1 - 2 * lam) * (|s' / t'| ^ p - 1)) =
        2 ^ (q - 1) * (1 - lam - lam) * (|s'| ^ p - |t'| ^ p) := by
      rw [abs_div, abs_of_pos ht'_pos, Real.div_rpow (abs_nonneg s') ht'_pos.le]
      have hsub_eq : t' ^ p * (|s'| ^ p / t' ^ p - 1) = |s'| ^ p - t' ^ p := by
        rw [mul_sub, mul_div_cancel₀ _ htp_pos.ne', mul_one]
      calc t' ^ p * (2 ^ (q - 1) * (1 - 2 * lam) * (|s'| ^ p / t' ^ p - 1))
          = 2 ^ (q - 1) * (1 - 2 * lam) * (t' ^ p * (|s'| ^ p / t' ^ p - 1)) := by ring
        _ = 2 ^ (q - 1) * (1 - lam - lam) * (|s'| ^ p - t' ^ p) := by rw [hsub_eq]; ring
    rw [hlhs, mul_add, hrhs1, hrhs2] at hmul
    exact hmul

/-- Homogeneous scalar Mazur–Duality inequality (Appendix A): for `1 < p ≤ 2`, Hölder conjugate `q`,
nonnegative `lam, mu` with `lam + mu = 1`, and any `s, t : ℝ`,
`|signedPower p s - signedPower p t| ^ q ≤
2 ^ q * |lam * s - mu * t| ^ p + 2 ^ (q - 1) * (mu - lam) * (|s| ^ p - |t| ^ p)`. -/
theorem scalar_mazur_ineq {p q lam mu s t : ℝ} (hp : 1 < p) (hp2 : p ≤ 2)
    (hpq : Real.HolderConjugate p q) (hlam : 0 ≤ lam) (hmu : 0 ≤ mu) (hsum : lam + mu = 1) :
    |signedPower p s - signedPower p t| ^ q ≤
      2 ^ q * |lam * s - mu * t| ^ p + 2 ^ (q - 1) * (mu - lam) * (|s| ^ p - |t| ^ p) := by
  rcases le_total |t| |s| with hst | hts
  · exact scalar_mazur_ineq_of_le_abs hp hp2 hpq hlam hmu hsum hst
  · have hswap := scalar_mazur_ineq_of_le_abs hp hp2 hpq hmu hlam (by linarith) hts
    rw [abs_sub_comm (signedPower p t) (signedPower p s),
      abs_sub_comm (mu * t) (lam * s)] at hswap
    have hrhs : 2 ^ q * |lam * s - mu * t| ^ p + 2 ^ (q - 1) * (lam - mu) * (|t| ^ p - |s| ^ p) =
        2 ^ q * |lam * s - mu * t| ^ p + 2 ^ (q - 1) * (mu - lam) * (|s| ^ p - |t| ^ p) := by
      ring
    linarith

end ScalarInequalities

end Papers.arxiv_2608_24081
