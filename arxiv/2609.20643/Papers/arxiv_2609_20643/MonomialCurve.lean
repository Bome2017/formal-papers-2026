module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vicente Vergara, "Normal-Direction Energy
   and Fourier Restriction for Convex Planar Curves", arXiv:2609.20643,
   https://arxiv.org/abs/2609.20643. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2609_20643/README.md.
-/

public import Papers.arxiv_2609_20643.Defs

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Monomial Curve Realization, Normals, and Transverse Geometry

This module formalizes Section 4.1, Lemma `lem:tau-midpoint-max`, and the unit-speed
`ConvexPlanarCurve` realization of $\Gamma_k = \{(t, t^k) : t \in [0, 1]\}$ ($k \ge 3$ real)
from `40_monomial_RGM-EN.tex` of `arXiv:2609.20643`.

## Main declarations

- `monomialNormal_eq_normalVec`, `injOn_monomialNormal`, `normal_param_monomial`:
  normal--parameter comparison (Lemma `lem:normal-param-monomial`).
- `qPhi_monomial_asymp`: monomial transverse geometry (Lemma `lem:q-monomial`).
- `monomialEll_mul_monomialTau`, `monomialTau_midpoint_asymp`: scale product identity and
  midpoint comparison (Equation `eq:ell-tau-product`, Lemma `lem:tau-midpoint-max`).
- `monomialArcLen`, `monomialParamOfArcLen`, `monomialCurve`, `liftMonomialFn`:
  unit-speed $C^2$ realization of $\Gamma_k$ as a `ConvexPlanarCurve`.
- `monomialCurve_extensionOp_eq`, `monomialCurve_pushforward_eq`:
  exact operator and pushforward measure bridges between `monomialCurve` and the monomial model.

## Source correspondence

- `40_monomial_RGM-EN.tex`.

## Formalization Notes

None.
-/

public section

open scoped Real ENNReal NNReal Topology InnerProductSpace
open MeasureTheory Set Filter

namespace Papers.arxiv_2609_20643

/-! ### 1. Power Derivatives, Normal--Parameter Comparison, and Transverse Geometry -/

/-- For any real exponent `p > 1` and `t ≥ 0`, `x ↦ x ^ p` has derivative `p * t ^ (p - 1)` at
`t` (including at `t = 0`). -/
private lemma hasDerivAt_rpow_const_of_nonneg {p t : ℝ} (hp : 1 < p) (ht : 0 ≤ t) :
    HasDerivAt (fun x : ℝ ↦ x ^ p) (p * t ^ (p - 1)) t := by
  rcases eq_or_lt_of_le ht with rfl | hpos
  · have hp0 : p ≠ 0 := by linarith
    have hp1 : p - 1 ≠ 0 := by linarith
    rw [Real.zero_rpow hp1, mul_zero, hasDerivAt_iff_tendsto_slope_zero]
    rw [Metric.tendsto_nhds]
    intro ε hε
    have hpow_lim : Tendsto (fun x : ℝ ↦ |x| ^ (p - 1)) (𝓝[≠] 0) (𝓝 0) := by
      have hcont : Continuous (fun x : ℝ ↦ |x| ^ (p - 1)) :=
        continuous_abs.rpow_const (fun _ ↦ Or.inr (by linarith))
      simpa [Real.zero_rpow hp1] using
        (hcont.continuousAt (x := 0)).tendsto.mono_left nhdsWithin_le_nhds
    filter_upwards [hpow_lim (Metric.ball_mem_nhds 0 hε), self_mem_nhdsWithin] with x hx hxne
    rw [Set.mem_preimage, Metric.mem_ball, Real.dist_eq, sub_zero,
      abs_of_nonneg (Real.rpow_nonneg (abs_nonneg x) _)] at hx
    rw [Real.dist_eq, sub_zero, Real.zero_rpow hp0, zero_add, sub_zero, smul_eq_mul, abs_mul,
      abs_inv]
    have habs_rpow : |x ^ p| ≤ |x| ^ p := by
      rcases lt_trichotomy x 0 with hneg | rfl | hpos'
      · rw [Real.rpow_def_of_neg hneg, abs_mul, abs_of_pos (Real.exp_pos _),
          ← Real.log_abs, ← Real.rpow_def_of_pos (abs_pos.mpr hneg.ne)]
        exact mul_le_of_le_one_right (Real.rpow_nonneg (abs_nonneg x) p) (Real.abs_cos_le_one _)
      · simp [Real.zero_rpow hp0]
      · rw [abs_of_pos hpos', abs_of_nonneg (Real.rpow_nonneg hpos'.le p)]
    have hxabs : 0 < |x| := abs_pos.mpr hxne
    have hmul : |x|⁻¹ * |x| ^ p = |x| ^ (p - 1) := by
      rw [Real.rpow_sub hxabs, Real.rpow_one, div_eq_inv_mul]
    exact lt_of_le_of_lt (by rw [← hmul]; gcongr) hx
  · exact Real.hasDerivAt_rpow_const (Or.inl hpos.ne')

/-- For `p > 1` and `0 ≤ a ≤ b`, `b ^ p - a ^ p` is comparable to `(b - a) * b ^ (p - 1)`. -/
lemma rpow_sub_rpow_bounds {p a b : ℝ} (hp : 1 < p) (ha : 0 ≤ a) (hab : a ≤ b) :
    (b - a) * b ^ (p - 1) ≤ b ^ p - a ^ p ∧
      b ^ p - a ^ p ≤ p * (b - a) * b ^ (p - 1) := by
  have hb : 0 ≤ b := ha.trans hab
  constructor
  · have h1 : a ^ p ≤ a * b ^ (p - 1) := by
      rcases eq_or_lt_of_le ha with rfl | hapos
      · rw [Real.zero_rpow (by linarith), zero_mul]
      · have hsplit : a ^ p = a * a ^ (p - 1) := by
          rw [← Real.rpow_one_add' ha (by linarith : (1 : ℝ) + (p - 1) ≠ 0)]
          congr 1; ring
        rw [hsplit]
        exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow ha hab (by linarith)) ha
    have hb_split : b ^ p = b * b ^ (p - 1) := by
      rcases eq_or_lt_of_le hb with rfl | hbpos
      · rw [Real.zero_rpow (by linarith), zero_mul]
      · rw [← Real.rpow_one_add' hb (by linarith : (1 : ℝ) + (p - 1) ≠ 0)]
        congr 1; ring
    linarith
  · rcases eq_or_lt_of_le hab with rfl | hlt
    · simp
    · have hcont : ContinuousOn (fun x : ℝ ↦ x ^ p) (Set.Icc a b) :=
        (continuous_id.rpow_const (fun _ ↦ Or.inr (by linarith))).continuousOn
      have hdiff : ∀ x ∈ Set.Ioo a b,
          HasDerivAt (fun t : ℝ ↦ t ^ p) (p * x ^ (p - 1)) x := fun x hx ↦
        hasDerivAt_rpow_const_of_nonneg hp (ha.trans hx.1.le)
      obtain ⟨c, hc, hmv⟩ := exists_hasDerivAt_eq_slope (fun x : ℝ ↦ x ^ p)
        (fun x ↦ p * x ^ (p - 1)) hlt hcont hdiff
      have hdiff_eq : b ^ p - a ^ p = p * c ^ (p - 1) * (b - a) := by
        have hba : b - a ≠ 0 := sub_ne_zero.mpr hlt.ne'
        rw [eq_div_iff hba] at hmv
        linarith
      rw [hdiff_eq]
      have hcp : c ^ (p - 1) ≤ b ^ (p - 1) :=
        Real.rpow_le_rpow (ha.trans hc.1.le) hc.2.le (by linarith)
      have hnn : 0 ≤ p * (b - a) := by positivity
      nlinarith

/-- Mean value bounds for `Real.arctan` on `[0, k]` when `k ≥ 0`. -/
lemma abs_arctan_sub_bounds {k a b : ℝ} (hk : 0 ≤ k)
    (ha : a ∈ Set.Icc 0 k) (hb : b ∈ Set.Icc 0 k) :
    |a - b| / (1 + k ^ 2) ≤ |Real.arctan a - Real.arctan b| ∧
      |Real.arctan a - Real.arctan b| ≤ |a - b| := by
  have hordered : ∀ {x y : ℝ}, 0 ≤ x → x ≤ y → y ≤ k →
      (y - x) / (1 + k ^ 2) ≤ Real.arctan y - Real.arctan x ∧
        Real.arctan y - Real.arctan x ≤ y - x := by
    intro x y hx hxy hyk
    rcases eq_or_lt_of_le hxy with rfl | hlt
    · simp
    · obtain ⟨c, hc, hmv⟩ := exists_hasDerivAt_eq_slope Real.arctan (fun t ↦ 1 / (1 + t ^ 2)) hlt
        Real.continuous_arctan.continuousOn (fun t _ ↦ Real.hasDerivAt_arctan t)
      have hsub : Real.arctan y - Real.arctan x = (1 + c ^ 2)⁻¹ * (y - x) := by
        have hne : y - x ≠ 0 := sub_ne_zero.mpr hlt.ne'
        rw [one_div, eq_div_iff hne] at hmv
        exact hmv.symm
      rw [hsub]
      have hc0 : 0 ≤ c := hx.trans hc.1.le
      have hck : c ≤ k := hc.2.le.trans hyk
      have hden1 : 1 ≤ 1 + c ^ 2 := by nlinarith
      have hden2 : 1 + c ^ 2 ≤ 1 + k ^ 2 := by nlinarith
      have hpos1 : 0 < 1 + c ^ 2 := by positivity
      have hpos2 : 0 < 1 + k ^ 2 := by positivity
      constructor
      · rw [div_eq_inv_mul]
        exact mul_le_mul_of_nonneg_right (inv_anti₀ hpos1 hden2) (sub_nonneg.mpr hxy)
      · calc (1 + c ^ 2)⁻¹ * (y - x) ≤ 1 * (y - x) :=
              mul_le_mul_of_nonneg_right (inv_le_one_of_one_le₀ hden1) (sub_nonneg.mpr hxy)
          _ = y - x := one_mul _
  rcases le_total a b with hab | hba
  · have h := hordered ha.1 hab hb.2
    have harc : Real.arctan a ≤ Real.arctan b := Real.arctan_strictMono.monotone hab
    rw [abs_sub_comm a b, abs_sub_comm (Real.arctan a) (Real.arctan b),
      abs_of_nonneg (sub_nonneg.mpr hab), abs_of_nonneg (sub_nonneg.mpr harc)]
    exact h
  · have h := hordered hb.1 hba ha.2
    have harc : Real.arctan b ≤ Real.arctan a := Real.arctan_strictMono.monotone hba
    rw [abs_of_nonneg (sub_nonneg.mpr hba), abs_of_nonneg (sub_nonneg.mpr harc)]
    exact h

/-- For `k ≥ 1` and `t ≥ 0`, `monomialSpeed k t` equals `√(1 + (k * t ^ (k - 1)) ^ 2)`. -/
lemma monomialSpeed_eq_sqrt {k t : ℝ} (ht : 0 ≤ t) :
    monomialSpeed k t = Real.sqrt (1 + (k * t ^ (k - 1)) ^ 2) := by
  rw [monomialSpeed_def]
  congr 2
  rw [mul_pow, ← Real.rpow_natCast (t ^ (k - 1)) 2, ← Real.rpow_mul ht]
  congr 2
  ring

/-- Unit normal identity $\mathcal{N}_k(t) = (-\sin\vartheta(t), \cos\vartheta(t))$ with
$\vartheta(t) = \arctan(k t^{k - 1})$. -/
lemma monomialNormal_eq_normalVec {k t : ℝ} (ht : 0 ≤ t) :
    monomialNormal k t = normalVec (Real.arctan (k * t ^ (k - 1))) := by
  rw [monomialNormal_def, normalVec_def, Real.sin_arctan, Real.cos_arctan,
    monomialSpeed_eq_sqrt ht]
  congr 1
  ring

/-- Injectivity of the monomial Gauss map $\mathcal{N}_k$ on $[0, 1]$ for $k > 1$. -/
lemma injOn_monomialNormal {k : ℝ} (hk : 1 < k) :
    Set.InjOn (monomialNormal k) (Set.Icc 0 1) := by
  intro u hu v hv heq
  rw [monomialNormal_eq_normalVec hu.1, monomialNormal_eq_normalVec hv.1] at heq
  set θ₁ := Real.arctan (k * u ^ (k - 1))
  set θ₂ := Real.arctan (k * v ^ (k - 1))
  have hk0 : 0 ≤ k := by linarith
  have hθ₁ : 0 ≤ θ₁ ∧ θ₁ < Real.pi / 2 :=
    ⟨Real.arctan_nonneg.mpr (mul_nonneg hk0 (Real.rpow_nonneg hu.1 _)),
      Real.arctan_lt_pi_div_two _⟩
  have hθ₂ : 0 ≤ θ₂ ∧ θ₂ < Real.pi / 2 :=
    ⟨Real.arctan_nonneg.mpr (mul_nonneg hk0 (Real.rpow_nonneg hv.1 _)),
      Real.arctan_lt_pi_div_two _⟩
  have hdiff : |θ₁ - θ₂| ≤ Real.pi := by
    rw [abs_le]; constructor <;> linarith [Real.pi_pos]
  have hlow := (norm_normalVec_sub_bounds hdiff).1
  rw [heq, sub_self, norm_zero] at hlow
  have hθeq : θ₁ = θ₂ := by
    have h0 : |θ₁ - θ₂| ≤ 0 := by
      by_contra hgt
      push Not at hgt
      have hpos : 0 < 2 / Real.pi * |θ₁ - θ₂| := by positivity
      linarith
    exact sub_eq_zero.mp (abs_nonpos_iff.mp h0)
  have hmul : k * u ^ (k - 1) = k * v ^ (k - 1) := Real.arctan_strictMono.injective hθeq
  have hpow : u ^ (k - 1) = v ^ (k - 1) := mul_left_cancel₀ (by linarith) hmul
  exact (Real.strictMonoOn_rpow_Ici_of_exponent_pos (by linarith : 0 < k - 1)).injOn
    hu.1 hv.1 hpow

/-- Lemma `lem:normal-param-monomial` (Normal--parameter comparison): for real $k \ge 3$ and
$u, v \in [0, 1]$,
$\frac{2k}{\pi(1 + k^2)} |u^{k-1} - v^{k-1}| \le |\mathcal{N}_k(u) - \mathcal{N}_k(v)|
\le k |u^{k-1} - v^{k-1}|$. -/
theorem normal_param_monomial {k u v : ℝ} (hk : 3 ≤ k)
    (hu : u ∈ Set.Icc 0 1) (hv : v ∈ Set.Icc 0 1) :
    (2 * k) / (Real.pi * (1 + k ^ 2)) * |u ^ (k - 1) - v ^ (k - 1)| ≤
        ‖monomialNormal k u - monomialNormal k v‖ ∧
      ‖monomialNormal k u - monomialNormal k v‖ ≤ k * |u ^ (k - 1) - v ^ (k - 1)| := by
  rw [monomialNormal_eq_normalVec hu.1, monomialNormal_eq_normalVec hv.1]
  set a := k * u ^ (k - 1)
  set b := k * v ^ (k - 1)
  have hk0 : 0 ≤ k := by linarith
  have ha : a ∈ Set.Icc 0 k := by
    refine ⟨mul_nonneg hk0 (Real.rpow_nonneg hu.1 _), ?_⟩
    have h1 : u ^ (k - 1) ≤ 1 := Real.rpow_le_one hu.1 hu.2 (by linarith)
    nlinarith
  have hb : b ∈ Set.Icc 0 k := by
    refine ⟨mul_nonneg hk0 (Real.rpow_nonneg hv.1 _), ?_⟩
    have h1 : v ^ (k - 1) ≤ 1 := Real.rpow_le_one hv.1 hv.2 (by linarith)
    nlinarith
  have harc := abs_arctan_sub_bounds hk0 ha hb
  have hθ₁ : 0 ≤ Real.arctan a ∧ Real.arctan a < Real.pi / 2 :=
    ⟨Real.arctan_nonneg.mpr ha.1, Real.arctan_lt_pi_div_two a⟩
  have hθ₂ : 0 ≤ Real.arctan b ∧ Real.arctan b < Real.pi / 2 :=
    ⟨Real.arctan_nonneg.mpr hb.1, Real.arctan_lt_pi_div_two b⟩
  have hdiff : |Real.arctan a - Real.arctan b| ≤ Real.pi := by
    rw [abs_le]; constructor <;> linarith [Real.pi_pos]
  have hnorm := norm_normalVec_sub_bounds hdiff
  have hab_eq : |a - b| = k * |u ^ (k - 1) - v ^ (k - 1)| := by
    change |k * u ^ (k - 1) - k * v ^ (k - 1)| = _
    rw [← mul_sub, abs_mul, abs_of_nonneg hk0]
  constructor
  · calc (2 * k) / (Real.pi * (1 + k ^ 2)) * |u ^ (k - 1) - v ^ (k - 1)|
        = (2 / Real.pi) * (|a - b| / (1 + k ^ 2)) := by
            rw [hab_eq]; field_simp
      _ ≤ (2 / Real.pi) * |Real.arctan a - Real.arctan b| := by
          gcongr; exact harc.1
      _ ≤ ‖normalVec (Real.arctan a) - normalVec (Real.arctan b)‖ := hnorm.1
  · calc ‖normalVec (Real.arctan a) - normalVec (Real.arctan b)‖
        ≤ |Real.arctan a - Real.arctan b| := hnorm.2
      _ ≤ |a - b| := harc.2
      _ = k * |u ^ (k - 1) - v ^ (k - 1)| := hab_eq

/-- Exact derivative of `monomialPhi k` on `[0, ∞)` for `k ≥ 3`. -/
lemma deriv_monomialPhi {k t : ℝ} (hk : 3 ≤ k) (ht : 0 ≤ t) :
    deriv (monomialPhi k) t = k * t ^ (k - 1) := by
  have hfun : monomialPhi k = fun x : ℝ ↦ x ^ k := funext (monomialPhi_def k)
  rw [hfun]
  exact (hasDerivAt_rpow_const_of_nonneg (p := k) (by linarith) ht).deriv

/-- Lemma `lem:q-monomial` (Monomial transverse geometry): for real $k \ge 3$, uniformly for
$0 \le \tilde{t} \le \bar{t} \le 1$, we have
$q_{\phi_k}(\bar{t}, \tilde{t}) \asymp_k \bar{t}^{k - 2} \tilde{t}^2$,
$\partial_{\tilde{t}} q_{\phi_k}(\bar{t}, \tilde{t}) \asymp_k \bar{t}^{k - 2} \tilde{t}$, and
$q_{\phi_k}(\bar{t}, \tilde{t}) \asymp_k
\tilde{t}\,\partial_{\tilde{t}} q_{\phi_k}(\bar{t}, \tilde{t})$. -/
theorem qPhi_monomial_asymp {k : ℝ} (hk : 3 ≤ k) :
    ∃ c₁ c₂ c₃ c₄ c₅ c₆ : ℝ,
      0 < c₁ ∧ 0 < c₂ ∧ 0 < c₃ ∧ 0 < c₄ ∧ 0 < c₅ ∧ 0 < c₆ ∧
      ∀ tBar tTilde : ℝ, 0 ≤ tTilde → tTilde ≤ tBar → tBar ≤ 1 →
        (c₁ * tBar ^ (k - 2) * tTilde ^ 2 ≤ qPhi (monomialPhi k) tBar tTilde ∧
          qPhi (monomialPhi k) tBar tTilde ≤ c₂ * tBar ^ (k - 2) * tTilde ^ 2) ∧
        (c₃ * tBar ^ (k - 2) * tTilde ≤ qPhiDeriv (monomialPhi k) tBar tTilde ∧
          qPhiDeriv (monomialPhi k) tBar tTilde ≤ c₄ * tBar ^ (k - 2) * tTilde) ∧
        (c₅ * tTilde * qPhiDeriv (monomialPhi k) tBar tTilde ≤
            qPhi (monomialPhi k) tBar tTilde ∧
          qPhi (monomialPhi k) tBar tTilde ≤
            c₆ * tTilde * qPhiDeriv (monomialPhi k) tBar tTilde) := by
  have hkpos : 0 < k := by linarith
  have hk1pos : 0 < k - 1 := by linarith
  have hderiv_bounds : ∀ tBar r : ℝ, 0 ≤ r → r ≤ tBar →
      k * (k - 1) * tBar ^ (k - 2) * r ≤ qPhiDeriv (monomialPhi k) tBar r ∧
        qPhiDeriv (monomialPhi k) tBar r ≤
          k * (k - 1) * (2 : ℝ) ^ (k - 1) * tBar ^ (k - 2) * r := by
    intro tBar r hr hrt
    rw [qPhiDeriv_def, deriv_monomialPhi hk (by linarith), deriv_monomialPhi hk (by linarith)]
    rcases eq_or_lt_of_le hr with rfl | hrpos
    · simp
    · have hcont : ContinuousOn (fun x : ℝ ↦ x ^ (k - 1)) (Set.Icc (tBar - r) (tBar + r)) :=
        (continuous_id.rpow_const (fun _ ↦ Or.inr (by linarith))).continuousOn
      have hdiff : ∀ x ∈ Set.Ioo (tBar - r) (tBar + r),
          HasDerivAt (fun t : ℝ ↦ t ^ (k - 1)) ((k - 1) * x ^ (k - 2)) x := by
        intro x hx
        have h := hasDerivAt_rpow_const_of_nonneg (p := k - 1) (t := x)
          (by linarith) (by linarith [hx.1])
        simpa [show k - 1 - 1 = k - 2 by ring] using h
      have hfac : 0 ≤ k * (k - 1) * r := by positivity
      constructor
      · have hle_sub : (tBar - r) ^ (k - 1) ≤ tBar ^ (k - 1) :=
          Real.rpow_le_rpow (by linarith) (by linarith) (by linarith)
        have hcont' : ContinuousOn (fun x : ℝ ↦ x ^ (k - 1)) (Set.Icc tBar (tBar + r)) :=
          hcont.mono (Set.Icc_subset_Icc_left (by linarith))
        have hdiff' : ∀ x ∈ Set.Ioo tBar (tBar + r),
            HasDerivAt (fun t : ℝ ↦ t ^ (k - 1)) ((k - 1) * x ^ (k - 2)) x := fun x hx ↦
          hdiff x ⟨by linarith [hx.1], hx.2⟩
        obtain ⟨c, hc, hmv⟩ := exists_hasDerivAt_eq_slope (fun x : ℝ ↦ x ^ (k - 1))
          (fun x ↦ (k - 1) * x ^ (k - 2)) (by linarith) hcont' hdiff'
        have heq : (tBar + r) ^ (k - 1) - tBar ^ (k - 1) = (k - 1) * c ^ (k - 2) * r := by
          have hne : (tBar + r) - tBar ≠ 0 := by linarith
          rw [eq_div_iff hne] at hmv
          linarith
        have hcp : tBar ^ (k - 2) ≤ c ^ (k - 2) :=
          Real.rpow_le_rpow (by linarith) hc.1.le (by linarith)
        calc k * (k - 1) * tBar ^ (k - 2) * r
            ≤ k * (k - 1) * c ^ (k - 2) * r := by
              have : 0 ≤ k * (k - 1) * r := hfac
              nlinarith
          _ = k * ((tBar + r) ^ (k - 1) - tBar ^ (k - 1)) := by rw [heq]; ring
          _ ≤ k * (tBar + r) ^ (k - 1) - k * (tBar - r) ^ (k - 1) := by nlinarith
      · obtain ⟨c, hc, hmv⟩ := exists_hasDerivAt_eq_slope (fun x : ℝ ↦ x ^ (k - 1))
          (fun x ↦ (k - 1) * x ^ (k - 2)) (by linarith) hcont hdiff
        have heq : (tBar + r) ^ (k - 1) - (tBar - r) ^ (k - 1) =
            (k - 1) * c ^ (k - 2) * (2 * r) := by
          have hne : (tBar + r) - (tBar - r) ≠ 0 := by linarith
          rw [eq_div_iff hne] at hmv
          linarith
        have hcp : c ^ (k - 2) ≤ (2 * tBar) ^ (k - 2) :=
          Real.rpow_le_rpow (by linarith [hc.1]) (by linarith [hc.2]) (by linarith)
        have h2pow : (2 * tBar) ^ (k - 2) * 2 = (2 : ℝ) ^ (k - 1) * tBar ^ (k - 2) := by
          rw [Real.mul_rpow (by norm_num) (by linarith), mul_assoc, mul_comm (tBar ^ (k - 2)) 2,
            ← mul_assoc]
          congr 1
          rw [← Real.rpow_add_one (by norm_num : (2 : ℝ) ≠ 0)]
          congr 1; ring
        calc k * (tBar + r) ^ (k - 1) - k * (tBar - r) ^ (k - 1)
            = k * ((tBar + r) ^ (k - 1) - (tBar - r) ^ (k - 1)) := by ring
          _ = k * (k - 1) * (c ^ (k - 2) * 2) * r := by rw [heq]; ring
          _ ≤ k * (k - 1) * ((2 * tBar) ^ (k - 2) * 2) * r := by nlinarith
          _ = k * (k - 1) * (2 : ℝ) ^ (k - 1) * tBar ^ (k - 2) * r := by rw [h2pow]; ring
  refine ⟨k * (k - 1) / 2, k * (k - 1) * (2 : ℝ) ^ (k - 2),
    k * (k - 1), k * (k - 1) * (2 : ℝ) ^ (k - 1),
    ((2 : ℝ) ^ k)⁻¹, (2 : ℝ) ^ (k - 2),
    by positivity, by positivity, by positivity, by positivity, by positivity, by positivity, ?_⟩
  intro tBar tTilde ht0 htb _
  have hdb := hderiv_bounds tBar tTilde ht0 htb
  have hq_int : qPhi (monomialPhi k) tBar tTilde =
      ∫ r in (0 : ℝ)..tTilde, qPhiDeriv (monomialPhi k) tBar r := by
    let g : ℝ → ℝ := fun r ↦ qPhi (monomialPhi k) tBar r
    have hg0 : g 0 = 0 := by simp [g, qPhi_def, monomialPhi_def]; ring
    have hg_deriv : ∀ r ∈ Set.Icc 0 tTilde, HasDerivAt g (qPhiDeriv (monomialPhi k) tBar r) r := by
      intro r hr
      have h1 : HasDerivAt (fun s : ℝ ↦ (tBar + s) ^ k) (k * (tBar + r) ^ (k - 1)) r := by
        have hadd : HasDerivAt (fun s : ℝ ↦ tBar + s) 1 r := by
          simpa using (hasDerivAt_id r).const_add tBar
        have hcomp := (hasDerivAt_rpow_const_of_nonneg (p := k) (by linarith)
          (by linarith [hr.1])).comp r hadd
        simpa [Function.comp_def] using hcomp
      have h2 : HasDerivAt (fun s : ℝ ↦ (tBar - s) ^ k) (-(k * (tBar - r) ^ (k - 1))) r := by
        have hsub : HasDerivAt (fun s : ℝ ↦ tBar - s) (-1) r := by
          simpa using (hasDerivAt_id r).const_sub tBar
        have hcomp := (hasDerivAt_rpow_const_of_nonneg (p := k) (by linarith)
          (by linarith [hr.2])).comp r hsub
        simpa [Function.comp_def, mul_neg, mul_one] using hcomp
      have hfun : g = fun s : ℝ ↦ (tBar + s) ^ k + (tBar - s) ^ k - 2 * tBar ^ k := by
        ext s; simp [g, qPhi_def, monomialPhi_def]
      rw [hfun, qPhiDeriv_def, deriv_monomialPhi hk (by linarith [hr.1]),
        deriv_monomialPhi hk (by linarith [hr.2])]
      simpa [sub_eq_add_neg] using (h1.add h2).sub_const (2 * tBar ^ k)
    have hcont_d : ContinuousOn (fun r ↦ qPhiDeriv (monomialPhi k) tBar r) (Set.Icc 0 tTilde) := by
      have heq : Set.EqOn (fun r ↦ qPhiDeriv (monomialPhi k) tBar r)
          (fun r ↦ k * (tBar + r) ^ (k - 1) - k * (tBar - r) ^ (k - 1)) (Set.Icc 0 tTilde) := by
        intro r hr
        dsimp only
        rw [qPhiDeriv_def, deriv_monomialPhi hk (by linarith [hr.1]),
          deriv_monomialPhi hk (by linarith [hr.2])]
      refine ContinuousOn.congr ?_ heq
      have hc1 : Continuous (fun r : ℝ ↦ k * (tBar + r) ^ (k - 1)) :=
        continuous_const.mul ((continuous_const.add continuous_id).rpow_const
          (fun _ ↦ Or.inr (by linarith)))
      have hc2 : Continuous (fun r : ℝ ↦ k * (tBar - r) ^ (k - 1)) :=
        continuous_const.mul ((continuous_const.sub continuous_id).rpow_const
          (fun _ ↦ Or.inr (by linarith)))
      exact (hc1.sub hc2).continuousOn
    have hint : IntervalIntegrable (fun r ↦ qPhiDeriv (monomialPhi k) tBar r) volume 0 tTilde := by
      apply ContinuousOn.intervalIntegrable
      rwa [Set.uIcc_of_le ht0]
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun r hr ↦ hg_deriv r (by rwa [Set.uIcc_of_le ht0] at hr)) hint
    simpa [g, hg0] using hftc.symm
  have hq_bounds : k * (k - 1) / 2 * tBar ^ (k - 2) * tTilde ^ 2 ≤
      qPhi (monomialPhi k) tBar tTilde ∧
      qPhi (monomialPhi k) tBar tTilde ≤
        k * (k - 1) * (2 : ℝ) ^ (k - 2) * tBar ^ (k - 2) * tTilde ^ 2 := by
    rw [hq_int]
    have hint_d :
        IntervalIntegrable (fun r ↦ qPhiDeriv (monomialPhi k) tBar r) volume 0 tTilde := by
      have heq : Set.EqOn (fun r ↦ qPhiDeriv (monomialPhi k) tBar r)
          (fun r ↦ k * (tBar + r) ^ (k - 1) - k * (tBar - r) ^ (k - 1)) (Set.Icc 0 tTilde) := by
        intro r hr
        dsimp only
        rw [qPhiDeriv_def, deriv_monomialPhi hk (by linarith [hr.1]),
          deriv_monomialPhi hk (by linarith [hr.2])]
      apply ContinuousOn.intervalIntegrable
      rw [Set.uIcc_of_le ht0]
      exact ((continuous_const.mul ((continuous_const.add continuous_id).rpow_const
        (fun _ ↦ Or.inr (by linarith)))).sub (continuous_const.mul
        ((continuous_const.sub continuous_id).rpow_const
          (fun _ ↦ Or.inr (by linarith))))).continuousOn.congr heq
    have hint_lin : ∀ c : ℝ,
        ∫ r in (0 : ℝ)..tTilde, c * r = c * (tTilde ^ 2 / 2) := by
      intro c
      have hderiv : ∀ r ∈ Set.uIcc (0 : ℝ) tTilde,
          HasDerivAt (fun x : ℝ ↦ c * (x ^ 2 / 2)) (c * r) r := by
        intro r _
        have hsq : HasDerivAt (fun x : ℝ ↦ x ^ 2 / 2) r r := by
          have hmul : HasDerivAt (fun x : ℝ ↦ x * x) (1 * r + r * 1) r :=
            (hasDerivAt_id r).mul (hasDerivAt_id r)
          have hpow2 : (fun x : ℝ ↦ x ^ 2) = fun x : ℝ ↦ x * x := funext sq
          rw [← hpow2] at hmul
          have hdiv := hmul.div_const (2 : ℝ)
          convert hdiv using 1
          ring
        simpa using hsq.const_mul c
      have hint_c : IntervalIntegrable (fun r : ℝ ↦ c * r) volume 0 tTilde :=
        (continuous_const.mul continuous_id).intervalIntegrable 0 tTilde
      simpa using intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint_c
    constructor
    · calc k * (k - 1) / 2 * tBar ^ (k - 2) * tTilde ^ 2
          = ∫ r in (0 : ℝ)..tTilde, (k * (k - 1) * tBar ^ (k - 2)) * r := by
              rw [hint_lin]; ring
        _ ≤ ∫ r in (0 : ℝ)..tTilde, qPhiDeriv (monomialPhi k) tBar r := by
              apply intervalIntegral.integral_mono_on ht0
                ((continuous_const.mul continuous_id).intervalIntegrable 0 tTilde) hint_d
              intro r hr
              exact (hderiv_bounds tBar r hr.1 (hr.2.trans htb)).1
    · have h2split : (2 : ℝ) ^ (k - 1) / 2 = (2 : ℝ) ^ (k - 2) := by
        rw [← Real.rpow_sub_one (by norm_num : (2 : ℝ) ≠ 0)]
        congr 1; ring
      calc ∫ r in (0 : ℝ)..tTilde, qPhiDeriv (monomialPhi k) tBar r
          ≤ ∫ r in (0 : ℝ)..tTilde,
              (k * (k - 1) * (2 : ℝ) ^ (k - 1) * tBar ^ (k - 2)) * r := by
            apply intervalIntegral.integral_mono_on ht0 hint_d
              ((continuous_const.mul continuous_id).intervalIntegrable 0 tTilde)
            intro r hr
            exact (hderiv_bounds tBar r hr.1 (hr.2.trans htb)).2
        _ = k * (k - 1) * (2 : ℝ) ^ (k - 2) * tBar ^ (k - 2) * tTilde ^ 2 := by
            rw [hint_lin]
            have : (2 : ℝ) ^ (k - 1) = 2 * (2 : ℝ) ^ (k - 2) := by linarith
            rw [this]; ring
  refine ⟨hq_bounds, hdb, ?_, ?_⟩
  · have h2k : ((2 : ℝ) ^ k)⁻¹ * (2 : ℝ) ^ (k - 1) = 1 / 2 := by
      rw [← Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
      have : -k + (k - 1) = (-1 : ℝ) := by ring
      rw [this, Real.rpow_neg_one, one_div]
    calc ((2 : ℝ) ^ k)⁻¹ * tTilde * qPhiDeriv (monomialPhi k) tBar tTilde
        ≤ ((2 : ℝ) ^ k)⁻¹ * tTilde *
            (k * (k - 1) * (2 : ℝ) ^ (k - 1) * tBar ^ (k - 2) * tTilde) := by
          gcongr; exact hdb.2
      _ = k * (k - 1) * (((2 : ℝ) ^ k)⁻¹ * (2 : ℝ) ^ (k - 1)) * tBar ^ (k - 2) * tTilde ^ 2 := by
          ring
      _ = k * (k - 1) / 2 * tBar ^ (k - 2) * tTilde ^ 2 := by rw [h2k]; ring
      _ ≤ qPhi (monomialPhi k) tBar tTilde := hq_bounds.1
  · calc qPhi (monomialPhi k) tBar tTilde
        ≤ k * (k - 1) * (2 : ℝ) ^ (k - 2) * tBar ^ (k - 2) * tTilde ^ 2 := hq_bounds.2
      _ = (2 : ℝ) ^ (k - 2) * tTilde * (k * (k - 1) * tBar ^ (k - 2) * tTilde) := by ring
      _ ≤ (2 : ℝ) ^ (k - 2) * tTilde * qPhiDeriv (monomialPhi k) tBar tTilde := by
          gcongr; exact hdb.1

/-! ### 2. Monomial Scales and Midpoint Comparison -/

/-- Strict positivity of `monomialEll k R t` for `R > 0` and `t ≥ 0`. -/
lemma monomialEll_pos {k R t : ℝ} (hR : 0 < R) (ht : 0 ≤ t) :
    0 < monomialEll k R t := by
  rw [monomialEll_def]
  have h1 : 0 < R ^ (-(1 / 2 : ℝ)) := Real.rpow_pos_of_pos hR _
  have h2 : 0 < t + R ^ (-(1 / k)) := add_pos_of_nonneg_of_pos ht (Real.rpow_pos_of_pos hR _)
  exact mul_pos h1 (Real.rpow_pos_of_pos h2 _)

/-- Strict positivity of `monomialTau k R t` for `R > 0` and `t ≥ 0`. -/
lemma monomialTau_pos {k R t : ℝ} (hR : 0 < R) (ht : 0 ≤ t) :
    0 < monomialTau k R t := by
  rw [monomialTau_def]
  have h1 : 0 < R ^ (-(1 / 2 : ℝ)) := Real.rpow_pos_of_pos hR _
  have h2 : 0 < t + R ^ (-(1 / k)) := add_pos_of_nonneg_of_pos ht (Real.rpow_pos_of_pos hR _)
  exact mul_pos h1 (Real.rpow_pos_of_pos h2 _)

/-- Equation `eq:ell-tau-product`: $\ell_R(t)\,\tau_R(t) = R^{-1}$ for $R > 0$ and $t \ge 0$. -/
theorem monomialEll_mul_monomialTau {k R t : ℝ} (hR : 0 < R) (ht : 0 ≤ t) :
    monomialEll k R t * monomialTau k R t = R⁻¹ := by
  rw [monomialEll_def, monomialTau_def]
  have hbase : 0 < t + R ^ (-(1 / k)) := add_pos_of_nonneg_of_pos ht (Real.rpow_pos_of_pos hR _)
  calc R ^ (-(1 / 2 : ℝ)) * (t + R ^ (-(1 / k))) ^ (-(k - 2) / 2) *
          (R ^ (-(1 / 2 : ℝ)) * (t + R ^ (-(1 / k))) ^ ((k - 2) / 2))
      = (R ^ (-(1 / 2 : ℝ)) * R ^ (-(1 / 2 : ℝ))) *
          ((t + R ^ (-(1 / k))) ^ (-(k - 2) / 2) * (t + R ^ (-(1 / k))) ^ ((k - 2) / 2)) := by
        ring
    _ = R ^ (-(1 / 2 : ℝ) + -(1 / 2 : ℝ)) *
          (t + R ^ (-(1 / k))) ^ (-(k - 2) / 2 + (k - 2) / 2) := by
        rw [← Real.rpow_add hR, ← Real.rpow_add hbase]
    _ = R⁻¹ := by
        have h1 : -(1 / 2 : ℝ) + -(1 / 2 : ℝ) = -1 := by norm_num
        have h2 : -(k - 2) / 2 + (k - 2) / 2 = 0 := by ring
        rw [h1, h2, Real.rpow_neg_one, Real.rpow_zero, mul_one]

/-- Monotonicity of `monomialTau k R` in `t ≥ 0` for `k ≥ 2` and `R > 0`. -/
lemma monomialTau_mono {k R u v : ℝ} (hk : 2 ≤ k) (hR : 0 < R) (hu : 0 ≤ u) (huv : u ≤ v) :
    monomialTau k R u ≤ monomialTau k R v := by
  rw [monomialTau_def, monomialTau_def]
  have h1 : 0 ≤ R ^ (-(1 / 2 : ℝ)) := Real.rpow_nonneg hR.le _
  have hbase : 0 ≤ u + R ^ (-(1 / k)) := add_nonneg hu (Real.rpow_nonneg hR.le _)
  exact mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow hbase (by linarith) (by linarith)) h1

/-- Lemma `lem:tau-midpoint-max` (Midpoint comparison): for $k \ge 3$, $R \ge 1$, and
$u, v \in [0, 1]$,
$2^{-(k - 2) / 2} \max\{\tau_R(u), \tau_R(v)\} \le \tau_R((u + v) / 2)
\le \max\{\tau_R(u), \tau_R(v)\}$. -/
theorem monomialTau_midpoint_asymp {k R u v : ℝ} (hk : 3 ≤ k) (hR : 1 ≤ R)
    (hu : u ∈ Set.Icc 0 1) (hv : v ∈ Set.Icc 0 1) :
    (2 : ℝ) ^ (-(k - 2) / 2) * max (monomialTau k R u) (monomialTau k R v) ≤
        monomialTau k R ((u + v) / 2) ∧
      monomialTau k R ((u + v) / 2) ≤ max (monomialTau k R u) (monomialTau k R v) := by
  have hRpos : 0 < R := by linarith
  have hmax : max (monomialTau k R u) (monomialTau k R v) = monomialTau k R (max u v) := by
    rcases le_total u v with huv | hvu
    · rw [max_eq_right huv, max_eq_right (monomialTau_mono (by linarith) hRpos hu.1 huv)]
    · rw [max_eq_left hvu, max_eq_left (monomialTau_mono (by linarith) hRpos hv.1 hvu)]
  rw [hmax]
  constructor
  · rw [monomialTau_def, monomialTau_def]
    have ha : 0 < R ^ (-(1 / k)) := Real.rpow_pos_of_pos hRpos _
    have hm : 0 ≤ max u v := le_max_of_le_left hu.1
    have hlow : (1 / 2 : ℝ) * (max u v + R ^ (-(1 / k))) ≤ (u + v) / 2 + R ^ (-(1 / k)) := by
      rcases le_total u v with huv | hvu
      · rw [max_eq_right huv]; linarith [hu.1]
      · rw [max_eq_left hvu]; linarith [hv.1]
    have hpow : (2 : ℝ) ^ (-(k - 2) / 2) * (max u v + R ^ (-(1 / k))) ^ ((k - 2) / 2) ≤
        ((u + v) / 2 + R ^ (-(1 / k))) ^ ((k - 2) / 2) := by
      have h2inv : (2 : ℝ) ^ (-(k - 2) / 2) = ((1 / 2 : ℝ)) ^ ((k - 2) / 2) := by
        rw [one_div, Real.inv_rpow (by norm_num : (0 : ℝ) ≤ 2),
          ← Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2)]
        congr 1; ring
      rw [h2inv, ← Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 1 / 2) (by linarith)]
      exact Real.rpow_le_rpow (by positivity) hlow (by linarith)
    have hRhalf : 0 ≤ R ^ (-(1 / 2 : ℝ)) := Real.rpow_nonneg hRpos.le _
    calc (2 : ℝ) ^ (-(k - 2) / 2) *
            (R ^ (-(1 / 2 : ℝ)) * (max u v + R ^ (-(1 / k))) ^ ((k - 2) / 2))
        = R ^ (-(1 / 2 : ℝ)) *
            ((2 : ℝ) ^ (-(k - 2) / 2) * (max u v + R ^ (-(1 / k))) ^ ((k - 2) / 2)) := by ring
      _ ≤ R ^ (-(1 / 2 : ℝ)) * ((u + v) / 2 + R ^ (-(1 / k))) ^ ((k - 2) / 2) :=
          mul_le_mul_of_nonneg_left hpow hRhalf
  · exact monomialTau_mono (by linarith) hRpos (by linarith [hu.1, hv.1])
      (by linarith [le_max_left u v, le_max_right u v])

/-! ### 3. Arc-Length Parametrization, `monomialCurve`, and Intrinsic Scale Equivalence -/

/-- Continuity of `monomialSpeed k` on `ℝ` for `k ≥ 3`. -/
lemma continuous_monomialSpeed {k : ℝ} (hk : 3 ≤ k) : Continuous (monomialSpeed k) := by
  have hfun : monomialSpeed k = fun t ↦ Real.sqrt (1 + k ^ 2 * t ^ (2 * k - 2)) :=
    funext (monomialSpeed_def k)
  rw [hfun]
  exact Real.continuous_sqrt.comp (continuous_const.add
    (continuous_const.mul (continuous_id.rpow_const (fun _ ↦ Or.inr (by linarith)))))

/-- Uniform bounds $1 \le |\gamma_k'(t)| \le \sqrt{1 + k^2}$ for $t \in [0, 1]$ and $k \ge 3$. -/
lemma monomialSpeed_bounds {k t : ℝ} (hk : 3 ≤ k) (ht : t ∈ Set.Icc 0 1) :
    1 ≤ monomialSpeed k t ∧ monomialSpeed k t ≤ Real.sqrt (1 + k ^ 2) := by
  rw [monomialSpeed_def]
  have hpow0 : 0 ≤ t ^ (2 * k - 2) := Real.rpow_nonneg ht.1 _
  have hpow1 : t ^ (2 * k - 2) ≤ 1 := Real.rpow_le_one ht.1 ht.2 (by linarith)
  constructor
  · calc (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
      _ ≤ Real.sqrt (1 + k ^ 2 * t ^ (2 * k - 2)) :=
          Real.sqrt_le_sqrt (by nlinarith [sq_nonneg k])
  · exact Real.sqrt_le_sqrt (by nlinarith [sq_nonneg k])

/-- $C^1$ regularity of `monomialSpeed k` on `[0, 1]` for `k ≥ 3`. -/
lemma contDiffOn_monomialSpeed {k : ℝ} (hk : 3 ≤ k) :
    ContDiffOn ℝ 1 (monomialSpeed k) (Set.Icc 0 1) := by
  rw [contDiffOn_one_iff_derivWithin (uniqueDiffOn_Icc zero_lt_one)]
  have hderiv : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      HasDerivAt (monomialSpeed k)
        (k ^ 2 * ((2 * k - 2) * t ^ (2 * k - 3)) / (2 * monomialSpeed k t)) t := by
    intro t ht
    have hfun : monomialSpeed k = fun x ↦ Real.sqrt (1 + k ^ 2 * x ^ (2 * k - 2)) :=
      funext (monomialSpeed_def k)
    have hinner : HasDerivAt (fun x : ℝ ↦ 1 + k ^ 2 * x ^ (2 * k - 2))
        (k ^ 2 * ((2 * k - 2) * t ^ (2 * k - 3))) t := by
      have hp := hasDerivAt_rpow_const_of_nonneg (p := 2 * k - 2) (t := t) (by linarith) ht.1
      have hp' : HasDerivAt (fun x : ℝ ↦ x ^ (2 * k - 2)) ((2 * k - 2) * t ^ (2 * k - 3)) t := by
        simpa [show 2 * k - 2 - 1 = 2 * k - 3 by ring] using hp
      simpa using (hp'.const_mul (k ^ 2)).const_add 1
    have hpos : 0 < 1 + k ^ 2 * t ^ (2 * k - 2) := by
      have : 0 ≤ k ^ 2 * t ^ (2 * k - 2) := mul_nonneg (sq_nonneg k) (Real.rpow_nonneg ht.1 _)
      linarith
    have hsqrt : HasDerivAt Real.sqrt
        (2 * Real.sqrt (1 + k ^ 2 * t ^ (2 * k - 2)))⁻¹ (1 + k ^ 2 * t ^ (2 * k - 2)) := by
      have hr := Real.hasDerivAt_rpow_const (p := (1 / 2 : ℝ)) (Or.inl hpos.ne')
      have heq : (fun x : ℝ ↦ x ^ (1 / 2 : ℝ)) = Real.sqrt :=
        funext (fun x ↦ (Real.sqrt_eq_rpow x).symm)
      rw [heq] at hr
      convert hr using 1
      rw [show (1 / 2 : ℝ) - 1 = -(1 / 2 : ℝ) by ring, Real.rpow_neg hpos.le,
        ← Real.sqrt_eq_rpow, mul_inv, one_div]
    rw [hfun]
    have hcomp := hsqrt.comp t hinner
    simpa [Function.comp_def, monomialSpeed_def, div_eq_mul_inv,
      mul_comm, mul_left_comm] using hcomp
  refine ⟨fun t ht ↦ (hderiv t ht).differentiableAt.differentiableWithinAt, ?_⟩
  have heq : Set.EqOn (derivWithin (monomialSpeed k) (Set.Icc 0 1))
      (fun t ↦ k ^ 2 * ((2 * k - 2) * t ^ (2 * k - 3)) / (2 * monomialSpeed k t))
      (Set.Icc 0 1) := fun t ht ↦
    (hderiv t ht).hasDerivWithinAt.derivWithin ((uniqueDiffOn_Icc zero_lt_one) t ht)
  refine ContinuousOn.congr ?_ heq
  refine (continuous_const.mul (continuous_const.mul
    (continuous_id.rpow_const (fun _ ↦ Or.inr (by linarith))))).continuousOn.div
    (continuous_const.mul (continuous_monomialSpeed hk)).continuousOn ?_
  intro t ht
  linarith [(monomialSpeed_bounds hk ht).1]

/-- Arc-length function $s(t) = \int_0^t |\gamma_k'(u)|\,\mathrm{d}u$ of the monomial curve. -/
noncomputable def monomialArcLen (k t : ℝ) : ℝ :=
  ∫ u in (0 : ℝ)..t, monomialSpeed k u

/-- Definitional unfolding of `monomialArcLen`. -/
lemma monomialArcLen_def (k t : ℝ) :
    monomialArcLen k t = ∫ u in (0 : ℝ)..t, monomialSpeed k u := by rfl

@[simp]
lemma monomialArcLen_zero (k : ℝ) : monomialArcLen k 0 = 0 := by
  simp [monomialArcLen_def]

/-- Derivative of `monomialArcLen k` equals `monomialSpeed k` everywhere for `k ≥ 3`. -/
lemma hasDerivAt_monomialArcLen {k : ℝ} (hk : 3 ≤ k) (t : ℝ) :
    HasDerivAt (monomialArcLen k) (monomialSpeed k t) t := by
  have hfun : monomialArcLen k = fun x ↦ ∫ u in (0 : ℝ)..x, monomialSpeed k u :=
    funext (monomialArcLen_def k)
  rw [hfun]
  have hc := continuous_monomialSpeed hk
  exact intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable 0 t)
    (hc.stronglyMeasurableAtFilter volume (𝓝 t)) hc.continuousAt

/-- $C^2$ regularity of `monomialArcLen k` on `[0, 1]` for `k ≥ 3`. -/
lemma contDiffOn_monomialArcLen {k : ℝ} (hk : 3 ≤ k) :
    ContDiffOn ℝ 2 (monomialArcLen k) (Set.Icc 0 1) := by
  rw [show (2 : WithTop ℕ∞) = (1 : ℕ) + 1 from rfl,
    contDiffOn_succ_iff_derivWithin (uniqueDiffOn_Icc zero_lt_one)]
  refine ⟨fun t _ ↦ (hasDerivAt_monomialArcLen hk t).differentiableAt.differentiableWithinAt,
    fun h ↦ absurd h (by decide), ?_⟩
  have heq : Set.EqOn (derivWithin (monomialArcLen k) (Set.Icc 0 1))
      (monomialSpeed k) (Set.Icc 0 1) := fun t ht ↦
    (hasDerivAt_monomialArcLen hk t).hasDerivWithinAt.derivWithin
      ((uniqueDiffOn_Icc zero_lt_one) t ht)
  exact (contDiffOn_monomialSpeed hk).congr heq

/-- Arc-length increment bounds on `[0, 1]` for `k ≥ 3`. -/
lemma monomialArcLen_sub_bounds {k u v : ℝ} (hk : 3 ≤ k) (hu : u ∈ Set.Icc 0 1)
    (hv : v ∈ Set.Icc 0 1) (huv : u ≤ v) :
    v - u ≤ monomialArcLen k v - monomialArcLen k u ∧
      monomialArcLen k v - monomialArcLen k u ≤ Real.sqrt (1 + k ^ 2) * (v - u) := by
  have hc := continuous_monomialSpeed hk
  have hsub : monomialArcLen k v - monomialArcLen k u = ∫ x in u..v, monomialSpeed k x := by
    rw [monomialArcLen_def, monomialArcLen_def]
    linarith [intervalIntegral.integral_add_adjacent_intervals
      (hc.intervalIntegrable (μ := volume) 0 u) (hc.intervalIntegrable (μ := volume) u v)]
  rw [hsub]
  constructor
  · calc v - u = ∫ _ in u..v, (1 : ℝ) := by simp
      _ ≤ ∫ x in u..v, monomialSpeed k x :=
          intervalIntegral.integral_mono_on huv
            (continuous_const.intervalIntegrable (μ := volume) u v)
            (hc.intervalIntegrable u v) fun x hx ↦
              (monomialSpeed_bounds hk ⟨hu.1.trans hx.1, hx.2.trans hv.2⟩).1
  · calc ∫ x in u..v, monomialSpeed k x
        ≤ ∫ _ in u..v, Real.sqrt (1 + k ^ 2) :=
          intervalIntegral.integral_mono_on huv (hc.intervalIntegrable u v)
            (continuous_const.intervalIntegrable (μ := volume) u v) fun x hx ↦
              (monomialSpeed_bounds hk ⟨hu.1.trans hx.1, hx.2.trans hv.2⟩).2
      _ = Real.sqrt (1 + k ^ 2) * (v - u) := by simp [mul_comm]

/-- `monomialArcLen k` is strictly increasing on `[0, 1]` for `k ≥ 3`. -/
lemma strictMonoOn_monomialArcLen {k : ℝ} (hk : 3 ≤ k) :
    StrictMonoOn (monomialArcLen k) (Set.Icc 0 1) := fun u hu v hv huv ↦ by
  linarith [(monomialArcLen_sub_bounds hk hu hv huv.le).1]

/-- Total arc-length bounds $1 \le L_k \le \sqrt{1 + k^2}$ for $k \ge 3$. -/
lemma monomialArcLen_one_bounds {k : ℝ} (hk : 3 ≤ k) :
    1 ≤ monomialArcLen k 1 ∧ monomialArcLen k 1 ≤ Real.sqrt (1 + k ^ 2) := by
  have h := monomialArcLen_sub_bounds hk ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩ zero_le_one
  simpa [monomialArcLen_zero] using h

/-- Image of `[0, 1]` under `monomialArcLen k` is `[0, monomialArcLen k 1]`. -/
lemma monomialArcLen_image_Icc {k : ℝ} (hk : 3 ≤ k) :
    monomialArcLen k '' Set.Icc 0 1 = Set.Icc 0 (monomialArcLen k 1) := by
  have hcont : ContinuousOn (monomialArcLen k) (Set.Icc 0 1) :=
    fun t _ ↦ (hasDerivAt_monomialArcLen hk t).continuousAt.continuousWithinAt
  apply Subset.antisymm
  · rintro _ ⟨t, ht, rfl⟩
    have hmono := (strictMonoOn_monomialArcLen hk).monotoneOn
    exact ⟨by simpa [monomialArcLen_zero] using hmono ⟨le_rfl, zero_le_one⟩ ht ht.1,
      hmono ht ⟨zero_le_one, le_rfl⟩ ht.2⟩
  · have hivt := intermediate_value_Icc zero_le_one hcont
    simpa [monomialArcLen_zero] using hivt

/-- Inverse arc-length parameter $t(s) \in [0, 1]$ for $s \in [0, L_k]$. -/
noncomputable def monomialParamOfArcLen (k s : ℝ) : ℝ :=
  Function.invFunOn (monomialArcLen k) (Set.Icc 0 1) s

/-- Definitional unfolding of `monomialParamOfArcLen`. -/
lemma monomialParamOfArcLen_def (k s : ℝ) :
    monomialParamOfArcLen k s = Function.invFunOn (monomialArcLen k) (Set.Icc 0 1) s := by rfl

@[simp]
lemma monomialParamOfArcLen_arcLen {k t : ℝ} (hk : 3 ≤ k) (ht : t ∈ Set.Icc 0 1) :
    monomialParamOfArcLen k (monomialArcLen k t) = t := by
  rw [monomialParamOfArcLen_def]
  exact (strictMonoOn_monomialArcLen hk).injOn.leftInvOn_invFunOn ht

@[simp]
lemma monomialArcLen_paramOfArcLen {k s : ℝ} (hk : 3 ≤ k)
    (hs : s ∈ Set.Icc 0 (monomialArcLen k 1)) :
    monomialArcLen k (monomialParamOfArcLen k s) = s := by
  rw [monomialParamOfArcLen_def]
  exact Function.invFunOn_eq (show s ∈ monomialArcLen k '' Set.Icc 0 1 by
    rwa [monomialArcLen_image_Icc hk])

lemma monomialParamOfArcLen_mem_Icc {k s : ℝ} (hk : 3 ≤ k)
    (hs : s ∈ Set.Icc 0 (monomialArcLen k 1)) :
    monomialParamOfArcLen k s ∈ Set.Icc 0 1 := by
  rw [monomialParamOfArcLen_def]
  exact Function.invFunOn_mem (show s ∈ monomialArcLen k '' Set.Icc 0 1 by
    rwa [monomialArcLen_image_Icc hk])

lemma strictMonoOn_monomialParamOfArcLen {k : ℝ} (hk : 3 ≤ k) :
    StrictMonoOn (monomialParamOfArcLen k) (Set.Icc 0 (monomialArcLen k 1)) := by
  intro s₁ hs₁ s₂ hs₂ hlt
  by_contra hle
  push Not at hle
  have h1 := (strictMonoOn_monomialArcLen hk).monotoneOn
    (monomialParamOfArcLen_mem_Icc hk hs₂) (monomialParamOfArcLen_mem_Icc hk hs₁) hle
  rw [monomialArcLen_paramOfArcLen hk hs₁, monomialArcLen_paramOfArcLen hk hs₂] at h1
  linarith

lemma monomialParamOfArcLen_sub_le {k s₁ s₂ : ℝ} (hk : 3 ≤ k)
    (hs₁ : s₁ ∈ Set.Icc 0 (monomialArcLen k 1)) (hs₂ : s₂ ∈ Set.Icc 0 (monomialArcLen k 1)) :
    |monomialParamOfArcLen k s₁ - monomialParamOfArcLen k s₂| ≤ |s₁ - s₂| := by
  rcases le_total s₁ s₂ with h | h
  · have ht := (strictMonoOn_monomialParamOfArcLen hk).monotoneOn hs₁ hs₂ h
    have hb := (monomialArcLen_sub_bounds hk (monomialParamOfArcLen_mem_Icc hk hs₁)
      (monomialParamOfArcLen_mem_Icc hk hs₂) ht).1
    rw [monomialArcLen_paramOfArcLen hk hs₁, monomialArcLen_paramOfArcLen hk hs₂] at hb
    rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr ht),
      abs_sub_comm s₁ s₂, abs_of_nonneg (sub_nonneg.mpr h)]
    exact hb
  · have ht := (strictMonoOn_monomialParamOfArcLen hk).monotoneOn hs₂ hs₁ h
    have hb := (monomialArcLen_sub_bounds hk (monomialParamOfArcLen_mem_Icc hk hs₂)
      (monomialParamOfArcLen_mem_Icc hk hs₁) ht).1
    rw [monomialArcLen_paramOfArcLen hk hs₁, monomialArcLen_paramOfArcLen hk hs₂] at hb
    rw [abs_of_nonneg (sub_nonneg.mpr ht), abs_of_nonneg (sub_nonneg.mpr h)]
    exact hb

lemma continuousOn_monomialParamOfArcLen {k : ℝ} (hk : 3 ≤ k) :
    ContinuousOn (monomialParamOfArcLen k) (Set.Icc 0 (monomialArcLen k 1)) := by
  rw [Metric.continuousOn_iff]
  intro s hs ε hε
  refine ⟨ε, hε, fun s' hs' hdist ↦ ?_⟩
  rw [Real.dist_eq] at hdist ⊢
  exact (monomialParamOfArcLen_sub_le hk hs' hs).trans_lt hdist

/-- Derivative of the inverse arc-length map `t'(s) = |γ_k'(t(s))|⁻¹` on `[0, L_k]`. -/
lemma hasDerivWithinAt_monomialParamOfArcLen {k s : ℝ} (hk : 3 ≤ k)
    (hs : s ∈ Set.Icc 0 (monomialArcLen k 1)) :
    HasDerivWithinAt (monomialParamOfArcLen k)
      (monomialSpeed k (monomialParamOfArcLen k s))⁻¹ (Set.Icc 0 (monomialArcLen k 1)) s := by
  rw [hasDerivWithinAt_iff_tendsto_slope]
  set L := monomialArcLen k 1
  set u := monomialParamOfArcLen k s
  have hu : u ∈ Set.Icc 0 1 := monomialParamOfArcLen_mem_Icc hk hs
  have hsp : 0 < monomialSpeed k u := lt_of_lt_of_le zero_lt_one (monomialSpeed_bounds hk hu).1
  have hslope_arc : Tendsto (slope (monomialArcLen k) u) (𝓝[≠] u) (𝓝 (monomialSpeed k u)) :=
    hasDerivAt_iff_tendsto_slope.mp (hasDerivAt_monomialArcLen hk u)
  have hmap : Tendsto (monomialParamOfArcLen k) (𝓝[Set.Icc 0 L \ {s}] s) (𝓝[≠] u) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨((continuousOn_monomialParamOfArcLen hk) s hs).mono_left
      (nhdsWithin_mono s Set.sdiff_subset), ?_⟩
    filter_upwards [self_mem_nhdsWithin] with s' hs'
    intro heq
    have hs'_eq := congrArg (monomialArcLen k) heq
    rw [monomialArcLen_paramOfArcLen hk hs'.1, monomialArcLen_paramOfArcLen hk hs] at hs'_eq
    exact hs'.2 hs'_eq
  have hinv := (hslope_arc.comp hmap).inv₀ hsp.ne'
  refine hinv.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with s' hs'
  dsimp only [Function.comp_def]
  rw [slope_def_field, slope_def_field, inv_div,
    monomialArcLen_paramOfArcLen hk hs'.1, monomialArcLen_paramOfArcLen hk hs]

/-- $C^2$ regularity of `monomialParamOfArcLen k` on `[0, L_k]` for `k ≥ 3`. -/
lemma contDiffOn_monomialParamOfArcLen {k : ℝ} (hk : 3 ≤ k) :
    ContDiffOn ℝ 2 (monomialParamOfArcLen k) (Set.Icc 0 (monomialArcLen k 1)) := by
  have hLpos : 0 < monomialArcLen k 1 := lt_of_lt_of_le zero_lt_one (monomialArcLen_one_bounds hk).1
  rw [show (2 : WithTop ℕ∞) = (1 : ℕ) + 1 from rfl,
    contDiffOn_succ_iff_derivWithin (uniqueDiffOn_Icc hLpos)]
  refine ⟨fun s hs ↦ (hasDerivWithinAt_monomialParamOfArcLen hk hs).differentiableWithinAt,
    fun h ↦ absurd h (by decide), ?_⟩
  have heq : Set.EqOn (derivWithin (monomialParamOfArcLen k) (Set.Icc 0 (monomialArcLen k 1)))
      (fun s ↦ (monomialSpeed k (monomialParamOfArcLen k s))⁻¹)
      (Set.Icc 0 (monomialArcLen k 1)) := fun s hs ↦
    (hasDerivWithinAt_monomialParamOfArcLen hk hs).derivWithin ((uniqueDiffOn_Icc hLpos) s hs)
  have hc1 : ContDiffOn ℝ 1 (monomialParamOfArcLen k) (Set.Icc 0 (monomialArcLen k 1)) := by
    rw [contDiffOn_one_iff_derivWithin (uniqueDiffOn_Icc hLpos)]
    refine ⟨fun s hs ↦ (hasDerivWithinAt_monomialParamOfArcLen hk hs).differentiableWithinAt, ?_⟩
    refine (((continuous_monomialSpeed hk).comp_continuousOn
      (continuousOn_monomialParamOfArcLen hk)).inv₀ ?_).congr heq
    intro s hs
    dsimp only [Function.comp_def]
    linarith [(monomialSpeed_bounds hk (monomialParamOfArcLen_mem_Icc hk hs)).1]
  refine (((contDiffOn_monomialSpeed hk).comp hc1
    (fun s hs ↦ monomialParamOfArcLen_mem_Icc hk hs)).inv ?_).congr heq
  intro s hs
  dsimp only [Function.comp_def]
  linarith [(monomialSpeed_bounds hk (monomialParamOfArcLen_mem_Icc hk hs)).1]

/-- The monomial curve $\Gamma_k = \{(t, t^k) : t \in [0, 1]\}$ ($k \ge 3$ real) realized as a
unit-speed compact convex $C^2$ planar arc (`ConvexPlanarCurve`). -/
noncomputable def monomialCurve (k : ℝ) (hk : 3 ≤ k) : ConvexPlanarCurve where
  length := monomialArcLen k 1
  length_pos := lt_of_lt_of_le zero_lt_one (monomialArcLen_one_bounds hk).1
  isClosed := false
  pos := fun s ↦ monomialGamma k (monomialParamOfArcLen k s)
  angle := fun s ↦ Real.arctan (k * (monomialParamOfArcLen k s) ^ (k - 1))
  contDiff_angle := by
    simp only [Bool.false_eq_true, ↓reduceIte]
    have hLpos : 0 < monomialArcLen k 1 :=
      lt_of_lt_of_le zero_lt_one (monomialArcLen_one_bounds hk).1
    rw [contDiffOn_one_iff_derivWithin (uniqueDiffOn_Icc hLpos)]
    have hderiv : ∀ s ∈ Set.Icc 0 (monomialArcLen k 1),
        HasDerivWithinAt (fun x ↦ Real.arctan (k * (monomialParamOfArcLen k x) ^ (k - 1)))
          (1 / (1 + (k * (monomialParamOfArcLen k s) ^ (k - 1)) ^ 2) *
            (k * ((k - 1) * (monomialParamOfArcLen k s) ^ (k - 2))) *
            (monomialSpeed k (monomialParamOfArcLen k s))⁻¹)
          (Set.Icc 0 (monomialArcLen k 1)) s := by
      intro s hs
      have ht := monomialParamOfArcLen_mem_Icc hk hs
      have hpow := hasDerivAt_rpow_const_of_nonneg (p := k - 1) (t := monomialParamOfArcLen k s)
        (by linarith) ht.1
      have hpow' : HasDerivAt (fun u : ℝ ↦ k * u ^ (k - 1))
          (k * ((k - 1) * (monomialParamOfArcLen k s) ^ (k - 2))) (monomialParamOfArcLen k s) := by
        simpa [show k - 1 - 1 = k - 2 by ring] using hpow.const_mul k
      have harc : HasDerivAt (fun u : ℝ ↦ Real.arctan (k * u ^ (k - 1)))
          (1 / (1 + (k * (monomialParamOfArcLen k s) ^ (k - 1)) ^ 2) *
            (k * ((k - 1) * (monomialParamOfArcLen k s) ^ (k - 2))))
          (monomialParamOfArcLen k s) := by
        simpa [Function.comp_def] using
          (Real.hasDerivAt_arctan (k * (monomialParamOfArcLen k s) ^ (k - 1))).comp
            (monomialParamOfArcLen k s) hpow'
      simpa [Function.comp_def, mul_assoc] using
        harc.comp_hasDerivWithinAt s (hasDerivWithinAt_monomialParamOfArcLen hk hs)
    refine ⟨fun s hs ↦ (hderiv s hs).differentiableWithinAt, ?_⟩
    have heq : Set.EqOn
        (derivWithin (fun x ↦ Real.arctan (k * (monomialParamOfArcLen k x) ^ (k - 1)))
          (Set.Icc 0 (monomialArcLen k 1)))
        (fun s ↦ 1 / (1 + (k * (monomialParamOfArcLen k s) ^ (k - 1)) ^ 2) *
          (k * ((k - 1) * (monomialParamOfArcLen k s) ^ (k - 2))) *
          (monomialSpeed k (monomialParamOfArcLen k s))⁻¹)
        (Set.Icc 0 (monomialArcLen k 1)) := fun s hs ↦
      (hderiv s hs).derivWithin ((uniqueDiffOn_Icc hLpos) s hs)
    refine ContinuousOn.congr ?_ heq
    have hc_t := continuousOn_monomialParamOfArcLen hk
    have hc1 : ContinuousOn
        (fun s ↦ 1 / (1 + (k * (monomialParamOfArcLen k s) ^ (k - 1)) ^ 2))
        (Set.Icc 0 (monomialArcLen k 1)) :=
      continuousOn_const.div (continuousOn_const.add ((continuousOn_const.mul
        (hc_t.rpow_const (fun _ _ ↦ Or.inr (by linarith)))).pow 2))
        (fun s _ ↦ by positivity)
    have hc2 : ContinuousOn
        (fun s ↦ k * ((k - 1) * (monomialParamOfArcLen k s) ^ (k - 2)))
        (Set.Icc 0 (monomialArcLen k 1)) :=
      continuousOn_const.mul (continuousOn_const.mul
        (hc_t.rpow_const (fun _ _ ↦ Or.inr (by linarith))))
    have hc3 : ContinuousOn
        (fun s ↦ (monomialSpeed k (monomialParamOfArcLen k s))⁻¹)
        (Set.Icc 0 (monomialArcLen k 1)) :=
      ((continuous_monomialSpeed hk).comp_continuousOn hc_t).inv₀ fun s hs ↦ by
        dsimp only [Function.comp_def]
        linarith [(monomialSpeed_bounds hk (monomialParamOfArcLen_mem_Icc hk hs)).1]
    exact (hc1.mul hc2).mul hc3
  hasDeriv_pos := by
    simp only [Bool.false_eq_true, ↓reduceIte]
    intro s hs
    have ht := monomialParamOfArcLen_mem_Icc hk hs
    have hd_t := hasDerivWithinAt_monomialParamOfArcLen hk hs
    have hd_tk : HasDerivWithinAt (fun x ↦ (monomialParamOfArcLen k x) ^ k)
        (k * (monomialParamOfArcLen k s) ^ (k - 1) *
          (monomialSpeed k (monomialParamOfArcLen k s))⁻¹)
        (Set.Icc 0 (monomialArcLen k 1)) s := by
      simpa [Function.comp_def] using
        (hasDerivAt_rpow_const_of_nonneg (p := k) (t := monomialParamOfArcLen k s)
          (by linarith) ht.1).comp_hasDerivWithinAt s hd_t
    have hvec : (fun x ↦ monomialGamma k (monomialParamOfArcLen k x)) =
        fun x ↦ monomialParamOfArcLen k x • planeVec 1 0 +
          (monomialParamOfArcLen k x) ^ k • planeVec 0 1 := by
      ext x i
      fin_cases i <;> simp [monomialGamma_def, planeVec_def]
    have htarget : unitVec (Real.arctan (k * (monomialParamOfArcLen k s) ^ (k - 1))) =
        (monomialSpeed k (monomialParamOfArcLen k s))⁻¹ • planeVec 1 0 +
          (k * (monomialParamOfArcLen k s) ^ (k - 1) *
            (monomialSpeed k (monomialParamOfArcLen k s))⁻¹) • planeVec 0 1 := by
      ext i
      fin_cases i <;>
        simp [unitVec_def, planeVec_def, Real.cos_arctan, Real.sin_arctan,
          ← monomialSpeed_eq_sqrt ht.1, div_eq_mul_inv]
    rw [hvec, htarget]
    exact (hd_t.smul_const (planeVec 1 0)).add (hd_tk.smul_const (planeVec 0 1))
  strictMono_angle := by
    simp only [Bool.false_eq_true, ↓reduceIte]
    intro s₁ hs₁ s₂ hs₂ hlt
    apply Real.arctan_strictMono
    have ht1 := monomialParamOfArcLen_mem_Icc hk hs₁
    have ht2 := monomialParamOfArcLen_mem_Icc hk hs₂
    have htlt := strictMonoOn_monomialParamOfArcLen hk hs₁ hs₂ hlt
    exact mul_lt_mul_of_pos_left
      (Real.strictMonoOn_rpow_Ici_of_exponent_pos (by linarith : 0 < k - 1) ht1.1 ht2.1 htlt)
      (by linarith)
  total_turning_le := by
    have h0 : monomialParamOfArcLen k 0 = 0 := by
      simpa [monomialArcLen_zero] using
        monomialParamOfArcLen_arcLen hk (⟨le_rfl, zero_le_one⟩ : (0 : ℝ) ∈ Set.Icc 0 1)
    have h1 : monomialParamOfArcLen k (monomialArcLen k 1) = 1 :=
      monomialParamOfArcLen_arcLen hk ⟨zero_le_one, le_rfl⟩
    rw [h0, h1, Real.zero_rpow (by linarith), mul_zero, Real.arctan_zero, sub_zero]
    linarith [Real.arctan_lt_pi_div_two (k * (1 : ℝ) ^ (k - 1)), Real.pi_pos]
  periodic_pos := by simp
  periodic_angle := by simp
  injOn_pos := by
    simp only [Bool.false_eq_true, ↓reduceIte]
    intro s₁ hs₁ s₂ hs₂ heq
    have hx : monomialParamOfArcLen k s₁ = monomialParamOfArcLen k s₂ := by
      have := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) heq
      simpa [monomialGamma_def, planeVec_zero] using this
    exact (strictMonoOn_monomialParamOfArcLen hk).injOn hs₁ hs₂ hx

@[simp]
lemma monomialCurve_length {k : ℝ} (hk : 3 ≤ k) :
    (monomialCurve k hk).length = monomialArcLen k 1 := by rfl

@[simp]
lemma monomialCurve_isClosed {k : ℝ} (hk : 3 ≤ k) :
    (monomialCurve k hk).isClosed = false := by rfl

@[simp]
lemma monomialCurve_pos {k : ℝ} (hk : 3 ≤ k) (s : ℝ) :
    (monomialCurve k hk).pos s = monomialGamma k (monomialParamOfArcLen k s) := by rfl

@[simp]
lemma monomialCurve_angle {k : ℝ} (hk : 3 ≤ k) (s : ℝ) :
    (monomialCurve k hk).angle s =
      Real.arctan (k * (monomialParamOfArcLen k s) ^ (k - 1)) := by rfl

/-- Lift a function $f : \mathbb{R} \to \mathbb{C}$ to the plane via the first coordinate. -/
def liftMonomialFn (f : ℝ → ℂ) (p : EuclideanSpace ℝ (Fin 2)) : ℂ := f (p 0)

/-- Definitional unfolding of `liftMonomialFn`. -/
lemma liftMonomialFn_def (f : ℝ → ℂ) (p : EuclideanSpace ℝ (Fin 2)) :
    liftMonomialFn f p = f (p 0) := by rfl

@[simp]
lemma liftMonomialFn_monomialGamma (f : ℝ → ℂ) (k t : ℝ) :
    liftMonomialFn f (monomialGamma k t) = f t := by
  simp [liftMonomialFn_def, monomialGamma_def]

lemma monomialCurve_pos_arcLen {k t : ℝ} (hk : 3 ≤ k) (ht : t ∈ Set.Icc 0 1) :
    (monomialCurve k hk).pos (monomialArcLen k t) = monomialGamma k t := by
  change monomialGamma k (monomialParamOfArcLen k (monomialArcLen k t)) = monomialGamma k t
  rw [monomialParamOfArcLen_arcLen hk ht]

lemma monomialCurve_gaussMap_gamma {k t : ℝ} (hk : 3 ≤ k) (ht : t ∈ Set.Icc 0 1) :
    (monomialCurve k hk).gaussMap (monomialGamma k t) = monomialNormal k t := by
  have hs : monomialArcLen k t ∈ Set.Icc 0 (monomialCurve k hk).length := by
    change monomialArcLen k t ∈ Set.Icc 0 (monomialArcLen k 1)
    rw [← monomialArcLen_image_Icc hk]
    exact ⟨t, ht, rfl⟩
  rw [← monomialCurve_pos_arcLen hk ht, (monomialCurve k hk).gaussMap_pos hs,
    ConvexPlanarCurve.normal_def]
  change normalVec (Real.arctan (k * (monomialParamOfArcLen k (monomialArcLen k t)) ^ (k - 1))) = _
  rw [monomialParamOfArcLen_arcLen hk ht, monomialNormal_eq_normalVec ht.1]

lemma monomialCurve_carrier_eq {k : ℝ} (hk : 3 ≤ k) :
    (monomialCurve k hk).carrier = monomialGamma k '' Set.Icc 0 1 := by
  rw [ConvexPlanarCurve.carrier_def]
  ext p
  constructor
  · rintro ⟨s, hs, rfl⟩
    exact ⟨monomialParamOfArcLen k s, monomialParamOfArcLen_mem_Icc hk hs, rfl⟩
  · rintro ⟨t, ht, rfl⟩
    refine ⟨monomialArcLen k t, ?_, monomialCurve_pos_arcLen hk ht⟩
    change monomialArcLen k t ∈ Set.Icc 0 (monomialArcLen k 1)
    rw [← monomialArcLen_image_Icc hk]
    exact ⟨t, ht, rfl⟩

/-- `monomialGamma k` is a closed embedding `ℝ → EuclideanSpace ℝ (Fin 2)` for `k ≥ 3`. -/
lemma isClosedEmbedding_monomialGamma {k : ℝ} (hk : 3 ≤ k) :
    Topology.IsClosedEmbedding (monomialGamma k) := by
  have hcont : Continuous (monomialGamma k) := by
    have hfun : monomialGamma k = fun t ↦ t • planeVec 1 0 + t ^ k • planeVec 0 1 := by
      ext t i
      fin_cases i <;> simp [monomialGamma_def, planeVec_def]
    rw [hfun]
    exact (continuous_id.smul continuous_const).add
      ((continuous_id.rpow_const (fun _ ↦ Or.inr (by linarith))).smul continuous_const)
  have hproj : Continuous (fun p : EuclideanSpace ℝ (Fin 2) ↦ p 0) :=
    PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 0
  have hleft : Function.LeftInverse (fun p : EuclideanSpace ℝ (Fin 2) ↦ p 0) (monomialGamma k) :=
    fun t ↦ by simp [monomialGamma_def]
  have hind : Topology.IsInducing (monomialGamma k) := by
    refine Topology.IsInducing.of_comp hcont hproj ?_
    have hcomp : (fun p : EuclideanSpace ℝ (Fin 2) ↦ p 0) ∘ monomialGamma k = id := funext hleft
    rw [hcomp]
    exact Topology.IsInducing.id
  have hclosed : IsClosed (Set.range (monomialGamma k)) := by
    have hr : Set.range (monomialGamma k) = {p | monomialGamma k (p 0) = p} := by
      ext p
      constructor
      · rintro ⟨t, rfl⟩; simp [hleft t]
      · intro hp; exact ⟨p 0, hp⟩
    rw [hr]
    exact isClosed_eq (hcont.comp hproj) continuous_id
  exact ⟨⟨hind, hleft.injective⟩, hclosed⟩

/-- Pulling back Lebesgue measure on `[0, L_k]` along `monomialParamOfArcLen k` gives
`monomialSigma k`. -/
lemma map_monomialParamOfArcLen_eq_monomialSigma {k : ℝ} (hk : 3 ≤ k) :
    Measure.map (monomialParamOfArcLen k) (volume.restrict (Set.Icc 0 (monomialArcLen k 1))) =
      monomialSigma k := by
  set L := monomialArcLen k 1
  have hL0 : 0 ≤ L := by linarith [(monomialArcLen_one_bounds hk).1]
  have hae : AEMeasurable (monomialParamOfArcLen k) (volume.restrict (Set.Icc 0 L)) :=
    (continuousOn_monomialParamOfArcLen hk).aemeasurable measurableSet_Icc
  have : IsFiniteMeasure (volume.restrict (Set.Icc 0 L)) :=
    ⟨by rw [Measure.restrict_apply MeasurableSet.univ, Set.univ_inter, Real.volume_Icc]
        exact ENNReal.ofReal_lt_top⟩
  have : IsFiniteMeasure (Measure.map (monomialParamOfArcLen k) (volume.restrict (Set.Icc 0 L))) :=
    Measure.isFiniteMeasure_map _ _
  have : IsFiniteMeasure (monomialSigma k) := by
    constructor
    rw [monomialSigma_def, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
    have hint : IntegrableOn (monomialSpeed k) (Set.Icc 0 1) volume :=
      (continuous_monomialSpeed hk).continuousOn.integrableOn_Icc
    rw [← ofReal_integral_eq_lintegral_ofReal hint]
    · exact ENNReal.ofReal_lt_top
    · filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
      change 0 ≤ monomialSpeed k t
      linarith [(monomialSpeed_bounds hk ht).1]
  refine Measure.ext_of_Iic _ _ fun x ↦ ?_
  rw [Measure.map_apply_of_aemeasurable hae measurableSet_Iic,
    Measure.restrict_apply' measurableSet_Icc,
    monomialSigma_def, withDensity_apply _ measurableSet_Iic,
    Measure.restrict_restrict measurableSet_Iic]
  have hint_Icc : ∀ a : ℝ, 0 ≤ a → a ≤ 1 →
      ∫⁻ t in Set.Icc 0 a, ENNReal.ofReal (monomialSpeed k t) =
        ENNReal.ofReal (monomialArcLen k a) := by
    intro a ha ha1
    have hint : IntegrableOn (monomialSpeed k) (Set.Icc 0 a) volume :=
      (continuous_monomialSpeed hk).continuousOn.integrableOn_Icc
    rw [← ofReal_integral_eq_lintegral_ofReal hint]
    · rw [MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le ha,
        monomialArcLen_def]
    · filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
      change 0 ≤ monomialSpeed k t
      linarith [(monomialSpeed_bounds hk ⟨ht.1, ht.2.trans ha1⟩).1]
  rcases lt_or_ge x 0 with hxneg | hx0
  · have h1 : monomialParamOfArcLen k ⁻¹' Set.Iic x ∩ Set.Icc 0 L = ∅ := by
      ext s; simp only [mem_inter_iff, mem_preimage, mem_Iic, mem_empty_iff_false, iff_false]
      rintro ⟨hle, hs⟩
      linarith [(monomialParamOfArcLen_mem_Icc hk hs).1]
    have h2 : Set.Iic x ∩ Set.Icc 0 1 = ∅ := by
      ext t; simp only [mem_inter_iff, mem_Iic, mem_Icc, mem_empty_iff_false, iff_false]
      rintro ⟨hle, ht0, _⟩; linarith
    rw [h1, h2, measure_empty, Measure.restrict_empty, lintegral_zero_measure]
  · rcases le_or_gt x 1 with hx1 | hxgt
    · have h1 : monomialParamOfArcLen k ⁻¹' Set.Iic x ∩ Set.Icc 0 L =
          Set.Icc 0 (monomialArcLen k x) := by
        ext s
        simp only [mem_inter_iff, mem_preimage, mem_Iic, mem_Icc]
        constructor
        · rintro ⟨hle, hs0, hsL⟩
          refine ⟨hs0, ?_⟩
          have h := (strictMonoOn_monomialArcLen hk).monotoneOn
            (monomialParamOfArcLen_mem_Icc hk ⟨hs0, hsL⟩) ⟨hx0, hx1⟩ hle
          rwa [monomialArcLen_paramOfArcLen hk ⟨hs0, hsL⟩] at h
        · rintro ⟨hs0, hsx⟩
          have hxL : monomialArcLen k x ≤ L :=
            (strictMonoOn_monomialArcLen hk).monotoneOn ⟨hx0, hx1⟩ ⟨zero_le_one, le_rfl⟩ hx1
          have hsL : s ≤ L := hsx.trans hxL
          refine ⟨?_, hs0, hsL⟩
          have hx0' : 0 ≤ monomialArcLen k x := by
            simpa [monomialArcLen_zero] using
              (strictMonoOn_monomialArcLen hk).monotoneOn ⟨le_rfl, zero_le_one⟩ ⟨hx0, hx1⟩ hx0
          have h := (strictMonoOn_monomialParamOfArcLen hk).monotoneOn ⟨hs0, hsL⟩ ⟨hx0', hxL⟩ hsx
          rwa [monomialParamOfArcLen_arcLen hk ⟨hx0, hx1⟩] at h
      have h2 : Set.Iic x ∩ Set.Icc 0 1 = Set.Icc 0 x := by
        ext t; simp only [mem_inter_iff, mem_Iic, mem_Icc]
        exact ⟨fun h ↦ ⟨h.2.1, h.1⟩, fun h ↦ ⟨h.2, h.1, h.2.trans hx1⟩⟩
      rw [h1, h2, Real.volume_Icc, sub_zero, hint_Icc x hx0 hx1]
    · have h1 : monomialParamOfArcLen k ⁻¹' Set.Iic x ∩ Set.Icc 0 L = Set.Icc 0 L := by
        ext s; simp only [mem_inter_iff, mem_preimage, mem_Iic, and_iff_right_iff_imp]
        intro hs; exact (monomialParamOfArcLen_mem_Icc hk hs).2.trans hxgt.le
      have h2 : Set.Iic x ∩ Set.Icc 0 1 = Set.Icc 0 1 := by
        ext t; simp only [mem_inter_iff, mem_Iic, and_iff_right_iff_imp]
        intro ht; exact ht.2.trans hxgt.le
      rw [h1, h2, Real.volume_Icc, sub_zero, hint_Icc 1 zero_le_one le_rfl]

/-- Surface measure of `monomialCurve k hk` equals the pushforward of `monomialSigma k` by
`monomialGamma k`. -/
lemma monomialCurve_surfaceMeasure_eq {k : ℝ} (hk : 3 ≤ k) :
    (monomialCurve k hk).surfaceMeasure = Measure.map (monomialGamma k) (monomialSigma k) := by
  rw [ConvexPlanarCurve.surfaceMeasure_def, ConvexPlanarCurve.arcLengthMeasure_def,
    ← map_monomialParamOfArcLen_eq_monomialSigma hk]
  have hL : (monomialCurve k hk).length = monomialArcLen k 1 := rfl
  have hpos : (monomialCurve k hk).pos = monomialGamma k ∘ monomialParamOfArcLen k := rfl
  rw [hL, hpos]
  have hcl := isClosedEmbedding_monomialGamma hk
  have ht_ae : AEMeasurable (monomialParamOfArcLen k)
      (volume.restrict (Set.Icc 0 (monomialArcLen k 1))) :=
    (continuousOn_monomialParamOfArcLen hk).aemeasurable measurableSet_Icc
  have hcomp_ae : AEMeasurable (monomialGamma k ∘ monomialParamOfArcLen k)
      (volume.restrict (Set.Icc 0 (monomialArcLen k 1))) :=
    hcl.measurable.comp_aemeasurable ht_ae
  refine Measure.ext fun S hS ↦ ?_
  rw [Measure.map_apply_of_aemeasurable hcomp_ae hS,
    Measure.map_apply hcl.measurable hS,
    Measure.map_apply_of_aemeasurable ht_ae (hcl.measurable hS)]
  rfl

/-- Exact equality of the general and monomial Fourier extension operators. -/
theorem monomialCurve_extensionOp_eq {k : ℝ} (hk : 3 ≤ k) (f : ℝ → ℂ)
    (x : EuclideanSpace ℝ (Fin 2)) :
    (monomialCurve k hk).extensionOp (liftMonomialFn f) x = monomialExtensionOp k f x := by
  rw [ConvexPlanarCurve.extensionOp_def, monomialExtensionOp_def,
    monomialCurve_surfaceMeasure_eq hk, (isClosedEmbedding_monomialGamma hk).integral_map]
  simp [liftMonomialFn_monomialGamma]

/-- Exact equality of the general and monomial Gauss-map pushforward measures. -/
theorem monomialCurve_pushforward_eq {k : ℝ} (hk : 3 ≤ k) (f : ℝ → ℂ) :
    (monomialCurve k hk).pushforwardMeasure (liftMonomialFn f) = monomialPushforward k f := by
  rw [ConvexPlanarCurve.pushforwardMeasure_def, monomialPushforward_def,
    monomialCurve_surfaceMeasure_eq hk]
  have hcl := isClosedEmbedding_monomialGamma hk
  have hemb := hcl.measurableEmbedding
  have hwd : (Measure.map (monomialGamma k) (monomialSigma k)).withDensity
        (fun ξ ↦ ENNReal.ofReal (‖liftMonomialFn f ξ‖ ^ 2)) =
      Measure.map (monomialGamma k)
        ((monomialSigma k).withDensity (fun t ↦ ENNReal.ofReal (‖f t‖ ^ 2))) := by
    refine Measure.ext fun S hS ↦ ?_
    rw [withDensity_apply _ hS, ← lintegral_indicator hS, hemb.lintegral_map,
      Measure.map_apply hcl.measurable hS, withDensity_apply _ (hcl.measurable hS),
      ← lintegral_indicator (hcl.measurable hS)]
    congr 1; ext t
    by_cases ht : monomialGamma k t ∈ S <;> simp [Set.indicator, ht, liftMonomialFn_monomialGamma]
  rw [hwd]
  set μ := (monomialSigma k).withDensity (fun t ↦ ENNReal.ofReal (‖f t‖ ^ 2))
  have hμ_supp : ∀ᵐ t ∂μ, t ∈ Set.Icc (0 : ℝ) 1 := by
    have h0 : monomialSigma k (Set.Icc (0 : ℝ) 1)ᶜ = 0 := by
      rw [monomialSigma_def, withDensity_apply _ measurableSet_Icc.compl,
        Measure.restrict_restrict measurableSet_Icc.compl, Set.compl_inter_self,
        Measure.restrict_empty, lintegral_zero_measure]
    exact (withDensity_absolutelyContinuous _ _) h0
  let N₀ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
    fun p ↦ normalVec (Real.arctan (k * (p 0) ^ (k - 1)))
  have hN₀_cont : Continuous N₀ := by
    have hfun : N₀ = fun p ↦ (-Real.sin (Real.arctan (k * (p 0) ^ (k - 1)))) • planeVec 1 0 +
        Real.cos (Real.arctan (k * (p 0) ^ (k - 1))) • planeVec 0 1 := by
      ext p i; fin_cases i <;> simp [N₀, normalVec_def, planeVec_def]
    rw [hfun]
    have hang : Continuous (fun p : EuclideanSpace ℝ (Fin 2) ↦
        Real.arctan (k * (p 0) ^ (k - 1))) :=
      Real.continuous_arctan.comp (continuous_const.mul
        ((PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 0).rpow_const
          (fun _ ↦ Or.inr (by linarith))))
    exact ((Real.continuous_sin.comp hang).neg.smul continuous_const).add
      ((Real.continuous_cos.comp hang).smul continuous_const)
  have hga_ae : (monomialCurve k hk).gaussMap =ᵐ[Measure.map (monomialGamma k) μ] N₀ := by
    rw [Filter.EventuallyEq, ae_iff]
    have hsub : {p | ¬(monomialCurve k hk).gaussMap p = N₀ p} ⊆
        (monomialGamma k '' Set.Icc 0 1)ᶜ := by
      intro p hp
      rintro ⟨t, ht, rfl⟩
      apply hp
      rw [monomialCurve_gaussMap_gamma hk ht, monomialNormal_eq_normalVec ht.1]
      simp [N₀, monomialGamma_def]
    refine measure_mono_null hsub ?_
    rw [Measure.map_apply hcl.measurable
      ((isCompact_Icc.image hcl.continuous).isClosed.measurableSet.compl)]
    have hpre : monomialGamma k ⁻¹' (monomialGamma k '' Set.Icc 0 1)ᶜ ⊆ (Set.Icc (0 : ℝ) 1)ᶜ :=
      fun t ht hmem ↦ ht ⟨t, hmem, rfl⟩
    exact measure_mono_null hpre (ae_iff.mp hμ_supp)
  rw [Measure.map_congr hga_ae, Measure.map_map hN₀_cont.measurable hcl.measurable]
  refine Measure.map_congr ?_
  filter_upwards [hμ_supp] with t ht
  dsimp only [Function.comp_def, N₀]
  rw [monomialGamma_def, planeVec_zero, monomialNormal_eq_normalVec ht.1]


end Papers.arxiv_2609_20643
