module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Frank Aurzada, Virginia Worf, "MA(1)
   processes with Laplace innovations conditioned to stay positive", arXiv:2609.08794v1,
   https://arxiv.org/abs/2609.08794v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_08794.PosThetaSmallInvariant
public import Papers.arxiv_2609_08794.PosThetaInvariant
public import Papers.arxiv_2609_08794.NegThetaMain
public import Papers.arxiv_2609_08794.TrivialCases

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
import Mathlib.Probability.Independence.InfinitePi

/-!
# Main Theorems and Unified Regime Assembly

Assembles the complete main results of `arXiv:2609.08794` under standard Lean axioms across all
five Doob $h$-transform parameter regimes `(i)–(v)` as well as the degenerate $\theta = 1$ and
Section 5 boundary cases:

- **Exact formula correspondences** matching equations `(192)–(218)` of `Laplace.tex`
  (`hPosSmall_eq_paper`, `hPosLarge_eq_paper`, `negLambda_eq_paper`, `hNeg_eq_paper`,
  `hNegXiZero_eq_paper`, `hThetaZero_eq_paper`).
- **Persistence exponent** $\log \lambda = \lim_{n \to \infty} \frac{1}{n} \log p_n^\xi(\theta)$
  in every regime `(i)–(v)` (`tendsto_log_persistenceProb_i` .. `tendsto_log_persistenceProb_v`).
- **Unified Theorem 1.1 (`theorem1_1`)** (`\ref{maintheorem}`): existence of the limiting
  time-homogeneous Doob $h$-transform Markov chain on $\Omega \in \{\mathbb{R}, \mathbb{R}_{<0}\}$,
  the right eigenfunction equation, explicit formulas `(i)–(v)`, and the logarithmic persistence
  exponent.
- **Unified Theorem 1.2 (`theorem1_2`)** (`\ref{invariant_distribution}`): subtype-space
  uniqueness on $\Omega$ across all five regimes `(i)–(v)` and explicit identification with the
  series / exponential laws of any i.i.d. $\mathrm{Exp}(1)$ sequence $(E_k)_{k \ge 1}$ or the
  piecewise $q$-trigonometric density measure `negInvariantMeasure`.
- **Boundary assembly (`boundary_regimes`)** and **joint intended-domain non-vacuity checks**
  (`nonvacuous_regime_i` .. `nonvacuous_regime_v`) instantiating all hypotheses jointly on concrete
  parameter tuples and the canonical i.i.d. $\mathrm{Exp}(1)$ space.

## Source correspondence

Corresponds to Theorem `\ref{maintheorem}` (lines 182–220), the $\theta = 1$ remark (lines
221–223), the persistence exponent equation (lines 225–229), Theorem `\ref{invariant_distribution}`
(lines 232–264), and Section 5 (`\label{trivialcases}`, lines 1691–1706) of `arXiv:2609.08794`.
-/

public section

namespace Papers.arxiv_2609_08794

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal Topology

/-! ### 1. Exact formula correspondences for Theorem 1.1(i)–(v) -/

/-- Exact formula correspondence for $h_{\theta, \xi}$ in Theorem 1.1(i) ($0 < \theta < 1$,
$\xi \in [0, 1)$), matching lines 193–197 of `Laplace.tex` with
$\lambda = (1 - \xi)(1 - \theta)$. -/
theorem hPosSmall_eq_paper {θ ξ : ℝ} (hθ1 : θ < 1) (x : ℝ) :
    hPosSmall θ ξ x =
      if 0 < x then Real.exp (θ / (θ - 1) * x)
      else Real.exp (θ * x / (1 - θ)) *
        ∑' m : ℕ, (-(θ * x / (1 - θ))) ^ m / (m.factorial : ℝ) *
          TauCeti.qPochhammer (-ξ / ((1 - ξ) * (1 - θ)) * (1 - θ)) θ m := by
  have h1θ : 1 - θ ≠ 0 := (sub_pos.mpr hθ1).ne'
  rw [hPosSmall_def]
  rcases lt_or_ge 0 x with hx | hx
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd hx h, ite_eq_left_iff.mpr fun h ↦ absurd hx h]
  · simp only [ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt.mpr hx)]
    congr 1
    refine tsum_congr fun m ↦ ?_
    have harg : -ξ / ((1 - ξ) * (1 - θ)) * (1 - θ) = -(ξ / (1 - ξ)) := by
      field_simp [h1θ]
    rw [harg]

/-- Exact piecewise formula for $h_{\theta, \xi}$ in Theorem 1.1(ii) ($\theta > 1$,
$\xi \in (0, 1]$), matching lines 200–204 of `Laplace.tex` with
$\lambda = (1 - \theta^{-1})\xi$. -/
theorem hPosLarge_eq_paper {θ ξ : ℝ} (hθ : 1 < θ) (hξ : 0 < ξ) (x : ℝ) :
    hPosLarge θ ξ x =
      if 0 < x then 0
      else (qExp θ (((1 - ξ) / ((1 - θ⁻¹) * ξ) : ℝ) : ℂ)).re *
        ∑' j : ℕ, (-ξ / ((1 - θ⁻¹) * ξ)) ^ j / QAnalogue.qFactorial θ j *
          Real.exp (θ * (1 - θ ^ j) / (1 - θ) * x) := by
  rcases lt_or_ge 0 x with hx | hx
  · rw [hPosLarge_of_pos θ ξ hx, ite_eq_left_iff.mpr fun h ↦ absurd hx h]
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt.mpr hx),
      hPosLarge_of_nonpos_eq_posLargeS hθ hξ hx, posLargeS_def]
    congr 1
    refine tsum_congr fun j ↦ ?_
    have hcoeff : (-1 : ℝ) ^ j / ((1 - θ⁻¹) ^ j * QAnalogue.qFactorial θ j) =
        (-ξ / ((1 - θ⁻¹) * ξ)) ^ j / QAnalogue.qFactorial θ j := by
      have hneg : (-1 : ℝ) / (1 - θ⁻¹) = -ξ / ((1 - θ⁻¹) * ξ) := by field_simp [hξ.ne']
      rw [← div_div, ← div_pow, hneg]
    have hexp : -posAlpha θ j * (-x) = θ * (1 - θ ^ j) / (1 - θ) * x := by
      rw [posAlpha_eq_mul_div hθ.ne']; ring
    rw [hcoeff, hexp]

/-- Exact formula correspondence for $\lambda$ in Theorem 1.1(iii) ($\theta < 0$,
$\xi \in (0, 1)$), matching line 205 of `Laplace.tex`. -/
lemma negLambda_eq_paper (θ ξ : ℝ) :
    negLambda θ ξ = Real.sqrt (ξ * (1 - ξ)) / qArctan (-θ) (Real.sqrt (ξ / (1 - ξ))) :=
  negLambda_def θ ξ

/-- Exact formula correspondence for $h_{\theta, \xi}$ in Theorem 1.1(iii) ($\theta < 0$,
$\xi \in (0, 1)$), matching lines 207–210 of `Laplace.tex`. -/
theorem hNeg_eq_paper {θ ξ : ℝ} (hξ0 : 0 < ξ) (hξ1 : ξ < 1) (x : ℝ) :
    hNeg θ ξ x =
      if 0 < x then
        (qCosShift (-θ) ((qArctan (-θ) (Real.sqrt (ξ / (1 - ξ))) : ℝ) : ℂ) (-x)).re
      else
        Real.sqrt (1 - ξ) / Real.sqrt ξ *
          (qSinShift (-θ) ((qArctan (-θ) (Real.sqrt (ξ / (1 - ξ))) : ℝ) : ℂ) x).re :=
  hNeg_eq_arctan θ ξ (hξ0 := hξ0) (hξ1 := hξ1) x

/-- Exact formula correspondence for $h_{\theta, 0}$ in Theorem 1.1(iv) ($\theta < 0$,
$\xi = 0$), matching lines 213–216 of `Laplace.tex`. -/
lemma hNegXiZero_eq_paper (θ x : ℝ) :
    hNegXiZero θ x = if 0 ≤ x then 1 else Real.exp (-θ * x) :=
  hNegXiZero_def θ x

/-- Exact formula correspondence for $h_{0, \xi} \equiv 1$ in Theorem 1.1(v) ($\theta = 0$,
$\xi \in [0, 1)$), matching line 218 of `Laplace.tex`. -/
lemma hThetaZero_eq_paper (x : ℝ) : hThetaZero x = 1 :=
  hThetaZero_apply x

/-! ### 2. Persistence exponent $\log \lambda = \lim_{n \to \infty} n^{-1} \log p_n^\xi(\theta)$ -/

/-- Extraction of the logarithmic persistence exponent $\lim_{n \to \infty} \frac{1}{n} \log p_n =
\log \lambda$ from sharp geometric asymptotics $p_n / (c_2 \lambda^{n + 1}) \to 1$ with
$c_2 > 0$ and $\lambda > 0$. -/
theorem tendsto_one_div_mul_log_of_asymptotic {p : ℕ → ℝ} {c₂ lam : ℝ}
    (hc₂ : 0 < c₂) (hlam : 0 < lam)
    (hp : Tendsto (fun n : ℕ ↦ p n / (c₂ * lam ^ (n + 1))) atTop (𝓝 1)) :
    Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ * Real.log (p n)) atTop (𝓝 (Real.log lam)) := by
  have hlog_ratio :
      Tendsto (fun n : ℕ ↦ Real.log (p n / (c₂ * lam ^ (n + 1)))) atTop (𝓝 0) := by
    simpa only [Function.comp_def, Real.log_one] using
      (Real.continuousAt_log one_ne_zero).tendsto.comp hp
  have hinv_tend : Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  have hterm1 :
      Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ * Real.log (p n / (c₂ * lam ^ (n + 1)))) atTop (𝓝 0) := by
    simpa only [mul_zero] using hinv_tend.mul hlog_ratio
  have hterm2 : Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ * Real.log c₂) atTop (𝓝 0) := by
    simpa only [zero_mul] using hinv_tend.mul_const (Real.log c₂)
  have hratio_n : Tendsto (fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ) * (n : ℝ)⁻¹) atTop (𝓝 1) := by
    have h1 : Tendsto (fun n : ℕ ↦ (1 : ℝ) + (n : ℝ)⁻¹) atTop (𝓝 (1 + 0)) :=
      tendsto_const_nhds.add hinv_tend
    rw [add_zero] at h1
    refine h1.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp hn)
    push_cast
    field_simp [hn_ne]
  have hterm3 :
      Tendsto (fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ) * (n : ℝ)⁻¹ * Real.log lam) atTop
        (𝓝 (Real.log lam)) := by
    simpa only [one_mul] using hratio_n.mul_const (Real.log lam)
  have hsum :
      Tendsto (fun n : ℕ ↦
        (n : ℝ)⁻¹ * Real.log (p n / (c₂ * lam ^ (n + 1))) + (n : ℝ)⁻¹ * Real.log c₂ +
          ((n + 1 : ℕ) : ℝ) * (n : ℝ)⁻¹ * Real.log lam)
        atTop (𝓝 (Real.log lam)) := by
    simpa only [zero_add] using (hterm1.add hterm2).add hterm3
  refine hsum.congr' ?_
  filter_upwards [eventually_ge_atTop 1, hp.eventually (lt_mem_nhds zero_lt_one)] with n hn hpos
  have hden_pos : 0 < c₂ * lam ^ (n + 1) := mul_pos hc₂ (pow_pos hlam (n + 1))
  have hp_pos : 0 < p n := by
    have := mul_pos hpos hden_pos
    rwa [div_mul_cancel₀ _ hden_pos.ne'] at this
  have hlog_p :
      Real.log (p n) =
        Real.log (p n / (c₂ * lam ^ (n + 1))) + Real.log c₂ +
          ((n + 1 : ℕ) : ℝ) * Real.log lam := by
    have heq : p n = (p n / (c₂ * lam ^ (n + 1))) * (c₂ * lam ^ (n + 1)) := by
      rw [div_mul_cancel₀ _ hden_pos.ne']
    conv_lhs => rw [heq]
    rw [Real.log_mul hpos.ne' hden_pos.ne', Real.log_mul hc₂.ne' (pow_ne_zero _ hlam.ne'),
      Real.log_pow]
    ring
  rw [hlog_p]
  ring

/-- Persistence exponent in regime (i) ($0 < \theta < 1$, $\xi \in [0, 1)$). -/
theorem tendsto_log_persistenceProb_i {θ ξ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1)
    (hξ0 : 0 ≤ ξ) (hξ1 : ξ < 1) :
    Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ * Real.log (persistenceProb ξ θ n)) atTop
      (𝓝 (Real.log ((1 - ξ) * (1 - θ)))) := by
  have hlam : 0 < (1 - ξ) * (1 - θ) := mul_pos (sub_pos.mpr hξ1) (sub_pos.mpr hθ1)
  have hq : ‖θ‖ < 1 := by rw [Real.norm_of_nonneg hθ0.le]; exact hθ1
  have hinf_pos : 0 < TauCeti.qPochhammerInf θ θ := by
    have hnn : 0 ≤ TauCeti.qPochhammerInf θ θ :=
      ge_of_tendsto (TauCeti.tendsto_qPochhammer hq θ)
        (Eventually.of_forall fun m ↦ (TauCeti.qPochhammer_pos hθ1 hθ0.le hθ1.le m).le)
    exact lt_of_le_of_ne hnn
      (TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq hq).symm
  have hlt_inv : -(ξ / ((1 - ξ) * (1 - θ))) < (1 - θ)⁻¹ :=
    lt_of_le_of_lt (neg_nonpos.mpr (div_nonneg hξ0 hlam.le)) (inv_pos.mpr (sub_pos.mpr hθ1))
  have hqe : 0 < (qExp θ⁻¹ ((ξ / ((1 - ξ) * (1 - θ)) : ℝ) : ℂ)).re := by
    have hinv : qExp θ⁻¹ ((ξ / ((1 - ξ) * (1 - θ)) : ℝ) : ℂ) =
        (qExp θ ((-(ξ / ((1 - ξ) * (1 - θ))) : ℝ) : ℂ))⁻¹ := by
      have h1 := qExp_eq_inv_qExp_inv (inv_pos.mpr hθ0) ((ξ / ((1 - ξ) * (1 - θ)) : ℝ) : ℂ)
      simpa [inv_inv] using h1
    have hre := qExp_re_pos_of_lt_one hθ0 hθ1 hlt_inv
    have him := qExp_real_im_zero hθ0 (-(ξ / ((1 - ξ) * (1 - θ))))
    have heq : qExp θ ((-(ξ / ((1 - ξ) * (1 - θ))) : ℝ) : ℂ) =
        ((qExp θ ((-(ξ / ((1 - ξ) * (1 - θ))) : ℝ) : ℂ)).re : ℂ) :=
      Complex.ext rfl (by simpa using him)
    rw [hinv, heq, ← Complex.ofReal_inv, Complex.ofReal_re]
    exact inv_pos.mpr hre
  exact tendsto_one_div_mul_log_of_asymptotic (mul_pos (inv_pos.mpr hinf_pos) hqe) hlam
    (tendsto_persistenceProb_div_of_lt_one hθ0 hθ1 hξ0 hξ1)

/-- Persistence exponent in regime (ii) ($\theta > 1$, $\xi \in (0, 1]$). -/
theorem tendsto_log_persistenceProb_ii {θ ξ : ℝ} (hθ : 1 < θ) (hξ0 : 0 < ξ) (hξ1 : ξ ≤ 1) :
    Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ * Real.log (persistenceProb ξ θ n)) atTop
      (𝓝 (Real.log ((1 - θ⁻¹) * ξ))) := by
  have hlam : 0 < (1 - θ⁻¹) * ξ := mul_pos (sub_pos.mpr (inv_lt_one_of_one_lt₀ hθ)) hξ0
  obtain ⟨hc₂, hp⟩ := tendsto_persistenceProb_div_of_gt_one hθ hξ0 hξ1
  exact tendsto_one_div_mul_log_of_asymptotic hc₂ hlam hp

/-- Persistence exponent in regime (iii) ($\theta < 0$, $\xi \in (0, 1)$). -/
theorem tendsto_log_persistenceProb_iii {θ ξ : ℝ} (hθ : θ < 0) (hξ0 : 0 < ξ) (hξ1 : ξ < 1) :
    Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ * Real.log (persistenceProb ξ θ n)) atTop
      (𝓝 (Real.log (negLambda θ ξ))) := by
  have hlam : 0 < negLambda θ ξ := negLambda_pos θ hξ0 hξ1
  have hc : 0 < negC θ ξ := negC_pos hθ hξ0 hξ1
  exact tendsto_one_div_mul_log_of_asymptotic (mul_pos hc hlam) hlam
    (tendsto_persistenceProb_div_neg hθ hξ0 hξ1)

/-- Persistence exponent in regime (iv) ($\theta < 0$, $\xi = 0$). -/
theorem tendsto_log_persistenceProb_iv {θ : ℝ} (hθ : θ < 0) :
    Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ * Real.log (persistenceProb 0 θ n)) atTop (𝓝 (Real.log 1)) := by
  rw [Real.log_one]
  exact tendsto_const_nhds.congr fun n ↦ by
    rw [persistenceProb_neg_theta_xi_zero hθ n, Real.log_one, mul_zero]

/-- Persistence exponent in regime (v) ($\theta = 0$, $\xi \in [0, 1)$). -/
theorem tendsto_log_persistenceProb_v {ξ : ℝ} (hξ0 : 0 ≤ ξ) (hξ1 : ξ < 1) :
    Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ * Real.log (persistenceProb ξ 0 n)) atTop
      (𝓝 (Real.log (1 - ξ))) := by
  have hlam : 0 < 1 - ξ := sub_pos.mpr hξ1
  refine tendsto_one_div_mul_log_of_asymptotic (inv_pos.mpr hlam) hlam ?_
  refine tendsto_const_nhds.congr fun n ↦ ?_
  rw [persistenceProb_theta_zero hξ0 hξ1.le n, pow_succ',
    ← mul_assoc (1 - ξ)⁻¹ (1 - ξ) ((1 - ξ) ^ n), inv_mul_cancel₀ hlam.ne', one_mul,
    div_self (pow_ne_zero n hlam.ne')]

/-! ### 3. Subtype-space Theorem 1.2(i) and i.i.d. $\mathrm{Exp}(1)$ representation -/

/-- Subtype-space version of Theorem 1.2(i) for `reducedLimKernelOn Set.univ MeasurableSet.univ`. -/
theorem theorem1_2_i_on {θ ξ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1) (hξ0 : 0 ≤ ξ) (hξ1 : ξ < 1) :
    IsProbabilityMeasure
        ((posSmallAR1Law θ).comap (Subtype.val : ↑(Set.univ : Set ℝ) → ℝ)) ∧
      (reducedLimKernelOn Set.univ MeasurableSet.univ θ ξ (hPosSmall θ ξ)
        ((1 - ξ) * (1 - θ))).Invariant
        ((posSmallAR1Law θ).comap (Subtype.val : ↑(Set.univ : Set ℝ) → ℝ)) ∧
      ∀ (π : Measure (Set.univ : Set ℝ)) [IsProbabilityMeasure π],
        (reducedLimKernelOn Set.univ MeasurableSet.univ θ ξ (hPosSmall θ ξ)
          ((1 - ξ) * (1 - θ))).Invariant π →
          π = (posSmallAR1Law θ).comap (Subtype.val : ↑(Set.univ : Set ℝ) → ℝ) := by
  let ν : Measure (Set.univ : Set ℝ) :=
    (posSmallAR1Law θ).comap (Subtype.val : ↑(Set.univ : Set ℝ) → ℝ)
  change IsProbabilityMeasure ν ∧
    (reducedLimKernelOn Set.univ MeasurableSet.univ θ ξ (hPosSmall θ ξ)
      ((1 - ξ) * (1 - θ))).Invariant ν ∧
    ∀ (π : Measure (Set.univ : Set ℝ)) [IsProbabilityMeasure π],
      (reducedLimKernelOn Set.univ MeasurableSet.univ θ ξ (hPosSmall θ ξ)
        ((1 - ξ) * (1 - θ))).Invariant π →
        π = ν
  have hemb : MeasurableEmbedding (Subtype.val : ↑(Set.univ : Set ℝ) → ℝ) :=
    MeasurableEmbedding.subtype_coe MeasurableSet.univ
  obtain ⟨huniq, _, hprob, hinv⟩ := theorem1_2_i hθ0 hθ1 hξ0 hξ1
  have hν_prob : IsProbabilityMeasure ν := by
    refine ⟨?_⟩
    rw [Measure.comap_apply Subtype.val Subtype.val_injective
      (fun _ ht ↦ hemb.measurableSet_image.mpr ht) _ MeasurableSet.univ,
      Subtype.coe_image_univ, measure_univ]
  let κ := reducedLimKernel θ ξ (hPosSmall θ ξ) ((1 - ξ) * (1 - θ))
  have hclosed : κ.IsClosedSet (Set.univ : Set ℝ) :=
    (Kernel.isClosedSet_def _ _).mpr fun _ _ ↦ by simp
  have hν_inv :
      (reducedLimKernelOn Set.univ MeasurableSet.univ θ ξ (hPosSmall θ ξ)
        ((1 - ξ) * (1 - θ))).Invariant ν := by
    rw [reducedLimKernelOn_def]
    exact (Kernel.invariant_comap_subtype_iff κ MeasurableSet.univ hclosed
      (posSmallAR1Law θ) (by simp)).mpr hinv
  refine ⟨hν_prob, hν_inv, fun π _ hπ ↦ ?_⟩
  have hmap_prob : IsProbabilityMeasure (π.map Subtype.val) :=
    ⟨by rw [Measure.map_apply measurable_subtype_coe MeasurableSet.univ, preimage_univ,
      measure_univ]⟩
  have hmap_inv : κ.Invariant (π.map Subtype.val) := by
    rw [reducedLimKernelOn_def] at hπ
    exact (Kernel.invariant_subtype_iff κ MeasurableSet.univ hclosed π).mp hπ
  have hmap_eq : π.map Subtype.val = posSmallAR1Law θ :=
    huniq.unique ⟨hmap_prob, hmap_inv⟩ ⟨hprob, hinv⟩
  ext s hs
  dsimp only [ν]
  rw [← hmap_eq, Measure.comap_apply Subtype.val Subtype.val_injective
    (fun _ ht ↦ hemb.measurableSet_image.mpr ht) _ hs,
    Measure.map_apply measurable_subtype_coe (hemb.measurableSet_image.mpr hs),
    Subtype.val_injective.preimage_image]

/-- The first coordinate of `expSeqMeasure` has law $\mathrm{Exp}(1)$. -/
lemma expSeqMeasure_map_zero_eq_expMeasure :
    expSeqMeasure.map (fun ω : ℕ → ℝ ↦ ω 0) = ProbabilityTheory.expMeasure 1 := by
  have : IsProbabilityMeasure (ProbabilityTheory.expMeasure (1 : ℝ)) :=
    isProbabilityMeasure_expMeasure zero_lt_one
  rw [expSeqMeasure_def]
  exact Measure.infinitePi_map_eval (fun _ : ℕ ↦ ProbabilityTheory.expMeasure 1) 0

private lemma aemeasurable_posSmall_sum_expSeq {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1) :
    AEMeasurable (fun ω : ℕ → ℝ ↦ (1 - θ) * ∑' k : ℕ, θ ^ k * ω k) expSeqMeasure := by
  have : IsProbabilityMeasure expSeqMeasure := isProbabilityMeasure_expSeqMeasure
  by_contra hnot
  have hne0 : expSeqMeasure ≠ 0 := IsProbabilityMeasure.ne_zero (μ := expSeqMeasure)
  have hdirac : posSmallAR1Law θ = Measure.dirac (Classical.ofNonempty : ℝ) := by
    rw [posSmallAR1Law_def]
    exact Measure.map_of_not_aemeasurable_of_ne_zero hnot hne0
  have hcf_dirac : ‖charFun (posSmallAR1Law θ) 1‖ = 1 := by
    rw [hdirac, charFun_apply_real, integral_dirac, ← Complex.ofReal_mul,
      Complex.norm_exp_ofReal_mul_I]
  have hrec := charFun_posSmallAR1Law_recur hθ0 hθ1 1
  have hnorm_recur : ‖charFun (posSmallAR1Law θ) 1‖ ≤
      ‖(1 : ℂ) / (1 - Complex.I * ((1 - θ) * 1 : ℝ))‖ := by
    have : IsProbabilityMeasure (posSmallAR1Law θ) := isProbabilityMeasure_posSmallAR1Law hθ0 hθ1
    rw [hrec, norm_mul]
    exact mul_le_of_le_one_left (norm_nonneg _) (norm_charFun_le_one (θ * 1))
  have hden_gt : 1 < ‖(1 : ℂ) - Complex.I * ((1 - θ) * 1 : ℝ)‖ := by
    have h1θ : 0 < 1 - θ := sub_pos.mpr hθ1
    have hre : ((1 : ℂ) - Complex.I * ((1 - θ) * 1 : ℝ)).re = 1 := by simp
    have him : ((1 : ℂ) - Complex.I * ((1 - θ) * 1 : ℝ)).im = -(1 - θ) := by simp
    have hsq : 1 < ‖(1 : ℂ) - Complex.I * ((1 - θ) * 1 : ℝ)‖ ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply, hre, him]
      nlinarith [sq_pos_of_pos h1θ]
    nlinarith [norm_nonneg ((1 : ℂ) - Complex.I * ((1 - θ) * 1 : ℝ))]
  have hcf_lt : ‖(1 : ℂ) / (1 - Complex.I * ((1 - θ) * 1 : ℝ))‖ < 1 := by
    rw [norm_div, norm_one]
    exact (div_lt_one (zero_lt_one.trans hden_gt)).mpr hden_gt
  linarith [hcf_dirac, hnorm_recur, hcf_lt]

private lemma map_comp_aemeasurable_of_eq_expSeq {α : Type*} [MeasurableSpace α]
    (P : Measure α) {E : ℕ → α → ℝ} (hEm : ∀ k : ℕ, Measurable (E k)) (hEind : iIndepFun E P)
    (hElaw : ∀ k : ℕ, P.map (E k) = ProbabilityTheory.expMeasure 1)
    {g : (ℕ → ℝ) → ℝ} (hg : AEMeasurable g expSeqMeasure) :
    P.map (fun ω ↦ g (fun k ↦ E k ω)) = expSeqMeasure.map g := by
  let Φ : α → (ℕ → ℝ) := fun ω k ↦ E k ω
  have hΦ_meas : Measurable Φ := Measurable.of_eval hEm
  have hΦ_law : P.map Φ = expSeqMeasure := by
    rw [hEind.map_fun_eq_infinitePi_map hEm, expSeqMeasure_def]
    congr 1
    exact funext hElaw
  let g' : (ℕ → ℝ) → ℝ := hg.mk g
  have hg'_meas : Measurable g' := hg.measurable_mk
  have hg'_ae : g =ᵐ[expSeqMeasure] g' := hg.ae_eq_mk
  obtain ⟨N, hN_sub, hN_meas, hN_zero⟩ := exists_measurable_superset_of_null hg'_ae
  have hae_comp : (fun ω ↦ g (Φ ω)) =ᵐ[P] fun ω ↦ g' (Φ ω) := by
    rw [EventuallyEq, ae_iff]
    have hsub : {ω : α | ¬ g (Φ ω) = g' (Φ ω)} ⊆ Φ ⁻¹' N := fun ω hω ↦ hN_sub hω
    refine measure_mono_null hsub ?_
    rw [← hΦ_law, Measure.map_apply hΦ_meas hN_meas] at hN_zero
    exact hN_zero
  rw [Measure.map_congr hae_comp, Measure.map_congr hg'_ae, ← hΦ_law]
  exact (Measure.map_map hg'_meas hΦ_meas).symm

/-- For any i.i.d. $\mathrm{Exp}(1)$ sequence $(E_k)_{k \ge 1}$ on an arbitrary probability space
$(\alpha, \mathbb{P})$ and $0 < \theta < 1$, the law of $(1 - \theta)\sum_{k=0}^\infty \theta^k
E_{k+1}$ equals `posSmallAR1Law θ`. -/
theorem map_iidExp_posSmall_eq_posSmallAR1Law {α : Type*} [MeasurableSpace α] (P : Measure α)
    (E : ℕ → α → ℝ) (hEm : ∀ k : ℕ, Measurable (E k)) (hEind : iIndepFun E P)
    (hElaw : ∀ k : ℕ, P.map (E k) = ProbabilityTheory.expMeasure 1)
    {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1) :
    P.map (fun ω ↦ (1 - θ) * ∑' k : ℕ, θ ^ k * E k ω) = posSmallAR1Law θ :=
  (map_comp_aemeasurable_of_eq_expSeq P hEm hEind hElaw
    (aemeasurable_posSmall_sum_expSeq hθ0 hθ1)).trans (posSmallAR1Law_def θ).symm

/-- For any i.i.d. $\mathrm{Exp}(1)$ sequence $(E_k)_{k \ge 1}$ on an arbitrary probability space
$(\alpha, \mathbb{P})$ and $\theta > 1$, the law of $-(1 - \theta^{-1})\sum_{k=0}^\infty
\theta^{-k} E_{k+1}$ equals `posLargeAR1Law θ`. -/
theorem map_iidExp_posLarge_eq_posLargeAR1Law {α : Type*} [MeasurableSpace α] (P : Measure α)
    (E : ℕ → α → ℝ) (hEm : ∀ k : ℕ, Measurable (E k)) (hEind : iIndepFun E P)
    (hElaw : ∀ k : ℕ, P.map (E k) = ProbabilityTheory.expMeasure 1)
    {θ : ℝ} (hθ : 1 < θ) :
    P.map (fun ω ↦ -(1 - θ⁻¹) * ∑' k : ℕ, θ⁻¹ ^ k * E k ω) = posLargeAR1Law θ := by
  have hinv0 : 0 < θ⁻¹ := inv_pos.mpr (zero_lt_one.trans hθ)
  have hinv1 : θ⁻¹ < 1 := inv_lt_one_of_one_lt₀ hθ
  let Φ : α → (ℕ → ℝ) := fun ω k ↦ E k ω
  have hΦ_meas : Measurable Φ := Measurable.of_eval hEm
  have hΦ_law : P.map Φ = expSeqMeasure := by
    rw [hEind.map_fun_eq_infinitePi_map hEm, expSeqMeasure_def]
    congr 1
    exact funext hElaw
  let g : (ℕ → ℝ) → ℝ := fun x ↦ (1 - θ⁻¹) * ∑' k : ℕ, θ⁻¹ ^ k * x k
  have hg : AEMeasurable g expSeqMeasure := aemeasurable_posSmall_sum_expSeq hinv0 hinv1
  let g' : (ℕ → ℝ) → ℝ := hg.mk g
  have hg'_meas : Measurable g' := hg.measurable_mk
  have hg'_ae : g =ᵐ[expSeqMeasure] g' := hg.ae_eq_mk
  obtain ⟨N, hN_sub, hN_meas, hN_zero⟩ := exists_measurable_superset_of_null hg'_ae
  have hae_comp : (fun ω ↦ -(1 - θ⁻¹) * ∑' k : ℕ, θ⁻¹ ^ k * E k ω) =ᵐ[P]
      (Neg.neg ∘ g' ∘ Φ) := by
    rw [EventuallyEq, ae_iff]
    have hsub :
        {ω : α | ¬ -(1 - θ⁻¹) * ∑' k : ℕ, θ⁻¹ ^ k * E k ω = (Neg.neg ∘ g' ∘ Φ) ω} ⊆ Φ ⁻¹' N := by
      intro ω hω
      refine hN_sub ?_
      dsimp only [Function.comp_apply, g]
      intro hEq
      apply hω
      change -(1 - θ⁻¹) * ∑' k : ℕ, θ⁻¹ ^ k * E k ω = -(g' (Φ ω))
      rw [← hEq]
      ring
    refine measure_mono_null hsub ?_
    rw [← hΦ_law, Measure.map_apply hΦ_meas hN_meas] at hN_zero
    exact hN_zero
  have hsmall := map_iidExp_posSmall_eq_posSmallAR1Law P E hEm hEind hElaw hinv0 hinv1
  have hae_neg_eq : (g' ∘ Φ) =ᵐ[P] fun ω ↦ (1 - θ⁻¹) * ∑' k : ℕ, θ⁻¹ ^ k * E k ω := by
    rw [EventuallyEq, ae_iff]
    have hsub : {ω : α | ¬ (g' ∘ Φ) ω = (1 - θ⁻¹) * ∑' k : ℕ, θ⁻¹ ^ k * E k ω} ⊆ Φ ⁻¹' N :=
      fun ω hω ↦ hN_sub fun h ↦ hω h.symm
    refine measure_mono_null hsub ?_
    rw [← hΦ_law, Measure.map_apply hΦ_meas hN_meas] at hN_zero
    exact hN_zero
  rw [posLargeAR1Law_def, Measure.map_congr hae_comp,
    ← Measure.map_map measurable_neg (hg'_meas.comp hΦ_meas),
    Measure.map_congr hae_neg_eq, hsmall]

/-! ### 4. Unified Theorems 1.1 (`maintheorem`) and 1.2 (`invariant_distribution`) -/

/-- Parameter regimes (i)–(v) of Theorems 1.1 and 1.2 of `arXiv:2609.08794`. -/
def IsMainRegime (θ ξ : ℝ) (Ω : Set ℝ) : Prop :=
  ((0 < θ ∧ θ < 1) ∧ (0 ≤ ξ ∧ ξ < 1) ∧ Ω = Set.univ) ∨
  (1 < θ ∧ (0 < ξ ∧ ξ ≤ 1) ∧ Ω = Set.Iio 0) ∨
  (θ < 0 ∧ (0 < ξ ∧ ξ < 1) ∧ Ω = Set.univ) ∨
  (θ < 0 ∧ ξ = 0 ∧ Ω = Set.univ) ∨
  (θ = 0 ∧ (0 ≤ ξ ∧ ξ < 1) ∧ Ω = Set.univ)

@[simp]
lemma isMainRegime_iff (θ ξ : ℝ) (Ω : Set ℝ) :
    IsMainRegime θ ξ Ω ↔
      ((0 < θ ∧ θ < 1) ∧ (0 ≤ ξ ∧ ξ < 1) ∧ Ω = Set.univ) ∨
      (1 < θ ∧ (0 < ξ ∧ ξ ≤ 1) ∧ Ω = Set.Iio 0) ∨
      (θ < 0 ∧ (0 < ξ ∧ ξ < 1) ∧ Ω = Set.univ) ∨
      (θ < 0 ∧ ξ = 0 ∧ Ω = Set.univ) ∨
      (θ = 0 ∧ (0 ≤ ξ ∧ ξ < 1) ∧ Ω = Set.univ) := by
  unfold IsMainRegime; rfl

lemma isMainRegime_measurableSet {θ ξ : ℝ} {Ω : Set ℝ} (h : IsMainRegime θ ξ Ω) :
    MeasurableSet Ω := by
  rcases h with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩
  · exact MeasurableSet.univ
  · exact measurableSet_Iio
  · exact MeasurableSet.univ
  · exact MeasurableSet.univ
  · exact MeasurableSet.univ

/-- Persistence rate $\lambda$ across parameter regimes (i)–(v) of Theorem 1.1. -/
noncomputable def regimeLambda (θ ξ : ℝ) : ℝ :=
  if 0 < θ ∧ θ < 1 then (1 - ξ) * (1 - θ)
  else if 1 < θ then (1 - θ⁻¹) * ξ
  else if θ < 0 ∧ 0 < ξ then negLambda θ ξ
  else if θ < 0 then 1
  else 1 - ξ

/-- Right eigenfunction $h$ across parameter regimes (i)–(v) of Theorem 1.1. -/
noncomputable def regimeEigenfunction (θ ξ : ℝ) : ℝ → ℝ :=
  if 0 < θ ∧ θ < 1 then hPosSmall θ ξ
  else if 1 < θ then hPosLarge θ ξ
  else if θ < 0 ∧ 0 < ξ then hNeg θ ξ
  else if θ < 0 then hNegXiZero θ
  else hThetaZero

lemma regimeLambda_posSmall {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1) (ξ : ℝ) :
    regimeLambda θ ξ = (1 - ξ) * (1 - θ) := by
  rw [regimeLambda, ite_eq_left_iff.mpr fun h ↦ absurd ⟨hθ0, hθ1⟩ h]

lemma regimeLambda_posLarge {θ : ℝ} (hθ : 1 < θ) (ξ : ℝ) :
    regimeLambda θ ξ = (1 - θ⁻¹) * ξ := by
  have hn : ¬ (0 < θ ∧ θ < 1) := fun h ↦ by linarith
  rw [regimeLambda, ite_eq_right_iff.mpr fun h ↦ absurd h hn,
    ite_eq_left_iff.mpr fun h ↦ absurd hθ h]

lemma regimeLambda_neg {θ ξ : ℝ} (hθ : θ < 0) (hξ : 0 < ξ) :
    regimeLambda θ ξ = negLambda θ ξ := by
  have h1 : ¬ (0 < θ ∧ θ < 1) := fun h ↦ by linarith
  have h2 : ¬ (1 < θ) := by linarith
  rw [regimeLambda, ite_eq_right_iff.mpr fun h ↦ absurd h h1,
    ite_eq_right_iff.mpr fun h ↦ absurd h h2, ite_eq_left_iff.mpr fun h ↦ absurd ⟨hθ, hξ⟩ h]

lemma regimeLambda_negXiZero {θ : ℝ} (hθ : θ < 0) : regimeLambda θ 0 = 1 := by
  have h1 : ¬ (0 < θ ∧ θ < 1) := fun h ↦ by linarith
  have h2 : ¬ (1 < θ) := by linarith
  have h3 : ¬ (θ < 0 ∧ (0 : ℝ) < 0) := fun h ↦ lt_irrefl (0 : ℝ) h.2
  rw [regimeLambda, ite_eq_right_iff.mpr fun h ↦ absurd h h1,
    ite_eq_right_iff.mpr fun h ↦ absurd h h2, ite_eq_right_iff.mpr fun h ↦ absurd h h3,
    ite_eq_left_iff.mpr fun h ↦ absurd hθ h]

lemma regimeLambda_thetaZero (ξ : ℝ) : regimeLambda 0 ξ = 1 - ξ := by
  have h1 : ¬ ((0 : ℝ) < 0 ∧ (0 : ℝ) < 1) := fun h ↦ lt_irrefl (0 : ℝ) h.1
  have h2 : ¬ ((1 : ℝ) < 0) := by norm_num
  have h3 : ¬ ((0 : ℝ) < 0 ∧ 0 < ξ) := fun h ↦ lt_irrefl (0 : ℝ) h.1
  have h4 : ¬ ((0 : ℝ) < 0) := lt_irrefl 0
  rw [regimeLambda, ite_eq_right_iff.mpr fun h ↦ absurd h h1,
    ite_eq_right_iff.mpr fun h ↦ absurd h h2, ite_eq_right_iff.mpr fun h ↦ absurd h h3,
    ite_eq_right_iff.mpr fun h ↦ absurd h h4]

lemma regimeEigenfunction_posSmall {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1) (ξ : ℝ) :
    regimeEigenfunction θ ξ = hPosSmall θ ξ := by
  rw [regimeEigenfunction, ite_eq_left_iff.mpr fun h ↦ absurd ⟨hθ0, hθ1⟩ h]

lemma regimeEigenfunction_posLarge {θ : ℝ} (hθ : 1 < θ) (ξ : ℝ) :
    regimeEigenfunction θ ξ = hPosLarge θ ξ := by
  have hn : ¬ (0 < θ ∧ θ < 1) := fun h ↦ by linarith
  rw [regimeEigenfunction, ite_eq_right_iff.mpr fun h ↦ absurd h hn,
    ite_eq_left_iff.mpr fun h ↦ absurd hθ h]

lemma regimeEigenfunction_neg {θ ξ : ℝ} (hθ : θ < 0) (hξ : 0 < ξ) :
    regimeEigenfunction θ ξ = hNeg θ ξ := by
  have h1 : ¬ (0 < θ ∧ θ < 1) := fun h ↦ by linarith
  have h2 : ¬ (1 < θ) := by linarith
  rw [regimeEigenfunction, ite_eq_right_iff.mpr fun h ↦ absurd h h1,
    ite_eq_right_iff.mpr fun h ↦ absurd h h2, ite_eq_left_iff.mpr fun h ↦ absurd ⟨hθ, hξ⟩ h]

lemma regimeEigenfunction_negXiZero {θ : ℝ} (hθ : θ < 0) :
    regimeEigenfunction θ 0 = hNegXiZero θ := by
  have h1 : ¬ (0 < θ ∧ θ < 1) := fun h ↦ by linarith
  have h2 : ¬ (1 < θ) := by linarith
  have h3 : ¬ (θ < 0 ∧ (0 : ℝ) < 0) := fun h ↦ lt_irrefl (0 : ℝ) h.2
  rw [regimeEigenfunction, ite_eq_right_iff.mpr fun h ↦ absurd h h1,
    ite_eq_right_iff.mpr fun h ↦ absurd h h2, ite_eq_right_iff.mpr fun h ↦ absurd h h3,
    ite_eq_left_iff.mpr fun h ↦ absurd hθ h]

lemma regimeEigenfunction_thetaZero (ξ : ℝ) : regimeEigenfunction 0 ξ = hThetaZero := by
  have h1 : ¬ ((0 : ℝ) < 0 ∧ (0 : ℝ) < 1) := fun h ↦ lt_irrefl (0 : ℝ) h.1
  have h2 : ¬ ((1 : ℝ) < 0) := by norm_num
  have h3 : ¬ ((0 : ℝ) < 0 ∧ 0 < ξ) := fun h ↦ lt_irrefl (0 : ℝ) h.1
  have h4 : ¬ ((0 : ℝ) < 0) := lt_irrefl 0
  rw [regimeEigenfunction, ite_eq_right_iff.mpr fun h ↦ absurd h h1,
    ite_eq_right_iff.mpr fun h ↦ absurd h h2, ite_eq_right_iff.mpr fun h ↦ absurd h h3,
    ite_eq_right_iff.mpr fun h ↦ absurd h h4]

/-- **Theorem 1.1 (`maintheorem` and persistence exponent)** of `arXiv:2609.08794`:
for any $(\theta, \xi, \Omega)$ belonging to one of parameter regimes `(i)–(v)` (with
$\theta \neq 1$, $\xi \in [0, 1]$, $\Omega \in \{\mathbb{R}, (-\infty, 0)\}$), the conditioned
MA(1) chain exists in the limit as a time-homogeneous Markov chain on $\Omega$ with reduced Doob
$h$-transform transition kernel built from `(regimeEigenfunction θ ξ, regimeLambda θ ξ)`, where
$\lambda$ and $h$ satisfy the right eigenfunction equation, equal the explicit formulas of
`(i)–(v)`, and determine the persistence exponent
$\lim_{n \to \infty} n^{-1} \log p_n^\xi(\theta) = \log \lambda$. -/
theorem theorem1_1 {θ ξ : ℝ} {Ω : Set ℝ} (hreg : IsMainRegime θ ξ Ω) :
    0 < regimeLambda θ ξ ∧
      IsRightEigenfunction θ ξ (regimeLambda θ ξ) (regimeEigenfunction θ ξ) ∧
      (∃ (hmk : IsMarkovKernel (reducedLimKernelOn Ω (isMainRegime_measurableSet hreg) θ ξ
          (regimeEigenfunction θ ξ) (regimeLambda θ ξ))),
        @HasLimitingCondChain Ω θ ξ
          (reducedLimKernelOn Ω (isMainRegime_measurableSet hreg) θ ξ
            (regimeEigenfunction θ ξ) (regimeLambda θ ξ)) hmk) ∧
      Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ * Real.log (persistenceProb ξ θ n)) atTop
        (𝓝 (Real.log (regimeLambda θ ξ))) ∧
      ((0 < θ ∧ θ < 1 → 0 ≤ ξ ∧ ξ < 1 →
        Ω = Set.univ ∧ regimeLambda θ ξ = (1 - ξ) * (1 - θ) ∧
          regimeEigenfunction θ ξ = hPosSmall θ ξ) ∧
      (1 < θ → 0 < ξ ∧ ξ ≤ 1 →
        Ω = Set.Iio 0 ∧ regimeLambda θ ξ = (1 - θ⁻¹) * ξ ∧
          regimeEigenfunction θ ξ = hPosLarge θ ξ) ∧
      (θ < 0 → 0 < ξ ∧ ξ < 1 →
        Ω = Set.univ ∧ regimeLambda θ ξ = negLambda θ ξ ∧
          regimeEigenfunction θ ξ = hNeg θ ξ) ∧
      (θ < 0 → ξ = 0 →
        Ω = Set.univ ∧ regimeLambda θ ξ = 1 ∧
          regimeEigenfunction θ ξ = hNegXiZero θ) ∧
      (θ = 0 → 0 ≤ ξ ∧ ξ < 1 →
        Ω = Set.univ ∧ regimeLambda θ ξ = 1 - ξ ∧
          regimeEigenfunction θ ξ = hThetaZero)) := by
  let hΩ : MeasurableSet Ω := isMainRegime_measurableSet hreg
  let lam : ℝ := regimeLambda θ ξ
  let h : ℝ → ℝ := regimeEigenfunction θ ξ
  let κ' : Kernel Ω Ω := reducedLimKernelOn Ω hΩ θ ξ h lam
  change 0 < lam ∧
    IsRightEigenfunction θ ξ lam h ∧
    (∃ (hmk : IsMarkovKernel κ'), @HasLimitingCondChain Ω θ ξ κ' hmk) ∧
    Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ * Real.log (persistenceProb ξ θ n)) atTop
      (𝓝 (Real.log lam)) ∧
    ((0 < θ ∧ θ < 1 → 0 ≤ ξ ∧ ξ < 1 →
      Ω = Set.univ ∧ lam = (1 - ξ) * (1 - θ) ∧ h = hPosSmall θ ξ) ∧
    (1 < θ → 0 < ξ ∧ ξ ≤ 1 →
      Ω = Set.Iio 0 ∧ lam = (1 - θ⁻¹) * ξ ∧ h = hPosLarge θ ξ) ∧
    (θ < 0 → 0 < ξ ∧ ξ < 1 →
      Ω = Set.univ ∧ lam = negLambda θ ξ ∧ h = hNeg θ ξ) ∧
    (θ < 0 → ξ = 0 →
      Ω = Set.univ ∧ lam = 1 ∧ h = hNegXiZero θ) ∧
    (θ = 0 → 0 ≤ ξ ∧ ξ < 1 →
      Ω = Set.univ ∧ lam = 1 - ξ ∧ h = hThetaZero))
  have hbranches :
      (0 < θ ∧ θ < 1 → 0 ≤ ξ ∧ ξ < 1 →
        Ω = Set.univ ∧ lam = (1 - ξ) * (1 - θ) ∧ h = hPosSmall θ ξ) ∧
      (1 < θ → 0 < ξ ∧ ξ ≤ 1 →
        Ω = Set.Iio 0 ∧ lam = (1 - θ⁻¹) * ξ ∧ h = hPosLarge θ ξ) ∧
      (θ < 0 → 0 < ξ ∧ ξ < 1 →
        Ω = Set.univ ∧ lam = negLambda θ ξ ∧ h = hNeg θ ξ) ∧
      (θ < 0 → ξ = 0 →
        Ω = Set.univ ∧ lam = 1 ∧ h = hNegXiZero θ) ∧
      (θ = 0 → 0 ≤ ξ ∧ ξ < 1 →
        Ω = Set.univ ∧ lam = 1 - ξ ∧ h = hThetaZero) := by
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · rintro ⟨hθ0, hθ1⟩ _
      rcases hreg with ⟨_, _, hΩu⟩ | ⟨hgt, _, _⟩ | ⟨hlt, _, _⟩ | ⟨hlt, _, _⟩ | ⟨hz, _, _⟩
      · exact ⟨hΩu, regimeLambda_posSmall hθ0 hθ1 ξ, regimeEigenfunction_posSmall hθ0 hθ1 ξ⟩
      · exfalso; linarith
      · exfalso; linarith
      · exfalso; linarith
      · exfalso; linarith
    · rintro hθ _
      rcases hreg with ⟨⟨_, hθ1⟩, _, _⟩ | ⟨_, _, hΩi⟩ | ⟨hlt, _, _⟩ | ⟨hlt, _, _⟩ | ⟨hz, _, _⟩
      · exfalso; linarith
      · exact ⟨hΩi, regimeLambda_posLarge hθ ξ, regimeEigenfunction_posLarge hθ ξ⟩
      · exfalso; linarith
      · exfalso; linarith
      · exfalso; linarith
    · rintro hθ ⟨hξ0, _⟩
      rcases hreg with ⟨⟨hθ0, _⟩, _, _⟩ | ⟨hgt, _, _⟩ | ⟨_, _, hΩu⟩ | ⟨_, hξz, _⟩ | ⟨hz, _, _⟩
      · exfalso; linarith
      · exfalso; linarith
      · exact ⟨hΩu, regimeLambda_neg hθ hξ0, regimeEigenfunction_neg hθ hξ0⟩
      · exfalso; linarith
      · exfalso; linarith
    · rintro hθ rfl
      rcases hreg with ⟨⟨hθ0, _⟩, _, _⟩ | ⟨hgt, _, _⟩ | ⟨_, ⟨hξ0, _⟩, _⟩ | ⟨_, _, hΩu⟩ |
          ⟨hz, _, _⟩
      · exfalso; linarith
      · exfalso; linarith
      · exfalso; linarith
      · exact ⟨hΩu, regimeLambda_negXiZero hθ, regimeEigenfunction_negXiZero hθ⟩
      · exfalso; linarith
    · rintro rfl _
      rcases hreg with ⟨⟨hθ0, _⟩, _, _⟩ | ⟨hgt, _, _⟩ | ⟨hlt, _, _⟩ | ⟨hlt, _, _⟩ | ⟨_, _, hΩu⟩
      · exfalso; linarith
      · exfalso; linarith
      · exfalso; linarith
      · exfalso; linarith
      · exact ⟨hΩu, regimeLambda_thetaZero ξ, regimeEigenfunction_thetaZero ξ⟩
  rcases hreg with ⟨⟨hθ0, hθ1⟩, ⟨hξ0, hξ1⟩, rfl⟩ | ⟨hθ, ⟨hξ0, hξ1⟩, rfl⟩ |
      ⟨hθ, ⟨hξ0, hξ1⟩, rfl⟩ | ⟨hθ, rfl, rfl⟩ | ⟨rfl, ⟨hξ0, hξ1⟩, rfl⟩
  · have hlam_eq : lam = (1 - ξ) * (1 - θ) := regimeLambda_posSmall hθ0 hθ1 ξ
    have hh_eq : h = hPosSmall θ ξ := regimeEigenfunction_posSmall hθ0 hθ1 ξ
    have hlam_pos : 0 < lam := hlam_eq ▸ mul_pos (sub_pos.mpr hξ1) (sub_pos.mpr hθ1)
    have hκ : κ' =
        reducedLimKernelOn Set.univ MeasurableSet.univ θ ξ (hPosSmall θ ξ)
          ((1 - ξ) * (1 - θ)) := by
      dsimp only [κ']; rw [hlam_eq, hh_eq]
    refine ⟨hlam_pos, ?_, ?_, ?_, hbranches⟩
    · rw [hlam_eq, hh_eq]; exact isRightEigenfunction_hPosSmall hθ0 hθ1 hξ0 hξ1
    · rw [hκ]
      exact ⟨isMarkovKernel_reducedLimKernel_posSmall hθ0 hθ1 hξ0 hξ1,
        theorem1_1_i hθ0 hθ1 hξ0 hξ1⟩
    · rw [hlam_eq]; exact tendsto_log_persistenceProb_i hθ0 hθ1 hξ0 hξ1
  · have hlam_eq : lam = (1 - θ⁻¹) * ξ := regimeLambda_posLarge hθ ξ
    have hh_eq : h = hPosLarge θ ξ := regimeEigenfunction_posLarge hθ ξ
    have hlam_pos : 0 < lam :=
      hlam_eq ▸ mul_pos (sub_pos.mpr (inv_lt_one_of_one_lt₀ hθ)) hξ0
    have hκ : κ' =
        reducedLimKernelOn (Set.Iio 0) measurableSet_Iio θ ξ (hPosLarge θ ξ)
          ((1 - θ⁻¹) * ξ) := by
      dsimp only [κ']; rw [hlam_eq, hh_eq]
    refine ⟨hlam_pos, ?_, ?_, ?_, hbranches⟩
    · rw [hlam_eq, hh_eq]; exact isRightEigenfunction_hPosLarge hθ hξ0 hξ1
    · rw [hκ]
      exact ⟨isMarkovKernel_reducedLimKernelOn_posLarge hθ hξ0 hξ1,
        theorem1_1_ii hθ hξ0 hξ1⟩
    · rw [hlam_eq]; exact tendsto_log_persistenceProb_ii hθ hξ0 hξ1
  · have hlam_eq : lam = negLambda θ ξ := regimeLambda_neg hθ hξ0
    have hh_eq : h = hNeg θ ξ := regimeEigenfunction_neg hθ hξ0
    have hlam_pos : 0 < lam := hlam_eq ▸ negLambda_pos θ hξ0 hξ1
    have hκ : κ' =
        reducedLimKernelOn Set.univ MeasurableSet.univ θ ξ (hNeg θ ξ) (negLambda θ ξ) := by
      dsimp only [κ']; rw [hlam_eq, hh_eq]
    refine ⟨hlam_pos, ?_, ?_, ?_, hbranches⟩
    · rw [hlam_eq, hh_eq]; exact isRightEigenfunction_hNeg hθ hξ0 hξ1
    · rw [hκ]
      exact ⟨isMarkovKernel_reducedLimKernelOn_neg hθ hξ0 hξ1, theorem1_1_iii hθ hξ0 hξ1⟩
    · rw [hlam_eq]; exact tendsto_log_persistenceProb_iii hθ hξ0 hξ1
  · have hlam_eq : lam = 1 := regimeLambda_negXiZero hθ
    have hh_eq : h = hNegXiZero θ := regimeEigenfunction_negXiZero hθ
    have hlam_pos : 0 < lam := hlam_eq ▸ one_pos
    have hκ : κ' = reducedLimKernelOn Set.univ MeasurableSet.univ θ 0 (hNegXiZero θ) 1 := by
      dsimp only [κ']; rw [hlam_eq, hh_eq]
    refine ⟨hlam_pos, ?_, ?_, ?_, hbranches⟩
    · rw [hlam_eq, hh_eq]; exact isRightEigenfunction_hNegXiZero hθ
    · rw [hκ]
      exact ⟨isMarkovKernel_reducedLimKernelOn_negXiZero hθ, theorem1_1_iv hθ⟩
    · rw [hlam_eq]; exact tendsto_log_persistenceProb_iv hθ
  · have hlam_eq : lam = 1 - ξ := regimeLambda_thetaZero ξ
    have hh_eq : h = hThetaZero := regimeEigenfunction_thetaZero ξ
    have hlam_pos : 0 < lam := hlam_eq ▸ sub_pos.mpr hξ1
    have hh_fun : hThetaZero = fun _ : ℝ ↦ (1 : ℝ) := hThetaZero_def
    have hκ : κ' =
        reducedLimKernelOn Set.univ MeasurableSet.univ 0 ξ (fun _ ↦ 1) (1 - ξ) := by
      dsimp only [κ']; rw [hlam_eq, hh_eq, hh_fun]
    refine ⟨hlam_pos, ?_, ?_, ?_, hbranches⟩
    · rw [hlam_eq, hh_eq, hh_fun]; exact isRightEigenfunction_theta_zero ξ
    · rw [hκ]
      exact ⟨isMarkovKernel_reducedLimKernelOn_theta_zero hξ0 hξ1, theorem1_1_v hξ0 hξ1⟩
    · rw [hlam_eq]; exact tendsto_log_persistenceProb_v hξ0 hξ1

/-- Pushforward invariant probability measure on $\mathbb{R}$ across regimes `(i)–(v)`. -/
noncomputable def regimeInvariantMeasureReal (θ ξ : ℝ) : Measure ℝ :=
  if 0 < θ ∧ θ < 1 then posSmallAR1Law θ
  else if 1 < θ then posLargeAR1Law θ
  else if θ < 0 ∧ 0 < ξ then negInvariantMeasure θ ξ
  else ProbabilityTheory.expMeasure 1

/-- Unique invariant probability measure $\pi$ on $\Omega$ across regimes `(i)–(v)`. -/
noncomputable def regimeInvariantMeasure (θ ξ : ℝ) (Ω : Set ℝ) : Measure Ω :=
  (regimeInvariantMeasureReal θ ξ).comap Subtype.val

lemma regimeInvariantMeasureReal_posSmall {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1) (ξ : ℝ) :
    regimeInvariantMeasureReal θ ξ = posSmallAR1Law θ := by
  rw [regimeInvariantMeasureReal, ite_eq_left_iff.mpr fun h ↦ absurd ⟨hθ0, hθ1⟩ h]

lemma regimeInvariantMeasureReal_posLarge {θ : ℝ} (hθ : 1 < θ) (ξ : ℝ) :
    regimeInvariantMeasureReal θ ξ = posLargeAR1Law θ := by
  have hn : ¬ (0 < θ ∧ θ < 1) := fun h ↦ by linarith
  rw [regimeInvariantMeasureReal, ite_eq_right_iff.mpr fun h ↦ absurd h hn,
    ite_eq_left_iff.mpr fun h ↦ absurd hθ h]

lemma regimeInvariantMeasureReal_neg {θ ξ : ℝ} (hθ : θ < 0) (hξ : 0 < ξ) :
    regimeInvariantMeasureReal θ ξ = negInvariantMeasure θ ξ := by
  have h1 : ¬ (0 < θ ∧ θ < 1) := fun h ↦ by linarith
  have h2 : ¬ (1 < θ) := by linarith
  rw [regimeInvariantMeasureReal, ite_eq_right_iff.mpr fun h ↦ absurd h h1,
    ite_eq_right_iff.mpr fun h ↦ absurd h h2, ite_eq_left_iff.mpr fun h ↦ absurd ⟨hθ, hξ⟩ h]

lemma regimeInvariantMeasureReal_negXiZero {θ : ℝ} (hθ : θ < 0) :
    regimeInvariantMeasureReal θ 0 = ProbabilityTheory.expMeasure 1 := by
  have h1 : ¬ (0 < θ ∧ θ < 1) := fun h ↦ by linarith
  have h2 : ¬ (1 < θ) := by linarith
  have h3 : ¬ (θ < 0 ∧ (0 : ℝ) < 0) := fun h ↦ lt_irrefl (0 : ℝ) h.2
  rw [regimeInvariantMeasureReal, ite_eq_right_iff.mpr fun h ↦ absurd h h1,
    ite_eq_right_iff.mpr fun h ↦ absurd h h2, ite_eq_right_iff.mpr fun h ↦ absurd h h3]

lemma regimeInvariantMeasureReal_thetaZero (ξ : ℝ) :
    regimeInvariantMeasureReal 0 ξ = ProbabilityTheory.expMeasure 1 := by
  have h1 : ¬ ((0 : ℝ) < 0 ∧ (0 : ℝ) < 1) := fun h ↦ lt_irrefl (0 : ℝ) h.1
  have h2 : ¬ ((1 : ℝ) < 0) := by norm_num
  have h3 : ¬ ((0 : ℝ) < 0 ∧ 0 < ξ) := fun h ↦ lt_irrefl (0 : ℝ) h.1
  rw [regimeInvariantMeasureReal, ite_eq_right_iff.mpr fun h ↦ absurd h h1,
    ite_eq_right_iff.mpr fun h ↦ absurd h h2, ite_eq_right_iff.mpr fun h ↦ absurd h h3]

/-- **Theorem 1.2 (`invariant_distribution`)** of `arXiv:2609.08794`:
for any probability space $(\alpha, \mathbb{P})$ carrying an i.i.d. $\mathrm{Exp}(1)$ sequence
$(E_k)_{k \ge 1}$ and any $(\theta, \xi, \Omega)$ in regimes `(i)–(v)`, the reduced Doob
$h$-transform kernel on $\Omega$ admits a unique invariant probability measure $\pi$ on $\Omega$,
namely `regimeInvariantMeasure θ ξ Ω`, whose pushforward $\pi \circ \iota^{-1}$ to $\mathbb{R}$
matches the explicit representations `(i)–(v)`. -/
theorem theorem1_2 {α : Type*} [MeasurableSpace α] (P : Measure α) (E : ℕ → α → ℝ)
    (hEm : ∀ k : ℕ, Measurable (E k)) (hEind : iIndepFun E P)
    (hElaw : ∀ k : ℕ, P.map (E k) = ProbabilityTheory.expMeasure 1)
    {θ ξ : ℝ} {Ω : Set ℝ} (hreg : IsMainRegime θ ξ Ω) :
    (∃! μ : Measure Ω, IsProbabilityMeasure μ ∧
        (reducedLimKernelOn Ω (isMainRegime_measurableSet hreg) θ ξ
          (regimeEigenfunction θ ξ) (regimeLambda θ ξ)).Invariant μ) ∧
      IsProbabilityMeasure (regimeInvariantMeasure θ ξ Ω) ∧
      (reducedLimKernelOn Ω (isMainRegime_measurableSet hreg) θ ξ
        (regimeEigenfunction θ ξ) (regimeLambda θ ξ)).Invariant
        (regimeInvariantMeasure θ ξ Ω) ∧
      ((0 < θ ∧ θ < 1 → 0 ≤ ξ ∧ ξ < 1 →
        (regimeInvariantMeasure θ ξ Ω).map Subtype.val =
          P.map (fun ω ↦ (1 - θ) * ∑' k : ℕ, θ ^ k * E k ω)) ∧
      (1 < θ → 0 < ξ ∧ ξ ≤ 1 →
        (regimeInvariantMeasure θ ξ Ω).map Subtype.val =
          P.map (fun ω ↦ -(1 - θ⁻¹) * ∑' k : ℕ, θ⁻¹ ^ k * E k ω)) ∧
      (θ < 0 → 0 < ξ ∧ ξ < 1 →
        (regimeInvariantMeasure θ ξ Ω).map Subtype.val = negInvariantMeasure θ ξ) ∧
      (θ < 0 → ξ = 0 →
        (regimeInvariantMeasure θ ξ Ω).map Subtype.val = P.map (fun ω ↦ E 0 ω)) ∧
      (θ = 0 → 0 ≤ ξ ∧ ξ < 1 →
        (regimeInvariantMeasure θ ξ Ω).map Subtype.val = P.map (fun ω ↦ E 0 ω))) := by
  let hΩ : MeasurableSet Ω := isMainRegime_measurableSet hreg
  let κ' : Kernel Ω Ω :=
    reducedLimKernelOn Ω hΩ θ ξ (regimeEigenfunction θ ξ) (regimeLambda θ ξ)
  let π : Measure Ω := regimeInvariantMeasure θ ξ Ω
  change (∃! μ : Measure Ω, IsProbabilityMeasure μ ∧ κ'.Invariant μ) ∧
    IsProbabilityMeasure π ∧
    κ'.Invariant π ∧
    ((0 < θ ∧ θ < 1 → 0 ≤ ξ ∧ ξ < 1 →
      π.map Subtype.val = P.map (fun ω ↦ (1 - θ) * ∑' k : ℕ, θ ^ k * E k ω)) ∧
    (1 < θ → 0 < ξ ∧ ξ ≤ 1 →
      π.map Subtype.val = P.map (fun ω ↦ -(1 - θ⁻¹) * ∑' k : ℕ, θ⁻¹ ^ k * E k ω)) ∧
    (θ < 0 → 0 < ξ ∧ ξ < 1 →
      π.map Subtype.val = negInvariantMeasure θ ξ) ∧
    (θ < 0 → ξ = 0 →
      π.map Subtype.val = P.map (fun ω ↦ E 0 ω)) ∧
    (θ = 0 → 0 ≤ ξ ∧ ξ < 1 →
      π.map Subtype.val = P.map (fun ω ↦ E 0 ω)))
  have hmap_univ : ∀ (μ : Measure ℝ),
      (μ.comap (Subtype.val : ↑(Set.univ : Set ℝ) → ℝ)).map Subtype.val = μ := fun μ ↦ by
    ext s hs
    have hemb : MeasurableEmbedding (Subtype.val : ↑(Set.univ : Set ℝ) → ℝ) :=
      MeasurableEmbedding.subtype_coe (MeasurableSet.univ : MeasurableSet (Set.univ : Set ℝ))
    rw [Measure.map_apply measurable_subtype_coe hs,
      Measure.comap_apply Subtype.val Subtype.val_injective
        (fun _ ht ↦ hemb.measurableSet_image.mpr ht) _ (measurable_subtype_coe hs)]
    have himg : Subtype.val '' ((Subtype.val : ↑(Set.univ : Set ℝ) → ℝ) ⁻¹' s) = s := by
      ext x; simp
    rw [himg]
  have hbranches :
      (0 < θ ∧ θ < 1 → 0 ≤ ξ ∧ ξ < 1 →
        π.map Subtype.val = P.map (fun ω ↦ (1 - θ) * ∑' k : ℕ, θ ^ k * E k ω)) ∧
      (1 < θ → 0 < ξ ∧ ξ ≤ 1 →
        π.map Subtype.val = P.map (fun ω ↦ -(1 - θ⁻¹) * ∑' k : ℕ, θ⁻¹ ^ k * E k ω)) ∧
      (θ < 0 → 0 < ξ ∧ ξ < 1 →
        π.map Subtype.val = negInvariantMeasure θ ξ) ∧
      (θ < 0 → ξ = 0 →
        π.map Subtype.val = P.map (fun ω ↦ E 0 ω)) ∧
      (θ = 0 → 0 ≤ ξ ∧ ξ < 1 →
        π.map Subtype.val = P.map (fun ω ↦ E 0 ω)) := by
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · rintro ⟨hθ0, hθ1⟩ _
      rcases hreg with ⟨_, _, rfl⟩ | ⟨hgt, _, _⟩ | ⟨hlt, _, _⟩ | ⟨hlt, _, _⟩ | ⟨hz, _, _⟩
      · dsimp only [π]
        rw [regimeInvariantMeasure, regimeInvariantMeasureReal_posSmall hθ0 hθ1 ξ, hmap_univ,
          map_iidExp_posSmall_eq_posSmallAR1Law P E hEm hEind hElaw hθ0 hθ1]
      · exfalso; linarith
      · exfalso; linarith
      · exfalso; linarith
      · exfalso; linarith
    · rintro hθ ⟨hξ0, hξ1⟩
      rcases hreg with ⟨⟨_, hθ1⟩, _, _⟩ | ⟨_, _, rfl⟩ | ⟨hlt, _, _⟩ | ⟨hlt, _, _⟩ | ⟨hz, _, _⟩
      · exfalso; linarith
      · dsimp only [π]
        rw [regimeInvariantMeasure, regimeInvariantMeasureReal_posLarge hθ ξ,
          ← doobInvariantMeasureOn_posLarge_eq_comap hθ hξ0 hξ1,
          doobInvariantMeasureOn_posLarge_map_val hθ hξ0 hξ1,
          map_iidExp_posLarge_eq_posLargeAR1Law P E hEm hEind hElaw hθ]
      · exfalso; linarith
      · exfalso; linarith
      · exfalso; linarith
    · rintro hθ ⟨hξ0, _⟩
      rcases hreg with ⟨⟨hθ0, _⟩, _, _⟩ | ⟨hgt, _, _⟩ | ⟨_, _, rfl⟩ | ⟨_, hξz, _⟩ | ⟨hz, _, _⟩
      · exfalso; linarith
      · exfalso; linarith
      · dsimp only [π]
        rw [regimeInvariantMeasure, regimeInvariantMeasureReal_neg hθ hξ0, hmap_univ]
      · exfalso; linarith
      · exfalso; linarith
    · rintro hθ rfl
      rcases hreg with ⟨⟨hθ0, _⟩, _, _⟩ | ⟨hgt, _, _⟩ | ⟨_, ⟨hξ0, _⟩, _⟩ | ⟨_, _, rfl⟩ |
          ⟨hz, _, _⟩
      · exfalso; linarith
      · exfalso; linarith
      · exfalso; linarith
      · dsimp only [π]
        rw [regimeInvariantMeasure, regimeInvariantMeasureReal_negXiZero hθ, hmap_univ, hElaw 0]
      · exfalso; linarith
    · rintro rfl _
      rcases hreg with ⟨⟨hθ0, _⟩, _, _⟩ | ⟨hgt, _, _⟩ | ⟨hlt, _, _⟩ | ⟨hlt, _, _⟩ | ⟨_, _, rfl⟩
      · exfalso; linarith
      · exfalso; linarith
      · exfalso; linarith
      · exfalso; linarith
      · dsimp only [π]
        rw [regimeInvariantMeasure, regimeInvariantMeasureReal_thetaZero ξ, hmap_univ, hElaw 0]
  refine ⟨?_, ?_, ?_, hbranches⟩
  all_goals
    rcases hreg with ⟨⟨hθ0, hθ1⟩, ⟨hξ0, hξ1⟩, rfl⟩ | ⟨hθ, ⟨hξ0, hξ1⟩, rfl⟩ |
        ⟨hθ, ⟨hξ0, hξ1⟩, rfl⟩ | ⟨hθ, rfl, rfl⟩ | ⟨rfl, ⟨hξ0, hξ1⟩, rfl⟩
  · have h1 := theorem1_2_i_on hθ0 hθ1 hξ0 hξ1
    have hκ : κ' =
        reducedLimKernelOn Set.univ MeasurableSet.univ θ ξ (hPosSmall θ ξ)
          ((1 - ξ) * (1 - θ)) := by
      dsimp only [κ']; rw [regimeEigenfunction_posSmall hθ0 hθ1 ξ, regimeLambda_posSmall hθ0 hθ1 ξ]
    rw [hκ]
    exact ⟨_, ⟨h1.1, h1.2.1⟩, fun μ ⟨_, hμ⟩ ↦ h1.2.2 μ hμ⟩
  · obtain ⟨huniq, _⟩ := theorem1_2_ii hθ hξ0 hξ1
    have hκ : κ' =
        reducedLimKernelOn (Set.Iio 0) measurableSet_Iio θ ξ (hPosLarge θ ξ)
          ((1 - θ⁻¹) * ξ) := by
      dsimp only [κ']; rw [regimeEigenfunction_posLarge hθ ξ, regimeLambda_posLarge hθ ξ]
    rwa [hκ]
  · have h1 := theorem1_2_iii_on hθ hξ0 hξ1
    have hκ : κ' =
        reducedLimKernelOn Set.univ MeasurableSet.univ θ ξ (hNeg θ ξ) (negLambda θ ξ) := by
      dsimp only [κ']; rw [regimeEigenfunction_neg hθ hξ0, regimeLambda_neg hθ hξ0]
    rw [hκ]
    exact ⟨_, ⟨h1.1, h1.2.1⟩, fun μ ⟨_, hμ⟩ ↦ h1.2.2 μ hμ⟩
  · have h1 := theorem1_2_iv_on hθ
    have hκ : κ' = reducedLimKernelOn Set.univ MeasurableSet.univ θ 0 (hNegXiZero θ) 1 := by
      dsimp only [κ']; rw [regimeEigenfunction_negXiZero hθ, regimeLambda_negXiZero hθ]
    rw [hκ]
    exact ⟨_, ⟨h1.1, h1.2.1⟩, fun μ ⟨_, hμ⟩ ↦ h1.2.2 μ hμ⟩
  · have h1 := theorem1_2_v_on hξ1
    have hκ : κ' =
        reducedLimKernelOn Set.univ MeasurableSet.univ 0 ξ (fun _ ↦ 1) (1 - ξ) := by
      dsimp only [κ']
      rw [regimeEigenfunction_thetaZero ξ, regimeLambda_thetaZero ξ, hThetaZero_def]
    rw [hκ]
    exact ⟨_, ⟨h1.1, h1.2.1⟩, fun μ ⟨_, hμ⟩ ↦ h1.2.2 μ hμ⟩
  · have h1 := theorem1_2_i_on hθ0 hθ1 hξ0 hξ1
    have hπ_eq : π = (posSmallAR1Law θ).comap Subtype.val := by
      dsimp only [π]; rw [regimeInvariantMeasure, regimeInvariantMeasureReal_posSmall hθ0 hθ1 ξ]
    rw [hπ_eq]; exact h1.1
  · obtain ⟨_, _, hprob, _⟩ := theorem1_2_ii hθ hξ0 hξ1
    have hπ_eq : π = (posLargeAR1Law θ).comap Subtype.val := by
      dsimp only [π]; rw [regimeInvariantMeasure, regimeInvariantMeasureReal_posLarge hθ ξ]
    rw [hπ_eq]; exact hprob
  · have h1 := theorem1_2_iii_on hθ hξ0 hξ1
    have hπ_eq : π = (negInvariantMeasure θ ξ).comap Subtype.val := by
      dsimp only [π]; rw [regimeInvariantMeasure, regimeInvariantMeasureReal_neg hθ hξ0]
    rw [hπ_eq]; exact h1.1
  · have h1 := theorem1_2_iv_on hθ
    have hπ_eq : π = (ProbabilityTheory.expMeasure 1).comap Subtype.val := by
      dsimp only [π]; rw [regimeInvariantMeasure, regimeInvariantMeasureReal_negXiZero hθ]
    rw [hπ_eq]; exact h1.1
  · have h1 := theorem1_2_v_on hξ1
    have hπ_eq : π = (ProbabilityTheory.expMeasure 1).comap Subtype.val := by
      dsimp only [π]; rw [regimeInvariantMeasure, regimeInvariantMeasureReal_thetaZero ξ]
    rw [hπ_eq]; exact h1.1
  · have h1 := theorem1_2_i_on hθ0 hθ1 hξ0 hξ1
    have hπ_eq : π = (posSmallAR1Law θ).comap Subtype.val := by
      dsimp only [π]; rw [regimeInvariantMeasure, regimeInvariantMeasureReal_posSmall hθ0 hθ1 ξ]
    have hκ : κ' =
        reducedLimKernelOn Set.univ MeasurableSet.univ θ ξ (hPosSmall θ ξ)
          ((1 - ξ) * (1 - θ)) := by
      dsimp only [κ']; rw [regimeEigenfunction_posSmall hθ0 hθ1 ξ, regimeLambda_posSmall hθ0 hθ1 ξ]
    rw [hπ_eq, hκ]; exact h1.2.1
  · obtain ⟨_, _, _, hinv⟩ := theorem1_2_ii hθ hξ0 hξ1
    have hπ_eq : π = (posLargeAR1Law θ).comap Subtype.val := by
      dsimp only [π]; rw [regimeInvariantMeasure, regimeInvariantMeasureReal_posLarge hθ ξ]
    have hκ : κ' =
        reducedLimKernelOn (Set.Iio 0) measurableSet_Iio θ ξ (hPosLarge θ ξ)
          ((1 - θ⁻¹) * ξ) := by
      dsimp only [κ']; rw [regimeEigenfunction_posLarge hθ ξ, regimeLambda_posLarge hθ ξ]
    rw [hπ_eq, hκ]; exact hinv
  · have h1 := theorem1_2_iii_on hθ hξ0 hξ1
    have hπ_eq : π = (negInvariantMeasure θ ξ).comap Subtype.val := by
      dsimp only [π]; rw [regimeInvariantMeasure, regimeInvariantMeasureReal_neg hθ hξ0]
    have hκ : κ' =
        reducedLimKernelOn Set.univ MeasurableSet.univ θ ξ (hNeg θ ξ) (negLambda θ ξ) := by
      dsimp only [κ']; rw [regimeEigenfunction_neg hθ hξ0, regimeLambda_neg hθ hξ0]
    rw [hπ_eq, hκ]; exact h1.2.1
  · have h1 := theorem1_2_iv_on hθ
    have hπ_eq : π = (ProbabilityTheory.expMeasure 1).comap Subtype.val := by
      dsimp only [π]; rw [regimeInvariantMeasure, regimeInvariantMeasureReal_negXiZero hθ]
    have hκ : κ' = reducedLimKernelOn Set.univ MeasurableSet.univ θ 0 (hNegXiZero θ) 1 := by
      dsimp only [κ']; rw [regimeEigenfunction_negXiZero hθ, regimeLambda_negXiZero hθ]
    rw [hπ_eq, hκ]; exact h1.2.1
  · have h1 := theorem1_2_v_on hξ1
    have hπ_eq : π = (ProbabilityTheory.expMeasure 1).comap Subtype.val := by
      dsimp only [π]; rw [regimeInvariantMeasure, regimeInvariantMeasureReal_thetaZero ξ]
    have hκ : κ' =
        reducedLimKernelOn Set.univ MeasurableSet.univ 0 ξ (fun _ ↦ 1) (1 - ξ) := by
      dsimp only [κ']
      rw [regimeEigenfunction_thetaZero ξ, regimeLambda_thetaZero ξ, hThetaZero_def]
    rw [hπ_eq, hκ]; exact h1.2.1

/-- Degenerate and boundary persistence regimes not falling into Theorem 1.1 (`Laplace.tex`
line 221 and Section 5 `\label{trivialcases}`, lines 1691–1706). -/
theorem boundary_regimes :
    (∀ {ξ : ℝ}, 0 ≤ ξ → ξ ≤ 1 → ∀ (y : ℝ) (n : ℕ),
      persistenceProbStarted ξ 1 y n = (persistenceProbStarted ξ 1 y 1) ^ n / (n.factorial : ℝ) ∧
        persistenceProb ξ 1 n = 1 / ((n + 1).factorial : ℝ)) ∧
      (∀ {θ : ℝ}, 0 < θ → θ < 1 → ∀ y : ℝ, ∀ r > 0,
        Tendsto (fun n : ℕ ↦ persistenceProbStarted 1 θ y n / r ^ n) atTop (𝓝 0) ∧
          Tendsto (fun n : ℕ ↦ persistenceProb 1 θ n / r ^ n) atTop (𝓝 0)) ∧
      (∀ {θ : ℝ}, 1 < θ → ∀ y : ℝ, ∀ r > 0,
        Tendsto (fun n : ℕ ↦ persistenceProbStarted 0 θ y n / r ^ n) atTop (𝓝 0) ∧
          Tendsto (fun n : ℕ ↦ persistenceProb 0 θ n / r ^ n) atTop (𝓝 0)) ∧
      (∀ {θ : ℝ}, θ < 0 →
        (∀ (y : ℝ) {n : ℕ}, 2 ≤ n → persistenceProbStarted 1 θ y n = 0) ∧
          (∀ {n : ℕ}, 1 ≤ n → persistenceProb 1 θ n = 0)) ∧
      (∀ (y : ℝ) {n : ℕ}, 1 ≤ n →
        persistenceProbStarted 1 0 y n = 0 ∧ persistenceProb 1 0 n = 0) :=
  ⟨fun hξ0 hξ1 y n ↦
      ⟨persistenceProbStarted_theta_one hξ0 hξ1 y n, persistenceProb_theta_one hξ0 hξ1 n⟩,
    fun hθ0 hθ1 y r hr ↦ superexp_decay_of_lt_one_xi_one hθ0 hθ1 y r hr,
    fun hθ y r hr ↦ superexp_decay_of_gt_one_xi_zero hθ y r hr,
    fun hθ ↦ ⟨fun y {_} hn ↦ persistenceProbStarted_neg_theta_xi_one_eq_zero hθ y hn,
      fun {_} hn ↦ persistenceProb_neg_theta_xi_one_eq_zero hθ hn⟩,
    fun y {_} hn ↦
      ⟨persistenceProbStarted_theta_zero_xi_one y hn, persistenceProb_theta_zero_xi_one hn⟩⟩

/-! ### 5. Joint intended-domain non-vacuity checks across all five regimes -/

private lemma iIndepFun_eval_expSeqMeasure :
    iIndepFun (fun (k : ℕ) (ω : ℕ → ℝ) ↦ ω k) expSeqMeasure := by
  have : IsProbabilityMeasure (ProbabilityTheory.expMeasure (1 : ℝ)) :=
    isProbabilityMeasure_expMeasure zero_lt_one
  rw [expSeqMeasure_def]
  exact ProbabilityTheory.iIndepFun_infinitePi (X := fun (_ : ℕ) (x : ℝ) ↦ x)
    fun _ ↦ measurable_id

private lemma map_eval_expSeqMeasure (k : ℕ) :
    expSeqMeasure.map (fun ω : ℕ → ℝ ↦ ω k) = ProbabilityTheory.expMeasure 1 := by
  have : IsProbabilityMeasure (ProbabilityTheory.expMeasure (1 : ℝ)) :=
    isProbabilityMeasure_expMeasure zero_lt_one
  rw [expSeqMeasure_def]
  exact Measure.infinitePi_map_eval (fun _ : ℕ ↦ ProbabilityTheory.expMeasure 1) k

/-- Joint non-vacuity check for regime (i) on $(\theta, \xi, \Omega) = (1/2, 1/2, \mathbb{R})$
with the canonical i.i.d. $\mathrm{Exp}(1)$ sequence. -/
theorem nonvacuous_regime_i :
    IsMainRegime (1 / 2) (1 / 2) Set.univ ∧
      IsRightEigenfunction (1 / 2) (1 / 2) (regimeLambda (1 / 2) (1 / 2))
        (regimeEigenfunction (1 / 2) (1 / 2)) ∧
      IsProbabilityMeasure (regimeInvariantMeasure (1 / 2) (1 / 2) Set.univ) := by
  have hreg : IsMainRegime (1 / 2) (1 / 2) Set.univ := by norm_num
  have h1 := theorem1_1 hreg
  have h2 := theorem1_2 expSeqMeasure (fun k ω ↦ ω k) (fun k ↦ measurable_pi_apply k)
    iIndepFun_eval_expSeqMeasure map_eval_expSeqMeasure hreg
  exact ⟨hreg, h1.2.1, h2.2.1⟩

/-- Joint non-vacuity check for regime (ii) on $(\theta, \xi, \Omega) = (2, 1/2, (-\infty, 0))$
with the canonical i.i.d. $\mathrm{Exp}(1)$ sequence. -/
theorem nonvacuous_regime_ii :
    IsMainRegime 2 (1 / 2) (Set.Iio 0) ∧
      IsRightEigenfunction 2 (1 / 2) (regimeLambda 2 (1 / 2))
        (regimeEigenfunction 2 (1 / 2)) ∧
      IsProbabilityMeasure (regimeInvariantMeasure 2 (1 / 2) (Set.Iio 0)) := by
  have hreg : IsMainRegime 2 (1 / 2) (Set.Iio 0) := by norm_num
  have h1 := theorem1_1 hreg
  have h2 := theorem1_2 expSeqMeasure (fun k ω ↦ ω k) (fun k ↦ measurable_pi_apply k)
    iIndepFun_eval_expSeqMeasure map_eval_expSeqMeasure hreg
  exact ⟨hreg, h1.2.1, h2.2.1⟩

/-- Joint non-vacuity check for regime (iii) on $(\theta, \xi, \Omega) = (-1/2, 1/2, \mathbb{R})$
with the canonical i.i.d. $\mathrm{Exp}(1)$ sequence. -/
theorem nonvacuous_regime_iii :
    IsMainRegime (-1 / 2) (1 / 2) Set.univ ∧
      IsRightEigenfunction (-1 / 2) (1 / 2) (regimeLambda (-1 / 2) (1 / 2))
        (regimeEigenfunction (-1 / 2) (1 / 2)) ∧
      IsProbabilityMeasure (regimeInvariantMeasure (-1 / 2) (1 / 2) Set.univ) := by
  have hreg : IsMainRegime (-1 / 2) (1 / 2) Set.univ := by norm_num
  have h1 := theorem1_1 hreg
  have h2 := theorem1_2 expSeqMeasure (fun k ω ↦ ω k) (fun k ↦ measurable_pi_apply k)
    iIndepFun_eval_expSeqMeasure map_eval_expSeqMeasure hreg
  exact ⟨hreg, h1.2.1, h2.2.1⟩

/-- Joint non-vacuity check for regime (iv) on $(\theta, \xi, \Omega) = (-1, 0, \mathbb{R})$
with the canonical i.i.d. $\mathrm{Exp}(1)$ sequence. -/
theorem nonvacuous_regime_iv :
    IsMainRegime (-1) 0 Set.univ ∧
      IsRightEigenfunction (-1) 0 (regimeLambda (-1) 0) (regimeEigenfunction (-1) 0) ∧
      IsProbabilityMeasure (regimeInvariantMeasure (-1) 0 Set.univ) := by
  have hreg : IsMainRegime (-1) 0 Set.univ := by norm_num
  have h1 := theorem1_1 hreg
  have h2 := theorem1_2 expSeqMeasure (fun k ω ↦ ω k) (fun k ↦ measurable_pi_apply k)
    iIndepFun_eval_expSeqMeasure map_eval_expSeqMeasure hreg
  exact ⟨hreg, h1.2.1, h2.2.1⟩

/-- Joint non-vacuity check for regime (v) on $(\theta, \xi, \Omega) = (0, 1/2, \mathbb{R})$
with the canonical i.i.d. $\mathrm{Exp}(1)$ sequence. -/
theorem nonvacuous_regime_v :
    IsMainRegime 0 (1 / 2) Set.univ ∧
      IsRightEigenfunction 0 (1 / 2) (regimeLambda 0 (1 / 2))
        (regimeEigenfunction 0 (1 / 2)) ∧
      IsProbabilityMeasure (regimeInvariantMeasure 0 (1 / 2) Set.univ) := by
  have hreg : IsMainRegime 0 (1 / 2) Set.univ := by norm_num
  have h1 := theorem1_1 hreg
  have h2 := theorem1_2 expSeqMeasure (fun k ω ↦ ω k) (fun k ↦ measurable_pi_apply k)
    iIndepFun_eval_expSeqMeasure map_eval_expSeqMeasure hreg
  exact ⟨hreg, h1.2.1, h2.2.1⟩

end Papers.arxiv_2609_08794
