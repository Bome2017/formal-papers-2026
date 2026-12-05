module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gerhard Schindl, "The differentiation and
   integration operator on weighted spaces of analytic functions in the weight sequence
   setting", arXiv:2610.11902, https://arxiv.org/abs/2610.11902. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Complex.WeightedAnalytic.WeightSeq
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2610_11902.WeightSeqBasics

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Associated Weight Function Theory for `arXiv:2610.11902` (Section 2.2)

Develops the associated weight function properties from Section 2.2 of Gerhard Schindl, *The
differentiation and integration operator on weighted spaces of analytic functions in the weight
sequence setting* (`arXiv:2610.11902`): dilation identities (`\eqref{218equ}`), rapid decay
`\log t = o(\omega_M(t))`, unit-disk infimum representation (`\eqref{weightfctunitdisk1}`), right
derivatives of `\omega_M` and `v_{M,\mathbb{D}}`, increment divergence `\omega_M(at)-\omega_M(t)`,
the counting-function integral representation (`\eqref{assointrepr}`), and the 5-way Gevrey-1
characterization.

## Source correspondence

* `\eqref{218equ}`, `\eqref{weightfctunitdisk1}`, `\eqref{assointrepr}`
* `\label{MG1equivlemma}` (`\eqref{MG1equivlemmaequ}`)

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2610_11902

open Complex.WeightedAnalytic Filter Finset MeasureTheory Set Topology
open scoped Interval

/-! ### Section 1: Associated Function Identities and Right Derivatives -/

/-- `\eqref{218equ}` for `assocFun`: positive dilation corresponds to inverse sequence scaling. -/
theorem assocFun_dilate (M : ℕ → ℝ) {c : ℝ} (hc : 0 < c) (t : ℝ) :
    assocFun M (c * t) = assocFun (scaleSeq M c⁻¹) t := by
  by_cases ht : t ≤ 0
  · rw [assocFun_of_nonpos M (mul_nonpos_of_nonneg_of_nonpos hc.le ht), assocFun_of_nonpos _ ht]
  · push Not at ht; rw [assocFun_of_pos M (mul_pos hc ht), assocFun_of_pos _ ht]
    congr 1; ext p; congr 1
    rw [scaleSeq_apply, scaleSeq_apply, pow_zero, one_mul, mul_pow, inv_pow]
    field_simp [pow_ne_zero p hc.ne']

/-- `\eqref{218equ}`: positive dilation of `seqWeight` corresponds to inverse sequence scaling. -/
theorem seqWeight_dilate (M : ℕ → ℝ) {c : ℝ} (hc : 0 < c) (t : ℝ) :
    seqWeight M (c * t) = seqWeight (scaleSeq M c⁻¹) t := by
  simp [seqWeight_apply, assocFun_dilate M hc t]

/-- Rapid decay in logarithmic form: $\log t / \omega_M(t) \to 0$ as $t \to \infty$ for any
weight sequence `M`. -/
theorem tendsto_log_div_assocFun_zero {M : ℕ → ℝ} (hM : IsWeightSeq M) :
    Tendsto (fun t : ℝ ↦ Real.log t / assocFun M t) atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨k, hk⟩ := exists_nat_gt (1 / ε)
  set m : ℕ := max k 1
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega)
  have hm_lt : (m : ℝ)⁻¹ < ε := by
    have h1 : 1 / ε < m := lt_of_lt_of_le hk (Nat.cast_le.mpr (le_max_left _ _))
    rw [one_div] at h1
    exact inv_lt_of_inv_lt₀ hε h1
  obtain ⟨R₁, hR₁⟩ := eventually_atTop.mp
    ((hM.tendsto_pow_mul_seqWeight_zero m).eventually (Iio_mem_nhds zero_lt_one))
  obtain ⟨R₂, hR₂⟩ := tendsto_atTop_atTop.mp hM.tendsto_assocFun_atTop 2
  refine ⟨max (max R₁ R₂) 1, fun t ht ↦ ?_⟩
  have ht1 : 1 ≤ t := (le_max_right _ _).trans ht
  have htR₁ : R₁ ≤ t := ((le_max_left _ _).trans (le_max_left _ _)).trans ht
  have htR₂ : R₂ ≤ t := ((le_max_right _ _).trans (le_max_left _ _)).trans ht
  have hlog_nn : 0 ≤ Real.log t := Real.log_nonneg ht1
  have homega_pos : 0 < assocFun M t := by linarith [hR₂ t htR₂]
  have hpow_le : t ^ m * seqWeight M t ≤ 1 := (hR₁ t htR₁).le
  have hexp_le : t ^ m ≤ Real.exp (assocFun M t) := by
    rw [seqWeight_apply, Real.exp_neg, ← div_eq_mul_inv, div_le_one (Real.exp_pos _)] at hpow_le
    exact hpow_le
  have hlog_pow : (m : ℝ) * Real.log t ≤ assocFun M t := by
    have h1 := Real.log_le_log (pow_pos (by linarith) m) hexp_le
    rwa [Real.log_pow, Real.log_exp] at h1
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (div_nonneg hlog_nn homega_pos.le)]
  have hdiv_le : Real.log t / assocFun M t ≤ (m : ℝ)⁻¹ := by
    rw [div_le_iff₀ homega_pos]
    calc Real.log t = ((m : ℝ) * Real.log t) * (m : ℝ)⁻¹ := by field_simp [hm_pos.ne']
      _ ≤ assocFun M t * (m : ℝ)⁻¹ :=
          mul_le_mul_of_nonneg_right hlog_pow (inv_nonneg.mpr hm_pos.le)
      _ = (m : ℝ)⁻¹ * assocFun M t := mul_comm _ _
  exact hdiv_le.trans_lt hm_lt

/-- `\eqref{weightfctunitdisk1}`: infimum representation $v_{M,\mathbb{D}}(t) = \inf_p M_p (1-t)^p$
for $t < 1$. -/
theorem seqDiskWeight_eq_iInf {M : ℕ → ℝ} (hM : IsWeightSeq M) {t : ℝ} (ht1 : t < 1) :
    seqDiskWeight M t = ⨅ p : ℕ, M p * (1 - t) ^ p := by
  have h1t : 0 < 1 - t := sub_pos.mpr ht1
  have hu : 0 < 1 / (1 - t) := one_div_pos.mpr h1t
  have hterm : ∀ p : ℕ, Real.exp (-Real.log (M 0 * (1 / (1 - t)) ^ p / M p)) =
      M p * (1 - t) ^ p := fun p ↦ by
    rw [Real.exp_neg, Real.exp_log (by positivity [hM.pos 0, hM.pos p]), hM.zero_eq, one_mul,
      one_div, inv_pow, inv_div, div_inv_eq_mul]
  have hle : seqDiskWeight M t ≤ ⨅ p : ℕ, M p * (1 - t) ^ p := by
    rw [seqDiskWeight_apply]
    exact le_ciInf fun p ↦ (hterm p) ▸ Real.exp_le_exp.mpr (neg_le_neg (hM.le_assocFun hu p))
  refine le_antisymm hle ?_
  set y : ℝ := ⨅ p : ℕ, M p * (1 - t) ^ p
  have hypos : 0 < y := lt_of_lt_of_le (seqDiskWeight_pos M t) hle
  have hbdd : BddBelow (Set.range fun p : ℕ ↦ M p * (1 - t) ^ p) :=
    ⟨0, by rintro _ ⟨p, rfl⟩; positivity [hM.pos p]⟩
  have hsup : assocFun M (1 / (1 - t)) ≤ -Real.log y := by
    rw [assocFun_of_pos M hu]; refine ciSup_le fun p ↦ ?_
    have hlog := Real.log_le_log hypos ((hterm p).symm ▸ ciInf_le hbdd p)
    rw [Real.log_exp] at hlog; linarith
  rw [seqDiskWeight_apply]
  exact (Real.exp_log hypos).symm ▸ Real.exp_le_exp.mpr (by linarith)

/-- Right derivative of `assocFun M` on $[\mu_p, \mu_{p+1})$ ($p \ge 1$). -/
theorem hasDerivWithinAt_assocFun {M : ℕ → ℝ} (hM : IsLogConvexWeightSeq M) {p : ℕ}
    (hp : 1 ≤ p) {t : ℝ} (hlo : quotSeq M p ≤ t) (hhi : t < quotSeq M (p + 1)) :
    HasDerivWithinAt (assocFun M) ((p : ℝ) / t) (Set.Ioi t) t := by
  have htpos : 0 < t := lt_of_lt_of_le (hM.quotSeq_pos p) hlo
  have hg : HasDerivAt (fun s : ℝ ↦ (p : ℝ) * Real.log s - Real.log (M p)) ((p : ℝ) / t) t := by
    simpa [div_eq_mul_inv] using
      ((Real.hasDerivAt_log htpos.ne').const_mul (p : ℝ)).sub_const (Real.log (M p))
  have heq : ∀ s, quotSeq M p ≤ s → s ≤ quotSeq M (p + 1) →
      assocFun M s = (p : ℝ) * Real.log s - Real.log (M p) := fun s hs1 hs2 ↦ by
    rw [hM.assocFun_eq_log_of_mem_Icc hp hs1 hs2, hM.zero_eq, one_mul,
      Real.log_div (pow_ne_zero p (lt_of_lt_of_le (hM.quotSeq_pos p) hs1).ne') (hM.ne_zero p),
      Real.log_pow]
  refine hg.hasDerivWithinAt.congr_of_eventuallyEq ?_ (heq t hlo hhi.le)
  filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds hhi), self_mem_nhdsWithin] with s hs1 hs2
  exact heq s (hlo.trans (le_of_lt hs2)) (le_of_lt hs1)

/-- Right derivative of $t \mapsto (v_M(t))^{-1}$ on $[\mu_p, \mu_{p+1})$ ($p \ge 1$). -/
theorem hasDerivWithinAt_inv_seqWeight {M : ℕ → ℝ} (hM : IsLogConvexWeightSeq M) {p : ℕ}
    (hp : 1 ≤ p) {t : ℝ} (hlo : quotSeq M p ≤ t) (hhi : t < quotSeq M (p + 1)) :
    HasDerivWithinAt (fun s ↦ (seqWeight M s)⁻¹) ((p : ℝ) / t * (seqWeight M t)⁻¹)
      (Set.Ioi t) t := by
  have h1 := (hasDerivWithinAt_assocFun hM hp hlo hhi).exp
  have hfun : (fun s ↦ Real.exp (assocFun M s)) = (fun s ↦ (seqWeight M s)⁻¹) :=
    funext fun s ↦ by simp [seqWeight_apply, Real.exp_neg]
  rw [hfun] at h1
  convert h1 using 1
  simp [seqWeight_apply, Real.exp_neg, mul_comm]

/-- Logarithmic right-derivative identity $v_M(t) (v_M^{-1})'_+(t) = p / t$ on
$[\mu_p, \mu_{p+1})$ ($p \ge 1$). -/
theorem seqWeight_mul_derivWithin_inv {M : ℕ → ℝ} (hM : IsLogConvexWeightSeq M) {p : ℕ}
    (hp : 1 ≤ p) {t : ℝ} (hlo : quotSeq M p ≤ t) (hhi : t < quotSeq M (p + 1)) :
    seqWeight M t * derivWithin (fun s ↦ (seqWeight M s)⁻¹) (Set.Ioi t) t = (p : ℝ) / t := by
  rw [(hasDerivWithinAt_inv_seqWeight hM hp hlo hhi).derivWithin (uniqueDiffWithinAt_Ioi t),
    mul_left_comm, mul_inv_cancel₀ (seqWeight_pos M t).ne', mul_one]

/-- Piecewise polynomial formula for `seqDiskWeight M` when $\mu_p \le 1/(1-t) \le \mu_{p+1}$. -/
theorem seqDiskWeight_eq_mul_pow {M : ℕ → ℝ} (hM : IsLogConvexWeightSeq M) {p : ℕ}
    (hp : 1 ≤ p) {t : ℝ} (hlo : quotSeq M p ≤ 1 / (1 - t))
    (hhi : 1 / (1 - t) ≤ quotSeq M (p + 1)) : seqDiskWeight M t = M p * (1 - t) ^ p := by
  rw [seqDiskWeight_eq_seqWeight, hM.seqWeight_eq_div_pow hp hlo hhi, one_div, inv_pow,
    div_inv_eq_mul]

/-- Right derivative of `seqDiskWeight M` when $\mu_p \le 1/(1-t) < \mu_{p+1}$. -/
theorem hasDerivWithinAt_seqDiskWeight {M : ℕ → ℝ} (hM : IsLogConvexWeightSeq M) {p : ℕ}
    (hp : 1 ≤ p) {t : ℝ} (ht1 : t < 1) (hlo : quotSeq M p ≤ 1 / (1 - t))
    (hhi : 1 / (1 - t) < quotSeq M (p + 1)) :
    HasDerivWithinAt (seqDiskWeight M) (-((p : ℝ) * M p * (1 - t) ^ (p - 1))) (Set.Ioi t) t := by
  have h1t : 0 < 1 - t := sub_pos.mpr ht1
  have hμ : 0 < quotSeq M (p + 1) := hM.quotSeq_pos (p + 1)
  let u : ℝ := 1 - (quotSeq M (p + 1))⁻¹
  have htu : t < u := by
    have : (quotSeq M (p + 1))⁻¹ < 1 - t := by rw [inv_lt_comm₀ hμ h1t, ← one_div]; exact hhi
    dsimp [u]; linarith
  have hu1 : u < 1 := by dsimp [u]; linarith [inv_pos.mpr hμ]
  have hg : HasDerivAt (fun s : ℝ ↦ M p * (1 - s) ^ p) (-((p : ℝ) * M p * (1 - t) ^ (p - 1))) t :=
    by
      have hsub : HasDerivAt (fun s : ℝ ↦ 1 - s) (-1) t := by
        simpa using (hasDerivAt_id t).const_sub (1 : ℝ)
      convert (hsub.pow p).const_mul (M p) using 1; ring
  refine hg.hasDerivWithinAt.congr_of_eventuallyEq ?_ (seqDiskWeight_eq_mul_pow hM hp hlo hhi.le)
  filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds htu), self_mem_nhdsWithin] with s hsu hts
  have hsu' : s < u := hsu
  have hts' : t < s := hts
  have h1s : 0 < 1 - s := sub_pos.mpr (lt_trans hsu' hu1)
  exact seqDiskWeight_eq_mul_pow hM hp (hlo.trans ((one_div_le_one_div h1t h1s).mpr (by linarith)))
    (by rw [one_div, inv_le_comm₀ h1s hμ]; dsimp [u] at hsu'; linarith)

/-- Logarithmic right-derivative identity for `seqDiskWeight M` when
$\mu_p \le 1/(1-t) < \mu_{p+1}$. -/
theorem neg_one_sub_mul_derivWithin_seqDiskWeight_div {M : ℕ → ℝ} (hM : IsLogConvexWeightSeq M)
    {p : ℕ} (hp : 1 ≤ p) {t : ℝ} (ht1 : t < 1) (hlo : quotSeq M p ≤ 1 / (1 - t))
    (hhi : 1 / (1 - t) < quotSeq M (p + 1)) :
    -((1 - t) * derivWithin (seqDiskWeight M) (Set.Ioi t) t) / seqDiskWeight M t = (p : ℝ) := by
  rw [(hasDerivWithinAt_seqDiskWeight hM hp ht1 hlo hhi).derivWithin (uniqueDiffWithinAt_Ioi t),
    seqDiskWeight_eq_mul_pow hM hp hlo hhi.le]
  have hpow : (1 - t) * (1 - t) ^ (p - 1) = (1 - t) ^ p := by
    rw [← pow_succ', Nat.sub_add_cancel hp]
  calc
    -((1 - t) * -((p : ℝ) * M p * (1 - t) ^ (p - 1))) / (M p * (1 - t) ^ p)
      = (p : ℝ) * (M p * ((1 - t) * (1 - t) ^ (p - 1))) / (M p * (1 - t) ^ p) := by ring
    _ = (p : ℝ) := by
      rw [hpow]
      exact mul_div_cancel_right₀ (p : ℝ)
        (mul_ne_zero (hM.ne_zero p) (pow_ne_zero p (sub_pos.mpr ht1).ne'))

/-- Increment divergence: for any $a > 1$, $\omega_M(at) - \omega_M(t) \to \infty$ as
$t \to \infty$. -/
theorem tendsto_assocFun_mul_sub {M : ℕ → ℝ} (hM : IsLogConvexWeightSeq M) {a : ℝ} (ha : 1 < a) :
    Tendsto (fun t : ℝ ↦ assocFun M (a * t) - assocFun M t) atTop atTop := by
  classical
  refine tendsto_atTop_atTop.mpr fun K ↦ ?_
  have hloga : 0 < Real.log a := Real.log_pos ha
  obtain ⟨N, hN⟩ := exists_nat_gt (K / Real.log a)
  set N₁ : ℕ := max N 1
  have hN₁ : K ≤ (N₁ : ℝ) * Real.log a :=
    ((div_lt_iff₀ hloga).mp (lt_of_lt_of_le hN (Nat.cast_le.mpr (le_max_left N 1)))).le
  refine ⟨quotSeq M N₁, fun t ht ↦ ?_⟩
  have hex : ∃ m : ℕ, N₁ ≤ m ∧ t ≤ quotSeq M (m + 1) := by
    obtain ⟨Q, hQ⟩ := tendsto_atTop_atTop.mp hM.tendsto_quotSeq t
    exact ⟨max Q N₁, le_max_right Q N₁, hQ (max Q N₁ + 1) (by omega)⟩
  set p : ℕ := Nat.find hex
  have hp_spec : N₁ ≤ p ∧ t ≤ quotSeq M (p + 1) := Nat.find_spec hex
  have hp1 : 1 ≤ p := le_trans (le_max_right N 1) hp_spec.1
  have hlo : quotSeq M p ≤ t := by
    by_cases hEq : p = N₁
    · rwa [hEq]
    · have hnot : ¬ t ≤ quotSeq M (p - 1 + 1) := fun h ↦
        Nat.find_min hex (show p - 1 < p by omega) ⟨by omega, h⟩
      rw [Nat.sub_add_cancel hp1] at hnot; exact (not_le.mp hnot).le
  have htpos : 0 < t := lt_of_lt_of_le (hM.quotSeq_pos p) hlo
  have h1 := hM.isWeightSeq.le_assocFun (mul_pos (lt_trans zero_lt_one ha) htpos) p
  have h2 := hM.assocFun_eq_log_of_mem_Icc hp1 hlo hp_spec.2
  have hdiff : (p : ℝ) * Real.log a ≤ assocFun M (a * t) - assocFun M t := by
    rw [h2]
    have hrat : (M 0 * (a * t) ^ p / M p) / (M 0 * t ^ p / M p) = a ^ p := by
      rw [mul_pow]; field_simp [hM.ne_zero 0, hM.ne_zero p, pow_ne_zero p htpos.ne']
    have hlogsub : Real.log (M 0 * (a * t) ^ p / M p) - Real.log (M 0 * t ^ p / M p) =
        (p : ℝ) * Real.log a := by
      rw [← Real.log_div (by positivity [hM.pos 0, hM.pos p])
        (by positivity [hM.pos 0, hM.pos p]), hrat, Real.log_pow]
    linarith
  exact hN₁.trans ((mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hp_spec.1) hloga.le).trans hdiff)

/-! ### Section 2: Counting Function and Integral Representation (`\eqref{assointrepr}`) -/

/-- Counting function $\Sigma_M(t) = |\{p \ge 1 : \mu_p \le t\}|$ (using `Nat.card` on the set
of positive indices `p` with `quotSeq M p ≤ t`). -/
def countingFun (M : ℕ → ℝ) (t : ℝ) : ℕ :=
  Nat.card {p : ℕ // 1 ≤ p ∧ quotSeq M p ≤ t}

theorem countingFun_eq_zero_of_lt {M : ℕ → ℝ} (hM : IsLogConvexWeightSeq M) {t : ℝ}
    (ht : t < quotSeq M 1) : countingFun M t = 0 := by
  have : IsEmpty {p : ℕ // 1 ≤ p ∧ quotSeq M p ≤ t} :=
    ⟨fun ⟨p, hp1, hp2⟩ ↦ by
      have hle := hM.monotoneOn_quotSeq (le_rfl : 1 ≤ 1) hp1 hp1
      linarith⟩
  simp [countingFun]

theorem countingFun_eq_of_mem_Ico {M : ℕ → ℝ} (hM : IsLogConvexWeightSeq M) {p : ℕ}
    (hp : 1 ≤ p) {t : ℝ} (hlo : quotSeq M p ≤ t) (hhi : t < quotSeq M (p + 1)) :
    countingFun M t = p := by
  let e : {k : ℕ // 1 ≤ k ∧ quotSeq M k ≤ t} ≃ Fin p :=
    { toFun := fun ⟨k, hk1, hkt⟩ ↦ ⟨k - 1, by
        by_contra hge
        have hpk : p + 1 ≤ k := by omega
        have hmono := hM.monotoneOn_quotSeq (Nat.le_trans hp (Nat.le_succ p))
          (Nat.le_trans hp (by omega)) hpk
        linarith⟩
      invFun := fun i ↦ ⟨i.1 + 1, Nat.succ_pos i.1,
        (hM.monotoneOn_quotSeq (Nat.succ_pos i.1) hp (by omega)).trans hlo⟩
      left_inv := fun ⟨k, hk1, _⟩ ↦ Subtype.ext (Nat.sub_add_cancel hk1)
      right_inv := fun ⟨i, _⟩ ↦ Fin.ext (by simp) }
  rw [countingFun, Nat.card_congr e, Nat.card_fin]

private lemma countingFun_eq_Icc_card {M : ℕ → ℝ} (hM : IsLogConvexWeightSeq M) (t : ℝ) :
    ∃ N : ℕ, (∀ u ≤ t, countingFun M u =
        (Finset.filter (fun p ↦ quotSeq M p ≤ u) (Finset.Icc 1 N)).card) := by
  obtain ⟨N, hN⟩ := tendsto_atTop_atTop.mp hM.tendsto_quotSeq (t + 1)
  refine ⟨max N 1, fun u hu ↦ ?_⟩
  have heq : {p : ℕ // 1 ≤ p ∧ quotSeq M p ≤ u} ≃
      {p : ℕ // p ∈ Finset.filter (fun p ↦ quotSeq M p ≤ u) (Finset.Icc 1 (max N 1))} :=
    { toFun := fun ⟨p, hp1, hpu⟩ ↦ ⟨p, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hp1, by
        by_contra hgt
        have hbig : t + 1 ≤ quotSeq M p := hN p (by omega)
        linarith⟩, hpu⟩⟩
      invFun := fun ⟨p, hp⟩ ↦ ⟨p, (Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1).1,
        (Finset.mem_filter.mp hp).2⟩
      left_inv := fun ⟨_, _, _⟩ ↦ rfl
      right_inv := fun ⟨_, _⟩ ↦ rfl }
  rw [countingFun, Nat.card_congr heq, Nat.card_eq_fintype_card, Fintype.card_coe]

private lemma intervalIntegrable_countingFun_div {M : ℕ → ℝ} (hM : IsLogConvexWeightSeq M)
    {a b : ℝ} (ha : quotSeq M 1 ≤ a) (hab : a ≤ b) :
    IntervalIntegrable (fun u : ℝ ↦ (countingFun M u : ℝ) / u) volume a b := by
  obtain ⟨N, hN⟩ := countingFun_eq_Icc_card hM b
  have hEq : Set.EqOn (fun u ↦ (countingFun M u : ℝ) / u)
      (fun u ↦ (∑ p ∈ Finset.Icc 1 N, if quotSeq M p ≤ u then (1 : ℝ) else 0) / u)
      (Set.uIcc a b) := fun u hu ↦ by
    have hub : u ≤ b := (Set.uIcc_of_le hab ▸ hu).2
    dsimp only
    rw [hN u hub, Finset.card_filter, Nat.cast_sum]
    simp
  rw [intervalIntegrable_congr (hEq.mono Set.uIoc_subset_uIcc)]
  rw [show (fun u ↦ (∑ p ∈ Finset.Icc 1 N, if quotSeq M p ≤ u then (1 : ℝ) else 0) / u) =
      fun u ↦ ∑ p ∈ Finset.Icc 1 N, (if quotSeq M p ≤ u then (1 : ℝ) else 0) / u from
      funext fun u ↦ Finset.sum_div _ _ _]
  have hapos : 0 < a := lt_of_lt_of_le (hM.quotSeq_pos 1) ha
  have hterm : ∀ p : ℕ, IntervalIntegrable
      (fun u : ℝ ↦ (if quotSeq M p ≤ u then (1 : ℝ) else 0) / u) volume a b := fun p ↦ by
    have hm_exact : Measurable (fun u : ℝ ↦ (if quotSeq M p ≤ u then (1 : ℝ) else 0) / u) :=
      (Measurable.ite (measurableSet_Ici (a := quotSeq M p)) measurable_const measurable_const).div
        measurable_id
    refine IntervalIntegrable.mono_fun (f := fun _ ↦ a⁻¹) intervalIntegrable_const
      hm_exact.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_uIoc] with u hu
    rw [Set.uIoc_of_le hab] at hu
    have hu_pos : 0 < u := lt_of_lt_of_le hapos hu.1.le
    rw [Real.norm_eq_abs, abs_div, abs_of_pos hu_pos, Real.norm_of_nonneg (inv_nonneg.mpr hapos.le)]
    split_ifs <;> simp only [abs_one, abs_zero, zero_div, one_div]
    · exact (inv_anti₀ hapos hu.1.le).trans_eq rfl
    · exact inv_nonneg.mpr hapos.le
  induction (Finset.Icc 1 N) using Finset.induction_on with
  | empty => simp [intervalIntegrable_const]
  | @insert p s hp ih =>
    simp only [Finset.sum_insert hp]
    exact (hterm p).add ih

private lemma intervalIntegral_countingFun_eq_log {M : ℕ → ℝ} (hM : IsLogConvexWeightSeq M)
    {p : ℕ} (hp : 1 ≤ p) {a b : ℝ} (ha : quotSeq M p ≤ a) (hb : b ≤ quotSeq M (p + 1))
    (hab : a ≤ b) :
    ∫ u in a..b, (countingFun M u : ℝ) / u = (p : ℝ) * Real.log (b / a) := by
  have hapos : 0 < a := lt_of_lt_of_le (hM.quotSeq_pos p) ha
  have hbpos : 0 < b := lt_of_lt_of_le hapos hab
  have hEq : Set.EqOn (fun u : ℝ ↦ (countingFun M u : ℝ) / u) (fun u : ℝ ↦ (p : ℝ) / u)
      (Set.Ioo a b) := fun u hu ↦ by
    dsimp only
    rw [countingFun_eq_of_mem_Ico hM hp (ha.trans hu.1.le) (hu.2.trans_le hb)]
  have h1 : ∫ u in a..b, (countingFun M u : ℝ) / u = ∫ u in a..b, (p : ℝ) / u := by
    rw [intervalIntegral.integral_of_le hab, intervalIntegral.integral_of_le hab,
      MeasureTheory.integral_Ioc_eq_integral_Ioo,
      MeasureTheory.integral_Ioc_eq_integral_Ioo (f := fun u : ℝ ↦ (p : ℝ) / u)]
    exact MeasureTheory.setIntegral_congr_fun measurableSet_Ioo hEq
  have h2 : ∫ u in a..b, (p : ℝ) / u = (p : ℝ) * ∫ u in a..b, u⁻¹ := by
    simp_rw [div_eq_mul_inv]
    exact intervalIntegral.integral_const_mul (p : ℝ) _
  have h0_notMem : (0 : ℝ) ∉ Set.uIcc a b := by
    rw [Set.uIcc_of_le hab]
    exact fun h ↦ by linarith [h.1]
  rw [h1, h2, integral_inv h0_notMem, Real.log_div hbpos.ne' hapos.ne']

private lemma intervalIntegrable_countingFun_div_zero {M : ℕ → ℝ} (hM : IsLogConvexWeightSeq M)
    {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ quotSeq M 1) :
    IntervalIntegrable (fun u : ℝ ↦ (countingFun M u : ℝ) / u) volume 0 t := by
  have h0 : IntervalIntegrable (fun _ : ℝ ↦ (0 : ℝ)) volume 0 t := intervalIntegrable_const
  refine h0.congr_ae ((ae_restrict_iff' measurableSet_uIoc).mpr (MeasureTheory.ae_iff.mpr ?_))
  have hsub : {x : ℝ | ¬ (x ∈ Set.uIoc 0 t → (0 : ℝ) = (countingFun M x : ℝ) / x)} ⊆ {t} := by
    intro x hx
    simp only [Set.mem_ofPred_eq, not_forall] at hx
    rw [Set.uIoc_of_le ht0] at hx
    by_contra hxt
    have hxlt : x < t := lt_of_le_of_ne hx.1.2 hxt
    have hcz : countingFun M x = 0 := countingFun_eq_zero_of_lt hM (hxlt.trans_le ht1)
    exact hx.2 (by simp [hcz])
  exact MeasureTheory.measure_mono_null hsub (MeasureTheory.measure_singleton t)

private lemma intervalIntegral_countingFun_zero_to_le {M : ℕ → ℝ} (hM : IsLogConvexWeightSeq M)
    {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ quotSeq M 1) :
    ∫ u in (0 : ℝ)..t, (countingFun M u : ℝ) / u = 0 := by
  rw [intervalIntegral.integral_of_le ht0, MeasureTheory.integral_Ioc_eq_integral_Ioo]
  have hEq : Set.EqOn (fun u : ℝ ↦ (countingFun M u : ℝ) / u) (fun _ ↦ (0 : ℝ)) (Set.Ioo 0 t) :=
    fun u hu ↦ by simp [countingFun_eq_zero_of_lt hM (hu.2.trans_le ht1)]
  rw [MeasureTheory.setIntegral_congr_fun measurableSet_Ioo hEq]
  simp

private lemma exists_interval_quotSeq {M : ℕ → ℝ} (hM : IsLogConvexWeightSeq M)
    {t : ℝ} (ht : quotSeq M 1 ≤ t) :
    ∃ p : ℕ, 1 ≤ p ∧ quotSeq M p ≤ t ∧ t ≤ quotSeq M (p + 1) := by
  classical
  have hex : ∃ m : ℕ, 1 ≤ m ∧ t ≤ quotSeq M (m + 1) := by
    obtain ⟨Q, hQ⟩ := tendsto_atTop_atTop.mp hM.tendsto_quotSeq t
    exact ⟨max Q 1, le_max_right Q 1, hQ (max Q 1 + 1) (by omega)⟩
  set p : ℕ := Nat.find hex
  have hp_spec : 1 ≤ p ∧ t ≤ quotSeq M (p + 1) := Nat.find_spec hex
  have hlo : quotSeq M p ≤ t := by
    by_cases hp1 : p = 1
    · rwa [hp1]
    · have hp_gt : 2 ≤ p := by omega
      have hnot : ¬ t ≤ quotSeq M (p - 1 + 1) := fun h ↦
        Nat.find_min hex (show p - 1 < p by omega) ⟨by omega, h⟩
      rw [Nat.sub_add_cancel hp_spec.1] at hnot
      exact (not_le.mp hnot).le
  exact ⟨p, hp_spec.1, hlo, hp_spec.2⟩

/-- `\eqref{assointrepr}` (interval from `quotSeq M 1`):
$\omega_M(t) = \int_{\mu_1}^t \frac{\Sigma_M(u)}{u}\,du$ for $t \ge \mu_1$. -/
theorem assocFun_eq_integral_countingFun_from_quotOne {M : ℕ → ℝ} (hM : IsLogConvexWeightSeq M)
    {t : ℝ} (ht : quotSeq M 1 ≤ t) :
    assocFun M t = ∫ u in quotSeq M 1..t, (countingFun M u : ℝ) / u := by
  have aux : ∀ p : ℕ, 1 ≤ p → ∀ s : ℝ, quotSeq M p ≤ s → s ≤ quotSeq M (p + 1) →
      assocFun M s = ∫ u in quotSeq M 1..s, (countingFun M u : ℝ) / u := by
    intro p hp
    induction p with
    | zero => omega
    | succ k ih =>
      intro s hlo hhi
      by_cases hk : k = 0
      · subst hk
        rw [hM.assocFun_eq_log_of_mem_Icc (by omega) hlo hhi, hM.zero_eq, one_mul, pow_one]
        have hquot1 : quotSeq M 1 = M 1 := by simp [quotSeq_succ, hM.zero_eq]
        rw [intervalIntegral_countingFun_eq_log hM le_rfl le_rfl hhi hlo, Nat.cast_one, one_mul,
          hquot1]
      · have hk1 : 1 ≤ k := Nat.one_le_iff_ne_zero.mpr hk
        have hq_1_mem : (1 : ℕ) ∈ Set.Ici 1 := Set.mem_Ici.mpr le_rfl
        have hq_k_mem : k ∈ Set.Ici 1 := Set.mem_Ici.mpr hk1
        have hq_k1_mem : k + 1 ∈ Set.Ici 1 := Set.mem_Ici.mpr (Nat.le_trans hk1 (Nat.le_succ k))
        have hq_1k1 : quotSeq M 1 ≤ quotSeq M (k + 1) :=
          hM.monotoneOn_quotSeq hq_1_mem hq_k1_mem (Nat.le_trans hk1 (Nat.le_succ k))
        have hq_lo : quotSeq M k ≤ quotSeq M (k + 1) :=
          hM.monotoneOn_quotSeq hq_k_mem hq_k1_mem (Nat.le_succ k)
        have h_ih := ih hk1 (quotSeq M (k + 1)) hq_lo le_rfl
        have h_add := intervalIntegral.integral_add_adjacent_intervals
          (intervalIntegrable_countingFun_div hM le_rfl hq_1k1)
          (intervalIntegrable_countingFun_div hM hq_1k1 hlo)
        rw [← h_add, ← h_ih, hM.assocFun_eq_log_of_mem_Icc hk1 hq_lo le_rfl,
          hM.assocFun_eq_log_of_mem_Icc (by omega) hlo hhi,
          intervalIntegral_countingFun_eq_log hM (by omega) le_rfl hhi hlo,
          hM.zero_eq, one_mul, one_mul]
        have hqk_pos : 0 < quotSeq M (k + 1) := hM.quotSeq_pos (k + 1)
        have hs_pos : 0 < s := lt_of_lt_of_le hqk_pos hlo
        have h1 : 0 < quotSeq M (k + 1) ^ k / M k := by positivity [hM.pos k]
        have h2 : 0 < (s / quotSeq M (k + 1)) ^ (k + 1) := by positivity
        rw [← Real.log_pow, ← Real.log_mul h1.ne' h2.ne']
        congr 1
        rw [div_pow, quotSeq_succ]
        have hMk : M k ≠ 0 := hM.ne_zero k
        have hqpow : quotSeq M (k + 1) ^ (k + 1) = quotSeq M (k + 1) ^ k * quotSeq M (k + 1) :=
          pow_succ _ k
        rw [← quotSeq_succ M k, hqpow]
        have hmul : quotSeq M (k + 1) ^ k / M k * (s ^ (k + 1) /
            (quotSeq M (k + 1) ^ k * quotSeq M (k + 1))) =
            s ^ (k + 1) / (M k * quotSeq M (k + 1)) := by
          field_simp [hqk_pos.ne', hMk]
        rw [hmul, quotSeq_succ, mul_div_cancel₀ _ hMk]
  obtain ⟨p, hp, hlo, hhi⟩ := exists_interval_quotSeq hM ht
  exact aux p hp t hlo hhi

/-- `\eqref{assointrepr}`: $\omega_M(t) = \int_0^t \frac{\Sigma_M(u)}{u}\,du$ for all $t \ge 0$. -/
theorem assocFun_eq_integral_countingFun {M : ℕ → ℝ} (hM : IsLogConvexWeightSeq M)
    {t : ℝ} (ht : 0 ≤ t) :
    assocFun M t = ∫ u in (0 : ℝ)..t, (countingFun M u : ℝ) / u := by
  rcases le_or_gt t (quotSeq M 1) with ht1 | ht1
  · rw [hM.assocFun_eq_zero_of_le_quotOne ht1, intervalIntegral_countingFun_zero_to_le hM ht ht1]
  · have hq1_nn : 0 ≤ quotSeq M 1 := (hM.quotSeq_pos 1).le
    have hadd := intervalIntegral.integral_add_adjacent_intervals
      (intervalIntegrable_countingFun_div_zero hM hq1_nn le_rfl)
      (intervalIntegrable_countingFun_div hM le_rfl ht1.le)
    rw [← hadd, intervalIntegral_countingFun_zero_to_le hM hq1_nn le_rfl, zero_add,
      assocFun_eq_integral_countingFun_from_quotOne hM ht1.le]

/-! ### Section 3: Gevrey-1 Associated Function Bounds and `\label{MG1equivlemma}` -/

/-- Upper bound $\omega_{G^1}(t) \le t$ for all $t \ge 0$. -/
theorem assocFun_gevreyOne_le {t : ℝ} (ht : 0 ≤ t) : assocFun (gevreySeq 1) t ≤ t := by
  rcases eq_or_lt_of_le ht with rfl | htpos
  · simp
  · rw [assocFun_of_pos _ htpos]; refine ciSup_le fun p ↦ ?_
    have h1 := (Finset.single_le_sum (f := fun k ↦ t ^ k / (k.factorial : ℝ))
      (fun k _ ↦ by positivity) (Finset.mem_range.mpr (Nat.lt_succ_self p))).trans
      (Real.sum_le_exp_of_nonneg ht (p + 1))
    simpa [gevreySeq_one_eq_factorial, Real.log_exp] using
      Real.log_le_log (by positivity : 0 < t ^ p / (p.factorial : ℝ)) h1

/-- Lower bound $t / 2 - \log 2 \le \omega_{G^1}(t)$ for all $t \ge 0$. -/
theorem le_assocFun_gevreyOne {t : ℝ} (ht : 0 ≤ t) :
    t / 2 - Real.log 2 ≤ assocFun (gevreySeq 1) t := by
  have hW : IsWeightSeq (gevreySeq 1) := isLCWeightSeq_gevreyOne.isWeightSeq
  set E : ℝ := Real.exp (assocFun (gevreySeq 1) t)
  have hterm : ∀ p : ℕ, (t / 2) ^ p / (p.factorial : ℝ) ≤ (1 / 2 : ℝ) ^ p * E := fun p ↦ by
    have h1 := hW.pow_mul_seqWeight_le ht p
    rw [gevreySeq_one_eq_factorial, seqWeight_apply, Real.exp_neg, ← div_eq_mul_inv,
      div_le_iff₀ (Real.exp_pos _)] at h1
    have h2 : t ^ p / (p.factorial : ℝ) ≤ E :=
      (div_le_iff₀ (Nat.cast_pos.mpr (Nat.factorial_pos p))).mpr (by linarith)
    exact (by rw [div_pow, one_div, inv_pow]; ring :
      (t / 2) ^ p / (p.factorial : ℝ) = (1 / 2 : ℝ) ^ p * (t ^ p / (p.factorial : ℝ))) ▸
      mul_le_mul_of_nonneg_left h2 (by positivity)
  have hsum1 : HasSum (fun p : ℕ ↦ (t / 2) ^ p / (p.factorial : ℝ)) (Real.exp (t / 2)) := by
    rw [Real.exp_eq_exp_ℝ]; exact NormedSpace.expSeries_div_hasSum_exp (t / 2)
  have hlog := Real.log_le_log (Real.exp_pos _)
    (hasSum_le hterm hsum1 (hasSum_geometric_two.mul_right E))
  rw [Real.log_exp, Real.log_mul two_ne_zero (Real.exp_ne_zero _), Real.log_exp] at hlog
  linarith

/-- Linear two-sided equivalence of `assocFun (gevreySeq 1)` on `[0, ∞)`. -/
theorem assocFun_gevreyOne_bounds :
    ∃ C ≥ (1 : ℝ), ∀ t ≥ (0 : ℝ),
      t / C - C ≤ assocFun (gevreySeq 1) t ∧ assocFun (gevreySeq 1) t ≤ C * t + C := by
  refine ⟨2, by norm_num, fun t ht ↦ ⟨?_, by linarith [assocFun_gevreyOne_le ht]⟩⟩
  have hlog2 : Real.log 2 ≤ 2 := by
    simpa [Real.log_exp] using
      Real.log_le_log zero_lt_two
        (by linarith [Real.add_one_le_exp (2 : ℝ)] : (2 : ℝ) ≤ Real.exp 2)
  linarith [le_assocFun_gevreyOne ht]

/-- `\label{MG1equivlemma}`: 5-way equivalence for a log-convex weight sequence `M` being
growth-equivalent to `gevreySeq 1` ($G^1 = (p!)$). -/
theorem seqEquiv_gevreyOne_tfae {M : ℕ → ℝ} (hM : IsLogConvexWeightSeq M) :
    [ SeqEquiv M (gevreySeq 1),
      ∃ c C : ℝ, 0 < c ∧ c ≤ C ∧ ∀ p ≥ 1, c ≤ quotSeq M p / (p : ℝ) ∧ quotSeq M p / (p : ℝ) ≤ C,
      ∃ C ≥ (1 : ℝ), ∀ t ≥ (0 : ℝ),
        assocFun (gevreySeq 1) (t / C) ≤ assocFun M t ∧
          assocFun M t ≤ assocFun (gevreySeq 1) (C * t),
      ∃ C ≥ (1 : ℝ), ∀ t ≥ (0 : ℝ),
        seqWeight (gevreySeq 1) (C * t) ≤ seqWeight M t ∧
          seqWeight M t ≤ seqWeight (gevreySeq 1) (t / C),
      ∃ C ≥ (1 : ℝ), ∃ C₁ ≥ (1 : ℝ), ∀ t ≥ (0 : ℝ),
        C₁⁻¹ * Real.exp (-C * t) ≤ seqWeight M t ∧
          seqWeight M t ≤ C₁ * Real.exp (-t / C) ].TFAE := by
  have hG1 : IsLogConvexWeightSeq (gevreySeq 1) := isLCWeightSeq_gevreyOne.isLogConvexWeightSeq
  have h12 : SeqEquiv M (gevreySeq 1) →
      ∃ c C : ℝ, 0 < c ∧ c ≤ C ∧ ∀ p ≥ 1,
        c ≤ quotSeq M p / (p : ℝ) ∧ quotSeq M p / (p : ℝ) ≤ C := by
    intro hEq
    have hmg : HasModerateGrowth M :=
      (hasModerateGrowth_iff_of_seqEquiv hEq hM.pos hG1.pos hM.zero_eq hG1.zero_eq).mpr
        (hasModerateGrowth_gevreySeq zero_lt_one)
    obtain ⟨A, hA, hquot⟩ := (hasModerateGrowth_iff_quot_le_root hM).mp hmg
    rw [seqEquiv_iff] at hEq
    obtain ⟨C₁, hC₁, hM_le⟩ := (seqPreceq_iff_pow_le hM.pos hG1.pos hM.zero_eq hG1.zero_eq).mp hEq.1
    obtain ⟨C₂, hC₂, hG_le⟩ := (seqPreceq_iff_pow_le hG1.pos hM.pos hG1.zero_eq hM.zero_eq).mp hEq.2
    refine ⟨(Real.exp 1 * C₂)⁻¹, max (A * C₁) (Real.exp 1 * C₂)⁻¹, by positivity,
      le_max_right _ _, fun p hp ↦ ?_⟩
    have hppos : (0 : ℝ) < p := Nat.cast_pos.mpr (by omega)
    have hroot1 : (M p) ^ ((p : ℝ)⁻¹) ≤ C₁ * (p.factorial : ℝ) ^ ((p : ℝ)⁻¹) := by
      have h1 := Real.rpow_le_rpow (hM.pos p).le (by simpa using hM_le p)
        (by positivity : (0 : ℝ) ≤ (p : ℝ)⁻¹)
      rwa [Real.mul_rpow (by positivity) (Nat.cast_nonneg _), rpow_inv_nat_pow (by linarith) hp]
        at h1
    have hroot2 : (p.factorial : ℝ) ^ ((p : ℝ)⁻¹) ≤ (p : ℝ) := by
      have h1 := Real.rpow_le_rpow (Nat.cast_nonneg _) (factorial_le_pow_self p)
        (by positivity : (0 : ℝ) ≤ (p : ℝ)⁻¹)
      rwa [rpow_inv_nat_pow (Nat.cast_nonneg _) hp] at h1
    have hup : quotSeq M p / (p : ℝ) ≤ max (A * C₁) (Real.exp 1 * C₂)⁻¹ := by
      have hq := (hquot p hp).trans (mul_le_mul_of_nonneg_left (hroot1.trans
        (mul_le_mul_of_nonneg_left hroot2 (by linarith))) (by linarith))
      exact ((div_le_iff₀ hppos).mpr (by linarith)).trans (le_max_left _ _)
    have hlow : (Real.exp 1 * C₂)⁻¹ ≤ quotSeq M p / (p : ℝ) := by
      have hp_exp : (p : ℝ) ≤ Real.exp 1 * (p.factorial : ℝ) ^ ((p : ℝ)⁻¹) := by
        have hfac : (p : ℝ) ^ p ≤ Real.exp 1 ^ p * (p.factorial : ℝ) := by
          simpa [← Real.exp_nat_mul, mul_one] using pow_self_le_exp_mul_factorial p
        have h1 := Real.rpow_le_rpow (pow_nonneg hppos.le p) hfac
          (by positivity : (0 : ℝ) ≤ (p : ℝ)⁻¹)
        rwa [rpow_inv_nat_pow hppos.le hp, Real.mul_rpow (pow_nonneg (Real.exp_pos _).le p)
          (Nat.cast_nonneg _), rpow_inv_nat_pow (Real.exp_pos _).le hp] at h1
      have hG2 : (p.factorial : ℝ) ^ ((p : ℝ)⁻¹) ≤ C₂ * (M p) ^ ((p : ℝ)⁻¹) := by
        have h1 := Real.rpow_le_rpow (Nat.cast_nonneg _) (by simpa using hG_le p)
          (by positivity : (0 : ℝ) ≤ (p : ℝ)⁻¹)
        rwa [Real.mul_rpow (by positivity) (hM.pos p).le, rpow_inv_nat_pow (by linarith) hp] at h1
      have hcomb : (p : ℝ) ≤ (Real.exp 1 * C₂) * quotSeq M p := by
        calc (p : ℝ) ≤ Real.exp 1 * (C₂ * (M p) ^ ((p : ℝ)⁻¹)) :=
              hp_exp.trans (mul_le_mul_of_nonneg_left hG2 (Real.exp_pos _).le)
          _ = (Real.exp 1 * C₂) * (M p) ^ ((p : ℝ)⁻¹) := by ring
          _ ≤ (Real.exp 1 * C₂) * quotSeq M p :=
              mul_le_mul_of_nonneg_left (hM.isLogConvexSeq.root_le_quotSeq hM.zero_eq hp)
                (by positivity)
      rw [le_div_iff₀ hppos, inv_mul_le_iff₀ (by positivity)]
      linarith
    exact ⟨hlow, hup⟩
  have h21 : (∃ c C : ℝ, 0 < c ∧ c ≤ C ∧ ∀ p ≥ 1,
      c ≤ quotSeq M p / (p : ℝ) ∧ quotSeq M p / (p : ℝ) ≤ C) → SeqEquiv M (gevreySeq 1) := by
    rintro ⟨c, C, hc, hcC, hbd⟩
    have hprod_bounds : ∀ p : ℕ, c ^ p * (p.factorial : ℝ) ≤ M p ∧
        M p ≤ C ^ p * (p.factorial : ℝ) := fun p ↦ by
      rw [← prod_quotSeq_eq hM.ne_zero hM.zero_eq p]
      have hfac_prod : (p.factorial : ℝ) = ∏ i ∈ Finset.Icc 1 p, (i : ℝ) := by
        induction p with
        | zero => simp
        | succ n ih =>
          rw [Finset.prod_Icc_succ_top (by omega : 1 ≤ n + 1), ← ih, Nat.factorial_succ,
            Nat.cast_mul, mul_comm]
      have hlow : ∏ i ∈ Finset.Icc 1 p, c * (i : ℝ) ≤ ∏ i ∈ Finset.Icc 1 p, quotSeq M i :=
        Finset.prod_le_prod₀ (fun i _ ↦ by positivity) fun i hi ↦ by
          have hi1 : 1 ≤ i := (Finset.mem_Icc.mp hi).1
          exact (le_div_iff₀ (Nat.cast_pos.mpr hi1)).mp (hbd i hi1).1
      have hup : ∏ i ∈ Finset.Icc 1 p, quotSeq M i ≤ ∏ i ∈ Finset.Icc 1 p, C * (i : ℝ) :=
        Finset.prod_le_prod₀ (fun i _ ↦ (hM.quotSeq_pos i).le) fun i hi ↦ by
          have hi1 : 1 ≤ i := (Finset.mem_Icc.mp hi).1
          exact (div_le_iff₀ (Nat.cast_pos.mpr hi1)).mp (hbd i hi1).2
      rw [Finset.prod_mul_distrib, Finset.prod_const, Nat.card_Icc, Nat.add_sub_cancel,
        ← hfac_prod] at hlow hup
      exact ⟨hlow, hup⟩
    rw [seqEquiv_iff, seqPreceq_iff_pow_le hM.pos hG1.pos hM.zero_eq hG1.zero_eq,
      seqPreceq_iff_pow_le hG1.pos hM.pos hG1.zero_eq hM.zero_eq]
    refine ⟨⟨max C 1, le_max_right _ _, fun p ↦ ?_⟩,
      ⟨max c⁻¹ 1, le_max_right _ _, fun p ↦ ?_⟩⟩
    · rw [gevreySeq_one_eq_factorial]
      exact (hprod_bounds p).2.trans (mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ (hc.le.trans hcC) (le_max_left C 1) p) (Nat.cast_nonneg _))
    · have hc_inv : (p.factorial : ℝ) ≤ (c⁻¹) ^ p * M p := by
        rw [inv_pow, ← div_eq_inv_mul, le_div_iff₀ (pow_pos hc p), mul_comm]
        exact (hprod_bounds p).1
      rw [gevreySeq_one_eq_factorial]
      exact hc_inv.trans (mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ (inv_nonneg.mpr hc.le) (le_max_left _ _) p) (hM.pos p).le)
  have h13 : SeqEquiv M (gevreySeq 1) → ∃ C ≥ (1 : ℝ), ∀ t ≥ (0 : ℝ),
      assocFun (gevreySeq 1) (t / C) ≤ assocFun M t ∧
        assocFun M t ≤ assocFun (gevreySeq 1) (C * t) := by
    intro hEq; rw [seqEquiv_iff] at hEq
    obtain ⟨C₁, hC₁, hM_le⟩ := (seqPreceq_iff_pow_le hM.pos hG1.pos hM.zero_eq hG1.zero_eq).mp hEq.1
    obtain ⟨C₂, hC₂, hG_le⟩ := (seqPreceq_iff_pow_le hG1.pos hM.pos hG1.zero_eq hM.zero_eq).mp hEq.2
    set C : ℝ := max C₁ C₂
    have hC : 1 ≤ C := le_trans hC₁ (le_max_left _ _)
    have hCpos : 0 < C := by linarith
    refine ⟨C, hC, fun t ht ↦ ?_⟩
    rcases eq_or_lt_of_le ht with rfl | htpos
    · simp
    · constructor
      · rw [assocFun_of_pos _ (div_pos htpos hCpos)]
        refine ciSup_le fun p ↦ (Real.log_le_log (by positivity [hG1.pos 0, hG1.pos p]) ?_).trans
          (hM.isWeightSeq.le_assocFun htpos p)
        rw [hG1.zero_eq, hM.zero_eq, one_mul, one_mul, div_pow]
        have hMp : M p ≤ C ^ p * gevreySeq 1 p :=
          (hM_le p).trans (mul_le_mul_of_nonneg_right
            (pow_le_pow_left₀ (by linarith) (le_max_left _ _) p) (hG1.pos p).le)
        rw [div_div, div_le_div_iff₀ (mul_pos (pow_pos hCpos p) (hG1.pos p)) (hM.pos p)]
        exact mul_le_mul_of_nonneg_left hMp (pow_nonneg htpos.le p)
      · rw [assocFun_of_pos M htpos]
        refine ciSup_le fun p ↦ (Real.log_le_log (by positivity [hM.pos 0, hM.pos p]) ?_).trans
          (hG1.isWeightSeq.le_assocFun (mul_pos hCpos htpos) p)
        rw [hG1.zero_eq, hM.zero_eq, one_mul, one_mul, mul_pow]
        have hGp : gevreySeq 1 p ≤ C ^ p * M p :=
          (hG_le p).trans (mul_le_mul_of_nonneg_right
            (pow_le_pow_left₀ (by linarith) (le_max_right _ _) p) (hM.pos p).le)
        rw [div_le_div_iff₀ (hM.pos p) (hG1.pos p)]
        calc t ^ p * gevreySeq 1 p ≤ t ^ p * (C ^ p * M p) :=
              mul_le_mul_of_nonneg_left hGp (pow_nonneg htpos.le p)
          _ = C ^ p * t ^ p * M p := by ring
  have h31 : (∃ C ≥ (1 : ℝ), ∀ t ≥ (0 : ℝ),
      assocFun (gevreySeq 1) (t / C) ≤ assocFun M t ∧
        assocFun M t ≤ assocFun (gevreySeq 1) (C * t)) → SeqEquiv M (gevreySeq 1) := by
    rintro ⟨C, hC, hbd⟩
    have hCpos : 0 < C := by linarith
    rw [seqEquiv_iff, seqPreceq_iff_pow_le hM.pos hG1.pos hM.zero_eq hG1.zero_eq,
      seqPreceq_iff_pow_le hG1.pos hM.pos hG1.zero_eq hM.zero_eq]
    have : Nonempty (Set.Ici (0 : ℝ)) := ⟨⟨0, le_rfl⟩⟩
    refine ⟨⟨C, hC, fun p ↦ ?_⟩, ⟨C, hC, fun p ↦ ?_⟩⟩
    · rw [hM.eq_iSup_pow_mul_seqWeight p]
      refine ciSup_le fun ⟨t, ht⟩ ↦ ?_
      have h1 : seqWeight M t ≤ seqWeight (gevreySeq 1) (t / C) := by
        rw [seqWeight_apply, seqWeight_apply]
        exact Real.exp_le_exp.mpr (neg_le_neg (hbd t ht).1)
      calc t ^ p * seqWeight M t ≤ t ^ p * seqWeight (gevreySeq 1) (t / C) :=
            mul_le_mul_of_nonneg_left h1 (pow_nonneg ht p)
        _ = C ^ p * ((t / C) ^ p * seqWeight (gevreySeq 1) (t / C)) := by
            rw [div_pow]; field_simp [pow_ne_zero p hCpos.ne']
        _ ≤ C ^ p * gevreySeq 1 p := mul_le_mul_of_nonneg_left
            (hG1.isWeightSeq.pow_mul_seqWeight_le (div_nonneg ht hCpos.le) p)
            (pow_nonneg hCpos.le p)
    · rw [hG1.eq_iSup_pow_mul_seqWeight p]
      refine ciSup_le fun ⟨t, ht⟩ ↦ ?_
      have h1 : seqWeight (gevreySeq 1) t ≤ seqWeight M (t / C) := by
        have hle := (hbd (t / C) (div_nonneg ht hCpos.le)).2
        rw [mul_div_cancel₀ _ hCpos.ne'] at hle
        rw [seqWeight_apply, seqWeight_apply]
        exact Real.exp_le_exp.mpr (neg_le_neg hle)
      calc t ^ p * seqWeight (gevreySeq 1) t ≤ t ^ p * seqWeight M (t / C) :=
            mul_le_mul_of_nonneg_left h1 (pow_nonneg ht p)
        _ = C ^ p * ((t / C) ^ p * seqWeight M (t / C)) := by
            rw [div_pow]; field_simp [pow_ne_zero p hCpos.ne']
        _ ≤ C ^ p * M p := mul_le_mul_of_nonneg_left
            (hM.isWeightSeq.pow_mul_seqWeight_le (div_nonneg ht hCpos.le) p)
            (pow_nonneg hCpos.le p)
  have h34 : (∃ C ≥ (1 : ℝ), ∀ t ≥ (0 : ℝ),
      assocFun (gevreySeq 1) (t / C) ≤ assocFun M t ∧
        assocFun M t ≤ assocFun (gevreySeq 1) (C * t)) ↔
      (∃ C ≥ (1 : ℝ), ∀ t ≥ (0 : ℝ),
        seqWeight (gevreySeq 1) (C * t) ≤ seqWeight M t ∧
          seqWeight M t ≤ seqWeight (gevreySeq 1) (t / C)) := by
    constructor
    · rintro ⟨C, hC, h⟩
      refine ⟨C, hC, fun t ht ↦ ?_⟩
      exact ⟨by
        rw [seqWeight_apply, seqWeight_apply]
        exact Real.exp_le_exp.mpr (neg_le_neg (h t ht).2), by
        rw [seqWeight_apply, seqWeight_apply]
        exact Real.exp_le_exp.mpr (neg_le_neg (h t ht).1)⟩
    · rintro ⟨C, hC, h⟩
      refine ⟨C, hC, fun t ht ↦ ⟨?_, ?_⟩⟩
      · have h2 := (h t ht).2
        rw [seqWeight_apply, seqWeight_apply] at h2
        exact neg_le_neg_iff.mp (Real.exp_le_exp.mp h2)
      · have h1 := (h t ht).1
        rw [seqWeight_apply, seqWeight_apply] at h1
        exact neg_le_neg_iff.mp (Real.exp_le_exp.mp h1)
  have h45 : (∃ C ≥ (1 : ℝ), ∀ t ≥ (0 : ℝ),
      seqWeight (gevreySeq 1) (C * t) ≤ seqWeight M t ∧
        seqWeight M t ≤ seqWeight (gevreySeq 1) (t / C)) →
      (∃ C ≥ (1 : ℝ), ∃ C₁ ≥ (1 : ℝ), ∀ t ≥ (0 : ℝ),
        C₁⁻¹ * Real.exp (-C * t) ≤ seqWeight M t ∧
          seqWeight M t ≤ C₁ * Real.exp (-t / C)) := by
    rintro ⟨C, hC, h⟩
    have hCpos : 0 < C := by linarith
    refine ⟨2 * C, by linarith, 2, by norm_num, fun t ht ↦ ?_⟩
    have ⟨hlo, hhi⟩ := h t ht
    constructor
    · have hup := assocFun_gevreyOne_le (mul_nonneg hCpos.le ht)
      have hexp : Real.exp (-(2 * C) * t) ≤ seqWeight (gevreySeq 1) (C * t) := by
        rw [seqWeight_apply, Real.exp_le_exp]
        nlinarith
      have hhalf : (2 : ℝ)⁻¹ * Real.exp (-(2 * C) * t) ≤ Real.exp (-(2 * C) * t) := by
        nlinarith [Real.exp_pos (-(2 * C) * t)]
      exact hhalf.trans (hexp.trans hlo)
    · have hlow := le_assocFun_gevreyOne (div_nonneg ht hCpos.le)
      have hexp : seqWeight (gevreySeq 1) (t / C) ≤ 2 * Real.exp (-t / (2 * C)) := by
        calc seqWeight (gevreySeq 1) (t / C)
            = Real.exp (-assocFun (gevreySeq 1) (t / C)) := seqWeight_apply _ _
          _ ≤ Real.exp (Real.log 2 - t / (2 * C)) := by
              rw [Real.exp_le_exp, show t / C / 2 = t / (2 * C) by ring] at *
              linarith
          _ = 2 * Real.exp (-t / (2 * C)) := by
              rw [sub_eq_add_neg, Real.exp_add, Real.exp_log two_pos, neg_div]
      exact hhi.trans hexp
  have h51 : (∃ C ≥ (1 : ℝ), ∃ C₁ ≥ (1 : ℝ), ∀ t ≥ (0 : ℝ),
      C₁⁻¹ * Real.exp (-C * t) ≤ seqWeight M t ∧
        seqWeight M t ≤ C₁ * Real.exp (-t / C)) → SeqEquiv M (gevreySeq 1) := by
    rintro ⟨C, hC, C₁, hC₁, h⟩
    have hCpos : 0 < C := by linarith
    have hC₁pos : 0 < C₁ := by linarith
    rw [seqEquiv_iff, seqPreceq_iff_pow_le hM.pos hG1.pos hM.zero_eq hG1.zero_eq,
      seqPreceq_iff_pow_le hG1.pos hM.pos hG1.zero_eq hM.zero_eq]
    have : Nonempty (Set.Ici (0 : ℝ)) := ⟨⟨0, le_rfl⟩⟩
    refine ⟨⟨C * C₁, one_le_mul_of_one_le_of_one_le hC hC₁, fun p ↦ ?_⟩,
      ⟨C₁ * (Real.exp 1 * C), one_le_mul_of_one_le_of_one_le hC₁
        (one_le_mul_of_one_le_of_one_le (by linarith [Real.add_one_le_exp (1 : ℝ)]) hC),
        fun p ↦ ?_⟩⟩
    · cases p with
      | zero => simp [hM.zero_eq]
      | succ n =>
        rw [hM.eq_iSup_pow_mul_seqWeight (n + 1)]
        refine ciSup_le fun ⟨t, ht⟩ ↦ ?_
        have ht0 : 0 ≤ t := ht
        have hexp_le : (t / C) ^ (n + 1) * Real.exp (-t / C) ≤ ((n + 1).factorial : ℝ) := by
          have hsum := (Finset.single_le_sum (f := fun k ↦ (t / C) ^ k / (k.factorial : ℝ))
            (fun k _ ↦ by positivity) (Finset.mem_range.mpr (Nat.lt_succ_self (n + 1)))).trans
            (Real.sum_le_exp_of_nonneg (div_nonneg ht0 hCpos.le) (n + 2))
          rw [div_le_iff₀ (Nat.cast_pos.mpr (Nat.factorial_pos (n + 1)))] at hsum
          calc (t / C) ^ (n + 1) * Real.exp (-t / C)
              = (t / C) ^ (n + 1) * (Real.exp (t / C))⁻¹ := by
                rw [neg_div, Real.exp_neg]
            _ ≤ (Real.exp (t / C) * ((n + 1).factorial : ℝ)) * (Real.exp (t / C))⁻¹ :=
                mul_le_mul_of_nonneg_right hsum (by positivity)
            _ = ((n + 1).factorial : ℝ) := by
                rw [mul_comm (Real.exp _), mul_inv_cancel_right₀ (Real.exp_ne_zero _)]
        have hC₁_pow : C₁ ≤ C₁ ^ (n + 1) := le_self_pow₀ hC₁ (Nat.succ_ne_zero n)
        calc t ^ (n + 1) * seqWeight M t
            ≤ t ^ (n + 1) * (C₁ * Real.exp (-t / C)) :=
              mul_le_mul_of_nonneg_left (h t ht0).2 (pow_nonneg ht0 _)
          _ = C₁ * C ^ (n + 1) * ((t / C) ^ (n + 1) * Real.exp (-t / C)) := by
              rw [div_pow]; field_simp [pow_ne_zero (n + 1) hCpos.ne']
          _ ≤ C₁ * C ^ (n + 1) * gevreySeq 1 (n + 1) := by
              rw [gevreySeq_one_eq_factorial]
              exact mul_le_mul_of_nonneg_left hexp_le (by positivity)
          _ ≤ (C * C₁) ^ (n + 1) * gevreySeq 1 (n + 1) := by
              refine mul_le_mul_of_nonneg_right ?_ (hG1.pos (n + 1)).le
              rw [mul_pow, mul_comm (C ^ (n + 1))]
              exact mul_le_mul_of_nonneg_right hC₁_pow (pow_nonneg hCpos.le _)
    · cases p with
      | zero => simp [hM.zero_eq]
      | succ n =>
        set t : ℝ := ((n + 1 : ℕ) : ℝ) / C
        have ht : 0 ≤ t := by positivity
        have hMlow : C₁⁻¹ * ((n + 1 : ℕ) : ℝ) ^ (n + 1) / (C ^ (n + 1) * Real.exp (n + 1)) ≤
            M (n + 1) := by
          have h1 := hM.isWeightSeq.pow_mul_seqWeight_le ht (n + 1)
          have h2 := mul_le_mul_of_nonneg_left (h t ht).1 (pow_nonneg ht (n + 1))
          have hexp : Real.exp (-C * t) = (Real.exp ((n : ℝ) + 1))⁻¹ := by
            rw [show -C * t = -((n : ℝ) + 1) by dsimp [t]; push_cast; field_simp [hCpos.ne'],
              Real.exp_neg]
          have hEq : t ^ (n + 1) * (C₁⁻¹ * Real.exp (-C * t)) =
              C₁⁻¹ * ((n + 1 : ℕ) : ℝ) ^ (n + 1) / (C ^ (n + 1) * Real.exp (n + 1)) := by
            rw [hexp]; simp only [t, div_pow, Nat.cast_add, Nat.cast_one]; ring
          linarith
        have hfac_le : gevreySeq 1 (n + 1) ≤ ((n + 1 : ℕ) : ℝ) ^ (n + 1) := by
          rw [gevreySeq_one_eq_factorial]; exact factorial_le_pow_self (n + 1)
        have he1 : 1 ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
        have hC₁_pow : C₁ ≤ C₁ ^ (n + 1) := le_self_pow₀ hC₁ (Nat.succ_ne_zero n)
        have hexp_eq : Real.exp (n + 1) = Real.exp 1 ^ (n + 1) := by
          rw [← Real.exp_nat_mul, mul_one, Nat.cast_add, Nat.cast_one]
        rw [hexp_eq] at hMlow
        have hcoef : C₁ * (C ^ (n + 1) * Real.exp 1 ^ (n + 1)) ≤
            (C₁ * (Real.exp 1 * C)) ^ (n + 1) := by
          rw [mul_pow, mul_pow, mul_comm (Real.exp 1 ^ (n + 1))]
          exact mul_le_mul_of_nonneg_right hC₁_pow (by positivity)
        calc gevreySeq 1 (n + 1) ≤ ((n + 1 : ℕ) : ℝ) ^ (n + 1) := hfac_le
          _ = C₁ * (C ^ (n + 1) * Real.exp 1 ^ (n + 1)) *
                (C₁⁻¹ * ((n + 1 : ℕ) : ℝ) ^ (n + 1) / (C ^ (n + 1) * Real.exp 1 ^ (n + 1))) := by
              field_simp [hC₁pos.ne', pow_ne_zero (n + 1) hCpos.ne', Real.exp_ne_zero _]
          _ ≤ C₁ * (C ^ (n + 1) * Real.exp 1 ^ (n + 1)) * M (n + 1) :=
              mul_le_mul_of_nonneg_left hMlow (by positivity)
          _ ≤ (C₁ * (Real.exp 1 * C)) ^ (n + 1) * M (n + 1) :=
              mul_le_mul_of_nonneg_right hcoef (hM.pos (n + 1)).le
  tfae_have 1 ↔ 2 := ⟨h12, h21⟩
  tfae_have 1 ↔ 3 := ⟨h13, h31⟩
  tfae_have 3 ↔ 4 := h34
  tfae_have 4 → 5 := h45
  tfae_have 5 → 1 := h51
  tfae_finish

end Papers.arxiv_2610_11902
