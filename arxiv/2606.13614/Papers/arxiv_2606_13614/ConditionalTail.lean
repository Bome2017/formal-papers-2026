module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Divit Rawal, Nikita Zhivotovskiy,
   "Majority-of-Three is Optimal", arXiv:2606.13614 (v1), https://arxiv.org/abs/2606.13614v1.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_13614.Defs

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Probability.ConditionalProbability

/-!
# Tail Bound for Conditional Inclusion Probabilities

This module proves Lemma `lem:conditioned` of Divit Rawal and Nikita Zhivotovskiy
(*Majority-of-Three is Optimal*, `arXiv:2606.13614v1`):

## Main declarations

- `Papers.arxiv_2606_13614.condInclusionProb_tail_le`: for any probability measure $P$,
  measurable VC class $\mathcal{C}$ with $\mathrm{VC}(\mathcal{C}) = d \ge 1$ admitting a
  countable pointwise-dense subclass of indicators, deterministic selector
  $A : \alpha^m \to \mathcal{C}$ ($m \ge 1$) with $A(S) \cap S = \emptyset$, prefix
  $z \in \alpha^r$ with $p_z > 0$, and threshold $a \in (0, 1]$,
  \[
    \mathbb{P}_{X \sim P}\bigl(\alpha_z(X) > a\bigr)
    \le \frac{160}{a m}\left(d \log\frac{e}{a} + \log\frac{e}{p_z}\right).
  \]

## Source correspondence

- `main.tex` (`arXiv:2606.13614v1`): Section 3,
  Lemma `lem:conditioned` (equations `\eqref{eq:pgas}`, `\eqref{eq:compareprobs}`, and
  `\eqref{eq:uniformtail}`).

## Formalization Notes

None.
-/

public section
noncomputable section

namespace Papers.arxiv_2606_13614

open MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal NNReal ProbabilityTheory

section ConditionalTailHelpers

private lemma one_sub_exp_neg_ge_half {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    t / 2 ≤ 1 - Real.exp (-t) := by
  have hexp : t + 1 ≤ Real.exp t := Real.add_one_le_exp t
  have h1t_pos : 0 < 1 + t := by linarith
  have hprod : 1 ≤ (1 + t) * (1 - t / 2) := by nlinarith
  have hinv : (1 + t)⁻¹ ≤ 1 - t / 2 := (inv_le_iff_one_le_mul₀' h1t_pos).mpr hprod
  have hexp_inv : Real.exp (-t) ≤ (1 + t)⁻¹ := by
    rw [Real.exp_neg]
    exact inv_anti₀ h1t_pos (by linarith)
  linarith

private lemma exp_neg_sub_le {a β : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (hβ0 : 0 ≤ β) :
    1 - β + β * Real.exp (-a / 8) ≤ Real.exp (-a * β / 16) := by
  have ht0 : 0 ≤ a / 8 := by linarith
  have ht1 : a / 8 ≤ 1 := by linarith
  have h1 : Real.exp (-a / 8) ≤ 1 - a / 16 := by
    have h := one_sub_exp_neg_ge_half ht0 ht1
    rw [show -(a / 8) = -a / 8 by ring] at h
    linarith
  have h2 : 1 - β + β * Real.exp (-a / 8) ≤ 1 - a * β / 16 := by
    nlinarith [mul_le_mul_of_nonneg_left h1 hβ0]
  have h3 : 1 - a * β / 16 ≤ Real.exp (-a * β / 16) := by
    linarith [Real.add_one_le_exp (-a * β / 16)]
  exact h2.trans h3

private lemma log_ineq_conditioned {d : ℕ} (hd : 1 ≤ d) {a pz : ℝ}
    (ha0 : 0 < a) (ha1 : a ≤ 1) (hpz0 : 0 < pz) (hpz1 : pz ≤ 1) :
    Real.log (4 / (a * pz)) + 2 * (d : ℝ) * Real.log (26 / a) ≤
      10 * ((d : ℝ) * Real.log (Real.exp 1 / a) + Real.log (Real.exp 1 / pz)) := by
  have hd1 : (1 : ℝ) ≤ d := Nat.one_le_cast.mpr hd
  have hlog_a_nn : 0 ≤ Real.log (1 / a) := Real.log_nonneg ((one_le_div ha0).mpr ha1)
  have hlog_pz_nn : 0 ≤ Real.log (1 / pz) := Real.log_nonneg ((one_le_div hpz0).mpr hpz1)
  have hlog4 : Real.log 4 ≤ 2 := by
    rw [Real.log_le_iff_le_exp (by norm_num)]
    calc (4 : ℝ) ≤ (2.7182818283 : ℝ) ^ 2 := by norm_num
      _ ≤ Real.exp 1 ^ 2 := pow_le_pow_left₀ (by norm_num) Real.exp_one_gt_d9.le 2
      _ = Real.exp 2 := by rw [← Real.exp_nat_mul]; norm_num
  have hlog26 : Real.log 26 ≤ 4 := by
    rw [Real.log_le_iff_le_exp (by norm_num)]
    calc (26 : ℝ) ≤ (2.7182818283 : ℝ) ^ 4 := by norm_num
      _ ≤ Real.exp 1 ^ 4 := pow_le_pow_left₀ (by norm_num) Real.exp_one_gt_d9.le 4
      _ = Real.exp 4 := by rw [← Real.exp_nat_mul]; norm_num
  have hsplit4 : Real.log (4 / (a * pz)) = Real.log 4 + Real.log (1 / a) + Real.log (1 / pz) := by
    rw [show 4 / (a * pz) = 4 * (1 / a) * (1 / pz) by ring]
    rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by norm_num) (by positivity)]
  have hsplit26 : Real.log (26 / a) = Real.log 26 + Real.log (1 / a) := by
    rw [show 26 / a = 26 * (1 / a) by ring, Real.log_mul (by norm_num) (by positivity)]
  have hsplitea : Real.log (Real.exp 1 / a) = 1 + Real.log (1 / a) := by
    rw [show Real.exp 1 / a = Real.exp 1 * (1 / a) by ring,
      Real.log_mul (Real.exp_pos 1).ne' (by positivity), Real.log_exp]
  have hsplitepz : Real.log (Real.exp 1 / pz) = 1 + Real.log (1 / pz) := by
    rw [show Real.exp 1 / pz = Real.exp 1 * (1 / pz) by ring,
      Real.log_mul (Real.exp_pos 1).ne' (by positivity), Real.log_exp]
  rw [hsplit4, hsplit26, hsplitea, hsplitepz]
  have h2d_le : 2 * (d : ℝ) * Real.log 26 ≤ 8 * (d : ℝ) := by nlinarith
  have hlog_a_le : (2 * (d : ℝ) + 1) * Real.log (1 / a) ≤ 10 * (d : ℝ) * Real.log (1 / a) := by
    nlinarith
  calc Real.log 4 + Real.log (1 / a) + Real.log (1 / pz) +
        2 * (d : ℝ) * (Real.log 26 + Real.log (1 / a))
      = (Real.log 4 + 2 * (d : ℝ) * Real.log 26) + (2 * (d : ℝ) + 1) * Real.log (1 / a) +
          Real.log (1 / pz) := by ring
    _ ≤ (2 + 8 * (d : ℝ)) + 10 * (d : ℝ) * Real.log (1 / a) + 10 * Real.log (1 / pz) := by
        linarith
    _ ≤ 10 * (d : ℝ) + 10 * (d : ℝ) * Real.log (1 / a) + 10 + 10 * Real.log (1 / pz) := by
        linarith
    _ = 10 * ((d : ℝ) * (1 + Real.log (1 / a)) + (1 + Real.log (1 / pz))) := by ring

private lemma cond_prob_gt_half_ge {α : Type*} [MeasurableSpace α]
    (P : Measure α) [IsProbabilityMeasure P] {m r : ℕ}
    (A : (Fin m → α) → Set α) (hA : MeasurableSet {p : (Fin m → α) × α | p.2 ∈ A p.1})
    (z : Fin r → α) (hpz : 0 < jointInclusionProb P A z)
    {a : ℝ} (ha0 : 0 < a)
    (hβ : 0 < P.real {x : α | a < condInclusionProb P A z x}) :
    a * jointInclusionProb P A z / 2 ≤
      (Measure.pi fun _ : Fin m ↦ P).real
        {S : Fin m → α | a / 2 < (P[|{x : α | a < condInclusionProb P A z x}]).real (A S)} := by
  let μm : Measure (Fin m → α) := Measure.pi fun _ : Fin m ↦ P
  let G : Set α := {x : α | a < condInclusionProb P A z x}
  have hG_meas : MeasurableSet G :=
    measurableSet_lt measurable_const (measurable_condInclusionProb P hA z)
  let β : ℝ := P.real G
  have hβ_pos : 0 < β := hβ
  have hPG0 : P G ≠ 0 := by
    dsimp only [β] at hβ_pos
    rw [measureReal_def] at hβ_pos
    exact (ENNReal.toReal_pos_iff.mp hβ_pos).1.ne'
  have : IsProbabilityMeasure (P[|G]) := cond_isProbabilityMeasure hPG0
  let H : Set ((Fin m → α) × α) :=
    ((Set.univ : Set (Fin m → α)) ×ˢ G) ∩ {p : (Fin m → α) × α | p.2 ∈ A p.1}
  have hH_meas : MeasurableSet H := (MeasurableSet.univ.prod hG_meas).inter hA
  have hmeas_inter : Measurable (fun S : Fin m → α ↦ P.real (G ∩ A S)) := by
    have heq : (fun S : Fin m → α ↦ P.real (G ∩ A S)) = fun S : Fin m → α ↦
        (∫⁻ x : α, H.indicator (1 : (Fin m → α) × α → ℝ≥0∞) (S, x) ∂P).toReal := by
      ext S
      have hsec_meas : MeasurableSet (G ∩ A S) :=
        hG_meas.inter (hA.preimage (measurable_const.prodMk measurable_id))
      have hlint : ∫⁻ x : α, H.indicator (1 : (Fin m → α) × α → ℝ≥0∞) (S, x) ∂P =
          P (G ∩ A S) := by
        rw [← lintegral_indicator_one hsec_meas]
        refine lintegral_congr_ae (ae_of_all P fun x ↦ ?_)
        by_cases hx : x ∈ G ∩ A S
        · have hH : (S, x) ∈ H := ⟨⟨mem_univ S, hx.1⟩, hx.2⟩
          dsimp only; rw [indicator_of_mem hx, indicator_of_mem hH]; rfl
        · have hH : (S, x) ∉ H := fun ⟨⟨_, h1⟩, h2⟩ ↦ hx ⟨h1, h2⟩
          dsimp only; rw [indicator_of_notMem hx, indicator_of_notMem hH]
      rw [hlint, measureReal_def]
    rw [heq]
    exact (Measurable.lintegral_prod_right' (measurable_const.indicator hH_meas)).ennreal_toReal
  have hcond_eq : ∀ S : Fin m → α, (P[|G]).real (A S) = β⁻¹ * P.real (G ∩ A S) := fun S ↦ by
    rw [measureReal_def, ProbabilityTheory.cond_apply hG_meas P (A S),
      ENNReal.toReal_mul, ENNReal.toReal_inv]
    rfl
  have hmeas_cond : Measurable (fun S : Fin m → α ↦ (P[|G]).real (A S)) := by
    simp_rw [hcond_eq]
    exact hmeas_inter.const_mul β⁻¹
  let E : Set ((Fin m → α) × α) :=
    (condEvent A z ×ˢ G) ∩ {p : (Fin m → α) × α | p.2 ∈ A p.1}
  have hE_meas : MeasurableSet E :=
    ((measurableSet_condEvent hA z).prod hG_meas).inter hA
  have hint_E : Integrable (E.indicator (1 : (Fin m → α) × α → ℝ)) (μm.prod P) :=
    (integrable_const (1 : ℝ)).indicator hE_meas
  have hfubini :
      ∫ S : Fin m → α, (condEvent A z).indicator (fun S ↦ P.real (G ∩ A S)) S ∂μm =
      ∫ x : α, G.indicator
        (fun x ↦ jointInclusionProb P A z * condInclusionProb P A z x) x ∂P := by
    have hL : ∫ S : Fin m → α,
        (∫ x : α, E.indicator (1 : (Fin m → α) × α → ℝ) (S, x) ∂P) ∂μm =
        ∫ S : Fin m → α, (condEvent A z).indicator (fun S ↦ P.real (G ∩ A S)) S ∂μm := by
      refine integral_congr_ae (ae_of_all μm fun S ↦ ?_)
      by_cases hS : S ∈ condEvent A z
      · have hsec_meas : MeasurableSet (G ∩ A S) :=
          hG_meas.inter (hA.preimage (measurable_const.prodMk measurable_id))
        have h1 : ∫ x : α, (G ∩ A S).indicator (1 : α → ℝ) x ∂P = P.real (G ∩ A S) := by
          simp [hsec_meas]
        rw [indicator_of_mem hS, ← h1]
        refine integral_congr_ae (ae_of_all P fun x ↦ ?_)
        by_cases hx : x ∈ G ∩ A S
        · have hE : (S, x) ∈ E := ⟨⟨hS, hx.1⟩, hx.2⟩
          dsimp only; rw [indicator_of_mem hE, indicator_of_mem hx]; rfl
        · have hE : (S, x) ∉ E := fun ⟨⟨_, h1⟩, h2⟩ ↦ hx ⟨h1, h2⟩
          dsimp only; rw [indicator_of_notMem hE, indicator_of_notMem hx]
      · rw [indicator_of_notMem hS]
        have h0 : ∀ x : α, E.indicator (1 : (Fin m → α) × α → ℝ) (S, x) = 0 := fun x ↦ by
          have hE : (S, x) ∉ E := fun ⟨⟨h1, _⟩, _⟩ ↦ hS h1
          simp [hE]
        simp [h0]
    have hR : ∫ x : α,
        (∫ S : Fin m → α, E.indicator (1 : (Fin m → α) × α → ℝ) (S, x) ∂μm) ∂P =
        ∫ x : α, G.indicator
          (fun x ↦ jointInclusionProb P A z * condInclusionProb P A z x) x ∂P := by
      refine integral_congr_ae (ae_of_all P fun x ↦ ?_)
      by_cases hx : x ∈ G
      · have hsec_meas : MeasurableSet (condEvent A z ∩ {S | x ∈ A S}) :=
          (measurableSet_condEvent hA z).inter (measurableSet_mem_selector hA x)
        have h1 : ∫ S : Fin m → α,
            (condEvent A z ∩ {S | x ∈ A S}).indicator (1 : (Fin m → α) → ℝ) S ∂μm =
            μm.real (condEvent A z ∩ {S | x ∈ A S}) := by simp [hsec_meas]
        have hmul : jointInclusionProb P A z * condInclusionProb P A z x =
            μm.real (condEvent A z ∩ {S | x ∈ A S}) := by
          rw [condInclusionProb_def, mul_div_cancel₀ _ hpz.ne']
        rw [indicator_of_mem hx, hmul, ← h1]
        refine integral_congr_ae (ae_of_all μm fun S ↦ ?_)
        by_cases hS : S ∈ condEvent A z ∩ {S | x ∈ A S}
        · have hE : (S, x) ∈ E := ⟨⟨hS.1, hx⟩, hS.2⟩
          dsimp only; rw [indicator_of_mem hE, indicator_of_mem hS]; rfl
        · have hE : (S, x) ∉ E := fun ⟨⟨h1, _⟩, h2⟩ ↦ hS ⟨h1, h2⟩
          dsimp only; rw [indicator_of_notMem hE, indicator_of_notMem hS]
      · rw [indicator_of_notMem hx]
        have h0 : ∀ S : Fin m → α, E.indicator (1 : (Fin m → α) × α → ℝ) (S, x) = 0 := fun S ↦ by
          have hE : (S, x) ∉ E := fun ⟨⟨_, h1⟩, _⟩ ↦ hx h1
          simp [hE]
        simp [h0]
    rw [← hL, ← hR]
    exact integral_integral_swap
      (f := fun S x ↦ E.indicator (1 : (Fin m → α) × α → ℝ) (S, x)) hint_E
  have hint_const_G : Integrable
      (G.indicator (fun _ : α ↦ jointInclusionProb P A z * a)) P :=
    (integrable_const _).indicator hG_meas
  have hint_prod_G : Integrable
      (G.indicator (fun x : α ↦ jointInclusionProb P A z * condInclusionProb P A z x)) P := by
    have hmeas : Measurable
        (G.indicator (fun x : α ↦ jointInclusionProb P A z * condInclusionProb P A z x)) :=
      ((measurable_condInclusionProb P hA z).const_mul _).indicator hG_meas
    refine (integrable_const (1 : ℝ)).mono' hmeas.aestronglyMeasurable
      (ae_of_all P fun x ↦ ?_)
    by_cases hx : x ∈ G
    · rw [indicator_of_mem hx, Real.norm_eq_abs,
        abs_of_nonneg (mul_nonneg (jointInclusionProb_nonneg P A z)
          (condInclusionProb_nonneg P A z x))]
      nlinarith [jointInclusionProb_nonneg P A z, jointInclusionProb_le_one P A z,
        condInclusionProb_nonneg P A z x, condInclusionProb_le_one P A z x]
    · simp [hx]
  have hG_lower : β * (jointInclusionProb P A z * a) ≤
      ∫ S : Fin m → α, (condEvent A z).indicator (fun S ↦ P.real (G ∩ A S)) S ∂μm := by
    rw [hfubini]
    have hpt : ∀ x : α,
        G.indicator (fun _ : α ↦ jointInclusionProb P A z * a) x ≤
        G.indicator (fun x : α ↦ jointInclusionProb P A z * condInclusionProb P A z x) x :=
      fun x ↦ by
        by_cases hx : x ∈ G
        · rw [indicator_of_mem hx, indicator_of_mem hx]
          exact mul_le_mul_of_nonneg_left (le_of_lt hx) (jointInclusionProb_nonneg P A z)
        · simp [hx]
    have hint_eq : ∫ x : α, G.indicator (fun _ : α ↦ jointInclusionProb P A z * a) x ∂P =
        β * (jointInclusionProb P A z * a) := by
      simp [hG_meas, β]
    exact hint_eq ▸ integral_mono hint_const_G hint_prod_G hpt
  have hPG_lower : a * jointInclusionProb P A z ≤
      ∫ S : Fin m → α, (condEvent A z).indicator (fun S ↦ (P[|G]).real (A S)) S ∂μm := by
    have hmul : β⁻¹ * (β * (jointInclusionProb P A z * a)) ≤
        β⁻¹ * ∫ S : Fin m → α, (condEvent A z).indicator (fun S ↦ P.real (G ∩ A S)) S ∂μm :=
      mul_le_mul_of_nonneg_left hG_lower (inv_nonneg.mpr hβ_pos.le)
    rw [← mul_assoc, inv_mul_cancel₀ hβ_pos.ne', one_mul, mul_comm (jointInclusionProb P A z) a,
      ← integral_const_mul] at hmul
    refine hmul.trans_eq (integral_congr_ae (ae_of_all μm fun S ↦ ?_))
    by_cases hS : S ∈ condEvent A z
    · simp [hS, hcond_eq S]
    · simp [hS]
  let U : Set (Fin m → α) := {S : Fin m → α | a / 2 < (P[|G]).real (A S)}
  have hU_meas : MeasurableSet U := measurableSet_lt measurable_const hmeas_cond
  have hint_lhs : Integrable
      (fun S : Fin m → α ↦ (condEvent A z).indicator (fun S ↦ (P[|G]).real (A S)) S) μm := by
    refine (integrable_const (1 : ℝ)).mono'
      ((hmeas_cond.indicator (measurableSet_condEvent hA z)).aestronglyMeasurable)
      (ae_of_all μm fun S ↦ ?_)
    by_cases hS : S ∈ condEvent A z
    · rw [indicator_of_mem hS, Real.norm_eq_abs, abs_of_nonneg measureReal_nonneg]
      exact (measureReal_mono (subset_univ _)).trans_eq probReal_univ
    · simp [hS]
  have hint_f1 : Integrable (fun S : Fin m → α ↦
      (a / 2) * (condEvent A z).indicator (1 : (Fin m → α) → ℝ) S) μm :=
    ((integrable_const (1 : ℝ)).indicator (measurableSet_condEvent hA z)).const_mul _
  have hint_f2 : Integrable (fun S : Fin m → α ↦ U.indicator (1 : (Fin m → α) → ℝ) S) μm :=
    (integrable_const (1 : ℝ)).indicator hU_meas
  have hpt_split : ∀ S : Fin m → α,
      (condEvent A z).indicator (fun S ↦ (P[|G]).real (A S)) S ≤
        (a / 2) * (condEvent A z).indicator (1 : (Fin m → α) → ℝ) S +
          U.indicator (1 : (Fin m → α) → ℝ) S := fun S ↦ by
    by_cases hS : S ∈ condEvent A z
    · rw [indicator_of_mem hS, indicator_of_mem hS, Pi.one_apply, mul_one]
      by_cases hU : S ∈ U
      · rw [indicator_of_mem hU, Pi.one_apply]
        have hle1 : (P[|G]).real (A S) ≤ 1 :=
          (measureReal_mono (subset_univ _)).trans_eq probReal_univ
        linarith
      · rw [indicator_of_notMem hU, add_zero]
        exact not_lt.mp hU
    · rw [indicator_of_notMem hS, indicator_of_notMem hS, mul_zero, zero_add]
      exact indicator_nonneg (fun _ _ ↦ zero_le_one) S
  have hint_split :
      ∫ S : Fin m → α, (condEvent A z).indicator (fun S ↦ (P[|G]).real (A S)) S ∂μm ≤
      (∫ S : Fin m → α, (a / 2) * (condEvent A z).indicator (1 : (Fin m → α) → ℝ) S ∂μm) +
      ∫ S : Fin m → α, U.indicator (1 : (Fin m → α) → ℝ) S ∂μm :=
    (integral_mono hint_lhs (hint_f1.add hint_f2) hpt_split).trans_eq
      (integral_add hint_f1 hint_f2)
  rw [integral_const_mul] at hint_split
  have hE_int : ∫ S : Fin m → α, (condEvent A z).indicator (1 : (Fin m → α) → ℝ) S ∂μm =
      jointInclusionProb P A z := by
    dsimp only [μm]
    rw [jointInclusionProb_def]
    simp [measurableSet_condEvent hA z]
  have hU_int : ∫ S : Fin m → α, U.indicator (1 : (Fin m → α) → ℝ) S ∂μm = μm.real U := by
    simp [hU_meas]
  rw [hE_int, hU_int] at hint_split
  have hfinal := hPG_lower.trans hint_split
  linarith

private lemma cond_measure_split {α : Type*} [MeasurableSpace α] (P : Measure α)
    [IsProbabilityMeasure P] {G : Set α} (hG : MeasurableSet G) :
    P = (P G) • P[|G] + (P Gᶜ) • P[|Gᶜ] := by
  ext s hs
  rw [add_apply, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul,
    ProbabilityTheory.cond_apply hG P s, ProbabilityTheory.cond_apply hG.compl P s]
  have h1 : P G * ((P G)⁻¹ * P (G ∩ s)) = P (s ∩ G) := by
    by_cases hPG0 : P G = 0
    · have hnull : P (s ∩ G) = 0 := measure_mono_null inter_subset_right hPG0
      simp [hPG0, hnull]
    · rw [← mul_assoc, ENNReal.mul_inv_cancel hPG0 (measure_ne_top P G), one_mul, inter_comm]
  have h2 : P Gᶜ * ((P Gᶜ)⁻¹ * P (Gᶜ ∩ s)) = P (s \ G) := by
    by_cases hPGc0 : P Gᶜ = 0
    · have hnull : P (s \ G) = 0 := by
        rw [Set.sdiff_eq]
        exact measure_mono_null inter_subset_right hPGc0
      simp [hPGc0, hnull]
    · rw [← mul_assoc, ENNReal.mul_inv_cancel hPGc0 (measure_ne_top P Gᶜ), one_mul,
        inter_comm, Set.sdiff_eq]
  rw [h1, h2, measure_inter_add_sdiff s hG]

private lemma cond_eq_self_of_compl_null {α : Type*} [MeasurableSpace α] (P : Measure α)
    [IsProbabilityMeasure P] {G : Set α} (hG : MeasurableSet G) (hPGc0 : P Gᶜ = 0) :
    P[|G] = P := by
  have huniv_diff : (Set.univ : Set α) \ G = Gᶜ := by ext x; simp
  have hPG1 : P G = 1 := by
    have h1 := measure_inter_add_sdiff (μ := P) (Set.univ : Set α) hG
    rw [univ_inter, huniv_diff, hPGc0, add_zero, measure_univ] at h1
    exact h1
  ext s hs
  rw [ProbabilityTheory.cond_apply hG P s, hPG1, inv_one, one_mul]
  have h1 := measure_inter_add_sdiff (μ := P) s hG
  have hnull : P (s \ G) = 0 := by
    rw [Set.sdiff_eq]
    exact measure_mono_null inter_subset_right hPGc0
  rw [hnull, add_zero, inter_comm] at h1
  exact h1

private lemma pi_eq_sum_cond {α : Type*} [MeasurableSpace α] (P : Measure α)
    [IsProbabilityMeasure P] {G : Set α} (hG : MeasurableSet G) (m : ℕ) :
    (Measure.pi fun _ : Fin m ↦ P) =
      ∑ I : Finset (Fin m),
        ((P G) ^ I.card * (P Gᶜ) ^ (m - I.card)) •
          (Measure.pi fun i : Fin m ↦ if i ∈ I then P[|G] else P[|Gᶜ]) := by
  refine Measure.pi_eq fun s _ ↦ ?_
  rw [FunLike.coe_sum, Finset.sum_apply]
  have hpi : ∀ I : Finset (Fin m),
      (Measure.pi fun i : Fin m ↦ if i ∈ I then P[|G] else P[|Gᶜ]) (Set.pi Set.univ s) =
        (∏ i ∈ I, (P[|G]) (s i)) * (∏ i ∈ Finset.univ \ I, (P[|Gᶜ]) (s i)) := fun I ↦ by
    let μI : Fin m → Measure α := fun i ↦ if i ∈ I then P[|G] else P[|Gᶜ]
    have : ∀ i : Fin m, SigmaFinite (μI i) := fun i ↦ by
      dsimp [μI]; split_ifs <;> infer_instance
    have hpi_eq : (Measure.pi μI) (Set.pi Set.univ s) = ∏ i : Fin m, μI i (s i) :=
      Measure.pi_pi μI s
    change (Measure.pi μI) (Set.pi Set.univ s) = _
    rw [hpi_eq]
    have hite : (∏ i : Fin m, μI i (s i)) =
        ∏ i : Fin m, if i ∈ I then (P[|G]) (s i) else (P[|Gᶜ]) (s i) :=
      Finset.prod_congr rfl fun i _ ↦ by dsimp [μI]; split_ifs <;> rfl
    rw [hite, Finset.prod_ite, Finset.filter_mem_eq_inter, Finset.univ_inter,
      Finset.filter_notMem_eq_sdiff]
  have hterm : ∀ I : Finset (Fin m),
      (((P G) ^ I.card * (P Gᶜ) ^ (m - I.card)) •
        (Measure.pi fun i : Fin m ↦ if i ∈ I then P[|G] else P[|Gᶜ])) (Set.pi Set.univ s) =
      (∏ i ∈ I, P G * (P[|G]) (s i)) * (∏ i ∈ Finset.univ \ I, P Gᶜ * (P[|Gᶜ]) (s i)) :=
    fun I ↦ by
      rw [smul_apply, smul_eq_mul, hpi I, Finset.prod_mul_distrib, Finset.prod_mul_distrib,
        Finset.prod_const, Finset.prod_const, Finset.card_sdiff_of_subset (Finset.subset_univ I),
        Finset.card_univ, Fintype.card_fin]
      ring
  simp_rw [hterm]
  have hpow : (∑ I : Finset (Fin m),
      (∏ i ∈ I, P G * (P[|G]) (s i)) * (∏ i ∈ Finset.univ \ I, P Gᶜ * (P[|Gᶜ]) (s i))) =
      ∏ i : Fin m, (P G * (P[|G]) (s i) + P Gᶜ * (P[|Gᶜ]) (s i)) := by
    rw [← Finset.powerset_univ, ← Finset.prod_add (fun i ↦ P G * (P[|G]) (s i))
      (fun i ↦ P Gᶜ * (P[|Gᶜ]) (s i)) Finset.univ]
  rw [hpow]
  refine (Finset.prod_congr rfl fun i _ ↦ ?_).symm
  nth_rewrite 1 [cond_measure_split P hG]
  rw [add_apply, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul]

private lemma nu_measure_bad_le {α : Type*} [MeasurableSpace α]
    (P : Measure α) [IsProbabilityMeasure P]
    {𝒞 : Set (Set α)} {d m : ℕ} (hd : 1 ≤ d) (hvc : HasVCDimLe 𝒞 d)
    (hmeas : ∀ R ∈ 𝒞, MeasurableSet R)
    (hsep : HasCountablePointwiseDense (indicatorClass 𝒞))
    {G : Set α} (hG : MeasurableSet G) (hPG0 : P G ≠ 0) (hPGc0 : P Gᶜ ≠ 0)
    {a : ℝ} (ha0 : 0 < a) (ha1 : a ≤ 1) (I : Finset (Fin m)) :
    (Measure.pi fun i : Fin m ↦ if i ∈ I then P[|G] else P[|Gᶜ])
        {S : Fin m → α | ∃ R ∈ 𝒞, (∀ i : Fin m, S i ∉ R) ∧ a / 2 < (P[|G]).real R} ≤
      ENNReal.ofReal (2 * (26 / a) ^ (2 * d) * Real.exp (-a * (I.card : ℝ) / 8)) := by
  have : IsProbabilityMeasure (P[|G]) := cond_isProbabilityMeasure hPG0
  have : IsProbabilityMeasure (P[|Gᶜ]) := cond_isProbabilityMeasure hPGc0
  let ν : Measure (Fin m → α) := Measure.pi fun i : Fin m ↦ if i ∈ I then P[|G] else P[|Gᶜ]
  let 𝒞G : Set (Set α) := (fun R : Set α ↦ R ∩ G) '' 𝒞
  let Ebad : Set (Fin m → α) :=
    {S : Fin m → α | ∃ R ∈ 𝒞, (∀ i : Fin m, S i ∉ R) ∧ a / 2 < (P[|G]).real R}
  let EG : Set (Fin m → α) :=
    {S : Fin m → α | ∃ R' ∈ 𝒞G, (∀ i ∈ I, S i ∉ R') ∧ a / 2 < (P[|G]).real R'}
  have hsub : Ebad ⊆ EG ∪ ⋃ j ∈ (Finset.univ \ I), {S : Fin m → α | S j ∈ G} := by
    intro S hS
    by_cases hex : ∃ j ∈ (Finset.univ \ I), S j ∈ G
    · obtain ⟨j, hj, hjG⟩ := hex
      exact Or.inr (mem_biUnion hj hjG)
    · push Not at hex
      obtain ⟨R, hR, hdisj, haR⟩ := hS
      refine Or.inl ⟨R ∩ G, ⟨R, hR, rfl⟩, fun i _ hmem ↦ hdisj i hmem.1, ?_⟩
      have hcond_eq : (P[|G]).real (R ∩ G) = (P[|G]).real R := by
        rw [measureReal_def, measureReal_def, Set.inter_comm R G,
          ProbabilityTheory.cond_inter_self hG R P]
      rwa [hcond_eq]
  have hnull_G : ∀ j ∈ (Finset.univ \ I), ν {S : Fin m → α | S j ∈ G} = 0 := fun j hj ↦ by
    rw [Finset.mem_sdiff] at hj
    have hj_notMem : j ∉ I := hj.2
    have hpre : {S : Fin m → α | S j ∈ G} = Function.eval j ⁻¹' G := rfl
    have heval : Measure.map (Function.eval j) ν = if j ∈ I then P[|G] else P[|Gᶜ] := by
      have : ∀ i : Fin m, IsProbabilityMeasure (if i ∈ I then P[|G] else P[|Gᶜ]) :=
        fun i ↦ by split_ifs <;> infer_instance
      exact (measurePreserving_eval (fun i : Fin m ↦ if i ∈ I then P[|G] else P[|Gᶜ]) j).map_eq
    rw [hpre, ← Measure.map_apply (measurable_pi_apply j) hG, heval, ite_eq_right hj_notMem,
      ProbabilityTheory.cond_apply hG.compl P G]
    simp
  have hle_EG : ν Ebad ≤ ν EG := by
    have h1 : ν Ebad ≤ ν EG + ν (⋃ j ∈ (Finset.univ \ I), {S : Fin m → α | S j ∈ G}) :=
      (measure_mono hsub).trans (measure_union_le _ _)
    have h2 : ν (⋃ j ∈ (Finset.univ \ I), {S : Fin m → α | S j ∈ G}) = 0 := by
      refine le_antisymm ?_ zero_le
      exact (measure_biUnion_finset_le _ _).trans_eq
        (Finset.sum_eq_zero fun j hj ↦ hnull_G j hj)
    rwa [h2, add_zero] at h1
  let k : ℕ := I.card
  let e : Fin k ≃ {i : Fin m // i ∈ I} := (Finset.equivFinOfCardEq (rfl : I.card = k)).symm
  let proj : (Fin m → α) → (Fin k → α) := fun S t ↦ S (e t).1
  have hproj_meas : Measurable proj := measurable_pi_iff.mpr fun t ↦ measurable_pi_apply (e t).1
  have hmap_eq : ν.map proj = Measure.pi fun _ : Fin k ↦ P[|G] := by
    refine (Measure.pi_eq fun s _ ↦ ?_).symm
    rw [Measure.map_apply hproj_meas (MeasurableSet.univ_pi ‹_›)]
    have hpre : proj ⁻¹' (Set.pi Set.univ s) =
        Set.pi Set.univ (fun i : Fin m ↦ if h : i ∈ I then s (e.symm ⟨i, h⟩) else Set.univ) := by
      ext S
      simp only [mem_preimage, mem_univ_pi, proj]
      constructor
      · intro h i
        by_cases hi : i ∈ I
        · have hmem := h (e.symm ⟨i, hi⟩)
          simp only [Equiv.apply_symm_apply] at hmem
          rw [dite_eq_left hi]
          exact hmem
        · rw [dite_eq_right hi]
          exact mem_univ _
      · intro h t
        have ht := h (e t).1
        rw [dite_eq_left (e t).2] at ht
        simpa using ht
    rw [hpre, Measure.pi_pi]
    let f : Fin m → ℝ≥0∞ := fun i ↦ if h : i ∈ I then (P[|G]) (s (e.symm ⟨i, h⟩)) else 1
    have hprod_f :
        (∏ i : Fin m, (if i ∈ I then P[|G] else P[|Gᶜ])
          (if h : i ∈ I then s (e.symm ⟨i, h⟩) else Set.univ)) =
        ∏ i : Fin m, f i := by
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      by_cases hi : i ∈ I
      · simp [f, hi]
      · simp [f, hi, measure_univ]
    have hprod_I : (∏ i : Fin m, f i) = ∏ i ∈ I, f i := by
      refine (Finset.prod_subset (Finset.subset_univ I) fun i _ hi ↦ ?_).symm
      simp [f, hi]
    have hprod_coe : (∏ i ∈ I, f i) = ∏ i : {i : Fin m // i ∈ I}, (P[|G]) (s (e.symm i)) := by
      rw [← Finset.prod_coe_sort I]
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      simp [f, i.2]
    have hprod_k : (∏ i : {i : Fin m // i ∈ I}, (P[|G]) (s (e.symm i))) =
        ∏ t : Fin k, (P[|G]) (s t) :=
      Fintype.prod_equiv e.symm (fun i ↦ (P[|G]) (s (e.symm i))) (fun t ↦ (P[|G]) (s t))
        (fun _ ↦ rfl)
    rw [hprod_f, hprod_I, hprod_coe, hprod_k]
  let T : Set (Fin k → α) :=
    {Y : Fin k → α | ∃ R' ∈ 𝒞G, (∀ t : Fin k, Y t ∉ R') ∧ a / 2 < (P[|G]).real R'}
  have hEG_pre : EG = proj ⁻¹' T := by
    ext S
    simp only [EG, T, mem_ofPred_eq, mem_preimage, proj]
    constructor
    · rintro ⟨R', hR', hdisj, haR⟩
      exact ⟨R', hR', fun t ↦ hdisj (e t).1 (e t).2, haR⟩
    · rintro ⟨R', hR', hdisj, haR⟩
      refine ⟨R', hR', fun i hi ↦ ?_, haR⟩
      have heq : (e (e.symm ⟨i, hi⟩)).1 = i := congrArg Subtype.val (e.apply_symm_apply ⟨i, hi⟩)
      exact heq ▸ hdisj (e.symm ⟨i, hi⟩)
  have hle_T : ν EG ≤ (Measure.pi fun _ : Fin k ↦ P[|G]) T := by
    rw [hEG_pre, ← hmap_eq]
    exact Measure.le_map_apply hproj_meas.aemeasurable T
  have hmeas_G : ∀ R' ∈ 𝒞G, MeasurableSet R' := by
    rintro _ ⟨R, hR, rfl⟩
    exact (hmeas R hR).inter hG
  have hvc_tail := (hvc.inter_right G).measureReal_exists_disjoint_gt_le
    (P[|G]) hd hmeas_G (hsep.inter_right G) k (ε := a / 2) (by linarith) (by linarith)
  have hconst_eq :
      2 * (13 / (a / 2)) ^ (2 * d) * Real.exp (-(a / 2) * (k : ℝ) / 4) =
      2 * (26 / a) ^ (2 * d) * Real.exp (-a * (I.card : ℝ) / 8) := by
    rw [show (13 : ℝ) / (a / 2) = 26 / a by ring,
      show -(a / 2) * (k : ℝ) / 4 = -a * (I.card : ℝ) / 8 by simp [k]; ring]
  rw [hconst_eq] at hvc_tail
  have hle_enn : (Measure.pi fun _ : Fin k ↦ P[|G]) T ≤
      ENNReal.ofReal (2 * (26 / a) ^ (2 * d) * Real.exp (-a * (I.card : ℝ) / 8)) := by
    rw [← ENNReal.ofReal_toReal (measure_ne_top _ T)]
    exact ENNReal.ofReal_le_ofReal hvc_tail
  exact (hle_EG.trans hle_T).trans hle_enn

private lemma vc_disjoint_cond_tail_le {α : Type*} [MeasurableSpace α]
    (P : Measure α) [IsProbabilityMeasure P]
    {𝒞 : Set (Set α)} {d m : ℕ} (hd : 1 ≤ d) (hvc : HasVCDimLe 𝒞 d)
    (hmeas : ∀ R ∈ 𝒞, MeasurableSet R)
    (hsep : HasCountablePointwiseDense (indicatorClass 𝒞))
    {G : Set α} (hG : MeasurableSet G) (hPG0 : P G ≠ 0)
    {a : ℝ} (ha0 : 0 < a) (ha1 : a ≤ 1) :
    (Measure.pi fun _ : Fin m ↦ P).real
        {S : Fin m → α | ∃ R ∈ 𝒞, (∀ i : Fin m, S i ∉ R) ∧ a / 2 < (P[|G]).real R} ≤
      2 * (26 / a) ^ (2 * d) * Real.exp (-a * P.real G * (m : ℝ) / 16) := by
  have : IsProbabilityMeasure (P[|G]) := cond_isProbabilityMeasure hPG0
  let Ebad : Set (Fin m → α) :=
    {S : Fin m → α | ∃ R ∈ 𝒞, (∀ i : Fin m, S i ∉ R) ∧ a / 2 < (P[|G]).real R}
  by_cases hPGc0 : P Gᶜ = 0
  · have hPG_eq : P[|G] = P := cond_eq_self_of_compl_null P hG hPGc0
    have huniv_diff : (Set.univ : Set α) \ G = Gᶜ := by ext x; simp
    have hPG1 : P.real G = 1 := by
      have h1 := measure_inter_add_sdiff (μ := P) (Set.univ : Set α) hG
      rw [univ_inter, huniv_diff, hPGc0, add_zero, measure_univ] at h1
      rw [measureReal_def, h1, ENNReal.toReal_one]
    have hvc_tail := hvc.measureReal_exists_disjoint_gt_le
      P hd hmeas hsep m (ε := a / 2) (by linarith) (by linarith)
    simp only [hPG_eq, hPG1, mul_one]
    refine hvc_tail.trans ?_
    rw [show (13 : ℝ) / (a / 2) = 26 / a by ring]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
    have hm_nn : (0 : ℝ) ≤ m := Nat.cast_nonneg m
    nlinarith
  · have hpi := pi_eq_sum_cond P hG m
    let ν : Finset (Fin m) → Measure (Fin m → α) := fun I ↦
      Measure.pi fun i : Fin m ↦ if i ∈ I then P[|G] else P[|Gᶜ]
    have hmeas_sum : (Measure.pi fun _ : Fin m ↦ P) Ebad =
        ∑ I : Finset (Fin m), ((P G) ^ I.card * (P Gᶜ) ^ (m - I.card)) * ν I Ebad := by
      rw [hpi, FunLike.coe_sum, Finset.sum_apply]
      refine Finset.sum_congr rfl fun I _ ↦ ?_
      rw [smul_apply, smul_eq_mul]
    let C : ℝ := 2 * (26 / a) ^ (2 * d)
    have hC_nn : 0 ≤ C := by positivity
    have hbound_enn : (Measure.pi fun _ : Fin m ↦ P) Ebad ≤
        ENNReal.ofReal (C * (1 - P.real G + P.real G * Real.exp (-a / 8)) ^ m) := by
      rw [hmeas_sum]
      have hterm_le : ∀ I : Finset (Fin m),
          ((P G) ^ I.card * (P Gᶜ) ^ (m - I.card)) * ν I Ebad ≤
          ENNReal.ofReal (C * ((P.real G * Real.exp (-a / 8)) ^ I.card *
            (1 - P.real G) ^ (m - I.card))) := fun I ↦ by
        have hnu := nu_measure_bad_le P hd hvc hmeas hsep hG hPG0 hPGc0 ha0 ha1 I
        have hPG_eq : P G = ENNReal.ofReal (P.real G) :=
          (ENNReal.ofReal_toReal (measure_ne_top P G)).symm
        have hPGc_eq : P Gᶜ = ENNReal.ofReal (1 - P.real G) := by
          rw [← probReal_compl_eq_one_sub hG, measureReal_def,
            ENNReal.ofReal_toReal (measure_ne_top P Gᶜ)]
        rw [hPG_eq, hPGc_eq]
        have hβ_nn : 0 ≤ P.real G := measureReal_nonneg
        have h1β_nn : 0 ≤ 1 - P.real G := sub_nonneg.mpr
          ((measureReal_mono (subset_univ G)).trans_eq probReal_univ)
        rw [← ENNReal.ofReal_pow hβ_nn, ← ENNReal.ofReal_pow h1β_nn,
          ← ENNReal.ofReal_mul (pow_nonneg hβ_nn _)]
        have hmul_enn :
            ENNReal.ofReal (P.real G ^ I.card * (1 - P.real G) ^ (m - I.card)) * ν I Ebad ≤
            ENNReal.ofReal (P.real G ^ I.card * (1 - P.real G) ^ (m - I.card)) *
              ENNReal.ofReal (2 * (26 / a) ^ (2 * d) * Real.exp (-a * (I.card : ℝ) / 8)) := by
          gcongr
        refine hmul_enn.trans_eq ?_
        rw [← ENNReal.ofReal_mul (mul_nonneg (pow_nonneg hβ_nn _) (pow_nonneg h1β_nn _))]
        congr 1
        dsimp [C]
        rw [mul_pow, ← Real.exp_nat_mul]
        ring_nf
      refine (Finset.sum_le_sum fun I _ ↦ hterm_le I).trans_eq ?_
      have hnn_term : ∀ I : Finset (Fin m),
          0 ≤ C * ((P.real G * Real.exp (-a / 8)) ^ I.card * (1 - P.real G) ^ (m - I.card)) :=
        fun I ↦ by
          have h1β_nn : 0 ≤ 1 - P.real G := sub_nonneg.mpr
            ((measureReal_mono (subset_univ G)).trans_eq probReal_univ)
          exact mul_nonneg hC_nn (mul_nonneg (pow_nonneg (mul_nonneg measureReal_nonneg
            (Real.exp_pos _).le) _) (pow_nonneg h1β_nn _))
      rw [← ENNReal.ofReal_sum_of_nonneg fun I _ ↦ hnn_term I, ← Finset.mul_sum,
        Fin.sum_pow_mul_eq_add_pow (P.real G * Real.exp (-a / 8)) (1 - P.real G)]
      congr 2
      ring
    have hbound_real : (Measure.pi fun _ : Fin m ↦ P).real Ebad ≤
        C * (1 - P.real G + P.real G * Real.exp (-a / 8)) ^ m := by
      rw [measureReal_def]
      have h1β_nn : 0 ≤ 1 - P.real G := sub_nonneg.mpr
        ((measureReal_mono (subset_univ G)).trans_eq probReal_univ)
      have hrhs_nn : 0 ≤ C * (1 - P.real G + P.real G * Real.exp (-a / 8)) ^ m :=
        mul_nonneg hC_nn (pow_nonneg (add_nonneg h1β_nn
          (mul_nonneg measureReal_nonneg (Real.exp_pos _).le)) m)
      exact (ENNReal.toReal_le_of_le_ofReal hrhs_nn hbound_enn)
    refine hbound_real.trans ?_
    have hexp1 : 1 - P.real G + P.real G * Real.exp (-a / 8) ≤ Real.exp (-a * P.real G / 16) :=
      exp_neg_sub_le ha0.le ha1 measureReal_nonneg
    have hbase_nn : 0 ≤ 1 - P.real G + P.real G * Real.exp (-a / 8) :=
      add_nonneg (sub_nonneg.mpr ((measureReal_mono (subset_univ G)).trans_eq probReal_univ))
        (mul_nonneg measureReal_nonneg (Real.exp_pos _).le)
    have hpow : (1 - P.real G + P.real G * Real.exp (-a / 8)) ^ m ≤
        Real.exp (-a * P.real G * (m : ℝ) / 16) := by
      refine (pow_le_pow_left₀ hbase_nn hexp1 m).trans_eq ?_
      rw [← Real.exp_nat_mul]
      congr 1
      ring
    exact mul_le_mul_of_nonneg_left hpow hC_nn

end ConditionalTailHelpers

/-- **Lemma `lem:conditioned` (`arXiv:2606.13614v1`)**:
Let $P$ be a probability measure on $\alpha$, let $\mathcal{C}$ be a measurable VC class of subsets
of $\alpha$ with $\mathrm{VC}(\mathcal{C}) = d \ge 1$ whose indicator class admits a countable
pointwise-dense subclass, and let $A : \alpha^m \to \mathcal{C}$ ($m \ge 1$) be a jointly
measurable deterministic selector satisfying $A(S) \cap S = \emptyset$ for all $S$. For any prefix
$z = (z_1, \dots, z_r)$ with
$p_z = \mathbb{P}_{S \sim P^{\otimes m}}(z_1, \dots, z_r \in A(S)) > 0$ and any $a \in (0, 1]$,
\[
  \mathbb{P}_{X \sim P}\bigl(\alpha_z(X) > a\bigr)
  \le \frac{160}{a m}\left(d \log\frac{e}{a} + \log\frac{e}{p_z}\right).
\] -/
theorem condInclusionProb_tail_le {α : Type*} [MeasurableSpace α]
    (P : Measure α) [IsProbabilityMeasure P]
    {𝒞 : Set (Set α)} {d m r : ℕ} (hd : 1 ≤ d) (hm : 1 ≤ m)
    (hvc : ProbabilityTheory.vcDim 𝒞 = (d : ℕ∞))
    (hmeas : ∀ R ∈ 𝒞, MeasurableSet R)
    (hsep : ProbabilityTheory.HasCountablePointwiseDense (ProbabilityTheory.indicatorClass 𝒞))
    (A : (Fin m → α) → Set α)
    (hA_mem : ∀ S, A S ∈ 𝒞)
    (hA_disj : ∀ S (i : Fin m), S i ∉ A S)
    (hA_meas : MeasurableSet {p : (Fin m → α) × α | p.2 ∈ A p.1})
    (z : Fin r → α) (hpz : 0 < jointInclusionProb P A z)
    {a : ℝ} (ha0 : 0 < a) (ha1 : a ≤ 1) :
    P.real {x : α | a < condInclusionProb P A z x} ≤
      (160 / (a * (m : ℝ))) *
        ((d : ℝ) * Real.log (Real.exp 1 / a) +
          Real.log (Real.exp 1 / jointInclusionProb P A z)) := by
  let G : Set α := {x : α | a < condInclusionProb P A z x}
  let β : ℝ := P.real G
  have hpz1 : jointInclusionProb P A z ≤ 1 := jointInclusionProb_le_one P A z
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  by_cases hβ0 : β = 0
  · have hlog1 : 0 ≤ Real.log (Real.exp 1 / a) :=
      Real.log_nonneg ((one_le_div ha0).mpr (ha1.trans (Real.one_le_exp zero_le_one)))
    have hlog2 : 0 ≤ Real.log (Real.exp 1 / jointInclusionProb P A z) :=
      Real.log_nonneg ((one_le_div hpz).mpr (hpz1.trans (Real.one_le_exp zero_le_one)))
    change β ≤ _
    rw [hβ0]
    positivity
  · have hβ_pos : 0 < β := lt_of_le_of_ne measureReal_nonneg (Ne.symm hβ0)
    have hPG0 : P G ≠ 0 := by
      have hpos : 0 < P.real G := hβ_pos
      rw [measureReal_def] at hpos
      exact (ENNReal.toReal_pos_iff.mp hpos).1.ne'
    have hlow := cond_prob_gt_half_ge P A hA_meas z hpz ha0 hβ_pos
    have hsub_bad :
        {S : Fin m → α | a / 2 < (P[|G]).real (A S)} ⊆
        {S : Fin m → α | ∃ R ∈ 𝒞, (∀ i : Fin m, S i ∉ R) ∧ a / 2 < (P[|G]).real R} :=
      fun S hS ↦ ⟨A S, hA_mem S, hA_disj S, hS⟩
    have hvc_le : HasVCDimLe 𝒞 d := vcDim_le_iff_hasVCDimLe.mp hvc.le
    have hup := vc_disjoint_cond_tail_le P (m := m) hd hvc_le hmeas hsep
      (measurableSet_lt measurable_const (measurable_condInclusionProb P hA_meas z))
      hPG0 ha0 ha1
    have hcomb : a * jointInclusionProb P A z / 2 ≤
        2 * (26 / a) ^ (2 * d) * Real.exp (-a * β * (m : ℝ) / 16) :=
      hlow.trans ((measureReal_mono hsub_bad (measure_ne_top _ _)).trans hup)
    have hexp_ge : a * jointInclusionProb P A z / 2 * Real.exp (a * β * (m : ℝ) / 16) ≤
        2 * (26 / a) ^ (2 * d) := by
      have h := mul_le_mul_of_nonneg_right hcomb (Real.exp_pos (a * β * (m : ℝ) / 16)).le
      refine h.trans_eq ?_
      rw [mul_assoc, show -a * β * (m : ℝ) / 16 = -(a * β * (m : ℝ) / 16) by ring,
        ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
    have hexp_le : Real.exp (a * β * (m : ℝ) / 16) ≤
        (4 / (a * jointInclusionProb P A z)) * (26 / a) ^ (2 * d) := by
      have hcoeff_pos : 0 < a * jointInclusionProb P A z / 2 := by positivity
      rw [← le_div_iff₀' hcoeff_pos] at hexp_ge
      refine hexp_ge.trans_eq ?_
      ring
    have hlog_le : a * β * (m : ℝ) / 16 ≤
        Real.log (4 / (a * jointInclusionProb P A z)) + 2 * (d : ℝ) * Real.log (26 / a) := by
      have h := Real.log_le_log (Real.exp_pos _) hexp_le
      rw [Real.log_exp, Real.log_mul (by positivity) (by positivity),
        Real.log_pow, Nat.cast_mul, Nat.cast_ofNat] at h
      exact h
    have hlog_bound := log_ineq_conditioned hd ha0 ha1 hpz hpz1
    have hlin : a * β * (m : ℝ) ≤
        160 * ((d : ℝ) * Real.log (Real.exp 1 / a) +
          Real.log (Real.exp 1 / jointInclusionProb P A z)) := by
      linarith
    have ham_pos : 0 < a * (m : ℝ) := mul_pos ha0 hm_pos
    rw [show a * β * (m : ℝ) = β * (a * (m : ℝ)) by ring, ← le_div_iff₀ ham_pos] at hlin
    refine hlin.trans_eq ?_
    ring

end Papers.arxiv_2606_13614
