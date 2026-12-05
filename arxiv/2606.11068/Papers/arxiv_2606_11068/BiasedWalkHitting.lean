module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ramírez-González J. H., Prates Machado
   Fabio, "The Frog Model on $\mathbb Z$ with Random Discrete Weibull Lifetimes and Biased
   Nearest-Neighbour Random Walks", arXiv:2606.11068, https://arxiv.org/abs/2606.11068. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

/-
Source paper attribution (adapted work):
Title: The Frog Model on $\mathbb{Z}$ with Random Discrete Weibull Lifetimes and Biased
Nearest-Neighbour Random Walks.
Authors: J. H. Ramírez-González and Fabio Prates Machado.
Copyright © 2026 J. H. Ramírez-González and Fabio Prates Machado (arXiv:2606.11068,
2026-06-09, https://arxiv.org/abs/2606.11068).
Source license: Creative Commons Attribution 4.0 International (CC BY 4.0),
https://creativecommons.org/licenses/by/4.0/ (legal code:
https://creativecommons.org/licenses/by/4.0/legalcode).
Disclaimer of warranties: The source material is provided "as is" without warranties (see
Section 5 of the CC BY 4.0 license).
Modifications / adaptation notice: These Lean 4 modules and accompanying documentation are an
AI-generated formalization adapted from the source preprint.
Non-endorsement: Neither the authors nor the licensors endorse this formalization.
-/

public import Papers.arxiv_2606_11068.Defs

import TauCeti.Probability.StrongLaw

/-!
# Hitting-Time Identity and Linear Drift Asymptotics for Biased Walks

This module proves the basic hitting-time representation for single-particle maximal displacements
and the almost-sure linear hitting-time asymptotics for biased nearest-neighbour random walks.

## Main declarations

- `Papers.«arxiv-2606.11068».le_dispStar_iff_hitTimeStar_le`,
  `Papers.«arxiv-2606.11068».le_dispRight_iff_hitTimePos_le`,
  `Papers.«arxiv-2606.11068».le_dispLeft_iff_hitTimeNeg_le`: equivalence between reaching
  displacement at least $n \ge 1$ during the lifetime and hitting $\pm n$, $n$, or $-n$ by the
  lifetime.
- `Papers.«arxiv-2606.11068».tailGExt_nonneg`,
  `Papers.«arxiv-2606.11068».tailGExt_le_one`: basic bounds $0 \le G(t) \le 1$ on
  `WithTop ℕ`.
- `Papers.«arxiv-2606.11068».integrable_tailGExt_hitTimeStar`,
  `Papers.«arxiv-2606.11068».integrable_tailGExt_hitTimePos`,
  `Papers.«arxiv-2606.11068».integrable_tailGExt_hitTimeNeg`: integrability of
  $G(\tau_n^*)$, $G(\tau_n^+)$, and $G(\tau_n^-)$ under `walkLaw r`.
- `Papers.«arxiv-2606.11068».probDispStar_eq_integral_tailGExt`,
  `Papers.«arxiv-2606.11068».probDispRight_eq_integral_tailGExt`,
  `Papers.«arxiv-2606.11068».probDispLeft_eq_integral_tailGExt`: basic identity
  $\mathbb{P}(D \ge n) = \mathbb{E}[G(\tau_n)]$ for two-sided and one-sided displacements.
- `Papers.«arxiv-2606.11068».ae_walkOfSteps_div_tendsto`: strong law of large numbers
  $S_m / m \to 2r - 1$ almost surely under `walkLaw r`.
- `Papers.«arxiv-2606.11068».ae_hitTimePos_tendsto_of_one_half_lt`,
  `Papers.«arxiv-2606.11068».ae_hitTimeNeg_tendsto_of_lt_one_half`,
  `Papers.«arxiv-2606.11068».ae_hitTimeStar_tendsto`: almost-sure finiteness and linear
  ratio limits $\tau_n^+ / n \to (2r - 1)^{-1}$ ($1/2 < r \le 1$),
  $\tau_n^- / n \to (1 - 2r)^{-1}$ ($0 \le r < 1/2$), and
  $\tau_n^* / n \to |2r - 1|^{-1}$ ($0 \le r \le 1$, $r \ne 1/2$).
- `Papers.«arxiv-2606.11068».tailOfExt`, `Papers.«arxiv-2606.11068».pathDispRight`,
  `Papers.«arxiv-2606.11068».pathDispLeft`, `Papers.«arxiv-2606.11068».pathDispStar`,
  `Papers.«arxiv-2606.11068».pathHitTimeStar`, `Papers.«arxiv-2606.11068».pathHitTimePos`,
  `Papers.«arxiv-2606.11068».pathHitTimeNeg`,
  `Papers.«arxiv-2606.11068».prob_pathDispStar_eq_integral_tail`,
  `Papers.«arxiv-2606.11068».prob_pathDispRight_eq_integral_tail`,
  `Papers.«arxiv-2606.11068».prob_pathDispLeft_eq_integral_tail`: general nearest-neighbour
  walk path displacements, first hitting times, and hitting-time identities
  $\mathbb{P}(D \ge n) = \mathbb{E}[G(\tau_n)]$ for independent walk and lifetime.

## Source correspondence

Corresponds to Lemma `\ref{lem:basic-identity}` and Section `\ref{sec:drift}`
(Lemma `\ref{lem:drifted-hitting-time}`) of `drift_frog.tex` (`arXiv:2606.11068`).
-/

@[expose] public section

namespace Papers.arxiv_2606_11068

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal Topology

/-! ### 1. Basic Hitting-Time Identity -/

private lemma pos_of_walkOfSteps_ne_zero {X : ℕ → ℤ} {m : ℕ}
    (hm : walkOfSteps 0 X m ≠ 0) : 1 ≤ m := by
  by_contra! hm0
  have hm_zero : m = 0 := by omega
  subst hm_zero
  exact hm (walkOfSteps_zero 0 X)

/-- Equivalence between reaching rightward displacement at least $n \ge 1$ during the lifetime and
first hitting $n$ by time `life` on a nearest-neighbour path. -/
lemma le_dispRight_iff_hitTimePos_le {X : ℕ → ℤ} (hstep : ∀ j, X j = 1 ∨ X j = -1)
    {n life : ℕ} (hn : 1 ≤ n) :
    n ≤ dispRight X life ↔ hitTimePos X n ≤ (life : WithTop ℕ) := by
  rw [le_dispRight_iff n life hn, hitTimePos_le_iff]
  constructor
  · rintro ⟨k, hk, hge⟩
    obtain ⟨m, hmk, hm⟩ := exists_walkOfSteps_eq_nat_of_ge hstep hge
    exact ⟨m, hmk.trans hk, pos_of_walkOfSteps_ne_zero (by rw [hm]; omega), hm⟩
  · rintro ⟨m, hm_le, _hm_pos, hm⟩
    exact ⟨m, hm_le, by omega⟩

/-- Equivalence between reaching leftward displacement at least $n \ge 1$ during the lifetime and
first hitting $-n$ by time `life` on a nearest-neighbour path. -/
lemma le_dispLeft_iff_hitTimeNeg_le {X : ℕ → ℤ} (hstep : ∀ j, X j = 1 ∨ X j = -1)
    {n life : ℕ} (hn : 1 ≤ n) :
    n ≤ dispLeft X life ↔ hitTimeNeg X n ≤ (life : WithTop ℕ) := by
  have hstep_neg : ∀ j, -X j = 1 ∨ -X j = -1 := fun j ↦ by
    rcases hstep j with h | h <;> [right; left] <;> omega
  rw [dispLeft_eq_dispRight_neg, hitTimeNeg_eq_hitTimePos_neg]
  exact le_dispRight_iff_hitTimePos_le hstep_neg hn

/-- Equivalence between reaching two-sided displacement at least $n \ge 1$ during the lifetime and
first hitting $\{-n, n\}$ by time `life` on a nearest-neighbour path. -/
lemma le_dispStar_iff_hitTimeStar_le {X : ℕ → ℤ} (hstep : ∀ j, X j = 1 ∨ X j = -1)
    {n life : ℕ} (hn : 1 ≤ n) :
    n ≤ dispStar X life ↔ hitTimeStar X n ≤ (life : WithTop ℕ) := by
  rw [le_dispStar_iff n life hn, hitTimeStar_le_iff]
  constructor
  · rintro ⟨k, hk, hge⟩
    rcases le_or_gt 0 (walkOfSteps 0 X k) with h0 | h0
    · obtain ⟨m, hmk, hm⟩ :=
        exists_walkOfSteps_eq_nat_of_ge hstep (show (n : ℤ) ≤ walkOfSteps 0 X k by omega)
      exact ⟨m, hmk.trans hk, pos_of_walkOfSteps_ne_zero (by rw [hm]; omega),
        by rw [hm]; exact Int.natAbs_natCast n⟩
    · obtain ⟨m, hmk, hm⟩ :=
        exists_walkOfSteps_eq_neg_nat_of_le hstep (show walkOfSteps 0 X k ≤ -(n : ℤ) by omega)
      exact ⟨m, hmk.trans hk, pos_of_walkOfSteps_ne_zero (by rw [hm]; omega), by rw [hm]; simp⟩
  · rintro ⟨m, hm_le, _hm_pos, hm⟩
    exact ⟨m, hm_le, by omega⟩

/-- Nonnegativity $0 \le G(t)$ on `WithTop ℕ` when $f_\pi \ge 0$ on $(0, 1)$. -/
lemma tailGExt_nonneg {f_π : ℝ → ℝ} (γ : ℝ) (hf_nn : ∀ u ∈ Ioo (0 : ℝ) 1, 0 ≤ f_π u)
    (t : WithTop ℕ) : 0 ≤ tailGExt f_π γ t := by
  cases t with
  | top => simp [tailGExt_top]
  | coe k =>
    change 0 ≤ tailGExt f_π γ (k : WithTop ℕ)
    rw [tailGExt_coe]
    exact tailG_nonneg γ hf_nn k

/-- Upper bound $G(t) \le 1$ on `WithTop ℕ` for a probability density $f_\pi$ on $(0, 1)$ with
$\gamma > 0$. -/
lemma tailGExt_le_one {f_π : ℝ → ℝ} {γ : ℝ} (hγ : 0 < γ)
    (hf_nn : ∀ u ∈ Ioo (0 : ℝ) 1, 0 ≤ f_π u) (hf_int : ∫ u in Ioo (0 : ℝ) 1, f_π u = 1)
    (t : WithTop ℕ) : tailGExt f_π γ t ≤ 1 := by
  cases t with
  | top => simp [tailGExt_top]
  | coe k =>
    change tailGExt f_π γ (k : WithTop ℕ) ≤ 1
    rw [tailGExt_coe, ← tailG_zero hγ hf_int]
    exact tailG_antitone hγ hf_nn hf_int (Nat.zero_le k)

private lemma integrable_tailGExt_comp {f_π : ℝ → ℝ} {γ r : ℝ} (hγ : 0 < γ)
    (hf_nn : ∀ u ∈ Ioo (0 : ℝ) 1, 0 ≤ f_π u) (hf_int : ∫ u in Ioo (0 : ℝ) 1, f_π u = 1)
    (hr0 : 0 ≤ r) (hr1 : r ≤ 1) {τ : (ℕ → ℤ) → WithTop ℕ} (hτ : Measurable τ) :
    Integrable (fun X : ℕ → ℤ ↦ tailGExt f_π γ (τ X)) (walkLaw r) := by
  have hprob_walk : IsProbabilityMeasure (walkLaw r) := isProbabilityMeasure_walkLaw hr0 hr1
  have htail_m : Measurable (tailGExt f_π γ) :=
    WithTop.measurable_of_measurable_comp_coe measurable_from_top
  have hm : Measurable (fun X : ℕ → ℤ ↦ tailGExt f_π γ (τ X)) := htail_m.comp hτ
  refine (integrable_const (1 : ℝ)).mono' hm.aestronglyMeasurable ?_
  refine Eventually.of_forall fun X ↦ ?_
  rw [Real.norm_eq_abs, abs_of_nonneg (tailGExt_nonneg γ hf_nn (τ X))]
  exact tailGExt_le_one hγ hf_nn hf_int (τ X)

/-- Integrability of `X ↦ tailGExt f_π γ (hitTimeStar X n)` under `walkLaw r`. -/
lemma integrable_tailGExt_hitTimeStar {f_π : ℝ → ℝ} {γ r : ℝ} (hγ : 0 < γ)
    (hf_nn : ∀ u ∈ Ioo (0 : ℝ) 1, 0 ≤ f_π u) (hf_int : ∫ u in Ioo (0 : ℝ) 1, f_π u = 1)
    (hr0 : 0 ≤ r) (hr1 : r ≤ 1) (n : ℕ) :
    Integrable (fun X : ℕ → ℤ ↦ tailGExt f_π γ (hitTimeStar X n)) (walkLaw r) :=
  integrable_tailGExt_comp hγ hf_nn hf_int hr0 hr1 (measurable_hitTimeStar n)

/-- Integrability of `X ↦ tailGExt f_π γ (hitTimePos X n)` under `walkLaw r`. -/
lemma integrable_tailGExt_hitTimePos {f_π : ℝ → ℝ} {γ r : ℝ} (hγ : 0 < γ)
    (hf_nn : ∀ u ∈ Ioo (0 : ℝ) 1, 0 ≤ f_π u) (hf_int : ∫ u in Ioo (0 : ℝ) 1, f_π u = 1)
    (hr0 : 0 ≤ r) (hr1 : r ≤ 1) (n : ℕ) :
    Integrable (fun X : ℕ → ℤ ↦ tailGExt f_π γ (hitTimePos X n)) (walkLaw r) :=
  integrable_tailGExt_comp hγ hf_nn hf_int hr0 hr1 (measurable_hitTimePos n)

/-- Integrability of `X ↦ tailGExt f_π γ (hitTimeNeg X n)` under `walkLaw r`. -/
lemma integrable_tailGExt_hitTimeNeg {f_π : ℝ → ℝ} {γ r : ℝ} (hγ : 0 < γ)
    (hf_nn : ∀ u ∈ Ioo (0 : ℝ) 1, 0 ≤ f_π u) (hf_int : ∫ u in Ioo (0 : ℝ) 1, f_π u = 1)
    (hr0 : 0 ≤ r) (hr1 : r ≤ 1) (n : ℕ) :
    Integrable (fun X : ℕ → ℤ ↦ tailGExt f_π γ (hitTimeNeg X n)) (walkLaw r) :=
  integrable_tailGExt_comp hγ hf_nn hf_int hr0 hr1 (measurable_hitTimeNeg n)

private lemma particleLaw_disp_toReal_eq_integral_tailGExt {f_π : ℝ → ℝ} {γ r : ℝ} (hγ : 0 < γ)
    (hf_nn : ∀ u ∈ Ioo (0 : ℝ) 1, 0 ≤ f_π u) (hf_int : ∫ u in Ioo (0 : ℝ) 1, f_π u = 1)
    (hr0 : 0 ≤ r) (hr1 : r ≤ 1) (n : ℕ) {disp : (ℕ → ℤ) → ℕ → ℕ}
    {τ : (ℕ → ℤ) → WithTop ℕ} (hτ : Measurable τ)
    (hequiv : ∀ {X : ℕ → ℤ}, (∀ j, X j = 1 ∨ X j = -1) →
      ∀ life : ℕ, n ≤ disp X life ↔ τ X ≤ (life : WithTop ℕ)) :
    (particleLaw f_π r {q : ParticleEnv | n ≤ disp q.2 (weibullLife γ q.1.1 q.1.2)}).toReal =
      ∫ X : ℕ → ℤ, tailGExt f_π γ (τ X) ∂(walkLaw r) := by
  have hlife : IsProbabilityMeasure (lifeLaw f_π) := isProbabilityMeasure_lifeLaw hf_nn hf_int
  have hwalk : IsProbabilityMeasure (walkLaw r) := isProbabilityMeasure_walkLaw hr0 hr1
  let A : Set ParticleEnv := {q : ParticleEnv | n ≤ disp q.2 (weibullLife γ q.1.1 q.1.2)}
  let B : Set ParticleEnv := {q : ParticleEnv | τ q.2 ≤ (weibullLife γ q.1.1 q.1.2 : WithTop ℕ)}
  have hstep_prod : ∀ᵐ q ∂(particleLaw f_π r), ∀ j : ℕ, q.2 j = 1 ∨ q.2 j = -1 := by
    rw [particleLaw_eq_prod]
    exact (measurePreserving_snd (μ := lifeLaw f_π) (ν := walkLaw r)).quasiMeasurePreserving.ae
      (ae_step_walkLaw hr0 hr1)
  have hAB : A =ᵐ[particleLaw f_π r] B := by
    refine Filter.eventuallyEqSet_iff.mpr ?_
    filter_upwards [hstep_prod] with q hq
    exact hequiv hq (weibullLife γ q.1.1 q.1.2)
  have hBm : MeasurableSet B := by
    have hB_eq : B = ⋃ l : ℕ, {q : ParticleEnv | weibullLife γ q.1.1 q.1.2 = l} ∩
        {q : ParticleEnv | τ q.2 ≤ (l : WithTop ℕ)} := by
      ext q
      simp only [B, Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_inter_iff]
      exact ⟨fun hle ↦ ⟨weibullLife γ q.1.1 q.1.2, rfl, hle⟩,
        fun ⟨l, hl, hle⟩ ↦ hl ▸ hle⟩
    rw [hB_eq]
    refine MeasurableSet.iUnion fun l ↦ ?_
    have hm1 : MeasurableSet {q : ParticleEnv | weibullLife γ q.1.1 q.1.2 = l} :=
      ((measurable_weibullLife γ).comp measurable_fst) (MeasurableSet.singleton l)
    have hm2 : MeasurableSet {q : ParticleEnv | τ q.2 ≤ (l : WithTop ℕ)} :=
      (hτ.comp measurable_snd) measurableSet_Iic
    exact hm1.inter hm2
  have hmeas_eq : particleLaw f_π r A =
      ∫⁻ X : ℕ → ℤ, ENNReal.ofReal (tailGExt f_π γ (τ X)) ∂(walkLaw r) := by
    rw [measure_congr hAB, particleLaw_eq_prod, Measure.prod_apply_symm hBm]
    refine lintegral_congr fun X ↦ ?_
    exact lifeLaw_weibullLife_ge_withTop hγ hf_nn hf_int (τ X)
  have hint : Integrable (fun X : ℕ → ℤ ↦ tailGExt f_π γ (τ X)) (walkLaw r) :=
    integrable_tailGExt_comp hγ hf_nn hf_int hr0 hr1 hτ
  have hnn : 0 ≤ᵐ[walkLaw r] fun X : ℕ → ℤ ↦ tailGExt f_π γ (τ X) :=
    Eventually.of_forall fun X ↦ tailGExt_nonneg γ hf_nn (τ X)
  rw [hmeas_eq, ← ofReal_integral_eq_lintegral_ofReal hint hnn,
    ENNReal.toReal_ofReal (integral_nonneg fun X ↦ tailGExt_nonneg γ hf_nn (τ X))]

/-- Basic identity for the two-sided maximal displacement:
$\mathbb{P}(D^* \ge n) = \mathbb{E}[G(\tau_n^*)]$ for $n \ge 1$. -/
lemma probDispStar_eq_integral_tailGExt {f_π : ℝ → ℝ} {γ r : ℝ} (hγ : 0 < γ)
    (hf_nn : ∀ u ∈ Ioo (0 : ℝ) 1, 0 ≤ f_π u) (hf_int : ∫ u in Ioo (0 : ℝ) 1, f_π u = 1)
    (hr0 : 0 ≤ r) (hr1 : r ≤ 1) {n : ℕ} (hn : 1 ≤ n) :
    (probDispStar f_π γ r n).toReal =
      ∫ X : ℕ → ℤ, tailGExt f_π γ (hitTimeStar X n) ∂(walkLaw r) := by
  rw [probDispStar_def]
  exact particleLaw_disp_toReal_eq_integral_tailGExt hγ hf_nn hf_int hr0 hr1 n
    (measurable_hitTimeStar n) (fun hstep life ↦ le_dispStar_iff_hitTimeStar_le hstep hn)

/-- Basic identity for the rightward maximal displacement:
$\mathbb{P}(D^\to \ge n) = \mathbb{E}[G(\tau_n^+)]$ for $n \ge 1$. -/
lemma probDispRight_eq_integral_tailGExt {f_π : ℝ → ℝ} {γ r : ℝ} (hγ : 0 < γ)
    (hf_nn : ∀ u ∈ Ioo (0 : ℝ) 1, 0 ≤ f_π u) (hf_int : ∫ u in Ioo (0 : ℝ) 1, f_π u = 1)
    (hr0 : 0 ≤ r) (hr1 : r ≤ 1) {n : ℕ} (hn : 1 ≤ n) :
    (probDispRight f_π γ r n).toReal =
      ∫ X : ℕ → ℤ, tailGExt f_π γ (hitTimePos X n) ∂(walkLaw r) := by
  rw [probDispRight_def]
  exact particleLaw_disp_toReal_eq_integral_tailGExt hγ hf_nn hf_int hr0 hr1 n
    (measurable_hitTimePos n) (fun hstep life ↦ le_dispRight_iff_hitTimePos_le hstep hn)

/-- Basic identity for the leftward maximal displacement:
$\mathbb{P}(D^\leftarrow \ge n) = \mathbb{E}[G(\tau_n^-)]$ for $n \ge 1$. -/
lemma probDispLeft_eq_integral_tailGExt {f_π : ℝ → ℝ} {γ r : ℝ} (hγ : 0 < γ)
    (hf_nn : ∀ u ∈ Ioo (0 : ℝ) 1, 0 ≤ f_π u) (hf_int : ∫ u in Ioo (0 : ℝ) 1, f_π u = 1)
    (hr0 : 0 ≤ r) (hr1 : r ≤ 1) {n : ℕ} (hn : 1 ≤ n) :
    (probDispLeft f_π γ r n).toReal =
      ∫ X : ℕ → ℤ, tailGExt f_π γ (hitTimeNeg X n) ∂(walkLaw r) := by
  rw [probDispLeft_def]
  exact particleLaw_disp_toReal_eq_integral_tailGExt hγ hf_nn hf_int hr0 hr1 n
    (measurable_hitTimeNeg n) (fun hstep life ↦ le_dispLeft_iff_hitTimeNeg_le hstep hn)

/-! ### 2. Linear Hitting-Time Asymptotics for Biased Walks -/

private lemma hitTimePos_untopD_spec {X : ℕ → ℤ} {n : ℕ} (hfin : hitTimePos X n < ⊤) :
    hitTimePos X n = (((hitTimePos X n).untopD 0 : ℕ) : WithTop ℕ) ∧
      1 ≤ (hitTimePos X n).untopD 0 ∧
      walkOfSteps 0 X ((hitTimePos X n).untopD 0) = (n : ℤ) := by
  obtain ⟨t, ht⟩ := WithTop.ne_top_iff_exists.mp hfin.ne
  rw [ENat.some_eq_natCast] at ht
  have ht_eq : (hitTimePos X n).untopD 0 = t := by
    rw [← ht, ← ENat.some_eq_natCast]
    rfl
  rw [ht_eq]
  have hle : hitTimePos X n ≤ (t : WithTop ℕ) := le_of_eq ht.symm
  obtain ⟨m, hmt, hm_pos, hm_walk⟩ := hitTimePos_le_iff.mp hle
  have htm : t ≤ m := by
    have hinf : hitTimePos X n ≤ (m : WithTop ℕ) :=
      hitTimePos_le_iff.mpr ⟨m, le_rfl, hm_pos, hm_walk⟩
    rw [← ht] at hinf
    exact Nat.cast_le.mp hinf
  have hmeq : m = t := le_antisymm hmt htm
  subst hmeq
  exact ⟨ht.symm, hm_pos, hm_walk⟩

private lemma hitTimeStar_untopD_spec {X : ℕ → ℤ} {n : ℕ} (hfin : hitTimeStar X n < ⊤) :
    hitTimeStar X n = (((hitTimeStar X n).untopD 0 : ℕ) : WithTop ℕ) ∧
      1 ≤ (hitTimeStar X n).untopD 0 ∧
      (walkOfSteps 0 X ((hitTimeStar X n).untopD 0)).natAbs = n := by
  obtain ⟨t, ht⟩ := WithTop.ne_top_iff_exists.mp hfin.ne
  rw [ENat.some_eq_natCast] at ht
  have ht_eq : (hitTimeStar X n).untopD 0 = t := by
    rw [← ht, ← ENat.some_eq_natCast]
    rfl
  rw [ht_eq]
  have hle : hitTimeStar X n ≤ (t : WithTop ℕ) := le_of_eq ht.symm
  obtain ⟨m, hmt, hm_pos, hm_walk⟩ := hitTimeStar_le_iff.mp hle
  have htm : t ≤ m := by
    have hinf : hitTimeStar X n ≤ (m : WithTop ℕ) :=
      hitTimeStar_le_iff.mpr ⟨m, le_rfl, hm_pos, hm_walk⟩
    rw [← ht] at hinf
    exact Nat.cast_le.mp hinf
  have hmeq : m = t := le_antisymm hmt htm
  subst hmeq
  exact ⟨ht.symm, hm_pos, hm_walk⟩

private lemma hitTimePos_lt_top_of_walk_tendsto {X : ℕ → ℤ}
    (hstep : ∀ j, X j = 1 ∨ X j = -1) {α : ℝ} (hα : 0 < α)
    (hlim : Tendsto (fun m : ℕ ↦ (walkOfSteps 0 X m : ℝ) / m) atTop (𝓝 α)) :
    ∀ n : ℕ, 1 ≤ n → hitTimePos X n < ⊤ := by
  intro n hn
  have hev : ∀ᶠ m : ℕ in atTop, α / 2 < (walkOfSteps 0 X m : ℝ) / m :=
    hlim.eventually (lt_mem_nhds (by linarith))
  obtain ⟨m₀, hm₀⟩ := eventually_atTop.mp hev
  obtain ⟨k₀, hk₀⟩ := exists_nat_gt ((n : ℝ) / (α / 2))
  let k : ℕ := max (max m₀ 1) k₀
  have hk_ge_m₀ : m₀ ≤ k := (le_max_left m₀ 1).trans (le_max_left _ k₀)
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr ((le_max_right m₀ 1).trans (le_max_left _ k₀))
  have hk_gt : (n : ℝ) / (α / 2) < k := lt_of_lt_of_le hk₀ (Nat.cast_le.mpr (le_max_right _ k₀))
  have hk_mul : (n : ℝ) < (α / 2) * k := by
    have hmul : (n : ℝ) < k * (α / 2) := (div_lt_iff₀ (by linarith)).mp hk_gt
    linarith
  have hk_walk : (α / 2) * k < (walkOfSteps 0 X k : ℝ) :=
    (lt_div_iff₀ hk_pos).mp (hm₀ k hk_ge_m₀)
  have hle_int : (n : ℤ) ≤ walkOfSteps 0 X k := by
    exact_mod_cast (hk_mul.trans hk_walk).le
  obtain ⟨m, _hmk, hm⟩ := exists_walkOfSteps_eq_nat_of_ge hstep hle_int
  exact (hitTimePos_le_iff.mpr ⟨m, le_rfl, pos_of_walkOfSteps_ne_zero (by rw [hm]; omega),
    hm⟩).trans_lt (WithTop.coe_lt_top m)

private lemma hitTimePos_div_eventually_lt_of_walk_tendsto {X : ℕ → ℤ}
    (hstep : ∀ j, X j = 1 ∨ X j = -1) {α : ℝ} (hα : 0 < α)
    (hlim : Tendsto (fun m : ℕ ↦ (walkOfSteps 0 X m : ℝ) / m) atTop (𝓝 α))
    (hfin : ∀ n : ℕ, 1 ≤ n → hitTimePos X n < ⊤) {b : ℝ} (hb : α⁻¹ < b) :
    ∀ᶠ n : ℕ in atTop, (((hitTimePos X n).untopD 0 : ℕ) : ℝ) / n < b := by
  let b' : ℝ := (α⁻¹ + b) / 2
  have hb'_gt : α⁻¹ < b' := by dsimp only [b']; linarith
  have hb'_lt : b' < b := by dsimp only [b']; linarith
  have hb'_pos : 0 < b' := lt_trans (inv_pos.mpr hα) hb'_gt
  have hba : 1 < b' * α := (inv_lt_iff_one_lt_mul₀ hα).mp hb'_gt
  let ε : ℝ := (b' * α - 1) / (2 * b')
  have hε_pos : 0 < ε := div_pos (by linarith) (by linarith)
  have hαε_mul : b' * (α - ε) = (b' * α + 1) / 2 := by
    dsimp only [ε]
    field_simp
    ring
  have hαε_pos : 0 < α - ε := by nlinarith
  have hb_mul : 1 < b' * (α - ε) := by linarith
  obtain ⟨m₀, hm₀⟩ :=
    eventually_atTop.mp (hlim.eventually (lt_mem_nhds (by linarith : α - ε < α)))
  obtain ⟨N₁, hN₁⟩ := exists_nat_ge (((max (m₀ : ℝ) 1 + 1) / b'))
  obtain ⟨N₂, hN₂⟩ := exists_nat_ge (((α - ε) / (b' * (α - ε) - 1)))
  refine eventually_atTop.mpr ⟨max (max N₁ N₂) 1, fun n hn ↦ ?_⟩
  have hn1 : 1 ≤ n := (le_max_right _ 1).trans hn
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn1
  have hnN₁ : (N₁ : ℝ) ≤ n :=
    Nat.cast_le.mpr ((le_max_left N₁ N₂).trans ((le_max_left _ 1).trans hn))
  have hnN₂ : (N₂ : ℝ) ≤ n :=
    Nat.cast_le.mpr ((le_max_right N₁ N₂).trans ((le_max_left _ 1).trans hn))
  let m : ℕ := Nat.floor (b' * n)
  have hm_gt : b' * n - 1 < (m : ℝ) := by
    have hfl := Nat.lt_floor_add_one (b' * n)
    linarith
  have hbn : max (m₀ : ℝ) 1 + 1 ≤ b' * n := by
    have hmul : max (m₀ : ℝ) 1 + 1 ≤ (n : ℝ) * b' := (div_le_iff₀ hb'_pos).mp (hN₁.trans hnN₁)
    linarith
  have hm_ge_m₀ : m₀ ≤ m := by
    have hm_real : (m₀ : ℝ) < (m : ℝ) := by
      have hm_le_max : (m₀ : ℝ) ≤ max (m₀ : ℝ) 1 := le_max_left _ _
      linarith
    exact Nat.le_of_lt (by exact_mod_cast hm_real)
  have hm_pos : (0 : ℝ) < m := by
    have h1 : (1 : ℝ) ≤ max (m₀ : ℝ) 1 := le_max_right _ _
    linarith
  have hn_lt_mul : (n : ℝ) < (α - ε) * m := by
    have hgap_mul : α - ε ≤ (n : ℝ) * (b' * (α - ε) - 1) :=
      (div_le_iff₀ (by linarith)).mp (hN₂.trans hnN₂)
    nlinarith
  have hm_walk : (α - ε) * m < (walkOfSteps 0 X m : ℝ) :=
    (lt_div_iff₀ hm_pos).mp (hm₀ m hm_ge_m₀)
  have hle_int : (n : ℤ) ≤ walkOfSteps 0 X m := by
    exact_mod_cast (hn_lt_mul.trans hm_walk).le
  obtain ⟨k, hkm, hk_walk⟩ := exists_walkOfSteps_eq_nat_of_ge hstep hle_int
  have hhit_le : hitTimePos X n ≤ (m : WithTop ℕ) :=
    hitTimePos_le_iff.mpr ⟨k, hkm, pos_of_walkOfSteps_ne_zero (by rw [hk_walk]; omega), hk_walk⟩
  have ht_spec := hitTimePos_untopD_spec (hfin n hn1)
  have ht_le_m : (hitTimePos X n).untopD 0 ≤ m := by
    rw [ht_spec.1] at hhit_le
    exact Nat.cast_le.mp hhit_le
  have hm_le_bn : (m : ℝ) ≤ b' * n := Nat.floor_le (mul_nonneg hb'_pos.le hn_pos.le)
  have ht_le_bn : (((hitTimePos X n).untopD 0 : ℕ) : ℝ) ≤ b' * n :=
    (Nat.cast_le.mpr ht_le_m).trans hm_le_bn
  exact ((div_le_iff₀ hn_pos).mpr ht_le_bn).trans_lt hb'_lt

private lemma hitTimeStar_div_eventually_gt_of_walk_tendsto {X : ℕ → ℤ}
    (hstep : ∀ j, X j = 1 ∨ X j = -1) {α : ℝ} (hα : 0 < α)
    (hlim : Tendsto (fun m : ℕ ↦ (walkOfSteps 0 X m : ℝ) / m) atTop (𝓝 α))
    (hfin : ∀ n : ℕ, 1 ≤ n → hitTimeStar X n < ⊤) {a : ℝ} (ha : a < α⁻¹) :
    ∀ᶠ n : ℕ in atTop, a < (((hitTimeStar X n).untopD 0 : ℕ) : ℝ) / n := by
  by_cases ha1 : a < 1
  · refine eventually_atTop.mpr ⟨1, fun n hn ↦ ?_⟩
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    have hle := le_hitTimeStar hstep n
    rw [(hitTimeStar_untopD_spec (hfin n hn)).1] at hle
    have hnt : (n : ℝ) ≤ (((hitTimeStar X n).untopD 0 : ℕ) : ℝ) :=
      Nat.cast_le.mpr (Nat.cast_le.mp hle)
    exact ha1.trans_le ((one_le_div hn_pos).mpr hnt)
  · have ha_ge1 : 1 ≤ a := not_lt.mp ha1
    have ha_pos : 0 < a := lt_of_lt_of_le zero_lt_one ha_ge1
    have hα_lt : α < a⁻¹ := (lt_inv_comm₀ ha_pos hα).mp ha
    let ε : ℝ := min (α / 2) ((a⁻¹ - α) / 2)
    have hε_pos : 0 < ε := lt_min (by linarith) (by linarith)
    have hαε_pos : 0 < α - ε := by
      have hle : ε ≤ α / 2 := min_le_left _ _
      linarith
    have hαε_lt : α + ε < a⁻¹ := by
      have hle : ε ≤ (a⁻¹ - α) / 2 := min_le_right _ _
      linarith
    have hev : ∀ᶠ m : ℕ in atTop,
        α - ε < (walkOfSteps 0 X m : ℝ) / m ∧ (walkOfSteps 0 X m : ℝ) / m < α + ε :=
      (hlim.eventually (lt_mem_nhds (by linarith : α - ε < α))).and
        (hlim.eventually (gt_mem_nhds (by linarith : α < α + ε)))
    obtain ⟨m₀, hm₀⟩ := eventually_atTop.mp hev
    refine eventually_atTop.mpr ⟨max m₀ 1, fun n hn ↦ ?_⟩
    have hn1 : 1 ≤ n := (le_max_right m₀ 1).trans hn
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn1
    have hspec := hitTimeStar_untopD_spec (hfin n hn1)
    let t : ℕ := (hitTimeStar X n).untopD 0
    have hnt : n ≤ t := by
      have hle := le_hitTimeStar hstep n
      rw [hspec.1] at hle
      exact Nat.cast_le.mp hle
    have ht_ge_m₀ : m₀ ≤ t := ((le_max_left m₀ 1).trans hn).trans hnt
    have ht_pos : (0 : ℝ) < t := Nat.cast_pos.mpr (hn1.trans hnt)
    have hbounds := hm₀ t ht_ge_m₀
    have hwalk_pos : (0 : ℝ) < (walkOfSteps 0 X t : ℝ) := by
      have hlow : (α - ε) * t < (walkOfSteps 0 X t : ℝ) := (lt_div_iff₀ ht_pos).mp hbounds.1
      exact lt_trans (mul_pos hαε_pos ht_pos) hlow
    have hwalk_eq : walkOfSteps 0 X t = (n : ℤ) := by
      have hnatAbs : (walkOfSteps 0 X t).natAbs = n := hspec.2.2
      have hwalk_gt0 : 0 < walkOfSteps 0 X t := by exact_mod_cast hwalk_pos
      omega
    have hwalk_upper : (walkOfSteps 0 X t : ℝ) < (α + ε) * t :=
      (div_lt_iff₀ ht_pos).mp hbounds.2
    have hn_lt_at : (n : ℝ) < a⁻¹ * t := by
      have h1 : (n : ℝ) < (α + ε) * t := by
        simpa [hwalk_eq] using hwalk_upper
      exact h1.trans (mul_lt_mul_of_pos_right hαε_lt ht_pos)
    have hna : a * n < t := by
      calc
        a * n < a * (a⁻¹ * t) := mul_lt_mul_of_pos_left hn_lt_at ha_pos
        _ = t := by field_simp
    exact (lt_div_iff₀ hn_pos).mpr hna

private lemma hitTime_tendsto_of_walk_tendsto {X : ℕ → ℤ} (hstep : ∀ j, X j = 1 ∨ X j = -1)
    {α : ℝ} (hα : 0 < α)
    (hlim : Tendsto (fun m : ℕ ↦ (walkOfSteps 0 X m : ℝ) / m) atTop (𝓝 α)) :
    ((∀ n, 1 ≤ n → hitTimePos X n < ⊤) ∧
      Tendsto (fun n : ℕ ↦ (((hitTimePos X n).untopD 0 : ℕ) : ℝ) / n) atTop (𝓝 α⁻¹)) ∧
    ((∀ n, 1 ≤ n → hitTimeStar X n < ⊤) ∧
      Tendsto (fun n : ℕ ↦ (((hitTimeStar X n).untopD 0 : ℕ) : ℝ) / n) atTop (𝓝 α⁻¹)) := by
  have hfinPos : ∀ n, 1 ≤ n → hitTimePos X n < ⊤ :=
    hitTimePos_lt_top_of_walk_tendsto hstep hα hlim
  have hfinStar : ∀ n, 1 ≤ n → hitTimeStar X n < ⊤ := fun n hn ↦
    (hitTimeStar_le_hitTimePos X n).trans_lt (hfinPos n hn)
  have hle_untopD : ∀ n, 1 ≤ n →
      (((hitTimeStar X n).untopD 0 : ℕ) : ℝ) / n ≤
        (((hitTimePos X n).untopD 0 : ℕ) : ℝ) / n := by
    intro n hn
    have hle := hitTimeStar_le_hitTimePos X n
    rw [(hitTimeStar_untopD_spec (hfinStar n hn)).1,
      (hitTimePos_untopD_spec (hfinPos n hn)).1] at hle
    exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (Nat.cast_le.mp hle))
      (Nat.cast_nonneg n)
  have hPos_upper : ∀ b : ℝ, α⁻¹ < b →
      ∀ᶠ n : ℕ in atTop, (((hitTimePos X n).untopD 0 : ℕ) : ℝ) / n < b := fun b hb ↦
    hitTimePos_div_eventually_lt_of_walk_tendsto hstep hα hlim hfinPos hb
  have hStar_lower : ∀ a : ℝ, a < α⁻¹ →
      ∀ᶠ n : ℕ in atTop, a < (((hitTimeStar X n).untopD 0 : ℕ) : ℝ) / n := fun a ha ↦
    hitTimeStar_div_eventually_gt_of_walk_tendsto hstep hα hlim hfinStar ha
  have hPos_lower : ∀ a : ℝ, a < α⁻¹ →
      ∀ᶠ n : ℕ in atTop, a < (((hitTimePos X n).untopD 0 : ℕ) : ℝ) / n := by
    intro a ha
    filter_upwards [hStar_lower a ha, eventually_ge_atTop 1] with n hn_low hn1
    exact lt_of_lt_of_le hn_low (hle_untopD n hn1)
  have hStar_upper : ∀ b : ℝ, α⁻¹ < b →
      ∀ᶠ n : ℕ in atTop, (((hitTimeStar X n).untopD 0 : ℕ) : ℝ) / n < b := by
    intro b hb
    filter_upwards [hPos_upper b hb, eventually_ge_atTop 1] with n hn_up hn1
    exact lt_of_le_of_lt (hle_untopD n hn1) hn_up
  exact ⟨⟨hfinPos, tendsto_order.2 ⟨hPos_lower, hPos_upper⟩⟩,
    ⟨hfinStar, tendsto_order.2 ⟨hStar_lower, hStar_upper⟩⟩⟩

/-- Strong law of large numbers for the nearest-neighbour walk under `walkLaw r`:
almost surely, $S_m / m \to 2r - 1$. -/
lemma ae_walkOfSteps_div_tendsto {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1) :
    ∀ᵐ X ∂(walkLaw r),
      Tendsto (fun m : ℕ ↦ (walkOfSteps 0 X m : ℝ) / m) atTop (𝓝 (2 * r - 1)) := by
  have hprob : IsProbabilityMeasure (stepLaw r) := isProbabilityMeasure_stepLaw hr0 hr1
  have hslln := TauCeti.Probability.strong_law_ae_infinitePi (stepLaw r) (integrable_id_stepLaw r)
  rw [← walkLaw_def r, integral_stepLaw hr0 hr1] at hslln
  filter_upwards [hslln] with X hX
  refine hX.congr fun m ↦ ?_
  rw [smul_eq_mul, div_eq_inv_mul, walkOfSteps_def, zero_add, Int.cast_sum]

/-- Almost-sure finiteness and linear ratio limit $\tau_n^+ / n \to (2r - 1)^{-1}$ for
$1/2 < r \le 1$. -/
lemma ae_hitTimePos_tendsto_of_one_half_lt {r : ℝ} (hr_gt : 1 / 2 < r) (hr1 : r ≤ 1) :
    ∀ᵐ X ∂(walkLaw r), (∀ n, 1 ≤ n → hitTimePos X n < ⊤) ∧
      Tendsto (fun n : ℕ ↦ (((hitTimePos X n).untopD 0 : ℕ) : ℝ) / n) atTop
        (𝓝 (2 * r - 1)⁻¹) := by
  have hr0 : 0 ≤ r := by linarith
  have hα : 0 < 2 * r - 1 := by linarith
  filter_upwards [ae_step_walkLaw hr0 hr1, ae_walkOfSteps_div_tendsto hr0 hr1] with X hstep hlim
  exact (hitTime_tendsto_of_walk_tendsto hstep hα hlim).1

private lemma ae_hitTimeStar_tendsto_of_one_half_lt {r : ℝ} (hr_gt : 1 / 2 < r) (hr1 : r ≤ 1) :
    ∀ᵐ X ∂(walkLaw r), (∀ n, 1 ≤ n → hitTimeStar X n < ⊤) ∧
      Tendsto (fun n : ℕ ↦ (((hitTimeStar X n).untopD 0 : ℕ) : ℝ) / n) atTop
        (𝓝 (2 * r - 1)⁻¹) := by
  have hr0 : 0 ≤ r := by linarith
  have hα : 0 < 2 * r - 1 := by linarith
  filter_upwards [ae_step_walkLaw hr0 hr1, ae_walkOfSteps_div_tendsto hr0 hr1] with X hstep hlim
  exact (hitTime_tendsto_of_walk_tendsto hstep hα hlim).2

/-- Almost-sure finiteness and linear ratio limit $\tau_n^- / n \to (1 - 2r)^{-1}$ for
$0 \le r < 1/2$. -/
lemma ae_hitTimeNeg_tendsto_of_lt_one_half {r : ℝ} (hr0 : 0 ≤ r) (hr_lt : r < 1 / 2) :
    ∀ᵐ X ∂(walkLaw r), (∀ n, 1 ≤ n → hitTimeNeg X n < ⊤) ∧
      Tendsto (fun n : ℕ ↦ (((hitTimeNeg X n).untopD 0 : ℕ) : ℝ) / n) atTop
        (𝓝 (1 - 2 * r)⁻¹) := by
  have hmp : MeasurePreserving (fun X (j : ℕ) ↦ -X j) (walkLaw r) (walkLaw (1 - r)) :=
    measurePreserving_neg_walkLaw hr0 (by linarith)
  have hpos := ae_hitTimePos_tendsto_of_one_half_lt (r := 1 - r) (by linarith) (by linarith)
  filter_upwards [hmp.quasiMeasurePreserving.ae hpos] with X hX
  simp_rw [← hitTimeNeg_eq_hitTimePos_neg] at hX
  have halg : 2 * (1 - r) - 1 = 1 - 2 * r := by ring
  rwa [halg] at hX

/-- Almost-sure finiteness and linear ratio limit $\tau_n^* / n \to |2r - 1|^{-1}$ for
$0 \le r \le 1$ with $r \ne 1/2$. -/
lemma ae_hitTimeStar_tendsto {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1) (hr_ne : r ≠ 1 / 2) :
    ∀ᵐ X ∂(walkLaw r), (∀ n, 1 ≤ n → hitTimeStar X n < ⊤) ∧
      Tendsto (fun n : ℕ ↦ (((hitTimeStar X n).untopD 0 : ℕ) : ℝ) / n) atTop
        (𝓝 |2 * r - 1|⁻¹) := by
  rcases lt_or_gt_of_ne hr_ne with hr_lt | hr_gt
  · have hmp : MeasurePreserving (fun X (j : ℕ) ↦ -X j) (walkLaw r) (walkLaw (1 - r)) :=
      measurePreserving_neg_walkLaw hr0 hr1
    have hstar := ae_hitTimeStar_tendsto_of_one_half_lt (r := 1 - r) (by linarith) (by linarith)
    filter_upwards [hmp.quasiMeasurePreserving.ae hstar] with X hX
    simp_rw [hitTimeStar_neg] at hX
    have habs : |2 * r - 1| = 2 * (1 - r) - 1 := by
      rw [abs_of_neg (by linarith)]
      ring
    rwa [← habs] at hX
  · have habs : |2 * r - 1| = 2 * r - 1 := abs_of_pos (by linarith)
    rw [habs]
    exact ae_hitTimeStar_tendsto_of_one_half_lt hr_gt hr1

/-! ### 3. General Basic Hitting-Time Identity for Nearest-Neighbour Walks -/

/-- Extended-index tail function on `WithTop ℕ` with the convention $G(\infty) := 0$. -/
def tailOfExt (G : ℕ → ℝ) : WithTop ℕ → ℝ
  | (k : ℕ) => G k
  | ⊤ => 0

/-- Evaluation of `tailOfExt` on finite indices. -/
@[simp]
lemma tailOfExt_coe (G : ℕ → ℝ) (k : ℕ) : tailOfExt G (k : WithTop ℕ) = G k := rfl

/-- Evaluation of `tailOfExt` at $\infty$. -/
@[simp]
lemma tailOfExt_top (G : ℕ → ℝ) : tailOfExt G ⊤ = 0 := rfl

/-- `tailOfExt` applied to `tailG` agrees with `tailGExt`. -/
lemma tailOfExt_tailG (f_π : ℝ → ℝ) (γ : ℝ) : tailOfExt (tailG f_π γ) = tailGExt f_π γ := by
  ext t
  cases t <;> rfl

/-- Rightward maximal displacement $D^\to := \max_{0 \le k \le \mathrm{life}} S_k$ of a trajectory
$S : \mathbb{N} \to \mathbb{Z}$. -/
def pathDispRight (S : ℕ → ℤ) (life : ℕ) : ℕ :=
  Finset.sup (Finset.range (life + 1)) fun k ↦ (S k).toNat

/-- Definitional unfolding of `pathDispRight`. -/
lemma pathDispRight_def (S : ℕ → ℤ) (life : ℕ) :
    pathDispRight S life = Finset.sup (Finset.range (life + 1)) fun k ↦ (S k).toNat := rfl

/-- Leftward maximal displacement $D^\leftarrow := \max_{0 \le k \le \mathrm{life}} (-S_k)$ of a
trajectory $S : \mathbb{N} \to \mathbb{Z}$. -/
def pathDispLeft (S : ℕ → ℤ) (life : ℕ) : ℕ :=
  Finset.sup (Finset.range (life + 1)) fun k ↦ (-S k).toNat

/-- Definitional unfolding of `pathDispLeft`. -/
lemma pathDispLeft_def (S : ℕ → ℤ) (life : ℕ) :
    pathDispLeft S life = Finset.sup (Finset.range (life + 1)) fun k ↦ (-S k).toNat := rfl

/-- Two-sided maximal displacement $D^* := \max_{0 \le k \le \mathrm{life}} |S_k|$ of a
trajectory $S : \mathbb{N} \to \mathbb{Z}$. -/
def pathDispStar (S : ℕ → ℤ) (life : ℕ) : ℕ :=
  max (pathDispRight S life) (pathDispLeft S life)

/-- Definitional unfolding of `pathDispStar`. -/
lemma pathDispStar_def (S : ℕ → ℤ) (life : ℕ) :
    pathDispStar S life = max (pathDispRight S life) (pathDispLeft S life) := rfl

/-- `pathDispStar S life` equals
`Finset.sup (Finset.range (life + 1)) fun k ↦ (S k).natAbs`. -/
lemma pathDispStar_eq_sup_natAbs (S : ℕ → ℤ) (life : ℕ) :
    pathDispStar S life = Finset.sup (Finset.range (life + 1)) fun k ↦ (S k).natAbs := by
  apply le_antisymm
  · refine max_le ?_ ?_ <;> refine Finset.sup_le fun k hk ↦ ?_
    · exact (by omega : (S k).toNat ≤ (S k).natAbs).trans
        (Finset.le_sup (f := fun j ↦ (S j).natAbs) hk)
    · exact (by omega : (-S k).toNat ≤ (S k).natAbs).trans
        (Finset.le_sup (f := fun j ↦ (S j).natAbs) hk)
  · refine Finset.sup_le fun k hk ↦ ?_
    have hr : (S k).toNat ≤ pathDispRight S life :=
      Finset.le_sup (f := fun j ↦ (S j).toNat) hk
    have hl : (-S k).toNat ≤ pathDispLeft S life :=
      Finset.le_sup (f := fun j ↦ (-S j).toNat) hk
    rw [pathDispStar_def, le_max_iff]
    rcases le_or_gt 0 (S k) with h0 | h0
    · left; omega
    · right; omega

/-- First hitting time $\tau_n := \inf\{m \ge 1 : |S_m| = n\}$ in `WithTop ℕ`. -/
noncomputable def pathHitTimeStar (S : ℕ → ℤ) (n : ℕ) : WithTop ℕ :=
  ⨅ (m : {m : ℕ // 1 ≤ m ∧ (S m).natAbs = n}), (m.1 : WithTop ℕ)

/-- Definitional unfolding of `pathHitTimeStar`. -/
lemma pathHitTimeStar_def (S : ℕ → ℤ) (n : ℕ) :
    pathHitTimeStar S n = ⨅ (m : {m : ℕ // 1 ≤ m ∧ (S m).natAbs = n}), (m.1 : WithTop ℕ) :=
  rfl

/-- First hitting time $\tau_n^+ := \inf\{m \ge 1 : S_m = n\}$ in `WithTop ℕ`. -/
noncomputable def pathHitTimePos (S : ℕ → ℤ) (n : ℕ) : WithTop ℕ :=
  ⨅ (m : {m : ℕ // 1 ≤ m ∧ S m = (n : ℤ)}), (m.1 : WithTop ℕ)

/-- Definitional unfolding of `pathHitTimePos`. -/
lemma pathHitTimePos_def (S : ℕ → ℤ) (n : ℕ) :
    pathHitTimePos S n = ⨅ (m : {m : ℕ // 1 ≤ m ∧ S m = (n : ℤ)}), (m.1 : WithTop ℕ) := rfl

/-- First hitting time $\tau_n^- := \inf\{m \ge 1 : S_m = -n\}$ in `WithTop ℕ`. -/
noncomputable def pathHitTimeNeg (S : ℕ → ℤ) (n : ℕ) : WithTop ℕ :=
  ⨅ (m : {m : ℕ // 1 ≤ m ∧ S m = -(n : ℤ)}), (m.1 : WithTop ℕ)

/-- Definitional unfolding of `pathHitTimeNeg`. -/
lemma pathHitTimeNeg_def (S : ℕ → ℤ) (n : ℕ) :
    pathHitTimeNeg S n = ⨅ (m : {m : ℕ // 1 ≤ m ∧ S m = -(n : ℤ)}), (m.1 : WithTop ℕ) := rfl

private lemma walkOfSteps_diff_eq {S : ℕ → ℤ} (h0 : S 0 = 0) :
    ∀ m : ℕ, walkOfSteps 0 (fun j ↦ S (j + 1) - S j) m = S m
  | 0 => by rw [walkOfSteps_zero, h0]
  | m + 1 => by
    rw [walkOfSteps_succ, walkOfSteps_diff_eq h0 m]
    ring

private lemma pathDispRight_eq_dispRight {S : ℕ → ℤ} (h0 : S 0 = 0) (life : ℕ) :
    pathDispRight S life = dispRight (fun j ↦ S (j + 1) - S j) life := by
  simp only [pathDispRight_def, dispRight_def]
  exact Finset.sup_congr rfl fun k _ ↦ by rw [walkOfSteps_diff_eq h0 k]

private lemma pathDispLeft_eq_dispLeft {S : ℕ → ℤ} (h0 : S 0 = 0) (life : ℕ) :
    pathDispLeft S life = dispLeft (fun j ↦ S (j + 1) - S j) life := by
  simp only [pathDispLeft_def, dispLeft_def]
  exact Finset.sup_congr rfl fun k _ ↦ by rw [walkOfSteps_diff_eq h0 k]

private lemma pathDispStar_eq_dispStar {S : ℕ → ℤ} (h0 : S 0 = 0) (life : ℕ) :
    pathDispStar S life = dispStar (fun j ↦ S (j + 1) - S j) life := by
  rw [pathDispStar_def, dispStar_def, pathDispRight_eq_dispRight h0 life,
    pathDispLeft_eq_dispLeft h0 life]

private lemma pathHitTimePos_eq_hitTimePos {S : ℕ → ℤ} (h0 : S 0 = 0) (n : ℕ) :
    pathHitTimePos S n = hitTimePos (fun j ↦ S (j + 1) - S j) n := by
  rw [pathHitTimePos_def, hitTimePos_def]
  refine le_antisymm ?_ ?_ <;> refine le_iInf fun m ↦ iInf_le_of_le ⟨m.1, m.2.1, ?_⟩ le_rfl
  · simpa [walkOfSteps_diff_eq h0 m.1] using m.2.2
  · simpa [walkOfSteps_diff_eq h0 m.1] using m.2.2

private lemma pathHitTimeNeg_eq_hitTimeNeg {S : ℕ → ℤ} (h0 : S 0 = 0) (n : ℕ) :
    pathHitTimeNeg S n = hitTimeNeg (fun j ↦ S (j + 1) - S j) n := by
  rw [pathHitTimeNeg_def, hitTimeNeg_def]
  refine le_antisymm ?_ ?_ <;> refine le_iInf fun m ↦ iInf_le_of_le ⟨m.1, m.2.1, ?_⟩ le_rfl
  · simpa [walkOfSteps_diff_eq h0 m.1] using m.2.2
  · simpa [walkOfSteps_diff_eq h0 m.1] using m.2.2

private lemma pathHitTimeStar_eq_hitTimeStar {S : ℕ → ℤ} (h0 : S 0 = 0) (n : ℕ) :
    pathHitTimeStar S n = hitTimeStar (fun j ↦ S (j + 1) - S j) n := by
  rw [pathHitTimeStar_def, hitTimeStar_def]
  refine le_antisymm ?_ ?_ <;> refine le_iInf fun m ↦ iInf_le_of_le ⟨m.1, m.2.1, ?_⟩ le_rfl
  · simpa [walkOfSteps_diff_eq h0 m.1] using m.2.2
  · simpa [walkOfSteps_diff_eq h0 m.1] using m.2.2

private lemma measurable_pathDispRight (l : ℕ) :
    Measurable (fun S : ℕ → ℤ ↦ pathDispRight S l) := by
  refine measurable_to_countable' fun m ↦ ?_
  have hge : ∀ n : ℕ, MeasurableSet {S : ℕ → ℤ | n ≤ pathDispRight S l} := by
    intro n
    cases n with
    | zero => simp [MeasurableSet.univ]
    | succ n =>
      have hiff : ∀ S : ℕ → ℤ,
          n + 1 ≤ pathDispRight S l ↔ ∃ k ≤ l, ((n + 1 : ℕ) : ℤ) ≤ S k := by
        intro S
        constructor
        · intro h
          by_contra! hlt
          have hsup : pathDispRight S l ≤ n := Finset.sup_le fun k hk ↦ by
            have := hlt k (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))
            omega
          omega
        · rintro ⟨k, hk, hge⟩
          refine le_trans (by omega : n + 1 ≤ (S k).toNat) ?_
          exact Finset.le_sup (f := fun j ↦ (S j).toNat)
            (Finset.mem_range.mpr (Nat.lt_succ_of_le hk))
      simp_rw [hiff]
      have heq : {S : ℕ → ℤ | ∃ k ≤ l, ((n + 1 : ℕ) : ℤ) ≤ S k} =
          ⋃ k ∈ Finset.range (l + 1), {S : ℕ → ℤ | ((n + 1 : ℕ) : ℤ) ≤ S k} := by
        ext S; simp
      rw [heq]
      exact Finset.measurableSet_biUnion _ fun k _ ↦ (measurable_pi_apply k) measurableSet_Ici
  have heq : (fun S : ℕ → ℤ ↦ pathDispRight S l) ⁻¹' {m} =
      {S : ℕ → ℤ | m ≤ pathDispRight S l} \ {S : ℕ → ℤ | m + 1 ≤ pathDispRight S l} := by
    ext S; simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_sdiff,
      Set.mem_ofPred_eq]; omega
  rw [heq]
  exact (hge m).diff (hge (m + 1))

private lemma measurable_pathDispLeft (l : ℕ) :
    Measurable (fun S : ℕ → ℤ ↦ pathDispLeft S l) := by
  have heq : (fun S : ℕ → ℤ ↦ pathDispLeft S l) = fun S ↦ pathDispRight (fun k ↦ -S k) l := by
    ext S; simp [pathDispLeft_def, pathDispRight_def]
  rw [heq]
  exact (measurable_pathDispRight l).comp (Measurable.of_eval fun k ↦ (measurable_pi_apply k).neg)

private lemma measurable_pathDispStar (l : ℕ) :
    Measurable (fun S : ℕ → ℤ ↦ pathDispStar S l) := by
  simp_rw [pathDispStar_def]
  exact (measurable_pathDispRight l).max (measurable_pathDispLeft l)

private lemma pathHitTime_le_iff_aux (P : ℕ → Prop) {k : ℕ} :
    (⨅ m : {m : ℕ // P m}, (m.1 : WithTop ℕ)) ≤ (k : WithTop ℕ) ↔ ∃ m ≤ k, P m := by
  classical
  constructor
  · intro h
    by_contra! hno
    have hlt : (k : WithTop ℕ) < ⨅ m : {m : ℕ // P m}, (m.1 : WithTop ℕ) := by
      refine lt_of_lt_of_le (WithTop.coe_lt_coe.mpr (Nat.lt_succ_self k)) (le_iInf fun m ↦ ?_)
      have hm : ¬ m.1 ≤ k := fun hmle ↦ hno m.1 hmle m.2
      exact WithTop.coe_le_coe.mpr (Nat.succ_le_of_lt (lt_of_not_ge hm))
    exact hlt.not_ge h
  · rintro ⟨m, hmk, hm⟩
    exact iInf_le_of_le ⟨m, hm⟩ (WithTop.coe_le_coe.mpr hmk)

private lemma measurable_pathHitTimeStar (n : ℕ) :
    Measurable (fun S : ℕ → ℤ ↦ pathHitTimeStar S n) := by
  refine measurable_withTopNat fun r ↦ ?_
  have hset : {S : ℕ → ℤ | pathHitTimeStar S n ≤ (r : WithTop ℕ)} =
      ⋃ m ∈ Finset.Icc 1 r, {S : ℕ → ℤ | (S m).natAbs = n} := by
    ext S
    simp only [pathHitTimeStar_def, pathHitTime_le_iff_aux (fun m ↦ 1 ≤ m ∧ (S m).natAbs = n),
      Set.mem_ofPred_eq, Set.mem_iUnion, Finset.mem_Icc]
    exact ⟨fun ⟨m, hm1, hm2, hm3⟩ ↦ ⟨m, ⟨hm2, hm1⟩, hm3⟩,
      fun ⟨m, ⟨hm2, hm1⟩, hm3⟩ ↦ ⟨m, hm1, hm2, hm3⟩⟩
  rw [hset]
  exact Finset.measurableSet_biUnion _ fun m _ ↦
    ((measurable_from_top : Measurable Int.natAbs).comp (measurable_pi_apply m))
      (MeasurableSet.singleton n)

private lemma measurable_pathHitTimePos (n : ℕ) :
    Measurable (fun S : ℕ → ℤ ↦ pathHitTimePos S n) := by
  refine measurable_withTopNat fun r ↦ ?_
  have hset : {S : ℕ → ℤ | pathHitTimePos S n ≤ (r : WithTop ℕ)} =
      ⋃ m ∈ Finset.Icc 1 r, {S : ℕ → ℤ | S m = (n : ℤ)} := by
    ext S
    simp only [pathHitTimePos_def, pathHitTime_le_iff_aux (fun m ↦ 1 ≤ m ∧ S m = (n : ℤ)),
      Set.mem_ofPred_eq, Set.mem_iUnion, Finset.mem_Icc]
    exact ⟨fun ⟨m, hm1, hm2, hm3⟩ ↦ ⟨m, ⟨hm2, hm1⟩, hm3⟩,
      fun ⟨m, ⟨hm2, hm1⟩, hm3⟩ ↦ ⟨m, hm1, hm2, hm3⟩⟩
  rw [hset]
  exact Finset.measurableSet_biUnion _ fun m _ ↦
    (measurable_pi_apply (X := fun _ ↦ ℤ) m) (MeasurableSet.singleton (n : ℤ))

private lemma measurable_pathHitTimeNeg (n : ℕ) :
    Measurable (fun S : ℕ → ℤ ↦ pathHitTimeNeg S n) := by
  refine measurable_withTopNat fun r ↦ ?_
  have hset : {S : ℕ → ℤ | pathHitTimeNeg S n ≤ (r : WithTop ℕ)} =
      ⋃ m ∈ Finset.Icc 1 r, {S : ℕ → ℤ | S m = -(n : ℤ)} := by
    ext S
    simp only [pathHitTimeNeg_def, pathHitTime_le_iff_aux (fun m ↦ 1 ≤ m ∧ S m = -(n : ℤ)),
      Set.mem_ofPred_eq, Set.mem_iUnion, Finset.mem_Icc]
    exact ⟨fun ⟨m, hm1, hm2, hm3⟩ ↦ ⟨m, ⟨hm2, hm1⟩, hm3⟩,
      fun ⟨m, ⟨hm2, hm1⟩, hm3⟩ ↦ ⟨m, hm1, hm2, hm3⟩⟩
  rw [hset]
  exact Finset.measurableSet_biUnion _ fun m _ ↦
    (measurable_pi_apply (X := fun _ ↦ ℤ) m) (MeasurableSet.singleton (-(n : ℤ)))

private lemma indep_pathDisp_toReal_eq_integral_tail
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {S : Ω → ℕ → ℤ} {Ξ : Ω → ℕ}
    (hS_meas : ∀ m, Measurable (fun ω ↦ S ω m)) (hΞ_meas : Measurable Ξ)
    (hIndep : IndepFun Ξ S P)
    (hS_nn : ∀ᵐ ω ∂P, S ω 0 = 0 ∧ ∀ m, S ω (m + 1) - S ω m = 1 ∨ S ω (m + 1) - S ω m = -1)
    (n : ℕ) {disp : (ℕ → ℤ) → ℕ → ℕ} {τ : (ℕ → ℤ) → WithTop ℕ}
    (hdisp : ∀ l, Measurable (fun s ↦ disp s l)) (hτ : Measurable τ)
    (hequiv : ∀ {s : ℕ → ℤ},
      (s 0 = 0 ∧ ∀ m, s (m + 1) - s m = 1 ∨ s (m + 1) - s m = -1) →
      ∀ life : ℕ, n ≤ disp s life ↔ τ s ≤ (life : WithTop ℕ)) :
    P.real {ω | n ≤ disp (S ω) (Ξ ω)} =
      ∫ ω, tailOfExt (fun k ↦ P.real {ω' | k ≤ Ξ ω'}) (τ (S ω)) ∂P := by
  have hS : Measurable S := measurable_pi_iff.mpr hS_meas
  let μ_Ξ : Measure ℕ := P.map Ξ
  let μ_S : Measure (ℕ → ℤ) := P.map S
  have hμ_Ξ : IsProbabilityMeasure μ_Ξ :=
    (Measure.isProbabilityMeasure_map_iff hΞ_meas.aemeasurable).mpr inferInstance
  have hμ_S : IsProbabilityMeasure μ_S :=
    (Measure.isProbabilityMeasure_map_iff hS.aemeasurable).mpr inferInstance
  have hprod : P.map (fun ω ↦ (Ξ ω, S ω)) = μ_Ξ.prod μ_S :=
    (indepFun_iff_map_prod_eq_prod_map_map hΞ_meas.aemeasurable hS.aemeasurable).mp hIndep
  let A : Set (ℕ × (ℕ → ℤ)) := {p | n ≤ disp p.2 p.1}
  let B : Set (ℕ × (ℕ → ℤ)) := {p | τ p.2 ≤ (p.1 : WithTop ℕ)}
  have hAm : MeasurableSet A := by
    have hA_eq : A = ⋃ l : ℕ, {p : ℕ × (ℕ → ℤ) | p.1 = l} ∩ {p : ℕ × (ℕ → ℤ) | n ≤ disp p.2 l} := by
      ext p; simp only [A, Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_inter_iff]
      exact ⟨fun h ↦ ⟨p.1, rfl, h⟩, fun ⟨l, hl, h⟩ ↦ hl ▸ h⟩
    rw [hA_eq]
    exact MeasurableSet.iUnion fun l ↦ (measurable_fst (MeasurableSet.singleton l)).inter
      (((hdisp l).comp measurable_snd) measurableSet_Ici)
  have hBm : MeasurableSet B := by
    have hB_eq : B = ⋃ l : ℕ, {p : ℕ × (ℕ → ℤ) | p.1 = l} ∩
        {p : ℕ × (ℕ → ℤ) | τ p.2 ≤ (l : WithTop ℕ)} := by
      ext p; simp only [B, Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_inter_iff]
      exact ⟨fun h ↦ ⟨p.1, rfl, h⟩, fun ⟨l, hl, h⟩ ↦ hl ▸ h⟩
    rw [hB_eq]
    exact MeasurableSet.iUnion fun l ↦ (measurable_fst (MeasurableSet.singleton l)).inter
      ((hτ.comp measurable_snd) measurableSet_Iic)
  have hS_ae : ∀ᵐ s ∂μ_S, s 0 = 0 ∧ ∀ m, s (m + 1) - s m = 1 ∨ s (m + 1) - s m = -1 := by
    rw [ae_map_iff hS.aemeasurable]
    · exact hS_nn
    · have hset : {s : ℕ → ℤ | s 0 = 0 ∧ ∀ m, s (m + 1) - s m = 1 ∨ s (m + 1) - s m = -1} =
          {s : ℕ → ℤ | s 0 = 0} ∩
            ⋂ m : ℕ, {s : ℕ → ℤ | s (m + 1) - s m = 1 ∨ s (m + 1) - s m = -1} := by
        ext s; simp
      rw [hset]
      refine ((measurable_pi_apply 0) (MeasurableSet.singleton 0)).inter
        (MeasurableSet.iInter fun m ↦ ?_)
      exact (((measurable_pi_apply (m + 1)).sub (measurable_pi_apply m))
        (.union (MeasurableSet.singleton 1) (MeasurableSet.singleton (-1))))
  have hprod_ae : ∀ᵐ p ∂(μ_Ξ.prod μ_S),
      p.2 0 = 0 ∧ ∀ m, p.2 (m + 1) - p.2 m = 1 ∨ p.2 (m + 1) - p.2 m = -1 :=
    (measurePreserving_snd (μ := μ_Ξ) (ν := μ_S)).quasiMeasurePreserving.ae hS_ae
  have hAB : A =ᵐ[μ_Ξ.prod μ_S] B := by
    refine Filter.eventuallyEqSet_iff.mpr ?_
    filter_upwards [hprod_ae] with p hp
    exact hequiv hp p.1
  let G : ℕ → ℝ := fun k ↦ P.real {ω' | k ≤ Ξ ω'}
  have hG_tail : ∀ t : WithTop ℕ,
      μ_Ξ {k : ℕ | t ≤ (k : WithTop ℕ)} = ENNReal.ofReal (tailOfExt G t) := fun t ↦ by
    cases t with
    | top =>
      have he : {k : ℕ | ⊤ ≤ (k : WithTop ℕ)} = ∅ := by ext k; simp
      rw [he, measure_empty, tailOfExt_top, ENNReal.ofReal_zero]
    | coe k =>
      have he : {l : ℕ | ((k : ℕ) : WithTop ℕ) ≤ (l : WithTop ℕ)} = Ici k := by
        ext l; simp
      rw [ENat.some_eq_natCast, he, tailOfExt_coe,
        Measure.map_apply hΞ_meas measurableSet_Ici, ofReal_measureReal]
      rfl
  have hmeas_eq : P {ω | n ≤ disp (S ω) (Ξ ω)} =
      ∫⁻ s : ℕ → ℤ, ENNReal.ofReal (tailOfExt G (τ s)) ∂μ_S := by
    have hpre : (fun ω ↦ (Ξ ω, S ω)) ⁻¹' A = {ω | n ≤ disp (S ω) (Ξ ω)} := by ext ω; rfl
    rw [← hpre, ← Measure.map_apply (hΞ_meas.prodMk hS) hAm, hprod, measure_congr hAB,
      Measure.prod_apply_symm hBm]
    exact lintegral_congr fun s ↦ hG_tail (τ s)
  have htail_m : Measurable (tailOfExt G) :=
    WithTop.measurable_of_measurable_comp_coe measurable_from_top
  have hG_nn : ∀ t : WithTop ℕ, 0 ≤ tailOfExt G t := fun t ↦ by
    cases t <;> simp [tailOfExt, G, measureReal_nonneg]
  have hG_le1 : ∀ t : WithTop ℕ, tailOfExt G t ≤ 1 := fun t ↦ by
    cases t with
    | top => simp [tailOfExt]
    | coe k => exact measureReal_le_one
  have hint_S : Integrable (fun s : ℕ → ℤ ↦ tailOfExt G (τ s)) μ_S := by
    refine (integrable_const (1 : ℝ)).mono' (htail_m.comp hτ).aestronglyMeasurable ?_
    refine Eventually.of_forall fun s ↦ ?_
    rw [Real.norm_eq_abs, abs_of_nonneg (hG_nn _)]
    exact hG_le1 _
  have hnn_S : 0 ≤ᵐ[μ_S] fun s : ℕ → ℤ ↦ tailOfExt G (τ s) :=
    Eventually.of_forall fun s ↦ hG_nn _
  rw [measureReal_def, hmeas_eq, ← ofReal_integral_eq_lintegral_ofReal hint_S hnn_S,
    ENNReal.toReal_ofReal (integral_nonneg fun s ↦ hG_nn _)]
  change ∫ x : ℕ → ℤ, tailOfExt G (τ x) ∂(P.map S) = ∫ ω, tailOfExt G (τ (S ω)) ∂P
  exact integral_map hS.aemeasurable (htail_m.comp hτ).aestronglyMeasurable

/-- Basic identity (general independent nearest-neighbour walk form) for the two-sided maximal
displacement: $\mathbb{P}(D^* \ge n) = \mathbb{E}[G(\tau_n)]$ for $n \ge 1$. -/
theorem prob_pathDispStar_eq_integral_tail
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {S : Ω → ℕ → ℤ} {Ξ : Ω → ℕ}
    (hS_meas : ∀ m, Measurable (fun ω ↦ S ω m)) (hΞ_meas : Measurable Ξ)
    (hIndep : IndepFun Ξ S P)
    (hS_nn : ∀ᵐ ω ∂P, S ω 0 = 0 ∧ ∀ m, S ω (m + 1) - S ω m = 1 ∨ S ω (m + 1) - S ω m = -1)
    {n : ℕ} (hn : 1 ≤ n) :
    P.real {ω | n ≤ pathDispStar (S ω) (Ξ ω)} =
      ∫ ω, tailOfExt (fun k ↦ P.real {ω' | k ≤ Ξ ω'}) (pathHitTimeStar (S ω) n) ∂P := by
  refine indep_pathDisp_toReal_eq_integral_tail hS_meas hΞ_meas hIndep hS_nn n
    measurable_pathDispStar (measurable_pathHitTimeStar n) fun {s} hs life ↦ ?_
  rw [pathDispStar_eq_dispStar hs.1 life, pathHitTimeStar_eq_hitTimeStar hs.1 n]
  exact le_dispStar_iff_hitTimeStar_le hs.2 hn

/-- Basic identity (general independent nearest-neighbour walk form) for the rightward maximal
displacement: $\mathbb{P}(D^\to \ge n) = \mathbb{E}[G(\tau_n^+)]$ for $n \ge 1$. -/
theorem prob_pathDispRight_eq_integral_tail
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {S : Ω → ℕ → ℤ} {Ξ : Ω → ℕ}
    (hS_meas : ∀ m, Measurable (fun ω ↦ S ω m)) (hΞ_meas : Measurable Ξ)
    (hIndep : IndepFun Ξ S P)
    (hS_nn : ∀ᵐ ω ∂P, S ω 0 = 0 ∧ ∀ m, S ω (m + 1) - S ω m = 1 ∨ S ω (m + 1) - S ω m = -1)
    {n : ℕ} (hn : 1 ≤ n) :
    P.real {ω | n ≤ pathDispRight (S ω) (Ξ ω)} =
      ∫ ω, tailOfExt (fun k ↦ P.real {ω' | k ≤ Ξ ω'}) (pathHitTimePos (S ω) n) ∂P := by
  refine indep_pathDisp_toReal_eq_integral_tail hS_meas hΞ_meas hIndep hS_nn n
    measurable_pathDispRight (measurable_pathHitTimePos n) fun {s} hs life ↦ ?_
  rw [pathDispRight_eq_dispRight hs.1 life, pathHitTimePos_eq_hitTimePos hs.1 n]
  exact le_dispRight_iff_hitTimePos_le hs.2 hn

/-- Basic identity (general independent nearest-neighbour walk form) for the leftward maximal
displacement: $\mathbb{P}(D^\leftarrow \ge n) = \mathbb{E}[G(\tau_n^-)]$ for $n \ge 1$. -/
theorem prob_pathDispLeft_eq_integral_tail
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {S : Ω → ℕ → ℤ} {Ξ : Ω → ℕ}
    (hS_meas : ∀ m, Measurable (fun ω ↦ S ω m)) (hΞ_meas : Measurable Ξ)
    (hIndep : IndepFun Ξ S P)
    (hS_nn : ∀ᵐ ω ∂P, S ω 0 = 0 ∧ ∀ m, S ω (m + 1) - S ω m = 1 ∨ S ω (m + 1) - S ω m = -1)
    {n : ℕ} (hn : 1 ≤ n) :
    P.real {ω | n ≤ pathDispLeft (S ω) (Ξ ω)} =
      ∫ ω, tailOfExt (fun k ↦ P.real {ω' | k ≤ Ξ ω'}) (pathHitTimeNeg (S ω) n) ∂P := by
  refine indep_pathDisp_toReal_eq_integral_tail hS_meas hΞ_meas hIndep hS_nn n
    measurable_pathDispLeft (measurable_pathHitTimeNeg n) fun {s} hs life ↦ ?_
  rw [pathDispLeft_eq_dispLeft hs.1 life, pathHitTimeNeg_eq_hitTimeNeg hs.1 n]
  exact le_dispLeft_iff_hitTimeNeg_le hs.2 hn

end Papers.arxiv_2606_11068
