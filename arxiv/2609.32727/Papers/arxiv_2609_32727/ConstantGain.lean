module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chenyu Lu, Zijun Chen, Nian Si,
   "Distributionally Robust Average-Reward Reinforcement Learning: Finite-Sample Guarantees
   under Weak Communication", arXiv:2609.32727 (v1), https://arxiv.org/abs/2609.32727v1. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_32727.BasicProperties
public import Papers.arxiv_2609_32727.BellmanComparison

import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Topology.Sequences

/-!
# Constant-Gain Bellman Existence and Vanishing-Discount Limits

This module formalizes Section 3.1 (Propositions 1–2) and the corresponding proofs in Appendix A
(`BasicProperties.tex`, lines 563–765) of Chenyu Lu, Zijun Chen, and Nian Si, *Distributionally
Robust Average-Reward Reinforcement Learning: Finite-Sample Guarantees under Weak Communication*
(`arXiv:2609.32727v1`):

- **Compactness and convexity of uncertainty sets**: compactness and convexity of the local balls
  `klLocalSet`, `fkLocalSet`, `tvLocalSet`, `wassersteinLocalSet` and the SA- and S-rectangular
  statewise uncertainty sets `klSASet`, `klSSet`, `fkSASet`, `fkSSet`, `tvSASet`, `tvSSet`,
  `wassersteinSASet`, `wassersteinSSet`, unified under `isCompact_of_divergence_or_metric` and
  `convex_of_divergence_or_metric`.
- **Proposition 1 (`prop_divergence_constant_gain`)**: existence and gain uniqueness of solutions to
  the optimal average-reward Bellman equation under Assumption 1 (`IsDivergenceUncertainty`).
- **Vanishing-discount limit & Proposition 2**: constant-gain Bellman existence from uniform
  discounted span bounds (`exists_constantGainSolution_of_uniform_disc_span_bound`), and
  existence/uniqueness under Assumption 2 (`prop_metric_constant_gain`) via full-support mixtures.

## Main declarations

- `Papers.arxiv_2609_32727.isCompact_of_divergence_or_metric`,
  `Papers.arxiv_2609_32727.convex_of_divergence_or_metric`
- `Papers.arxiv_2609_32727.prop_divergence_constant_gain`
- `Papers.arxiv_2609_32727.exists_constantGainSolution_of_uniform_disc_span_bound`,
  `Papers.arxiv_2609_32727.prop_metric_constant_gain`

## Source correspondence

- `sections/SRectangularAndSARectangularDR_AMDP.tex` and `appendices/BasicProperties.tex`
  (`arXiv:2609.32727v1`):
  - `\label{prop:divergence-constant-gain}`: `prop_divergence_constant_gain`.
  - `\label{prop:metric-constant-gain}`: `exists_constantGainSolution_of_uniform_disc_span_bound`,
    `prop_metric_constant_gain`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators NNReal Topology

namespace Papers.arxiv_2609_32727

/-! ### 1. Compactness and Convexity of Local and Statewise Uncertainty Sets -/

section CompactnessAndConvexity

variable {S A : Type*}

private lemma isClosed_setOf_absCont (p : S → ℝ) : IsClosed {q : S → ℝ | AbsCont q p} := by
  have heq : {q : S → ℝ | AbsCont q p} = ⋂ x : S, ⋂ (_ : p x = 0), {q | q x = 0} := by
    ext q; simp [absCont_iff]
  rw [heq]
  exact isClosed_iInter fun x ↦ isClosed_iInter fun _ ↦
    isClosed_eq (continuous_apply x) continuous_const

private lemma isCompact_probDist_absCont [Fintype S] (p : S → ℝ) :
    IsCompact {q : S → ℝ | IsProbDist q ∧ AbsCont q p} :=
  isCompact_setOf_isProbDist.inter_right (isClosed_setOf_absCont p)

private lemma convex_probDist_absCont [Fintype S] (p : S → ℝ) :
    Convex ℝ {q : S → ℝ | IsProbDist q ∧ AbsCont q p} := by
  rintro q₁ ⟨hq₁, hac₁⟩ q₂ ⟨hq₂, hac₂⟩ a b ha hb hab
  refine ⟨convex_setOf_isProbDist hq₁ hq₂ ha hb hab, fun x hpx ↦ ?_⟩
  simp [hac₁ x hpx, hac₂ x hpx]

private lemma continuous_klDivDist [Fintype S] (p : S → ℝ) :
    Continuous (fun q : S → ℝ ↦ klDivDist q p) := by
  classical
  have hrew : (fun q : S → ℝ ↦ klDivDist q p) = fun q ↦
      ∑ x ∈ Finset.univ.filter (0 < p ·), p x * ((q x / p x) * Real.log (q x / p x)) := by
    ext q
    rw [klDivDist_eq_sum_filter]
    refine Finset.sum_congr rfl fun x hx ↦ ?_
    have hpx : p x ≠ 0 := (Finset.mem_filter.mp hx).2.ne'
    rw [← mul_assoc, mul_div_cancel₀ _ hpx]
  rw [hrew]
  refine continuous_finsetSum _ fun x _ ↦ continuous_const.mul ?_
  have hqx : Continuous (fun q : S → ℝ ↦ q x) := continuous_apply x
  exact Real.continuous_mul_log.comp (hqx.div_const (p x))

private lemma convexOn_klDivDist [Fintype S] (p : S → ℝ) :
    ConvexOn ℝ {q : S → ℝ | ∀ x, 0 ≤ q x} (fun q ↦ klDivDist q p) := by
  classical
  refine ⟨fun q₁ hq₁ q₂ hq₂ a b ha hb _ x ↦ add_nonneg (mul_nonneg ha (hq₁ x))
    (mul_nonneg hb (hq₂ x)), fun q₁ hq₁ q₂ hq₂ a b ha hb hab ↦ ?_⟩
  simp only [klDivDist_eq_sum_filter, smul_eq_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun x hx ↦ ?_
  have hpx : 0 < p x := (Finset.mem_filter.mp hx).2
  have hcvx := Real.convexOn_mul_log.2 (div_nonneg (hq₁ x) hpx.le) (div_nonneg (hq₂ x) hpx.le)
    ha hb hab
  simp only [smul_eq_mul] at hcvx
  have hmul := mul_le_mul_of_nonneg_left hcvx hpx.le
  have hlhs : p x * ((a * (q₁ x / p x) + b * (q₂ x / p x)) *
      Real.log (a * (q₁ x / p x) + b * (q₂ x / p x))) =
      (a • q₁ + b • q₂) x * Real.log ((a • q₁ + b • q₂) x / p x) := by
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    have hdiv : (a * q₁ x + b * q₂ x) / p x = a * (q₁ x / p x) + b * (q₂ x / p x) := by ring
    rw [← hdiv, ← mul_assoc, mul_div_cancel₀ _ hpx.ne']
  have hrhs : p x * (a * (q₁ x / p x * Real.log (q₁ x / p x)) +
      b * (q₂ x / p x * Real.log (q₂ x / p x))) =
      a * (q₁ x * Real.log (q₁ x / p x)) + b * (q₂ x * Real.log (q₂ x / p x)) := by
    field_simp [hpx.ne']
  linarith

private lemma continuous_fkDivDist [Fintype S] {k : ℝ} (hk : 1 < k) (p : S → ℝ) :
    Continuous (fun q : S → ℝ ↦ fkDivDist k q p) := by
  classical
  have hrew : (fun q : S → ℝ ↦ fkDivDist k q p) = fun q ↦
      ∑ x ∈ Finset.univ.filter (0 < p ·), p x * fkGen k (q x / p x) :=
    funext fun q ↦ fkDivDist_eq_sum_filter k q p
  rw [hrew]
  refine continuous_finsetSum _ fun x _ ↦ continuous_const.mul ?_
  have hfk : Continuous (fkGen k) := by
    rw [show fkGen k = fun t ↦ (t ^ k - k * t + k - 1) / (k * (k - 1)) from funext (fkGen_def k)]
    exact ((((Real.continuous_rpow_const (by linarith : 0 ≤ k)).sub
      (continuous_const.mul continuous_id)).add continuous_const).sub continuous_const).div_const _
  have hqx : Continuous (fun q : S → ℝ ↦ q x) := continuous_apply x
  exact hfk.comp (hqx.div_const (p x))

private lemma convexOn_fkGen {k : ℝ} (hk : 1 < k) : ConvexOn ℝ (Set.Ici 0) (fkGen k) := by
  refine ⟨convex_Ici 0, fun x hx y hy a b ha hb hab ↦ ?_⟩
  have hpow := (convexOn_rpow (by linarith : 1 ≤ k)).2 hx hy ha hb hab
  simp only [smul_eq_mul] at hpow ⊢
  have hk_pos : 0 < k * (k - 1) := mul_pos (by linarith) (by linarith)
  rw [fkGen_def, fkGen_def, fkGen_def, div_le_iff₀ hk_pos]
  have hrhs : (a * ((x ^ k - k * x + k - 1) / (k * (k - 1))) +
      b * ((y ^ k - k * y + k - 1) / (k * (k - 1)))) * (k * (k - 1)) =
      a * x ^ k + b * y ^ k - k * (a * x + b * y) + (a + b) * (k - 1) := by
    field_simp [hk_pos.ne']; ring
  rw [hrhs, hab, one_mul]
  linarith

private lemma convexOn_fkDivDist [Fintype S] {k : ℝ} (hk : 1 < k) (p : S → ℝ) :
    ConvexOn ℝ {q : S → ℝ | ∀ x, 0 ≤ q x} (fun q ↦ fkDivDist k q p) := by
  classical
  refine ⟨fun q₁ hq₁ q₂ hq₂ a b ha hb _ x ↦ add_nonneg (mul_nonneg ha (hq₁ x))
    (mul_nonneg hb (hq₂ x)), fun q₁ hq₁ q₂ hq₂ a b ha hb hab ↦ ?_⟩
  simp only [fkDivDist_eq_sum_filter, smul_eq_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun x hx ↦ ?_
  have hpx : 0 < p x := (Finset.mem_filter.mp hx).2
  have hcvx := (convexOn_fkGen hk).2 (div_nonneg (hq₁ x) hpx.le) (div_nonneg (hq₂ x) hpx.le)
    ha hb hab
  simp only [smul_eq_mul] at hcvx
  have hdiv : (a • q₁ + b • q₂) x / p x = a * (q₁ x / p x) + b * (q₂ x / p x) := by
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
  rw [hdiv]
  linarith [mul_le_mul_of_nonneg_left hcvx hpx.le]

private lemma continuous_finTvDist_left [Fintype S] (p : S → ℝ) :
    Continuous (fun q : S → ℝ ↦ finTvDist q p) := by
  have hrew : (fun q : S → ℝ ↦ finTvDist q p) =
      fun q ↦ (1 / 2 : ℝ) * ∑ x : S, |q x - p x| := funext fun q ↦ finTvDist_apply q p
  rw [hrew]
  exact continuous_const.mul (continuous_finsetSum _ fun x _ ↦
    ((continuous_apply x).sub continuous_const).abs)

private lemma finTvDist_combo_le [Fintype S] (p q₁ q₂ : S → ℝ) {a b : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    finTvDist (a • q₁ + b • q₂) p ≤ a * finTvDist q₁ p + b * finTvDist q₂ p := by
  simp only [finTvDist_apply]
  have hsum : ∑ x : S, |(a • q₁ + b • q₂) x - p x| ≤
      a * ∑ x : S, |q₁ x - p x| + b * ∑ x : S, |q₂ x - p x| := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun x _ ↦ ?_
    have hid : (a • q₁ + b • q₂) x - p x = a * (q₁ x - p x) + b * (q₂ x - p x) := by
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      calc
        a * q₁ x + b * q₂ x - p x = a * q₁ x + b * q₂ x - (a + b) * p x := by rw [hab, one_mul]
        _ = a * (q₁ x - p x) + b * (q₂ x - p x) := by ring
    rw [hid]
    exact (abs_add_le _ _).trans (by rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb])
  linarith

private lemma wassersteinDist_nonneg_local [Fintype S] [PseudoMetricSpace S]
    (ℓ : ℝ) (q p : S → ℝ) : 0 ≤ wassersteinDist ℓ q p := by
  rw [wassersteinDist_def]
  refine Real.rpow_nonneg (Real.sInf_nonneg ?_) _
  rintro _ ⟨ξ, hξ, rfl⟩
  exact Finset.sum_nonneg fun x _ ↦ Finset.sum_nonneg fun y _ ↦
    mul_nonneg (Real.rpow_nonneg dist_nonneg _) (hξ.nonneg x y)

private lemma exists_isDiscreteCoupling_wassersteinDist_rpow_eq [Fintype S] [PseudoMetricSpace S]
    {ℓ : ℝ} (hℓ : 1 ≤ ℓ) {q p : S → ℝ} (hq : IsProbDist q) (hp : IsProbDist p) :
    (∃ ξ : S → S → ℝ, IsDiscreteCoupling q p ξ ∧
      wassersteinDist ℓ q p ^ ℓ = ∑ x : S, ∑ y : S, dist x y ^ ℓ * ξ x y) ∧
    ∀ ξ' : S → S → ℝ, IsDiscreteCoupling q p ξ' →
      wassersteinDist ℓ q p ^ ℓ ≤ ∑ x : S, ∑ y : S, dist x y ^ ℓ * ξ' x y := by
  have hℓ_pos : 0 < ℓ := by linarith
  let cost : (S → S → ℝ) → ℝ := fun ξ ↦ ∑ x : S, ∑ y : S, dist x y ^ ℓ * ξ x y
  have hcost_cont : Continuous cost :=
    continuous_finsetSum _ fun x _ ↦ continuous_finsetSum _ fun y _ ↦
      continuous_const.mul ((continuous_apply y).comp (continuous_apply x))
  have hne : {ξ : S → S → ℝ | IsDiscreteCoupling q p ξ}.Nonempty :=
    ⟨_, isDiscreteCoupling_mul ⟨hq.nonneg, hq.sum_eq_one⟩ ⟨hp.nonneg, hp.sum_eq_one⟩⟩
  obtain ⟨ξ₀, hξ₀, hmin⟩ := (isCompact_setOf_isDiscreteCoupling q p).exists_isMinOn hne
    hcost_cont.continuousOn
  have hcost_nn : ∀ ξ, IsDiscreteCoupling q p ξ → 0 ≤ cost ξ := fun ξ hξ ↦
    Finset.sum_nonneg fun x _ ↦ Finset.sum_nonneg fun y _ ↦
      mul_nonneg (Real.rpow_nonneg dist_nonneg _) (hξ.nonneg x y)
  have hsInf_eq : sInf {c : ℝ | ∃ ξ, IsDiscreteCoupling q p ξ ∧ c = cost ξ} = cost ξ₀ := by
    apply le_antisymm
    · exact csInf_le ⟨0, by rintro _ ⟨ξ, hξ, rfl⟩; exact hcost_nn ξ hξ⟩ ⟨ξ₀, hξ₀, rfl⟩
    · refine le_csInf ⟨cost ξ₀, ξ₀, hξ₀, rfl⟩ ?_
      rintro _ ⟨ξ, hξ, rfl⟩
      exact hmin hξ
  have hw_pow : wassersteinDist ℓ q p ^ ℓ = cost ξ₀ := by
    rw [wassersteinDist_def, hsInf_eq, ← Real.rpow_mul (hcost_nn ξ₀ hξ₀),
      one_div_mul_cancel hℓ_pos.ne', Real.rpow_one]
  exact ⟨⟨ξ₀, hξ₀, hw_pow⟩, fun ξ' hξ' ↦ hw_pow ▸ hmin hξ'⟩

private lemma wasserstein_rpow_combo_le [Fintype S] [PseudoMetricSpace S] {ℓ : ℝ} (hℓ : 1 ≤ ℓ)
    {p q₁ q₂ : S → ℝ} (hp : IsProbDist p) (hq₁ : IsProbDist q₁) (hq₂ : IsProbDist q₂)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    wassersteinDist ℓ (a • q₁ + b • q₂) p ^ ℓ ≤
      a * wassersteinDist ℓ q₁ p ^ ℓ + b * wassersteinDist ℓ q₂ p ^ ℓ := by
  obtain ⟨⟨ξ₁, hξ₁, hpow₁⟩, -⟩ := exists_isDiscreteCoupling_wassersteinDist_rpow_eq hℓ hq₁ hp
  obtain ⟨⟨ξ₂, hξ₂, hpow₂⟩, -⟩ := exists_isDiscreteCoupling_wassersteinDist_rpow_eq hℓ hq₂ hp
  have hq_mix : IsProbDist (a • q₁ + b • q₂) := convex_setOf_isProbDist hq₁ hq₂ ha hb hab
  let ξ : S → S → ℝ := fun x y ↦ a * ξ₁ x y + b * ξ₂ x y
  have hξ : IsDiscreteCoupling (a • q₁ + b • q₂) p ξ := by
    rw [isDiscreteCoupling_iff]
    refine ⟨fun x y ↦ add_nonneg (mul_nonneg ha (hξ₁.nonneg x y))
      (mul_nonneg hb (hξ₂.nonneg x y)), fun x ↦ ?_, fun y ↦ ?_⟩
    · simp only [ξ, Finset.sum_add_distrib, ← Finset.mul_sum, hξ₁.sum_snd x, hξ₂.sum_snd x,
        Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    · simp only [ξ, Finset.sum_add_distrib, ← Finset.mul_sum, hξ₁.sum_fst y, hξ₂.sum_fst y,
        ← add_mul, hab, one_mul]
  have hle := (exists_isDiscreteCoupling_wassersteinDist_rpow_eq hℓ hq_mix hp).2 ξ hξ
  have hcost : (∑ x : S, ∑ y : S, dist x y ^ ℓ * ξ x y) =
      a * (∑ x : S, ∑ y : S, dist x y ^ ℓ * ξ₁ x y) +
      b * (∑ x : S, ∑ y : S, dist x y ^ ℓ * ξ₂ x y) := by
    simp only [ξ, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦ by ring
  rw [← hpow₁, ← hpow₂] at hcost
  linarith

private lemma isCompact_saLift {P_sa : S → A → Set (S → ℝ)} {s : S}
    (h : ∀ a, IsCompact (P_sa s a)) : IsCompact (saLift P_sa s) := by
  have heq : saLift P_sa s = Set.univ.pi (P_sa s) := by ext q_s; simp [mem_saLift_iff]
  rw [heq]
  exact isCompact_univ_pi h

private lemma convex_saLift {P_sa : S → A → Set (S → ℝ)} {s : S}
    (h : ∀ a, Convex ℝ (P_sa s a)) : Convex ℝ (saLift P_sa s) := by
  rintro q₁ hq₁ q₂ hq₂ a b ha hb hab act
  exact h act (hq₁ act) (hq₂ act) ha hb hab

/-- The local KL-divergence ball `klLocalSet p δ` is compact. -/
theorem isCompact_klLocalSet [Fintype S] (p : S → ℝ) (δ : ℝ) : IsCompact (klLocalSet p δ) := by
  have heq : klLocalSet p δ =
      {q | IsProbDist q ∧ AbsCont q p} ∩ {q | klDivDist q p ≤ δ} := by
    ext q; simp [mem_klLocalSet_iff, and_assoc]
  rw [heq]
  exact (isCompact_probDist_absCont p).inter_right
    (isClosed_le (continuous_klDivDist p) continuous_const)

/-- The local KL-divergence ball `klLocalSet p δ` is convex. -/
theorem convex_klLocalSet [Fintype S] (p : S → ℝ) (δ : ℝ) : Convex ℝ (klLocalSet p δ) := by
  rintro q₁ ⟨hq₁, hac₁, hkl₁⟩ q₂ ⟨hq₂, hac₂, hkl₂⟩ a b ha hb hab
  obtain ⟨hq_mix, hac_mix⟩ := convex_probDist_absCont p ⟨hq₁, hac₁⟩ ⟨hq₂, hac₂⟩ ha hb hab
  refine ⟨hq_mix, hac_mix, ?_⟩
  have hcvx := (convexOn_klDivDist p).2 hq₁.nonneg hq₂.nonneg ha hb hab
  simp only [smul_eq_mul] at hcvx
  have habδ : a * δ + b * δ = δ := by rw [← add_mul, hab, one_mul]
  linarith [mul_le_mul_of_nonneg_left hkl₁ ha, mul_le_mul_of_nonneg_left hkl₂ hb]

/-- For `1 < k`, the local `f_k`-divergence ball `fkLocalSet k p δ` is compact. -/
theorem isCompact_fkLocalSet [Fintype S] {k : ℝ} (hk : 1 < k) (p : S → ℝ) (δ : ℝ) :
    IsCompact (fkLocalSet k p δ) := by
  have heq : fkLocalSet k p δ =
      {q | IsProbDist q ∧ AbsCont q p} ∩ {q | fkDivDist k q p ≤ δ} := by
    ext q; simp [mem_fkLocalSet_iff, and_assoc]
  rw [heq]
  exact (isCompact_probDist_absCont p).inter_right
    (isClosed_le (continuous_fkDivDist hk p) continuous_const)

/-- For `1 < k`, the local `f_k`-divergence ball `fkLocalSet k p δ` is convex. -/
theorem convex_fkLocalSet [Fintype S] {k : ℝ} (hk : 1 < k) (p : S → ℝ) (δ : ℝ) :
    Convex ℝ (fkLocalSet k p δ) := by
  rintro q₁ ⟨hq₁, hac₁, hfk₁⟩ q₂ ⟨hq₂, hac₂, hfk₂⟩ a b ha hb hab
  obtain ⟨hq_mix, hac_mix⟩ := convex_probDist_absCont p ⟨hq₁, hac₁⟩ ⟨hq₂, hac₂⟩ ha hb hab
  refine ⟨hq_mix, hac_mix, ?_⟩
  have hcvx := (convexOn_fkDivDist hk p).2 hq₁.nonneg hq₂.nonneg ha hb hab
  simp only [smul_eq_mul] at hcvx
  have habδ : a * δ + b * δ = δ := by rw [← add_mul, hab, one_mul]
  linarith [mul_le_mul_of_nonneg_left hfk₁ ha, mul_le_mul_of_nonneg_left hfk₂ hb]

/-- The local total-variation ball `tvLocalSet p δ` is compact. -/
theorem isCompact_tvLocalSet [Fintype S] (p : S → ℝ) (δ : ℝ) : IsCompact (tvLocalSet p δ) :=
  isCompact_setOf_isProbDist.inter_right
    (isClosed_le (continuous_finTvDist_left p) continuous_const)

/-- The local total-variation ball `tvLocalSet p δ` is convex. -/
theorem convex_tvLocalSet [Fintype S] (p : S → ℝ) (δ : ℝ) : Convex ℝ (tvLocalSet p δ) := by
  rintro q₁ ⟨hq₁, htv₁⟩ q₂ ⟨hq₂, htv₂⟩ a b ha hb hab
  refine ⟨convex_setOf_isProbDist hq₁ hq₂ ha hb hab, ?_⟩
  have habδ : a * δ + b * δ = δ := by rw [← add_mul, hab, one_mul]
  linarith [finTvDist_combo_le p q₁ q₂ ha hb hab,
    mul_le_mul_of_nonneg_left htv₁ ha, mul_le_mul_of_nonneg_left htv₂ hb]

/-- For `1 ≤ ℓ` and `hp : IsProbDist p`, the local `ℓ`-Wasserstein ball `wassersteinLocalSet ℓ p δ`
is compact. -/
theorem isCompact_wassersteinLocalSet [Fintype S] [PseudoMetricSpace S] {ℓ : ℝ} (hℓ : 1 ≤ ℓ)
    {p : S → ℝ} (hp : IsProbDist p) (δ : ℝ) : IsCompact (wassersteinLocalSet ℓ p δ) := by
  rcases lt_or_ge δ 0 with hδ_neg | hδ
  · convert isCompact_empty
    ext q; simp only [mem_wassersteinLocalSet_iff, mem_empty_iff_false, iff_false, not_and]
    intro _; linarith [wassersteinDist_nonneg_local ℓ q p]
  · let K : Set (S → S → ℝ) := {ξ | (∀ x y, 0 ≤ ξ x y) ∧ (∀ y, ∑ x, ξ x y = p y) ∧
      ∑ x : S, ∑ y : S, dist x y ^ ℓ * ξ x y ≤ δ ^ ℓ}
    have hK_closed : IsClosed K := by
      have hc1 : IsClosed {ξ : S → S → ℝ | ∀ x y, 0 ≤ ξ x y} := by
        rw [show {ξ : S → S → ℝ | ∀ x y, 0 ≤ ξ x y} = ⋂ x, ⋂ y, {ξ | 0 ≤ ξ x y} by ext; simp]
        exact isClosed_iInter fun x ↦ isClosed_iInter fun y ↦
          isClosed_le continuous_const ((continuous_apply y).comp (continuous_apply x))
      have hc2 : IsClosed {ξ : S → S → ℝ | ∀ y, ∑ x, ξ x y = p y} := by
        rw [show {ξ : S → S → ℝ | ∀ y, ∑ x, ξ x y = p y} = ⋂ y, {ξ | ∑ x, ξ x y = p y} by
          ext; simp]
        exact isClosed_iInter fun y ↦ isClosed_eq
          (continuous_finsetSum _ fun x _ ↦ (continuous_apply y).comp (continuous_apply x))
          continuous_const
      have hc3 : IsClosed {ξ : S → S → ℝ | ∑ x : S, ∑ y : S, dist x y ^ ℓ * ξ x y ≤ δ ^ ℓ} :=
        isClosed_le (continuous_finsetSum _ fun x _ ↦ continuous_finsetSum _ fun y _ ↦
          continuous_const.mul ((continuous_apply y).comp (continuous_apply x))) continuous_const
      exact hc1.inter (hc2.inter hc3)
    have hK_comp : IsCompact K :=
      (isCompact_univ_pi fun _ : S ↦ isCompact_univ_pi fun _ : S ↦
        isCompact_Icc (a := (0 : ℝ)) (b := 1)).of_isClosed_subset hK_closed
        fun ξ ⟨hnn, hcol, _⟩ x _ y _ ↦ ⟨hnn x y,
          (Finset.single_le_sum (fun x' _ ↦ hnn x' y) (Finset.mem_univ x)).trans
            ((hcol y).trans_le (hp.le_one y))⟩
    let rowSum : (S → S → ℝ) → (S → ℝ) := fun ξ x ↦ ∑ y : S, ξ x y
    have hrow_cont : Continuous rowSum :=
      continuous_pi fun x ↦ continuous_finsetSum _ fun y _ ↦
        (continuous_apply y).comp (continuous_apply x)
    have himg : wassersteinLocalSet ℓ p δ = rowSum '' K := by
      ext q; constructor
      · rintro ⟨hq, hw⟩
        have hw_pow : wassersteinDist ℓ q p ^ ℓ ≤ δ ^ ℓ :=
          (Real.rpow_le_rpow_iff (wassersteinDist_nonneg_local ℓ q p) hδ
            (by linarith : 0 < ℓ)).mpr hw
        obtain ⟨⟨ξ, hξ, hpow⟩, -⟩ := exists_isDiscreteCoupling_wassersteinDist_rpow_eq hℓ hq hp
        exact ⟨ξ, ⟨hξ.nonneg, hξ.sum_fst, hpow ▸ hw_pow⟩, funext hξ.sum_snd⟩
      · rintro ⟨ξ, ⟨hnn, hcol, hcost⟩, rfl⟩
        have hq : IsProbDist (rowSum ξ) := ⟨fun x ↦ Finset.sum_nonneg fun y _ ↦ hnn x y, by
          dsimp [rowSum]; rw [Finset.sum_comm]
          simp [hcol, hp.sum_eq_one]⟩
        have hξ : IsDiscreteCoupling (rowSum ξ) p ξ := ⟨hnn, fun _ ↦ rfl, hcol⟩
        have hw_pow := ((exists_isDiscreteCoupling_wassersteinDist_rpow_eq hℓ hq hp).2 ξ hξ).trans
          hcost
        exact ⟨hq, (Real.rpow_le_rpow_iff (wassersteinDist_nonneg_local ℓ (rowSum ξ) p) hδ
          (by linarith : 0 < ℓ)).mp hw_pow⟩
    rw [himg]
    exact hK_comp.image hrow_cont

/-- For `1 ≤ ℓ` and `hp : IsProbDist p`, the local `ℓ`-Wasserstein ball `wassersteinLocalSet ℓ p δ`
is convex. -/
theorem convex_wassersteinLocalSet [Fintype S] [PseudoMetricSpace S] {ℓ : ℝ} (hℓ : 1 ≤ ℓ)
    {p : S → ℝ} (hp : IsProbDist p) (δ : ℝ) : Convex ℝ (wassersteinLocalSet ℓ p δ) := by
  rintro q₁ ⟨hq₁, hw₁⟩ q₂ ⟨hq₂, hw₂⟩ a b ha hb hab
  have hδ : 0 ≤ δ := (wassersteinDist_nonneg_local ℓ q₁ p).trans hw₁
  have hℓ_pos : 0 < ℓ := by linarith
  have hq_mix : IsProbDist (a • q₁ + b • q₂) := convex_setOf_isProbDist hq₁ hq₂ ha hb hab
  refine ⟨hq_mix, (Real.rpow_le_rpow_iff (wassersteinDist_nonneg_local ℓ _ p) hδ hℓ_pos).mp ?_⟩
  have hp₁ : wassersteinDist ℓ q₁ p ^ ℓ ≤ δ ^ ℓ :=
    Real.rpow_le_rpow (wassersteinDist_nonneg_local ℓ q₁ p) hw₁ hℓ_pos.le
  have hp₂ : wassersteinDist ℓ q₂ p ^ ℓ ≤ δ ^ ℓ :=
    Real.rpow_le_rpow (wassersteinDist_nonneg_local ℓ q₂ p) hw₂ hℓ_pos.le
  calc
    wassersteinDist ℓ (a • q₁ + b • q₂) p ^ ℓ
      ≤ a * wassersteinDist ℓ q₁ p ^ ℓ + b * wassersteinDist ℓ q₂ p ^ ℓ :=
        wasserstein_rpow_combo_le hℓ hp hq₁ hq₂ ha hb hab
    _ ≤ a * δ ^ ℓ + b * δ ^ ℓ :=
        add_le_add (mul_le_mul_of_nonneg_left hp₁ ha) (mul_le_mul_of_nonneg_left hp₂ hb)
    _ = δ ^ ℓ := by rw [← add_mul, hab, one_mul]

/-- Statewise compactness of `klSASet P δ s`. -/
theorem isCompact_klSASet [Fintype S] (P : S → A → S → ℝ) (δ : ℝ) (s : S) :
    IsCompact (klSASet P δ s) :=
  isCompact_saLift fun a ↦ isCompact_klLocalSet (P s a) δ

/-- Statewise convexity of `klSASet P δ s`. -/
theorem convex_klSASet [Fintype S] (P : S → A → S → ℝ) (δ : ℝ) (s : S) :
    Convex ℝ (klSASet P δ s) :=
  convex_saLift fun a ↦ convex_klLocalSet (P s a) δ

/-- Statewise compactness of `klSSet P δ s`. -/
theorem isCompact_klSSet [Fintype S] [Fintype A] (P : S → A → S → ℝ) (δ : ℝ) (s : S) :
    IsCompact (klSSet P δ s) := by
  have heq : klSSet P δ s = (Set.univ.pi fun a : A ↦ {q | IsProbDist q ∧ AbsCont q (P s a)}) ∩
      {q_s | ∑ a : A, klDivDist (q_s a) (P s a) ≤ (Fintype.card A : ℝ) * δ} := by
    ext q_s; simp [mem_klSSet_iff]
  rw [heq]
  refine (isCompact_univ_pi fun a ↦ isCompact_probDist_absCont (P s a)).inter_right ?_
  exact isClosed_le (continuous_finsetSum _ fun a _ ↦
    (continuous_klDivDist (P s a)).comp (continuous_apply a)) continuous_const

/-- Statewise convexity of `klSSet P δ s`. -/
theorem convex_klSSet [Fintype S] [Fintype A] (P : S → A → S → ℝ) (δ : ℝ) (s : S) :
    Convex ℝ (klSSet P δ s) := by
  rintro q₁ ⟨hq₁, hsum₁⟩ q₂ ⟨hq₂, hsum₂⟩ c d hc hd hcd
  refine ⟨fun a ↦ convex_probDist_absCont (P s a) (hq₁ a) (hq₂ a) hc hd hcd, ?_⟩
  have hle : ∑ a : A, klDivDist ((c • q₁ + d • q₂) a) (P s a) ≤
      c * ∑ a : A, klDivDist (q₁ a) (P s a) + d * ∑ a : A, klDivDist (q₂ a) (P s a) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun a _ ↦ ?_
    simpa [smul_eq_mul] using
      (convexOn_klDivDist (P s a)).2 (hq₁ a).1.nonneg (hq₂ a).1.nonneg hc hd hcd
  have hbd : c * ((Fintype.card A : ℝ) * δ) + d * ((Fintype.card A : ℝ) * δ) =
      (Fintype.card A : ℝ) * δ := by rw [← add_mul, hcd, one_mul]
  linarith [mul_le_mul_of_nonneg_left hsum₁ hc, mul_le_mul_of_nonneg_left hsum₂ hd]

/-- For `1 < k`, statewise compactness of `fkSASet k P δ s`. -/
theorem isCompact_fkSASet [Fintype S] {k : ℝ} (hk : 1 < k) (P : S → A → S → ℝ)
    (δ : ℝ) (s : S) : IsCompact (fkSASet k P δ s) :=
  isCompact_saLift fun a ↦ isCompact_fkLocalSet hk (P s a) δ

/-- For `1 < k`, statewise convexity of `fkSASet k P δ s`. -/
theorem convex_fkSASet [Fintype S] {k : ℝ} (hk : 1 < k) (P : S → A → S → ℝ) (δ : ℝ) (s : S) :
    Convex ℝ (fkSASet k P δ s) :=
  convex_saLift fun a ↦ convex_fkLocalSet hk (P s a) δ

/-- For `1 < k`, statewise compactness of `fkSSet k P δ s`. -/
theorem isCompact_fkSSet [Fintype S] [Fintype A] {k : ℝ} (hk : 1 < k) (P : S → A → S → ℝ)
    (δ : ℝ) (s : S) : IsCompact (fkSSet k P δ s) := by
  have heq : fkSSet k P δ s = (Set.univ.pi fun a : A ↦ {q | IsProbDist q ∧ AbsCont q (P s a)}) ∩
      {q_s | ∑ a : A, fkDivDist k (q_s a) (P s a) ≤ (Fintype.card A : ℝ) * δ} := by
    ext q_s; simp [mem_fkSSet_iff]
  rw [heq]
  refine (isCompact_univ_pi fun a ↦ isCompact_probDist_absCont (P s a)).inter_right ?_
  exact isClosed_le (continuous_finsetSum _ fun a _ ↦
    (continuous_fkDivDist hk (P s a)).comp (continuous_apply a)) continuous_const

/-- For `1 < k`, statewise convexity of `fkSSet k P δ s`. -/
theorem convex_fkSSet [Fintype S] [Fintype A] {k : ℝ} (hk : 1 < k) (P : S → A → S → ℝ)
    (δ : ℝ) (s : S) : Convex ℝ (fkSSet k P δ s) := by
  rintro q₁ ⟨hq₁, hsum₁⟩ q₂ ⟨hq₂, hsum₂⟩ c d hc hd hcd
  refine ⟨fun a ↦ convex_probDist_absCont (P s a) (hq₁ a) (hq₂ a) hc hd hcd, ?_⟩
  have hle : ∑ a : A, fkDivDist k ((c • q₁ + d • q₂) a) (P s a) ≤
      c * ∑ a : A, fkDivDist k (q₁ a) (P s a) + d * ∑ a : A, fkDivDist k (q₂ a) (P s a) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun a _ ↦ ?_
    simpa [smul_eq_mul] using
      (convexOn_fkDivDist hk (P s a)).2 (hq₁ a).1.nonneg (hq₂ a).1.nonneg hc hd hcd
  have hbd : c * ((Fintype.card A : ℝ) * δ) + d * ((Fintype.card A : ℝ) * δ) =
      (Fintype.card A : ℝ) * δ := by rw [← add_mul, hcd, one_mul]
  linarith [mul_le_mul_of_nonneg_left hsum₁ hc, mul_le_mul_of_nonneg_left hsum₂ hd]

/-- Statewise compactness of `tvSASet P δ s`. -/
theorem isCompact_tvSASet [Fintype S] (P : S → A → S → ℝ) (δ : ℝ) (s : S) :
    IsCompact (tvSASet P δ s) :=
  isCompact_saLift fun a ↦ isCompact_tvLocalSet (P s a) δ

/-- Statewise convexity of `tvSASet P δ s`. -/
theorem convex_tvSASet [Fintype S] (P : S → A → S → ℝ) (δ : ℝ) (s : S) :
    Convex ℝ (tvSASet P δ s) :=
  convex_saLift fun a ↦ convex_tvLocalSet (P s a) δ

/-- Statewise compactness of `tvSSet P δ s`. -/
theorem isCompact_tvSSet [Fintype S] [Fintype A] (P : S → A → S → ℝ) (δ : ℝ) (s : S) :
    IsCompact (tvSSet P δ s) := by
  have heq : tvSSet P δ s = (Set.univ.pi fun _ : A ↦ {q : S → ℝ | IsProbDist q}) ∩
      {q_s | ∑ a : A, finTvDist (q_s a) (P s a) ≤ (Fintype.card A : ℝ) * δ} := by
    ext q_s; simp [mem_tvSSet_iff]
  rw [heq]
  refine (isCompact_univ_pi fun _ ↦ isCompact_setOf_isProbDist).inter_right ?_
  exact isClosed_le (continuous_finsetSum _ fun a _ ↦
    (continuous_finTvDist_left (P s a)).comp (continuous_apply a)) continuous_const

/-- Statewise convexity of `tvSSet P δ s`. -/
theorem convex_tvSSet [Fintype S] [Fintype A] (P : S → A → S → ℝ) (δ : ℝ) (s : S) :
    Convex ℝ (tvSSet P δ s) := by
  rintro q₁ ⟨hq₁, hsum₁⟩ q₂ ⟨hq₂, hsum₂⟩ c d hc hd hcd
  refine ⟨fun a ↦ convex_setOf_isProbDist (hq₁ a) (hq₂ a) hc hd hcd, ?_⟩
  have hle : ∑ a : A, finTvDist ((c • q₁ + d • q₂) a) (P s a) ≤
      c * ∑ a : A, finTvDist (q₁ a) (P s a) + d * ∑ a : A, finTvDist (q₂ a) (P s a) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun a _ ↦ finTvDist_combo_le (P s a) (q₁ a) (q₂ a) hc hd hcd
  have hbd : c * ((Fintype.card A : ℝ) * δ) + d * ((Fintype.card A : ℝ) * δ) =
      (Fintype.card A : ℝ) * δ := by rw [← add_mul, hcd, one_mul]
  linarith [mul_le_mul_of_nonneg_left hsum₁ hc, mul_le_mul_of_nonneg_left hsum₂ hd]

/-- For `1 ≤ ℓ` and `hP : IsTransitionKernel P`, statewise compactness of
`wassersteinSASet ℓ P δ s`. -/
theorem isCompact_wassersteinSASet [Fintype S] [PseudoMetricSpace S] {ℓ : ℝ}
    (hℓ : 1 ≤ ℓ) {P : S → A → S → ℝ} (hP : IsTransitionKernel P) (δ : ℝ) (s : S) :
    IsCompact (wassersteinSASet ℓ P δ s) :=
  isCompact_saLift fun a ↦ isCompact_wassersteinLocalSet hℓ (hP s a) δ

/-- For `1 ≤ ℓ` and `hP : IsTransitionKernel P`, statewise convexity of
`wassersteinSASet ℓ P δ s`. -/
theorem convex_wassersteinSASet [Fintype S] [PseudoMetricSpace S] {ℓ : ℝ} (hℓ : 1 ≤ ℓ)
    {P : S → A → S → ℝ} (hP : IsTransitionKernel P) (δ : ℝ) (s : S) :
    Convex ℝ (wassersteinSASet ℓ P δ s) :=
  convex_saLift fun a ↦ convex_wassersteinLocalSet hℓ (hP s a) δ

/-- For `1 ≤ ℓ` and `hP : IsTransitionKernel P`, statewise compactness of
`wassersteinSSet ℓ P δ s`. -/
theorem isCompact_wassersteinSSet [Fintype S] [Fintype A] [PseudoMetricSpace S] {ℓ : ℝ}
    (hℓ : 1 ≤ ℓ) {P : S → A → S → ℝ} (hP : IsTransitionKernel P) (δ : ℝ) (s : S) :
    IsCompact (wassersteinSSet ℓ P δ s) := by
  let K : Set (A → S → S → ℝ) := {ξ | (∀ a x y, 0 ≤ ξ a x y) ∧
    (∀ a y, ∑ x, ξ a x y = P s a y) ∧
    ∑ a : A, ∑ x : S, ∑ y : S, dist x y ^ ℓ * ξ a x y ≤ (Fintype.card A : ℝ) * δ ^ ℓ}
  have hK_closed : IsClosed K := by
    have hc1 : IsClosed {ξ : A → S → S → ℝ | ∀ a x y, 0 ≤ ξ a x y} := by
      rw [show {ξ : A → S → S → ℝ | ∀ a x y, 0 ≤ ξ a x y} =
        ⋂ a, ⋂ x, ⋂ y, {ξ | 0 ≤ ξ a x y} by ext; simp]
      exact isClosed_iInter fun a ↦ isClosed_iInter fun x ↦ isClosed_iInter fun y ↦
        isClosed_le continuous_const
          ((continuous_apply y).comp ((continuous_apply x).comp (continuous_apply a)))
    have hc2 : IsClosed {ξ : A → S → S → ℝ | ∀ a y, ∑ x, ξ a x y = P s a y} := by
      rw [show {ξ : A → S → S → ℝ | ∀ a y, ∑ x, ξ a x y = P s a y} =
        ⋂ a, ⋂ y, {ξ | ∑ x, ξ a x y = P s a y} by ext; simp]
      exact isClosed_iInter fun a ↦ isClosed_iInter fun y ↦ isClosed_eq
        (continuous_finsetSum _ fun x _ ↦
          (continuous_apply y).comp ((continuous_apply x).comp (continuous_apply a)))
        continuous_const
    have hc3 : IsClosed {ξ : A → S → S → ℝ |
        ∑ a : A, ∑ x : S, ∑ y : S, dist x y ^ ℓ * ξ a x y ≤ (Fintype.card A : ℝ) * δ ^ ℓ} :=
      isClosed_le (continuous_finsetSum _ fun a _ ↦ continuous_finsetSum _ fun x _ ↦
        continuous_finsetSum _ fun y _ ↦ continuous_const.mul
          ((continuous_apply y).comp ((continuous_apply x).comp (continuous_apply a))))
        continuous_const
    exact hc1.inter (hc2.inter hc3)
  have hK_comp : IsCompact K :=
    (isCompact_univ_pi fun _ : A ↦ isCompact_univ_pi fun _ : S ↦ isCompact_univ_pi fun _ : S ↦
      isCompact_Icc (a := (0 : ℝ)) (b := 1)).of_isClosed_subset hK_closed
      fun ξ ⟨hnn, hcol, _⟩ a _ x _ y _ ↦ ⟨hnn a x y,
        (Finset.single_le_sum (fun x' _ ↦ hnn a x' y) (Finset.mem_univ x)).trans
          ((hcol a y).trans_le ((hP s a).le_one y))⟩
  let rowSumA : (A → S → S → ℝ) → (A → S → ℝ) := fun ξ a x ↦ ∑ y : S, ξ a x y
  have hrow_cont : Continuous rowSumA :=
    continuous_pi fun a ↦ continuous_pi fun x ↦ continuous_finsetSum _ fun y _ ↦
      (continuous_apply y).comp ((continuous_apply x).comp (continuous_apply a))
  have himg : wassersteinSSet ℓ P δ s = rowSumA '' K := by
    ext q_s; constructor
    · rintro ⟨hq, hsum⟩
      choose ξ hξ hpow using fun a : A ↦
        (exists_isDiscreteCoupling_wassersteinDist_rpow_eq hℓ (hq a) (hP s a)).1
      refine ⟨ξ, ⟨fun a ↦ (hξ a).nonneg, fun a ↦ (hξ a).sum_fst, ?_⟩,
        funext fun a ↦ funext ((hξ a).sum_snd)⟩
      exact (Finset.sum_congr rfl fun a _ ↦ (hpow a).symm).trans_le hsum
    · rintro ⟨ξ, ⟨hnn, hcol, hcost⟩, rfl⟩
      have hq : ∀ a : A, IsProbDist (rowSumA ξ a) := fun a ↦
        ⟨fun x ↦ Finset.sum_nonneg fun y _ ↦ hnn a x y, by
          dsimp [rowSumA]; rw [Finset.sum_comm]
          simp [hcol a, (hP s a).sum_eq_one]⟩
      refine ⟨hq, (Finset.sum_le_sum fun a _ ↦ ?_).trans hcost⟩
      exact (exists_isDiscreteCoupling_wassersteinDist_rpow_eq hℓ (hq a) (hP s a)).2 (ξ a)
        ⟨hnn a, fun _ ↦ rfl, hcol a⟩
  rw [himg]
  exact hK_comp.image hrow_cont

/-- For `1 ≤ ℓ` and `hP : IsTransitionKernel P`, statewise convexity of
`wassersteinSSet ℓ P δ s`. -/
theorem convex_wassersteinSSet [Fintype S] [Fintype A] [PseudoMetricSpace S] {ℓ : ℝ}
    (hℓ : 1 ≤ ℓ) {P : S → A → S → ℝ} (hP : IsTransitionKernel P) (δ : ℝ) (s : S) :
    Convex ℝ (wassersteinSSet ℓ P δ s) := by
  rintro q₁ ⟨hq₁, hsum₁⟩ q₂ ⟨hq₂, hsum₂⟩ c d hc hd hcd
  refine ⟨fun a ↦ convex_setOf_isProbDist (hq₁ a) (hq₂ a) hc hd hcd, ?_⟩
  have hle : ∑ a : A, wassersteinDist ℓ ((c • q₁ + d • q₂) a) (P s a) ^ ℓ ≤
      c * ∑ a : A, wassersteinDist ℓ (q₁ a) (P s a) ^ ℓ +
      d * ∑ a : A, wassersteinDist ℓ (q₂ a) (P s a) ^ ℓ := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun a _ ↦
      wasserstein_rpow_combo_le hℓ (hP s a) (hq₁ a) (hq₂ a) hc hd hcd
  have hbd : c * ((Fintype.card A : ℝ) * δ ^ ℓ) + d * ((Fintype.card A : ℝ) * δ ^ ℓ) =
      (Fintype.card A : ℝ) * δ ^ ℓ := by rw [← add_mul, hcd, one_mul]
  linarith [mul_le_mul_of_nonneg_left hsum₁ hc, mul_le_mul_of_nonneg_left hsum₂ hd]

/-- Unified statewise compactness across all eight divergence- and metric-based SA- and
S-rectangular uncertainty sets under `IsDivergenceUncertainty` or `IsMetricUncertainty`. -/
theorem isCompact_of_divergence_or_metric [Fintype S] [Fintype A]
    {P P' : S → A → S → ℝ} {hP : IsTransitionKernel P} (hP' : IsTransitionKernel P')
    {δ : ℝ} {U_map : (S → A → S → ℝ) → S → Set (A → S → ℝ)}
    (hU : IsDivergenceUncertainty P hP δ U_map ∨ IsMetricUncertainty δ U_map) :
    ∀ s, IsCompact (U_map P' s) := by
  rw [isDivergenceUncertainty_iff, isMetricUncertainty_iff] at hU
  rcases hU with ⟨-, -, hcases⟩ | ⟨-, hcases⟩
  · rcases hcases with ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨k, hk, rfl, -⟩ | ⟨k, hk, rfl, -⟩
    · exact isCompact_klSASet P' δ
    · exact isCompact_klSSet P' δ
    · exact isCompact_fkSASet hk P' δ
    · exact isCompact_fkSSet hk P' δ
  · rcases hcases with rfl | rfl | ⟨ms, ℓ, hℓ, rfl | rfl⟩
    · exact isCompact_tvSASet P' δ
    · exact isCompact_tvSSet P' δ
    · exact @isCompact_wassersteinSASet S A _ ms.toPseudoMetricSpace ℓ hℓ P' hP' δ
    · exact @isCompact_wassersteinSSet S A _ _ ms.toPseudoMetricSpace ℓ hℓ P' hP' δ

/-- Unified statewise convexity across all eight divergence- and metric-based SA- and
S-rectangular uncertainty sets under `IsDivergenceUncertainty` or `IsMetricUncertainty`. -/
theorem convex_of_divergence_or_metric [Fintype S] [Fintype A]
    {P P' : S → A → S → ℝ} {hP : IsTransitionKernel P} (hP' : IsTransitionKernel P')
    {δ : ℝ} {U_map : (S → A → S → ℝ) → S → Set (A → S → ℝ)}
    (hU : IsDivergenceUncertainty P hP δ U_map ∨ IsMetricUncertainty δ U_map) :
    ∀ s, Convex ℝ (U_map P' s) := by
  rw [isDivergenceUncertainty_iff, isMetricUncertainty_iff] at hU
  rcases hU with ⟨-, -, hcases⟩ | ⟨-, hcases⟩
  · rcases hcases with ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨k, hk, rfl, -⟩ | ⟨k, hk, rfl, -⟩
    · exact convex_klSASet P' δ
    · exact convex_klSSet P' δ
    · exact convex_fkSASet hk P' δ
    · exact convex_fkSSet hk P' δ
  · rcases hcases with rfl | rfl | ⟨ms, ℓ, hℓ, rfl | rfl⟩
    · exact convex_tvSASet P' δ
    · exact convex_tvSSet P' δ
    · exact @convex_wassersteinSASet S A _ ms.toPseudoMetricSpace ℓ hℓ P' hP' δ
    · exact @convex_wassersteinSSet S A _ _ ms.toPseudoMetricSpace ℓ hℓ P' hP' δ

end CompactnessAndConvexity

/-! ### 2. Proposition 1: Constant-Gain Bellman Existence under Divergence Uncertainty -/

section DivergenceConstantGain

variable {S A : Type*}

/-- **Proposition 1** (`arXiv:2609.32727v1`,
`SRectangularAndSARectangularDR_AMDP.tex` lines 73–81, proof in `BasicProperties.tex` lines
563–610): under Assumption 1 (`IsDivergenceUncertainty`) and bounded rewards `r ∈ [0, 1]`, the
optimal average-reward Bellman equation admits a constant-gain solution `(u_star, g_star)` with
`g_star ∈ [0, 1]`, and the constant gain `g_star` is unique across all solutions. -/
theorem prop_divergence_constant_gain [Fintype S] [Nonempty S] [Fintype A] [Nonempty A]
    {P : S → A → S → ℝ} {hP : IsTransitionKernel P} {δ : ℝ}
    {U_map : (S → A → S → ℝ) → S → Set (A → S → ℝ)}
    (hDiv : IsDivergenceUncertainty P hP δ U_map)
    {r : S → A → S → ℝ} (hr : IsRewardBounded r) :
    ∃ (u_star : S → ℝ) (g_star : ℝ), g_star ∈ Set.Icc 0 1 ∧
      IsConstantGainSolution (U_map P) r u_star g_star ∧
      ∀ u' g', IsConstantGainSolution (U_map P) r u' g' → g' = g_star := by
  have hState := isStateUncertaintySet_of_divergence_or_metric hP (Or.inl hDiv)
  have hAdv := lem_adversarial_weak_communication hDiv
  have hComp := isCompact_of_divergence_or_metric hP (Or.inl hDiv)
  have hConv := convex_of_divergence_or_metric hP (Or.inl hDiv)
  obtain ⟨u_star, g_star, hg_mem, hIS⟩ :=
    lem_inf_sup_constant_gain_existence hState hAdv hComp hr
  have hSol : IsConstantGainSolution (U_map P) r u_star g_star :=
    lem_inf_sup_to_optimal_bellman hState hConv hIS
  exact ⟨u_star, g_star, hg_mem, hSol, fun _ _ h' ↦ lem_constant_gain_uniqueness hState h' hSol⟩

end DivergenceConstantGain

/-! ### 3. Vanishing-Discount Limit and Proposition 2 (Metric Uncertainty) -/

section MetricConstantGain

variable {S A : Type*}

private lemma bddBelow_stateExpect_cg [Fintype S] [Fintype A] {P_set : S → Set (A → S → ℝ)}
    (hState : IsStateUncertaintySet P_set) (r : S → A → S → ℝ) (γ : ℝ) {φ : A → ℝ}
    (hφ : IsProbDist φ) (v : S → ℝ) (s : S) :
    BddBelow ((fun q_s : A → S → ℝ ↦
      ∑ a : A, φ a * expect (q_s a) (stagePayoff r γ v s a)) '' P_set s) := by
  refine ⟨-∑ a : A, φ a * ‖stagePayoff r γ v s a‖, ?_⟩
  rintro _ ⟨q_s, hq, rfl⟩
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_le_sum fun a _ ↦ ?_
  have habs := abs_expect_le_norm (hState.isProbDist hq a) (stagePayoff r γ v s a)
  linarith [mul_le_mul_of_nonneg_left (neg_le.mp ((neg_le_abs _).trans habs)) (hφ.nonneg a)]

private lemma optDiscBellmanOp_eq_optAvgBellmanOp_smul [Fintype S] [Fintype A]
    (P_set : S → Set (A → S → ℝ)) (r : S → A → S → ℝ) (γ : ℝ) (v : S → ℝ) :
    optDiscBellmanOp P_set r γ v = optAvgBellmanOp P_set r (γ • v) := by
  rw [optAvgBellmanOp_eq_optDiscBellmanOp_one]
  ext s
  have hpay : ∀ a : A, stagePayoff r γ v s a = stagePayoff r 1 (γ • v) s a := fun a ↦ by
    ext x; simp [stagePayoff_apply]
  simp_rw [optDiscBellmanOp_apply, hpay]

private lemma optDiscValue_mem_Icc [Fintype S] [Fintype A] [Nonempty A]
    {P_set : S → Set (A → S → ℝ)} (hState : IsStateUncertaintySet P_set)
    {r : S → A → S → ℝ} (hr : IsRewardBounded r) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (s : S) : optDiscValue P_set r γ s ∈ Set.Icc 0 (1 - γ)⁻¹ := by
  have h1γ : 0 < 1 - γ := sub_pos.mpr hγ₁
  have h0_le : (0 : S → ℝ) ≤ optDiscBellmanOp P_set r γ 0 := fun x ↦ by
    obtain ⟨a₀⟩ := ‹Nonempty A›
    have hπ₀ := isStationaryPolicy_detPolicy (fun _ : S ↦ a₀)
    refine le_trans ?_ (sPolicyBellmanOp_le_optDiscBellmanOp hState r γ hπ₀ 0 x)
    refine le_csInf ((hState.nonempty x).image _) ?_
    rintro _ ⟨q_s, hq, rfl⟩
    refine Finset.sum_nonneg fun a _ ↦ mul_nonneg ((hπ₀ x).nonneg a) ?_
    exact Finset.sum_nonneg fun y _ ↦ mul_nonneg ((hState.isProbDist hq a).nonneg y)
      (by simp only [stagePayoff_apply, Pi.zero_apply, mul_zero, add_zero]; exact hr.nonneg x a y)
  have hub_le : optDiscBellmanOp P_set r γ (Function.const S (1 - γ)⁻¹) ≤
      Function.const S (1 - γ)⁻¹ := fun x ↦ by
    have hne : ({φ : A → ℝ | IsProbDist φ}).Nonempty := ⟨_, isStationaryPolicy_unifPolicy x⟩
    refine csSup_le (hne.image _) ?_
    rintro _ ⟨φ, hφ, rfl⟩
    obtain ⟨q₀, hq₀⟩ := hState.nonempty x
    refine (csInf_le (bddBelow_stateExpect_cg hState r γ hφ _ x) ⟨q₀, hq₀, rfl⟩).trans ?_
    have hexp : ∀ a : A, expect (q₀ a) (stagePayoff r γ (Function.const S (1 - γ)⁻¹) x a) ≤
        (1 - γ)⁻¹ := fun a ↦ by
      have hid : 1 + γ * (1 - γ)⁻¹ = (1 - γ)⁻¹ := by field_simp [h1γ.ne']; ring
      refine (expect_mono (hState.isProbDist hq₀ a).nonneg fun y : S ↦ ?_).trans_eq
        (expect_const (hState.isProbDist hq₀ a) (1 - γ)⁻¹)
      simp only [stagePayoff_apply, Function.const_apply]
      linarith [hr.le_one x a y]
    calc
      ∑ a : A, φ a * expect (q₀ a) (stagePayoff r γ (Function.const S (1 - γ)⁻¹) x a)
        ≤ ∑ a : A, φ a * (1 - γ)⁻¹ :=
          Finset.sum_le_sum fun a _ ↦ mul_le_mul_of_nonneg_left (hexp a) (hφ.nonneg a)
      _ = (1 - γ)⁻¹ := by rw [← Finset.sum_mul, hφ.sum_eq_one, one_mul]
  exact ⟨le_optDiscValue_of_le_optDiscBellmanOp hState r hγ₀ hγ₁ h0_le s,
    optDiscValue_le_of_optDiscBellmanOp_le hState r hγ₀ hγ₁ hub_le s⟩

/-- Vanishing-discount subsequence limit (`BasicProperties.tex`, lines 704–761): if the optimal
discounted values `optDiscValue P_set r γ` have uniformly bounded span `≤ B` across `γ ∈ (0, 1)`,
then `IsConstantGainSolution P_set r u_star g_star` admits a solution `(u_star, g_star)` with
`g_star ∈ [0, 1]` and `spanNorm u_star ≤ B`. -/
theorem exists_constantGainSolution_of_uniform_disc_span_bound
    [Fintype S] [Nonempty S] [Fintype A] [Nonempty A]
    {P_set : S → Set (A → S → ℝ)} (hState : IsStateUncertaintySet P_set)
    {r : S → A → S → ℝ} (hr : IsRewardBounded r) {B : ℝ}
    (hB : ∀ γ : ℝ, 0 < γ → γ < 1 → spanNorm (optDiscValue P_set r γ) ≤ B) :
    ∃ (u_star : S → ℝ) (g_star : ℝ), g_star ∈ Set.Icc 0 1 ∧
      IsConstantGainSolution P_set r u_star g_star ∧ spanNorm u_star ≤ B := by
  obtain ⟨s₀⟩ := ‹Nonempty S›
  let γ_seq : ℕ → ℝ := fun m ↦ 1 - ((m : ℝ) + 2)⁻¹
  have hγ_pos : ∀ m, 0 < γ_seq m := fun m ↦ by
    linarith [inv_lt_one_of_one_lt₀ (by linarith [Nat.cast_nonneg (α := ℝ) m] : 1 < (m : ℝ) + 2)]
  have hγ_lt : ∀ m, γ_seq m < 1 := fun m ↦ by
    linarith [inv_pos.mpr (by linarith [Nat.cast_nonneg (α := ℝ) m] : 0 < (m : ℝ) + 2)]
  have hγ_tendsto : Tendsto γ_seq atTop (𝓝 1) := by
    simpa [γ_seq] using tendsto_const_nhds.sub (tendsto_inv_atTop_zero.comp
      (tendsto_atTop_add_const_right atTop (2 : ℝ) tendsto_natCast_atTop_atTop))
  let v_seq : ℕ → S → ℝ := fun m ↦ optDiscValue P_set r (γ_seq m)
  let h_seq : ℕ → S → ℝ := fun m ↦ v_seq m - Function.const S (v_seq m s₀)
  let g_seq : ℕ → ℝ := fun m ↦ (1 - γ_seq m) * v_seq m s₀
  let K_box : Set ((S → ℝ) × ℝ) :=
    (Set.univ.pi fun _ : S ↦ Set.Icc (-B) B) ×ˢ Set.Icc (0 : ℝ) 1
  have hK_comp : IsCompact K_box := (isCompact_univ_pi fun _ ↦ isCompact_Icc).prod isCompact_Icc
  have hmem_K : ∀ m : ℕ, (h_seq m, g_seq m) ∈ K_box := fun m ↦ by
    have hsp := hB (γ_seq m) (hγ_pos m) (hγ_lt m)
    have hbds := optDiscValue_mem_Icc hState hr (hγ_pos m).le (hγ_lt m) s₀
    have h1γ : 0 < 1 - γ_seq m := sub_pos.mpr (hγ_lt m)
    exact ⟨fun s _ ↦ ⟨by simp [h_seq]; linarith [sub_le_spanNorm (v_seq m) s₀ s],
      by simp [h_seq]; linarith [sub_le_spanNorm (v_seq m) s s₀]⟩,
      ⟨mul_nonneg h1γ.le hbds.1,
        (mul_le_mul_of_nonneg_left hbds.2 h1γ.le).trans_eq (mul_inv_cancel₀ h1γ.ne')⟩⟩
  obtain ⟨⟨u_star, g_star⟩, hlim_mem, φ, hφ_mono, hφ_conv⟩ :=
    hK_comp.tendsto_subseq (x := fun m ↦ (h_seq m, g_seq m)) hmem_K
  have hh_conv : Tendsto (h_seq ∘ φ) atTop (𝓝 u_star) := (continuous_fst.tendsto _).comp hφ_conv
  have hg_conv : Tendsto (g_seq ∘ φ) atTop (𝓝 g_star) := (continuous_snd.tendsto _).comp hφ_conv
  have hγh_conv : Tendsto (fun m ↦ γ_seq (φ m) • h_seq (φ m)) atTop (𝓝 u_star) := by
    simpa using (hγ_tendsto.comp hφ_mono.tendsto_atTop).smul hh_conv
  have hbell_m : ∀ m : ℕ,
      optAvgBellmanOp P_set r (γ_seq m • h_seq m) = h_seq m + Function.const S (g_seq m) :=
    fun m ↦ by
      have hv_decomp : γ_seq m • v_seq m =
          γ_seq m • h_seq m + Function.const S (γ_seq m * v_seq m s₀) := by
        ext s; simp [h_seq, mul_sub]
      have hfix := optDiscBellmanOp_optDiscValue hState r (hγ_pos m).le (hγ_lt m)
      rw [optDiscBellmanOp_eq_optAvgBellmanOp_smul, hv_decomp,
        optAvgBellmanOp_add_const hState r] at hfix
      ext s
      have hs := congr_fun hfix s
      simp only [v_seq, h_seq, g_seq, Pi.add_apply, Pi.sub_apply, Function.const_apply] at hs ⊢
      linarith
  have hop_conv : Tendsto (fun m ↦ optAvgBellmanOp P_set r (γ_seq (φ m) • h_seq (φ m)))
      atTop (𝓝 (optAvgBellmanOp P_set r u_star)) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun m ↦ ?_)
      (tendsto_iff_norm_sub_tendsto_zero.mp hγh_conv)
    rw [optAvgBellmanOp_eq_optDiscBellmanOp_one, optAvgBellmanOp_eq_optDiscBellmanOp_one]
    simpa using norm_optDiscBellmanOp_sub_le hState r zero_le_one (γ_seq (φ m) • h_seq (φ m)) u_star
  have hrhs_conv : Tendsto (fun m ↦ h_seq (φ m) + Function.const S (g_seq (φ m)))
      atTop (𝓝 (u_star + Function.const S g_star)) := by
    have hc : Tendsto (fun m ↦ Function.const S (g_seq (φ m))) atTop
        (𝓝 (Function.const S g_star)) :=
      tendsto_pi_nhds.mpr fun _ ↦ hg_conv
    exact hh_conv.add hc
  have hSol : IsConstantGainSolution P_set r u_star g_star := by
    rw [isConstantGainSolution_iff]
    have heq_seq : (fun m ↦ optAvgBellmanOp P_set r (γ_seq (φ m) • h_seq (φ m))) =
        fun m ↦ h_seq (φ m) + Function.const S (g_seq (φ m)) := funext fun m ↦ hbell_m (φ m)
    exact tendsto_nhds_unique hop_conv (heq_seq ▸ hrhs_conv)
  have hspan_le : spanNorm u_star ≤ B := by
    rw [spanNorm_le_iff]
    intro s s'
    have hdiff_conv : Tendsto (fun m ↦ h_seq (φ m) s - h_seq (φ m) s')
        atTop (𝓝 (u_star s - u_star s')) :=
      (((continuous_apply s).tendsto _).comp hh_conv).sub
        (((continuous_apply s').tendsto _).comp hh_conv)
    refine le_of_tendsto hdiff_conv (Eventually.of_forall fun m ↦ ?_)
    have hsp := hB (γ_seq (φ m)) (hγ_pos (φ m)) (hγ_lt (φ m))
    simpa [h_seq] using (sub_le_spanNorm (v_seq (φ m)) s s').trans hsp
  exact ⟨u_star, g_star, hlim_mem.2, hSol, hspan_le⟩

private lemma spanNorm_optDiscValue_le_of_minorization
    [Fintype S] [Nonempty S] [Fintype A] [Nonempty A]
    {P_set : S → Set (A → S → ℝ)} (hState : IsStateUncertaintySet P_set)
    {r : S → A → S → ℝ} (hr : IsRewardBounded r)
    {Q_bar : S → A → S → ℝ} (hQ_mem : inUncertaintySet P_set Q_bar)
    {q_wedge : ℝ} (hqw_pos : 0 < q_wedge) (hqw_lb : ∀ s a s', q_wedge ≤ Q_bar s a s')
    {γ : ℝ} (hγ₀ : 0 < γ) (hγ₁ : γ < 1) :
    spanNorm (optDiscValue P_set r γ) ≤ 1 / q_wedge := by
  obtain ⟨s₀⟩ := ‹Nonempty S›
  obtain ⟨a₀⟩ := ‹Nonempty A›
  have hqw_le1 : q_wedge ≤ 1 :=
    (hqw_lb s₀ a₀ s₀).trans ((hState.isProbDist (hQ_mem s₀) a₀).le_one s₀)
  let v := optDiscValue P_set r γ
  have hfix : optDiscBellmanOp P_set r γ v = v :=
    optDiscBellmanOp_optDiscValue hState r hγ₀.le hγ₁
  let M := Finset.univ.sup' Finset.univ_nonempty v
  let m := Finset.univ.inf' Finset.univ_nonempty v
  obtain ⟨s_min, -, hs_min⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty v
  have hM_ub : M ≤ 1 + γ * (M - q_wedge * spanNorm v) := by
    refine Finset.sup'_le Finset.univ_nonempty v fun s _ ↦ ?_
    rw [← congr_fun hfix s, optDiscBellmanOp_apply]
    have hne : ({φ : A → ℝ | IsProbDist φ}).Nonempty := ⟨_, isStationaryPolicy_unifPolicy s⟩
    refine csSup_le (hne.image _) ?_
    rintro _ ⟨φ, hφ, rfl⟩
    refine (csInf_le (bddBelow_stateExpect_cg hState r γ hφ v s) ⟨Q_bar s, hQ_mem s, rfl⟩).trans ?_
    have hexp_a : ∀ a : A, expect (Q_bar s a) (stagePayoff r γ v s a) ≤
        1 + γ * (M - q_wedge * spanNorm v) := fun a ↦ by
      have hq := hState.isProbDist (hQ_mem s) a
      have hv_gap : q_wedge * spanNorm v ≤ M - expect (Q_bar s a) v := by
        have h1 : M - expect (Q_bar s a) v = expect (Q_bar s a) (Function.const S M - v) := by
          rw [expect_sub, expect_const hq M]
        rw [h1, expect_def]
        calc
          q_wedge * spanNorm v
            ≤ Q_bar s a s_min * spanNorm v :=
              mul_le_mul_of_nonneg_right (hqw_lb s a s_min) (spanNorm_nonneg v)
          _ = Q_bar s a s_min * (Function.const S M - v) s_min := by
              simp [Function.const_apply, hs_min, spanNorm_def, M]
          _ ≤ ∑ x : S, Q_bar s a x * (Function.const S M - v) x :=
              Finset.single_le_sum (fun x _ ↦ mul_nonneg (hq.nonneg x)
                (sub_nonneg.mpr (Finset.le_sup' v (Finset.mem_univ x)))) (Finset.mem_univ s_min)
      have hpay_eq : stagePayoff r γ v s a = r s a + γ • v := rfl
      rw [hpay_eq, expect_add, expect_smul]
      have hr_le : expect (Q_bar s a) (r s a) ≤ 1 :=
        (expect_mono hq.nonneg (hr.le_one s a)).trans_eq (expect_const hq 1)
      have hv_le : γ * expect (Q_bar s a) v ≤ γ * (M - q_wedge * spanNorm v) :=
        mul_le_mul_of_nonneg_left (by linarith) hγ₀.le
      linarith
    calc
      ∑ a : A, φ a * expect (Q_bar s a) (stagePayoff r γ v s a)
        ≤ ∑ a : A, φ a * (1 + γ * (M - q_wedge * spanNorm v)) :=
          Finset.sum_le_sum fun a _ ↦ mul_le_mul_of_nonneg_left (hexp_a a) (hφ.nonneg a)
      _ = 1 + γ * (M - q_wedge * spanNorm v) := by rw [← Finset.sum_mul, hφ.sum_eq_one, one_mul]
  have hm_lb : γ * m ≤ m := by
    refine Finset.le_inf' Finset.univ_nonempty v fun s _ ↦ ?_
    rw [← congr_fun hfix s]
    let π₀ := detPolicy (fun _ : S ↦ a₀)
    have hπ₀ : IsStationaryPolicy π₀ := isStationaryPolicy_detPolicy (fun _ : S ↦ a₀)
    refine le_trans ?_ (sPolicyBellmanOp_le_optDiscBellmanOp hState r γ hπ₀ v s)
    refine le_csInf ((hState.nonempty s).image _) ?_
    rintro _ ⟨q_s, hq, rfl⟩
    have hexp_lb : ∀ a : A, γ * m ≤ expect (q_s a) (stagePayoff r γ v s a) := fun a ↦
      (expect_const (hState.isProbDist hq a) (γ * m)).symm.trans_le
        (expect_mono (hState.isProbDist hq a).nonneg fun x ↦ by
          simp only [Function.const_apply, stagePayoff_apply]
          linarith [hr.nonneg s a x,
            mul_le_mul_of_nonneg_left (Finset.inf'_le v (Finset.mem_univ x)) hγ₀.le])
    calc
      γ * m = ∑ a : A, π₀ s a * (γ * m) := by rw [← Finset.sum_mul, (hπ₀ s).sum_eq_one, one_mul]
      _ ≤ ∑ a : A, π₀ s a * expect (q_s a) (stagePayoff r γ v s a) :=
          Finset.sum_le_sum fun a _ ↦ mul_le_mul_of_nonneg_left (hexp_lb a) ((hπ₀ s).nonneg a)
  have hsp_eq : spanNorm v = M - m := spanNorm_def v
  have halg : γ * (M - q_wedge * spanNorm v) - γ * m = γ * ((1 - q_wedge) * spanNorm v) := by
    rw [hsp_eq]; ring
  have h1 : spanNorm v ≤ 1 + γ * ((1 - q_wedge) * spanNorm v) := by linarith
  have h2 : γ * ((1 - q_wedge) * spanNorm v) ≤ (1 - q_wedge) * spanNorm v :=
    mul_le_of_le_one_left (mul_nonneg (by linarith) (spanNorm_nonneg v)) hγ₁.le
  rw [le_div_iff₀ hqw_pos]
  linarith

/-- **Proposition 2** (`arXiv:2609.32727v1`,
`SRectangularAndSARectangularDR_AMDP.tex` lines 93–101, proof in `BasicProperties.tex` lines
612–765): under Assumption 2 (`IsMetricUncertainty`) and bounded rewards `r ∈ [0, 1]`, the optimal
average-reward Bellman equation admits a constant-gain solution `(u_star, g_star)` with
`g_star ∈ [0, 1]`, and the constant gain `g_star` is unique across all solutions. -/
theorem prop_metric_constant_gain [Fintype S] [Nonempty S] [Fintype A] [Nonempty A]
    {P : S → A → S → ℝ} (hP : IsTransitionKernel P) {δ : ℝ}
    {U_map : (S → A → S → ℝ) → S → Set (A → S → ℝ)}
    (hMet : IsMetricUncertainty δ U_map)
    {r : S → A → S → ℝ} (hr : IsRewardBounded r) :
    ∃ (u_star : S → ℝ) (g_star : ℝ), g_star ∈ Set.Icc 0 1 ∧
      IsConstantGainSolution (U_map P) r u_star g_star ∧
      ∀ u' g', IsConstantGainSolution (U_map P) r u' g' → g' = g_star := by
  have hState := isStateUncertaintySet_of_divergence_or_metric (P := P) (hP := hP) hP (Or.inr hMet)
  let ν : S → ℝ := fun _ ↦ (Fintype.card S : ℝ)⁻¹
  have hcardS : 0 < (Fintype.card S : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hν : IsProbDist ν := ⟨fun _ ↦ inv_nonneg.mpr hcardS.le, by
    simp [ν, Finset.sum_const, nsmul_eq_mul]⟩
  let Q_mix : ℝ → S → A → S → ℝ := fun ε s a s' ↦ (1 - ε) * P s a s' + ε * ν s'
  have hQ_prob : ∀ {ε : ℝ}, 0 ≤ ε → ε ≤ 1 → ∀ s a, IsProbDist (Q_mix ε s a) :=
    fun {ε} hε₀ hε₁ s a ↦ convex_setOf_isProbDist (hP s a) hν (by linarith) hε₀ (by ring)
  have hex_minor : ∃ (Q_bar : S → A → S → ℝ) (q_wedge : ℝ),
      inUncertaintySet (U_map P) Q_bar ∧ 0 < q_wedge ∧ ∀ s a s', q_wedge ≤ Q_bar s a s' := by
    obtain ⟨hδ, hcases⟩ := isMetricUncertainty_iff.mp hMet
    rcases hcases with rfl | rfl | ⟨ms, ℓ, hℓ, hWcases⟩
    · let ε := min (1 / 2 : ℝ) δ
      have hε_pos : 0 < ε := lt_min (by norm_num) hδ
      have hε_le1 : ε ≤ 1 := (min_le_left _ _).trans (by norm_num)
      refine ⟨Q_mix ε, ε * (Fintype.card S : ℝ)⁻¹, fun s a ↦ ⟨hQ_prob hε_pos.le hε_le1 s a, ?_⟩,
        mul_pos hε_pos (inv_pos.mpr hcardS), fun s a s' ↦ ?_⟩
      · have htv : finTvDist (Q_mix ε s a) (P s a) ≤ ε := by
          rw [finTvDist_apply]
          have hdiff : ∀ x : S, |Q_mix ε s a x - P s a x| ≤ ε * (ν x + P s a x) := fun x ↦ by
            have hid : Q_mix ε s a x - P s a x = ε * (ν x - P s a x) := by dsimp [Q_mix]; ring
            rw [hid, abs_mul, abs_of_pos hε_pos]
            refine mul_le_mul_of_nonneg_left ?_ hε_pos.le
            exact (abs_sub _ _).trans_eq
              (by rw [abs_of_nonneg (hν.nonneg x), abs_of_nonneg ((hP s a).nonneg x)])
          have hsum : ∑ x : S, |Q_mix ε s a x - P s a x| ≤ 2 * ε := by
            calc
              ∑ x : S, |Q_mix ε s a x - P s a x|
                ≤ ∑ x : S, ε * (ν x + P s a x) := Finset.sum_le_sum fun x _ ↦ hdiff x
              _ = ε * (∑ x : S, ν x + ∑ x : S, P s a x) := by
                  rw [← Finset.mul_sum, Finset.sum_add_distrib]
              _ = 2 * ε := by rw [hν.sum_eq_one, (hP s a).sum_eq_one]; ring
          linarith
        exact htv.trans (min_le_right _ _)
      · dsimp [Q_mix, ν]
        linarith [mul_nonneg (sub_nonneg.mpr hε_le1) ((hP s a).nonneg s')]
    · let ε := min (1 / 2 : ℝ) δ
      have hε_pos : 0 < ε := lt_min (by norm_num) hδ
      have hε_le1 : ε ≤ 1 := (min_le_left _ _).trans (by norm_num)
      refine ⟨Q_mix ε, ε * (Fintype.card S : ℝ)⁻¹, fun s ↦ ⟨fun a ↦ hQ_prob hε_pos.le hε_le1 s a,
        ?_⟩, mul_pos hε_pos (inv_pos.mpr hcardS), fun s a s' ↦ ?_⟩
      · have htv : ∀ a : A, finTvDist (Q_mix ε s a) (P s a) ≤ δ := fun a ↦ by
          rw [finTvDist_apply]
          have hsum : ∑ x : S, |Q_mix ε s a x - P s a x| ≤ 2 * ε := by
            calc
              ∑ x : S, |Q_mix ε s a x - P s a x|
                ≤ ∑ x : S, ε * (ν x + P s a x) := Finset.sum_le_sum fun x _ ↦ by
                  have hid : Q_mix ε s a x - P s a x = ε * (ν x - P s a x) := by
                    dsimp [Q_mix]; ring
                  rw [hid, abs_mul, abs_of_pos hε_pos]
                  exact mul_le_mul_of_nonneg_left ((abs_sub _ _).trans_eq
                    (by rw [abs_of_nonneg (hν.nonneg x), abs_of_nonneg ((hP s a).nonneg x)]))
                    hε_pos.le
              _ = 2 * ε := by
                  rw [← Finset.mul_sum, Finset.sum_add_distrib, hν.sum_eq_one,
                    (hP s a).sum_eq_one]; ring
          exact (by linarith : (1 / 2 : ℝ) * ∑ x : S, |Q_mix ε s a x - P s a x| ≤ ε).trans
            (min_le_right _ _)
        calc
          ∑ a : A, finTvDist (Q_mix ε s a) (P s a) ≤ ∑ _ : A, δ :=
            Finset.sum_le_sum fun a _ ↦ htv a
          _ = (Fintype.card A : ℝ) * δ := by simp [Finset.sum_const, nsmul_eq_mul]
      · dsimp [Q_mix, ν]
        linarith [mul_nonneg (sub_nonneg.mpr hε_le1) ((hP s a).nonneg s')]
    · classical
      let _ : MetricSpace S := ms
      have hℓ_pos : 0 < ℓ := by linarith
      let D : ℝ := Finset.univ.sup' Finset.univ_nonempty (fun xy : S × S ↦ dist xy.1 xy.2 ^ ℓ)
      have hD_nn : 0 ≤ D := (Real.rpow_nonneg dist_nonneg ℓ).trans
        (Finset.le_sup' (fun xy : S × S ↦ dist xy.1 xy.2 ^ ℓ)
          (Finset.mem_univ (Classical.arbitrary S, Classical.arbitrary S)))
      let ε := min (1 / 2 : ℝ) (δ ^ ℓ / (D + 1))
      have hε_pos : 0 < ε := lt_min (by norm_num) (div_pos (Real.rpow_pos_of_pos hδ ℓ)
        (by linarith))
      have hε_le1 : ε ≤ 1 := (min_le_left _ _).trans (by norm_num)
      have hw_pow_le : ∀ s a, wassersteinDist ℓ (Q_mix ε s a) (P s a) ^ ℓ ≤ δ ^ ℓ := fun s a ↦ by
        let ξ₀ : S → S → ℝ := fun x y ↦
          (1 - ε) * (if x = y then P s a x else 0) + ε * (ν x * P s a y)
        have hξ₀ : IsDiscreteCoupling (Q_mix ε s a) (P s a) ξ₀ := by
          rw [isDiscreteCoupling_iff]
          refine ⟨fun x y ↦ add_nonneg (mul_nonneg (by linarith)
            (by split_ifs <;> [exact (hP s a).nonneg x; exact le_rfl]))
            (mul_nonneg hε_pos.le (mul_nonneg (hν.nonneg x) ((hP s a).nonneg y))),
            fun x ↦ ?_, fun y ↦ ?_⟩
          · simp only [ξ₀, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_ite_eq,
              Finset.mem_univ, ↓reduceIte, hP s a |>.sum_eq_one, mul_one]; rfl
          · simp only [ξ₀, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_ite_eq',
              Finset.mem_univ, ↓reduceIte, ← Finset.sum_mul, hν.sum_eq_one, one_mul]
            ring
        have hcost_le : ∑ x : S, ∑ y : S, dist x y ^ ℓ * ξ₀ x y ≤ δ ^ ℓ := by
          have hdiag0 : ∀ x y : S, dist x y ^ ℓ * ((1 - ε) * if x = y then P s a x else 0) = 0 :=
            fun x y ↦ by
              rcases eq_or_ne x y with rfl | hne
              · simp [Real.zero_rpow hℓ_pos.ne']
              · simp [hne]
          have h1 : (∑ x : S, ∑ y : S, dist x y ^ ℓ * ξ₀ x y) =
              ε * ∑ x : S, ∑ y : S, dist x y ^ ℓ * (ν x * P s a y) := by
            simp only [ξ₀, mul_add, hdiag0, zero_add, Finset.mul_sum]
            exact Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦ by ring
          have h2 : ∑ x : S, ∑ y : S, dist x y ^ ℓ * (ν x * P s a y) ≤ D := by
            calc
              ∑ x : S, ∑ y : S, dist x y ^ ℓ * (ν x * P s a y)
                ≤ ∑ x : S, ∑ y : S, D * (ν x * P s a y) := Finset.sum_le_sum fun x _ ↦
                  Finset.sum_le_sum fun y _ ↦ mul_le_mul_of_nonneg_right
                    (Finset.le_sup' (fun xy : S × S ↦ dist xy.1 xy.2 ^ ℓ) (Finset.mem_univ (x, y)))
                    (mul_nonneg (hν.nonneg x) ((hP s a).nonneg y))
              _ = D := by
                  simp_rw [← Finset.mul_sum, (hP s a).sum_eq_one, mul_one, hν.sum_eq_one, mul_one]
          have hεD : ε * D ≤ δ ^ ℓ := by
            calc
              ε * D ≤ (δ ^ ℓ / (D + 1)) * (D + 1) :=
                mul_le_mul (min_le_right _ _) (by linarith) hD_nn
                  (div_nonneg (Real.rpow_nonneg hδ.le ℓ) (by linarith))
              _ = δ ^ ℓ := div_mul_cancel₀ _ (by linarith)
          rw [h1]
          exact (mul_le_mul_of_nonneg_left h2 hε_pos.le).trans hεD
        exact ((exists_isDiscreteCoupling_wassersteinDist_rpow_eq hℓ
          (hQ_prob hε_pos.le hε_le1 s a) (hP s a)).2 ξ₀ hξ₀).trans hcost_le
      rcases hWcases with rfl | rfl
      · refine ⟨Q_mix ε, ε * (Fintype.card S : ℝ)⁻¹, fun s a ↦ ⟨hQ_prob hε_pos.le hε_le1 s a, ?_⟩,
          mul_pos hε_pos (inv_pos.mpr hcardS), fun s a s' ↦ ?_⟩
        · exact (Real.rpow_le_rpow_iff (wassersteinDist_nonneg_local ℓ _ _) hδ.le hℓ_pos).mp
            (hw_pow_le s a)
        · dsimp [Q_mix, ν]
          linarith [mul_nonneg (sub_nonneg.mpr hε_le1) ((hP s a).nonneg s')]
      · refine ⟨Q_mix ε, ε * (Fintype.card S : ℝ)⁻¹, fun s ↦ ⟨fun a ↦
          hQ_prob hε_pos.le hε_le1 s a, ?_⟩, mul_pos hε_pos (inv_pos.mpr hcardS), fun s a s' ↦ ?_⟩
        · calc
            ∑ a : A, wassersteinDist ℓ (Q_mix ε s a) (P s a) ^ ℓ ≤ ∑ _ : A, δ ^ ℓ :=
              Finset.sum_le_sum fun a _ ↦ hw_pow_le s a
            _ = (Fintype.card A : ℝ) * δ ^ ℓ := by simp [Finset.sum_const, nsmul_eq_mul]
        · dsimp [Q_mix, ν]
          linarith [mul_nonneg (sub_nonneg.mpr hε_le1) ((hP s a).nonneg s')]
  obtain ⟨Q_bar, q_wedge, hQ_mem, hqw_pos, hqw_lb⟩ := hex_minor
  obtain ⟨u_star, g_star, hg_mem, hSol, -⟩ :=
    exists_constantGainSolution_of_uniform_disc_span_bound hState hr
      (B := 1 / q_wedge) fun γ hγ₀ hγ₁ ↦
        spanNorm_optDiscValue_le_of_minorization hState hr hQ_mem hqw_pos hqw_lb hγ₀ hγ₁
  exact ⟨u_star, g_star, hg_mem, hSol, fun _ _ h' ↦ lem_constant_gain_uniqueness hState h' hSol⟩

end MetricConstantGain

end Papers.arxiv_2609_32727
