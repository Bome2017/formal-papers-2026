module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ottavio Khalifa, "Consistency of Optimal
   Matching-based Clustering for Mixtures of Markov Chains", arXiv:2609.21985 (v1),
   https://arxiv.org/abs/2609.21985. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_21985.CouplingBiasRate
public import Mathlib.Analysis.Subadditive

import Mathlib.Analysis.Complex.ExponentialBounds
import TauCeti.Probability.MarkovChain.Stationary

/-!
# Stationary Score Limit and Maximum Fluctuation Bound for HMMs

This module establishes:
1. Rectangular antidiagonal block comparison for `sliceScoreOM` under stationary independent copies
   of an HMM (`lem:OM-score-properties` (v), `\eqref{eq:OM-rectangular-block}`).
2. Superadditive convergence of `stationaryMeanScoreOM` to the Fekete limit
   `stationaryScoreLimit` (`\lambda_s`).
3. Maximal fluctuation bound for `sliceScoreOM` over all subrectangles of bounded total length via
   Paulin HMM concentration (`expected_max_slice_sub_expect_le`).

## Main declarations

- `expectation_sliceScoreOM_le_half_stationary`,
  `expectation_sliceScoreOM_le_half_stationary_hmm`: rectangular block comparison for stationary
  independent copies of a process and its HMM specialization (`lem:OM-score-properties` (v)).
- `stationaryMeanScoreOM`, `stationaryScoreLimit`, `tendsto_stationaryMeanScoreOM_div`,
  `stationaryMeanScoreOM_div_le_limit`: stationary mean alignment score and Fekete limit
  `\lambda_s`.
- `integrable_sliceScoreOM_stationary`, `expected_max_slice_sub_expect_le`: integrability of slice
  scores and expected supremum fluctuation bound over bounded-sum subrectangles.

## Source correspondence

- `main.tex` (Section 2.3 and Section 6.1):
  - `lem:OM-score-properties` (v), `\eqref{eq:OM-rectangular-block}`:
    `expectation_sliceScoreOM_le_half_stationary`,
    `expectation_sliceScoreOM_le_half_stationary_hmm`.
  - `prop:diagonal-rate` Fekete limit and maximal fluctuation lemma: `stationaryScoreLimit`,
    `expected_max_slice_sub_expect_le`.

-/

@[expose] public section

open Filter Function MeasureTheory ProbabilityTheory Set TauCeti.Probability
open scoped BigOperators ENNReal Kronecker Matrix NNReal Topology

namespace Papers.arxiv_2609_21985

/-! ### 1. Rectangular Block Comparison and Stationary Limit -/

section StationaryScoreLimit

private lemma prodMap_iterate_eq {X Y : Type*} (T : X → X) (S : Y → Y) (n : ℕ) :
    (Prod.map T S)^[n] = Prod.map (T^[n]) (S^[n]) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ', ih, Function.iterate_succ', Function.iterate_succ',
      Prod.map_comp_map]

private lemma hmmObs_prodMap_shift {Z U Alpha : Type*} (φ : Z × U → Alpha) (k t : ℕ)
    (ω : (ℕ → Z) × (ℕ → U)) :
    hmmObs φ ((Prod.map (TauCeti.Probability.shift Z) (TauCeti.Probability.shift U))^[k] ω) t =
      hmmObs φ ω (k + t) := by
  rw [prodMap_iterate_eq, Prod.map_apply, hmmObs_apply, hmmObs_apply]
  dsimp only
  rw [shift_iterate_apply, shift_iterate_apply, Nat.add_comm k t]

private lemma scoreOM_fin_congr {Alpha : Type*} (cSub : Alpha → Alpha → ℝ) (δ : Alpha → ℝ)
    {p p' q q' : ℕ} (hp : p = p') (hq : q = q')
    {x : Fin p → Alpha} {x' : Fin p' → Alpha} {y : Fin q → Alpha} {y' : Fin q' → Alpha}
    (hx : ∀ i : Fin p, x i = x' ⟨i.1, hp ▸ i.2⟩)
    (hy : ∀ j : Fin q, y j = y' ⟨j.1, hq ▸ j.2⟩) :
    scoreOM cSub δ x y = scoreOM cSub δ x' y' := by
  subst hp hq; congr 1 <;> ext idx <;> [exact hx idx; exact hy idx]

private lemma sliceScoreOM_shift_seq_eq {Alpha : Type*}
    (cSub : Alpha → Alpha → ℝ) (δ : Alpha → ℝ) (k₁ k₂ l₁ l₂ : ℕ)
    (ω : (ℕ → Alpha) × (ℕ → Alpha)) :
    sliceScoreOM cSub δ ω.1 ω.2 k₁ (k₁ + l₁) k₂ (k₂ + l₂) =
      sliceScoreOM cSub δ ((TauCeti.Probability.shift Alpha)^[k₁] ω.1)
        ((TauCeti.Probability.shift Alpha)^[k₂] ω.2) 0 l₁ 0 l₂ := by
  simp only [sliceScoreOM_zero]
  rw [sliceScoreOM_def]
  exact scoreOM_fin_congr cSub δ (Nat.add_sub_cancel_left k₁ l₁) (Nat.add_sub_cancel_left k₂ l₂)
    (fun i ↦ by rw [shift_iterate_apply, Nat.add_comm k₁ i.1])
    (fun j ↦ by rw [shift_iterate_apply, Nat.add_comm k₂ j.1])

private lemma sliceScoreOM_shift_eq {Z U Alpha : Type*} (φ : Z × U → Alpha)
    (cSub : Alpha → Alpha → ℝ) (δ : Alpha → ℝ) (k₁ k₂ l₁ l₂ : ℕ)
    (ω : ((ℕ → Z) × (ℕ → U)) × ((ℕ → Z) × (ℕ → U))) :
    sliceScoreOM cSub δ (hmmObs φ ω.1) (hmmObs φ ω.2) k₁ (k₁ + l₁) k₂ (k₂ + l₂) =
      sliceScoreOM cSub δ
        (hmmObs φ ((Prod.map (TauCeti.Probability.shift Z)
          (TauCeti.Probability.shift U))^[k₁] ω.1))
        (hmmObs φ ((Prod.map (TauCeti.Probability.shift Z)
          (TauCeti.Probability.shift U))^[k₂] ω.2))
        0 l₁ 0 l₂ := by
  simp only [sliceScoreOM_zero]
  rw [sliceScoreOM_def]
  exact scoreOM_fin_congr cSub δ (Nat.add_sub_cancel_left k₁ l₁) (Nat.add_sub_cancel_left k₂ l₂)
    (fun i ↦ (hmmObs_prodMap_shift φ k₁ i.1 ω.1).symm)
    (fun j ↦ (hmmObs_prodMap_shift φ k₂ j.1 ω.2).symm)

private lemma sliceScoreOM_eq_zero_of_eq {Alpha : Type*} [Finite Alpha]
    {cSub : Alpha → Alpha → ℝ} {δ : Alpha → ℝ} (hcost : IsMetricOMCost cSub δ δ) (x y : ℕ → Alpha)
    {a a' b b' : ℕ} (ha : a' - a = 0) (hb : b' - b = 0) :
    sliceScoreOM cSub δ x y a a' b b' = 0 := by
  have := Fintype.ofFinite Alpha
  have hbd := scoreOM_nonneg_and_le hcost
    (fun i : Fin (a' - a) ↦ x (a + i.1)) (fun j : Fin (b' - b) ↦ y (b + j.1))
  have hmin : min (a' - a) (b' - b) = 0 := by omega
  rw [sliceScoreOM_def]
  rw [hmin, Nat.cast_zero, mul_zero] at hbd
  linarith [hbd.1, hbd.2]

private lemma measurable_sliceScoreOM_seq {Alpha : Type*} [Finite Alpha]
    [MeasurableSpace Alpha] [MeasurableSingletonClass Alpha]
    (cSub : Alpha → Alpha → ℝ) (δ : Alpha → ℝ) (u u' v v' : ℕ) :
    Measurable (fun ω : (ℕ → Alpha) × (ℕ → Alpha) ↦ sliceScoreOM cSub δ ω.1 ω.2 u u' v v') := by
  have hp1 : Measurable (fun ω : (ℕ → Alpha) × (ℕ → Alpha) ↦
      fun i : Fin (u' - u) ↦ ω.1 (u + i.1)) :=
    measurable_pi_iff.mpr fun i ↦ (measurable_pi_apply _).comp measurable_fst
  have hp2 : Measurable (fun ω : (ℕ → Alpha) × (ℕ → Alpha) ↦
      fun j : Fin (v' - v) ↦ ω.2 (v + j.1)) :=
    measurable_pi_iff.mpr fun j ↦ (measurable_pi_apply _).comp measurable_snd
  have hs : Measurable (Function.uncurry
      (scoreOM cSub δ (p := u' - u) (q := v' - v))) := fun _ _ ↦ (Set.toFinite _).measurableSet
  exact hs.comp (hp1.prodMk hp2)

/-- Monotonicity and block comparison for `sliceScoreOM` under independent stationary copies of any
process (`lem:OM-score-properties` (v), `\eqref{eq:OM-rectangular-block}`):
for any shift-invariant probability measure `\mu` on `\mathbb{N} \to \alpha` and intervals
`[a, a')`, `[b, b')` with `(a' - a) + (b' - b) \le 2 n`,
`\mathbb{E}[L_s(X_{a+1:a'}, Y_{b+1:b'})] \le \frac{1}{2} \mathbb{E}[L_s(X_{1:2n}, Y_{1:2n})]`. -/
theorem expectation_sliceScoreOM_le_half_stationary
    {Alpha : Type*} [Finite Alpha]
    [MeasurableSpace Alpha] [MeasurableSingletonClass Alpha]
    {μ : Measure (ℕ → Alpha)} [IsProbabilityMeasure μ]
    (hμ : MeasurePreserving (TauCeti.Probability.shift Alpha) μ μ)
    {cSub : Alpha → Alpha → ℝ} {δ : Alpha → ℝ} (hcost : IsMetricOMCost cSub δ δ)
    {n a a' b b' : ℕ} (ha : a ≤ a') (hb : b ≤ b') (hsum : (a' - a) + (b' - b) ≤ 2 * n) :
    ∫ ω : (ℕ → Alpha) × (ℕ → Alpha),
      sliceScoreOM cSub δ ω.1 ω.2 a a' b b' ∂(μ.prod μ) ≤
      (1 / 2 : ℝ) *
        ∫ ω : (ℕ → Alpha) × (ℕ → Alpha),
          sliceScoreOM cSub δ ω.1 ω.2 0 (2 * n) 0 (2 * n) ∂(μ.prod μ) := by
  have := Fintype.ofFinite Alpha
  set p := a' - a; set q := b' - b; set p' := 2 * n - q; set q' := 2 * n - p
  have hp_le : p ≤ p' := by omega
  have hq_le : q ≤ q' := by omega
  let T : (ℕ → Alpha) → (ℕ → Alpha) := TauCeti.Probability.shift Alpha
  have hint : ∀ (u u' v v' : ℕ), Integrable (fun ω : (ℕ → Alpha) × (ℕ → Alpha) ↦
      sliceScoreOM cSub δ ω.1 ω.2 u u' v v') (μ.prod μ) := fun u u' v v' ↦ by
    refine Integrable.of_bound (measurable_sliceScoreOM_seq cSub δ u u' v v').aestronglyMeasurable
      (maxScore cSub δ * min (u' - u) (v' - v)) (Eventually.of_forall fun ω ↦ ?_)
    have hbd := scoreOM_nonneg_and_le hcost (fun i : Fin (u' - u) ↦ ω.1 (u + i.1))
      (fun j : Fin (v' - v) ↦ ω.2 (v + j.1))
    rw [sliceScoreOM_def, Real.norm_of_nonneg hbd.1]
    exact hbd.2
  have hshift_int : ∀ (k₁ k₂ l₁ l₂ : ℕ),
      ∫ ω : (ℕ → Alpha) × (ℕ → Alpha),
        sliceScoreOM cSub δ ω.1 ω.2 k₁ (k₁ + l₁) k₂ (k₂ + l₂) ∂(μ.prod μ) =
      ∫ ω : (ℕ → Alpha) × (ℕ → Alpha),
        sliceScoreOM cSub δ ω.1 ω.2 0 l₁ 0 l₂ ∂(μ.prod μ) := by
    intro k₁ k₂ l₁ l₂
    have hmp := (hμ.iterate k₁).prod (hμ.iterate k₂)
    let G : (ℕ → Alpha) × (ℕ → Alpha) → ℝ := fun ω' ↦ sliceScoreOM cSub δ ω'.1 ω'.2 0 l₁ 0 l₂
    have hG_meas : AEStronglyMeasurable G (μ.prod μ) := (hint 0 l₁ 0 l₂).aestronglyMeasurable
    have hid : (fun ω : (ℕ → Alpha) × (ℕ → Alpha) ↦
        sliceScoreOM cSub δ ω.1 ω.2 k₁ (k₁ + l₁) k₂ (k₂ + l₂)) =
        fun ω ↦ G (Prod.map (T^[k₁]) (T^[k₂]) ω) := by
      ext ω; exact sliceScoreOM_shift_seq_eq cSub δ k₁ k₂ l₁ l₂ ω
    rw [hid]
    exact (integral_map (f := G) hmp.aemeasurable (by rw [hmp.map_eq]; exact hG_meas)).symm.trans
      (congrArg (integral · G) hmp.map_eq)
  have hswap_int : ∀ (l₁ l₂ : ℕ),
      ∫ ω : (ℕ → Alpha) × (ℕ → Alpha), sliceScoreOM cSub δ ω.1 ω.2 0 l₂ 0 l₁ ∂(μ.prod μ) =
      ∫ ω : (ℕ → Alpha) × (ℕ → Alpha), sliceScoreOM cSub δ ω.1 ω.2 0 l₁ 0 l₂ ∂(μ.prod μ) := by
    intro l₁ l₂
    let G : (ℕ → Alpha) × (ℕ → Alpha) → ℝ := fun ω' ↦ sliceScoreOM cSub δ ω'.1 ω'.2 0 l₁ 0 l₂
    have hG_meas : AEStronglyMeasurable G (μ.prod μ) := (hint 0 l₁ 0 l₂).aestronglyMeasurable
    have hsym : (fun ω : (ℕ → Alpha) × (ℕ → Alpha) ↦
        sliceScoreOM cSub δ ω.1 ω.2 0 l₂ 0 l₁) = fun ω ↦ G (Prod.swap ω) := by
      ext ω; dsimp only [G]; simp only [Prod.fst_swap, Prod.snd_swap, sliceScoreOM_zero]
      exact scoreOM_symm hcost _ _
    have hmp_swap : MeasurePreserving Prod.swap (μ.prod μ) (μ.prod μ) :=
      Measure.measurePreserving_swap
    rw [hsym]
    exact (integral_map (f := G) hmp_swap.aemeasurable
      (by rw [hmp_swap.map_eq]; exact hG_meas)).symm.trans
      (congrArg (integral · G) hmp_swap.map_eq)
  have hmono_int :
      ∫ ω : (ℕ → Alpha) × (ℕ → Alpha), sliceScoreOM cSub δ ω.1 ω.2 a a' b b' ∂(μ.prod μ) ≤
      ∫ ω : (ℕ → Alpha) × (ℕ → Alpha),
        sliceScoreOM cSub δ ω.1 ω.2 a (a + p') b (b + q') ∂(μ.prod μ) :=
    integral_mono (hint a a' b b') (hint a (a + p') b (b + q')) fun ω ↦
      sliceScoreOM_mono cSub δ ω.1 ω.2 le_rfl (by omega) le_rfl (by omega)
  have hsuper_pt : ∀ ω : (ℕ → Alpha) × (ℕ → Alpha),
      sliceScoreOM cSub δ ω.1 ω.2 0 p 0 q +
        sliceScoreOM cSub δ ω.1 ω.2 p (2 * n) q (2 * n) ≤
      sliceScoreOM cSub δ ω.1 ω.2 0 (2 * n) 0 (2 * n) := fun ω ↦
    sliceScoreOM_split_le cSub δ ω.1 ω.2 (Nat.zero_le p) (by omega) (Nat.zero_le q) (by omega)
  have hsuper_int :
      ∫ ω : (ℕ → Alpha) × (ℕ → Alpha), sliceScoreOM cSub δ ω.1 ω.2 0 p 0 q ∂(μ.prod μ) +
        ∫ ω : (ℕ → Alpha) × (ℕ → Alpha),
          sliceScoreOM cSub δ ω.1 ω.2 p (2 * n) q (2 * n) ∂(μ.prod μ) ≤
      ∫ ω : (ℕ → Alpha) × (ℕ → Alpha),
        sliceScoreOM cSub δ ω.1 ω.2 0 (2 * n) 0 (2 * n) ∂(μ.prod μ) :=
    (integral_add (hint 0 p 0 q) (hint p (2 * n) q (2 * n))).symm.trans_le
      (integral_mono ((hint 0 p 0 q).add (hint p (2 * n) q (2 * n)))
        (hint 0 (2 * n) 0 (2 * n)) hsuper_pt)
  have htail_eq :
      ∫ ω : (ℕ → Alpha) × (ℕ → Alpha),
        sliceScoreOM cSub δ ω.1 ω.2 p (2 * n) q (2 * n) ∂(μ.prod μ) =
      ∫ ω : (ℕ → Alpha) × (ℕ → Alpha), sliceScoreOM cSub δ ω.1 ω.2 0 q' 0 p' ∂(μ.prod μ) := by
    have hp2 : 2 * n = p + q' := by omega
    have hq2 : 2 * n = q + p' := by omega
    nth_rw 1 [hp2]; nth_rw 1 [hq2]; exact hshift_int p q q' p'
  have hmono_right :
      ∫ ω : (ℕ → Alpha) × (ℕ → Alpha), sliceScoreOM cSub δ ω.1 ω.2 0 q 0 p ∂(μ.prod μ) ≤
      ∫ ω : (ℕ → Alpha) × (ℕ → Alpha), sliceScoreOM cSub δ ω.1 ω.2 0 q' 0 p' ∂(μ.prod μ) :=
    integral_mono (hint 0 q 0 p) (hint 0 q' 0 p') fun ω ↦
      sliceScoreOM_mono cSub δ ω.1 ω.2 le_rfl hq_le le_rfl hp_le
  have hleft_shift := hshift_int a b p' q'
  have hmid_eq :
      ∫ ω : (ℕ → Alpha) × (ℕ → Alpha), sliceScoreOM cSub δ ω.1 ω.2 a a' b b' ∂(μ.prod μ) =
      ∫ ω : (ℕ → Alpha) × (ℕ → Alpha), sliceScoreOM cSub δ ω.1 ω.2 0 p 0 q ∂(μ.prod μ) := by
    have ha' : a' = a + p := by omega
    have hb' : b' = b + q := by omega
    rw [ha', hb']; exact hshift_int a b p q
  have hswap1 := hswap_int p' q'; have hswap2 := hswap_int p q
  linarith

/-- Specialization of `expectation_sliceScoreOM_le_half_stationary` to stationary independent
copies of an irreducible Hidden Markov Model (`lem:OM-score-properties` (v),
`\eqref{eq:OM-rectangular-block}`). -/
theorem expectation_sliceScoreOM_le_half_stationary_hmm
    {Z U Alpha : Type*} [Fintype Z] [DecidableEq Z] [Nonempty Z]
    [Finite Alpha]
    [MeasurableSpace Z] [MeasurableSingletonClass Z] [MeasurableSpace U]
    [MeasurableSpace Alpha] [MeasurableSingletonClass Alpha]
    {R : Matrix Z Z ℝ} (hR : IsIrredStochastic R)
    {ν_emit : Measure U} [IsProbabilityMeasure ν_emit]
    {φ : Z × U → Alpha} (hφ : Measurable φ)
    {cSub : Alpha → Alpha → ℝ} {δ : Alpha → ℝ} (hcost : IsMetricOMCost cSub δ δ)
    {n a a' b b' : ℕ} (ha : a ≤ a') (hb : b ≤ b') (hsum : (a' - a) + (b' - b) ≤ 2 * n) :
    let P := hmmPathMeasure (stationaryDist R)
      (isProbDist_stationaryDist hR) R hR.isStochasticMatrix ν_emit
    ∫ ω, sliceScoreOM cSub δ (hmmObs φ ω.1) (hmmObs φ ω.2) a a' b b' ∂(P.prod P) ≤
      (1 / 2 : ℝ) *
        ∫ ω, sliceScoreOM cSub δ (hmmObs φ ω.1) (hmmObs φ ω.2) 0 (2 * n) 0 (2 * n) ∂(P.prod P) := by
  have := Fintype.ofFinite Alpha
  intro P
  let obs : (ℕ → Z) × (ℕ → U) → ℕ → Alpha := hmmObs φ
  have hobs_meas : Measurable obs := measurable_pi_iff.mpr fun t ↦ measurable_hmmObs hφ t
  let μ : Measure (ℕ → Alpha) := P.map obs
  have : IsProbabilityMeasure μ :=
    (Measure.isProbabilityMeasure_map_iff hobs_meas.aemeasurable).mpr inferInstance
  let T₁ : (ℕ → Z) × (ℕ → U) → (ℕ → Z) × (ℕ → U) :=
    Prod.map (TauCeti.Probability.shift Z) (TauCeti.Probability.shift U)
  have hinv := invariant_stationaryDist_measure hR
  have hmp₁ : MeasurePreserving T₁ P P :=
    (Kernel.Invariant.measurePreserving_shift_markovChainLaw hinv).prod
      (Measure.isWeaklyMixing_shift_infinitePi_const ν_emit).measurePreserving
  have hshift_meas : Measurable (TauCeti.Probability.shift Alpha) :=
    measurable_pi_iff.mpr fun t ↦ measurable_pi_apply (t + 1)
  have hcomm : TauCeti.Probability.shift Alpha ∘ obs = obs ∘ T₁ := by
    ext ω t
    change hmmObs φ ω (t + 1) = hmmObs φ (T₁ ω) t
    have h1 := hmmObs_prodMap_shift φ 1 t ω
    rw [Function.iterate_one] at h1
    rw [h1, Nat.add_comm]
  have hmp_shift : MeasurePreserving (TauCeti.Probability.shift Alpha) μ μ := by
    refine ⟨hshift_meas, ?_⟩
    dsimp only [μ]
    rw [Measure.map_map hshift_meas hobs_meas, hcomm,
      ← Measure.map_map hobs_meas hmp₁.measurable, hmp₁.map_eq]
  have hmp_obs : MeasurePreserving obs P μ := ⟨hobs_meas, rfl⟩
  have hmp_prod : MeasurePreserving (Prod.map obs obs) (P.prod P) (μ.prod μ) :=
    hmp_obs.prod hmp_obs
  have hint_eq : ∀ u u' v v' : ℕ,
      ∫ ω, sliceScoreOM cSub δ (hmmObs φ ω.1) (hmmObs φ ω.2) u u' v v' ∂(P.prod P) =
        ∫ y : (ℕ → Alpha) × (ℕ → Alpha), sliceScoreOM cSub δ y.1 y.2 u u' v v' ∂(μ.prod μ) := by
    intro u u' v v'
    let G : (ℕ → Alpha) × (ℕ → Alpha) → ℝ := fun y ↦ sliceScoreOM cSub δ y.1 y.2 u u' v v'
    have hG_meas : AEStronglyMeasurable G (μ.prod μ) :=
      (measurable_sliceScoreOM_seq cSub δ u u' v v').aestronglyMeasurable
    exact (integral_map (f := G) hmp_prod.aemeasurable
      (by rw [hmp_prod.map_eq]; exact hG_meas)).symm.trans
      (congrArg (integral · G) hmp_prod.map_eq)
  rw [hint_eq a a' b b', hint_eq 0 (2 * n) 0 (2 * n)]
  exact expectation_sliceScoreOM_le_half_stationary hmp_shift hcost ha hb hsum

/-- Stationary expected alignment score `\mathbb{E}_{\pi,\pi}[L_s(X_{1:n}, Y_{1:n})]` for an
irreducible aperiodic HMM. -/
noncomputable def stationaryMeanScoreOM
    {Z U Alpha : Type*} [Fintype Z] [DecidableEq Z] [Nonempty Z]
    [MeasurableSpace Z] [MeasurableSingletonClass Z] [MeasurableSpace U]
    (R : Matrix Z Z ℝ) (ν_emit : Measure U) [IsProbabilityMeasure ν_emit]
    (φ : Z × U → Alpha) (cSub : Alpha → Alpha → ℝ) (δ : Alpha → ℝ) (n : ℕ) : ℝ :=
  @dite _ (IsIrredAperiodicStochastic R) (Classical.propDecidable _) (fun hR ↦
    let P := hmmPathMeasure (stationaryDist R)
      (isProbDist_stationaryDist hR.toIsIrredStochastic) R hR.isStochasticMatrix ν_emit
    ∫ ω, scoreOM cSub δ (fun i : Fin n ↦ hmmObs φ ω.1 i.1)
      (fun j : Fin n ↦ hmmObs φ ω.2 j.1) ∂(P.prod P))
    (fun _ ↦ 0)

/-- Unfolding formula for `stationaryMeanScoreOM`. -/
lemma stationaryMeanScoreOM_def
    {Z U Alpha : Type*} [Fintype Z] [DecidableEq Z] [Nonempty Z]
    [MeasurableSpace Z] [MeasurableSingletonClass Z] [MeasurableSpace U]
    (R : Matrix Z Z ℝ) (ν_emit : Measure U) [IsProbabilityMeasure ν_emit]
    (φ : Z × U → Alpha) (cSub : Alpha → Alpha → ℝ) (δ : Alpha → ℝ) (n : ℕ) :
    stationaryMeanScoreOM R ν_emit φ cSub δ n =
      @dite _ (IsIrredAperiodicStochastic R) (Classical.propDecidable _) (fun hR ↦
        let P := hmmPathMeasure (stationaryDist R)
          (isProbDist_stationaryDist hR.toIsIrredStochastic) R hR.isStochasticMatrix ν_emit
        ∫ ω, scoreOM cSub δ (fun i : Fin n ↦ hmmObs φ ω.1 i.1)
          (fun j : Fin n ↦ hmmObs φ ω.2 j.1) ∂(P.prod P))
        (fun _ ↦ 0) := rfl

/-- Integrability of `sliceScoreOM` under stationary independent copies of an HMM. -/
theorem integrable_sliceScoreOM_stationary
    {Z U Alpha : Type*} [Fintype Z] [DecidableEq Z] [Nonempty Z]
    [Finite Alpha]
    [MeasurableSpace Z] [MeasurableSingletonClass Z] [MeasurableSpace U]
    [MeasurableSpace Alpha] [MeasurableSingletonClass Alpha]
    {R : Matrix Z Z ℝ} (hR : IsIrredAperiodicStochastic R)
    {ν_emit : Measure U} [IsProbabilityMeasure ν_emit]
    {φ : Z × U → Alpha} (hφ : Measurable φ)
    {cSub : Alpha → Alpha → ℝ} {δ : Alpha → ℝ} (hcost : IsMetricOMCost cSub δ δ)
    (u u' v v' : ℕ) :
    let P := hmmPathMeasure (stationaryDist R)
      (isProbDist_stationaryDist hR.toIsIrredStochastic) R hR.isStochasticMatrix ν_emit
    Integrable (fun ω : ((ℕ → Z) × (ℕ → U)) × ((ℕ → Z) × (ℕ → U)) ↦
      sliceScoreOM cSub δ (hmmObs φ ω.1) (hmmObs φ ω.2) u u' v v') (P.prod P) := by
  have := Fintype.ofFinite Alpha
  intro P
  have hm : Measurable (fun ω : ((ℕ → Z) × (ℕ → U)) × ((ℕ → Z) × (ℕ → U)) ↦
      sliceScoreOM cSub δ (hmmObs φ ω.1) (hmmObs φ ω.2) u u' v v') := by
    have hp1 : Measurable (fun ω : ((ℕ → Z) × (ℕ → U)) × ((ℕ → Z) × (ℕ → U)) ↦
        fun i : Fin (u' - u) ↦ hmmObs φ ω.1 (u + i.1)) :=
      measurable_pi_iff.mpr fun i ↦ (measurable_hmmObs hφ _).comp measurable_fst
    have hp2 : Measurable (fun ω : ((ℕ → Z) × (ℕ → U)) × ((ℕ → Z) × (ℕ → U)) ↦
        fun j : Fin (v' - v) ↦ hmmObs φ ω.2 (v + j.1)) :=
      measurable_pi_iff.mpr fun j ↦ (measurable_hmmObs hφ _).comp measurable_snd
    have hs : Measurable (Function.uncurry
        (scoreOM cSub δ (p := u' - u) (q := v' - v))) := fun _ _ ↦ (Set.toFinite _).measurableSet
    exact hs.comp (hp1.prodMk hp2)
  refine Integrable.of_bound hm.aestronglyMeasurable
    (maxScore cSub δ * min (u' - u) (v' - v)) (Eventually.of_forall fun ω ↦ ?_)
  have hbd := scoreOM_nonneg_and_le hcost (fun i : Fin (u' - u) ↦ hmmObs φ ω.1 (u + i.1))
    (fun j : Fin (v' - v) ↦ hmmObs φ ω.2 (v + j.1))
  rw [sliceScoreOM_def]
  rw [Real.norm_of_nonneg hbd.1]; exact hbd.2

lemma neg_stationaryMeanScoreOM_subadditive
    {Z U Alpha : Type*} [Fintype Z] [DecidableEq Z] [Nonempty Z]
    [Finite Alpha]
    [MeasurableSpace Z] [MeasurableSingletonClass Z] [MeasurableSpace U]
    [MeasurableSpace Alpha] [MeasurableSingletonClass Alpha]
    {R : Matrix Z Z ℝ} (hR : IsIrredAperiodicStochastic R)
    {ν_emit : Measure U} [IsProbabilityMeasure ν_emit]
    {φ : Z × U → Alpha} (hφ : Measurable φ)
    {cSub : Alpha → Alpha → ℝ} {δ : Alpha → ℝ} (hcost : IsMetricOMCost cSub δ δ) :
    Subadditive (fun n ↦ -stationaryMeanScoreOM R ν_emit φ cSub δ n) := by
  intro m n
  let P := hmmPathMeasure (stationaryDist R)
    (isProbDist_stationaryDist hR.toIsIrredStochastic) R hR.isStochasticMatrix ν_emit
  let T₁ : (ℕ → Z) × (ℕ → U) → (ℕ → Z) × (ℕ → U) :=
    Prod.map (TauCeti.Probability.shift Z) (TauCeti.Probability.shift U)
  have hinv := invariant_stationaryDist_measure hR.toIsIrredStochastic
  have hmp₁ : MeasurePreserving T₁ P P :=
    (Kernel.Invariant.measurePreserving_shift_markovChainLaw hinv).prod
      (Measure.isWeaklyMixing_shift_infinitePi_const ν_emit).measurePreserving
  have hm := integrable_sliceScoreOM_stationary hR (ν_emit := ν_emit) hφ hcost 0 m 0 m
  have hn := integrable_sliceScoreOM_stationary hR (ν_emit := ν_emit) hφ hcost 0 n 0 n
  have hmn := integrable_sliceScoreOM_stationary hR (ν_emit := ν_emit) hφ hcost 0 (m + n) 0 (m + n)
  have htail :=
    integrable_sliceScoreOM_stationary hR (ν_emit := ν_emit) hφ hcost m (m + n) m (m + n)
  have hshift :
      ∫ ω, sliceScoreOM cSub δ (hmmObs φ ω.1) (hmmObs φ ω.2) m (m + n) m (m + n) ∂(P.prod P) =
      ∫ ω, sliceScoreOM cSub δ (hmmObs φ ω.1) (hmmObs φ ω.2) 0 n 0 n ∂(P.prod P) := by
    have hmp := (hmp₁.iterate m).prod (hmp₁.iterate m)
    let G : ((ℕ → Z) × (ℕ → U)) × ((ℕ → Z) × (ℕ → U)) → ℝ :=
      fun ω' ↦ sliceScoreOM cSub δ (hmmObs φ ω'.1) (hmmObs φ ω'.2) 0 n 0 n
    have hG_meas : AEStronglyMeasurable G (P.prod P) := hn.aestronglyMeasurable
    have hid : (fun ω : ((ℕ → Z) × (ℕ → U)) × ((ℕ → Z) × (ℕ → U)) ↦
        sliceScoreOM cSub δ (hmmObs φ ω.1) (hmmObs φ ω.2) m (m + n) m (m + n)) =
        fun ω ↦ G (Prod.map (T₁^[m]) (T₁^[m]) ω) := by
      ext ω; exact sliceScoreOM_shift_eq φ cSub δ m m n n ω
    rw [hid]
    exact (integral_map (f := G) hmp.aemeasurable (by rw [hmp.map_eq]; exact hG_meas)).symm.trans
      (congrArg (integral · G) hmp.map_eq)
  have hsup :
      ∫ ω, sliceScoreOM cSub δ (hmmObs φ ω.1) (hmmObs φ ω.2) 0 m 0 m ∂(P.prod P) +
        ∫ ω, sliceScoreOM cSub δ (hmmObs φ ω.1) (hmmObs φ ω.2) m (m + n) m (m + n) ∂(P.prod P) ≤
      ∫ ω, sliceScoreOM cSub δ (hmmObs φ ω.1) (hmmObs φ ω.2) 0 (m + n) 0 (m + n) ∂(P.prod P) :=
    (integral_add hm htail).symm.trans_le (integral_mono (hm.add htail) hmn fun ω ↦
      sliceScoreOM_split_le cSub δ (hmmObs φ ω.1) (hmmObs φ ω.2)
        (Nat.zero_le m) (Nat.le_add_right m n) (Nat.zero_le m) (Nat.le_add_right m n))
  rw [hshift] at hsup
  have heq_mean : ∀ k : ℕ, stationaryMeanScoreOM R ν_emit φ cSub δ k =
      ∫ ω, sliceScoreOM cSub δ (hmmObs φ ω.1) (hmmObs φ ω.2) 0 k 0 k ∂(P.prod P) := fun k ↦ by
    rw [stationaryMeanScoreOM, dite_eq_left hR]; simp [P, sliceScoreOM_zero]
  dsimp only
  rw [heq_mean (m + n), heq_mean m, heq_mean n]; linarith

/-- Limiting normalized stationary alignment score
`\lambda_s = \sup_{n \ge 1} \frac{1}{n} \mathbb{E}_{\pi,\pi}[L_s(X_{1:n}, Y_{1:n})]`. -/
noncomputable def stationaryScoreLimit
    {Z U Alpha : Type*} [Fintype Z] [DecidableEq Z] [Nonempty Z]
    [Finite Alpha]
    [MeasurableSpace Z] [MeasurableSingletonClass Z] [MeasurableSpace U]
    [MeasurableSpace Alpha] [MeasurableSingletonClass Alpha]
    (R : Matrix Z Z ℝ) (ν_emit : Measure U) [IsProbabilityMeasure ν_emit]
    (φ : Z × U → Alpha) (cSub : Alpha → Alpha → ℝ) (δ : Alpha → ℝ) : ℝ :=
  @dite _ (IsIrredAperiodicStochastic R) (Classical.propDecidable _) (fun hR ↦
    @dite _ (IsMetricOMCost cSub δ δ) (Classical.propDecidable _) (fun hcost ↦
      @dite _ (Measurable φ) (Classical.propDecidable _) (fun hφ ↦
        -(neg_stationaryMeanScoreOM_subadditive (ν_emit := ν_emit) hR hφ hcost).lim) (fun _ ↦ 0))
    (fun _ ↦ 0))
    (fun _ ↦ 0)

private lemma bddBelow_neg_stationaryMeanScoreOM_div
    {Z U Alpha : Type*} [Fintype Z] [DecidableEq Z] [Nonempty Z]
    [Finite Alpha]
    [MeasurableSpace Z] [MeasurableSingletonClass Z] [MeasurableSpace U]
    {R : Matrix Z Z ℝ} (hR : IsIrredAperiodicStochastic R)
    {ν_emit : Measure U} [IsProbabilityMeasure ν_emit]
    (φ : Z × U → Alpha) {cSub : Alpha → Alpha → ℝ} {δ : Alpha → ℝ}
    (hcost : IsMetricOMCost cSub δ δ) :
    BddBelow (Set.range fun k : ℕ ↦
      (-stationaryMeanScoreOM R ν_emit φ cSub δ k) / (k : ℝ)) := by
  have := Fintype.ofFinite Alpha
  refine ⟨-maxScore cSub δ, ?_⟩
  rintro _ ⟨k, rfl⟩
  dsimp only
  by_cases hk : k = 0
  · subst hk; simp [maxScore_nonneg hcost]
  · have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hk)
    let P := hmmPathMeasure (stationaryDist R)
      (isProbDist_stationaryDist hR.toIsIrredStochastic) R hR.isStochasticMatrix ν_emit
    have hle : stationaryMeanScoreOM R ν_emit φ cSub δ k ≤ maxScore cSub δ * k := by
      rw [stationaryMeanScoreOM, dite_eq_left hR]
      calc ∫ ω, scoreOM cSub δ (fun i : Fin k ↦ hmmObs φ ω.1 i.1)
            (fun j : Fin k ↦ hmmObs φ ω.2 j.1) ∂(P.prod P)
          ≤ ∫ _ω, maxScore cSub δ * k ∂(P.prod P) :=
            integral_mono_of_nonneg (Eventually.of_forall fun ω ↦ scoreOM_nonneg cSub δ _ _)
              (integrable_const _) (Eventually.of_forall fun ω ↦
                (scoreOM_le_maxScore_mul_min hcost _ _).trans (by simp [min_self]))
        _ = maxScore cSub δ * k := by simp [P]
    rw [neg_div, neg_le_neg_iff, div_le_iff₀ hk_pos]; exact hle

/-- Convergence of `\frac{1}{n} \mathbb{E}_{\pi,\pi}[L_s(X_{1:n}, Y_{1:n})]` to
`stationaryScoreLimit` via Fekete's lemma. -/
theorem tendsto_stationaryMeanScoreOM_div
    {Z U Alpha : Type*} [Fintype Z] [DecidableEq Z] [Nonempty Z]
    [Finite Alpha]
    [MeasurableSpace Z] [MeasurableSingletonClass Z] [MeasurableSpace U]
    [MeasurableSpace Alpha] [MeasurableSingletonClass Alpha]
    {R : Matrix Z Z ℝ} (hR : IsIrredAperiodicStochastic R)
    {ν_emit : Measure U} [IsProbabilityMeasure ν_emit]
    {φ : Z × U → Alpha} (hφ : Measurable φ)
    {cSub : Alpha → Alpha → ℝ} {δ : Alpha → ℝ} (hcost : IsMetricOMCost cSub δ δ) :
    Tendsto (fun n : ℕ ↦ stationaryMeanScoreOM R ν_emit φ cSub δ n / (n : ℝ))
      atTop (𝓝 (stationaryScoreLimit R ν_emit φ cSub δ)) := by
  have hsub := neg_stationaryMeanScoreOM_subadditive (ν_emit := ν_emit) hR hφ hcost
  have hbdd := bddBelow_neg_stationaryMeanScoreOM_div (ν_emit := ν_emit) hR φ hcost
  have ht := (hsub.tendsto_lim hbdd).neg
  have heq : stationaryScoreLimit R ν_emit φ cSub δ = -(hsub.lim) := by
    rw [stationaryScoreLimit, dite_eq_left hR, dite_eq_left hcost, dite_eq_left hφ]
  rw [heq]
  exact ht.congr fun n ↦ by simp [neg_div]

/-- For every `n \ge 1`, `\frac{1}{n} \mathbb{E}_{\pi,\pi}[L_s(X_{1:n}, Y_{1:n})] \le
\lambda_s`. -/
theorem stationaryMeanScoreOM_div_le_limit
    {Z U Alpha : Type*} [Fintype Z] [DecidableEq Z] [Nonempty Z]
    [Finite Alpha]
    [MeasurableSpace Z] [MeasurableSingletonClass Z] [MeasurableSpace U]
    [MeasurableSpace Alpha] [MeasurableSingletonClass Alpha]
    {R : Matrix Z Z ℝ} (hR : IsIrredAperiodicStochastic R)
    {ν_emit : Measure U} [IsProbabilityMeasure ν_emit]
    {φ : Z × U → Alpha} (hφ : Measurable φ)
    {cSub : Alpha → Alpha → ℝ} {δ : Alpha → ℝ} (hcost : IsMetricOMCost cSub δ δ)
    {n : ℕ} (hn : 1 ≤ n) :
    stationaryMeanScoreOM R ν_emit φ cSub δ n / (n : ℝ) ≤
      stationaryScoreLimit R ν_emit φ cSub δ := by
  have hsub := neg_stationaryMeanScoreOM_subadditive (ν_emit := ν_emit) hR hφ hcost
  have hbdd := bddBelow_neg_stationaryMeanScoreOM_div (ν_emit := ν_emit) hR φ hcost
  have hle := hsub.lim_le_div hbdd (by omega : n ≠ 0)
  have heq : stationaryScoreLimit R ν_emit φ cSub δ = -(hsub.lim) := by
    rw [stationaryScoreLimit, dite_eq_left hR, dite_eq_left hcost, dite_eq_left hφ]
  rw [heq]
  rw [neg_div] at hle
  linarith

end StationaryScoreLimit

/-! ### 2. Maximum Fluctuation of Slice Alignment Scores -/

section SliceMaxFluctuation

/-- Expected supremum fluctuation bound over a finite family of bounded-length slice alignment
scores of two independent stationary HMM copies, proved via Paulin concentration and a union bound.
-/
theorem expected_max_slice_sub_expect_le
    {Z U Alpha : Type*} [Fintype Z] [DecidableEq Z] [Nonempty Z]
    [Fintype Alpha]
    [MeasurableSpace Z] [MeasurableSingletonClass Z] [MeasurableSpace U]
    [MeasurableSpace Alpha] [MeasurableSingletonClass Alpha]
    {R : Matrix Z Z ℝ} (hR : IsIrredAperiodicStochastic R)
    {ν_emit : Measure U} [IsProbabilityMeasure ν_emit]
    {φ : Z × U → Alpha} (hφ : Measurable φ)
    {cSub : Alpha → Alpha → ℝ} {δ : Alpha → ℝ} (hcost : IsMetricOMCost cSub δ δ)
    {I : Type*} [Fintype I] (hI_ne : Nonempty I)
    (a a' b b' : I → ℕ) (m K : ℕ)
    (ha_le : ∀ p : I, a p ≤ a' p ∧ a' p ≤ K)
    (hb_le : ∀ p : I, b p ≤ b' p ∧ b' p ≤ K)
    (hdiff_le : ∀ p : I, a' p - a p + (b' p - b p) ≤ m) :
    let P := hmmPathMeasure (stationaryDist R)
      (isProbDist_stationaryDist hR.toIsIrredStochastic) R hR.isStochasticMatrix ν_emit
    let tmixRR := (tmix (R ⊗ₖ R) (prodProbVec (stationaryDist R) (stationaryDist R)) : ℝ)
    let v : ℝ := 36 * tmixRR * (maxScoreDiff cSub δ + 1) ^ 2 * (m + 1 : ℝ)
    ∫ ω, sSup (Set.range fun p : I ↦
        (sliceScoreOM cSub δ (hmmObs φ ω.1) (hmmObs φ ω.2) (a p) (a' p) (b p) (b' p) -
          ∫ ω', sliceScoreOM cSub δ (hmmObs φ ω'.1) (hmmObs φ ω'.2)
            (a p) (a' p) (b p) (b' p) ∂(P.prod P))) ∂(P.prod P) ≤
      Real.sqrt (v * Real.log (2 * (Fintype.card I : ℝ) * (m + 1) + 4) / 2) +
        maxScore cSub δ := by
  intro P tmixRR v
  let μ := P.prod P
  have : IsProbabilityMeasure μ := inferInstance
  have hπ := isProbDist_stationaryDist hR.toIsIrredStochastic
  have htm_ge1 : (1 : ℝ) ≤ tmixRR := by
    change (1 : ℝ) ≤
      (tmix (R ⊗ₖ R) (fun x : Z × Z ↦ stationaryDist R x.1 * stationaryDist R x.2) : ℝ)
    rw [← stationaryDist_kronecker hR hR]
    exact_mod_cast one_le_tmix (isIrredAperiodicStochastic_kronecker hR hR)
  have hA_nn : 0 ≤ maxScoreDiff cSub δ := maxScoreDiff_nonneg cSub δ
  have hF_nn : 0 ≤ maxScore cSub δ := maxScore_nonneg hcost
  by_cases hm0 : m = 0
  · subst hm0
    have hzero : ∀ p : I, ∀ ω : ((ℕ → Z) × (ℕ → U)) × ((ℕ → Z) × (ℕ → U)),
        sliceScoreOM cSub δ (hmmObs φ ω.1) (hmmObs φ ω.2) (a p) (a' p) (b p) (b' p) = 0 := by
      intro p ω
      exact sliceScoreOM_eq_zero_of_eq hcost _ _
        (by have := ha_le p; have := hdiff_le p; omega)
        (by have := hb_le p; have := hdiff_le p; omega)
    have : Nonempty I := hI_ne
    simp only [hzero, sub_self, integral_zero, Set.range_const, csSup_singleton]
    positivity
  have hm_pos : 0 < m := Nat.pos_of_ne_zero hm0
  by_cases hK0 : K = 0
  · subst hK0
    have hzero : ∀ p : I, ∀ ω : ((ℕ → Z) × (ℕ → U)) × ((ℕ → Z) × (ℕ → U)),
        sliceScoreOM cSub δ (hmmObs φ ω.1) (hmmObs φ ω.2) (a p) (a' p) (b p) (b' p) = 0 := by
      intro p ω
      exact sliceScoreOM_eq_zero_of_eq hcost _ _
        (by have := ha_le p; omega) (by have := hb_le p; omega)
    have : Nonempty I := hI_ne
    simp only [hzero, sub_self, integral_zero, Set.range_const, csSup_singleton]
    positivity
  have hK1 : 1 ≤ K := Nat.pos_of_ne_zero hK0
  have hv_pos : 0 < v := by positivity
  let X : I → ((ℕ → Z) × (ℕ → U)) × ((ℕ → Z) × (ℕ → U)) → ℝ := fun p ω ↦
    sliceScoreOM cSub δ (hmmObs φ ω.1) (hmmObs φ ω.2) (a p) (a' p) (b p) (b' p) -
      ∫ ω', sliceScoreOM cSub δ (hmmObs φ ω'.1) (hmmObs φ ω'.2)
        (a p) (a' p) (b p) (b' p) ∂μ
  have hslice_meas : ∀ p : I, Measurable (fun ω : ((ℕ → Z) × (ℕ → U)) × ((ℕ → Z) × (ℕ → U)) ↦
      sliceScoreOM cSub δ (hmmObs φ ω.1) (hmmObs φ ω.2) (a p) (a' p) (b p) (b' p)) := fun p ↦ by
    have hp1 : Measurable (fun ω : ((ℕ → Z) × (ℕ → U)) × ((ℕ → Z) × (ℕ → U)) ↦
        fun i : Fin (a' p - a p) ↦ hmmObs φ ω.1 (a p + i.1)) :=
      measurable_pi_iff.mpr fun i ↦ (measurable_hmmObs hφ _).comp measurable_fst
    have hp2 : Measurable (fun ω : ((ℕ → Z) × (ℕ → U)) × ((ℕ → Z) × (ℕ → U)) ↦
        fun j : Fin (b' p - b p) ↦ hmmObs φ ω.2 (b p + j.1)) :=
      measurable_pi_iff.mpr fun j ↦ (measurable_hmmObs hφ _).comp measurable_snd
    have hs : Measurable (Function.uncurry (scoreOM cSub δ (p := a' p - a p)
        (q := b' p - b p))) := fun _ _ ↦ (Set.toFinite _).measurableSet
    exact hs.comp (hp1.prodMk hp2)
  have hX_meas : ∀ p : I, Measurable (X p) := fun p ↦ (hslice_meas p).sub measurable_const
  have hX_bound : ∀ p : I, ∀ ω, |X p ω| ≤ maxScore cSub δ * m := fun p ω ↦ by
    have hb1 := scoreOM_nonneg_and_le hcost
      (fun i : Fin (a' p - a p) ↦ hmmObs φ ω.1 (a p + i.1))
      (fun j : Fin (b' p - b p) ↦ hmmObs φ ω.2 (b p + j.1))
    have hmn : ((min (a' p - a p) (b' p - b p) : ℕ) : ℝ) ≤ m := by
      exact_mod_cast (min_le_left _ _).trans (by have := hdiff_le p; omega)
    have hnn1 : 0 ≤ sliceScoreOM cSub δ (hmmObs φ ω.1) (hmmObs φ ω.2)
        (a p) (a' p) (b p) (b' p) := hb1.1
    have hle1 : sliceScoreOM cSub δ (hmmObs φ ω.1) (hmmObs φ ω.2) (a p) (a' p) (b p) (b' p) ≤
        maxScore cSub δ * m :=
      hb1.2.trans (mul_le_mul_of_nonneg_left hmn hF_nn)
    have hint_le : 0 ≤ ∫ ω', sliceScoreOM cSub δ (hmmObs φ ω'.1) (hmmObs φ ω'.2)
        (a p) (a' p) (b p) (b' p) ∂μ ∧
        ∫ ω', sliceScoreOM cSub δ (hmmObs φ ω'.1) (hmmObs φ ω'.2) (a p) (a' p) (b p) (b' p) ∂μ ≤
        maxScore cSub δ * m := by
      refine ⟨integral_nonneg fun ω' ↦ scoreOM_nonneg cSub δ _ _, ?_⟩
      calc ∫ ω', sliceScoreOM cSub δ (hmmObs φ ω'.1) (hmmObs φ ω'.2)
              (a p) (a' p) (b p) (b' p) ∂μ
          ≤ ∫ _ω', maxScore cSub δ * m ∂μ :=
            integral_mono_of_nonneg (Eventually.of_forall fun ω' ↦ scoreOM_nonneg cSub δ _ _)
              (integrable_const _) (Eventually.of_forall fun ω' ↦ by
                have hb' := scoreOM_nonneg_and_le hcost
                  (fun i : Fin (a' p - a p) ↦ hmmObs φ ω'.1 (a p + i.1))
                  (fun j : Fin (b' p - b p) ↦ hmmObs φ ω'.2 (b p + j.1))
                exact hb'.2.trans (mul_le_mul_of_nonneg_left hmn hF_nn))
        _ = maxScore cSub δ * m := by simp [μ, P]
    exact abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩
  let M : ((ℕ → Z) × (ℕ → U)) × ((ℕ → Z) × (ℕ → U)) → ℝ :=
    fun ω ↦ sSup (Set.range fun p : I ↦ X p ω)
  have hM_eq : ∀ ω,
      M ω = Finset.univ.sup' (Finset.univ_nonempty_iff.mpr hI_ne) (fun p : I ↦ X p ω) := fun ω ↦ by
    classical
    have hne_u : (Finset.univ : Finset I).Nonempty := Finset.univ_nonempty_iff.mpr hI_ne
    have hbd_a : BddAbove (Set.range fun p : I ↦ X p ω) := (Set.toFinite _).bddAbove
    obtain ⟨p₀, _, hp₀⟩ := Finset.exists_mem_eq_sup' hne_u (fun p ↦ X p ω)
    refine le_antisymm (csSup_le (Set.range_nonempty _) ?_) ?_
    · rintro _ ⟨p, rfl⟩; exact Finset.le_sup' (fun p ↦ X p ω) (Finset.mem_univ p)
    · exact hp₀ ▸ le_csSup hbd_a ⟨p₀, rfl⟩
  have hM_meas : Measurable M := by
    have : Nonempty I := hI_ne
    have hfun : M = (Finset.univ : Finset I).sup' Finset.univ_nonempty X := by
      ext ω; rw [hM_eq ω, Finset.sup'_apply]
    rw [hfun]
    exact Finset.measurable_sup' Finset.univ_nonempty fun p _ ↦ hX_meas p
  have hM_bound : ∀ ω, |M ω| ≤ maxScore cSub δ * m := fun ω ↦ by
    have hne_u : (Finset.univ : Finset I).Nonempty := Finset.univ_nonempty_iff.mpr hI_ne
    rw [hM_eq ω]
    obtain ⟨p₀, _, hp₀⟩ := Finset.exists_mem_eq_sup' hne_u (fun p ↦ X p ω)
    rw [hp₀]; exact hX_bound p₀ ω
  have hM_int : Integrable M μ :=
    Integrable.of_bound hM_meas.aestronglyMeasurable (maxScore cSub δ * m)
      (Eventually.of_forall fun ω ↦ by rw [Real.norm_eq_abs]; exact hM_bound ω)
  have htail : ∀ (p : I) {s : ℝ},
      0 < s → μ.real {ω | s ≤ X p ω} ≤ 2 * Real.exp (-2 * s ^ 2 / v) := by
    intro p s hs
    let f : (Fin K → Alpha) → (Fin K → Alpha) → ℝ := fun x y ↦
      scoreOM cSub δ (fun i : Fin (a' p - a p) ↦ x ⟨a p + i.1, by have := ha_le p; omega⟩)
        (fun j : Fin (b' p - b p) ↦ y ⟨b p + j.1, by have := hb_le p; omega⟩)
    let c₁ : Fin K → ℝ := fun i ↦ if a p ≤ i.1 ∧ i.1 < a' p then maxScoreDiff cSub δ else 0
    let c₂ : Fin K → ℝ := fun j ↦
      (if b p ≤ j.1 ∧ j.1 < b' p then maxScoreDiff cSub δ else 0) + (if j.1 = 0 then 1 else 0)
    have hbd₁ : ∀ x x' y : Fin K → Alpha, ∀ i : Fin K,
        (∀ j, j ≠ i → x j = x' j) → |f x y - f x' y| ≤ c₁ i := fun x x' y i hdiff ↦ by
      dsimp only [f, c₁]
      by_cases hi : a p ≤ i.1 ∧ i.1 < a' p
      · simp only [hi]
        exact abs_scoreOM_sub_le_left cSub δ _ _ _ ⟨i.1 - a p, by omega⟩ fun k hk ↦
          hdiff _ (fun h ↦ hk (Fin.ext (by
            have hval : (a p + k.1) = i.1 := congrArg Fin.val h
            dsimp only at hval ⊢; omega)))
      · simp only [hi, ↓reduceIte]
        have heq : (fun k : Fin (a' p - a p) ↦ x ⟨a p + k.1, by have := ha_le p; omega⟩) =
            (fun k : Fin (a' p - a p) ↦ x' ⟨a p + k.1, by have := ha_le p; omega⟩) := by
          ext k; exact hdiff _ (fun h ↦ hi (by have := congrArg Fin.val h; dsimp at this; omega))
        rw [heq, sub_self, abs_zero]
    have hbd₂ : ∀ x y y' : Fin K → Alpha, ∀ j : Fin K,
        (∀ k, k ≠ j → y k = y' k) → |f x y - f x y'| ≤ c₂ j := fun x y y' j hdiff ↦ by
      dsimp only [f, c₂]
      by_cases hj : b p ≤ j.1 ∧ j.1 < b' p
      · simp only [hj]
        have h := abs_scoreOM_sub_le_right hcost
          (fun k : Fin (a' p - a p) ↦ x ⟨a p + k.1, by have := ha_le p; omega⟩)
          (fun k : Fin (b' p - b p) ↦ y ⟨b p + k.1, by have := hb_le p; omega⟩)
          (fun k : Fin (b' p - b p) ↦ y' ⟨b p + k.1, by have := hb_le p; omega⟩)
          ⟨j.1 - b p, by omega⟩ fun k hk ↦
          hdiff _ (fun h ↦ hk (Fin.ext (by
            have hval : (b p + k.1) = j.1 := congrArg Fin.val h
            dsimp only at hval ⊢; omega)))
        have h1nn : (0 : ℝ) ≤ if j.1 = 0 then 1 else 0 := by split_ifs <;> norm_num
        exact h.trans (le_add_of_nonneg_right h1nn)
      · simp only [hj, ↓reduceIte, zero_add]
        have heq : (fun k : Fin (b' p - b p) ↦ y ⟨b p + k.1, by have := hb_le p; omega⟩) =
            (fun k : Fin (b' p - b p) ↦ y' ⟨b p + k.1, by have := hb_le p; omega⟩) := by
          ext k; exact hdiff _ (fun h ↦ hj (by have := congrArg Fin.val h; dsimp at this; omega))
        rw [heq, sub_self, abs_zero]; split_ifs <;> norm_num
    have h_ne_u : Nonempty U := by
      by_contra h
      have h0 : ν_emit Set.univ = 0 := by
        rw [Set.univ_eq_empty_iff.mpr (not_nonempty_iff.mp h), measure_empty]
      rw [measure_univ] at h0; exact one_ne_zero h0
    have h_ne_alpha : Nonempty Alpha := ⟨φ (Classical.arbitrary Z, Classical.arbitrary U)⟩
    have hpau := paulin_hmm_concentration_sep (ν₁ := ν_emit) (ν₂ := ν_emit)
      hR hR hπ hπ hφ hφ
      (fun i ↦ by dsimp only [c₁]; split_ifs <;> [exact hA_nn; exact le_rfl])
      (fun j ↦ by dsimp only [c₂]; split_ifs <;> linarith)
      hbd₁ hbd₂ hs
    have hsum_sq :
        ∑ i : Fin K, (c₁ i + c₂ i) ^ 2 ≤ 4 * (maxScoreDiff cSub δ + 1) ^ 2 * (m + 1) := by
      have hcard₁ :
          (∑ i : Fin K, if a p ≤ i.1 ∧ i.1 < a' p then (1 : ℝ) else 0) ≤
            ((a' p - a p : ℕ) : ℝ) := by
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
        have hsub : (Finset.univ.filter fun i : Fin K ↦ a p ≤ i.1 ∧ i.1 < a' p).card ≤
            a' p - a p := by
          let g : Fin K → ℕ := fun i ↦ i.1 - a p
          refine (Finset.card_le_card_of_injOn g (fun i hi ↦ ?_)
            fun i hi j hj hij ↦ ?_).trans_eq (Finset.card_range _)
          · simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hi
            exact Finset.mem_coe.mpr (Finset.mem_range.mpr (by dsimp only [g]; omega))
          · simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hi hj
            exact Fin.ext (by dsimp only [g] at hij; omega)
        exact_mod_cast hsub
      have hcard₂ :
          (∑ j : Fin K, if b p ≤ j.1 ∧ j.1 < b' p then (1 : ℝ) else 0) ≤
            ((b' p - b p : ℕ) : ℝ) := by
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
        have hsub : (Finset.univ.filter fun j : Fin K ↦ b p ≤ j.1 ∧ j.1 < b' p).card ≤
            b' p - b p := by
          let g : Fin K → ℕ := fun j ↦ j.1 - b p
          refine (Finset.card_le_card_of_injOn g (fun j hj ↦ ?_)
            fun j₁ hj₁ j₂ hj₂ hij ↦ ?_).trans_eq (Finset.card_range _)
          · simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hj
            exact Finset.mem_coe.mpr (Finset.mem_range.mpr (by dsimp only [g]; omega))
          · simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hj₁ hj₂
            exact Fin.ext (by dsimp only [g] at hij; omega)
        exact_mod_cast hsub
      have hcard0 : (∑ j : Fin K, if j.1 = 0 then (1 : ℝ) else 0) ≤ 1 := by
        rw [Finset.sum_eq_single ⟨0, hK1⟩ (fun j _ hj ↦ by simp [Fin.ext_iff] at hj; simp [hj])
          (fun h ↦ absurd (Finset.mem_univ _) h)]; simp
      have hpt : ∀ i : Fin K, (c₁ i + c₂ i) ^ 2 ≤
          4 * (maxScoreDiff cSub δ + 1) ^ 2 *
            ((if a p ≤ i.1 ∧ i.1 < a' p then (1 : ℝ) else 0) +
             (if b p ≤ i.1 ∧ i.1 < b' p then (1 : ℝ) else 0) +
             (if i.1 = 0 then (1 : ℝ) else 0)) := fun i ↦ by
        dsimp only [c₁, c₂]
        split_ifs <;> nlinarith [hA_nn]
      calc ∑ i : Fin K, (c₁ i + c₂ i) ^ 2
          ≤ ∑ i : Fin K, 4 * (maxScoreDiff cSub δ + 1) ^ 2 *
              ((if a p ≤ i.1 ∧ i.1 < a' p then (1 : ℝ) else 0) +
               (if b p ≤ i.1 ∧ i.1 < b' p then (1 : ℝ) else 0) +
               (if i.1 = 0 then (1 : ℝ) else 0)) :=
            Finset.sum_le_sum fun i _ ↦ hpt i
        _ = 4 * (maxScoreDiff cSub δ + 1) ^ 2 *
              ((∑ i : Fin K, if a p ≤ i.1 ∧ i.1 < a' p then (1 : ℝ) else 0) +
               (∑ j : Fin K, if b p ≤ j.1 ∧ j.1 < b' p then (1 : ℝ) else 0) +
               (∑ j : Fin K, if j.1 = 0 then (1 : ℝ) else 0)) := by
            rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_add_distrib]
        _ ≤ 4 * (maxScoreDiff cSub δ + 1) ^ 2 * ((a' p - a p : ℕ) + (b' p - b p : ℕ) + 1) := by
            gcongr
        _ ≤ 4 * (maxScoreDiff cSub δ + 1) ^ 2 * ((m : ℝ) + 1) := by
            gcongr; exact_mod_cast hdiff_le p
    have hsum_sq_pos : 0 < ∑ i : Fin K, (c₁ i + c₂ i) ^ 2 := by
      let i₀ : Fin K := ⟨0, hK1⟩
      have hi₀ : 0 < (c₁ i₀ + c₂ i₀) ^ 2 := by
        have hc1 : 0 ≤ c₁ i₀ := by dsimp only [c₁]; split_ifs <;> [exact hA_nn; exact le_rfl]
        have hc2 : 1 ≤ c₂ i₀ := by
          dsimp only [c₂, i₀]; simp only [↓reduceIte]; split_ifs <;> linarith [hA_nn]
        nlinarith
      exact Finset.sum_pos' (fun i _ ↦ sq_nonneg _) ⟨i₀, Finset.mem_univ i₀, hi₀⟩
    have hdenom_le : 9 * tmixRR * ∑ i : Fin K, (c₁ i + c₂ i) ^ 2 ≤ v := by
      calc 9 * tmixRR * ∑ i : Fin K, (c₁ i + c₂ i) ^ 2
          ≤ 9 * tmixRR * (4 * (maxScoreDiff cSub δ + 1) ^ 2 * (m + 1)) :=
            mul_le_mul_of_nonneg_left hsum_sq (by positivity)
        _ = v := by dsimp only [v]; ring
    have hdenom_pos : 0 < 9 * tmixRR * ∑ i : Fin K, (c₁ i + c₂ i) ^ 2 := by positivity
    have hf_eq : ∀ ω' : ((ℕ → Z) × (ℕ → U)) × ((ℕ → Z) × (ℕ → U)),
        f (fun i ↦ hmmObs φ ω'.1 i.1) (fun i ↦ hmmObs φ ω'.2 i.1) =
          sliceScoreOM cSub δ (hmmObs φ ω'.1) (hmmObs φ ω'.2) (a p) (a' p) (b p) (b' p) :=
      fun _ ↦ rfl
    have hsub : {ω : ((ℕ → Z) × (ℕ → U)) × ((ℕ → Z) × (ℕ → U)) | s ≤ X p ω} ⊆
        {ω | s ≤ |f (fun i ↦ hmmObs φ ω.1 i.1) (fun i ↦ hmmObs φ ω.2 i.1) -
          ∫ ω', f (fun i ↦ hmmObs φ ω'.1 i.1) (fun i ↦ hmmObs φ ω'.2 i.1) ∂μ|} := by
      intro ω hω
      rw [Set.mem_ofPred_eq] at hω ⊢
      dsimp only [X] at hω
      simp_rw [hf_eq]
      exact hω.trans (le_abs_self _)
    have hexp_le : Real.exp (-2 * s ^ 2 / (9 * tmixRR * ∑ i : Fin K, (c₁ i + c₂ i) ^ 2)) ≤
        Real.exp (-2 * s ^ 2 / v) := by
      rw [Real.exp_le_exp]
      have h_div :
          2 * s ^ 2 / v ≤ 2 * s ^ 2 / (9 * tmixRR * ∑ i : Fin K, (c₁ i + c₂ i) ^ 2) :=
        div_le_div_of_nonneg_left (by positivity) hdenom_pos hdenom_le
      calc -2 * s ^ 2 / (9 * tmixRR * ∑ i : Fin K, (c₁ i + c₂ i) ^ 2)
          = -(2 * s ^ 2 / (9 * tmixRR * ∑ i : Fin K, (c₁ i + c₂ i) ^ 2)) := by ring
        _ ≤ -(2 * s ^ 2 / v) := neg_le_neg h_div
        _ = -2 * s ^ 2 / v := by ring
    exact (measureReal_mono hsub (measure_ne_top _ _)).trans
      (hpau.trans (mul_le_mul_of_nonneg_left hexp_le (by norm_num)))
  let t₀ : ℝ := Real.sqrt (v * Real.log (2 * (Fintype.card I : ℝ) * (m + 1) + 4) / 2)
  have harg_gt1 : 1 < 2 * (Fintype.card I : ℝ) * (m + 1) + 4 := by
    have : (0 : ℝ) ≤ 2 * (Fintype.card I : ℝ) * (m + 1) := by positivity
    linarith
  have hlog_pos : 0 < Real.log (2 * (Fintype.card I : ℝ) * (m + 1) + 4) := Real.log_pos harg_gt1
  have ht₀_pos : 0 < t₀ := Real.sqrt_pos.mpr (by positivity)
  have htail_M : μ.real {ω | t₀ < M ω} ≤
      (2 * (Fintype.card I : ℝ)) * (2 * (Fintype.card I : ℝ) * (m + 1) + 4)⁻¹ := by
    have hsub_union : {ω | t₀ < M ω} ⊆ ⋃ p ∈ (Finset.univ : Finset I), {ω | t₀ ≤ X p ω} := by
      intro ω hω
      have hne_u : (Finset.univ : Finset I).Nonempty := Finset.univ_nonempty_iff.mpr hI_ne
      rw [Set.mem_ofPred_eq, hM_eq ω] at hω
      obtain ⟨p₀, _, hp₀⟩ := Finset.exists_mem_eq_sup' hne_u (fun p ↦ X p ω)
      exact Set.mem_iUnion₂.mpr
        ⟨p₀, Finset.mem_univ p₀, by rw [Set.mem_ofPred_eq, ← hp₀]; exact hω.le⟩
    have hexp_t₀ : Real.exp (-2 * t₀ ^ 2 / v) = (2 * (Fintype.card I : ℝ) * (m + 1) + 4)⁻¹ := by
      have ht0_sq : t₀ ^ 2 = v * Real.log (2 * (Fintype.card I : ℝ) * (m + 1) + 4) / 2 :=
        Real.sq_sqrt (by positivity)
      have harg_eq : -2 * t₀ ^ 2 / v = -Real.log (2 * (Fintype.card I : ℝ) * (m + 1) + 4) := by
        rw [ht0_sq]; field_simp [hv_pos.ne']
      rw [harg_eq, Real.exp_neg,
        Real.exp_log (by linarith : 0 < 2 * (Fintype.card I : ℝ) * (m + 1) + 4)]
    refine (measureReal_mono hsub_union (measure_ne_top _ _)).trans
      ((measureReal_biUnion_finset_le (Finset.univ : Finset I) (fun p ↦ {ω | t₀ ≤ X p ω})).trans
        ?_)
    calc ∑ p ∈ (Finset.univ : Finset I), μ.real {ω | t₀ ≤ X p ω}
        ≤ ∑ _p ∈ (Finset.univ : Finset I), 2 * Real.exp (-2 * t₀ ^ 2 / v) :=
          Finset.sum_le_sum fun p _ ↦ htail p ht₀_pos
      _ = (2 * (Fintype.card I : ℝ)) * (2 * (Fintype.card I : ℝ) * (m + 1) + 4)⁻¹ := by
          rw [hexp_t₀, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring
  have hbad_small : (maxScore cSub δ * m) * μ.real {ω | t₀ < M ω} ≤ maxScore cSub δ := by
    have hfrac : (m : ℝ) * ((2 * (Fintype.card I : ℝ)) *
        (2 * (Fintype.card I : ℝ) * (m + 1) + 4)⁻¹) ≤ 1 := by
      have hdenom : 0 < 2 * (Fintype.card I : ℝ) * (m + 1) + 4 := by linarith
      rw [← div_eq_mul_inv, mul_div_assoc', div_le_one hdenom]
      have hI_nonneg : (0 : ℝ) ≤ Fintype.card I := Nat.cast_nonneg _
      nlinarith
    calc (maxScore cSub δ * m) * μ.real {ω | t₀ < M ω}
        ≤ (maxScore cSub δ * m) * ((2 * (Fintype.card I : ℝ)) *
            (2 * (Fintype.card I : ℝ) * (m + 1) + 4)⁻¹) :=
          mul_le_mul_of_nonneg_left htail_M (mul_nonneg hF_nn (Nat.cast_nonneg m))
      _ = maxScore cSub δ * ((m : ℝ) * ((2 * (Fintype.card I : ℝ)) *
            (2 * (Fintype.card I : ℝ) * (m + 1) + 4)⁻¹)) := by ring
      _ ≤ maxScore cSub δ * 1 := mul_le_mul_of_nonneg_left hfrac hF_nn
      _ = maxScore cSub δ := mul_one _
  let E := {ω | t₀ < M ω}
  have hE_meas : MeasurableSet E := measurableSet_lt measurable_const hM_meas
  have hlow : ∫ ω in Eᶜ, M ω ∂μ ≤ t₀ := by
    have h1 := setIntegral_mono_on hM_int.integrableOn (integrable_const t₀).integrableOn
      hE_meas.compl fun ω hω ↦ not_lt.mp hω
    rw [setIntegral_const, smul_eq_mul] at h1
    exact h1.trans (mul_le_of_le_one_left ht₀_pos.le
      ((measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ))
  have hhigh : ∫ ω in E, M ω ∂μ ≤ (maxScore cSub δ * m) * μ.real E := by
    have h1 := setIntegral_mono_on hM_int.integrableOn
      (integrable_const (maxScore cSub δ * m)).integrableOn hE_meas
      fun ω _ ↦ (le_abs_self _).trans (hM_bound ω)
    rw [setIntegral_const, smul_eq_mul, mul_comm] at h1
    exact h1
  rw [← integral_add_compl hE_meas hM_int]; linarith

end SliceMaxFluctuation

end Papers.arxiv_2609_21985
