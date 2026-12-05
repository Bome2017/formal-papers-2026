module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexandros Kouridakis, Anay Mehrotra, Alkis
   Kalavasis, Constantine Caramanis, "Linear Regression with Unknown Truncation Beyond Gaussian
   Features", arXiv:2602.12534 (v2), https://arxiv.org/abs/2602.12534. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2602_12534.GradientSampler
public import Papers.arxiv_2602_12534.PSGDConvergence

import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Measure.Prod

/-!
# Joint Measurability and Product-Slice Independence Helpers

Borel measurability and probabilistic independence lemmas supporting the two-phase pipeline of
Algorithm 1 (`alg:wStar`), Theorem 3.1 (`thm:main`), and Theorem D.2 (`thm:reduction`) in
*Linear Regression with Unknown Truncation Beyond Gaussian Features* (`arXiv:2602.12534v2`):

1. **Joint continuity of moving-ball metric projection**:
   `metricProj_closedBall_eq_add`, `continuous_metricProj_closedBall`.
2. **Joint measurability of DGT19, gradient sampler, and boosted PSGD**:
   `measurable_dgtFallbackPoint`, `measurable_dgtTruncatedGaussianMeasure_joint`,
   `measurable_gradientSamplerVec_joint`, `measurable_psgdOracleIterates_joint`,
   `measurable_psgdOraclePostAvg_joint`, `measurable_boostedPSGD_joint`.
3. **Slice laws and `IndepFun` disintegration**:
   `hasLaw_pi_of_iIndepFun`, `indepFun_pi_disjoint_slices`,
   `indepFun_prod_swap_four`, `measureReal_indepFun_good_ge`.

## Main declarations

- `Papers.«arxiv-2602.12534».continuous_metricProj_closedBall`
- `Papers.«arxiv-2602.12534».measurable_dgtTruncatedGaussianMeasure_joint`
- `Papers.«arxiv-2602.12534».measurable_gradientSamplerVec_joint`
- `Papers.«arxiv-2602.12534».measurable_boostedPSGD_joint`
- `Papers.«arxiv-2602.12534».hasLaw_pi_of_iIndepFun`
- `Papers.«arxiv-2602.12534».indepFun_pi_disjoint_slices`
- `Papers.«arxiv-2602.12534».indepFun_prod_swap_four`
- `Papers.«arxiv-2602.12534».measureReal_indepFun_good_ge`

## Source correspondence

- Supporting measurability & Fubini composition infrastructure for `alg:wStar`, `thm:reduction`,
  `thm:main`, and `cor:knownSurvivalSet`.

-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Set Real Filter TauCeti.Probability
open scoped BigOperators ENNReal NNReal InnerProductSpace Topology

namespace Papers.arxiv_2602_12534

private abbrev Euc (d : ℕ) := EuclideanSpace ℝ (Fin d)

/-! ### Section 1: Moving-ball metric projection and joint DGT19 / PSGD measurability -/

section JointMeasurability

/-- Translation equivariance of Hilbert metric projection onto closed balls of radius `r ≥ 0`. -/
theorem metricProj_closedBall_eq_add {d : ℕ} (c x : EuclideanSpace ℝ (Fin d)) {r : ℝ}
    (hr : 0 ≤ r) :
    Optimization.metricProj (Metric.closedBall c r) x =
      c + Optimization.metricProj (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) r) (x - c) := by
  have hne0 : (Metric.closedBall (0 : Euc d) r).Nonempty := ⟨0, by simp [hr]⟩
  have hneC : (Metric.closedBall c r).Nonempty := ⟨c, by simp [hr]⟩
  set p := Optimization.metricProj (Metric.closedBall (0 : Euc d) r) (x - c)
  have hp_mem : p ∈ Metric.closedBall (0 : Euc d) r :=
    Optimization.metricProj_mem hne0 Metric.isClosed_closedBall (convex_closedBall _ _) (x - c)
  have hp_vi : ∀ y ∈ Metric.closedBall (0 : Euc d) r, ⟪(x - c) - p, y - p⟫_ℝ ≤ 0 :=
    fun y hy ↦ Optimization.inner_sub_metricProj_le_zero hne0 Metric.isClosed_closedBall
      (convex_closedBall _ _) (x - c) hy
  symm
  refine (Optimization.eq_metricProj_iff hneC Metric.isClosed_closedBall
    (convex_closedBall _ _)).mpr ⟨?_, fun y hy ↦ ?_⟩
  · simpa [Metric.mem_closedBall, dist_eq_norm] using hp_mem
  · have hy0 : y - c ∈ Metric.closedBall (0 : Euc d) r := by
      simpa [Metric.mem_closedBall, dist_eq_norm] using hy
    have h := hp_vi (y - c) hy0
    rwa [show (x - c) - p = x - (c + p) by abel,
      show (y - c) - p = y - (c + p) by abel] at h

/-- Joint continuity of `(c, x) ↦ Optimization.metricProj (Metric.closedBall c r) x` for
`0 ≤ r`. -/
theorem continuous_metricProj_closedBall {d : ℕ} {r : ℝ} (hr : 0 ≤ r) :
    Continuous (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      Optimization.metricProj (Metric.closedBall p.1 r) p.2) := by
  have heq : (fun p : Euc d × Euc d ↦ Optimization.metricProj (Metric.closedBall p.1 r) p.2) =
      fun p ↦ p.1 + Optimization.metricProj (Metric.closedBall (0 : Euc d) r) (p.2 - p.1) :=
    funext fun p ↦ metricProj_closedBall_eq_add p.1 p.2 hr
  rw [heq]
  exact continuous_fst.add
    ((Optimization.continuous_metricProj _).comp (continuous_snd.sub continuous_fst))

private lemma dgtFallbackPoint_eq {k : ℕ} (l r : Fin k → ℝ) :
    dgtFallbackPoint l r = @dite ℝ (∃ i : Fin k, l i ≤ r i) (Classical.propDecidable _)
      (fun h ↦ l (Classical.choose h)) (fun _ ↦ 0) := rfl

private lemma dgtCellPeak_eq {k : ℕ} (l r : Fin k → ℝ) (μ R₀ : ℝ) (N : ℕ) (i : Fin k)
    (s : Fin N) :
    dgtCellPeak l r μ R₀ N i s = gaussianPDFReal μ 1
      (max (dgtCellLeft l r μ R₀ N i s) (min μ (dgtCellRight l r μ R₀ N i s))) := rfl

private lemma dgtTruncatedGaussianMeasure_eq {k : ℕ} (l r : Fin k → ℝ) (μ ζ : ℝ) :
    dgtTruncatedGaussianMeasure l r μ ζ =
      let S := ⋃ i : Fin k, Set.Icc (l i) (r i)
      let a := (gaussianReal μ 1).real S
      @ite (Measure ℝ) (0 < a ∧ 0 < ζ) (Classical.propDecidable _)
        (let R₀ := dgtWindowRadius a ζ; let N := dgtSubdivisions a ζ; let L := dgtTrialCount k ζ
         let S₀ := S ∩ Set.Icc (μ - R₀) (μ + R₀)
         let p_acc := (gaussianReal μ 1).real S₀ / dgtEnvelopeMass l r μ R₀ N
         let q_rej := (1 - p_acc) ^ L
         ENNReal.ofReal (1 - q_rej) • truncatedNormalMeasure μ 1 S₀ +
           ENNReal.ofReal q_rej • dgtProposalMeasure l r μ R₀ N)
        (@ite (Measure ℝ) (0 < a) (Classical.propDecidable _) (truncatedNormalMeasure μ 1 S)
          (@ite (Measure ℝ) (∃ i : Fin k, l i ≤ r i) (Classical.propDecidable _)
            (Measure.dirac (dgtFallbackPoint l r)) (gaussianReal 0 1))) := rfl

private lemma psgdOracleIterates_succ_eq {d : ℕ} {Ξ : Type*} {T : ℕ}
    (P_set : Set (EuclideanSpace ℝ (Fin d))) (κ : ℝ) (w0 : EuclideanSpace ℝ (Fin d))
    (G : EuclideanSpace ℝ (Fin d) → Ξ → EuclideanSpace ℝ (Fin d)) (ξ : Fin T → Ξ) (s : ℕ) :
    psgdOracleIterates P_set κ w0 G ξ (s + 1) =
      Optimization.metricProj P_set (psgdOracleIterates P_set κ w0 G ξ s -
        psgdStepSize κ s • if hs : s < T then
          G (psgdOracleIterates P_set κ w0 G ξ s) (ξ ⟨s, hs⟩) else 0) := rfl

private lemma measurable_of_fintype_cover_joint {X Y ι : Type*} [MeasurableSpace X]
    [MeasurableSpace Y] [Finite ι] (A : ι → Set X) (g : ι → X → Y)
    (hA_m : ∀ k, MeasurableSet (A k)) (hcover : ∀ x, ∃ k, x ∈ A k)
    (hg_m : ∀ k, Measurable (g k)) {f : X → Y} (heq : ∀ k, ∀ x ∈ A k, f x = g k x) :
    Measurable f := by
  intro s hs
  have hpre : f ⁻¹' s = ⋃ k : ι, A k ∩ g k ⁻¹' s := by
    ext x; constructor
    · intro hx; obtain ⟨k, hxk⟩ := hcover x
      exact Set.mem_iUnion.mpr ⟨k, hxk, by simpa [heq k x hxk] using hx⟩
    · intro hx; obtain ⟨k, hxk, hgx⟩ := Set.mem_iUnion.mp hx
      simpa [heq k x hxk] using hgx
  rw [hpre]
  exact MeasurableSet.iUnion fun k ↦ (hA_m k).inter ((hg_m k) hs)

/-- Joint Borel measurability of `dgtFallbackPoint` in `(l, r)`. -/
theorem measurable_dgtFallbackPoint (kS : ℕ) :
    Measurable (fun p : (Fin kS → ℝ) × (Fin kS → ℝ) ↦ dgtFallbackPoint p.1 p.2) := by
  classical
  let A : (Fin kS → Bool) → Set ((Fin kS → ℝ) × (Fin kS → ℝ)) := fun b ↦
    ⋂ i : Fin kS, if b i then {p | p.1 i ≤ p.2 i} else {p | ¬ p.1 i ≤ p.2 i}
  let g : (Fin kS → Bool) → (Fin kS → ℝ) × (Fin kS → ℝ) → ℝ := fun b p ↦
    if hb : ∃ i : Fin kS, b i = true then p.1 (Classical.choose hb) else 0
  refine measurable_of_fintype_cover_joint A g ?_ ?_ ?_ ?_
  · intro b
    refine MeasurableSet.iInter fun i ↦ ?_
    by_cases hbi : b i = true
    · simp only [hbi, ↓reduceIte]
      exact measurableSet_le ((measurable_pi_apply i).comp measurable_fst)
        ((measurable_pi_apply i).comp measurable_snd)
    · simp only [Bool.eq_false_iff.mpr hbi, Bool.false_eq_true, ↓reduceIte]
      exact (measurableSet_le ((measurable_pi_apply i).comp measurable_fst)
        ((measurable_pi_apply i).comp measurable_snd)).compl
  · intro p
    refine ⟨fun i ↦ decide (p.1 i ≤ p.2 i), Set.mem_iInter.mpr fun i ↦ ?_⟩
    by_cases hi : p.1 i ≤ p.2 i
    · simp only [decide_eq_true hi, ↓reduceIte]; exact hi
    · simp only [decide_eq_false hi, Bool.false_eq_true, ↓reduceIte]; exact hi
  · intro b
    by_cases hb : ∃ i : Fin kS, b i = true
    · simp only [g, dite_eq_left hb]
      exact (measurable_pi_apply (Classical.choose hb)).comp measurable_fst
    · simp only [g, dite_eq_right hb]; exact measurable_const
  · intro b p hp
    have hpred : (fun i : Fin kS ↦ p.1 i ≤ p.2 i) = fun i : Fin kS ↦ b i = true := by
      ext i; have hi := Set.mem_iInter.mp hp i
      by_cases hbi : b i = true
      · simp only [hbi, ↓reduceIte] at hi
        change p.1 i ≤ p.2 i at hi
        exact ⟨fun _ ↦ hbi, fun _ ↦ hi⟩
      · have hbf : b i = false := Bool.eq_false_iff.mpr hbi
        simp only [hbf, Bool.false_eq_true, ↓reduceIte] at hi
        change ¬ p.1 i ≤ p.2 i at hi
        exact ⟨fun h ↦ absurd h hi, fun h ↦ absurd h hbi⟩
    have hex_iff : (∃ i : Fin kS, p.1 i ≤ p.2 i) ↔ (∃ i : Fin kS, b i = true) := by
      simp [hpred]
    rw [dgtFallbackPoint_eq]; dsimp only [g]
    by_cases hb : ∃ i : Fin kS, b i = true
    · have hp_ex : ∃ i : Fin kS, p.1 i ≤ p.2 i := hex_iff.mpr hb
      rw [dite_eq_left hb, dite_eq_left hp_ex]
      grind
    · have hp_no : ¬ ∃ i : Fin kS, p.1 i ≤ p.2 i := fun h ↦ hb (hex_iff.mp h)
      rw [dite_eq_right hb, dite_eq_right hp_no]

private abbrev DgtParam (kS : ℕ) := (Fin kS → ℝ) × (Fin kS → ℝ) × ℝ

private lemma continuous_gaussianPDFReal_pair :
    Continuous (fun p : ℝ × ℝ ↦ gaussianPDFReal p.1 1 p.2) := by
  simp only [gaussianPDFReal_def, NNReal.coe_one, mul_one]; fun_prop

private lemma measurable_gaussianReal_iUnion_Icc_inter (kS : ℕ) {E : Set ℝ}
    (hE : MeasurableSet E) :
    Measurable (fun q : DgtParam kS ↦
      (gaussianReal q.2.2 1) ((⋃ i : Fin kS, Set.Icc (q.1 i) (q.2.1 i)) ∩ E)) := by
  set A : Set (DgtParam kS × ℝ) :=
    (⋃ i : Fin kS, {p : DgtParam kS × ℝ | p.1.1 i ≤ p.2} ∩
      {p : DgtParam kS × ℝ | p.2 ≤ p.1.2.1 i}) ∩ (E.preimage Prod.snd)
  have hm_l (i : Fin kS) : Measurable (fun p : DgtParam kS × ℝ ↦ p.1.1 i) :=
    (measurable_pi_apply i).comp (measurable_fst.comp measurable_fst)
  have hm_r (i : Fin kS) : Measurable (fun p : DgtParam kS × ℝ ↦ p.1.2.1 i) :=
    (measurable_pi_apply i).comp (measurable_fst.comp (measurable_snd.comp measurable_fst))
  have hA : MeasurableSet A :=
    (MeasurableSet.iUnion fun i ↦
      (measurableSet_le (hm_l i) measurable_snd).inter
        (measurableSet_le measurable_snd (hm_r i))).inter (hE.preimage measurable_snd)
  have heq : (fun q : DgtParam kS ↦
      (gaussianReal q.2.2 1) ((⋃ i : Fin kS, Set.Icc (q.1 i) (q.2.1 i)) ∩ E)) =
      fun q ↦ ∫⁻ z, A.indicator (fun p ↦ ENNReal.ofReal (gaussianPDFReal p.1.2.2 1 p.2))
        (q, z) := by
    ext q
    have hS : MeasurableSet (⋃ i : Fin kS, Set.Icc (q.1 i) (q.2.1 i)) :=
      MeasurableSet.iUnion fun _ ↦ measurableSet_Icc
    rw [gaussianReal_of_var_ne_zero _ one_ne_zero, withDensity_apply' _ _,
      ← lintegral_indicator (hS.inter hE)]
    refine lintegral_congr fun z ↦ ?_
    by_cases hz : z ∈ (⋃ i : Fin kS, Set.Icc (q.1 i) (q.2.1 i)) ∩ E
    · have hzA : (q, z) ∈ A := by
        obtain ⟨⟨i, hi1, hi2⟩, hzE⟩ := by simpa [Set.mem_iUnion] using hz
        exact ⟨Set.mem_iUnion.mpr ⟨i, hi1, hi2⟩, hzE⟩
      rw [Set.indicator_of_mem hz, Set.indicator_of_mem hzA, gaussianPDF_def]
    · have hzA : (q, z) ∉ A := fun h ↦ hz (by
        obtain ⟨hi, hzE⟩ := h; obtain ⟨i, hi1, hi2⟩ := Set.mem_iUnion.mp hi
        exact ⟨Set.mem_iUnion.mpr ⟨i, hi1, hi2⟩, hzE⟩)
      rw [Set.indicator_of_notMem hz, Set.indicator_of_notMem hzA]
  rw [heq]
  have hf : Measurable (fun p : DgtParam kS × ℝ ↦
      ENNReal.ofReal (gaussianPDFReal p.1.2.2 1 p.2)) :=
    (continuous_gaussianPDFReal_pair.comp
      ((continuous_snd.comp (continuous_snd.comp continuous_fst)).prodMk
        continuous_snd)).measurable.ennreal_ofReal
  exact (hf.indicator hA).lintegral_prod_right'

private lemma measurable_dgtCell_joint_param (kS : ℕ) (N : ℕ) (i : Fin kS) (s : Fin N) :
    Measurable (fun q : DgtParam kS × ℝ ↦ dgtCellLeft q.1.1 q.1.2.1 q.1.2.2 q.2 N i s) ∧
      Measurable (fun q : DgtParam kS × ℝ ↦ dgtCellRight q.1.1 q.1.2.1 q.1.2.2 q.2 N i s) ∧
      Measurable (fun q : DgtParam kS × ℝ ↦ dgtCellPeak q.1.1 q.1.2.1 q.1.2.2 q.2 N i s) := by
  have hL_i : Measurable (fun q : DgtParam kS × ℝ ↦ q.1.1 i) :=
    (measurable_pi_apply i).comp (measurable_fst.comp measurable_fst)
  have hR_i : Measurable (fun q : DgtParam kS × ℝ ↦ q.1.2.1 i) :=
    (measurable_pi_apply i).comp (measurable_fst.comp (measurable_snd.comp measurable_fst))
  have hμ : Measurable (fun q : DgtParam kS × ℝ ↦ q.1.2.2) :=
    measurable_snd.comp (measurable_snd.comp measurable_fst)
  have hc : Measurable (fun q : DgtParam kS × ℝ ↦ max (q.1.1 i) (q.1.2.2 - q.2)) :=
    hL_i.max (hμ.sub measurable_snd)
  have hd : Measurable (fun q : DgtParam kS × ℝ ↦ min (q.1.2.1 i) (q.1.2.2 + q.2)) :=
    hR_i.min (hμ.add measurable_snd)
  have hmL : Measurable (fun q : DgtParam kS × ℝ ↦
      dgtCellLeft q.1.1 q.1.2.1 q.1.2.2 q.2 N i s) :=
    hc.add (measurable_const.mul ((hd.sub hc).max measurable_const))
  have hmR : Measurable (fun q : DgtParam kS × ℝ ↦
      dgtCellRight q.1.1 q.1.2.1 q.1.2.2 q.2 N i s) :=
    hc.add (measurable_const.mul ((hd.sub hc).max measurable_const))
  have hmP : Measurable (fun q : DgtParam kS × ℝ ↦
      dgtCellPeak q.1.1 q.1.2.1 q.1.2.2 q.2 N i s) := by
    simp only [dgtCellPeak_eq, gaussianPDFReal_def, NNReal.coe_one, mul_one]
    exact measurable_const.mul (Real.measurable_exp.comp
      ((((hmL.max (hμ.min hmR)).sub hμ).pow_const 2).neg.div_const 2))
  exact ⟨hmL, hmR, hmP⟩

private lemma measurable_dgtEnvelope_joint_param (kS : ℕ) (N : ℕ) :
    Measurable (fun p : (DgtParam kS × ℝ) × ℝ ↦
      dgtEnvelope p.1.1.1 p.1.1.2.1 p.1.1.2.2 p.1.2 N p.2) := by
  simp only [dgtEnvelope_def]
  refine Finset.measurable_sum _ fun i _ ↦ Finset.measurable_sum _ fun s _ ↦ ?_
  obtain ⟨hmL0, hmR0, hmP0⟩ := measurable_dgtCell_joint_param kS N i s
  have hmFst : Measurable (Prod.fst : (DgtParam kS × ℝ) × ℝ → DgtParam kS × ℝ) := measurable_fst
  have hmL := hmL0.comp hmFst; have hmR := hmR0.comp hmFst; have hmP := hmP0.comp hmFst
  have hset : MeasurableSet {p : (DgtParam kS × ℝ) × ℝ |
      dgtCellLeft p.1.1.1 p.1.1.2.1 p.1.1.2.2 p.1.2 N i s < p.2 ∧
        p.2 ≤ dgtCellRight p.1.1.1 p.1.1.2.1 p.1.1.2.2 p.1.2 N i s} :=
    (measurableSet_lt hmL measurable_snd).inter (measurableSet_le measurable_snd hmR)
  rw [show (fun p : (DgtParam kS × ℝ) × ℝ ↦
      (Set.Ioc (dgtCellLeft p.1.1.1 p.1.1.2.1 p.1.1.2.2 p.1.2 N i s)
        (dgtCellRight p.1.1.1 p.1.1.2.1 p.1.1.2.2 p.1.2 N i s)).indicator
        (fun _ ↦ dgtCellPeak p.1.1.1 p.1.1.2.1 p.1.1.2.2 p.1.2 N i s) p.2) =
      {p : (DgtParam kS × ℝ) × ℝ |
        dgtCellLeft p.1.1.1 p.1.1.2.1 p.1.1.2.2 p.1.2 N i s < p.2 ∧
          p.2 ≤ dgtCellRight p.1.1.1 p.1.1.2.1 p.1.1.2.2 p.1.2 N i s}.indicator
        (fun p ↦ dgtCellPeak p.1.1.1 p.1.1.2.1 p.1.1.2.2 p.1.2 N i s) from funext fun p ↦ by
    by_cases hp : dgtCellLeft p.1.1.1 p.1.1.2.1 p.1.1.2.2 p.1.2 N i s < p.2 ∧
        p.2 ≤ dgtCellRight p.1.1.1 p.1.1.2.1 p.1.1.2.2 p.1.2 N i s
    · rw [Set.indicator_of_mem (show p.2 ∈ Set.Ioc _ _ from hp), Set.indicator_of_mem hp]
    · rw [Set.indicator_of_notMem (show p.2 ∉ Set.Ioc _ _ from hp), Set.indicator_of_notMem hp]]
  exact hmP.indicator hset

private lemma measurable_dgtEnvelopeMass_joint_param (kS : ℕ) (N : ℕ) :
    Measurable (fun q : DgtParam kS × ℝ ↦ dgtEnvelopeMass q.1.1 q.1.2.1 q.1.2.2 q.2 N) := by
  simp only [dgtEnvelopeMass_def]
  refine Finset.measurable_sum _ fun i _ ↦ Finset.measurable_sum _ fun s _ ↦ ?_
  obtain ⟨hmL, hmR, hmP⟩ := measurable_dgtCell_joint_param kS N i s
  exact hmP.mul (hmR.sub hmL)

private lemma measurable_dgtProposalMeasure_eval_joint_param (kS : ℕ) (N : ℕ) {E : Set ℝ}
    (hE : MeasurableSet E) :
    Measurable (fun q : DgtParam kS × ℝ ↦
      dgtProposalMeasure q.1.1 q.1.2.1 q.1.2.2 q.2 N E) := by
  rw [show (fun q : DgtParam kS × ℝ ↦ dgtProposalMeasure q.1.1 q.1.2.1 q.1.2.2 q.2 N E) =
      fun q ↦ ∫⁻ z, ENNReal.ofReal
        (dgtEnvelope q.1.1 q.1.2.1 q.1.2.2 q.2 N z /
          dgtEnvelopeMass q.1.1 q.1.2.1 q.1.2.2 q.2 N) ∂(volume.restrict E) from
    funext fun q ↦ by rw [dgtProposalMeasure_def, withDensity_apply _ hE]]
  exact (((measurable_dgtEnvelope_joint_param kS N).div
    ((measurable_dgtEnvelopeMass_joint_param kS N).comp
      measurable_fst)).ennreal_ofReal).lintegral_prod_right'

private lemma measurable_dgtS0_set_joint (kS : ℕ) (ζ : ℝ) {E : Set ℝ} (hE : MeasurableSet E) :
    let S : DgtParam kS → Set ℝ := fun q ↦ ⋃ i : Fin kS, Set.Icc (q.1 i) (q.2.1 i)
    let R : DgtParam kS → ℝ := fun q ↦ dgtWindowRadius ((gaussianReal q.2.2 1).real (S q)) ζ
    Measurable (fun q : DgtParam kS ↦
      (gaussianReal q.2.2 1) ((S q ∩ Set.Icc (q.2.2 - R q) (q.2.2 + R q)) ∩ E)) := by
  intro S R
  have hm_a : Measurable (fun q : DgtParam kS ↦ (gaussianReal q.2.2 1).real (S q)) := by
    have h := (measurable_gaussianReal_iUnion_Icc_inter kS MeasurableSet.univ).ennreal_toReal
    simpa [measureReal_def, Set.inter_univ] using h
  have hm_R : Measurable R := ((Real.measurable_log.comp (measurable_const.div
    (hm_a.mul measurable_const))).sqrt).const_mul 2
  set A : Set (DgtParam kS × ℝ) :=
    ((⋃ i : Fin kS, {p : DgtParam kS × ℝ | p.1.1 i ≤ p.2} ∩
        {p : DgtParam kS × ℝ | p.2 ≤ p.1.2.1 i}) ∩
      ({p : DgtParam kS × ℝ | p.1.2.2 - R p.1 ≤ p.2} ∩
        {p : DgtParam kS × ℝ | p.2 ≤ p.1.2.2 + R p.1})) ∩ (E.preimage Prod.snd)
  have hm_l (i : Fin kS) : Measurable (fun p : DgtParam kS × ℝ ↦ p.1.1 i) :=
    (measurable_pi_apply i).comp (measurable_fst.comp measurable_fst)
  have hm_r (i : Fin kS) : Measurable (fun p : DgtParam kS × ℝ ↦ p.1.2.1 i) :=
    (measurable_pi_apply i).comp (measurable_fst.comp (measurable_snd.comp measurable_fst))
  have hm_μ : Measurable (fun p : DgtParam kS × ℝ ↦ p.1.2.2) :=
    measurable_snd.comp (measurable_snd.comp measurable_fst)
  have hA : MeasurableSet A :=
    ((MeasurableSet.iUnion fun i ↦
      (measurableSet_le (hm_l i) measurable_snd).inter
        (measurableSet_le measurable_snd (hm_r i))).inter
      ((measurableSet_le (hm_μ.sub (hm_R.comp measurable_fst)) measurable_snd).inter
        (measurableSet_le measurable_snd (hm_μ.add (hm_R.comp measurable_fst))))).inter
      (hE.preimage measurable_snd)
  rw [show (fun q : DgtParam kS ↦
      (gaussianReal q.2.2 1) ((S q ∩ Set.Icc (q.2.2 - R q) (q.2.2 + R q)) ∩ E)) = fun q ↦
      ∫⁻ z, A.indicator (fun p ↦ ENNReal.ofReal (gaussianPDFReal p.1.2.2 1 p.2)) (q, z) from
    funext fun q ↦ by
      have hS_m : MeasurableSet (S q) := MeasurableSet.iUnion fun _ ↦ measurableSet_Icc
      rw [gaussianReal_of_var_ne_zero _ one_ne_zero, withDensity_apply' _ _,
        ← lintegral_indicator ((hS_m.inter measurableSet_Icc).inter hE)]
      refine lintegral_congr fun z ↦ ?_
      by_cases hz : z ∈ (S q ∩ Set.Icc (q.2.2 - R q) (q.2.2 + R q)) ∩ E
      · obtain ⟨i, hi1, hi2⟩ := Set.mem_iUnion.mp hz.1.1
        have hz_i : (q, z) ∈ ⋃ i : Fin kS, {p : DgtParam kS × ℝ | p.1.1 i ≤ p.2} ∩
            {p : DgtParam kS × ℝ | p.2 ≤ p.1.2.1 i} :=
          Set.mem_iUnion.mpr ⟨i, hi1, hi2⟩
        have hzA : (q, z) ∈ A := ⟨⟨hz_i, hz.1.2.1, hz.1.2.2⟩, hz.2⟩
        rw [Set.indicator_of_mem hz, Set.indicator_of_mem hzA, gaussianPDF_def]
      · have hzA : (q, z) ∉ A := fun h ↦ hz (by
          obtain ⟨⟨hi, hw1, hw2⟩, hzE⟩ := h; obtain ⟨i, hi1, hi2⟩ := Set.mem_iUnion.mp hi
          exact ⟨⟨Set.mem_iUnion.mpr ⟨i, hi1, hi2⟩, hw1, hw2⟩, hzE⟩)
        rw [Set.indicator_of_notMem hz, Set.indicator_of_notMem hzA]]
  have hf : Measurable (fun p : DgtParam kS × ℝ ↦
      ENNReal.ofReal (gaussianPDFReal p.1.2.2 1 p.2)) :=
    (continuous_gaussianPDFReal_pair.comp
      ((continuous_snd.comp (continuous_snd.comp continuous_fst)).prodMk
        continuous_snd)).measurable.ennreal_ofReal
  exact (hf.indicator hA).lintegral_prod_right'

private lemma measurable_dgtWindowRadius_joint (kS : ℕ) (ζ : ℝ) :
    Measurable (fun q : DgtParam kS ↦ dgtWindowRadius
      ((gaussianReal q.2.2 1).real (⋃ i : Fin kS, Set.Icc (q.1 i) (q.2.1 i))) ζ) := by
  have hm_a : Measurable (fun q : DgtParam kS ↦
      (gaussianReal q.2.2 1).real (⋃ i : Fin kS, Set.Icc (q.1 i) (q.2.1 i))) := by
    have h := (measurable_gaussianReal_iUnion_Icc_inter kS MeasurableSet.univ).ennreal_toReal
    simpa [measureReal_def, Set.inter_univ] using h
  exact ((Real.measurable_log.comp (measurable_const.div
    (hm_a.mul measurable_const))).sqrt).const_mul 2

private lemma measurable_dgtBranch1_joint (kS : ℕ) (ζ : ℝ) {E : Set ℝ} (hE : MeasurableSet E) :
    let S : DgtParam kS → Set ℝ := fun q ↦ ⋃ i : Fin kS, Set.Icc (q.1 i) (q.2.1 i)
    let R : DgtParam kS → ℝ := fun q ↦ dgtWindowRadius ((gaussianReal q.2.2 1).real (S q)) ζ
    let N : DgtParam kS → ℕ := fun q ↦ dgtSubdivisions ((gaussianReal q.2.2 1).real (S q)) ζ
    Measurable (fun q : DgtParam kS ↦
      ENNReal.ofReal (1 - (1 - (gaussianReal q.2.2 1).real
          (S q ∩ Set.Icc (q.2.2 - R q) (q.2.2 + R q)) /
        dgtEnvelopeMass q.1 q.2.1 q.2.2 (R q) (N q)) ^ dgtTrialCount kS ζ) *
        truncatedNormalMeasure q.2.2 1 (S q ∩ Set.Icc (q.2.2 - R q) (q.2.2 + R q)) E +
      ENNReal.ofReal ((1 - (gaussianReal q.2.2 1).real
          (S q ∩ Set.Icc (q.2.2 - R q) (q.2.2 + R q)) /
        dgtEnvelopeMass q.1 q.2.1 q.2.2 (R q) (N q)) ^ dgtTrialCount kS ζ) *
        dgtProposalMeasure q.1 q.2.1 q.2.2 (R q) (N q) E) := by
  intro S R N
  have hm_R : Measurable R := measurable_dgtWindowRadius_joint kS ζ
  have hm_N : Measurable N :=
    (((hm_R.const_mul 2).mul (hm_R.add measurable_const)).nat_ceil).add measurable_const
  have hm_arg : Measurable (fun q : DgtParam kS ↦ ((q, R q), N q)) :=
    (measurable_id'.prodMk hm_R).prodMk hm_N
  have hm_W_pair : Measurable (fun p : (DgtParam kS × ℝ) × ℕ ↦
      dgtEnvelopeMass p.1.1.1 p.1.1.2.1 p.1.1.2.2 p.1.2 p.2) :=
    measurable_from_prod_countable_left fun n ↦ measurable_dgtEnvelopeMass_joint_param kS n
  have hm_W_raw := hm_W_pair.comp hm_arg
  have hm_W : Measurable (fun q : DgtParam kS ↦
      dgtEnvelopeMass q.1 q.2.1 q.2.2 (R q) (N q)) := hm_W_raw
  have hm_S0_real : Measurable (fun q : DgtParam kS ↦
      (gaussianReal q.2.2 1).real (S q ∩ Set.Icc (q.2.2 - R q) (q.2.2 + R q))) := by
    rw [show (fun q : DgtParam kS ↦
        (gaussianReal q.2.2 1).real (S q ∩ Set.Icc (q.2.2 - R q) (q.2.2 + R q))) = fun q ↦
        ((gaussianReal q.2.2 1) ((S q ∩ Set.Icc (q.2.2 - R q) (q.2.2 + R q)) ∩ Set.univ)).toReal
        from funext fun q ↦ by rw [inter_univ, measureReal_def]]
    exact (measurable_dgtS0_set_joint kS ζ MeasurableSet.univ).ennreal_toReal
  have hm_q : Measurable (fun q : DgtParam kS ↦
      (1 - (gaussianReal q.2.2 1).real (S q ∩ Set.Icc (q.2.2 - R q) (q.2.2 + R q)) /
        dgtEnvelopeMass q.1 q.2.1 q.2.2 (R q) (N q)) ^ dgtTrialCount kS ζ) :=
    (measurable_const.sub (hm_S0_real.div hm_W)).pow_const _
  have hm_propE_pair : Measurable (fun p : (DgtParam kS × ℝ) × ℕ ↦
      dgtProposalMeasure p.1.1.1 p.1.1.2.1 p.1.1.2.2 p.1.2 p.2 E) :=
    measurable_from_prod_countable_left fun n ↦
      measurable_dgtProposalMeasure_eval_joint_param kS n hE
  have hm_propE_raw := hm_propE_pair.comp hm_arg
  have hm_propE : Measurable (fun q : DgtParam kS ↦
      dgtProposalMeasure q.1 q.2.1 q.2.2 (R q) (N q) E) := hm_propE_raw
  have hm_tnS0E : Measurable (fun q : DgtParam kS ↦
      truncatedNormalMeasure q.2.2 1 (S q ∩ Set.Icc (q.2.2 - R q) (q.2.2 + R q)) E) := by
    rw [show (fun q : DgtParam kS ↦
        truncatedNormalMeasure q.2.2 1 (S q ∩ Set.Icc (q.2.2 - R q) (q.2.2 + R q)) E) =
        fun q ↦ ((gaussianReal q.2.2 1)
            ((S q ∩ Set.Icc (q.2.2 - R q) (q.2.2 + R q)) ∩ Set.univ))⁻¹ *
          (gaussianReal q.2.2 1) ((S q ∩ Set.Icc (q.2.2 - R q) (q.2.2 + R q)) ∩ E) from
      funext fun q ↦ by rw [truncatedNormalMeasure_def, ProbabilityTheory.cond_apply' hE,
        inter_univ]]
    exact (measurable_dgtS0_set_joint kS ζ .univ).inv.mul (measurable_dgtS0_set_joint kS ζ hE)
  exact (((measurable_const.sub hm_q).ennreal_ofReal).mul hm_tnS0E).add
    ((hm_q.ennreal_ofReal).mul hm_propE)

private lemma ite_cl_pos {α : Sort*} {c : Prop} (h : c) (t e : α) :
    @ite α c (Classical.propDecidable c) t e = t :=
  (@ite_eq_left_iff α c (Classical.propDecidable c) t e).mpr (absurd h ·)

private lemma ite_cl_neg {α : Sort*} {c : Prop} (h : ¬ c) (t e : α) :
    @ite α c (Classical.propDecidable c) t e = e :=
  (@ite_eq_right_iff α c (Classical.propDecidable c) t e).mpr (absurd · h)

/-- Joint Borel measurability of `dgtTruncatedGaussianMeasure` in `(l, r, μ)`. -/
theorem measurable_dgtTruncatedGaussianMeasure_joint (kS : ℕ) (ζ : ℝ) :
    Measurable (fun q : (Fin kS → ℝ) × (Fin kS → ℝ) × ℝ ↦
      dgtTruncatedGaussianMeasure q.1 q.2.1 q.2.2 ζ) := by
  set S : DgtParam kS → Set ℝ := fun q ↦ ⋃ i : Fin kS, Set.Icc (q.1 i) (q.2.1 i)
  set a : DgtParam kS → ℝ := fun q ↦ (gaussianReal q.2.2 1).real (S q)
  have hm_a : Measurable a := by
    have h := (measurable_gaussianReal_iUnion_Icc_inter kS MeasurableSet.univ).ennreal_toReal
    simpa [a, S, measureReal_def, Set.inter_univ] using h
  set R : DgtParam kS → ℝ := fun q ↦ dgtWindowRadius (a q) ζ
  set N : DgtParam kS → ℕ := fun q ↦ dgtSubdivisions (a q) ζ
  refine Measure.measurable_of_measurable_coe _ fun E hE ↦ ?_
  have hm_b1 := measurable_dgtBranch1_joint kS ζ hE
  have hm_tnSE : Measurable (fun q : DgtParam kS ↦ truncatedNormalMeasure q.2.2 1 (S q) E) := by
    rw [show (fun q : DgtParam kS ↦ truncatedNormalMeasure q.2.2 1 (S q) E) =
        fun q ↦ ((gaussianReal q.2.2 1) (S q ∩ Set.univ))⁻¹ *
          (gaussianReal q.2.2 1) (S q ∩ E) from
      funext fun q ↦ by rw [truncatedNormalMeasure_def, ProbabilityTheory.cond_apply' hE,
        inter_univ]]
    exact (measurable_gaussianReal_iUnion_Icc_inter kS .univ).inv.mul
      (measurable_gaussianReal_iUnion_Icc_inter kS hE)
  have hm_fb : Measurable (fun q : DgtParam kS ↦
      if ∃ i : Fin kS, q.1 i ≤ q.2.1 i then Measure.dirac (dgtFallbackPoint q.1 q.2.1) E
      else gaussianReal 0 1 E) := by
    have hm_ex : MeasurableSet {q : DgtParam kS | ∃ i : Fin kS, q.1 i ≤ q.2.1 i} := by
      rw [show {q : DgtParam kS | ∃ i : Fin kS, q.1 i ≤ q.2.1 i} =
          ⋃ i : Fin kS, {q : DgtParam kS | q.1 i ≤ q.2.1 i} by ext; simp]
      exact MeasurableSet.iUnion fun i ↦ measurableSet_le ((measurable_pi_apply i).comp
        measurable_fst) ((measurable_pi_apply i).comp (measurable_fst.comp measurable_snd))
    have hm_dir : Measurable (fun q : DgtParam kS ↦
        Measure.dirac (dgtFallbackPoint q.1 q.2.1) E) := by
      have hm_pt : Measurable (fun q : DgtParam kS ↦ dgtFallbackPoint q.1 q.2.1) :=
        (measurable_dgtFallbackPoint kS).comp
          (measurable_fst.prodMk (measurable_fst.comp measurable_snd))
      have heq : (fun q : DgtParam kS ↦ Measure.dirac (dgtFallbackPoint q.1 q.2.1) E) =
          fun q ↦ E.indicator (fun _ ↦ (1 : ℝ≥0∞)) (dgtFallbackPoint q.1 q.2.1) := by
        ext q; rw [Measure.dirac_apply' _ hE]
        by_cases h : dgtFallbackPoint q.1 q.2.1 ∈ E <;> simp [h]
      rw [heq]
      exact measurable_const.indicator (hE.preimage hm_pt)
    exact Measurable.ite hm_ex hm_dir measurable_const
  have hsplit : (fun q : DgtParam kS ↦ dgtTruncatedGaussianMeasure q.1 q.2.1 q.2.2 ζ E) =
      fun q ↦
        if 0 < a q ∧ 0 < ζ then
          ENNReal.ofReal (1 - (1 - (gaussianReal q.2.2 1).real
              (S q ∩ Set.Icc (q.2.2 - R q) (q.2.2 + R q)) /
            dgtEnvelopeMass q.1 q.2.1 q.2.2 (R q) (N q)) ^ dgtTrialCount kS ζ) *
            truncatedNormalMeasure q.2.2 1 (S q ∩ Set.Icc (q.2.2 - R q) (q.2.2 + R q)) E +
          ENNReal.ofReal ((1 - (gaussianReal q.2.2 1).real
              (S q ∩ Set.Icc (q.2.2 - R q) (q.2.2 + R q)) /
            dgtEnvelopeMass q.1 q.2.1 q.2.2 (R q) (N q)) ^ dgtTrialCount kS ζ) *
            dgtProposalMeasure q.1 q.2.1 q.2.2 (R q) (N q) E
        else if 0 < a q then truncatedNormalMeasure q.2.2 1 (S q) E
        else if ∃ i : Fin kS, q.1 i ≤ q.2.1 i then Measure.dirac (dgtFallbackPoint q.1 q.2.1) E
        else gaussianReal 0 1 E := by
    ext q; rw [dgtTruncatedGaussianMeasure_eq]; dsimp only [S, a, R, N]
    by_cases h1 : 0 < (gaussianReal q.2.2 1).real (⋃ i : Fin kS, Set.Icc (q.1 i) (q.2.1 i)) ∧ 0 < ζ
    · rw [ite_cl_pos h1, ite_eq_left_iff.mpr (absurd h1 ·)]
      simp only [FunLike.coe_add, Pi.add_apply, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
    · rw [ite_cl_neg h1, ite_eq_right_iff.mpr (absurd · h1)]
      by_cases h2 : 0 < (gaussianReal q.2.2 1).real (⋃ i : Fin kS, Set.Icc (q.1 i) (q.2.1 i))
      · rw [ite_cl_pos h2, ite_eq_left_iff.mpr (absurd h2 ·)]
      · rw [ite_cl_neg h2, ite_eq_right_iff.mpr (absurd · h2)]
        by_cases h3 : ∃ i : Fin kS, q.1 i ≤ q.2.1 i
        · rw [ite_cl_pos h3, ite_eq_left_iff.mpr (absurd h3 ·)]
        · rw [ite_cl_neg h3, ite_eq_right_iff.mpr (absurd · h3)]
  rw [hsplit]
  exact Measurable.ite ((measurableSet_lt measurable_const hm_a).inter (.const (0 < ζ))) hm_b1
    (Measurable.ite (measurableSet_lt measurable_const hm_a) hm_tnSE hm_fb)

/-- Joint Borel measurability of `gradientSamplerVec` in `(l, r, w, ξ)`. -/
theorem measurable_gradientSamplerVec_joint (d kS : ℕ) (ζ : ℝ) :
    Measurable (fun q : (Fin kS → ℝ) × (Fin kS → ℝ) ×
        EuclideanSpace ℝ (Fin d) × GradientSamplerSeed d ↦
      gradientSamplerVec q.1 q.2.1 ζ q.2.2.1 q.2.2.2) := by
  have hbase := Measure.measurable_quantile_cdf_family
    (fun p : (Fin kS → ℝ) × (Fin kS → ℝ) × ℝ ↦ dgtTruncatedGaussianMeasure p.1 p.2.1 p.2.2 ζ)
    (measurable_dgtTruncatedGaussianMeasure_joint kS ζ)
    (fun p ↦ isProbabilityMeasure_dgtTruncatedGaussianMeasure p.1 p.2.1 p.2.2 ζ)
  have hin : Measurable (fun q : (Fin kS → ℝ) × (Fin kS → ℝ) ×
      EuclideanSpace ℝ (Fin d) × GradientSamplerSeed d ↦ ⟪q.2.2.1, q.2.2.2.2.1⟫_ℝ) :=
    ((continuous_fst.comp (continuous_snd.comp continuous_snd)).inner
      (continuous_fst.comp (continuous_snd.comp
        (continuous_snd.comp (continuous_snd.comp continuous_snd))))).measurable
  exact ((hbase.comp ((measurable_fst.prodMk
      ((measurable_fst.comp measurable_snd).prodMk hin)).prodMk
    (measurable_snd.comp (measurable_snd.comp
      (measurable_snd.comp (measurable_snd.comp measurable_snd)))))).smul
    (measurable_fst.comp (measurable_snd.comp
      (measurable_snd.comp (measurable_snd.comp measurable_snd))))).sub
    ((measurable_snd.comp (measurable_fst.comp
      (measurable_snd.comp (measurable_snd.comp measurable_snd)))).smul
      (measurable_fst.comp (measurable_fst.comp
        (measurable_snd.comp (measurable_snd.comp measurable_snd)))))

/-- Joint Borel measurability of `psgdOracleIterates (Metric.closedBall wHat rad)` in
`(wHat, l, r, ξ)` for any fixed `0 ≤ rad`. -/
theorem measurable_psgdOracleIterates_joint (d kS T : ℕ) {rad : ℝ} (hrad : 0 ≤ rad) (κ ζ : ℝ)
    (t : ℕ) :
    Measurable (fun q : EuclideanSpace ℝ (Fin d) × (Fin kS → ℝ) × (Fin kS → ℝ) ×
        (Fin T → GradientSamplerSeed d) ↦
      psgdOracleIterates (Metric.closedBall q.1 rad) κ q.1
        (gradientSamplerVec q.2.1 q.2.2.1 ζ) q.2.2.2 t) := by
  induction t with
  | zero => exact measurable_fst
  | succ s ih =>
    simp_rw [psgdOracleIterates_succ_eq]
    have hproj := (continuous_metricProj_closedBall (d := d) hrad).measurable
    have hm_l : Measurable (fun q : EuclideanSpace ℝ (Fin d) × (Fin kS → ℝ) × (Fin kS → ℝ) ×
        (Fin T → GradientSamplerSeed d) ↦ q.2.1) := measurable_fst.comp measurable_snd
    have hm_r : Measurable (fun q : EuclideanSpace ℝ (Fin d) × (Fin kS → ℝ) × (Fin kS → ℝ) ×
        (Fin T → GradientSamplerSeed d) ↦ q.2.2.1) :=
      measurable_fst.comp (measurable_snd.comp measurable_snd)
    have hm_ξ : Measurable (fun q : EuclideanSpace ℝ (Fin d) × (Fin kS → ℝ) × (Fin kS → ℝ) ×
        (Fin T → GradientSamplerSeed d) ↦ q.2.2.2) :=
      measurable_snd.comp (measurable_snd.comp measurable_snd)
    have hm_g : Measurable (fun q : EuclideanSpace ℝ (Fin d) × (Fin kS → ℝ) × (Fin kS → ℝ) ×
        (Fin T → GradientSamplerSeed d) ↦
        if hs : s < T then gradientSamplerVec q.2.1 q.2.2.1 ζ (psgdOracleIterates
          (Metric.closedBall q.1 rad) κ q.1 (gradientSamplerVec q.2.1 q.2.2.1 ζ) q.2.2.2 s)
          (q.2.2.2 ⟨s, hs⟩)
        else 0) := by
      by_cases hs : s < T
      · simp only [dite_eq_left hs]
        have hg_in : Measurable (fun q : EuclideanSpace ℝ (Fin d) × (Fin kS → ℝ) ×
            (Fin kS → ℝ) × (Fin T → GradientSamplerSeed d) ↦
            (q.2.1, q.2.2.1, psgdOracleIterates (Metric.closedBall q.1 rad) κ q.1
              (gradientSamplerVec q.2.1 q.2.2.1 ζ) q.2.2.2 s, q.2.2.2 ⟨s, hs⟩)) :=
          hm_l.prodMk (hm_r.prodMk
            (ih.prodMk ((measurable_pi_apply (⟨s, hs⟩ : Fin T)).comp hm_ξ)))
        apply Measurable.comp (measurable_gradientSamplerVec_joint d kS ζ) hg_in
      · simp only [dite_eq_right hs]; exact measurable_const
    have hsub : Measurable (fun q : EuclideanSpace ℝ (Fin d) × (Fin kS → ℝ) × (Fin kS → ℝ) ×
        (Fin T → GradientSamplerSeed d) ↦
        psgdOracleIterates (Metric.closedBall q.1 rad) κ q.1
          (gradientSamplerVec q.2.1 q.2.2.1 ζ) q.2.2.2 s -
        psgdStepSize κ s • if hs : s < T then gradientSamplerVec q.2.1 q.2.2.1 ζ
          (psgdOracleIterates (Metric.closedBall q.1 rad) κ q.1
            (gradientSamplerVec q.2.1 q.2.2.1 ζ) q.2.2.2 s) (q.2.2.2 ⟨s, hs⟩)
        else 0) := ih.sub (hm_g.const_smul (psgdStepSize κ s))
    have hpair : Measurable (fun q : EuclideanSpace ℝ (Fin d) × (Fin kS → ℝ) × (Fin kS → ℝ) ×
        (Fin T → GradientSamplerSeed d) ↦
        (q.1, psgdOracleIterates (Metric.closedBall q.1 rad) κ q.1
          (gradientSamplerVec q.2.1 q.2.2.1 ζ) q.2.2.2 s -
        psgdStepSize κ s • if hs : s < T then gradientSamplerVec q.2.1 q.2.2.1 ζ
          (psgdOracleIterates (Metric.closedBall q.1 rad) κ q.1
            (gradientSamplerVec q.2.1 q.2.2.1 ζ) q.2.2.2 s) (q.2.2.2 ⟨s, hs⟩)
        else 0)) := measurable_fst.prodMk hsub
    apply Measurable.comp hproj hpair

private lemma psgdOraclePostAvg_eq {d : ℕ} {Ξ : Type*} {T : ℕ}
    (P_set : Set (EuclideanSpace ℝ (Fin d))) (κ : ℝ) (w0 : EuclideanSpace ℝ (Fin d))
    (G : EuclideanSpace ℝ (Fin d) → Ξ → EuclideanSpace ℝ (Fin d)) (ξ : Fin T → Ξ) :
    psgdOraclePostAvg P_set κ w0 G ξ =
      (T : ℝ)⁻¹ • ∑ t ∈ Finset.range T, psgdOracleIterates P_set κ w0 G ξ (t + 1) := rfl

/-- Joint Borel measurability of `psgdOraclePostAvg (Metric.closedBall wHat rad)` in
`(wHat, l, r, ξ)`. -/
theorem measurable_psgdOraclePostAvg_joint (d kS T : ℕ) {rad : ℝ} (hrad : 0 ≤ rad) (κ ζ : ℝ) :
    Measurable (fun q : EuclideanSpace ℝ (Fin d) × (Fin kS → ℝ) × (Fin kS → ℝ) ×
        (Fin T → GradientSamplerSeed d) ↦
      psgdOraclePostAvg (Metric.closedBall q.1 rad) κ q.1
        (gradientSamplerVec q.2.1 q.2.2.1 ζ) q.2.2.2) := by
  simp_rw [psgdOraclePostAvg_eq]
  exact (Finset.measurable_sum (Finset.range T) fun t _ ↦
    measurable_psgdOracleIterates_joint d kS T hrad κ ζ (t + 1)).const_smul (T : ℝ)⁻¹

/-- Joint Borel measurability of boosted PSGD output (`majorityBallSelect`) in
`(wHat, l, r, ξ)`. -/
theorem measurable_boostedPSGD_joint (d kS K T : ℕ) {rad : ℝ} (hrad : 0 ≤ rad)
    (κ ζ_grad ζ_out : ℝ) :
    Measurable (fun q : EuclideanSpace ℝ (Fin d) × (Fin kS → ℝ) × (Fin kS → ℝ) ×
        (Fin K → Fin T → GradientSamplerSeed d) ↦
      majorityBallSelect ζ_out (fun k ↦ psgdOraclePostAvg (Metric.closedBall q.1 rad) κ q.1
        (gradientSamplerVec q.2.1 q.2.2.1 ζ_grad) (q.2.2.2 k))) := by
  have hm_l : Measurable (fun q : EuclideanSpace ℝ (Fin d) × (Fin kS → ℝ) × (Fin kS → ℝ) ×
      (Fin K → Fin T → GradientSamplerSeed d) ↦ q.2.1) := measurable_fst.comp measurable_snd
  have hm_r : Measurable (fun q : EuclideanSpace ℝ (Fin d) × (Fin kS → ℝ) × (Fin kS → ℝ) ×
      (Fin K → Fin T → GradientSamplerSeed d) ↦ q.2.2.1) :=
    measurable_fst.comp (measurable_snd.comp measurable_snd)
  have hm_ξ : Measurable (fun q : EuclideanSpace ℝ (Fin d) × (Fin kS → ℝ) × (Fin kS → ℝ) ×
      (Fin K → Fin T → GradientSamplerSeed d) ↦ q.2.2.2) :=
    measurable_snd.comp (measurable_snd.comp measurable_snd)
  have hpi : Measurable (fun q : EuclideanSpace ℝ (Fin d) × (Fin kS → ℝ) × (Fin kS → ℝ) ×
      (Fin K → Fin T → GradientSamplerSeed d) ↦ fun k ↦
      psgdOraclePostAvg (Metric.closedBall q.1 rad) κ q.1
        (gradientSamplerVec q.2.1 q.2.2.1 ζ_grad) (q.2.2.2 k)) := by
    refine measurable_pi_iff.mpr fun k ↦ ?_
    have hk_in : Measurable (fun q : EuclideanSpace ℝ (Fin d) × (Fin kS → ℝ) × (Fin kS → ℝ) ×
        (Fin K → Fin T → GradientSamplerSeed d) ↦ (q.1, q.2.1, q.2.2.1, q.2.2.2 k)) :=
      measurable_fst.prodMk (hm_l.prodMk (hm_r.prodMk ((measurable_pi_apply k).comp hm_ξ)))
    apply Measurable.comp (measurable_psgdOraclePostAvg_joint d kS T hrad κ ζ_grad) hk_in
  apply Measurable.comp (measurable_majorityBallSelect ζ_out) hpi

end JointMeasurability

/-! ### Section 2: Slice laws, `IndepFun` swap, and Fubini disintegration -/

section IndependenceAndDisintegration

/-- Finite i.i.d. slices of an `iIndepFun` family have `Measure.pi` law. -/
theorem hasLaw_pi_of_iIndepFun {Ω α ι : Type*} [MeasurableSpace Ω] [MeasurableSpace α]
    [Fintype ι] {P : Measure Ω} {N : ℕ} {X : Fin N → Ω → α}
    (hindep : iIndepFun X P) {μ : Measure α} (hlaw : ∀ i, HasLaw (X i) μ P)
    {φ : ι → Fin N} (hφ : Function.Injective φ) :
    HasLaw (fun ω i ↦ X (φ i) ω) (Measure.pi fun _ : ι ↦ μ) P where
  aemeasurable := AEMeasurable.of_eval fun i ↦ (hlaw (φ i)).aemeasurable
  map_eq := by
    have hi : iIndepFun (fun i ω ↦ X (φ i) ω) P := hindep.precomp hφ
    rw [hi.map_fun_eq_pi_map (fun i ↦ (hlaw (φ i)).aemeasurable)]
    congr 1; funext i; exact (hlaw (φ i)).map_eq

/-- Disjoint slices of an `iIndepFun` family are independent (`IndepFun`). -/
theorem indepFun_pi_disjoint_slices {Ω α ι₁ ι₂ : Type*} [MeasurableSpace Ω] [MeasurableSpace α]
    [Finite ι₁] [Finite ι₂] {P : Measure Ω} {N : ℕ} {X : Fin N → Ω → α}
    (hindep : iIndepFun X P) (hX : ∀ i, Measurable (X i)) {φ : ι₁ → Fin N} {ψ : ι₂ → Fin N}
    (hdisj : ∀ i j, φ i ≠ ψ j) :
    IndepFun (fun ω i ↦ X (φ i) ω) (fun ω j ↦ X (ψ j) ω) P := by
  classical
  let _ := Fintype.ofFinite ι₁
  let _ := Fintype.ofFinite ι₂
  let S : Finset (Fin N) := Finset.univ.image φ
  let T : Finset (Fin N) := Finset.univ.image ψ
  have hST : Disjoint S T := Finset.disjoint_left.mpr fun n hnS hnT ↦ by
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hnS
    obtain ⟨j, _, hj⟩ := Finset.mem_image.mp hnT
    exact hdisj i j hj.symm
  have hind := hindep.indepFun_finset S T hST hX
  let f₁ : (↥S → α) → (ι₁ → α) := fun v i ↦
    v ⟨φ i, Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩⟩
  let f₂ : (↥T → α) → (ι₂ → α) := fun v j ↦
    v ⟨ψ j, Finset.mem_image.mpr ⟨j, Finset.mem_univ _, rfl⟩⟩
  have hf₁ : Measurable f₁ := measurable_pi_iff.mpr fun i ↦ measurable_pi_apply _
  have hf₂ : Measurable f₂ := measurable_pi_iff.mpr fun j ↦ measurable_pi_apply _
  exact hind.comp hf₁ hf₂

/-- Regrouping four sequentially independent variables `(A, B, C, D)` into `IndepFun (A, C) (B, D)`
when `A ⟂ B`, `(A, B) ⟂ C`, and `((A, B), C) ⟂ D`. -/
theorem indepFun_prod_swap_four {Ω α β γ δ : Type*} [MeasurableSpace Ω] [MeasurableSpace α]
    [MeasurableSpace β] [MeasurableSpace γ] [MeasurableSpace δ] {P : Measure Ω}
    [IsProbabilityMeasure P] {A : Ω → α} {B : Ω → β} {C : Ω → γ} {D : Ω → δ}
    (hA : Measurable A) (hB : Measurable B) (hC : Measurable C) (hD : Measurable D)
    (hAB : IndepFun A B P) (hABC : IndepFun (fun ω ↦ (A ω, B ω)) C P)
    (hABCD : IndepFun (fun ω ↦ ((A ω, B ω), C ω)) D P) :
    IndepFun (fun ω ↦ (A ω, C ω)) (fun ω ↦ (B ω, D ω)) P := by
  have hAC : IndepFun A C P := hABC.comp measurable_fst measurable_id
  have hBD : IndepFun B D P := hABCD.comp (measurable_snd.comp measurable_fst) measurable_id
  have hmap_all : P.map (fun ω ↦ (((A ω, B ω), C ω), D ω)) =
      (((P.map A).prod (P.map B)).prod (P.map C)).prod (P.map D) := by
    rw [(indepFun_iff_map_prod_eq_prod_map_map
      (((hA.prodMk hB).prodMk hC).aemeasurable) hD.aemeasurable).mp hABCD,
      (indepFun_iff_map_prod_eq_prod_map_map (hA.prodMk hB).aemeasurable hC.aemeasurable).mp hABC,
      (indepFun_iff_map_prod_eq_prod_map_map hA.aemeasurable hB.aemeasurable).mp hAB]
  have hmap_AC : P.map (fun ω ↦ (A ω, C ω)) = (P.map A).prod (P.map C) :=
    (indepFun_iff_map_prod_eq_prod_map_map hA.aemeasurable hC.aemeasurable).mp hAC
  have hmap_BD : P.map (fun ω ↦ (B ω, D ω)) = (P.map B).prod (P.map D) :=
    (indepFun_iff_map_prod_eq_prod_map_map hB.aemeasurable hD.aemeasurable).mp hBD
  rw [indepFun_iff_map_prod_eq_prod_map_map (hA.prodMk hC).aemeasurable (hB.prodMk hD).aemeasurable,
    hmap_AC, hmap_BD]
  let swap : ((α × β) × γ) × δ → (α × γ) × (β × δ) :=
    fun p ↦ ((p.1.1.1, p.1.2), (p.1.1.2, p.2))
  have hm_abc : Measurable (fun p : ((α × β) × γ) × δ ↦ p.1) := measurable_fst
  have hm_ab : Measurable (fun p : ((α × β) × γ) × δ ↦ p.1.1) := measurable_fst.comp hm_abc
  have hswap : Measurable swap :=
    ((measurable_fst.comp hm_ab).prodMk (measurable_snd.comp hm_abc)).prodMk
      ((measurable_snd.comp hm_ab).prodMk measurable_snd)
  rw [show (fun ω ↦ ((A ω, C ω), (B ω, D ω))) = swap ∘ (fun ω ↦ (((A ω, B ω), C ω), D ω)) from
    rfl, ← Measure.map_map hswap (((hA.prodMk hB).prodMk hC).prodMk hD), hmap_all]
  refine (Measure.prod_eq fun s t hs ht ↦ ?_).symm
  have _ : IsProbabilityMeasure (P.map A) :=
    ⟨by rw [Measure.map_apply hA .univ, preimage_univ, measure_univ]⟩
  have _ : IsProbabilityMeasure (P.map B) :=
    ⟨by rw [Measure.map_apply hB .univ, preimage_univ, measure_univ]⟩
  have _ : IsProbabilityMeasure (P.map C) :=
    ⟨by rw [Measure.map_apply hC .univ, preimage_univ, measure_univ]⟩
  have _ : IsProbabilityMeasure (P.map D) :=
    ⟨by rw [Measure.map_apply hD .univ, preimage_univ, measure_univ]⟩
  rw [Measure.map_apply hswap (hs.prod ht)]
  let μA := P.map A; let μB := P.map B; let μC := P.map C; let μD := P.map D
  let E : Set (((α × β) × γ) × δ) := swap ⁻¹' (s ×ˢ t)
  have hE : MeasurableSet E := hswap (hs.prod ht)
  change (((μA.prod μB).prod μC).prod μD) E = (μA.prod μC) s * (μB.prod μD) t
  have h1s : Measurable (s.indicator (1 : α × γ → ℝ≥0∞)) := measurable_const.indicator hs
  have h1t : Measurable (t.indicator (1 : β × δ → ℝ≥0∞)) := measurable_const.indicator ht
  have h_eq : E.indicator (1 : (((α × β) × γ) × δ) → ℝ≥0∞) = fun p ↦
      s.indicator (1 : α × γ → ℝ≥0∞) (p.1.1.1, p.1.2) *
        t.indicator (1 : β × δ → ℝ≥0∞) (p.1.1.2, p.2) := by
    ext p; by_cases hp : p ∈ E
    · have hp' : (p.1.1.1, p.1.2) ∈ s ∧ (p.1.1.2, p.2) ∈ t := hp
      simp [Set.indicator_of_mem hp, Set.indicator_of_mem hp'.1, Set.indicator_of_mem hp'.2]
    · have hp' : ¬ ((p.1.1.1, p.1.2) ∈ s ∧ (p.1.1.2, p.2) ∈ t) := hp
      rcases not_and_or.mp hp' with h1 | h2
      · simp [Set.indicator_of_notMem hp, Set.indicator_of_notMem h1]
      · simp [Set.indicator_of_notMem hp, Set.indicator_of_notMem h2]
  have hfE : Measurable (E.indicator (1 : (((α × β) × γ) × δ) → ℝ≥0∞)) :=
    measurable_const.indicator hE
  have hI_d : ∀ b : β, Measurable (fun d : δ ↦ t.indicator (1 : β × δ → ℝ≥0∞) (b, d)) :=
    fun b ↦ h1t.comp measurable_prodMk_left
  have hI_bd : Measurable (fun b : β ↦ ∫⁻ d, t.indicator (1 : β × δ → ℝ≥0∞) (b, d) ∂μD) :=
    h1t.lintegral_prod_right'
  have hI_c : ∀ a : α, Measurable (fun c : γ ↦ s.indicator (1 : α × γ → ℝ≥0∞) (a, c)) :=
    fun a ↦ h1s.comp measurable_prodMk_left
  have hI_ac : Measurable (fun a : α ↦ ∫⁻ c, s.indicator (1 : α × γ → ℝ≥0∞) (a, c) ∂μC) :=
    h1s.lintegral_prod_right'
  have hprod_lhs : (μA.prod μC) s * (μB.prod μD) t =
      (∫⁻ a, (∫⁻ c, s.indicator (1 : α × γ → ℝ≥0∞) (a, c) ∂μC) ∂μA) *
        (∫⁻ b, (∫⁻ d, t.indicator (1 : β × δ → ℝ≥0∞) (b, d) ∂μD) ∂μB) := by
    rw [← lintegral_indicator_one hs, ← lintegral_indicator_one ht,
      lintegral_prod _ h1s.aemeasurable, lintegral_prod _ h1t.aemeasurable]
  have hf_abc : Measurable (fun p : (α × β) × γ ↦
      ∫⁻ d, E.indicator (1 : (((α × β) × γ) × δ) → ℝ≥0∞) (p, d) ∂μD) :=
    hfE.lintegral_prod_right'
  have hf_ab : Measurable (fun p : α × β ↦
      ∫⁻ c, (∫⁻ d, E.indicator (1 : (((α × β) × γ) × δ) → ℝ≥0∞) ((p, c), d) ∂μD) ∂μC) :=
    hf_abc.lintegral_prod_right'
  rw [← lintegral_indicator_one hE, lintegral_prod _ hfE.aemeasurable,
    lintegral_prod _ hf_abc.aemeasurable, lintegral_prod _ hf_ab.aemeasurable]
  simp only [h_eq]
  have h_inner : ∀ (a : α) (b : β),
      (∫⁻ c, ∫⁻ d, s.indicator (1 : α × γ → ℝ≥0∞) (a, c) *
          t.indicator (1 : β × δ → ℝ≥0∞) (b, d) ∂μD ∂μC) =
        (∫⁻ c, s.indicator (1 : α × γ → ℝ≥0∞) (a, c) ∂μC) *
          (∫⁻ d, t.indicator (1 : β × δ → ℝ≥0∞) (b, d) ∂μD) := fun a b ↦ by
    have h1 : (fun c ↦ ∫⁻ d, s.indicator (1 : α × γ → ℝ≥0∞) (a, c) *
        t.indicator (1 : β × δ → ℝ≥0∞) (b, d) ∂μD) =
        fun c ↦ s.indicator (1 : α × γ → ℝ≥0∞) (a, c) *
          ∫⁻ d, t.indicator (1 : β × δ → ℝ≥0∞) (b, d) ∂μD := funext fun c ↦
      lintegral_const_mul _ (hI_d b)
    rw [h1, lintegral_mul_const _ (hI_c a)]
  simp_rw [h_inner]
  have h_mid : ∀ a : α,
      (∫⁻ b, (∫⁻ c, s.indicator (1 : α × γ → ℝ≥0∞) (a, c) ∂μC) *
          (∫⁻ d, t.indicator (1 : β × δ → ℝ≥0∞) (b, d) ∂μD) ∂μB) =
        (∫⁻ c, s.indicator (1 : α × γ → ℝ≥0∞) (a, c) ∂μC) *
          ∫⁻ b, ∫⁻ d, t.indicator (1 : β × δ → ℝ≥0∞) (b, d) ∂μD ∂μB := fun a ↦
    lintegral_const_mul _ hI_bd
  simp_rw [h_mid, lintegral_mul_const _ hI_ac, hprod_lhs]

/-- Product-disintegration probability lower bound under `IndepFun`: if `X ⟂ᵢ[P] Y`,
`1 - pA ≤ P.real (X ⁻¹' GA)`, and for all `a ∈ GA`, `1 - pB ≤ (P.map Y).real {b | (a, b) ∈ Good}`
with `0 ≤ pA, 0 ≤ pB ≤ 1`, then `1 - (pA + pB) ≤ P.real {ω | (X ω, Y ω) ∈ Good}`. -/
theorem measureReal_indepFun_good_ge {Ω α β : Type*} [MeasurableSpace Ω] [MeasurableSpace α]
    [MeasurableSpace β] {P : Measure Ω} [IsProbabilityMeasure P] {X : Ω → α} {Y : Ω → β}
    (hX : Measurable X) (hY : Measurable Y) (hindep : IndepFun X Y P)
    {Good : Set (α × β)} (hGood : MeasurableSet Good) {GA : Set α} (hGA : MeasurableSet GA)
    {pA pB : ℝ} (hpA0 : 0 ≤ pA) (hpB0 : 0 ≤ pB) (hpB1 : pB ≤ 1)
    (hprobA : 1 - pA ≤ P.real (X ⁻¹' GA))
    (hprobB : ∀ a ∈ GA, 1 - pB ≤ (P.map Y).real {b | (a, b) ∈ Good}) :
    1 - (pA + pB) ≤ P.real {ω | (X ω, Y ω) ∈ Good} := by
  have _ : IsProbabilityMeasure (P.map X) :=
    ⟨by rw [Measure.map_apply hX .univ, preimage_univ, measure_univ]⟩
  have _ : IsProbabilityMeasure (P.map Y) :=
    ⟨by rw [Measure.map_apply hY .univ, preimage_univ, measure_univ]⟩
  have h1 : ENNReal.ofReal (1 - pB) * (P.map X) GA ≤ ((P.map X).prod (P.map Y)) Good := by
    rw [Measure.prod_apply hGood]
    have hpt : ∀ a : α, GA.indicator (fun _ ↦ ENNReal.ofReal (1 - pB)) a ≤
        (P.map Y) (Prod.mk a ⁻¹' Good) := fun a ↦ by
      by_cases ha : a ∈ GA
      · rw [Set.indicator_of_mem ha]
        calc ENNReal.ofReal (1 - pB)
            ≤ ENNReal.ofReal ((P.map Y).real {b | (a, b) ∈ Good}) :=
              ENNReal.ofReal_le_ofReal (hprobB a ha)
          _ = (P.map Y) (Prod.mk a ⁻¹' Good) := by
              rw [Measure.real, ENNReal.ofReal_toReal (measure_ne_top _ _)]; rfl
      · simp [ha]
    calc ENNReal.ofReal (1 - pB) * (P.map X) GA
        = ∫⁻ a, GA.indicator (fun _ ↦ ENNReal.ofReal (1 - pB)) a ∂(P.map X) := by
          rw [lintegral_indicator hGA, setLIntegral_const, mul_comm]
      _ ≤ ∫⁻ a, (P.map Y) (Prod.mk a ⁻¹' Good) ∂(P.map X) := lintegral_mono hpt
  have h2 : (1 - pB) * P.real (X ⁻¹' GA) ≤ P.real {ω | (X ω, Y ω) ∈ Good} := by
    have hto := ENNReal.toReal_mono (measure_ne_top _ _) h1
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by linarith),
      ← (indepFun_iff_map_prod_eq_prod_map_map hX.aemeasurable hY.aemeasurable).mp hindep,
      ← Measure.real, Measure.map_apply (hX.prodMk hY) hGood,
      Measure.real, Measure.map_apply hX hGA, ← Measure.real] at hto
    exact hto
  have h3 : (1 - pA) * (1 - pB) ≤ (1 - pB) * P.real (X ⁻¹' GA) := by
    rw [mul_comm (1 - pA) (1 - pB)]
    exact mul_le_mul_of_nonneg_left hprobA (by linarith)
  nlinarith

end IndependenceAndDisintegration

end Papers.arxiv_2602_12534

end
