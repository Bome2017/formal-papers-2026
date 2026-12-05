module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
TaeHo Yoon and Nicolas Loizou, "On Same-Sample and Independent-Sample Stochastic Extragradient
for Monotone Variational Inequalities", arXiv:2608.06182 (v1),
https://arxiv.org/abs/2608.06182v1. Original paper copyright (c) 2026 the author(s), licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2608_06182.PlanarCounterexample
public import Papers.arxiv_2608_06182.Setup

import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Papers.arxiv_2608_06182.SequenceLemma
import Papers.arxiv_2608_06182.UnboundedRateHelpers

/-!
# Prior Compact-Domain Gap-Function Bound, Errata Counterexamples, and Repaired Guarantees

This module formalizes the compact-domain `I-SEG` prior-work gap-function bound
(`proposition:I-SEG-gap-compact`) reviewed in Yoon and Loizou (`arXiv:2608.06182v1`), providing
a genuine-carrier erratum counterexample where the stated hypotheses do not suffice and proving
sharp repaired positive theorems:

1. **Boundary initialization `7 / 8` counterexample**
   (`iseg_gap_compact_seven_eighths_counterexample`): analytic 1D exponential-Lyapunov example
   (`N + 1 = 4 * 10 ^ 6`, `x0 = 1 ∈ [0, 1]`, `0 < σ`) refuting the `7 / 8` coefficient without
   `∀ u ∈ X, ‖u - x0‖ ≤ D / 2`.
2. **Shared and repaired positive bounds**: shared `(R0, L, M)` weighted gap inequality
   (`iseg_weighted_restrictedGap_le`) and constant-step bound (`iseg_gap_compact_shared_bound`),
   repaired centered `7 / 8` theorem (`iseg_gap_compact_centered`), and arbitrary-initialization
   `7 / 4` theorem (`iseg_gap_compact_general`).

## Main declarations

- `Papers.arxiv_2608_06182.iseg_weighted_restrictedGap_le`
- `Papers.arxiv_2608_06182.iseg_gap_compact_seven_eighths_counterexample`
- `Papers.arxiv_2608_06182.iseg_gap_compact_shared_bound`
- `Papers.arxiv_2608_06182.iseg_gap_compact_centered`
- `Papers.arxiv_2608_06182.iseg_gap_compact_general`

## Source correspondence

Anchored to `arxiv.tex` (`arXiv:2608.06182v1`):

- `\label{proposition:I-SEG-gap-compact}` (lines 559–569):
  `iseg_gap_compact_seven_eighths_counterexample`, `iseg_gap_compact_shared_bound`,
  `iseg_gap_compact_centered`, `iseg_gap_compact_general`.

## Formalization Notes

- `\label{proposition:I-SEG-gap-compact}` (`arXiv:2608.06182v1`, lines 559–569) states the `7 / 8`
  rate without the prox-center radius bound `∀ u ∈ X, ‖u - x0‖ ≤ D / 2`; for `x0 = 1 ∈ [0, 1]`,
  `N + 1 = 4 * 10 ^ 6`, `σ = √3 / 16000 > 0`, `M = 0`, `F ≡ √3 / 100000`, the expected gap
  strictly exceeds `7 / 8` times `(N + 1)⁻¹`. The `7 / 8` rate holds when
  `∀ u ∈ X, ‖u - x0‖ ≤ D / 2` (with `0 < M ^ 2 + 2 * σ ^ 2`, which holds under `0 < σ`), and
  `7 / 4` holds for arbitrary `x0 ∈ X`.
-/

public section

open Filter Finset MeasureTheory ProbabilityTheory Set
open scoped Topology

namespace Papers.arxiv_2608_06182

/-! ### Shared Projection, Pairwise Expectation, and Weighted I-SEG Helpers -/

section SharedHelpers

private lemma clamp01_eq_hilbertProjection (hne : (Set.Icc (0 : ℝ) 1).Nonempty)
    (hcomp : IsComplete (Set.Icc (0 : ℝ) 1)) (hconv : Convex ℝ (Set.Icc (0 : ℝ) 1)) (z : ℝ) :
    GameTheory.hilbertProjection (Set.Icc (0 : ℝ) 1) hne hcomp hconv z = min 1 (max 0 z) := by
  symm; rw [GameTheory.eq_hilbertProjection_iff hne hcomp hconv]
  refine ⟨⟨le_min zero_le_one (le_max_left 0 z), min_le_left 1 _⟩, fun y hy ↦ ?_⟩
  simp only [RCLike.inner_apply, conj_trivial]
  rcases le_total z 0 with hz0 | hz0
  · rw [max_eq_left hz0, min_eq_right zero_le_one, sub_zero, sub_zero]
    exact mul_nonpos_of_nonneg_of_nonpos hy.1 hz0
  · rcases le_total z 1 with hz1 | hz1
    · rw [max_eq_right hz0, min_eq_right hz1, sub_self, mul_zero]
    · rw [max_eq_right hz0, min_eq_left hz1]
      exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hy.2) (sub_nonneg.mpr hz1)

private lemma clamp01_reflection (z : ℝ) :
    let p := min 1 (max 0 z); let l := max 0 (-z); let u := max 0 (z - 1)
    0 ≤ l ∧ 0 ≤ u ∧ p = z + l - u ∧ p ^ 2 = z ^ 2 - l ^ 2 - u ^ 2 - 2 * u := by
  refine ⟨le_max_left 0 (-z), le_max_left 0 (z - 1), ?_⟩
  rcases le_total z 0 with hz0 | hz0 <;> rcases le_total z 1 with hz1 | hz1
  · simp [max_eq_left hz0, max_eq_right (by linarith : 0 ≤ -z),
      max_eq_left (by linarith : z - 1 ≤ 0)]
  · linarith
  · simp [max_eq_right hz0, min_eq_right hz1, max_eq_left (by linarith : -z ≤ 0),
      max_eq_left (by linarith : z - 1 ≤ 0)]
  · simp only [max_eq_right hz0, min_eq_left hz1, max_eq_left (by linarith : -z ≤ 0),
      max_eq_right (by linarith : 0 ≤ z - 1), add_zero]; constructor <;> ring

private lemma ici0_eq_hilbertProjection (hne : (Set.Ici (0 : ℝ)).Nonempty)
    (hcomp : IsComplete (Set.Ici (0 : ℝ))) (hconv : Convex ℝ (Set.Ici (0 : ℝ))) (z : ℝ) :
    GameTheory.hilbertProjection (Set.Ici (0 : ℝ)) hne hcomp hconv z = max 0 z := by
  symm; rw [GameTheory.eq_hilbertProjection_iff hne hcomp hconv]
  refine ⟨le_max_left 0 z, fun y hy ↦ ?_⟩
  simp only [RCLike.inner_apply, conj_trivial]
  rcases le_total z 0 with hz0 | hz0
  · rw [max_eq_left hz0, sub_zero, sub_zero]; exact mul_nonpos_of_nonneg_of_nonpos hy hz0
  · rw [max_eq_right hz0, sub_self, mul_zero]

private lemma integrable_inner_of_memLp2 {Ω E : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] {f g : Ω → E}
    (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) : Integrable (fun ω ↦ inner ℝ (f ω) (g ω)) μ :=
  integrable_inner_of_integrable_norm_sq hf.aestronglyMeasurable hg.aestronglyMeasurable
    (hf.integrable_norm_pow (by norm_num)) (hg.integrable_norm_pow (by norm_num))

private lemma integrable_of_abs_le {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    [IsFiniteMeasure μ] {f : Ω → ℝ} (hf : Measurable f) (C : ℝ) (hbd : ∀ ω, |f ω| ≤ C) :
    Integrable f μ :=
  Integrable.of_bound hf.aestronglyMeasurable C
    (ae_of_all _ fun ω ↦ by simpa only [Real.norm_eq_abs] using hbd ω)

private lemma integral_comp_iidBitPair {k : ℕ}
    {X : (ℕ → Fin 2 × Fin 2) → ℝ} (hX : Measurable[iidBitPairFiltration k] X)
    {g : ℝ → Fin 2 × Fin 2 → ℝ} (hg : ∀ p, Continuous (fun z ↦ g z p))
    (hint : Integrable (fun ω ↦ g (X ω) (ω k)) iidBitPairMeasure) :
    ∫ ω, g (X ω) (ω k) ∂iidBitPairMeasure =
      ∫ ω, (1 / 4 : ℝ) *
        (g (X ω) (0, 0) + g (X ω) (0, 1) + g (X ω) (1, 0) + g (X ω) (1, 1))
        ∂iidBitPairMeasure := by
  have heq : Function.uncurry g = fun q : ℝ × (Fin 2 × Fin 2) ↦
      if q.2.1 = 0 then (if q.2.2 = 0 then g q.1 (0, 0) else g q.1 (0, 1))
      else (if q.2.2 = 0 then g q.1 (1, 0) else g q.1 (1, 1)) := by
    ext ⟨z, a, b⟩; fin_cases a <;> fin_cases b <;> rfl
  have hsm : StronglyMeasurable (Function.uncurry g) := by
    rw [heq]
    have m1 : Measurable fun q : ℝ × (Fin 2 × Fin 2) ↦ q.2.1 := measurable_fst.comp measurable_snd
    have m2 : Measurable fun q : ℝ × (Fin 2 × Fin 2) ↦ q.2.2 := measurable_snd.comp measurable_snd
    exact StronglyMeasurable.ite (m1 (measurableSet_singleton 0))
      (StronglyMeasurable.ite (m2 (measurableSet_singleton 0))
        ((hg (0, 0)).stronglyMeasurable.comp_measurable measurable_fst)
        ((hg (0, 1)).stronglyMeasurable.comp_measurable measurable_fst))
      (StronglyMeasurable.ite (m2 (measurableSet_singleton 0))
        ((hg (1, 0)).stronglyMeasurable.comp_measurable measurable_fst)
        ((hg (1, 1)).stronglyMeasurable.comp_measurable measurable_fst))
  have hce := condExp_comp_iidBitPairFiltration hX hsm hint
  rw [← integral_condExp (iidBitPairFiltration.le k)]
  exact integral_congr_ae (by filter_upwards [hce] with ω hω; simpa [smul_eq_mul] using hω)

private lemma stronglyMeasurable_sampleEval_local {Ω ι E : Type*} {m : MeasurableSpace Ω}
    [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    [Countable ι] [MeasurableSpace ι] [MeasurableSingletonClass ι]
    {F_samp : ι → E → E} (hF : ∀ i, Measurable (F_samp i))
    {idx : Ω → ι} (hidx : Measurable[m] idx) {x : Ω → E} (hx : StronglyMeasurable[m] x) :
    StronglyMeasurable[m] (fun ω ↦ F_samp (idx ω) (x ω)) := by
  have hm : Measurable[m] (fun ω ↦ F_samp (idx ω) (x ω)) := fun s hs ↦ by
    rw [show (fun ω ↦ F_samp (idx ω) (x ω)) ⁻¹' s =
        ⋃ i : ι, (idx ⁻¹' {i} ∩ x ⁻¹' (F_samp i ⁻¹' s)) by ext ω; simp]
    exact MeasurableSet.iUnion fun i ↦
      (hidx (measurableSet_singleton i)).inter (hx.measurable (hF i hs))
  exact hm.stronglyMeasurable

private lemma condExp_sub_condExp_ae_zero {Ω E : Type*} {m mΩ : MeasurableSpace Ω}
    {μ : Measure Ω} [IsFiniteMeasure μ] [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (hm : m ≤ mΩ) {G : Ω → E} (hG : Integrable G μ) :
    μ[fun ω ↦ G ω - μ[G | m] ω | m] =ᵐ[μ] 0 := by
  have hfce : μ[μ[G | m] | m] = μ[G | m] :=
    condExp_of_stronglyMeasurable hm stronglyMeasurable_condExp integrable_condExp
  exact (condExp_sub hG integrable_condExp m).trans (Filter.Eventually.of_forall fun ω ↦ by
    simp only [Pi.sub_apply, Pi.zero_apply, hfce, sub_self])

private lemma integral_inner_eq_zero_of_condExp_zero {Ω E : Type*} {m mΩ : MeasurableSpace Ω}
    {μ : Measure Ω} [IsFiniteMeasure μ] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] (hm : m ≤ mΩ) {f g : Ω → E}
    (hf_sm : StronglyMeasurable[m] f) (hf : MemLp f 2 μ) (hg : MemLp g 2 μ)
    (hce : μ[g | m] =ᵐ[μ] 0) : ∫ ω, inner ℝ (f ω) (g ω) ∂μ = 0 := by
  have hpull := condExp_bilin_of_stronglyMeasurable_left (innerSL ℝ) hf_sm
    (integrable_inner_of_memLp2 hf hg) (hg.integrable one_le_two)
  rw [← integral_condExp hm]; refine integral_eq_zero_of_ae ?_
  filter_upwards [hpull, hce] with ω hp h0
  have hp' : μ[fun ω' ↦ inner ℝ (f ω') (g ω') | m] ω = inner ℝ (f ω) (μ[g | m] ω) := hp
  have h0' : μ[g | m] ω = 0 := h0
  change μ[fun ω' ↦ inner ℝ (f ω') (g ω') | m] ω = (0 : ℝ); rw [hp', h0', inner_zero_right]

private lemma oracle_const_rademacher_pair (c σ : ℝ) (hσ : 0 ≤ σ)
    (ℱ : Filtration ℕ (inferInstance : MeasurableSpace (ℕ → Fin 2 × Fin 2)))
    (idx : ℕ → (ℕ → Fin 2 × Fin 2) → Fin 2) (hidx_m : ∀ k, Measurable (idx k))
    (hce : ∀ k, iidBitPairMeasure[fun ω ↦ signOfIdx (idx k ω) | ℱ k] =ᵐ[iidBitPairMeasure] 0)
    (x : ℕ → (ℕ → Fin 2 × Fin 2) → ℝ) :
    IsUnbiasedOracle iidBitPairMeasure ℱ (fun _ ↦ c) (fun i _ ↦ c + signOfIdx i * σ) x idx ∧
      HasBoundedVariance iidBitPairMeasure ℱ (fun _ ↦ c)
        (fun i _ ↦ c + signOfIdx i * σ) x idx σ := by
  have hs_int : ∀ k, Integrable (fun ω ↦ signOfIdx (idx k ω)) iidBitPairMeasure := fun k ↦
    integrable_of_abs_le ((measurable_of_finite signOfIdx).comp (hidx_m k)) 1 fun ω ↦ by simp
  refine ⟨⟨fun k ↦ (integrable_const c).add ((hs_int k).mul_const σ),
      fun k ↦ integrable_const c, fun k ↦ ?_⟩,
    ⟨hσ, fun k ↦ by
      simp only [sub_add_cancel_left, norm_neg, Real.norm_eq_abs, mul_pow, sq_abs, signOfIdx_sq,
        one_mul, integrable_const], fun k ↦ by
      simp only [sub_add_cancel_left, norm_neg, Real.norm_eq_abs, mul_pow, sq_abs, signOfIdx_sq,
        one_mul]
      rw [condExp_const (ℱ.le k)]⟩⟩
  rw [show (fun ω ↦ c + signOfIdx (idx k ω) * σ) = (fun _ ↦ c) + σ • fun ω ↦ signOfIdx (idx k ω)
    from funext fun ω ↦ by simp [smul_eq_mul, mul_comm]]
  filter_upwards [condExp_add (integrable_const c) ((hs_int k).smul σ) (ℱ k),
    condExp_smul σ (fun ω ↦ signOfIdx (idx k ω)) (ℱ k), hce k] with ω h1 h2 h3
  have hcs : iidBitPairMeasure[(fun _ ↦ c) | ℱ k] = fun _ ↦ c := condExp_const (ℱ.le k) c
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hcs] at h1 h2
  have h3' : iidBitPairMeasure[fun ω ↦ signOfIdx (idx k ω) | ℱ k] ω = 0 := h3
  rw [h1, h2, h3', mul_zero, add_zero]

private lemma bddAbove_and_lipschitz_restrictedGap_of_weakLip
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {X Z : Set E} {F : E → E} {L M R0 : ℝ} {x0 : E}
    (hL : 0 ≤ L) (hM : 0 ≤ M) (hR0 : 0 ≤ R0) (hx0 : x0 ∈ X)
    (hLM : ∀ x ∈ X, ∀ y ∈ X, ‖F x - F y‖ ≤ L * ‖x - y‖ + M)
    (hxZ_ne : (X ∩ Z).Nonempty) (hZ_rad : ∀ u ∈ X ∩ Z, ‖u - x0‖ ≤ R0) :
    let B := L * R0 + M + ‖F x0‖
    (∀ x : E, BddAbove ((fun u ↦ inner ℝ (F u) (x - u)) '' (X ∩ Z))) ∧
      LipschitzWith B.toNNReal (restrictedGap X Z F) := by
  intro B
  have hFu_bd : ∀ u ∈ X ∩ Z, ‖F u‖ ≤ B := fun u hu ↦ by
    have h1 := hLM u hu.1 x0 hx0
    have h2 : L * ‖u - x0‖ ≤ L * R0 := mul_le_mul_of_nonneg_left (hZ_rad u hu) hL
    linarith [norm_le_norm_sub_add (F u) (F x0)]
  have hB_nn : 0 ≤ B := by positivity
  have hbdd : ∀ x : E, BddAbove ((fun u ↦ inner ℝ (F u) (x - u)) '' (X ∩ Z)) := fun x ↦
    ⟨B * (‖x - x0‖ + R0), by
      rintro _ ⟨u, hu, rfl⟩
      have h1 := norm_sub_le_norm_sub_add_norm_sub x x0 u; rw [norm_sub_rev x0 u] at h1
      exact (real_inner_le_norm _ _).trans
        (mul_le_mul (hFu_bd u hu) (by linarith [hZ_rad u hu]) (norm_nonneg _) hB_nn)⟩
  refine ⟨hbdd, lipschitzWith_iff_dist_le_mul.mpr fun x y ↦ ?_⟩
  rw [Real.dist_eq, dist_eq_norm, Real.coe_toNNReal _ hB_nn]
  have hle : ∀ a b : E, restrictedGap X Z F a - restrictedGap X Z F b ≤ B * ‖a - b‖ := fun a b ↦ by
    rw [sub_le_iff_le_add, restrictedGap_def]; refine csSup_le (hxZ_ne.image _) ?_
    rintro _ ⟨u, hu, rfl⟩
    have hsp : inner ℝ (F u) (a - u) = inner ℝ (F u) (a - b) + inner ℝ (F u) (b - u) := by
      rw [← inner_add_right, sub_add_sub_cancel]
    have h1 : inner ℝ (F u) (a - b) ≤ B * ‖a - b‖ :=
      (real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right (hFu_bd u hu) (norm_nonneg _))
    linarith [inner_le_restrictedGap hu (hbdd b)]
  exact abs_le.mpr ⟨by linarith [by simpa only [norm_sub_rev] using hle y x], hle x y⟩

private lemma memLp_two_isegIter_and_extrap
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    {Ω ι : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
    [Countable ι] [MeasurableSpace ι] [MeasurableSingletonClass ι]
    {ℱ ℱHat : Filtration ℕ mΩ} (hle1 : ∀ k, ℱ k ≤ ℱHat k) (hle2 : ∀ k, ℱHat k ≤ ℱ (k + 1))
    {X : Set E} (hne : X.Nonempty) (hclosed : IsClosed X) (hconv : Convex ℝ X)
    {F : E → E} {F_samp : ι → E → E} {L M σ : ℝ}
    (hLM : ∀ x ∈ X, ∀ y ∈ X, ‖F x - F y‖ ≤ L * ‖x - y‖ + M)
    (hL : 0 ≤ L) (hM : 0 ≤ M) (hF_meas : ∀ i, Measurable (F_samp i))
    {x0 : E} (hx0 : x0 ∈ X) {γ : ℕ → ℝ} (hγ : ∀ k, 0 ≤ γ k)
    {iSeq iHatSeq : ℕ → Ω → ι} (hi : Adapted ℱHat iSeq)
    (hiHat : ∀ k, Measurable[ℱ (k + 1)] (iHatSeq k))
    (hunb : IsUnbiasedOracle μ ℱ F F_samp
      (segIter X hne hclosed.isComplete hconv F_samp γ γ iSeq iHatSeq (fun _ ↦ x0)) iSeq)
    (hunbHat : IsUnbiasedOracle μ ℱHat F F_samp
      (segExtrap X hne hclosed.isComplete hconv F_samp γ γ iSeq iHatSeq (fun _ ↦ x0)) iHatSeq)
    (hvar : HasBoundedVariance μ ℱ F F_samp
      (segIter X hne hclosed.isComplete hconv F_samp γ γ iSeq iHatSeq (fun _ ↦ x0)) iSeq σ)
    (hvarHat : HasBoundedVariance μ ℱHat F F_samp
      (segExtrap X hne hclosed.isComplete hconv F_samp γ γ iSeq iHatSeq (fun _ ↦ x0))
      iHatSeq σ) :
    let x := segIter X hne hclosed.isComplete hconv F_samp γ γ iSeq iHatSeq (fun _ ↦ x0)
    let xHat := segExtrap X hne hclosed.isComplete hconv F_samp γ γ iSeq iHatSeq (fun _ ↦ x0)
    (∀ k, MemLp (fun ω ↦ x k ω - x0) 2 μ) ∧ (∀ k, MemLp (fun ω ↦ xHat k ω - x0) 2 μ) := by
  intro x xHat
  have hcomp := hclosed.isComplete
  have hx_adp := stronglyAdapted_segIter hle1 hle2 hne hcomp hconv hF_meas γ γ hi hiHat
    (x0 := fun _ ↦ x0) stronglyMeasurable_const
  have hxHat_adp := stronglyAdapted_segExtrap hle1 hle2 hne hcomp hconv hF_meas γ γ hi hiHat
    (x0 := fun _ ↦ x0) stronglyMeasurable_const
  have step : ∀ {m : ℕ} {zb ze g w : Ω → E}, (∀ ω, ze ω ∈ X) →
      MemLp (fun ω ↦ zb ω - x0) 2 μ → MemLp (fun ω ↦ ze ω - x0) 2 μ →
      AEStronglyMeasurable (fun ω ↦ F (ze ω) - g ω) μ →
      Integrable (fun ω ↦ ‖F (ze ω) - g ω‖ ^ 2) μ → StronglyMeasurable w →
      (∀ ω, w ω = GameTheory.hilbertProjection X hne hcomp hconv (zb ω - γ m • g ω)) →
      MemLp (fun ω ↦ w ω - x0) 2 μ := fun {m zb ze g w} hz hzb hze hdm hdi hwm hwe ↦ by
    have hdl : MemLp (fun ω ↦ ‖F (ze ω) - g ω‖) 2 μ :=
      (memLp_two_iff_integrable_sq_norm hdm.norm).mpr (by simpa [Real.norm_eq_abs] using hdi)
    refine ((hzb.norm.add (hze.norm.const_mul (γ m * L))).add
      ((hdl.add (memLp_const (M + ‖F x0‖))).const_mul (γ m))).mono
      (hwm.sub stronglyMeasurable_const).aestronglyMeasurable (ae_of_all _ fun ω ↦ ?_)
    have hp := norm_hilbertProjection_sub_of_mem hne hcomp hconv (zb ω - γ m • g ω) hx0
    rw [← hwe ω] at hp
    have h1 : ‖zb ω - γ m • g ω - x0‖ ≤ ‖zb ω - x0‖ + γ m * ‖g ω‖ := by
      rw [show zb ω - γ m • g ω - x0 = (zb ω - x0) - γ m • g ω by abel]
      simpa only [norm_smul, Real.norm_of_nonneg (hγ m)] using norm_sub_le (zb ω - x0) (γ m • g ω)
    have h2 : ‖g ω‖ ≤ ‖F (ze ω) - g ω‖ + ‖F (ze ω) - F x0‖ + ‖F x0‖ := by
      have ha := norm_le_norm_sub_add (g ω) (F (ze ω))
      have hb := norm_le_norm_sub_add (F (ze ω)) (F x0)
      rw [norm_sub_rev (F (ze ω)) (g ω)]; linarith
    have h3 := hLM _ (hz ω) x0 hx0; have hγm := hγ m
    simp only [Pi.add_apply]; rw [Real.norm_of_nonneg (by positivity)]; nlinarith
  have ex_L2 : ∀ m, MemLp (fun ω ↦ x m ω - x0) 2 μ → MemLp (fun ω ↦ xHat m ω - x0) 2 μ :=
    fun m ihm ↦ step (fun ω ↦ segIter_mem hne hcomp hconv F_samp γ γ iSeq iHatSeq hx0 m)
      ihm ihm ((hunb.integrable_mean m).sub (hunb.integrable_sample m)).aestronglyMeasurable
      (hvar.integrable_sq m) ((hxHat_adp m).mono (ℱHat.le m))
      (segExtrap_eq X hne hcomp hconv F_samp γ γ iSeq iHatSeq (fun _ ↦ x0) m)
  have hx_L2 : ∀ k, MemLp (fun ω ↦ x k ω - x0) 2 μ := fun k ↦ by
    induction k with
    | zero => simp [x]
    | succ m ih =>
      exact step (fun ω ↦ segExtrap_mem hne hcomp hconv F_samp γ γ iSeq iHatSeq (fun _ ↦ x0) m ω)
        ih (ex_L2 m ih)
        ((hunbHat.integrable_mean m).sub (hunbHat.integrable_sample m)).aestronglyMeasurable
        (hvarHat.integrable_sq m) ((hx_adp (m + 1)).mono (ℱ.le (m + 1)))
        (segIter_succ X hne hcomp hconv F_samp γ γ iSeq iHatSeq (fun _ ↦ x0) m)
  exact ⟨hx_L2, fun k ↦ ex_L2 k (hx_L2 k)⟩

/-- General weighted restricted-gap bound for `I-SEG` on any subset `Z` with
`∀ u ∈ X ∩ Z, ‖u - x0‖ ≤ R0` and `(X ∩ Z).Nonempty`. -/
theorem iseg_weighted_restrictedGap_le
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    {Ω ι : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
    [Countable ι] [MeasurableSpace ι] [MeasurableSingletonClass ι]
    {ℱ ℱHat : Filtration ℕ mΩ} (hle1 : ∀ k, ℱ k ≤ ℱHat k) (hle2 : ∀ k, ℱHat k ≤ ℱ (k + 1))
    {X Z : Set E} (hne : X.Nonempty) (hclosed : IsClosed X) (hconv : Convex ℝ X)
    {F : E → E} {F_samp : ι → E → E} {L M σ R0 : ℝ}
    (hmono : GameTheory.IsMonotoneOperatorOn X F)
    (hLM : ∀ x ∈ X, ∀ y ∈ X, ‖F x - F y‖ ≤ L * ‖x - y‖ + M)
    (hL : 0 < L) (hM : 0 ≤ M) (hR0 : 0 ≤ R0) (hF_meas : ∀ i, Measurable (F_samp i))
    {x0 : E} (hx0 : x0 ∈ X) (hxZ_ne : (X ∩ Z).Nonempty)
    (hZ_rad : ∀ u ∈ X ∩ Z, ‖u - x0‖ ≤ R0)
    {γ : ℕ → ℝ} (hγ_nn : ∀ k, 0 ≤ γ k) (hγ_le : ∀ k, γ k ≤ 1 / (Real.sqrt 3 * L))
    (N : ℕ) (hS_pos : 0 < ∑ k ∈ Finset.range (N + 1), γ k)
    {iSeq iHatSeq : ℕ → Ω → ι} (hi : Adapted ℱHat iSeq)
    (hiHat : ∀ k, Measurable[ℱ (k + 1)] (iHatSeq k))
    (hunb : IsUnbiasedOracle μ ℱ F F_samp
      (segIter X hne hclosed.isComplete hconv F_samp γ γ iSeq iHatSeq (fun _ ↦ x0)) iSeq)
    (hunbHat : IsUnbiasedOracle μ ℱHat F F_samp
      (segExtrap X hne hclosed.isComplete hconv F_samp γ γ iSeq iHatSeq (fun _ ↦ x0)) iHatSeq)
    (hvar : HasBoundedVariance μ ℱ F F_samp
      (segIter X hne hclosed.isComplete hconv F_samp γ γ iSeq iHatSeq (fun _ ↦ x0)) iSeq σ)
    (hvarHat : HasBoundedVariance μ ℱHat F F_samp
      (segExtrap X hne hclosed.isComplete hconv F_samp γ γ iSeq iHatSeq (fun _ ↦ x0))
      iHatSeq σ) :
    let xHat := segExtrap X hne hclosed.isComplete hconv F_samp γ γ iSeq iHatSeq (fun _ ↦ x0)
    let S := ∑ k ∈ Finset.range (N + 1), γ k
    let S2 := ∑ k ∈ Finset.range (N + 1), (γ k) ^ 2
    ∫ ω, restrictedGap X Z F (weightedAvg γ (fun k ↦ xHat k ω) N) ∂μ ≤
      R0 ^ 2 / (2 * S) + (3 / 2) * (M ^ 2 + 2 * σ ^ 2) * S2 / S +
        R0 * σ * Real.sqrt S2 / S := by
  intro xHat S S2
  have hcomp := hclosed.isComplete
  let x := segIter X hne hcomp hconv F_samp γ γ iSeq iHatSeq (fun _ ↦ x0)
  have hx_mem : ∀ k ω, x k ω ∈ X :=
    fun k ω ↦ segIter_mem hne hcomp hconv F_samp γ γ iSeq iHatSeq hx0 k
  have hxHat_mem : ∀ k ω, xHat k ω ∈ X :=
    fun k ω ↦ segExtrap_mem hne hcomp hconv F_samp γ γ iSeq iHatSeq (fun _ ↦ x0) k ω
  have hx_adp := stronglyAdapted_segIter hle1 hle2 hne hcomp hconv hF_meas γ γ hi hiHat
    (x0 := fun _ ↦ x0) stronglyMeasurable_const
  have hxHat_adp := stronglyAdapted_segExtrap hle1 hle2 hne hcomp hconv hF_meas γ γ hi hiHat
    (x0 := fun _ ↦ x0) stronglyMeasurable_const
  obtain ⟨_, hxHat_L2⟩ := memLp_two_isegIter_and_extrap hle1 hle2 hne hclosed hconv hLM
    hL.le hM hF_meas hx0 hγ_nn hi hiHat hunb hunbHat hvar hvarHat
  obtain ⟨_, hgap_lip⟩ := bddAbove_and_lipschitz_restrictedGap_of_weakLip
    hL.le hM hR0 hx0 hLM hxZ_ne hZ_rad
  let G : ℕ → Ω → E := fun k ω ↦ F_samp (iSeq k ω) (x k ω)
  let G_hat : ℕ → Ω → E := fun k ω ↦ F_samp (iHatSeq k ω) (xHat k ω)
  let δ' : ℕ → Ω → E := fun k ω ↦ G k ω - μ[G k | ℱ k] ω
  let δ_hat' : ℕ → Ω → E := fun k ω ↦ G_hat k ω - μ[G_hat k | ℱHat k] ω
  have hδ'_sm : ∀ k, StronglyMeasurable[ℱHat k] (δ' k) := fun k ↦
    (stronglyMeasurable_sampleEval_local hF_meas (hi k) ((hx_adp k).mono (hle1 k))).sub
      (stronglyMeasurable_condExp.mono (hle1 k))
  have hδhat'_sm : ∀ k, StronglyMeasurable[ℱ (k + 1)] (δ_hat' k) := fun k ↦
    (stronglyMeasurable_sampleEval_local hF_meas (hiHat k) ((hxHat_adp k).mono (hle2 k))).sub
      (stronglyMeasurable_condExp.mono (hle2 k))
  have hδ'_ae : ∀ k, δ' k =ᵐ[μ] fun ω ↦ G k ω - F (x k ω) := fun k ↦
    (hunb.condExp_ae_eq k).mono fun ω hω ↦ by dsimp only [δ']; rw [hω]
  have hδhat'_ae : ∀ k, δ_hat' k =ᵐ[μ] fun ω ↦ G_hat k ω - F (xHat k ω) := fun k ↦
    (hunbHat.condExp_ae_eq k).mono fun ω hω ↦ by dsimp only [δ_hat']; rw [hω]
  have hδ'_L2 : ∀ k, MemLp (δ' k) 2 μ := fun k ↦
    (memLp_two_iff_integrable_sq_norm ((hδ'_sm k).mono (ℱHat.le k)).aestronglyMeasurable).mpr
      ((hvar.integrable_sq k).congr ((hδ'_ae k).mono fun ω hω ↦ by
        dsimp only [δ'] at hω ⊢; rw [hω, norm_sub_rev]))
  have hδhat'_L2 : ∀ k, MemLp (δ_hat' k) 2 μ := fun k ↦
    (memLp_two_iff_integrable_sq_norm
      ((hδhat'_sm k).mono (ℱ.le (k + 1))).aestronglyMeasurable).mpr
      ((hvarHat.integrable_sq k).congr ((hδhat'_ae k).mono fun ω hω ↦ by
        dsimp only [δ_hat'] at hω ⊢; rw [hω, norm_sub_rev]))
  have hδhat'_ceHat : ∀ k, μ[δ_hat' k | ℱHat k] =ᵐ[μ] 0 :=
    fun k ↦ condExp_sub_condExp_ae_zero (ℱHat.le k) (hunbHat.integrable_sample k)
  have hδhat'_ce : ∀ k, μ[δ_hat' k | ℱ k] =ᵐ[μ] 0 := fun k ↦ by
    have h0 := condExp_congr_ae (hδhat'_ceHat k) (m := ℱ k); rw [condExp_zero] at h0
    exact (condExp_condExp_of_le (hle1 k) (ℱHat.le k)).symm.trans h0
  have hσ_nn := hvar.nonneg
  have hδ'_sq_int : ∀ k, ∫ ω, ‖δ' k ω‖ ^ 2 ∂μ ≤ σ ^ 2 := fun k ↦ by
    have hcongr : ∫ ω, ‖δ' k ω‖ ^ 2 ∂μ = ∫ ω, ‖F (x k ω) - G k ω‖ ^ 2 ∂μ :=
      integral_congr_ae ((hδ'_ae k).mono fun ω hω ↦ by dsimp only; rw [hω, norm_sub_rev])
    rw [hcongr, ← integral_condExp (ℱ.le k)]
    simpa [integral_const] using integral_mono_ae integrable_condExp (integrable_const _)
      (hvar.condExp_le k)
  have hδhat'_sq_int : ∀ k, ∫ ω, ‖δ_hat' k ω‖ ^ 2 ∂μ ≤ σ ^ 2 := fun k ↦ by
    have hcongr : ∫ ω, ‖δ_hat' k ω‖ ^ 2 ∂μ = ∫ ω, ‖F (xHat k ω) - G_hat k ω‖ ^ 2 ∂μ :=
      integral_congr_ae ((hδhat'_ae k).mono fun ω hω ↦ by dsimp only; rw [hω, norm_sub_rev])
    rw [hcongr, ← integral_condExp (ℱHat.le k)]
    simpa [integral_const] using integral_mono_ae integrable_condExp (integrable_const _)
      (hvarHat.condExp_le k)
  have h_orth : ∀ k, ∫ ω, inner ℝ (δ' k ω) (δ_hat' k ω) ∂μ = 0 := fun k ↦
    integral_inner_eq_zero_of_condExp_zero (ℱHat.le k) (hδ'_sm k) (hδ'_L2 k) (hδhat'_L2 k)
      (hδhat'_ceHat k)
  have h_mart_extrap : ∀ k, ∫ ω, inner ℝ (δ_hat' k ω) (xHat k ω - x0) ∂μ = 0 := fun k ↦ by
    rw [show (fun ω ↦ inner ℝ (δ_hat' k ω) (xHat k ω - x0)) =
        fun ω ↦ inner ℝ (xHat k ω - x0) (δ_hat' k ω) from funext fun ω ↦ real_inner_comm _ _]
    exact integral_inner_eq_zero_of_condExp_zero (ℱHat.le k)
      ((hxHat_adp k).sub stronglyMeasurable_const) (hxHat_L2 k) (hδhat'_L2 k) (hδhat'_ceHat k)
  have h_diff_sq_int : ∀ k, ∫ ω, ‖δ' k ω - δ_hat' k ω‖ ^ 2 ∂μ ≤ 2 * σ ^ 2 := fun k ↦ by
    have h1 := (hδ'_L2 k).integrable_norm_pow (by norm_num)
    have h2 := (hδhat'_L2 k).integrable_norm_pow (by norm_num)
    have hin := (integrable_inner_of_memLp2 (hδ'_L2 k) (hδhat'_L2 k)).const_mul 2
    rw [show (fun ω ↦ ‖δ' k ω - δ_hat' k ω‖ ^ 2) =
        fun ω ↦ (‖δ' k ω‖ ^ 2 - 2 * inner ℝ (δ' k ω) (δ_hat' k ω)) + ‖δ_hat' k ω‖ ^ 2 from
      funext fun ω ↦ by simp [norm_sub_sq_real],
      integral_add (f := fun ω ↦ ‖δ' k ω‖ ^ 2 - 2 * inner ℝ (δ' k ω) (δ_hat' k ω))
        (g := fun ω ↦ ‖δ_hat' k ω‖ ^ 2) (h1.sub hin) h2,
      integral_sub h1 hin, integral_const_mul, h_orth k]
    linarith [hδ'_sq_int k, hδhat'_sq_int k]
  have h_mart_sum : ∫ ω, ‖∑ k ∈ Finset.range (N + 1), γ k • δ_hat' k ω‖ ∂μ ≤ σ * Real.sqrt S2 := by
    have hΔ_ce : ∀ k, μ[fun ω ↦ γ k • δ_hat' k ω | ℱ k] =ᵐ[μ] 0 := fun k ↦ by
      filter_upwards [condExp_smul (γ k) (δ_hat' k) (ℱ k), hδhat'_ce k] with ω hsm h0
      change μ[γ k • δ_hat' k | ℱ k] ω = (γ k • μ[δ_hat' k | ℱ k]) ω at hsm
      change μ[δ_hat' k | ℱ k] ω = 0 at h0; change μ[γ k • δ_hat' k | ℱ k] ω = 0
      rw [hsm, Pi.smul_apply, h0, smul_zero]
    have hmd := integral_norm_sum_martingaleDiff_le_sqrt
      (fun k ↦ (hδhat'_sm k).const_smul (γ k)) (fun k ↦ (hδhat'_L2 k).const_smul (γ k)) hΔ_ce N
    have hsq_le : ∑ k ∈ Finset.range (N + 1), ∫ ω, ‖γ k • δ_hat' k ω‖ ^ 2 ∂μ ≤ σ ^ 2 * S2 := by
      rw [Finset.mul_sum]; refine Finset.sum_le_sum fun k _ ↦ ?_
      rw [show (fun ω ↦ ‖γ k • δ_hat' k ω‖ ^ 2) = fun ω ↦ (γ k) ^ 2 * ‖δ_hat' k ω‖ ^ 2 from
        funext fun ω ↦ by rw [norm_smul, Real.norm_of_nonneg (hγ_nn k), mul_pow],
        integral_const_mul, mul_comm (σ ^ 2)]
      exact mul_le_mul_of_nonneg_left (hδhat'_sq_int k) (sq_nonneg _)
    calc _ ≤ Real.sqrt (∑ k ∈ Finset.range (N + 1), ∫ ω, ‖γ k • δ_hat' k ω‖ ^ 2 ∂μ) := hmd
      _ ≤ Real.sqrt (σ ^ 2 * S2) := Real.sqrt_le_sqrt hsq_le
      _ = σ * Real.sqrt S2 := by rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hσ_nn]
  have hae_gap : (fun ω ↦ restrictedGap X Z F (weightedAvg γ (fun k ↦ xHat k ω) N)) ≤ᵐ[μ]
      fun ω ↦ S⁻¹ * (R0 ^ 2 / 2 +
        ∑ k ∈ Finset.range (N + 1),
          (3 / 2 : ℝ) * (γ k) ^ 2 * (M ^ 2 + ‖δ' k ω - δ_hat' k ω‖ ^ 2) -
        ∑ k ∈ Finset.range (N + 1), γ k * inner ℝ (δ_hat' k ω) (xHat k ω - x0) +
        R0 * ‖∑ k ∈ Finset.range (N + 1), γ k • δ_hat' k ω‖) := by
    filter_upwards [ae_all_iff.mpr hδ'_ae, ae_all_iff.mpr hδhat'_ae] with ω hδ_eq hδhat_eq
    refine restrictedGap_weightedAvg_le_of_sum_le hxZ_ne hS_pos fun u hu ↦ ?_
    have hstep : ∀ k, γ k * inner ℝ (F u) (xHat k ω - u) ≤
        (1 / 2 : ℝ) * (‖u - x k ω‖ ^ 2 - ‖u - x (k + 1) ω‖ ^ 2) +
          (3 / 2 : ℝ) * (γ k) ^ 2 * (M ^ 2 + ‖δ' k ω - δ_hat' k ω‖ ^ 2) -
          γ k * inner ℝ (δ_hat' k ω) (xHat k ω - x0) +
          γ k * inner ℝ (δ_hat' k ω) (u - x0) := fun k ↦ by
      have hkey := segIter_first_key_bound hne hcomp hconv F_samp γ γ iSeq iHatSeq
        (fun _ ↦ x0) k ω hu.1
      rw [← smul_sub, real_inner_smul_left] at hkey
      have h_cs : γ k * inner ℝ (G k ω - G_hat k ω) (x (k + 1) ω - xHat k ω) -
            (1 / 2 : ℝ) * ‖x (k + 1) ω - xHat k ω‖ ^ 2 ≤
            (1 / 2 : ℝ) * (γ k) ^ 2 * ‖G k ω - G_hat k ω‖ ^ 2 := by
        have hm := mul_le_mul_of_nonneg_left
          (real_inner_le_norm (G k ω - G_hat k ω) (x (k + 1) ω - xHat k ω)) (hγ_nn k)
        nlinarith [sq_nonneg (γ k * ‖G k ω - G_hat k ω‖ - ‖x (k + 1) ω - xHat k ω‖)]
      have hGG_le :
          ‖G k ω - G_hat k ω‖ ≤ L * ‖xHat k ω - x k ω‖ + M + ‖δ' k ω - δ_hat' k ω‖ := by
        have hs : G k ω - G_hat k ω = (F (x k ω) - F (xHat k ω)) + (δ' k ω - δ_hat' k ω) := by
          rw [hδ_eq k, hδhat_eq k]; abel
        have hf := hLM _ (hx_mem k ω) _ (hxHat_mem k ω)
        rw [norm_sub_rev (x k ω) (xHat k ω)] at hf
        linarith [hs ▸ norm_add_le (F (x k ω) - F (xHat k ω)) (δ' k ω - δ_hat' k ω)]
      have hGG_sq : ‖G k ω - G_hat k ω‖ ^ 2 ≤
          3 * L ^ 2 * ‖xHat k ω - x k ω‖ ^ 2 + 3 * M ^ 2 + 3 * ‖δ' k ω - δ_hat' k ω‖ ^ 2 := by
        have hsq1 := pow_le_pow_left₀ (norm_nonneg _) hGG_le 2
        nlinarith [sq_nonneg (L * ‖xHat k ω - x k ω‖ - M), sq_nonneg (M - ‖δ' k ω - δ_hat' k ω‖),
          sq_nonneg (‖δ' k ω - δ_hat' k ω‖ - L * ‖xHat k ω - x k ω‖)]
      have hstep_drop : (3 / 2 : ℝ) * (γ k) ^ 2 * L ^ 2 - 1 / 2 ≤ 0 := by
        have hγL : γ k * L ≤ 1 / Real.sqrt 3 :=
          (mul_le_mul_of_nonneg_right (hγ_le k) hL.le).trans_eq (by field_simp)
        have hsq := pow_le_pow_left₀ (mul_nonneg (hγ_nn k) hL.le) hγL 2
        rw [div_pow, one_pow, Real.sq_sqrt (by norm_num)] at hsq; nlinarith
      have hmono_u : inner ℝ (F u) (xHat k ω - u) ≤ inner ℝ (F (xHat k ω)) (xHat k ω - u) := by
        have hm := GameTheory.isMonotoneOperatorOn_iff.mp hmono _ (hxHat_mem k ω) _ hu.1
        rw [inner_sub_left] at hm; linarith
      have hsplit : inner ℝ (F (xHat k ω)) (xHat k ω - u) = inner ℝ (G_hat k ω) (xHat k ω - u) -
          inner ℝ (δ_hat' k ω) (xHat k ω - x0) + inner ℝ (δ_hat' k ω) (u - x0) := by
        have hid : F (xHat k ω) = G_hat k ω - δ_hat' k ω := by rw [hδhat_eq k]; abel
        have hxid : xHat k ω - u = (xHat k ω - x0) - (u - x0) := by abel
        nth_rw 1 [hid]; rw [inner_sub_left, inner_sub_right]; nth_rw 1 [hxid]
        rw [inner_sub_right]; ring
      have hmm := mul_le_mul_of_nonneg_left (hmono_u.trans_eq hsplit) (hγ_nn k)
      have hqg := mul_le_mul_of_nonneg_left hGG_sq (by positivity : 0 ≤ (1 / 2 : ℝ) * (γ k) ^ 2)
      have hdp := mul_nonpos_of_nonpos_of_nonneg hstep_drop (sq_nonneg ‖xHat k ω - x k ω‖)
      linarith
    have hsum_step := Finset.sum_le_sum fun k (_ : k ∈ Finset.range (N + 1)) ↦ hstep k
    have htele : ∑ k ∈ Finset.range (N + 1),
        (1 / 2 : ℝ) * (‖u - x k ω‖ ^ 2 - ‖u - x (k + 1) ω‖ ^ 2) ≤ R0 ^ 2 / 2 := by
      rw [← Finset.mul_sum, Finset.sum_range_sub' (fun k ↦ ‖u - x k ω‖ ^ 2) (N + 1)]
      have hx0_eq : x 0 ω = x0 := segIter_zero _ _ _ _ _ _ _ _ _ _ _
      have h0_sq : ‖u - x 0 ω‖ ^ 2 ≤ R0 ^ 2 := by
        rw [hx0_eq]; exact pow_le_pow_left₀ (norm_nonneg _) (hZ_rad u hu) 2
      linarith [h0_sq, sq_nonneg ‖u - x (N + 1) ω‖]
    have hmart_u : ∑ k ∈ Finset.range (N + 1), γ k * inner ℝ (δ_hat' k ω) (u - x0) ≤
        R0 * ‖∑ k ∈ Finset.range (N + 1), γ k • δ_hat' k ω‖ := by
      rw [show ∑ k ∈ Finset.range (N + 1), γ k * inner ℝ (δ_hat' k ω) (u - x0) =
          inner ℝ (∑ k ∈ Finset.range (N + 1), γ k • δ_hat' k ω) (u - x0) by
        rw [sum_inner]; exact Finset.sum_congr rfl fun k _ ↦ (real_inner_smul_left _ _ _).symm]
      exact (real_inner_le_norm _ _).trans
        (by rw [mul_comm]; exact mul_le_mul_of_nonneg_right (hZ_rad u hu) (norm_nonneg _))
    simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib] at hsum_step; linarith
  have havg_int : Integrable (fun ω ↦ weightedAvg γ (fun k ↦ xHat k ω) N) μ := by
    rw [show (fun ω ↦ weightedAvg γ (fun k ↦ xHat k ω) N) =
        fun ω ↦ x0 + S⁻¹ • ∑ k ∈ Finset.range (N + 1), γ k • (xHat k ω - x0) from funext fun ω ↦ by
      dsimp only [S]; rw [weightedAvg_def]
      simp only [smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul, smul_smul,
        inv_mul_cancel₀ hS_pos.ne', one_smul]; abel]
    exact (integrable_const x0).add
      ((integrable_finsetSum _ fun k _ ↦ ((hxHat_L2 k).integrable one_le_two).smul (γ k)).smul S⁻¹)
  have hgap_int :
      Integrable (fun ω ↦ restrictedGap X Z F (weightedAvg γ (fun k ↦ xHat k ω) N)) μ :=
    Integrable.mono' (((havg_int.sub (integrable_const x0)).norm.const_mul
      (L * R0 + M + ‖F x0‖)).add (integrable_const |restrictedGap X Z F x0|))
      (hgap_lip.continuous.comp_aestronglyMeasurable havg_int.aestronglyMeasurable)
      (ae_of_all _ fun ω ↦ by
        have hd := hgap_lip.dist_le_mul (weightedAvg γ (fun k ↦ xHat k ω) N) x0
        rw [Real.dist_eq, dist_eq_norm, Real.coe_toNNReal _ (by positivity)] at hd
        simp only [Pi.add_apply, Pi.sub_apply, Real.norm_eq_abs]
        have hab := abs_add_le (restrictedGap X Z F (weightedAvg γ (fun k ↦ xHat k ω) N) -
          restrictedGap X Z F x0) (restrictedGap X Z F x0)
        rw [sub_add_cancel] at hab; linarith)
  have hdiff_int : ∀ k, Integrable (fun ω ↦ ‖δ' k ω - δ_hat' k ω‖ ^ 2) μ := fun k ↦
    ((hδ'_L2 k).sub (hδhat'_L2 k)).integrable_norm_pow (by norm_num)
  have hme_int : ∀ k, Integrable (fun ω ↦ inner ℝ (δ_hat' k ω) (xHat k ω - x0)) μ := fun k ↦
    integrable_inner_of_memLp2 (hδhat'_L2 k) (hxHat_L2 k)
  have hM2_diff : ∀ k, Integrable (fun ω ↦ M ^ 2 + ‖δ' k ω - δ_hat' k ω‖ ^ 2) μ := fun k ↦
    (integrable_const (M ^ 2)).add (hdiff_int k)
  have h1 : Integrable (fun ω ↦ ∑ k ∈ Finset.range (N + 1),
      (3 / 2 : ℝ) * (γ k) ^ 2 * (M ^ 2 + ‖δ' k ω - δ_hat' k ω‖ ^ 2)) μ :=
    integrable_finsetSum (Finset.range (N + 1)) fun k _ ↦ (hM2_diff k).const_mul _
  have h2 : Integrable
      (fun ω ↦ ∑ k ∈ Finset.range (N + 1), γ k * inner ℝ (δ_hat' k ω) (xHat k ω - x0)) μ :=
    integrable_finsetSum (Finset.range (N + 1)) fun k _ ↦ (hme_int k).const_mul (γ k)
  have h3 : Integrable (fun ω ↦ R0 * ‖∑ k ∈ Finset.range (N + 1), γ k • δ_hat' k ω‖) μ :=
    ((memLp_finsetSum (Finset.range (N + 1)) fun k _ ↦
      (hδhat'_L2 k).const_smul (γ k)).norm.integrable one_le_two).const_mul R0
  have h01 : Integrable (fun ω ↦ R0 ^ 2 / 2 + ∑ k ∈ Finset.range (N + 1),
      (3 / 2 : ℝ) * (γ k) ^ 2 * (M ^ 2 + ‖δ' k ω - δ_hat' k ω‖ ^ 2)) μ :=
    (integrable_const (R0 ^ 2 / 2)).add h1
  have h012 : Integrable (fun ω ↦ (R0 ^ 2 / 2 + ∑ k ∈ Finset.range (N + 1),
      (3 / 2 : ℝ) * (γ k) ^ 2 * (M ^ 2 + ‖δ' k ω - δ_hat' k ω‖ ^ 2)) -
      ∑ k ∈ Finset.range (N + 1), γ k * inner ℝ (δ_hat' k ω) (xHat k ω - x0)) μ := h01.sub h2
  have h0123 : Integrable (fun ω ↦ S⁻¹ * ((R0 ^ 2 / 2 + ∑ k ∈ Finset.range (N + 1),
      (3 / 2 : ℝ) * (γ k) ^ 2 * (M ^ 2 + ‖δ' k ω - δ_hat' k ω‖ ^ 2)) -
      ∑ k ∈ Finset.range (N + 1), γ k * inner ℝ (δ_hat' k ω) (xHat k ω - x0) +
      R0 * ‖∑ k ∈ Finset.range (N + 1), γ k • δ_hat' k ω‖)) μ := (h012.add h3).const_mul S⁻¹
  have hint_le := integral_mono_ae hgap_int h0123 hae_gap
  have h_int_h1 : ∫ ω, ∑ k ∈ Finset.range (N + 1),
      (3 / 2 : ℝ) * (γ k) ^ 2 * (M ^ 2 + ‖δ' k ω - δ_hat' k ω‖ ^ 2) ∂μ ≤
      (3 / 2 : ℝ) * (M ^ 2 + 2 * σ ^ 2) * S2 := by
    rw [integral_finsetSum _ fun k _ ↦ (hM2_diff k).const_mul _]
    calc ∑ k ∈ Finset.range (N + 1),
          ∫ ω, (3 / 2 : ℝ) * (γ k) ^ 2 * (M ^ 2 + ‖δ' k ω - δ_hat' k ω‖ ^ 2) ∂μ
        = ∑ k ∈ Finset.range (N + 1), (3 / 2 : ℝ) * (γ k) ^ 2 *
            (M ^ 2 + ∫ ω, ‖δ' k ω - δ_hat' k ω‖ ^ 2 ∂μ) :=
          Finset.sum_congr rfl fun k _ ↦ by
            rw [integral_const_mul, integral_add (integrable_const _) (hdiff_int k),
              integral_const, probReal_univ, smul_eq_mul, one_mul]
      _ ≤ ∑ k ∈ Finset.range (N + 1), (3 / 2 : ℝ) * (γ k) ^ 2 * (M ^ 2 + 2 * σ ^ 2) :=
          Finset.sum_le_sum fun k _ ↦ by have hk := h_diff_sq_int k; gcongr
      _ = (3 / 2 : ℝ) * (M ^ 2 + 2 * σ ^ 2) * S2 := by
          rw [← Finset.sum_mul, ← Finset.mul_sum]; dsimp only [S2]; ring
  have h_int_h2 : ∫ ω, ∑ k ∈ Finset.range (N + 1),
      γ k * inner ℝ (δ_hat' k ω) (xHat k ω - x0) ∂μ = 0 := by
    rw [integral_finsetSum _ fun k _ ↦ (hme_int k).const_mul _]
    exact Finset.sum_eq_zero fun k _ ↦ by rw [integral_const_mul, h_mart_extrap k, mul_zero]
  have h_int_h3 : ∫ ω, R0 * ‖∑ k ∈ Finset.range (N + 1), γ k • δ_hat' k ω‖ ∂μ ≤
      R0 * (σ * Real.sqrt S2) := by
    rw [integral_const_mul]; exact mul_le_mul_of_nonneg_left h_mart_sum hR0
  rw [integral_const_mul, integral_add h012 h3, integral_sub h01 h2,
    integral_add (integrable_const (R0 ^ 2 / 2)) h1,
    integral_const, probReal_univ, smul_eq_mul, one_mul, h_int_h2, sub_zero] at hint_le
  calc ∫ ω, restrictedGap X Z F (weightedAvg γ (fun k ↦ xHat k ω) N) ∂μ
      ≤ S⁻¹ * (R0 ^ 2 / 2 + (3 / 2 : ℝ) * (M ^ 2 + 2 * σ ^ 2) * S2 + R0 * (σ * Real.sqrt S2)) :=
        hint_le.trans (mul_le_mul_of_nonneg_left (by linarith) (inv_nonneg.mpr hS_pos.le))
    _ = R0 ^ 2 / (2 * S) + (3 / 2) * (M ^ 2 + 2 * σ ^ 2) * S2 / S +
          R0 * σ * Real.sqrt S2 / S := by ring

end SharedHelpers

/-! ### Part 1: Compact-Domain I-SEG Rate (`proposition:I-SEG-gap-compact`) -/

section ISEGCompactGap

private lemma exp_clamp01_lyapunov (y : ℝ) :
    Real.exp (2560 * min 1 (max 0 y)) + 2560 * Real.exp 2560 * max 0 (y - 1) ≤
      Real.exp (2560 * y) + 1 := by
  rcases le_total y 0 with hy0 | hy0
  · rw [max_eq_left hy0, min_eq_right zero_le_one, max_eq_left (by linarith)]
    simp only [mul_zero, Real.exp_zero, add_zero, le_add_iff_nonneg_left]; positivity
  · rcases le_total y 1 with hy1 | hy1
    · rw [max_eq_right hy0, min_eq_right hy1, max_eq_left (by linarith)]; linarith
    · rw [max_eq_right hy0, min_eq_left hy1, max_eq_right (by linarith), mul_one]
      have hexp : Real.exp (2560 * y) = Real.exp 2560 * Real.exp (2560 * (y - 1)) := by
        rw [← Real.exp_add]; congr 1; ring
      have hmul := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (2560 * (y - 1)))
        (Real.exp_pos 2560).le
      linarith

private lemma exp_clamp01_mgf_step (y : ℝ) :
    let φ : ℝ → ℝ :=
      fun z ↦ Real.exp (2560 * min 1 (max 0 z)) + 2560 * Real.exp 2560 * max 0 (z - 1)
    (1 / 2 : ℝ) * (φ (y - 1 / 100000 - 1 / 16000) + φ (y - 1 / 100000 + 1 / 16000)) ≤
      (79 / 80 : ℝ) * Real.exp (2560 * y) + 1 := by
  intro φ
  have hb1 := Real.exp_bound (x := (4 / 25 : ℝ)) (by norm_num) (n := 4) (by norm_num)
  have hb2 := Real.exp_bound (x := (-4 / 25 : ℝ)) (by norm_num) (n := 4) (by norm_num)
  have hb3 := Real.exp_bound (x := (-16 / 625 : ℝ)) (by norm_num) (n := 2) (by norm_num)
  norm_num [Finset.sum_range_succ, Nat.factorial] at hb1 hb2 hb3
  have hmgf : (1 / 2 : ℝ) * (Real.exp (4 / 25) + Real.exp (-4 / 25)) * Real.exp (-16 / 625) ≤
      79 / 80 := by
    nlinarith [(abs_le.mp hb1).2, (abs_le.mp hb2).2, (abs_le.mp hb3).2, Real.exp_pos (-16 / 625)]
  have h0 := exp_clamp01_lyapunov (y - 1 / 100000 - 1 / 16000)
  have h1 := exp_clamp01_lyapunov (y - 1 / 100000 + 1 / 16000)
  have he0 : Real.exp (2560 * (y - 1 / 100000 - 1 / 16000)) =
      Real.exp (2560 * y) * Real.exp (-16 / 625) * Real.exp (-4 / 25) := by
    rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
  have he1 : Real.exp (2560 * (y - 1 / 100000 + 1 / 16000)) =
      Real.exp (2560 * y) * Real.exp (-16 / 625) * Real.exp (4 / 25) := by
    rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
  have hm := mul_le_mul_of_nonneg_left hmgf (Real.exp_pos (2560 * y)).le
  dsimp only [φ]; linarith

private lemma pow_79_80_mul_exp_2560_le_one (n : ℕ) (hn : n = 4000000) :
    (79 / 80 : ℝ) ^ n * Real.exp 2560 ≤ 1 := by
  subst hn
  have h1 : (79 / 80 : ℝ) ≤ Real.exp (-1 / 80) := by linarith [Real.add_one_le_exp (-1 / 80 : ℝ)]
  have hpow : (79 / 80 : ℝ) ^ (4000000 : ℕ) ≤ Real.exp (-50000) := by
    calc (79 / 80 : ℝ) ^ (4000000 : ℕ)
        ≤ (Real.exp (-1 / 80)) ^ (4000000 : ℕ) := pow_le_pow_left₀ (by norm_num) h1 _
      _ = Real.exp ((4000000 : ℕ) * (-1 / 80)) := (Real.exp_nat_mul _ _).symm
      _ = Real.exp (-50000) := by norm_num
  calc (79 / 80 : ℝ) ^ (4000000 : ℕ) * Real.exp 2560
      ≤ Real.exp (-50000) * Real.exp 2560 := mul_le_mul_of_nonneg_right hpow (Real.exp_pos _).le
    _ = Real.exp (-47440) := by rw [← Real.exp_add]; norm_num
    _ ≤ 1 := Real.exp_le_one_iff.mpr (by norm_num)

/-- Analytic 1D counterexample disproving the uncentered `7 / 8` compact-domain `I-SEG` gap bound
on `X = Set.Icc (0 : ℝ) 1` at `x0 = 1`, `N = 3999999`, `L = 1`, `M = 0`, `σ = √3 / 16000`, and
constant operator `F _ = √3 / 100000`, using the exponential Lyapunov function `exp (2560 * x)`. -/
theorem iseg_gap_compact_seven_eighths_counterexample :
    let X : Set ℝ := Set.Icc 0 1
    let hne : X.Nonempty := ⟨0, Set.left_mem_Icc.mpr zero_le_one⟩
    let hcomp : IsComplete X := isClosed_Icc.isComplete
    let hconv : Convex ℝ X := convex_Icc 0 1
    let D : ℝ := Metric.diam X
    let N : ℕ := 3999999
    let L : ℝ := 1
    let M : ℝ := 0
    let σ : ℝ := Real.sqrt 3 / 16000
    let c : ℝ := Real.sqrt 3 / 100000
    let F : ℝ → ℝ := fun _ ↦ c
    let F_samp : Fin 2 → ℝ → ℝ := fun i _ ↦ c + signOfIdx i * σ
    let γ_formula : ℝ := min (1 / (Real.sqrt 3 * L))
      (D * Real.sqrt (1 / (7 * ((N : ℝ) + 1) * (M ^ 2 + 2 * σ ^ 2))))
    let γ : ℕ → ℝ := fun _ ↦ γ_formula
    let iSeq : ℕ → (ℕ → Fin 2 × Fin 2) → Fin 2 := fun k ω ↦ (ω k).1
    let iHatSeq : ℕ → (ℕ → Fin 2 × Fin 2) → Fin 2 := fun k ω ↦ (ω k).2
    let x := segIter X hne hcomp hconv F_samp γ γ iSeq iHatSeq (fun _ ↦ 1)
    let xHat := segExtrap X hne hcomp hconv F_samp γ γ iSeq iHatSeq (fun _ ↦ 1)
    IsCompact X ∧ Convex ℝ X ∧ X.Nonempty ∧ D = 1 ∧ 0 < σ ∧ 0 < M ^ 2 + 2 * σ ^ 2 ∧
      GameTheory.IsMonotoneOperatorOn X F ∧
      (∀ a ∈ X, ∀ b ∈ X, ‖F a - F b‖ ≤ L * ‖a - b‖ + M) ∧
      (1 : ℝ) ∈ X ∧ γ_formula = 1 / Real.sqrt 3 ∧
      IsUnbiasedOracle iidBitPairMeasure iidBitPairFiltration F F_samp x iSeq ∧
      IsUnbiasedOracle iidBitPairMeasure iidBitPairHalfFiltration F F_samp xHat iHatSeq ∧
      HasBoundedVariance iidBitPairMeasure iidBitPairFiltration F F_samp x iSeq σ ∧
      HasBoundedVariance iidBitPairMeasure iidBitPairHalfFiltration F F_samp xHat iHatSeq σ ∧
      max (7 * L * D ^ 2 / (8 * ((N : ℝ) + 1)))
        (7 * D * Real.sqrt ((M ^ 2 + 2 * σ ^ 2) / (6 * ((N : ℝ) + 1)))) <
        ∫ ω, restrictedGap X X F (ergodicAvg (fun k ↦ xHat k ω) N) ∂iidBitPairMeasure := by
  intro X hne hcomp hconv D N L M σ c F F_samp γ_formula γ iSeq iHatSeq x xHat
  have hD : D = 1 := by simp [D, X, Real.diam_Icc]
  have hσ_pos : 0 < σ := by positivity
  have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hγf : γ_formula = 1 / Real.sqrt 3 := by
    have h1 : 1 / (Real.sqrt 3 * L) = Real.sqrt (1 / 3) := by
      rw [Real.sqrt_div zero_le_one, Real.sqrt_one]; simp [L]
    have h2 : D * Real.sqrt (1 / (7 * ((N : ℝ) + 1) * (M ^ 2 + 2 * σ ^ 2))) =
        Real.sqrt (32 / 21) := by
      rw [hD, one_mul]; congr 1; simp only [N, M, σ, div_pow, hsq3]; norm_num
    have hle : 1 / (Real.sqrt 3 * L) ≤
        D * Real.sqrt (1 / (7 * ((N : ℝ) + 1) * (M ^ 2 + 2 * σ ^ 2))) := by
      rw [h1, h2]; exact Real.sqrt_le_sqrt (by norm_num)
    dsimp only [γ_formula]; rw [min_eq_left hle]; simp [L]
  let a : ℝ := 1 / 100000; let b : ℝ := 1 / 16000
  have ha_eq : γ_formula * c = a := by
    rw [hγf]; dsimp only [c, a]; field_simp [Real.sqrt_ne_zero'.mpr (by norm_num : (0 : ℝ) < 3)]
  have hb_eq : γ_formula * σ = b := by
    rw [hγf]; dsimp only [σ, b]; field_simp [Real.sqrt_ne_zero'.mpr (by norm_num : (0 : ℝ) < 3)]
  let μ : Measure (ℕ → Fin 2 × Fin 2) := iidBitPairMeasure
  let z : ℕ → (ℕ → Fin 2 × Fin 2) → ℝ := fun k ω ↦ x k ω - a - b * signOfIdx (ω k).2
  let l : ℕ → (ℕ → Fin 2 × Fin 2) → ℝ := fun k ω ↦ max 0 (-z k ω)
  let u : ℕ → (ℕ → Fin 2 × Fin 2) → ℝ := fun k ω ↦ max 0 (z k ω - 1)
  have hx_mem : ∀ k ω, x k ω ∈ X := fun k ω ↦
    segIter_mem hne hcomp hconv F_samp γ γ iSeq iHatSeq (Set.right_mem_Icc.mpr zero_le_one) k
  have hxHat_mem : ∀ k ω, xHat k ω ∈ X := fun k ω ↦
    segExtrap_mem hne hcomp hconv F_samp γ γ iSeq iHatSeq (fun _ ↦ 1) k ω
  have hx_succ_eq : ∀ k ω, x (k + 1) ω = min 1 (max 0 (z k ω)) := fun k ω ↦ by
    have hev : γ k • F_samp (iHatSeq k ω) (xHat k ω) = a + b * signOfIdx (ω k).2 := by
      simp only [γ, F_samp, iHatSeq, smul_eq_mul, mul_add, ha_eq]
      rw [← mul_assoc, mul_comm γ_formula, mul_assoc, hb_eq, mul_comm]
    dsimp only [x]; rw [segIter_succ, hev, clamp01_eq_hilbertProjection]; congr 2
    dsimp only [z, x]; ring
  have hxHat_eq : ∀ k ω, xHat k ω = min 1 (max 0 (x k ω - a - b * signOfIdx (ω k).1)) :=
    fun k ω ↦ by
      have hev : γ k • F_samp (iSeq k ω) (x k ω) = a + b * signOfIdx (ω k).1 := by
        simp only [γ, F_samp, iSeq, smul_eq_mul, mul_add, ha_eq]
        rw [← mul_assoc, mul_comm γ_formula, mul_assoc, hb_eq, mul_comm]
      dsimp only [xHat]; rw [segExtrap_eq, hev, clamp01_eq_hilbertProjection]; congr 2
      dsimp only [x]; ring
  have hx_meas : ∀ k, Measurable[iidBitPairFiltration k] (x k) := fun k ↦ by
    induction k with
    | zero => exact measurable_const
    | succ m ih =>
      rw [show x (m + 1) = fun ω ↦ min 1 (max 0 (z m ω)) from funext (hx_succ_eq m)]
      exact measurable_const.min (measurable_const.max (((ih.mono (iidBitPairFiltration.mono
        (Nat.le_succ m)) le_rfl).sub measurable_const).sub (measurable_const.mul
        ((measurable_of_finite signOfIdx).comp
          (measurable_snd_iidBitPairFiltration_of_lt (Nat.lt_succ_self m))))))
  have hxHat_meas : ∀ k, Measurable[iidBitPairHalfFiltration k] (xHat k) := fun k ↦ by
    rw [show xHat k = fun ω ↦ min 1 (max 0 (x k ω - a - b * signOfIdx (ω k).1)) from
      funext (hxHat_eq k)]
    exact measurable_const.min (measurable_const.max ((((hx_meas k).mono
      (iidBitPairFiltration_le_half k) le_rfl).sub measurable_const).sub (measurable_const.mul
      ((measurable_of_finite signOfIdx).comp (measurable_fst_iidBitPairHalfFiltration k)))))
  obtain ⟨hunb1, hvar1⟩ := oracle_const_rademacher_pair c σ hσ_pos.le iidBitPairFiltration iSeq
    (fun k ↦ measurable_fst.comp (measurable_pi_apply k))
    condExp_signOfIdx_fst_iidBitPairFiltration x
  obtain ⟨hunb2, hvar2⟩ := oracle_const_rademacher_pair c σ hσ_pos.le iidBitPairHalfFiltration
    iHatSeq (fun k ↦ measurable_snd.comp (measurable_pi_apply k))
    condExp_signOfIdx_snd_iidBitPairHalfFiltration xHat
  refine ⟨isCompact_Icc, hconv, hne, hD, hσ_pos, by positivity, fun _ _ _ _ ↦ by simp [F],
    fun _ _ _ _ ↦ by simp only [F, sub_self, norm_zero]; positivity,
    Set.right_mem_Icc.mpr zero_le_one, hγf, hunb1, hunb2, hvar1, hvar2, ?_⟩
  have hxm : ∀ k, Measurable (x k) := fun k ↦ (hx_meas k).mono (iidBitPairFiltration.le k) le_rfl
  have hzm : ∀ k, Measurable (z k) := fun k ↦ ((hxm k).sub measurable_const).sub
    (measurable_const.mul ((measurable_of_finite signOfIdx).comp
      (measurable_snd.comp (measurable_pi_apply k))))
  have hl_bd : ∀ k ω, 0 ≤ l k ω ∧ l k ω ≤ a + b := fun k ω ↦ ⟨le_max_left _ _,
    max_le (by positivity) (by
      have := abs_le.mp (show |signOfIdx (ω k).2| ≤ 1 by simp)
      dsimp [z, a, b]; linarith [(hx_mem k ω).1])⟩
  have hu_bd : ∀ k ω, 0 ≤ u k ω ∧ u k ω ≤ b := fun k ω ↦ ⟨le_max_left _ _, max_le (by positivity)
    (by have := abs_le.mp (show |signOfIdx (ω k).2| ≤ 1 by simp)
        dsimp [z, a, b]; linarith [(hx_mem k ω).2])⟩
  have hzb : ∀ k ω, |z k ω| ≤ 1 + a + b := fun k ω ↦ by
    have := abs_le.mp (show |signOfIdx (ω k).2| ≤ 1 by simp)
    exact abs_le.mpr ⟨by dsimp [z, a, b]; linarith [(hx_mem k ω).1],
      by dsimp [z, a, b]; linarith [(hx_mem k ω).2]⟩
  have hx_int : ∀ k, Integrable (x k) μ := fun k ↦ integrable_of_abs_le (hxm k) 1 fun ω ↦
    by rw [abs_of_nonneg (hx_mem k ω).1]; exact (hx_mem k ω).2
  have hxHat_int : ∀ k, Integrable (xHat k) μ := fun k ↦ integrable_of_abs_le
    ((hxHat_meas k).mono (iidBitPairHalfFiltration.le k) le_rfl) 1 fun ω ↦
      by rw [abs_of_nonneg (hxHat_mem k ω).1]; exact (hxHat_mem k ω).2
  have hx_sq_int : ∀ k, Integrable (fun ω ↦ x k ω ^ 2) μ := fun k ↦ integrable_of_abs_le
    ((hxm k).pow_const 2) 1 fun ω ↦ by
      rw [abs_of_nonneg (sq_nonneg _)]; nlinarith [(hx_mem k ω).1, (hx_mem k ω).2]
  have hV_int : ∀ k, Integrable (fun ω ↦ Real.exp (2560 * x k ω)) μ := fun k ↦ integrable_of_abs_le
    ((hxm k).const_mul 2560 |>.exp) (Real.exp 2560) fun ω ↦ by
      rw [abs_of_pos (Real.exp_pos _)]; exact Real.exp_le_exp.mpr (by linarith [(hx_mem k ω).2])
  have hl_int : ∀ k, Integrable (l k) μ := fun k ↦ integrable_of_abs_le
    (measurable_const.max (hzm k).neg) (a + b) fun ω ↦ by
      rw [abs_of_nonneg (hl_bd k ω).1]; exact (hl_bd k ω).2
  have hu_int : ∀ k, Integrable (u k) μ := fun k ↦ integrable_of_abs_le
    (measurable_const.max ((hzm k).sub measurable_const)) b fun ω ↦ by
      rw [abs_of_nonneg (hu_bd k ω).1]; exact (hu_bd k ω).2
  have hl_sq_int : ∀ k, Integrable (fun ω ↦ l k ω ^ 2) μ := fun k ↦ integrable_of_abs_le
    ((measurable_const.max (hzm k).neg).pow_const 2) ((a + b) ^ 2) fun ω ↦ by
      rw [abs_of_nonneg (sq_nonneg _)]; exact pow_le_pow_left₀ (hl_bd k ω).1 (hl_bd k ω).2 2
  have hu_sq_int : ∀ k, Integrable (fun ω ↦ u k ω ^ 2) μ := fun k ↦ integrable_of_abs_le
    ((measurable_const.max ((hzm k).sub measurable_const)).pow_const 2) (b ^ 2) fun ω ↦ by
      rw [abs_of_nonneg (sq_nonneg _)]; exact pow_le_pow_left₀ (hu_bd k ω).1 (hu_bd k ω).2 2
  have hz_int : ∀ k, Integrable (z k) μ :=
    fun k ↦ integrable_of_abs_le (hzm k) (1 + a + b) (hzb k)
  have hz_sq_int : ∀ k, Integrable (fun ω ↦ z k ω ^ 2) μ := fun k ↦ integrable_of_abs_le
    ((hzm k).pow_const 2) ((1 + a + b) ^ 2) fun ω ↦ by
      rw [abs_of_nonneg (sq_nonneg _), ← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hzb k ω) 2
  have hex_hat : ∀ k, ∫ ω, xHat k ω ∂μ = ∫ ω, x (k + 1) ω ∂μ := fun k ↦ by
    have hg1 : (fun ω ↦ min 1 (max 0 (x k ω - a - b * signOfIdx (ω k).1))) = xHat k :=
      funext fun ω ↦ (hxHat_eq k ω).symm
    have hg2 : (fun ω ↦ min 1 (max 0 (x k ω - a - b * signOfIdx (ω k).2))) = x (k + 1) :=
      funext fun ω ↦ (hx_succ_eq k ω).symm
    have h1 := integral_comp_iidBitPair (hx_meas k)
      (g := fun y p ↦ min 1 (max 0 (y - a - b * signOfIdx p.1))) (fun _ ↦ by fun_prop)
      (hg1 ▸ hxHat_int k)
    have h2 := integral_comp_iidBitPair (hx_meas k)
      (g := fun y p ↦ min 1 (max 0 (y - a - b * signOfIdx p.2))) (fun _ ↦ by fun_prop)
      (hg2 ▸ hx_int (k + 1))
    rw [← hg1, h1, ← hg2, h2]; congr 1; ext ω; ring
  have hV_step : ∀ k, (∫ ω, Real.exp (2560 * x (k + 1) ω) ∂μ) +
      2560 * Real.exp 2560 * ∫ ω, u k ω ∂μ ≤
      (79 / 80 : ℝ) * ∫ ω, Real.exp (2560 * x k ω) ∂μ + 1 := fun k ↦ by
    let φ : ℝ → ℝ :=
      fun y ↦ Real.exp (2560 * min 1 (max 0 y)) + 2560 * Real.exp 2560 * max 0 (y - 1)
    let P : ℝ → ℝ := fun y ↦ (1 / 2 : ℝ) * (φ (y - a - b) + φ (y - a + b))
    have hlhs : (∫ ω, Real.exp (2560 * x (k + 1) ω) ∂μ) + 2560 * Real.exp 2560 * ∫ ω, u k ω ∂μ =
        ∫ ω, φ (x k ω - a - b * signOfIdx (ω k).2) ∂iidBitPairMeasure := by
      rw [← integral_const_mul, ← integral_add (hV_int (k + 1)) ((hu_int k).const_mul _)]
      congr 1; ext ω; simp only [φ, hx_succ_eq k ω, u, z]
    have hφ_int : Integrable (fun ω ↦ φ (z k ω)) μ := by
      rw [show (fun ω ↦ φ (z k ω)) =
          fun ω ↦ Real.exp (2560 * x (k + 1) ω) + 2560 * Real.exp 2560 * u k ω from
        funext fun ω ↦ by simp only [φ, hx_succ_eq k ω, u]]
      exact (hV_int (k + 1)).add ((hu_int k).const_mul _)
    have hce : ∫ ω, φ (x k ω - a - b * signOfIdx (ω k).2) ∂iidBitPairMeasure =
        ∫ ω, P (x k ω) ∂μ := by
      rw [integral_comp_iidBitPair (hx_meas k) (g := fun y p ↦ φ (y - a - b * signOfIdx p.2))
        (fun _ ↦ by dsimp only [φ]; fun_prop) hφ_int]
      congr 1; ext ω
      simp only [P, signOfIdx_zero, signOfIdx_one, mul_one, mul_neg, sub_neg_eq_add]; ring
    have hp_pt : ∀ ω, P (x k ω) ≤ (79 / 80 : ℝ) * Real.exp (2560 * x k ω) + 1 := fun ω ↦ by
      simpa [P, a, b] using exp_clamp01_mgf_step (x k ω)
    have hp_cont : Continuous P := by dsimp only [P, φ]; fun_prop
    have hp_int : Integrable (fun ω ↦ P (x k ω)) μ :=
      integrable_of_abs_le (hp_cont.measurable.comp (hxm k))
        ((79 / 80 : ℝ) * Real.exp 2560 + 1) fun ω ↦ by
        have hpt := hp_pt ω
        have hP_nn : 0 ≤ P (x k ω) := by dsimp only [P, φ]; positivity
        have hex := Real.exp_le_exp.mpr (by linarith [(hx_mem k ω).2] : 2560 * x k ω ≤ 2560)
        rw [abs_of_nonneg hP_nn]; linarith
    have hr_eq : ∫ ω, ((79 / 80 : ℝ) * Real.exp (2560 * x k ω) + 1) ∂μ =
        (79 / 80 : ℝ) * ∫ ω, Real.exp (2560 * x k ω) ∂μ + 1 := by
      rw [integral_add (f := fun ω ↦ (79 / 80 : ℝ) * Real.exp (2560 * x k ω)) (g := fun _ ↦ 1)
          ((hV_int k).const_mul _) (integrable_const 1),
        integral_const_mul, integral_const, probReal_univ, smul_eq_mul, mul_one]
    exact (hlhs.trans hce).trans_le ((integral_mono hp_int
      (((hV_int k).const_mul _).add (integrable_const 1)) hp_pt).trans_eq hr_eq)
  have hV_bd : ∀ k, ∫ ω, Real.exp (2560 * x k ω) ∂μ ≤ (79 / 80 : ℝ) ^ k * Real.exp 2560 + 80 :=
    fun k ↦ by
      induction k with
      | zero =>
        simp only [show ∀ ω, x 0 ω = 1 from fun _ ↦ rfl, mul_one, integral_const, probReal_univ,
          smul_eq_mul, one_mul, pow_zero]; linarith
      | succ m ih =>
        have hdrop : 0 ≤ 2560 * Real.exp 2560 * ∫ ω, u m ω ∂μ :=
          mul_nonneg (by positivity) (integral_nonneg fun ω ↦ (hu_bd m ω).1)
        have hs := hV_step m; rw [pow_succ']; linarith
  have hV_N1 : ∫ ω, Real.exp (2560 * x (N + 1) ω) ∂μ ≤ 81 :=
    (hV_bd (N + 1)).trans (le_trans (add_le_add (pow_79_80_mul_exp_2560_le_one (N + 1) rfl)
      (le_refl 80)) (by norm_num : (1 : ℝ) + 80 ≤ 81))
  have hx_N1_sq : ∫ ω, x (N + 1) ω ^ 2 ∂μ ≤ 162 / 2560 ^ 2 := by
    have hpt : ∀ ω, x (N + 1) ω ^ 2 ≤ (2 / 2560 ^ 2 : ℝ) * Real.exp (2560 * x (N + 1) ω) :=
      fun ω ↦ by
        have hs := Real.sum_le_exp_of_nonneg
          (show 0 ≤ 2560 * x (N + 1) ω from mul_nonneg (by norm_num) (hx_mem (N + 1) ω).1) 3
        norm_num [Finset.sum_range_succ, Nat.factorial] at hs; nlinarith [(hx_mem (N + 1) ω).1]
    have hmono := integral_mono (hx_sq_int (N + 1)) ((hV_int (N + 1)).const_mul _) hpt
    rw [integral_const_mul] at hmono; linarith
  have hsum_u : ∑ k ∈ Finset.range (N + 1), ∫ ω, u k ω ∂μ ≤
      1 / 2560 + ((N : ℝ) + 1) / (2560 * (2560 ^ 3 / 6)) := by
    have hsum := Finset.sum_le_sum fun k (_ : k ∈ Finset.range (N + 1)) ↦
      have hVk_nn : 0 ≤ ∫ ω, Real.exp (2560 * x k ω) ∂μ :=
        integral_nonneg fun ω ↦ (Real.exp_pos _).le
      show (∫ ω, Real.exp (2560 * x (k + 1) ω) ∂μ - ∫ ω, Real.exp (2560 * x k ω) ∂μ) +
          2560 * Real.exp 2560 * ∫ ω, u k ω ∂μ ≤ 1 by linarith [hV_step k]
    rw [Finset.sum_add_distrib,
      Finset.sum_range_sub (fun k ↦ ∫ ω, Real.exp (2560 * x k ω) ∂μ) (N + 1),
      ← Finset.mul_sum, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one,
      Nat.cast_add, Nat.cast_one] at hsum
    have hV0 : ∫ ω, Real.exp (2560 * x 0 ω) ∂μ = Real.exp 2560 := by
      simp only [show ∀ ω, x 0 ω = 1 from fun _ ↦ rfl, mul_one, integral_const, probReal_univ,
        smul_eq_mul, one_mul]
    have hVN_nn : 0 ≤ ∫ ω, Real.exp (2560 * x (N + 1) ω) ∂μ :=
      integral_nonneg fun ω ↦ (Real.exp_pos _).le
    have hexp_lb : (2560 : ℝ) ^ 3 / 6 ≤ Real.exp 2560 := by
      have hs4 := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 2560) 4
      norm_num [Finset.sum_range_succ, Nat.factorial] at hs4; linarith
    have hpos : (0 : ℝ) < 2560 * Real.exp 2560 := by positivity
    have hdiv1 : ∑ k ∈ Finset.range (N + 1), ∫ ω, u k ω ∂μ ≤
        1 / 2560 + ((N : ℝ) + 1) / (2560 * Real.exp 2560) := by
      calc ∑ k ∈ Finset.range (N + 1), ∫ ω, u k ω ∂μ
          ≤ (Real.exp 2560 + ((N : ℝ) + 1)) / (2560 * Real.exp 2560) :=
            (le_div_iff₀ hpos).mpr (by rw [hV0] at hsum; linarith)
        _ = 1 / 2560 + ((N : ℝ) + 1) / (2560 * Real.exp 2560) := by field_simp [hpos.ne']
    have hdiv2 := div_le_div_of_nonneg_left (by positivity : (0 : ℝ) ≤ (N : ℝ) + 1)
      (by positivity : (0 : ℝ) < 2560 * ((2560 : ℝ) ^ 3 / 6))
      (mul_le_mul_of_nonneg_left hexp_lb (by norm_num))
    linarith
  have hex_z : ∀ k, ∫ ω, z k ω ∂μ = ∫ ω, x k ω ∂μ - a := fun k ↦ by
    rw [integral_comp_iidBitPair (hx_meas k) (g := fun y p ↦ y - a - b * signOfIdx p.2)
      (fun _ ↦ by fun_prop) (hz_int k)]
    simp only [signOfIdx_zero, signOfIdx_one, mul_one, mul_neg, sub_neg_eq_add]
    rw [show (fun ω ↦ (1 / 4 : ℝ) * ((x k ω - a - b) + (x k ω - a + b) +
      (x k ω - a - b) + (x k ω - a + b))) = fun ω ↦ x k ω - a from funext fun ω ↦ by ring,
      integral_sub (hx_int k) (integrable_const a), integral_const, probReal_univ, smul_eq_mul,
      one_mul]
  have hex_z_sq : ∀ k, ∫ ω, z k ω ^ 2 ∂μ =
      ∫ ω, x k ω ^ 2 ∂μ - 2 * a * ∫ ω, x k ω ∂μ + (a ^ 2 + b ^ 2) := fun k ↦ by
    rw [integral_comp_iidBitPair (hx_meas k) (g := fun y p ↦ (y - a - b * signOfIdx p.2) ^ 2)
      (fun _ ↦ by fun_prop) (hz_sq_int k)]
    simp only [signOfIdx_zero, signOfIdx_one, mul_one, mul_neg, sub_neg_eq_add]
    rw [show (fun ω ↦ (1 / 4 : ℝ) * ((x k ω - a - b) ^ 2 + (x k ω - a + b) ^ 2 +
      (x k ω - a - b) ^ 2 + (x k ω - a + b) ^ 2)) =
      fun ω ↦ (x k ω ^ 2 - 2 * a * x k ω) + (a ^ 2 + b ^ 2) from funext fun ω ↦ by ring,
      integral_add (f := fun ω ↦ x k ω ^ 2 - 2 * a * x k ω) (g := fun _ ↦ a ^ 2 + b ^ 2)
        ((hx_sq_int k).sub ((hx_int k).const_mul (2 * a))) (integrable_const (a ^ 2 + b ^ 2)),
      integral_sub (hx_sq_int k) ((hx_int k).const_mul (2 * a)), integral_const_mul,
      integral_const, probReal_univ, smul_eq_mul, one_mul]
  have hsum_l : ∑ k ∈ Finset.range (N + 1), ∫ ω, l k ω ∂μ ≤
      ((N : ℝ) + 1) * a + ∑ k ∈ Finset.range (N + 1), ∫ ω, u k ω ∂μ := by
    have hstep : ∀ k, ∫ ω, x (k + 1) ω ∂μ = ∫ ω, x k ω ∂μ - a + ∫ ω, l k ω ∂μ - ∫ ω, u k ω ∂μ :=
      fun k ↦ by
        rw [show (fun ω ↦ x (k + 1) ω) = fun ω ↦ (z k ω + l k ω) - u k ω from
          funext fun ω ↦ by rw [hx_succ_eq]; exact (clamp01_reflection (z k ω)).2.2.1,
          integral_sub (f := fun ω ↦ z k ω + l k ω) (g := u k)
            ((hz_int k).add (hl_int k)) (hu_int k),
          integral_add (hz_int k) (hl_int k), hex_z k]
    have hsum := Finset.sum_congr rfl fun k (_ : k ∈ Finset.range (N + 1)) ↦ hstep k
    simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_const, Finset.card_range,
      nsmul_eq_mul, Nat.cast_add, Nat.cast_one] at hsum
    have htele := Finset.sum_range_sub (fun k ↦ ∫ ω, x k ω ∂μ) (N + 1)
    rw [Finset.sum_sub_distrib] at htele
    have h0 : ∫ ω, x 0 ω ∂μ = 1 := by
      simp only [show ∀ ω, x 0 ω = 1 from fun _ ↦ rfl, integral_const, probReal_univ,
        smul_eq_mul, one_mul]
    have hxN1_le : ∫ ω, x (N + 1) ω ∂μ ≤ 1 := by
      simpa [integral_const] using integral_mono (hx_int (N + 1)) (integrable_const (1 : ℝ))
        fun ω ↦ (hx_mem (N + 1) ω).2
    linarith
  have hsum_x_lb : (1012 / 1000 : ℝ) ≤ 2 * a * ∑ k ∈ Finset.range (N + 1), ∫ ω, x k ω ∂μ := by
    have hstep : ∀ k, ∫ ω, x (k + 1) ω ^ 2 ∂μ =
        ∫ ω, x k ω ^ 2 ∂μ - 2 * a * ∫ ω, x k ω ∂μ + (a ^ 2 + b ^ 2) -
        ∫ ω, l k ω ^ 2 ∂μ - ∫ ω, u k ω ^ 2 ∂μ - 2 * ∫ ω, u k ω ∂μ := fun k ↦ by
      rw [show (fun ω ↦ x (k + 1) ω ^ 2) =
          fun ω ↦ (((z k ω ^ 2 - l k ω ^ 2) - u k ω ^ 2) - 2 * u k ω) from
        funext fun ω ↦ by rw [hx_succ_eq]; exact (clamp01_reflection (z k ω)).2.2.2,
        integral_sub (f := fun ω ↦ z k ω ^ 2 - l k ω ^ 2 - u k ω ^ 2)
          (g := fun ω ↦ 2 * u k ω)
          (((hz_sq_int k).sub (hl_sq_int k)).sub (hu_sq_int k)) ((hu_int k).const_mul 2),
        integral_sub (f := fun ω ↦ z k ω ^ 2 - l k ω ^ 2) (g := fun ω ↦ u k ω ^ 2)
          ((hz_sq_int k).sub (hl_sq_int k)) (hu_sq_int k),
        integral_sub (hz_sq_int k) (hl_sq_int k), integral_const_mul, hex_z_sq k]
    have hsum := Finset.sum_congr rfl fun k (_ : k ∈ Finset.range (N + 1)) ↦ hstep k
    simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_const, Finset.card_range,
      nsmul_eq_mul, Nat.cast_add, Nat.cast_one, ← Finset.mul_sum] at hsum
    have htele := Finset.sum_range_sub (fun k ↦ ∫ ω, x k ω ^ 2 ∂μ) (N + 1)
    rw [Finset.sum_sub_distrib] at htele
    have h0sq : ∫ ω, x 0 ω ^ 2 ∂μ = 1 := by
      simp only [show ∀ ω, x 0 ω = 1 from fun _ ↦ rfl, one_pow, integral_const, probReal_univ,
        smul_eq_mul, one_mul]
    have hl_sq_le : ∑ k ∈ Finset.range (N + 1), ∫ ω, l k ω ^ 2 ∂μ ≤
        (a + b) * ∑ k ∈ Finset.range (N + 1), ∫ ω, l k ω ∂μ := by
      rw [Finset.mul_sum]; refine Finset.sum_le_sum fun k _ ↦ ?_; rw [← integral_const_mul]
      exact integral_mono (hl_sq_int k) ((hl_int k).const_mul _)
        fun ω ↦ by nlinarith [(hl_bd k ω).1, (hl_bd k ω).2]
    have hu_sq_le : ∑ k ∈ Finset.range (N + 1), ∫ ω, u k ω ^ 2 ∂μ ≤
        b * ∑ k ∈ Finset.range (N + 1), ∫ ω, u k ω ∂μ := by
      rw [Finset.mul_sum]; refine Finset.sum_le_sum fun k _ ↦ ?_; rw [← integral_const_mul]
      exact integral_mono (hu_sq_int k) ((hu_int k).const_mul _)
        fun ω ↦ by nlinarith [(hu_bd k ω).1, (hu_bd k ω).2]
    have h2ab : 2 * a * ∑ k ∈ Finset.range (N + 1), ∫ ω, x k ω ∂μ =
        1 - ∫ ω, x (N + 1) ω ^ 2 ∂μ + ((N : ℝ) + 1) * (a ^ 2 + b ^ 2) -
        ∑ k ∈ Finset.range (N + 1), ∫ ω, l k ω ^ 2 ∂μ -
        ∑ k ∈ Finset.range (N + 1), ∫ ω, u k ω ^ 2 ∂μ -
        2 * ∑ k ∈ Finset.range (N + 1), ∫ ω, u k ω ∂μ := by linarith
    have hcomb := mul_le_mul_of_nonneg_left hsum_l (by positivity : 0 ≤ a + b)
    have hNval : ((N : ℝ) + 1) = 4000000 := by norm_num [N]
    rw [hNval] at hsum_u hcomb h2ab
    dsimp only [a, b] at hsum_u hcomb h2ab hl_sq_le hu_sq_le
    norm_num at hsum_u hcomb hx_N1_sq hV_N1; linarith
  have hsum_xHat_lb : (1012 / 1000 : ℝ) - 2 * a ≤
      2 * a * ∑ k ∈ Finset.range (N + 1), ∫ ω, xHat k ω ∂μ := by
    have htele := Finset.sum_range_sub (fun k ↦ ∫ ω, x k ω ∂μ) (N + 1)
    rw [Finset.sum_sub_distrib] at htele
    have h0 : ∫ ω, x 0 ω ∂μ = 1 := by
      simp only [show ∀ ω, x 0 ω = 1 from fun _ ↦ rfl, integral_const, probReal_univ,
        smul_eq_mul, one_mul]
    have hxN1_nn : 0 ≤ ∫ ω, x (N + 1) ω ∂μ := integral_nonneg fun ω ↦ (hx_mem (N + 1) ω).1
    have heq : ∑ k ∈ Finset.range (N + 1), ∫ ω, xHat k ω ∂μ =
        ∑ k ∈ Finset.range (N + 1), ∫ ω, x k ω ∂μ + (∫ ω, x (N + 1) ω ∂μ - 1) := by
      simp_rw [hex_hat]; linarith
    rw [heq]; nlinarith [show (0 : ℝ) ≤ a from by positivity]
  have hgap_eq : ∀ ω, restrictedGap X X F (ergodicAvg (fun k ↦ xHat k ω) N) =
      c * ((N + 1 : ℝ)⁻¹ * ∑ k ∈ Finset.range (N + 1), xHat k ω) := fun ω ↦ by
    have h0 : (0 : ℝ) ∈ X ∩ X :=
      ⟨Set.left_mem_Icc.mpr zero_le_one, Set.left_mem_Icc.mpr zero_le_one⟩
    have hbdd :
        BddAbove ((fun v ↦ inner ℝ (F v) (ergodicAvg (fun k ↦ xHat k ω) N - v)) '' (X ∩ X)) :=
      ⟨c * ergodicAvg (fun k ↦ xHat k ω) N, by
        rintro _ ⟨v, hv, rfl⟩; simp only [F, RCLike.inner_apply, conj_trivial]
        nlinarith [hv.1.1, show (0 : ℝ) ≤ c from by positivity]⟩
    refine le_antisymm ?_ ?_
    · rw [restrictedGap_def]; refine csSup_le ⟨_, ⟨0, h0, rfl⟩⟩ ?_
      rintro _ ⟨v, hv, rfl⟩
      simp only [F, RCLike.inner_apply, conj_trivial, ergodicAvg_def, smul_eq_mul]
      nlinarith [hv.1.1, show (0 : ℝ) ≤ c from by positivity]
    · have h1 := inner_le_restrictedGap h0 hbdd
      simp only [F, RCLike.inner_apply, conj_trivial, sub_zero] at h1
      rw [ergodicAvg_def, smul_eq_mul, mul_comm] at h1; exact h1
  have hint_gap : ∫ ω, restrictedGap X X F (ergodicAvg (fun k ↦ xHat k ω) N) ∂μ =
      (Real.sqrt 3 / (2 * ((N : ℝ) + 1))) *
        (2 * a * ∑ k ∈ Finset.range (N + 1), ∫ ω, xHat k ω ∂μ) := by
    simp_rw [hgap_eq, integral_const_mul, integral_finsetSum _ fun k _ ↦ hxHat_int k]
    have hc_eq : c = Real.sqrt 3 * a := by dsimp [c, a]; ring
    rw [hc_eq]; ring
  have hrhs_eq : max (7 * L * D ^ 2 / (8 * ((N : ℝ) + 1)))
      (7 * D * Real.sqrt ((M ^ 2 + 2 * σ ^ 2) / (6 * ((N : ℝ) + 1)))) =
      7 / (8 * ((N : ℝ) + 1)) := by
    have hrt : Real.sqrt ((M ^ 2 + 2 * σ ^ 2) / (6 * ((N : ℝ) + 1))) = 1 / (8 * ((N : ℝ) + 1)) := by
      have heq : (M ^ 2 + 2 * σ ^ 2) / (6 * ((N : ℝ) + 1)) = (1 / (8 * ((N : ℝ) + 1))) ^ 2 := by
        simp only [N, M, σ, div_pow, hsq3]; norm_num
      rw [heq, Real.sqrt_sq (by positivity)]
    rw [hD, hrt]; dsimp only [L]; norm_num [N]
  have hsqrt3_lb : (1732 / 1000 : ℝ) < Real.sqrt 3 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
  have hNval : ((N : ℝ) + 1) = 4000000 := by norm_num [N]
  rw [hint_gap, hrhs_eq]; dsimp only [a] at hsum_xHat_lb ⊢; nlinarith [hNval, Real.sqrt_nonneg 3]

/-- Shared `(R0, L, M)` compact-domain `I-SEG` rate for any constant step size
`0 < γ_c ≤ 1 / (√3 * L)` and any `R0 ≥ 0` bounding `‖u - x0‖` on `X`. -/
theorem iseg_gap_compact_shared_bound
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    {Ω ι : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
    [Countable ι] [MeasurableSpace ι] [MeasurableSingletonClass ι]
    {ℱ ℱHat : Filtration ℕ mΩ} (hle1 : ∀ k, ℱ k ≤ ℱHat k) (hle2 : ∀ k, ℱHat k ≤ ℱ (k + 1))
    {X : Set E} (hcomp : IsCompact X) (hconv : Convex ℝ X) (hne : X.Nonempty)
    {F : E → E} {F_samp : ι → E → E} {L M σ R0 γ_c : ℝ}
    (hmono : GameTheory.IsMonotoneOperatorOn X F)
    (hLM : ∀ x ∈ X, ∀ y ∈ X, ‖F x - F y‖ ≤ L * ‖x - y‖ + M)
    (hL : 0 < L) (hM : 0 ≤ M) (hR0 : 0 ≤ R0) (hF_meas : ∀ i, Measurable (F_samp i))
    {x0 : E} (hx0 : x0 ∈ X) (hX_rad : ∀ u ∈ X, ‖u - x0‖ ≤ R0)
    (hγ_pos : 0 < γ_c) (hγ_le : γ_c ≤ 1 / (Real.sqrt 3 * L)) (N : ℕ)
    {iSeq iHatSeq : ℕ → Ω → ι} (hi : Adapted ℱHat iSeq)
    (hiHat : ∀ k, Measurable[ℱ (k + 1)] (iHatSeq k))
    (hunb : IsUnbiasedOracle μ ℱ F F_samp (segIter X hne hcomp.isClosed.isComplete hconv F_samp
      (fun _ ↦ γ_c) (fun _ ↦ γ_c) iSeq iHatSeq (fun _ ↦ x0)) iSeq)
    (hunbHat : IsUnbiasedOracle μ ℱHat F F_samp (segExtrap X hne hcomp.isClosed.isComplete hconv
      F_samp (fun _ ↦ γ_c) (fun _ ↦ γ_c) iSeq iHatSeq (fun _ ↦ x0)) iHatSeq)
    (hvar : HasBoundedVariance μ ℱ F F_samp (segIter X hne hcomp.isClosed.isComplete hconv F_samp
      (fun _ ↦ γ_c) (fun _ ↦ γ_c) iSeq iHatSeq (fun _ ↦ x0)) iSeq σ)
    (hvarHat : HasBoundedVariance μ ℱHat F F_samp (segExtrap X hne hcomp.isClosed.isComplete hconv
      F_samp (fun _ ↦ γ_c) (fun _ ↦ γ_c) iSeq iHatSeq (fun _ ↦ x0)) iHatSeq σ) :
    let xHat := segExtrap X hne hcomp.isClosed.isComplete hconv F_samp
      (fun _ ↦ γ_c) (fun _ ↦ γ_c) iSeq iHatSeq (fun _ ↦ x0)
    ∫ ω, restrictedGap X X F (ergodicAvg (fun k ↦ xHat k ω) N) ∂μ ≤
      R0 ^ 2 / (2 * γ_c * ((N : ℝ) + 1)) + (3 / 2) * γ_c * (M ^ 2 + 2 * σ ^ 2) +
        R0 * σ / Real.sqrt ((N : ℝ) + 1) := by
  intro xHat
  have hS_pos : 0 < ∑ _k ∈ Finset.range (N + 1), γ_c := by
    simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; positivity
  have hmain := iseg_weighted_restrictedGap_le hle1 hle2 hne hcomp.isClosed hconv hmono hLM
    hL hM hR0 hF_meas hx0 (Z := X) (by simpa using hne) (fun u hu ↦ hX_rad u hu.1)
    (fun _ ↦ hγ_pos.le) (fun _ ↦ hγ_le) N hS_pos hi hiHat hunb hunbHat hvar hvarHat
  dsimp only at hmain
  have havg_eq : ∀ ω, weightedAvg (fun _ ↦ γ_c) (fun k ↦ xHat k ω) N =
      ergodicAvg (fun k ↦ xHat k ω) N := fun ω ↦ by
    rw [weightedAvg_def, ergodicAvg_def]
    simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_add, Nat.cast_one,
      ← Finset.smul_sum, smul_smul]
    congr 1; field_simp [hγ_pos.ne']
  dsimp only [xHat] at havg_eq; simp_rw [havg_eq] at hmain
  have hS_eq : ∑ _k ∈ Finset.range (N + 1), γ_c = ((N : ℝ) + 1) * γ_c := by
    simp [Finset.sum_const, nsmul_eq_mul, Nat.cast_add, Nat.cast_one]
  have hS2_eq : ∑ _k ∈ Finset.range (N + 1), γ_c ^ 2 = ((N : ℝ) + 1) * γ_c ^ 2 := by
    simp [Finset.sum_const, nsmul_eq_mul, Nat.cast_add, Nat.cast_one]
  rw [hS_eq, hS2_eq] at hmain
  have hn1 : (0 : ℝ) < (N : ℝ) + 1 := by positivity
  have hrt_eq : Real.sqrt (((N : ℝ) + 1) * γ_c ^ 2) / (((N : ℝ) + 1) * γ_c) =
      1 / Real.sqrt ((N : ℝ) + 1) := by
    rw [Real.sqrt_mul hn1.le, Real.sqrt_sq hγ_pos.le]
    field_simp [(Real.sqrt_pos.mpr hn1).ne', hγ_pos.ne']; rw [Real.sq_sqrt hn1.le]
  calc _ ≤ R0 ^ 2 / (2 * (((N : ℝ) + 1) * γ_c)) +
          (3 / 2) * (M ^ 2 + 2 * σ ^ 2) * (((N : ℝ) + 1) * γ_c ^ 2) / (((N : ℝ) + 1) * γ_c) +
          R0 * σ * Real.sqrt (((N : ℝ) + 1) * γ_c ^ 2) / (((N : ℝ) + 1) * γ_c) := hmain
    _ = _ := by rw [mul_div_assoc (R0 * σ), hrt_eq]; field_simp [hn1.ne', hγ_pos.ne']

private lemma compact_iseg_case_bounds {D L M σ : ℝ} (N : ℕ)
    (hD : 0 < D) (hL : 0 < L) (hS_pos : 0 < M ^ 2 + 2 * σ ^ 2) :
    let S := M ^ 2 + 2 * σ ^ 2; let n1 := (N : ℝ) + 1
    let γ_c := min (1 / (Real.sqrt 3 * L)) (D * Real.sqrt (1 / (7 * n1 * S)))
    0 < γ_c ∧ (∀ {c1 c2 : ℝ}, ((c1 = 1 / 2 ∧ c2 = 7 / 8) ∨ (c1 = 1 ∧ c2 = 7 / 4)) →
      (c1 * D) ^ 2 / (2 * γ_c * n1) + (3 / 2) * γ_c * S + (c1 * D) * σ / Real.sqrt n1 ≤
        max (c2 * L * D ^ 2 / n1) (7 * D * Real.sqrt (S / (6 * n1)))) := by
  intro S n1 γ_c
  have hn1 : 0 < n1 := by positivity
  have hγ1_pos : 0 < 1 / (Real.sqrt 3 * L) := by positivity
  have hγ2_pos : 0 < D * Real.sqrt (1 / (7 * n1 * S)) := by positivity
  refine ⟨lt_min hγ1_pos hγ2_pos, fun {c1 c2} hc ↦ ?_⟩
  have hσ_bd : σ ≤ Real.sqrt (S / 2) :=
    Real.le_sqrt_of_sq_le (by dsimp only [S]; nlinarith [sq_nonneg M])
  have hsqrt3_u : Real.sqrt 3 < 174 / 100 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have hsqrt3_14 : Real.sqrt (3 / 14) < 1 / 2 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have hsqrt7_l : (26 / 10 : ℝ) < Real.sqrt 7 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
  have hsqrt7_u : Real.sqrt 7 < 27 / 10 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have hsqrt2_l : (14 / 10 : ℝ) < Real.sqrt 2 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
  have hsqrt6_u : Real.sqrt 6 < 25 / 10 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have hc1_nn : 0 ≤ c1 := by rcases hc with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> norm_num
  rcases le_total (1 / (Real.sqrt 3 * L)) (D * Real.sqrt (1 / (7 * n1 * S))) with hle | hle
  · have hγ_eq : γ_c = 1 / (Real.sqrt 3 * L) := min_eq_left hle
    have hp := pow_le_pow_left₀ hγ1_pos.le hle 2
    rw [div_pow, one_pow, mul_pow, Real.sq_sqrt (by norm_num), mul_pow,
      Real.sq_sqrt (by positivity), ← mul_div_assoc, mul_one] at hp
    have hS_le : S ≤ 3 * L ^ 2 * D ^ 2 / (7 * n1) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)] at hp
      rw [le_div_iff₀ (by positivity)]; linarith
    have hS2_le : S / 2 ≤ 3 * L ^ 2 * D ^ 2 / (14 * n1) := by
      calc S / 2 ≤ (3 * L ^ 2 * D ^ 2 / (7 * n1)) / 2 :=
            div_le_div_of_nonneg_right hS_le zero_le_two
        _ = _ := by field_simp [hn1.ne']; ring
    have hrtS_le : Real.sqrt (S / 2) ≤ Real.sqrt (3 / 14) * L * D / Real.sqrt n1 := by
      calc Real.sqrt (S / 2) ≤ Real.sqrt (3 * L ^ 2 * D ^ 2 / (14 * n1)) :=
            Real.sqrt_le_sqrt hS2_le
        _ = Real.sqrt ((3 / 14) * ((L * D) ^ 2 / n1)) := by
            congr 1; field_simp [hn1.ne']
        _ = Real.sqrt (3 / 14) * L * D / Real.sqrt n1 := by
            rw [Real.sqrt_mul (by norm_num), Real.sqrt_div (sq_nonneg _),
              Real.sqrt_sq (by positivity)]
            ring
    have ht1 : (c1 * D) ^ 2 / (2 * γ_c * n1) = (c1 ^ 2 * Real.sqrt 3 / 2) * (L * D ^ 2 / n1) := by
      rw [hγ_eq]; field_simp [hn1.ne', hL.ne']
    have ht2 : (3 / 2) * γ_c * S ≤ (3 * Real.sqrt 3 / 14) * (L * D ^ 2 / n1) := by
      rw [hγ_eq]
      calc _ ≤ (3 / 2) * (1 / (Real.sqrt 3 * L)) * (3 * L ^ 2 * D ^ 2 / (7 * n1)) :=
            mul_le_mul_of_nonneg_left hS_le (by positivity)
        _ = _ := by
            field_simp [hn1.ne', hL.ne', Real.sqrt_ne_zero'.mpr (by norm_num : (0 : ℝ) < 3)]
            rw [Real.sq_sqrt (by norm_num)]; ring
    have ht3 : (c1 * D) * σ / Real.sqrt n1 ≤ (c1 * Real.sqrt (3 / 14)) * (L * D ^ 2 / n1) := by
      calc _ ≤ (c1 * D) * Real.sqrt (S / 2) / Real.sqrt n1 := by gcongr
        _ ≤ (c1 * D) * (Real.sqrt (3 / 14) * L * D / Real.sqrt n1) / Real.sqrt n1 := by gcongr
        _ = _ := by field_simp [hn1.ne', (Real.sqrt_pos.mpr hn1).ne']; rw [Real.sq_sqrt hn1.le]
    have hcoeff :
        c1 ^ 2 * Real.sqrt 3 / 2 + 3 * Real.sqrt 3 / 14 + c1 * Real.sqrt (3 / 14) ≤ c2 := by
      rcases hc with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> nlinarith
    have hbase : 0 ≤ L * D ^ 2 / n1 := by positivity
    calc _ ≤ (c1 ^ 2 * Real.sqrt 3 / 2 + 3 * Real.sqrt 3 / 14 + c1 * Real.sqrt (3 / 14)) *
            (L * D ^ 2 / n1) := by linarith
      _ ≤ c2 * (L * D ^ 2 / n1) := mul_le_mul_of_nonneg_right hcoeff hbase
      _ ≤ max (c2 * L * D ^ 2 / n1) (7 * D * Real.sqrt (S / (6 * n1))) := by
          rw [show c2 * (L * D ^ 2 / n1) = c2 * L * D ^ 2 / n1 by ring]; exact le_max_left _ _
  · have hγ_eq : γ_c = D * Real.sqrt (1 / (7 * n1 * S)) := min_eq_right hle
    have hbase : 0 ≤ D * Real.sqrt (S / n1) := by positivity
    have hsq_rt : Real.sqrt (1 / (7 * n1 * S)) * S = Real.sqrt (S / n1) / Real.sqrt 7 := by
      rw [Real.sqrt_div zero_le_one, Real.sqrt_one, Real.sqrt_mul (by positivity),
        Real.sqrt_mul (by norm_num), Real.sqrt_div hS_pos.le]
      field_simp [(Real.sqrt_pos.mpr hS_pos).ne', (Real.sqrt_pos.mpr hn1).ne',
        Real.sqrt_ne_zero'.mpr (by norm_num : (0 : ℝ) < 7)]
      dsimp only [S]; rw [div_eq_iff (Real.sqrt_pos.mpr hS_pos).ne', Real.mul_self_sqrt hS_pos.le]
    have hrt_inv : 1 / (Real.sqrt (1 / (7 * n1 * S)) * n1) = Real.sqrt 7 * Real.sqrt (S / n1) := by
      rw [Real.sqrt_div zero_le_one, Real.sqrt_one, Real.sqrt_mul (by positivity),
        Real.sqrt_mul (by norm_num), Real.sqrt_div hS_pos.le]
      field_simp [(Real.sqrt_pos.mpr hS_pos).ne', (Real.sqrt_pos.mpr hn1).ne',
        Real.sqrt_ne_zero'.mpr (by norm_num : (0 : ℝ) < 7)]
      rw [Real.sq_sqrt hn1.le]
    have ht1 :
        (c1 * D) ^ 2 / (2 * γ_c * n1) = (c1 ^ 2 * Real.sqrt 7 / 2) * (D * Real.sqrt (S / n1)) := by
      rw [hγ_eq, show (c1 * D) ^ 2 / (2 * (D * Real.sqrt (1 / (7 * n1 * S))) * n1) =
        (c1 ^ 2 / 2 * D) * (1 / (Real.sqrt (1 / (7 * n1 * S)) * n1)) by
          field_simp [hD.ne', hn1.ne'], hrt_inv]; ring
    have ht2 : (3 / 2) * γ_c * S = (3 / (2 * Real.sqrt 7)) * (D * Real.sqrt (S / n1)) := by
      rw [hγ_eq, show (3 / 2) * (D * Real.sqrt (1 / (7 * n1 * S))) * S =
        (3 / 2 * D) * (Real.sqrt (1 / (7 * n1 * S)) * S) by ring, hsq_rt]; ring
    have ht3 : (c1 * D) * σ / Real.sqrt n1 ≤ (c1 / Real.sqrt 2) * (D * Real.sqrt (S / n1)) := by
      have heq : Real.sqrt (S / 2) / Real.sqrt n1 = Real.sqrt (S / n1) / Real.sqrt 2 := by
        rw [Real.sqrt_div hS_pos.le, Real.sqrt_div hS_pos.le]; ring
      calc _ ≤ (c1 * D) * Real.sqrt (S / 2) / Real.sqrt n1 := by gcongr
        _ = (c1 / Real.sqrt 2) * (D * Real.sqrt (S / n1)) := by rw [mul_div_assoc, heq]; ring
    have hrhs_eq :
        7 * D * Real.sqrt (S / (6 * n1)) = (7 / Real.sqrt 6) * (D * Real.sqrt (S / n1)) := by
      rw [Real.sqrt_div hS_pos.le, Real.sqrt_mul (by norm_num), Real.sqrt_div hS_pos.le]; ring
    have hcoeff :
        c1 ^ 2 * Real.sqrt 7 / 2 + 3 / (2 * Real.sqrt 7) + c1 / Real.sqrt 2 ≤ 7 / Real.sqrt 6 := by
      have ha : 3 / (2 * Real.sqrt 7) ≤ 3 / (2 * (26 / 10)) := by gcongr
      have hb : 1 / Real.sqrt 2 ≤ 1 / (14 / 10) := by gcongr
      have hd : 7 / (25 / 10) ≤ 7 / Real.sqrt 6 := by gcongr
      rcases hc with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · have hb' : (1 / 2 : ℝ) / Real.sqrt 2 ≤ (1 / 2) / (14 / 10) := by gcongr
        linarith
      · nlinarith
    calc _ ≤ (c1 ^ 2 * Real.sqrt 7 / 2 + 3 / (2 * Real.sqrt 7) + c1 / Real.sqrt 2) *
            (D * Real.sqrt (S / n1)) := by linarith
      _ ≤ (7 / Real.sqrt 6) * (D * Real.sqrt (S / n1)) := mul_le_mul_of_nonneg_right hcoeff hbase
      _ = 7 * D * Real.sqrt (S / (6 * n1)) := hrhs_eq.symm
      _ ≤ max (c2 * L * D ^ 2 / n1) (7 * D * Real.sqrt (S / (6 * n1))) := le_max_right _ _

private theorem iseg_gap_compact_radius_core
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    {Ω ι : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
    [Countable ι] [MeasurableSpace ι] [MeasurableSingletonClass ι]
    {ℱ ℱHat : Filtration ℕ mΩ} (hle1 : ∀ k, ℱ k ≤ ℱHat k) (hle2 : ∀ k, ℱHat k ≤ ℱ (k + 1))
    {X : Set E} (hcomp : IsCompact X) (hconv : Convex ℝ X) (hne : X.Nonempty)
    {F : E → E} {F_samp : ι → E → E} {L M σ γ_c c1 c2 : ℝ}
    (hc : (c1 = 1 / 2 ∧ c2 = 7 / 8) ∨ (c1 = 1 ∧ c2 = 7 / 4))
    (hmono : GameTheory.IsMonotoneOperatorOn X F)
    (hLM : ∀ x ∈ X, ∀ y ∈ X, ‖F x - F y‖ ≤ L * ‖x - y‖ + M)
    (hL : 0 < L) (hM : 0 ≤ M) (hS_pos : 0 < M ^ 2 + 2 * σ ^ 2)
    (hF_meas : ∀ i, Measurable (F_samp i)) {x0 : E} (hx0 : x0 ∈ X)
    (hX_rad : ∀ u ∈ X, ‖u - x0‖ ≤ c1 * Metric.diam X) (N : ℕ)
    (hγ_eq : γ_c = min (1 / (Real.sqrt 3 * L))
      (Metric.diam X * Real.sqrt (1 / (7 * ((N : ℝ) + 1) * (M ^ 2 + 2 * σ ^ 2)))))
    {iSeq iHatSeq : ℕ → Ω → ι} (hi : Adapted ℱHat iSeq)
    (hiHat : ∀ k, Measurable[ℱ (k + 1)] (iHatSeq k))
    (hunb : IsUnbiasedOracle μ ℱ F F_samp (segIter X hne hcomp.isClosed.isComplete hconv F_samp
      (fun _ ↦ γ_c) (fun _ ↦ γ_c) iSeq iHatSeq (fun _ ↦ x0)) iSeq)
    (hunbHat : IsUnbiasedOracle μ ℱHat F F_samp (segExtrap X hne hcomp.isClosed.isComplete hconv
      F_samp (fun _ ↦ γ_c) (fun _ ↦ γ_c) iSeq iHatSeq (fun _ ↦ x0)) iHatSeq)
    (hvar : HasBoundedVariance μ ℱ F F_samp (segIter X hne hcomp.isClosed.isComplete hconv F_samp
      (fun _ ↦ γ_c) (fun _ ↦ γ_c) iSeq iHatSeq (fun _ ↦ x0)) iSeq σ)
    (hvarHat : HasBoundedVariance μ ℱHat F F_samp (segExtrap X hne hcomp.isClosed.isComplete hconv
      F_samp (fun _ ↦ γ_c) (fun _ ↦ γ_c) iSeq iHatSeq (fun _ ↦ x0)) iHatSeq σ) :
    let D := Metric.diam X
    let xHat := segExtrap X hne hcomp.isClosed.isComplete hconv F_samp
      (fun _ ↦ γ_c) (fun _ ↦ γ_c) iSeq iHatSeq (fun _ ↦ x0)
    ∫ ω, restrictedGap X X F (ergodicAvg (fun k ↦ xHat k ω) N) ∂μ ≤
      max (c2 * L * D ^ 2 / ((N : ℝ) + 1))
        (7 * D * Real.sqrt ((M ^ 2 + 2 * σ ^ 2) / (6 * ((N : ℝ) + 1)))) := by
  intro D xHat
  rcases (Metric.diam_nonneg (s := X)).eq_or_lt' with hD0 | hD_pos
  · have huniq : ∀ u ∈ X, u = x0 := fun u hu ↦ by
      have hd := Metric.dist_le_diam_of_mem hcomp.isBounded hu hx0
      rw [hD0, dist_le_zero] at hd; exact hd
    have hgap0 : ∀ ω, restrictedGap X X F (ergodicAvg (fun k ↦ xHat k ω) N) = 0 := fun ω ↦ by
      have havg_eq : ergodicAvg (fun k ↦ xHat k ω) N = x0 := huniq _ (ergodicAvg_mem_convex hconv
        (N := N) fun k _ ↦ segExtrap_mem hne hcomp.isClosed.isComplete hconv F_samp (fun _ ↦ γ_c)
          (fun _ ↦ γ_c) iSeq iHatSeq (fun _ ↦ x0) k ω)
      have himg : ((fun u ↦ inner ℝ (F u) (ergodicAvg (fun k ↦ xHat k ω) N - u)) '' (X ∩ X)) =
          {0} := by
        ext r; constructor
        · rintro ⟨u, hu, rfl⟩; simp [havg_eq, huniq u hu.1]
        · intro hr
          rw [Set.mem_singleton_iff.mp hr]
          exact ⟨x0, ⟨hx0, hx0⟩, by simp [havg_eq]⟩
      rw [restrictedGap_def, himg, csSup_singleton]
    simp_rw [hgap0, integral_zero]; dsimp only [D]; rw [hD0]
    simp only [zero_pow (by norm_num : 2 ≠ 0), mul_zero, zero_mul, zero_div, max_self, le_rfl]
  · obtain ⟨hγ_pos, hbd⟩ := compact_iseg_case_bounds N hD_pos hL hS_pos
    rw [← hγ_eq] at hγ_pos hbd
    have hc1_nn : 0 ≤ c1 := by rcases hc with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> norm_num
    have hshared := iseg_gap_compact_shared_bound hle1 hle2 hcomp hconv hne hmono hLM hL hM
      (by positivity : 0 ≤ c1 * D) hF_meas hx0 hX_rad hγ_pos
      (by rw [hγ_eq]; exact min_le_left _ _) N hi hiHat hunb hunbHat hvar hvarHat
    exact hshared.trans (hbd hc)

/-- Repaired compact-domain `I-SEG` rate achieving the `7 / 8` coefficient when
`0 < M ^ 2 + 2 * σ ^ 2` and every `u ∈ X` satisfies `‖u - x0‖ ≤ D / 2` (for instance, on a
Euclidean closed ball centered at `x0`). -/
theorem iseg_gap_compact_centered
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    {Ω ι : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
    [Countable ι] [MeasurableSpace ι] [MeasurableSingletonClass ι]
    {ℱ ℱHat : Filtration ℕ mΩ} (hle1 : ∀ k, ℱ k ≤ ℱHat k) (hle2 : ∀ k, ℱHat k ≤ ℱ (k + 1))
    {X : Set E} (hcomp : IsCompact X) (hconv : Convex ℝ X) (hne : X.Nonempty)
    {F : E → E} {F_samp : ι → E → E} {L M σ γ_c : ℝ}
    (hmono : GameTheory.IsMonotoneOperatorOn X F)
    (hLM : ∀ x ∈ X, ∀ y ∈ X, ‖F x - F y‖ ≤ L * ‖x - y‖ + M)
    (hL : 0 < L) (hM : 0 ≤ M) (hS_pos : 0 < M ^ 2 + 2 * σ ^ 2)
    (hF_meas : ∀ i, Measurable (F_samp i)) {x0 : E} (hx0 : x0 ∈ X)
    (hX_rad : ∀ u ∈ X, ‖u - x0‖ ≤ Metric.diam X / 2) (N : ℕ)
    (hγ_eq : γ_c = min (1 / (Real.sqrt 3 * L))
      (Metric.diam X * Real.sqrt (1 / (7 * ((N : ℝ) + 1) * (M ^ 2 + 2 * σ ^ 2)))))
    {iSeq iHatSeq : ℕ → Ω → ι} (hi : Adapted ℱHat iSeq)
    (hiHat : ∀ k, Measurable[ℱ (k + 1)] (iHatSeq k))
    (hunb : IsUnbiasedOracle μ ℱ F F_samp (segIter X hne hcomp.isClosed.isComplete hconv F_samp
      (fun _ ↦ γ_c) (fun _ ↦ γ_c) iSeq iHatSeq (fun _ ↦ x0)) iSeq)
    (hunbHat : IsUnbiasedOracle μ ℱHat F F_samp (segExtrap X hne hcomp.isClosed.isComplete hconv
      F_samp (fun _ ↦ γ_c) (fun _ ↦ γ_c) iSeq iHatSeq (fun _ ↦ x0)) iHatSeq)
    (hvar : HasBoundedVariance μ ℱ F F_samp (segIter X hne hcomp.isClosed.isComplete hconv F_samp
      (fun _ ↦ γ_c) (fun _ ↦ γ_c) iSeq iHatSeq (fun _ ↦ x0)) iSeq σ)
    (hvarHat : HasBoundedVariance μ ℱHat F F_samp (segExtrap X hne hcomp.isClosed.isComplete hconv
      F_samp (fun _ ↦ γ_c) (fun _ ↦ γ_c) iSeq iHatSeq (fun _ ↦ x0)) iHatSeq σ) :
    let D := Metric.diam X
    let xHat := segExtrap X hne hcomp.isClosed.isComplete hconv F_samp
      (fun _ ↦ γ_c) (fun _ ↦ γ_c) iSeq iHatSeq (fun _ ↦ x0)
    ∫ ω, restrictedGap X X F (ergodicAvg (fun k ↦ xHat k ω) N) ∂μ ≤
      max (7 * L * D ^ 2 / (8 * ((N : ℝ) + 1)))
        (7 * D * Real.sqrt ((M ^ 2 + 2 * σ ^ 2) / (6 * ((N : ℝ) + 1)))) := by
  have h := iseg_gap_compact_radius_core hle1 hle2 hcomp hconv hne (Or.inl ⟨rfl, rfl⟩)
    hmono hLM hL hM hS_pos hF_meas hx0 (fun u hu ↦ by linarith [hX_rad u hu])
    N hγ_eq hi hiHat hunb hunbHat hvar hvarHat
  simpa only [show (7 / 8 : ℝ) * L * Metric.diam X ^ 2 / ((N : ℝ) + 1) =
    7 * L * Metric.diam X ^ 2 / (8 * ((N : ℝ) + 1)) by field_simp] using h

/-- Repaired compact-domain `I-SEG` rate for arbitrary initial point `x0 ∈ X` and
`0 < M ^ 2 + 2 * σ ^ 2`, replacing the `7 / 8` coefficient by `7 / 4`. -/
theorem iseg_gap_compact_general
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    {Ω ι : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
    [Countable ι] [MeasurableSpace ι] [MeasurableSingletonClass ι]
    {ℱ ℱHat : Filtration ℕ mΩ} (hle1 : ∀ k, ℱ k ≤ ℱHat k) (hle2 : ∀ k, ℱHat k ≤ ℱ (k + 1))
    {X : Set E} (hcomp : IsCompact X) (hconv : Convex ℝ X) (hne : X.Nonempty)
    {F : E → E} {F_samp : ι → E → E} {L M σ γ_c : ℝ}
    (hmono : GameTheory.IsMonotoneOperatorOn X F)
    (hLM : ∀ x ∈ X, ∀ y ∈ X, ‖F x - F y‖ ≤ L * ‖x - y‖ + M)
    (hL : 0 < L) (hM : 0 ≤ M) (hS_pos : 0 < M ^ 2 + 2 * σ ^ 2)
    (hF_meas : ∀ i, Measurable (F_samp i)) {x0 : E} (hx0 : x0 ∈ X) (N : ℕ)
    (hγ_eq : γ_c = min (1 / (Real.sqrt 3 * L))
      (Metric.diam X * Real.sqrt (1 / (7 * ((N : ℝ) + 1) * (M ^ 2 + 2 * σ ^ 2)))))
    {iSeq iHatSeq : ℕ → Ω → ι} (hi : Adapted ℱHat iSeq)
    (hiHat : ∀ k, Measurable[ℱ (k + 1)] (iHatSeq k))
    (hunb : IsUnbiasedOracle μ ℱ F F_samp (segIter X hne hcomp.isClosed.isComplete hconv F_samp
      (fun _ ↦ γ_c) (fun _ ↦ γ_c) iSeq iHatSeq (fun _ ↦ x0)) iSeq)
    (hunbHat : IsUnbiasedOracle μ ℱHat F F_samp (segExtrap X hne hcomp.isClosed.isComplete hconv
      F_samp (fun _ ↦ γ_c) (fun _ ↦ γ_c) iSeq iHatSeq (fun _ ↦ x0)) iHatSeq)
    (hvar : HasBoundedVariance μ ℱ F F_samp (segIter X hne hcomp.isClosed.isComplete hconv F_samp
      (fun _ ↦ γ_c) (fun _ ↦ γ_c) iSeq iHatSeq (fun _ ↦ x0)) iSeq σ)
    (hvarHat : HasBoundedVariance μ ℱHat F F_samp (segExtrap X hne hcomp.isClosed.isComplete hconv
      F_samp (fun _ ↦ γ_c) (fun _ ↦ γ_c) iSeq iHatSeq (fun _ ↦ x0)) iHatSeq σ) :
    let D := Metric.diam X
    let xHat := segExtrap X hne hcomp.isClosed.isComplete hconv F_samp
      (fun _ ↦ γ_c) (fun _ ↦ γ_c) iSeq iHatSeq (fun _ ↦ x0)
    ∫ ω, restrictedGap X X F (ergodicAvg (fun k ↦ xHat k ω) N) ∂μ ≤
      max (7 * L * D ^ 2 / (4 * ((N : ℝ) + 1)))
        (7 * D * Real.sqrt ((M ^ 2 + 2 * σ ^ 2) / (6 * ((N : ℝ) + 1)))) := by
  have h := iseg_gap_compact_radius_core hle1 hle2 hcomp hconv hne (Or.inr ⟨rfl, rfl⟩)
    hmono hLM hL hM hS_pos hF_meas hx0 (fun u hu ↦ by
      rw [one_mul, ← dist_eq_norm]; exact Metric.dist_le_diam_of_mem hcomp.isBounded hu hx0)
    N hγ_eq hi hiHat hunb hunbHat hvar hvarHat
  simpa only [show (7 / 4 : ℝ) * L * Metric.diam X ^ 2 / ((N : ℝ) + 1) =
    7 * L * Metric.diam X ^ 2 / (4 * ((N : ℝ) + 1)) by field_simp] using h

end ISEGCompactGap

end Papers.arxiv_2608_06182
