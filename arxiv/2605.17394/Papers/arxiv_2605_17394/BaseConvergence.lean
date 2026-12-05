module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Taha El Bakkali, El Mahdi Chayti, Qiuyi Zhang,
Imane Rahali, and Omar Saadi, "Stochastic Zeroth-Order Optimization Under Heavy-Tailed Noise",
arXiv:2605.17394 (v1), https://arxiv.org/abs/2605.17394. Original paper copyright (c) 2026 the
author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2605_17394.BaseDeviation
public import Papers.arxiv_2605_17394.MomentumPathHelpers
public import Mathlib.Probability.ProductMeasure

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.Probability.Independence.InfinitePi

/-!
# High-Probability Convergence and Query Complexity of Base RSC-ZO

This module formalizes the controlled clipping-comparison identities, batch filtration and
localization events, deterministic pathwise convergence, high-probability convergence theorem on
arbitrary and canonical product spaces, trivial-regime remark, and explicit query-complexity bound
for Base RSC-ZO (`β = 0`) from El Bakkali, Chayti, Zhang, Rahali, and Saadi (`arXiv:2605.17394v1`),
proved entirely under standard Lean axioms.

## Main declarations

* **Controlled comparison helpers**: `Papers.«arxiv-2605.17394».vectorClip_eq_smul`,
  `norm_vectorClip_eq_min`, `inner_vectorClip_div_norm`, `twoPointSample_sparseQuad`,
  `popObj_sparseQuad`.
* **Base filtration and localization**: `baseFiltration`, `baseFiltration_def`,
  `baseFiltration_zero`, `baseRscZoIter_measurable`, `indep_comap_baseFiltration`, `baseLocPred`,
  `baseLocPred_def`, `baseLocPred.mono`, `measurableSet_baseLocPred`.
* **Pathwise and high-probability convergence**: `base_pathwise_convergence`,
  `base_rsc_zo_convergence`, `baseCanonicalMeasure`, `baseCanonicalMeasure_def`,
  `instIsProbabilityMeasureBaseCanonicalMeasure`, `baseCanonicalMeasure_props`,
  `base_rsc_zo_canonical_convergence`.
* **Trivial regime and query complexity**: `base_trivial_regime`, `base_query_complexity_bound`,
  `base_query_complexity_p_two`.

## Source correspondence

`main.tex` (`arXiv:2605.17394v1`):
* `\label{subsec:controlled-exp-main}` (`main.tex:914-986`): `vectorClip_eq_smul`,
  `norm_vectorClip_eq_min`, `inner_vectorClip_div_norm`, `twoPointSample_sparseQuad`,
  `popObj_sparseQuad`.
* `\label{thm:main}`, `\label{thm:hp-shared-clipped}`, `\label{proofo}`
  (`main.tex:535-575, 1583-1623, 2751-3061`): `baseFiltration`, `baseRscZoIter_measurable`,
  `indep_comap_baseFiltration`, `baseLocPred`, `measurableSet_baseLocPred`,
  `base_pathwise_convergence`, `base_rsc_zo_convergence`, `baseCanonicalMeasure`,
  `base_rsc_zo_canonical_convergence`.
* `\label{rem:trivial}`, `\label{rem:hp-shared-trivial}` (`main.tex:640-657, 1711-1728`):
  `base_trivial_regime`.
* `\label{rem:complexity}`, `\label{rem:hp-shared-complexity}` (`main.tex:577-638, 1625-1709`):
  `base_query_complexity_bound`, `base_query_complexity_p_two`.
-/

public section
noncomputable section

open Filter InnerProductSpace MeasureTheory Metric Set TauCeti.Probability PaperLib
open scoped ENNReal RealInnerProductSpace

namespace Papers.arxiv_2605_17394

private lemma nontrivial_euclideanSpace_fin (d : ℕ) [NeZero d] :
    Nontrivial (EuclideanSpace ℝ (Fin d)) :=
  ⟨⟨EuclideanSpace.single 0 1, 0, fun h ↦ by
    have := congr_arg (fun v : EuclideanSpace ℝ (Fin d) ↦ v.ofLp 0) h; simp at this⟩⟩

/-! ### 1. Controlled Comparison Helpers (`subsec:controlled-exp-main`) -/

section ControlledComparison

/-- Scalar-multiple representation of `vectorClip`:
`vectorClip r v = (if v = 0 then (0 : ℝ) else min 1 (r / ‖v‖)) • v`. -/
theorem vectorClip_eq_smul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (r : ℝ)
    (v : E) [Decidable (v = 0)] :
    vectorClip r v = (if v = 0 then (0 : ℝ) else min 1 (r / ‖v‖)) • v := by
  rw [vectorClip_def]; by_cases hv : v = 0 <;> simp [hv]

/-- When `0 < r` and `v ≠ 0`, the rescaling factor `min 1 (r / ‖v‖)` is strictly positive. -/
theorem vectorClip_scale_pos {E : Type*} [NormedAddCommGroup E] {r : ℝ}
    {v : E} (hr : 0 < r) (hv : v ≠ 0) : 0 < min 1 (r / ‖v‖) :=
  lt_min zero_lt_one (div_pos hr (norm_pos_iff.mpr hv))

/-- When `0 ≤ r`, the norm of `vectorClip r v` equals `min r ‖v‖`. -/
theorem norm_vectorClip_eq_min {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {r : ℝ}
    (hr : 0 ≤ r) (v : E) : ‖vectorClip r v‖ = min r ‖v‖ := by
  classical
  rw [vectorClip_eq_smul]; split_ifs with hv
  · simp [hv, hr]
  · have hpos : 0 < ‖v‖ := norm_pos_iff.mpr hv
    have hnn : 0 ≤ min 1 (r / ‖v‖) := le_min zero_le_one (div_nonneg hr hpos.le)
    rw [norm_smul, Real.norm_of_nonneg hnn, min_mul_of_nonneg _ _ hpos.le, one_mul,
      div_mul_cancel₀ _ hpos.ne', min_comm]

/-- **Cosine alignment invariance of final-vector clipping**: for `r > 0` and `v ≠ 0`,
`vectorClip r v` has the exact same cosine similarity with any `w` as `v`. -/
theorem inner_vectorClip_div_norm {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {r : ℝ} (hr : 0 < r) {v : E} (hv : v ≠ 0) (w : E) :
    ⟪vectorClip r v, w⟫_ℝ / (‖vectorClip r v‖ * ‖w‖) = ⟪v, w⟫_ℝ / (‖v‖ * ‖w‖) := by
  classical
  set c : ℝ := min 1 (r / ‖v‖)
  have hc : 0 < c := vectorClip_scale_pos hr hv
  have hvec : vectorClip r v = c • v := by rw [vectorClip_eq_smul, ite_eq_right_iff.mpr (by
    intro h; exact absurd h hv)]
  rw [hvec, real_inner_smul_left, norm_smul, Real.norm_of_nonneg hc.le, mul_assoc]
  exact mul_div_mul_left _ _ hc.ne'

/-- Exact two-point directional finite difference for the controlled sparse-noise quadratic
`F(x, ζ) = ‖x‖^2 / 2 + ⟪ζ, x⟫_ℝ`: when `μ ≠ 0`, `twoPointSample μ F x u ζ = ⟪x, u⟫ + ⟪ζ, u⟫`. -/
theorem twoPointSample_sparseQuad {d : ℕ} {μ : ℝ} (hμ : μ ≠ 0)
    (x : EuclideanSpace ℝ (Fin d)) (u : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1)
    (ζ : EuclideanSpace ℝ (Fin d)) :
    twoPointSample μ (fun y z ↦ ‖y‖ ^ 2 / 2 + ⟪z, y⟫_ℝ) x u ζ =
      ⟪x, (u : EuclideanSpace ℝ (Fin d))⟫_ℝ + ⟪ζ, (u : EuclideanSpace ℝ (Fin d))⟫_ℝ := by
  let u₀ : EuclideanSpace ℝ (Fin d) := u
  rw [twoPointSample_eq]
  have hplus : ‖x + μ • u₀‖ ^ 2 = ‖x‖ ^ 2 + 2 * μ * ⟪x, u₀⟫_ℝ + μ ^ 2 * ‖u₀‖ ^ 2 := by
    rw [norm_add_sq_real, real_inner_smul_right, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
    ring
  have hminus : ‖x - μ • u₀‖ ^ 2 = ‖x‖ ^ 2 - 2 * μ * ⟪x, u₀⟫_ℝ + μ ^ 2 * ‖u₀‖ ^ 2 := by
    rw [norm_sub_sq_real, real_inner_smul_right, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
    ring
  have hin : ⟪ζ, x + μ • u₀⟫_ℝ - ⟪ζ, x - μ • u₀⟫_ℝ = 2 * μ * ⟪ζ, u₀⟫_ℝ := by
    rw [inner_add_right, inner_sub_right, real_inner_smul_right]; ring
  rw [show (‖x + μ • u₀‖ ^ 2 / 2 + ⟪ζ, x + μ • u₀⟫_ℝ) -
      (‖x - μ • u₀‖ ^ 2 / 2 + ⟪ζ, x - μ • u₀⟫_ℝ) =
      (‖x + μ • u₀‖ ^ 2 - ‖x - μ • u₀‖ ^ 2) / 2 +
        (⟪ζ, x + μ • u₀⟫_ℝ - ⟪ζ, x - μ • u₀⟫_ℝ) by ring,
    hplus, hminus, hin]
  field_simp [hμ]; ring

/-- Population objective of the controlled sparse-noise quadratic `F(x, ζ) = ‖x‖^2 / 2 + ⟪ζ, x⟫_ℝ`
is `‖x‖^2 / 2` whenever `ζ` is integrable and mean-zero. -/
theorem popObj_sparseQuad {d : ℕ} {ℙ : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure ℙ]
    (hζ_int : Integrable (fun ζ : EuclideanSpace ℝ (Fin d) ↦ ζ) ℙ)
    (hζ_mean : ∫ ζ : EuclideanSpace ℝ (Fin d), ζ ∂ℙ = 0) (x : EuclideanSpace ℝ (Fin d)) :
    popObj ℙ (fun y ζ ↦ ‖y‖ ^ 2 / 2 + ⟪ζ, y⟫_ℝ) x = ‖x‖ ^ 2 / 2 := by
  rw [popObj_def]
  have hlin : Integrable (fun ζ : EuclideanSpace ℝ (Fin d) ↦ ⟪ζ, x⟫_ℝ) ℙ :=
    ((innerSL ℝ x).integrable_comp hζ_int).congr
      (ae_of_all _ fun ζ ↦ real_inner_comm ζ x)
  have hswap : (fun ζ : EuclideanSpace ℝ (Fin d) ↦ ⟪ζ, x⟫_ℝ) = fun ζ ↦ ⟪x, ζ⟫_ℝ :=
    funext fun ζ ↦ real_inner_comm x ζ
  rw [integral_add (integrable_const _) hlin, integral_const, probReal_univ, one_smul,
    hswap, integral_inner hζ_int x, hζ_mean, inner_zero_right, add_zero]

end ControlledComparison

/-! ### 2. Base Filtration, Measurability, Independence, and Localization Events -/

section BaseFiltration

/-- Natural filtration `ℱ_t` for Base RSC-ZO generated by mini-batches `batches s` for `s < t`.
At `t = 0`, `ℱ 0 = ⊥` (corresponding to deterministic `x₀`). -/
def baseFiltration {d M : ℕ} {Ω Ξ : Type*} [mΩ : MeasurableSpace Ω] [MeasurableSpace Ξ]
    (batches : ℕ → Ω → Fin M → Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 × Ξ)
    (hbatches : ∀ s ℓ, Measurable (fun ω ↦ batches s ω ℓ)) : Filtration ℕ mΩ where
  seq t :=
    ⨆ s ∈ Finset.range t, ⨆ ℓ : Fin M,
      MeasurableSpace.comap (fun ω ↦ batches s ω ℓ) inferInstance
  mono' _ _ hst := iSup_le fun s ↦ iSup_le fun hs ↦
    le_iSup₂ (f := fun s' _ ↦ ⨆ ℓ : Fin M,
      MeasurableSpace.comap (fun ω ↦ batches s' ω ℓ) inferInstance)
      s (Finset.mem_range.mpr ((Finset.mem_range.mp hs).trans_le hst))
  le' _ := iSup_le fun s ↦ iSup_le fun _ ↦ iSup_le fun ℓ ↦ (hbatches s ℓ).comap_le

/-- Definitional formula for `baseFiltration`. -/
theorem baseFiltration_def {d M : ℕ} {Ω Ξ : Type*} [mΩ : MeasurableSpace Ω] [MeasurableSpace Ξ]
    (batches : ℕ → Ω → Fin M → Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 × Ξ)
    (hbatches : ∀ s ℓ, Measurable (fun ω ↦ batches s ω ℓ)) (t : ℕ) :
    baseFiltration batches hbatches t =
      ⨆ s ∈ Finset.range t, ⨆ ℓ : Fin M,
        MeasurableSpace.comap (fun ω ↦ batches s ω ℓ) inferInstance := by rfl

/-- At `t = 0`, `baseFiltration batches hbatches 0 = ⊥`. -/
@[simp]
theorem baseFiltration_zero {d M : ℕ} {Ω Ξ : Type*} [mΩ : MeasurableSpace Ω] [MeasurableSpace Ξ]
    (batches : ℕ → Ω → Fin M → Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 × Ξ)
    (hbatches : ∀ s ℓ, Measurable (fun ω ↦ batches s ω ℓ)) :
    baseFiltration batches hbatches 0 = ⊥ := by
  simp [baseFiltration_def]

/-- Predictable measurability of the Base RSC-ZO iterate `baseRscZoIter ... t` with respect to
`baseFiltration batches hbatches t`. -/
theorem baseRscZoIter_measurable {d M : ℕ} {Ω Ξ : Type*} [mΩ : MeasurableSpace Ω]
    [MeasurableSpace Ξ] {ℙ : Measure Ξ} {L : ℝ} {F : EuclideanSpace ℝ (Fin d) → Ξ → ℝ}
    (hF : IsSampleSmooth ℙ L F) (α μ τ : ℝ) (x₀ : EuclideanSpace ℝ (Fin d))
    (batches : ℕ → Ω → Fin M → Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 × Ξ)
    (hbatches : ∀ s ℓ, Measurable (fun ω ↦ batches s ω ℓ)) (t : ℕ) :
    Measurable[baseFiltration batches hbatches t]
      (fun ω ↦ baseRscZoIter α μ τ F x₀ (fun s ↦ batches s ω) t) := by
  let ℱ := baseFiltration batches hbatches
  have hest := (hF.stronglyMeasurable_rscZoEstimator (M := M) μ τ).measurable
  have hbatch_m : ∀ s : ℕ, Measurable[ℱ (s + 1)] (batches s) := fun s ↦ by
    refine Measurable.of_comap_le ?_; rw [MeasurableSpace.pi, MeasurableSpace.comap_iSup]
    simp only [MeasurableSpace.comap_comp, Function.comp_def]
    exact iSup_le fun ℓ ↦ le_iSup₂_of_le s (Finset.mem_range.mpr (Nat.lt_succ_self s))
      (le_iSup (fun ℓ' : Fin M ↦
        MeasurableSpace.comap (fun ω ↦ batches s ω ℓ') inferInstance) ℓ)
  induction t with
  | zero => simp only [baseRscZoIter_zero]; exact measurable_const
  | succ t ih =>
    simp_rw [baseRscZoIter_succ, baseRscZoGrad_def]
    have hxt := ih.mono (ℱ.mono (Nat.le_succ t)) le_rfl
    exact hxt.sub ((hest.comp (hxt.prodMk (hbatch_m t))).const_smul α)

private lemma baseFiltration_eq_iSup {d M : ℕ} {Ω Ξ : Type*} [mΩ : MeasurableSpace Ω]
    [MeasurableSpace Ξ]
    (batches : ℕ → Ω → Fin M → Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 × Ξ)
    (hbatches : ∀ s ℓ, Measurable (fun ω ↦ batches s ω ℓ)) (t : ℕ) :
    (baseFiltration batches hbatches : ℕ → MeasurableSpace Ω) t =
      ⨆ p ∈ {p : ℕ × Fin M | p.1 < t},
        MeasurableSpace.comap (fun ω ↦ batches p.1 ω p.2) inferInstance := by
  rw [baseFiltration_def]
  let m : ℕ × Fin M → MeasurableSpace Ω := fun p ↦
    MeasurableSpace.comap (fun ω ↦ batches p.1 ω p.2) inferInstance
  refine le_antisymm ?_ ?_
  · exact iSup_le fun s ↦ iSup_le fun hs ↦ iSup_le fun ℓ ↦
      le_iSup₂ (f := fun p (_ : p.1 < t) ↦ m p) (s, ℓ) (Finset.mem_range.mp hs)
  · exact iSup_le fun p ↦ iSup_le fun hp ↦
      le_iSup₂_of_le p.1 (Finset.mem_range.mpr hp) (le_iSup (fun ℓ' ↦ m (p.1, ℓ')) p.2)

/-- Independence of every individual sample `batches t · ℓ` from `baseFiltration ... t`. -/
theorem indep_comap_baseFiltration {d M : ℕ} {Ω Ξ : Type*} [mΩ : MeasurableSpace Ω]
    [MeasurableSpace Ξ] {P : Measure Ω}
    (batches : ℕ → Ω → Fin M → Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 × Ξ)
    (hbatches : ∀ s ℓ, Measurable (fun ω ↦ batches s ω ℓ))
    (hindep : ProbabilityTheory.iIndepFun (fun q : ℕ × Fin M ↦ fun ω ↦ batches q.1 ω q.2) P)
    (t : ℕ) (ℓ : Fin M) :
    ProbabilityTheory.Indep (MeasurableSpace.comap (fun ω ↦ batches t ω ℓ) inferInstance)
      (baseFiltration batches hbatches t) P := by
  have hdisj : Disjoint ({(t, ℓ)} : Set (ℕ × Fin M)) {p : ℕ × Fin M | p.1 < t} := by
    rw [Set.disjoint_singleton_left]; exact Nat.lt_irrefl t
  have hind := ProbabilityTheory.indep_iSup_of_disjoint
    (fun q : ℕ × Fin M ↦ (hbatches q.1 q.2).comap_le) hindep.iIndep hdisj
  rw [iSup_singleton, ← baseFiltration_eq_iSup batches hbatches t] at hind; exact hind

/-- Independence of the entire fresh mini-batch `batches t` from `baseFiltration ... t`. -/
theorem indep_batch_comap_baseFiltration {d M : ℕ} {Ω Ξ : Type*} [mΩ : MeasurableSpace Ω]
    [MeasurableSpace Ξ] {P : Measure Ω}
    (batches : ℕ → Ω → Fin M → Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 × Ξ)
    (hbatches : ∀ s ℓ, Measurable (fun ω ↦ batches s ω ℓ))
    (hindep : ProbabilityTheory.iIndepFun (fun q : ℕ × Fin M ↦ fun ω ↦ batches q.1 ω q.2) P)
    (t : ℕ) :
    ProbabilityTheory.Indep (MeasurableSpace.comap (batches t) inferInstance)
      (baseFiltration batches hbatches t) P := by
  have hdisj : Disjoint {p : ℕ × Fin M | p.1 = t} {p : ℕ × Fin M | p.1 < t} := by
    rw [Set.disjoint_left]; intro p hp1 hp2; exact Nat.lt_irrefl t (hp1 ▸ hp2)
  have hind := ProbabilityTheory.indep_iSup_of_disjoint
    (fun q : ℕ × Fin M ↦ (hbatches q.1 q.2).comap_le) hindep.iIndep hdisj
  have hcomap : MeasurableSpace.comap (batches t) inferInstance =
      ⨆ p ∈ {p : ℕ × Fin M | p.1 = t},
        MeasurableSpace.comap (fun ω ↦ batches p.1 ω p.2) inferInstance := by
    rw [MeasurableSpace.pi, MeasurableSpace.comap_iSup]
    simp only [MeasurableSpace.comap_comp, Function.comp_def]
    refine le_antisymm ?_ ?_
    · exact iSup_le fun ℓ ↦ le_iSup₂ (f := fun p (_ : p.1 = t) ↦
        MeasurableSpace.comap (fun ω ↦ batches p.1 ω p.2) inferInstance) (t, ℓ) rfl
    · exact iSup_le fun p ↦ iSup_le fun hp ↦ by
        rcases hp with rfl; exact le_iSup (fun ℓ' ↦
          MeasurableSpace.comap (fun ω ↦ batches p.1 ω ℓ') inferInstance) p.2
  rw [← hcomap, ← baseFiltration_eq_iSup batches hbatches t] at hind; exact hind

/-- Trajectory localization predicate `L_t`: `∀ s ≤ t, f(x_s ω) - f_* ≤ 4 * Δbar₀`. -/
def baseLocPred {d M : ℕ} {Ω Ξ : Type*} [MeasurableSpace Ξ] (ℙ : Measure Ξ)
    (α μ τ Δbar₀ : ℝ) (F : EuclideanSpace ℝ (Fin d) → Ξ → ℝ)
    (x₀ : EuclideanSpace ℝ (Fin d))
    (batches : ℕ → Ω → Fin M → Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 × Ξ)
    (t : ℕ) (ω : Ω) : Prop :=
  ∀ s ≤ t,
    popObj ℙ F (baseRscZoIter α μ τ F x₀ (fun r ↦ batches r ω) s) - fStar (popObj ℙ F) ≤
      4 * Δbar₀

/-- Definitional proposition of `baseLocPred`. -/
theorem baseLocPred_def {d M : ℕ} {Ω Ξ : Type*} [MeasurableSpace Ξ] (ℙ : Measure Ξ)
    (α μ τ Δbar₀ : ℝ) (F : EuclideanSpace ℝ (Fin d) → Ξ → ℝ)
    (x₀ : EuclideanSpace ℝ (Fin d))
    (batches : ℕ → Ω → Fin M → Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 × Ξ)
    (t : ℕ) (ω : Ω) :
    baseLocPred ℙ α μ τ Δbar₀ F x₀ batches t ω =
      (∀ s ≤ t,
        popObj ℙ F (baseRscZoIter α μ τ F x₀ (fun r ↦ batches r ω) s) - fStar (popObj ℙ F) ≤
          4 * Δbar₀) := by rfl

/-- Monotonicity of `baseLocPred` in the time index: `s ≤ t → L_t ω → L_s ω`. -/
theorem baseLocPred.mono {d M : ℕ} {Ω Ξ : Type*} [MeasurableSpace Ξ] {ℙ : Measure Ξ}
    {α μ τ Δbar₀ : ℝ} {F : EuclideanSpace ℝ (Fin d) → Ξ → ℝ}
    {x₀ : EuclideanSpace ℝ (Fin d)}
    {batches : ℕ → Ω → Fin M → Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 × Ξ}
    {s t : ℕ} {ω : Ω} (hst : s ≤ t)
    (ht : baseLocPred ℙ α μ τ Δbar₀ F x₀ batches t ω) :
    baseLocPred ℙ α μ τ Δbar₀ F x₀ batches s ω :=
  fun r hr ↦ ht r (hr.trans hst)

/-- Predictable measurability of `{ω | baseLocPred ... t ω}` with respect to `ℱ_t`. -/
theorem measurableSet_baseLocPred {d M : ℕ} {Ω Ξ : Type*} [mΩ : MeasurableSpace Ω]
    [MeasurableSpace Ξ] {ℙ : Measure Ξ} [IsProbabilityMeasure ℙ] {L : ℝ}
    {F : EuclideanSpace ℝ (Fin d) → Ξ → ℝ} (hF : IsSampleSmooth ℙ L F) (α μ τ Δbar₀ : ℝ)
    (x₀ : EuclideanSpace ℝ (Fin d))
    (batches : ℕ → Ω → Fin M → Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 × Ξ)
    (hbatches : ∀ s ℓ, Measurable (fun ω ↦ batches s ω ℓ)) (t : ℕ) :
    MeasurableSet[baseFiltration batches hbatches t]
      {ω | baseLocPred ℙ α μ τ Δbar₀ F x₀ batches t ω} := by
  let ℱ := baseFiltration batches hbatches
  have hf_cont : Continuous (popObj ℙ F) := hF.isGradSmooth_popObj.differentiable.continuous
  rw [show {ω | baseLocPred ℙ α μ τ Δbar₀ F x₀ batches t ω} =
      ⋂ s ∈ Finset.range (t + 1),
        {ω | popObj ℙ F (baseRscZoIter α μ τ F x₀ (fun r ↦ batches r ω) s) -
          fStar (popObj ℙ F) ≤ 4 * Δbar₀} by ext ω; simp [baseLocPred_def]]
  refine Finset.measurableSet_biInter (Finset.range (t + 1)) fun s hs ↦ ?_
  have hst : s ≤ t := Nat.lt_succ_iff.mp (Finset.mem_range.mp hs)
  have hxs : Measurable[ℱ t] (fun ω ↦ baseRscZoIter α μ τ F x₀ (fun r ↦ batches r ω) s) :=
    (baseRscZoIter_measurable hF α μ τ x₀ batches hbatches s).mono (ℱ.mono hst) le_rfl
  exact measurableSet_le ((hf_cont.measurable.comp hxs).sub measurable_const) measurable_const

end BaseFiltration

/-! ### 3. Pathwise and High-Probability Convergence (`thm:main`, `thm:hp-shared-clipped`) -/

section BaseConvergence

/-- **Deterministic pathwise convergence of Base RSC-ZO**: on the good trajectory event where
every step `t < T` satisfying localization `∀ s ≤ t, f(x_s) - f_* ≤ 4 Δ̄₀` obeys the estimator
deviation bound `‖g_t - ∇ f_μ(x_t)‖ ≤ η₀`, all iterates `t < T` remain localized, the average
squared gradient norm is at most `(13 / 16) * ε^2 ≤ ε^2`, and at least one iterate has
`‖∇ f(x_t)‖ ≤ ε`. -/
theorem base_pathwise_convergence {d T : ℕ} {L μ α η₀ ε : ℝ}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : Optimization.IsGradSmooth L f)
    (hbdd : BddBelow (Set.range f)) (hμ : 0 ≤ μ) (hε0 : 0 < ε) (hη0 : 0 ≤ η₀)
    (hη : η₀ + L * μ ≤ ε / 4) (x g : ℕ → EuclideanSpace ℝ (Fin d))
    (hx_succ : ∀ t, x (t + 1) = x t - α • g t)
    (hεΔ : ε ^ 2 ≤ 32 * L * smoothedGap f (x 0) L μ)
    (hT : T = max 3 (Nat.ceil (32 * L * smoothedGap f (x 0) L μ / ε ^ 2)))
    (hα : α = 1 / (4 * L))
    (hgood : ∀ t < T,
      (∀ s ≤ t, f (x s) - fStar f ≤ 4 * smoothedGap f (x 0) L μ) →
        ‖g t - gradient (Optimization.sphericalSmooth μ f) (x t)‖ ≤ η₀) :
    (∀ t < T, f (x t) - fStar f ≤ 4 * smoothedGap f (x 0) L μ) ∧
      (1 / (T : ℝ)) * ∑ t ∈ Finset.range T, ‖gradient f (x t)‖ ^ 2 ≤ 13 / 16 * ε ^ 2 ∧
      (1 / (T : ℝ)) * ∑ t ∈ Finset.range T, ‖gradient f (x t)‖ ^ 2 ≤ ε ^ 2 ∧
      ∃ t < T, ‖gradient f (x t)‖ ≤ ε := by
  let Δbar₀ : ℝ := smoothedGap f (x 0) L μ
  let fμ : EuclideanSpace ℝ (Fin d) → ℝ := Optimization.sphericalSmooth μ f
  have hL_pos : 0 < L := lt_of_le_of_ne hf.nonneg fun hL0 ↦ by
    have : (0 : ℝ) < ε ^ 2 := sq_pos_of_pos hε0
    linarith [hεΔ, show 32 * L * Δbar₀ = 0 by rw [← hL0]; ring]
  have hΔbar_nn : 0 ≤ Δbar₀ := smoothedGap_nonneg hbdd hf.nonneg (x 0) μ
  have hε2_pos : 0 < ε ^ 2 := sq_pos_of_pos hε0
  have hΔbar_pos : 0 < Δbar₀ := by nlinarith
  have hα_pos : 0 < α := by rw [hα]; positivity
  have hα_le : α ≤ 1 / (4 * L) := hα.le
  let a : ℝ := 32 * L * Δbar₀ / ε ^ 2
  have ha_ge1 : 1 ≤ a := (one_le_div hε2_pos).mpr hεΔ
  have hT_ge3 : 3 ≤ T := by rw [hT]; exact le_max_left 3 _
  have hT_pos : 0 < T := lt_of_lt_of_le (by norm_num) hT_ge3
  have hT_pos_r : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr hT_pos
  have hT_ge_a : a ≤ (T : ℝ) := by
    have h1 : (Nat.ceil a : ℝ) ≤ (T : ℝ) := by
      exact_mod_cast (by rw [hT]; exact le_max_right 3 _ : Nat.ceil a ≤ T)
    exact (Nat.le_ceil a).trans h1
  have hT_le_3a : (T : ℝ) ≤ 3 * a := by
    have hT_eq : (T : ℝ) = max (3 : ℝ) (Nat.ceil a : ℝ) := by
      rw [hT]; push_cast; rfl
    rw [hT_eq]
    refine max_le (by linarith) ?_
    have hceil_lt := Nat.ceil_lt_add_one (zero_le_one.trans ha_ge1)
    linarith
  have hη₀_le : η₀ ≤ ε / 4 := by linarith [mul_nonneg hL_pos.le hμ]
  have hη₀_sq : η₀ ^ 2 ≤ ε ^ 2 / 16 :=
    (pow_le_pow_left₀ hη0 hη₀_le 2).trans_eq (by ring)
  have hbias0 : fμ (x 0) - fStar f ≤ Δbar₀ := by
    have hb := (abs_le.mp (hf.abs_sphericalSmooth_sub_le hμ (x 0))).2
    dsimp [Δbar₀]; rw [smoothedGap_def, initGap_def]; linarith
  have hhalf_le : L * μ ^ 2 / 2 ≤ Δbar₀ := half_mul_sq_le_smoothedGap hbdd (x 0) L μ
  have hstep_drop : (T : ℝ) * (5 * α / 4 * η₀ ^ 2) ≤ 15 / 8 * Δbar₀ := by
    calc (T : ℝ) * (5 * α / 4 * η₀ ^ 2)
        ≤ (3 * a) * (5 * (1 / (4 * L)) / 4 * (ε ^ 2 / 16)) := by
          refine mul_le_mul hT_le_3a ?_ (by positivity) (by positivity)
          rw [hα]; exact mul_le_mul_of_nonneg_left hη₀_sq (by positivity)
      _ = 15 / 8 * Δbar₀ := by dsimp [a]; field_simp [hL_pos.ne', hε0.ne']; ring
  have hind : ∀ t : ℕ, t < T →
      (∀ s ≤ t, f (x s) - fStar f ≤ 4 * Δbar₀) ∧
        fμ (x t) - fStar f ≤ Δbar₀ + (t : ℝ) * (5 * α / 4 * η₀ ^ 2) := by
    intro t; induction t with
    | zero =>
      intro _
      refine ⟨fun s hs ↦ ?_, by simpa using hbias0⟩
      obtain rfl : s = 0 := Nat.le_zero.mp hs
      linarith [initGap_le_smoothedGap hf.nonneg f (x 0) μ, initGap_def f (x 0)]
    | succ t ih =>
      intro ht1
      obtain ⟨ih_loc, ih_fμ⟩ := ih (Nat.lt_of_succ_lt ht1)
      have herr := hgood t (Nat.lt_of_succ_lt ht1) ih_loc
      have hdesc := sphericalSmooth_oneStep_descent (μ := μ) hf hL_pos hα_pos.le hα_le (x t) (g t)
      rw [← hx_succ t] at hdesc
      have hgrad_nn : 0 ≤ α / 2 * ‖gradient fμ (x t)‖ ^ 2 := by positivity
      have herr_sq := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) herr 2)
        (by positivity : 0 ≤ 5 * α / 4)
      have hfμ_next : fμ (x (t + 1)) - fStar f ≤
          Δbar₀ + ((t + 1 : ℕ) : ℝ) * (5 * α / 4 * η₀ ^ 2) := by
        push_cast; linarith
      have ht1_le_T : ((t + 1 : ℕ) : ℝ) ≤ (T : ℝ) := by exact_mod_cast ht1.le
      have hdrop_t : ((t + 1 : ℕ) : ℝ) * (5 * α / 4 * η₀ ^ 2) ≤ 15 / 8 * Δbar₀ :=
        (mul_le_mul_of_nonneg_right ht1_le_T (by positivity)).trans hstep_drop
      have hbias_next := (abs_le.mp (hf.abs_sphericalSmooth_sub_le hμ (x (t + 1)))).1
      have hfx_next : f (x (t + 1)) - fStar f ≤ 4 * Δbar₀ := by linarith
      refine ⟨fun s hs ↦ ?_, hfμ_next⟩
      rcases Nat.le_succ_iff.mp hs with hs' | rfl
      · exact ih_loc s hs'
      · exact hfx_next
  have hloc_all : ∀ t < T, f (x t) - fStar f ≤ 4 * Δbar₀ := fun t ht ↦ (hind t ht).1 t le_rfl
  have hstep_all : α / 2 * ∑ t ∈ Finset.range T, ‖gradient fμ (x t)‖ ^ 2 ≤
      fμ (x 0) - fμ (x T) + (T : ℝ) * (5 * α / 4 * η₀ ^ 2) := by
    have htele : ∑ t ∈ Finset.range T, (fμ (x t) - fμ (x (t + 1))) = fμ (x 0) - fμ (x T) :=
      Finset.sum_range_sub' (fun t ↦ fμ (x t)) T
    have hsum : α / 2 * ∑ t ∈ Finset.range T, ‖gradient fμ (x t)‖ ^ 2 ≤
        ∑ t ∈ Finset.range T, (fμ (x t) - fμ (x (t + 1)) + 5 * α / 4 * η₀ ^ 2) := by
      rw [Finset.mul_sum]; refine Finset.sum_le_sum fun t ht ↦ ?_
      have htT : t < T := Finset.mem_range.mp ht
      have herr := hgood t htT (hind t htT).1
      have hdesc := sphericalSmooth_oneStep_descent (μ := μ) hf hL_pos hα_pos.le hα_le (x t) (g t)
      rw [← hx_succ t] at hdesc
      have herr_sq := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) herr 2)
        (by positivity : 0 ≤ 5 * α / 4)
      linarith
    rw [Finset.sum_add_distrib, htele, Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hsum
    exact hsum
  have hfμ_low : fStar f ≤ fμ (x T) := fStar_le_sphericalSmooth hf hbdd μ (x T)
  have hsum_fμ_le : α / 2 * ∑ t ∈ Finset.range T, ‖gradient fμ (x t)‖ ^ 2 ≤
      Δbar₀ + (T : ℝ) * (5 * α / 4 * η₀ ^ 2) := by linarith
  have havg_fμ : (1 / (T : ℝ)) * ∑ t ∈ Finset.range T, ‖gradient fμ (x t)‖ ^ 2 ≤
      ε ^ 2 / 4 + 5 / 2 * η₀ ^ 2 := by
    have hmul : (α / 2 * (T : ℝ)) *
        ((1 / (T : ℝ)) * ∑ t ∈ Finset.range T, ‖gradient fμ (x t)‖ ^ 2) ≤
        Δbar₀ + (T : ℝ) * (5 * α / 4 * η₀ ^ 2) := by
      rw [show (α / 2 * (T : ℝ)) * ((1 / (T : ℝ)) * ∑ t ∈ Finset.range T, ‖gradient fμ (x t)‖ ^ 2) =
        α / 2 * ∑ t ∈ Finset.range T, ‖gradient fμ (x t)‖ ^ 2 by field_simp [hT_pos_r.ne']]
      exact hsum_fμ_le
    have hT_div : 2 * Δbar₀ / (α * (T : ℝ)) ≤ ε ^ 2 / 4 := by
      have hprod : 32 * L * Δbar₀ / ε ^ 2 * α ≤ α * (T : ℝ) := by
        rw [mul_comm _ α]; exact mul_le_mul_of_nonneg_left hT_ge_a hα_pos.le
      have hle : 8 * Δbar₀ / ε ^ 2 ≤ α * (T : ℝ) := by
        refine le_of_eq_of_le ?_ hprod
        rw [hα]; field_simp [hL_pos.ne', hε0.ne']; ring
      have hdiv := div_le_div_of_nonneg_left (by positivity : 0 ≤ 2 * Δbar₀)
        (by positivity : 0 < 8 * Δbar₀ / ε ^ 2) hle
      refine hdiv.trans_eq ?_; field_simp [hΔbar_pos.ne', hε0.ne']; ring
    have hdiv_step := (le_div_iff₀' (by positivity : 0 < α / 2 * (T : ℝ))).mpr hmul
    have hrhs : (Δbar₀ + (T : ℝ) * (5 * α / 4 * η₀ ^ 2)) / (α / 2 * (T : ℝ)) =
        2 * Δbar₀ / (α * (T : ℝ)) + 5 / 2 * η₀ ^ 2 := by
      field_simp [hα_pos.ne', hT_pos_r.ne']; ring
    linarith
  have hgrad_pt : ∀ t, ‖gradient f (x t)‖ ^ 2 ≤ 2 * ‖gradient fμ (x t)‖ ^ 2 + 2 * (L * μ) ^ 2 :=
    fun t ↦ by
      have hb := hf.norm_gradient_sphericalSmooth_sub_le hμ (x t)
      have htri : ‖gradient f (x t)‖ ≤ ‖gradient fμ (x t)‖ + L * μ := by
        have h := norm_add_le (gradient f (x t) - gradient fμ (x t)) (gradient fμ (x t))
        rw [sub_add_cancel] at h; rw [norm_sub_rev] at hb; linarith
      linarith [pow_le_pow_left₀ (norm_nonneg _) htri 2,
        sq_nonneg (‖gradient fμ (x t)‖ - L * μ)]
  have hsum_f : ∑ t ∈ Finset.range T, ‖gradient f (x t)‖ ^ 2 ≤
      2 * ∑ t ∈ Finset.range T, ‖gradient fμ (x t)‖ ^ 2 + (T : ℝ) * (2 * (L * μ) ^ 2) := by
    refine (Finset.sum_le_sum fun t _ ↦ hgrad_pt t).trans_eq ?_
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have havg_13 : (1 / (T : ℝ)) * ∑ t ∈ Finset.range T, ‖gradient f (x t)‖ ^ 2 ≤
      13 / 16 * ε ^ 2 := by
    have h1 := mul_le_mul_of_nonneg_left hsum_f (by positivity : 0 ≤ 1 / (T : ℝ))
    have heq : 1 / (T : ℝ) * (2 * ∑ t ∈ Finset.range T, ‖gradient fμ (x t)‖ ^ 2 +
        (T : ℝ) * (2 * (L * μ) ^ 2)) =
        2 * ((1 / (T : ℝ)) * ∑ t ∈ Finset.range T, ‖gradient fμ (x t)‖ ^ 2) +
          2 * (L * μ) ^ 2 := by
      field_simp [hT_pos_r.ne']
    have h52 : 5 * η₀ ^ 2 + 2 * (L * μ) ^ 2 ≤ 5 * (η₀ + L * μ) ^ 2 := by
      nlinarith [mul_nonneg hη0 (mul_nonneg hL_pos.le hμ)]
    have hη_sq : (η₀ + L * μ) ^ 2 ≤ ε ^ 2 / 16 :=
      (pow_le_pow_left₀ (by positivity) hη 2).trans_eq (by ring)
    linarith
  have havg_eps : (1 / (T : ℝ)) * ∑ t ∈ Finset.range T, ‖gradient f (x t)‖ ^ 2 ≤ ε ^ 2 := by
    linarith [hε2_pos]
  have hex : ∃ t < T, ‖gradient f (x t)‖ ≤ ε := by
    by_contra hnot; push Not at hnot
    have hlt : ∑ _t ∈ Finset.range T, ε ^ 2 < ∑ t ∈ Finset.range T, ‖gradient f (x t)‖ ^ 2 :=
      Finset.sum_lt_sum_of_nonempty (Finset.nonempty_range_iff.mpr hT_pos.ne') fun t ht ↦
        pow_lt_pow_left₀ (hnot t (Finset.mem_range.mp ht)) hε0.le two_ne_zero
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hlt
    have hsum_le : ∑ t ∈ Finset.range T, ‖gradient f (x t)‖ ^ 2 ≤ (T : ℝ) * ε ^ 2 := by
      have := mul_le_mul_of_nonneg_left havg_eps hT_pos_r.le
      rwa [← mul_assoc, mul_one_div_cancel hT_pos_r.ne', one_mul] at this
    linarith
  exact ⟨hloc_all, havg_13, havg_eps, hex⟩

private lemma base_batch_map_props {d M : ℕ} [NeZero d] {Ω Ξ : Type*} [MeasurableSpace Ω]
    [MeasurableSpace Ξ] {P : Measure Ω} [IsProbabilityMeasure P] {ℙ : Measure Ξ}
    {batches : ℕ → Ω → Fin M → Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 × Ξ}
    (hbatches_meas : ∀ s ℓ, Measurable (fun ω ↦ batches s ω ℓ))
    (hbatches_indep :
      ProbabilityTheory.iIndepFun (fun q : ℕ × Fin M ↦ fun ω ↦ batches q.1 ω q.2) P)
    (hbatches_law : ∀ s ℓ, P.map (fun ω ↦ batches s ω ℓ) =
      (uniformSphereMeasure (EuclideanSpace ℝ (Fin d))).prod ℙ)
    (t : ℕ) :
    IsProbabilityMeasure (P.map (batches t)) ∧
    ProbabilityTheory.iIndepFun
      (fun ℓ (b : Fin M → Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 × Ξ) ↦ b ℓ)
      (P.map (batches t)) ∧
    (∀ ℓ : Fin M, (P.map (batches t)).map (fun b ↦ b ℓ) =
      (uniformSphereMeasure (EuclideanSpace ℝ (Fin d))).prod ℙ) := by
  have : Nontrivial (EuclideanSpace ℝ (Fin d)) := nontrivial_euclideanSpace_fin d
  have hbt_m : Measurable (batches t) := measurable_pi_iff.mpr (hbatches_meas t)
  have hQ_prob : IsProbabilityMeasure (P.map (batches t)) :=
    (Measure.isProbabilityMeasure_map_iff hbt_m.aemeasurable).mpr inferInstance
  have hQ_indep : ProbabilityTheory.iIndepFun
      (fun ℓ (b : Fin M → Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 × Ξ) ↦ b ℓ)
      (P.map (batches t)) := by
    have hind_t : ProbabilityTheory.iIndepFun (fun ℓ ω ↦ batches t ω ℓ) P :=
      hbatches_indep.precomp (g := fun ℓ : Fin M ↦ (t, ℓ)) fun _ _ h ↦ (Prod.mk.inj h).2
    have hmap_eq : P.map (batches t) =
        Measure.infinitePi (fun ℓ ↦ P.map (fun ω ↦ batches t ω ℓ)) :=
      hind_t.map_fun_eq_infinitePi_map (hbatches_meas t)
    have hQ_marg : ∀ ℓ : Fin M,
        (P.map (batches t)).map (fun b ↦ b ℓ) = P.map (fun ω ↦ batches t ω ℓ) := fun ℓ ↦
      Measure.map_map (measurable_pi_apply ℓ) hbt_m
    refine (ProbabilityTheory.iIndepFun_iff_map_fun_eq_infinitePi_map
      (fun ℓ ↦ measurable_pi_apply ℓ)).mpr ?_
    rw [show (fun (b : Fin M → Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 × Ξ) (ℓ : Fin M) ↦
      b ℓ) = id from rfl, Measure.map_id]
    simp_rw [hQ_marg]; exact hmap_eq
  have hQ_law : ∀ ℓ : Fin M,
      (P.map (batches t)).map (fun b ↦ b ℓ) =
        (uniformSphereMeasure (EuclideanSpace ℝ (Fin d))).prod ℙ := fun ℓ ↦ by
    rw [Measure.map_map (measurable_pi_apply ℓ) hbt_m]; exact hbatches_law t ℓ
  exact ⟨hQ_prob, hQ_indep, hQ_law⟩

private lemma base_slice_bad_integral_le {d M : ℕ} [NeZero d] {Ξ : Type*}
    [MeasurableSpace Ξ] {ℙ : Measure Ξ} [IsProbabilityMeasure ℙ]
    {Q : Measure (Fin M → Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 × Ξ)}
    [IsProbabilityMeasure Q]
    (hQ_indep : ProbabilityTheory.iIndepFun
      (fun ℓ (b : Fin M → Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 × Ξ) ↦ b ℓ) Q)
    (hQ_law : ∀ ℓ : Fin M, Q.map (fun b ↦ b ℓ) =
      (uniformSphereMeasure (EuclideanSpace ℝ (Fin d))).prod ℙ)
    {L p σ μ τ δ : ℝ} {T : ℕ}
    {F : EuclideanSpace ℝ (Fin d) → Ξ → ℝ} {x₀ x : EuclideanSpace ℝ (Fin d)}
    (hF : IsSampleSmooth ℙ L F) (hbdd : BddBelow (Set.range (popObj ℙ F)))
    (hN : HasWeakLpGradNoise ℙ F p σ) (hμ : 0 < μ) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    (hT3 : 3 ≤ T) (hM_ge : Real.log ((T : ℝ) / δ) ≤ (M : ℝ))
    (hτ : τ = 8 * dirScale d L (smoothedGap (popObj ℙ F) x₀ L μ) σ μ *
      ((M : ℝ) / Real.log ((T : ℝ) / δ)) ^ (1 / p))
    (hx : popObj ℙ F x - fStar (popObj ℙ F) ≤ 4 * smoothedGap (popObj ℙ F) x₀ L μ) :
    ∫ b, ({q : EuclideanSpace ℝ (Fin d) ×
        (Fin M → Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 × Ξ) |
        baseEta0 d M p L (smoothedGap (popObj ℙ F) x₀ L μ) σ μ δ T <
          ‖rscZoEstimator μ τ F q.1 q.2 -
            gradient (Optimization.sphericalSmooth μ (popObj ℙ F)) q.1‖}.indicator
        (fun _ ↦ (1 : ℝ)) (x, b)) ∂Q ≤ δ / (T : ℝ) := by
  have : Nontrivial (EuclideanSpace ℝ (Fin d)) := nontrivial_euclideanSpace_fin d
  let fμ := Optimization.sphericalSmooth μ (popObj ℙ F)
  let η₀ := baseEta0 d M p L (smoothedGap (popObj ℙ F) x₀ L μ) σ μ δ T
  let S_good : Set (Fin M → Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 × Ξ) :=
    {b | ‖rscZoEstimator μ τ F x b - gradient fμ x‖ ≤ η₀}
  have hest_m := (hF.stronglyMeasurable_rscZoEstimator (M := M) μ τ).measurable
  have hS_meas : MeasurableSet S_good :=
    measurableSet_le ((hest_m.comp (measurable_const.prodMk measurable_id)).sub
      measurable_const).norm measurable_const
  have hloc := localized_deviation_tuned_le hF hbdd hN hμ hδ0 hδ1 hT3 hM_ge hx hτ
    (fun ℓ ↦ (measurable_pi_apply ℓ).aemeasurable) hQ_indep hQ_law
  have hind : (fun b ↦ ({q : EuclideanSpace ℝ (Fin d) ×
      (Fin M → Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 × Ξ) |
      η₀ < ‖rscZoEstimator μ τ F q.1 q.2 - gradient fμ q.1‖}.indicator
      (fun _ ↦ (1 : ℝ)) (x, b))) = S_goodᶜ.indicator (fun _ ↦ (1 : ℝ)) := by
    ext b; dsimp only [S_good]
    by_cases hb : ‖rscZoEstimator μ τ F x b - gradient fμ x‖ ≤ η₀ <;> simp [hb]
  change ∫ b, (fun b ↦ ({q : EuclideanSpace ℝ (Fin d) ×
      (Fin M → Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 × Ξ) |
      η₀ < ‖rscZoEstimator μ τ F q.1 q.2 - gradient fμ q.1‖}.indicator
      (fun _ ↦ (1 : ℝ)) (x, b))) b ∂Q ≤ δ / (T : ℝ)
  rw [hind, integral_indicator hS_meas.compl, setIntegral_const, smul_eq_mul, mul_one,
    probReal_compl_eq_one_sub hS_meas]
  change 1 - δ / (T : ℝ) ≤ Q.real S_good at hloc
  linarith only [hloc]

private lemma condExp_indicator_set_le {Ω E_X E_B : Type*} [mΩ : MeasurableSpace Ω]
    [MeasurableSpace E_X] [MeasurableSpace E_B] {P : Measure Ω} [IsProbabilityMeasure P]
    (ℱ : Filtration ℕ mΩ) (t : ℕ)
    {X : Ω → E_X} {B : Ω → E_B} (hX : Measurable[ℱ t] X) (hB : Measurable B)
    (hind : ProbabilityTheory.Indep (MeasurableSpace.comap B inferInstance) (ℱ t) P)
    {L_ev : Set Ω} (hL : MeasurableSet[ℱ t] L_ev)
    {A_bad : Set (E_X × E_B)} (hA : MeasurableSet A_bad)
    {c : ℝ} (hc : 0 ≤ c)
    (hslice : ∀ ω ∈ L_ev,
      ∫ b, A_bad.indicator (fun _ ↦ (1 : ℝ)) (X ω, b) ∂(P.map B) ≤ c) :
    P.real ({ω | (X ω, B ω) ∈ A_bad} ∩ L_ev) ≤ c := by
  have : IsProbabilityMeasure (P.map B) :=
    (Measure.isProbabilityMeasure_map_iff hB.aemeasurable).mpr inferInstance
  let φ : E_X × E_B → ℝ := A_bad.indicator (fun _ ↦ (1 : ℝ))
  have hφ_meas : StronglyMeasurable φ := (measurable_const.indicator hA).stronglyMeasurable
  have hφ_bdd : ∀ q, ‖φ q‖ ≤ 1 := fun q ↦ by
    dsimp [φ]; by_cases hq : q ∈ A_bad <;> simp [hq]
  have hL_mΩ : MeasurableSet L_ev := ℱ.le t _ hL
  have hXB : Measurable (fun ω ↦ (X ω, B ω)) := (hX.mono (ℱ.le t) le_rfl).prodMk hB
  have hbad_mΩ : MeasurableSet {ω | (X ω, B ω) ∈ A_bad} := hA.preimage hXB
  have hce := ProbabilityTheory.condExp_comp_prod_ae_eq_integral_map (ℱ.le t) hX hB hind
    hφ_meas ⟨1, hφ_bdd⟩
  have hφ_int : Integrable (fun ω ↦ φ (X ω, B ω)) P :=
    Integrable.of_bound (hφ_meas.comp_measurable hXB).aestronglyMeasurable 1
      (ae_of_all P fun ω ↦ hφ_bdd _)
  have heq_set : P.real ({ω | (X ω, B ω) ∈ A_bad} ∩ L_ev) =
      ∫ ω in L_ev, φ (X ω, B ω) ∂P := by
    have hind_eq : ({ω | (X ω, B ω) ∈ A_bad} ∩ L_ev).indicator (1 : Ω → ℝ) =
        L_ev.indicator (fun ω ↦ φ (X ω, B ω)) := by
      ext ω; dsimp only [φ]
      by_cases h1 : (X ω, B ω) ∈ A_bad <;> by_cases h2 : ω ∈ L_ev <;> simp [h1, h2]
    rw [← integral_indicator_one (hbad_mΩ.inter hL_mΩ), hind_eq, integral_indicator hL_mΩ]
  have hset_ce : ∫ ω in L_ev, φ (X ω, B ω) ∂P =
      ∫ ω in L_ev, (∫ b, φ (X ω, b) ∂(P.map B)) ∂P := by
    rw [← setIntegral_condExp (ℱ.le t) hφ_int hL]
    exact setIntegral_congr_ae hL_mΩ (hce.mono fun ω hω _ ↦ hω)
  have hint_slice : IntegrableOn (fun ω ↦ ∫ b, φ (X ω, b) ∂(P.map B)) L_ev P := by
    refine Integrable.integrableOn (Integrable.of_bound
      ((hφ_meas.integral_prod_right').comp_measurable
        (hX.mono (ℱ.le t) le_rfl)).aestronglyMeasurable 1 (ae_of_all P fun ω ↦ ?_))
    have hm1 : Integrable (fun b ↦ φ (X ω, b)) (P.map B) :=
      Integrable.of_bound
        ((hφ_meas.comp_measurable (measurable_const.prodMk measurable_id)).aestronglyMeasurable)
        1 (ae_of_all (P.map B) fun b ↦ hφ_bdd _)
    exact (norm_integral_le_integral_norm _).trans
      ((integral_mono hm1.norm (integrable_const 1) fun b ↦ hφ_bdd _).trans_eq
        (by simp [probReal_univ]))
  have hmono := setIntegral_mono_on hint_slice (integrable_const c).integrableOn hL_mΩ hslice
  rw [heq_set, hset_ce]
  refine hmono.trans ?_
  rw [setIntegral_const, smul_eq_mul]
  exact mul_le_of_le_one_left hc measureReal_le_one

private lemma base_bad_step_le {d M : ℕ} [NeZero d] {Ω Ξ : Type*} [MeasurableSpace Ω]
    [MeasurableSpace Ξ] {P : Measure Ω} [IsProbabilityMeasure P] {ℙ : Measure Ξ}
    [IsProbabilityMeasure ℙ] {L p σ α μ τ δ : ℝ} {T : ℕ}
    {F : EuclideanSpace ℝ (Fin d) → Ξ → ℝ} {x₀ : EuclideanSpace ℝ (Fin d)}
    (hF : IsSampleSmooth ℙ L F) (hbdd : BddBelow (Set.range (popObj ℙ F)))
    (hN : HasWeakLpGradNoise ℙ F p σ) (hμ : 0 < μ) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    (hT3 : 3 ≤ T) (hM_ge : Real.log ((T : ℝ) / δ) ≤ (M : ℝ))
    (hτ : τ = 8 * dirScale d L (smoothedGap (popObj ℙ F) x₀ L μ) σ μ *
      ((M : ℝ) / Real.log ((T : ℝ) / δ)) ^ (1 / p))
    {batches : ℕ → Ω → Fin M → Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 × Ξ}
    (hbatches_meas : ∀ s ℓ, Measurable (fun ω ↦ batches s ω ℓ))
    (hbatches_indep :
      ProbabilityTheory.iIndepFun (fun q : ℕ × Fin M ↦ fun ω ↦ batches q.1 ω q.2) P)
    (hbatches_law : ∀ s ℓ, P.map (fun ω ↦ batches s ω ℓ) =
      (uniformSphereMeasure (EuclideanSpace ℝ (Fin d))).prod ℙ)
    (t : ℕ) :
    P.real
      ({ω | ‖rscZoEstimator μ τ F
          (baseRscZoIter α μ τ F x₀ (fun s ↦ batches s ω) t) (batches t ω) -
          gradient (Optimization.sphericalSmooth μ (popObj ℙ F))
            (baseRscZoIter α μ τ F x₀ (fun s ↦ batches s ω) t)‖ ≤
          baseEta0 d M p L (smoothedGap (popObj ℙ F) x₀ L μ) σ μ δ T}ᶜ ∩
        {ω | baseLocPred ℙ α μ τ (smoothedGap (popObj ℙ F) x₀ L μ) F x₀ batches t ω}) ≤
      δ / (T : ℝ) := by
  have : Nontrivial (EuclideanSpace ℝ (Fin d)) := nontrivial_euclideanSpace_fin d
  have hT_pos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le (by norm_num) hT3)
  let Δbar₀ : ℝ := smoothedGap (popObj ℙ F) x₀ L μ
  let η₀ : ℝ := baseEta0 d M p L Δbar₀ σ μ δ T
  let fμ := Optimization.sphericalSmooth μ (popObj ℙ F)
  let ℱ := baseFiltration batches hbatches_meas
  let iter : Ω → EuclideanSpace ℝ (Fin d) := fun ω ↦
    baseRscZoIter α μ τ F x₀ (fun s ↦ batches s ω) t
  let L_ev : Set Ω := {ω | baseLocPred ℙ α μ τ Δbar₀ F x₀ batches t ω}
  have hfμ_cont : Continuous (gradient fμ) :=
    (hF.isGradSmooth_popObj.sphericalSmooth μ).continuous_gradient
  have hest_m := (hF.stronglyMeasurable_rscZoEstimator (M := M) μ τ).measurable
  have herrNorm_m : Measurable (fun q : EuclideanSpace ℝ (Fin d) ×
      (Fin M → Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 × Ξ) ↦
      ‖rscZoEstimator μ τ F q.1 q.2 - gradient fμ q.1‖) :=
    (hest_m.sub (hfμ_cont.measurable.comp measurable_fst)).norm
  let A_bad : Set (EuclideanSpace ℝ (Fin d) ×
      (Fin M → Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 × Ξ)) :=
    {q | η₀ < ‖rscZoEstimator μ τ F q.1 q.2 - gradient fμ q.1‖}
  have hA_bad_m : MeasurableSet A_bad := measurableSet_lt measurable_const herrNorm_m
  have hL_meas : MeasurableSet[ℱ t] L_ev :=
    measurableSet_baseLocPred hF α μ τ Δbar₀ x₀ batches hbatches_meas t
  have hbt_m : Measurable (batches t) := measurable_pi_iff.mpr (hbatches_meas t)
  have hxt_m : Measurable[ℱ t] iter :=
    baseRscZoIter_measurable hF α μ τ x₀ batches hbatches_meas t
  have hind_bt := indep_batch_comap_baseFiltration batches hbatches_meas hbatches_indep t
  obtain ⟨hQ_prob, hQ_indep, hQ_law⟩ :=
    base_batch_map_props hbatches_meas hbatches_indep hbatches_law t
  have : IsProbabilityMeasure (P.map (batches t)) := hQ_prob
  have hmain := condExp_indicator_set_le ℱ t hxt_m hbt_m hind_bt hL_meas hA_bad_m
    (div_nonneg hδ0.le hT_pos.le) fun ω hω ↦
      base_slice_bad_integral_le hQ_indep hQ_law hF hbdd hN hμ hδ0 hδ1 hT3 hM_ge hτ
        ((baseLocPred_def ℙ α μ τ Δbar₀ F x₀ batches t ω).mp hω t le_rfl)
  have hset_eq : {ω | (iter ω, batches t ω) ∈ A_bad} ∩ L_ev =
      {ω | ‖rscZoEstimator μ τ F (iter ω) (batches t ω) - gradient fμ (iter ω)‖ ≤ η₀}ᶜ ∩
        L_ev := by
    ext ω; simp only [Set.mem_inter_iff, Set.mem_compl_iff, Set.mem_ofPred_eq, not_le, A_bad]
  rwa [← hset_eq]

/-- **High-probability convergence of Base RSC-ZO** (`thm:main` and `thm:hp-shared-clipped`):
under `IsSampleSmooth`, `BddBelow`, `HasWeakLpGradNoise`, and the tuned parameters `T`, `α`, `τ`
with `M ≥ log(T / δ)` and `baseEta ≤ ε / 4`, with probability at least `1 - δ` the average squared
gradient norm over `t = 0, ..., T - 1` is at most `ε ^ 2` (hence `min_{t < T} ‖∇ f(x_t)‖ ≤ ε`).
-/
theorem base_rsc_zo_convergence {d M : ℕ} [NeZero d] {Ω Ξ : Type*} [MeasurableSpace Ω]
    [MeasurableSpace Ξ] {P : Measure Ω} [IsProbabilityMeasure P] {ℙ : Measure Ξ}
    [IsProbabilityMeasure ℙ] {L p σ α μ τ ε δ : ℝ} {T : ℕ}
    {F : EuclideanSpace ℝ (Fin d) → Ξ → ℝ} {x₀ : EuclideanSpace ℝ (Fin d)}
    (hF : IsSampleSmooth ℙ L F) (hbdd : BddBelow (Set.range (popObj ℙ F)))
    (hN : HasWeakLpGradNoise ℙ F p σ) (hμ : 0 < μ) (hε0 : 0 < ε) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    (hT : T = max 3 (Nat.ceil (32 * L * smoothedGap (popObj ℙ F) x₀ L μ / ε ^ 2)))
    (hα : α = 1 / (4 * L))
    (hτ : τ = 8 * dirScale d L (smoothedGap (popObj ℙ F) x₀ L μ) σ μ *
      ((M : ℝ) / Real.log ((T : ℝ) / δ)) ^ (1 / p))
    (hM_ge : Real.log ((T : ℝ) / δ) ≤ (M : ℝ))
    (hη : baseEta d M p L (smoothedGap (popObj ℙ F) x₀ L μ) σ μ δ T ≤ ε / 4)
    (hεΔ : ε ^ 2 ≤ 32 * L * smoothedGap (popObj ℙ F) x₀ L μ)
    {batches : ℕ → Ω → Fin M → Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 × Ξ}
    (hbatches_meas : ∀ s ℓ, Measurable (fun ω ↦ batches s ω ℓ))
    (hbatches_indep :
      ProbabilityTheory.iIndepFun (fun q : ℕ × Fin M ↦ fun ω ↦ batches q.1 ω q.2) P)
    (hbatches_law : ∀ s ℓ, P.map (fun ω ↦ batches s ω ℓ) =
      (uniformSphereMeasure (EuclideanSpace ℝ (Fin d))).prod ℙ) :
    1 - δ ≤ P.real {ω |
      (1 / (T : ℝ)) * ∑ t ∈ Finset.range T,
        ‖gradient (popObj ℙ F) (baseRscZoIter α μ τ F x₀ (fun s ↦ batches s ω) t)‖ ^ 2 ≤
          ε ^ 2 ∧
      ∃ t < T,
        ‖gradient (popObj ℙ F) (baseRscZoIter α μ τ F x₀ (fun s ↦ batches s ω) t)‖ ≤ ε} := by
  let ℱ := baseFiltration batches hbatches_meas
  let Δbar₀ : ℝ := smoothedGap (popObj ℙ F) x₀ L μ
  let η₀ : ℝ := baseEta0 d M p L Δbar₀ σ μ δ T
  let fμ := Optimization.sphericalSmooth μ (popObj ℙ F)
  have hT3 : 3 ≤ T := by rw [hT]; exact le_max_left 3 _
  have hT_pos : 0 < T := lt_of_lt_of_le (by norm_num) hT3
  have hT_pos_r : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr hT_pos
  let L_ev : ℕ → Set Ω := fun t ↦ {ω | baseLocPred ℙ α μ τ Δbar₀ F x₀ batches t ω}
  let E_ev : ℕ → Set Ω := fun t ↦
    {ω | ‖rscZoEstimator μ τ F (baseRscZoIter α μ τ F x₀ (fun s ↦ batches s ω) t)
      (batches t ω) - gradient fμ (baseRscZoIter α μ τ F x₀ (fun s ↦ batches s ω) t)‖ ≤ η₀}
  have hfμ_cont : Continuous (gradient fμ) :=
    (hF.isGradSmooth_popObj.sphericalSmooth μ).continuous_gradient
  have hest_m := (hF.stronglyMeasurable_rscZoEstimator (M := M) μ τ).measurable
  have hL_mΩ : ∀ t, MeasurableSet (L_ev t) := fun t ↦
    ℱ.le t _ (measurableSet_baseLocPred hF α μ τ Δbar₀ x₀ batches hbatches_meas t)
  have hE_mΩ : ∀ t, MeasurableSet (E_ev t) := fun t ↦ by
    have hxt : Measurable (fun ω ↦ baseRscZoIter α μ τ F x₀ (fun s ↦ batches s ω) t) :=
      (baseRscZoIter_measurable hF α μ τ x₀ batches hbatches_meas t).mono (ℱ.le t) le_rfl
    have hbt : Measurable (batches t) := measurable_pi_iff.mpr (hbatches_meas t)
    exact measurableSet_le ((hest_m.comp (hxt.prodMk hbt)).sub (hfμ_cont.measurable.comp hxt)).norm
      measurable_const
  let G : Set Ω := ⋂ t ∈ Finset.range T, (L_ev t)ᶜ ∪ E_ev t
  have hG_m : MeasurableSet G :=
    Finset.measurableSet_biInter (Finset.range T) fun t _ ↦ (hL_mΩ t).compl.union (hE_mΩ t)
  have hG_compl : Gᶜ = ⋃ t ∈ Finset.range T, (E_ev t)ᶜ ∩ L_ev t := by
    ext ω; simp only [G, Set.mem_compl_iff, Set.mem_iInter, Finset.mem_range, Set.mem_union,
      Set.mem_iUnion, Set.mem_inter_iff, not_forall, not_or, not_not, exists_prop]
    exact ⟨fun ⟨t, ht, hL, hE⟩ ↦ ⟨t, ht, hE, hL⟩, fun ⟨t, ht, hE, hL⟩ ↦ ⟨t, ht, hL, hE⟩⟩
  have hG_prob : 1 - δ ≤ P.real G := by
    have hunion : P.real Gᶜ ≤ δ := by
      rw [hG_compl]
      calc P.real (⋃ t ∈ Finset.range T, (E_ev t)ᶜ ∩ L_ev t)
          ≤ ∑ t ∈ Finset.range T, P.real ((E_ev t)ᶜ ∩ L_ev t) :=
            measureReal_biUnion_finset_le _ _
        _ ≤ ∑ _t ∈ Finset.range T, (δ / (T : ℝ)) :=
            Finset.sum_le_sum fun t _ ↦
              base_bad_step_le hF hbdd hN hμ hδ0 hδ1 hT3 hM_ge hτ
                hbatches_meas hbatches_indep hbatches_law t
        _ = (T : ℝ) * (δ / (T : ℝ)) := by
            rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        _ = δ := mul_div_cancel₀ δ hT_pos_r.ne'
    rw [probReal_compl_eq_one_sub hG_m] at hunion; linarith
  refine hG_prob.trans (measureReal_mono fun ω hω ↦ ?_)
  simp only [G, Set.mem_iInter, Finset.mem_range, Set.mem_union, Set.mem_compl_iff] at hω
  have hη0_nn : 0 ≤ η₀ := baseEta0_nonneg hN.one_lt_p hF.nonneg hN.sigma_pos.le hμ.le hδ0
    (hδ1.trans (by exact_mod_cast (by omega : 1 ≤ T)))
  have hη_sum : η₀ + L * μ ≤ ε / 4 := by rwa [← baseEta_def]
  let x_seq : ℕ → EuclideanSpace ℝ (Fin d) := fun t ↦
    baseRscZoIter α μ τ F x₀ (fun s ↦ batches s ω) t
  let g_seq : ℕ → EuclideanSpace ℝ (Fin d) := fun t ↦
    baseRscZoGrad α μ τ F x₀ (fun s ↦ batches s ω) t
  have hx0 : x_seq 0 = x₀ := baseRscZoIter_zero α μ τ F x₀ (fun s ↦ batches s ω)
  have hgood_ω : ∀ t < T,
      (∀ s ≤ t, popObj ℙ F (x_seq s) - fStar (popObj ℙ F) ≤
        4 * smoothedGap (popObj ℙ F) (x_seq 0) L μ) →
      ‖g_seq t - gradient fμ (x_seq t)‖ ≤ η₀ := fun t ht hloc ↦ by
    have hLω : ω ∈ L_ev t := by
      simpa only [L_ev, Set.mem_ofPred_eq, baseLocPred_def, hx0] using hloc
    rcases hω t ht with hnot | hEω
    · exact absurd hLω hnot
    · simpa only [E_ev, Set.mem_ofPred_eq, g_seq, x_seq, baseRscZoGrad_def] using hEω
  have hpath := base_pathwise_convergence hF.isGradSmooth_popObj hbdd hμ.le hε0 hη0_nn hη_sum
    x_seq g_seq (fun t ↦ baseRscZoIter_succ α μ τ F x₀ (fun s ↦ batches s ω) t)
    (by simpa only [hx0] using hεΔ) (by simpa only [hx0] using hT) hα hgood_ω
  exact ⟨hpath.2.2.1, hpath.2.2.2⟩

/-- Canonical infinite-product probability measure on `ℕ × Fin M → S^{d-1} × Ξ` with i.i.d.
`(uniformSphereMeasure (EuclideanSpace ℝ (Fin d))).prod ℙ` coordinates. -/
def baseCanonicalMeasure (d : ℕ) {Ξ : Type*} [MeasurableSpace Ξ] (ℙ : Measure Ξ) (M : ℕ) :
    Measure (ℕ × Fin M → Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 × Ξ) :=
  Measure.infinitePi fun _ : ℕ × Fin M ↦ (uniformSphereMeasure (EuclideanSpace ℝ (Fin d))).prod ℙ

/-- Definitional formula for `baseCanonicalMeasure`. -/
theorem baseCanonicalMeasure_def (d : ℕ) {Ξ : Type*} [MeasurableSpace Ξ] (ℙ : Measure Ξ)
    (M : ℕ) :
    baseCanonicalMeasure d ℙ M =
      Measure.infinitePi (fun _ : ℕ × Fin M ↦
        (uniformSphereMeasure (EuclideanSpace ℝ (Fin d))).prod ℙ) := by rfl

/-- `baseCanonicalMeasure d ℙ M` is a probability measure whenever `d ≠ 0` and `ℙ` is a
probability measure. -/
instance instIsProbabilityMeasureBaseCanonicalMeasure (d : ℕ) [NeZero d] {Ξ : Type*}
    [MeasurableSpace Ξ] (ℙ : Measure Ξ) [IsProbabilityMeasure ℙ] (M : ℕ) :
    IsProbabilityMeasure (baseCanonicalMeasure d ℙ M) := by
  have : Nontrivial (EuclideanSpace ℝ (Fin d)) := nontrivial_euclideanSpace_fin d
  rw [baseCanonicalMeasure_def]; infer_instance

/-- Coordinate projections on `baseCanonicalMeasure d ℙ M` are measurable, mutually independent,
and share marginal law `(uniformSphereMeasure _).prod ℙ`. -/
theorem baseCanonicalMeasure_props (d : ℕ) [NeZero d] {Ξ : Type*} [MeasurableSpace Ξ]
    (ℙ : Measure Ξ) [IsProbabilityMeasure ℙ] (M : ℕ) :
    (∀ q : ℕ × Fin M,
      Measurable (fun ω : ℕ × Fin M → Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 × Ξ ↦
        ω q)) ∧
    ProbabilityTheory.iIndepFun
      (fun q (ω : ℕ × Fin M → Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 × Ξ) ↦ ω q)
      (baseCanonicalMeasure d ℙ M) ∧
    (∀ q : ℕ × Fin M,
      (baseCanonicalMeasure d ℙ M).map (fun ω ↦ ω q) =
        (uniformSphereMeasure (EuclideanSpace ℝ (Fin d))).prod ℙ) := by
  have : Nontrivial (EuclideanSpace ℝ (Fin d)) := nontrivial_euclideanSpace_fin d
  rw [baseCanonicalMeasure_def]
  exact ⟨fun q ↦ measurable_pi_apply q,
    ProbabilityTheory.iIndepFun_infinitePi (X := fun _ x ↦ x) (fun _ ↦ measurable_id),
    fun q ↦ Measure.infinitePi_map_eval _ q⟩

/-- Non-vacuous specialization of `base_rsc_zo_convergence` to the canonical infinite-product
probability space `(ℕ × Fin M → S^{d-1} × Ξ, baseCanonicalMeasure d ℙ M)`. -/
theorem base_rsc_zo_canonical_convergence {d M : ℕ} [NeZero d] {Ξ : Type*} [MeasurableSpace Ξ]
    {ℙ : Measure Ξ} [IsProbabilityMeasure ℙ] {L p σ α μ τ ε δ : ℝ} {T : ℕ}
    {F : EuclideanSpace ℝ (Fin d) → Ξ → ℝ} {x₀ : EuclideanSpace ℝ (Fin d)}
    (hF : IsSampleSmooth ℙ L F) (hbdd : BddBelow (Set.range (popObj ℙ F)))
    (hN : HasWeakLpGradNoise ℙ F p σ) (hμ : 0 < μ) (hε0 : 0 < ε) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    (hT : T = max 3 (Nat.ceil (32 * L * smoothedGap (popObj ℙ F) x₀ L μ / ε ^ 2)))
    (hα : α = 1 / (4 * L))
    (hτ : τ = 8 * dirScale d L (smoothedGap (popObj ℙ F) x₀ L μ) σ μ *
      ((M : ℝ) / Real.log ((T : ℝ) / δ)) ^ (1 / p))
    (hM_ge : Real.log ((T : ℝ) / δ) ≤ (M : ℝ))
    (hη : baseEta d M p L (smoothedGap (popObj ℙ F) x₀ L μ) σ μ δ T ≤ ε / 4)
    (hεΔ : ε ^ 2 ≤ 32 * L * smoothedGap (popObj ℙ F) x₀ L μ) :
    1 - δ ≤ (baseCanonicalMeasure d ℙ M).real {ω |
      (1 / (T : ℝ)) * ∑ t ∈ Finset.range T,
        ‖gradient (popObj ℙ F)
          (baseRscZoIter α μ τ F x₀ (fun s ℓ ↦ ω (s, ℓ)) t)‖ ^ 2 ≤ ε ^ 2 ∧
      ∃ t < T,
        ‖gradient (popObj ℙ F) (baseRscZoIter α μ τ F x₀ (fun s ℓ ↦ ω (s, ℓ)) t)‖ ≤ ε} := by
  obtain ⟨hm, hi, hl⟩ := baseCanonicalMeasure_props d ℙ M
  exact base_rsc_zo_convergence hF hbdd hN hμ hε0 hδ0 hδ1 hT hα hτ hM_ge hη hεΔ
    (fun s ℓ ↦ hm (s, ℓ)) hi (fun s ℓ ↦ hl (s, ℓ))

end BaseConvergence

/-! ### 4. Trivial Regime and Query Complexity (`rem:trivial`, `rem:complexity`) -/

section Remarks

/-- **Trivial-accuracy regime** (`rem:trivial`, `rem:hp-shared-trivial`): whenever
`32 * L * smoothedGap (popObj ℙ F) x₀ L μ < ε ^ 2`, the initial point `x₀` already satisfies
`‖∇ f(x₀)‖^2 < ε^2`, `‖∇ f(x₀)‖ < |ε|`, and `‖∇ f(x₀)‖ < ε` (when `0 < ε`). -/
theorem base_trivial_regime {d : ℕ} {Ξ : Type*} [MeasurableSpace Ξ] {ℙ : Measure Ξ}
    [IsProbabilityMeasure ℙ] {L μ ε : ℝ} {F : EuclideanSpace ℝ (Fin d) → Ξ → ℝ}
    {x₀ : EuclideanSpace ℝ (Fin d)} (hF : IsSampleSmooth ℙ L F)
    (hbdd : BddBelow (Set.range (popObj ℙ F)))
    (hε : 32 * L * smoothedGap (popObj ℙ F) x₀ L μ < ε ^ 2) :
    ‖gradient (popObj ℙ F) x₀‖ ^ 2 < ε ^ 2 ∧
      ‖gradient (popObj ℙ F) x₀‖ < |ε| ∧
      (0 < ε → ‖gradient (popObj ℙ F) x₀‖ < ε) := by
  have hsq := norm_gradient_sq_lt_of_smoothedGap_lt hF.isGradSmooth_popObj hbdd hε
  have habs : ‖gradient (popObj ℙ F) x₀‖ < |ε| := by
    rw [← abs_of_nonneg (norm_nonneg (gradient (popObj ℙ F) x₀))]
    exact sq_lt_sq.mp hsq
  exact ⟨hsq, habs, fun hε0 ↦ by rwa [abs_of_pos hε0] at habs⟩

private lemma base_complexity_main_ub {d : ℕ} (hd : 1 ≤ d) {L p σ μ ε δ Δ₀ : ℝ}
    (hL : 0 < L) (hp1 : 1 < p) (hσ : 0 ≤ σ) (hΔ₀ : 0 ≤ Δ₀) (hε0 : 0 < ε)
    (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) (hμ0 : 0 < μ) (hμ : μ ≤ ε / (8 * L * d))
    (hεΔ : ε ^ 2 ≤ 32 * L * (Δ₀ + L * μ ^ 2 / 2)) :
    let Δbar₀ : ℝ := Δ₀ + L * μ ^ 2 / 2
    let T : ℕ := max 3 (Nat.ceil (32 * L * Δbar₀ / ε ^ 2))
    let lam : ℝ := Real.log ((T : ℝ) / δ)
    let r : ℝ := 2 * (p - 1) / p
    let K : ℝ := max 1 (32 * baseCp p * estScale d L Δbar₀ σ μ / (4 * ε))
    let M : ℕ := Nat.ceil (lam * logInvThreshold r K)
    let K₀ : ℝ := 8 * baseCp p * (Real.sqrt d * (Real.sqrt (L * Δ₀) + σ) / ε + 1 / 2)
    lam ≤ (M : ℝ) ∧ 1 ≤ M ∧ baseEta d M p L Δbar₀ σ μ δ T ≤ ε / 4 ∧
      (T : ℝ) ≤ 96 * L * Δ₀ / ε ^ 2 + 3 / (d : ℝ) ^ 2 ∧
      (2 * (M : ℝ) * (T : ℝ)) ≤
        4 * lam * (96 * L * Δ₀ / ε ^ 2 + 3 / (d : ℝ) ^ 2) *
          K₀ ^ (p / (p - 1)) *
          (4 * (5 + p / (2 * (p - 1))) *
            Real.log (K₀ ^ 2 * (5 + p / (2 * (p - 1))))) ^ (p / (2 * (p - 1))) ∧
      0 ≤ Real.log (K₀ ^ 2 * (5 + p / (2 * (p - 1)))) := by
  intro Δbar₀ T lam r K M K₀
  have hp0 : 0 < p := zero_lt_one.trans hp1
  have hp_sub : 0 < p - 1 := sub_pos.mpr hp1
  have hr0 : 0 < r := by dsimp [r]; positivity
  have hd_ge1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hd_pos : (0 : ℝ) < (d : ℝ) := zero_lt_one.trans_le hd_ge1
  have hμ_4 : μ ≤ ε / (4 * L * d) :=
    hμ.trans (div_le_div_of_nonneg_left hε0.le (by positivity) (by nlinarith))
  have hΔbar_nn : 0 ≤ Δbar₀ := by dsimp [Δbar₀]; positivity
  have hS_nn : 0 ≤ estScale d L Δbar₀ σ μ := by
    rw [estScale_def, dirScale_def]
    exact mul_nonneg (Nat.cast_nonneg d) (add_nonneg (div_nonneg
      (add_nonneg (Real.sqrt_nonneg _) hσ) (Real.sqrt_nonneg _)) (mul_nonneg hL.le hμ0.le))
  have hT3 : 3 ≤ T := le_max_left 3 _
  have h3_le : (3 : ℝ) ≤ (T : ℝ) / δ := by
    have hT3_r : (3 : ℝ) ≤ (T : ℝ) := by exact_mod_cast hT3
    rw [le_div_iff₀ hδ0]; nlinarith
  have hlam_gt1 : 1 < lam := by
    have he3 : Real.exp 1 < 3 := Real.exp_one_lt_d9.trans (by norm_num)
    calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
      _ < Real.log 3 := Real.log_lt_log (Real.exp_pos 1) he3
      _ ≤ lam := Real.log_le_log (by norm_num) h3_le
  have hlam_pos : 0 < lam := zero_lt_one.trans hlam_gt1
  obtain ⟨hM_ge, hM_ge1, hM_ub, _, hM_err⟩ := ceil_batch_rpow_bounds
    hp1 (baseCp_nonneg hp1) hS_nn (by positivity : 0 < 4 * ε) hlam_pos
  have hM_ge' : lam ≤ (M : ℝ) := hM_ge
  have hM_ge1' : 1 ≤ M := hM_ge1
  have hM_ub' : (M : ℝ) ≤ lam * logInvThreshold r K + 1 := hM_ub
  have hM_err' : baseCp p * estScale d L Δbar₀ σ μ * (lam / (M : ℝ)) ^ ((p - 1) / p) *
      Real.sqrt (1 + Real.log ((M : ℝ) / lam)) ≤ (1 / 32) * (4 * ε) := hM_err
  have hLμ : L * μ ≤ ε / 8 := by
    have h1 : L * μ ≤ ε / (8 * (d : ℝ)) :=
      (mul_le_mul_of_nonneg_left hμ hL.le).trans_eq (by field_simp [hL.ne', hd_pos.ne'])
    exact h1.trans (div_le_div_of_nonneg_left hε0.le (by positivity) (by nlinarith))
  have hη_le : baseEta d M p L Δbar₀ σ μ δ T ≤ ε / 4 := by
    rw [baseEta_def, baseEta0_def]
    dsimp only [lam] at hM_err'
    linarith
  have hΔbar_le : Δbar₀ ≤ Δ₀ + ε ^ 2 / (32 * L * (d : ℝ) ^ 2) :=
    smoothedGap_le_of_mu_le hd hL hμ0.le hμ_4
  have hT_le : (T : ℝ) ≤ 96 * L * Δ₀ / ε ^ 2 + 3 / (d : ℝ) ^ 2 := by
    let a : ℝ := 32 * L * Δbar₀ / ε ^ 2
    have hε2_pos : 0 < ε ^ 2 := sq_pos_of_pos hε0
    have ha1 : 1 ≤ a := (one_le_div hε2_pos).mpr hεΔ
    have hT_eq : (T : ℝ) = max (3 : ℝ) (Nat.ceil a : ℝ) := by dsimp [T]; push_cast; rfl
    have hT_3a : (T : ℝ) ≤ 3 * a := by
      rw [hT_eq]
      exact max_le (by linarith) (by linarith [Nat.ceil_lt_add_one (by linarith : 0 ≤ a)])
    have h96 : 3 * a ≤ 96 * L * Δ₀ / ε ^ 2 + 3 / (d : ℝ) ^ 2 := by
      have hmul := mul_le_mul_of_nonneg_left hΔbar_le (by positivity : 0 ≤ 96 * L / ε ^ 2)
      have heq1 : (96 * L / ε ^ 2) * Δbar₀ = 3 * a := by dsimp [a]; ring
      have heq2 : (96 * L / ε ^ 2) * (Δ₀ + ε ^ 2 / (32 * L * (d : ℝ) ^ 2)) =
          96 * L * Δ₀ / ε ^ 2 + 3 / (d : ℝ) ^ 2 := by
        field_simp [hL.ne', hε0.ne', hd_pos.ne']; ring
      linarith
    exact hT_3a.trans h96
  have hS_le := estScale_le_of_mu_le (σ := σ) hd hL hΔ₀ hμ0.le hμ_4
  change estScale d L Δbar₀ σ μ ≤ Real.sqrt d * (Real.sqrt (L * Δ₀) + σ) + ε / 2 at hS_le
  have hCp_ge : 120 ≤ baseCp p := by
    rw [baseCp_def]; linarith [div_nonneg (Real.rpow_nonneg zero_le_two (4 - p)) hp_sub.le]
  have hK₀_ge1 : 1 ≤ K₀ := by
    have hnn : 0 ≤ Real.sqrt d * (Real.sqrt (L * Δ₀) + σ) / ε := by positivity
    dsimp [K₀]; nlinarith
  have hK_le_K₀ : K ≤ K₀ := by
    refine max_le hK₀_ge1 ?_
    calc 32 * baseCp p * estScale d L Δbar₀ σ μ / (4 * ε)
        ≤ 32 * baseCp p * (Real.sqrt d * (Real.sqrt (L * Δ₀) + σ) + ε / 2) / (4 * ε) :=
          div_le_div_of_nonneg_right
            (mul_le_mul_of_nonneg_left hS_le (mul_nonneg (by norm_num) (baseCp_nonneg hp1)))
            (by positivity)
      _ = K₀ := by dsimp [K₀]; field_simp [hε0.ne']; ring
  have hX_ge1 : 1 ≤ logInvThreshold r K := by
    rw [logInvThreshold_def]
    refine Real.one_le_rpow ?_ (by positivity)
    have hA4 : 4 ≤ max 4 (K ^ 2 * (1 + 1 / r)) := le_max_left _ _
    have hlog4 : 1 < Real.log 4 := by
      have h23 := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2 / 3)
      have h34 := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 3 / 4)
      have h12 : Real.log (1 / 2 : ℝ) ≤ -(7 / 12) := by
        rw [show (1 / 2 : ℝ) = (2 / 3 : ℝ) * (3 / 4 : ℝ) by norm_num,
          Real.log_mul (by norm_num) (by norm_num)]; linarith
      have h4 : Real.log (4 : ℝ) = -2 * Real.log (1 / 2 : ℝ) := by
        rw [show (4 : ℝ) = (1 / 2 : ℝ) ^ (-2 : ℤ) by norm_num, Real.log_zpow]; ring
      linarith
    have hlogA : 1 ≤ Real.log (max 4 (K ^ 2 * (1 + 1 / r))) :=
      hlog4.le.trans (Real.log_le_log (by norm_num) hA4)
    nlinarith
  have hM_2lamX : (M : ℝ) ≤ 2 * lam * logInvThreshold r K := by
    nlinarith only [hM_ub', hlam_gt1, hX_ge1]
  have hsplit := logInvThreshold_rpow_split (K := K) hr0 (le_max_left _ _ : 1 ≤ K)
  have h2r : 2 / r = p / (p - 1) := by dsimp [r]; field_simp [hp0.ne', hp_sub.ne']
  have h1r : 1 / r = p / (2 * (p - 1)) := by dsimp [r]; field_simp [hp0.ne', hp_sub.ne']
  rw [h2r, h1r] at hsplit
  have hK1 : 1 ≤ K := le_max_left _ _
  have hlogK_nn : 0 ≤ Real.log (K ^ 2 * (5 + p / (2 * (p - 1)))) :=
    Real.log_nonneg (by
      have h1 : (1 : ℝ) ≤ K ^ 2 := one_le_pow₀ (n := 2) hK1
      have h2 : (0 : ℝ) ≤ p / (2 * (p - 1)) := by positivity
      nlinarith only [h1, h2])
  have hlogK_le : Real.log (K ^ 2 * (5 + p / (2 * (p - 1)))) ≤
      Real.log (K₀ ^ 2 * (5 + p / (2 * (p - 1)))) :=
    Real.log_le_log (by positivity) (by gcongr)
  have hX_le : logInvThreshold r K ≤ K₀ ^ (p / (p - 1)) *
      (4 * (5 + p / (2 * (p - 1))) *
        Real.log (K₀ ^ 2 * (5 + p / (2 * (p - 1))))) ^ (p / (2 * (p - 1))) :=
    hsplit.trans (mul_le_mul (Real.rpow_le_rpow (by positivity) hK_le_K₀ (by positivity))
      (Real.rpow_le_rpow (by positivity) (by gcongr) (by positivity))
      (by positivity) (by positivity))
  have hT_nn : 0 ≤ (T : ℝ) := Nat.cast_nonneg T
  have hmain_ub : (2 * (M : ℝ) * (T : ℝ)) ≤
      4 * lam * (96 * L * Δ₀ / ε ^ 2 + 3 / (d : ℝ) ^ 2) * K₀ ^ (p / (p - 1)) *
        (4 * (5 + p / (2 * (p - 1))) *
          Real.log (K₀ ^ 2 * (5 + p / (2 * (p - 1))))) ^ (p / (2 * (p - 1))) := by
    calc (2 * (M : ℝ) * (T : ℝ))
        ≤ 2 * (2 * lam * logInvThreshold r K) * (96 * L * Δ₀ / ε ^ 2 + 3 / (d : ℝ) ^ 2) := by
          gcongr
      _ ≤ 4 * lam * (96 * L * Δ₀ / ε ^ 2 + 3 / (d : ℝ) ^ 2) *
            (K₀ ^ (p / (p - 1)) * (4 * (5 + p / (2 * (p - 1))) *
              Real.log (K₀ ^ 2 * (5 + p / (2 * (p - 1))))) ^ (p / (2 * (p - 1)))) := by
          rw [show 2 * (2 * lam * logInvThreshold r K) * (96 * L * Δ₀ / ε ^ 2 + 3 / (d : ℝ) ^ 2) =
            4 * lam * (96 * L * Δ₀ / ε ^ 2 + 3 / (d : ℝ) ^ 2) * logInvThreshold r K by ring]
          exact mul_le_mul_of_nonneg_left hX_le (by positivity)
      _ = 4 * lam * (96 * L * Δ₀ / ε ^ 2 + 3 / (d : ℝ) ^ 2) * K₀ ^ (p / (p - 1)) *
            (4 * (5 + p / (2 * (p - 1))) *
              Real.log (K₀ ^ 2 * (5 + p / (2 * (p - 1))))) ^ (p / (2 * (p - 1))) := by ring
  exact ⟨hM_ge', hM_ge1', hη_le, hT_le, hmain_ub, hlogK_nn.trans hlogK_le⟩

private lemma base_complexity_dom_ub {d : ℕ} (hd : 1 ≤ d) {L p σ ε Δ₀ lam K₀ q : ℝ}
    (hL : 0 < L) (hp1 : 1 < p) (hσ : 0 ≤ σ) (hΔ₀ : 0 ≤ Δ₀) (hε0 : 0 < ε) (hlam : 0 ≤ lam)
    (hK₀_eq : K₀ = 8 * baseCp p * (Real.sqrt d * (Real.sqrt (L * Δ₀) + σ) / ε + 1 / 2))
    (hlogK₀_nn : 0 ≤ Real.log (K₀ ^ 2 * (5 + p / (2 * (p - 1)))))
    (hq_main : q ≤ 4 * lam * (96 * L * Δ₀ / ε ^ 2 + 3 / (d : ℝ) ^ 2) * K₀ ^ (p / (p - 1)) *
      (4 * (5 + p / (2 * (p - 1))) *
        Real.log (K₀ ^ 2 * (5 + p / (2 * (p - 1))))) ^ (p / (2 * (p - 1))))
    (hdom₁ : ε ^ 2 ≤ 32 * L * Δ₀)
    (hdom₂ : ε ≤ 2 * Real.sqrt d * (Real.sqrt (L * Δ₀) + σ)) :
    q ≤ 768 * lam * (16 * baseCp p) ^ (p / (p - 1)) *
      (4 * (5 + p / (2 * (p - 1))) *
        Real.log (K₀ ^ 2 * (5 + p / (2 * (p - 1))))) ^ (p / (2 * (p - 1))) *
      L * Δ₀ * (Real.sqrt (L * Δ₀) + σ) ^ (p / (p - 1)) *
      (d : ℝ) ^ (p / (2 * (p - 1))) / ε ^ ((3 * p - 2) / (p - 1)) := by
  have hp_sub : 0 < p - 1 := sub_pos.mpr hp1
  have hd_ge1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hCp_nn : 0 ≤ baseCp p := baseCp_nonneg hp1
  have hK₀_nn : 0 ≤ K₀ := by rw [hK₀_eq]; positivity
  have hT_dom : 96 * L * Δ₀ / ε ^ 2 + 3 / (d : ℝ) ^ 2 ≤ 192 * L * Δ₀ / ε ^ 2 := by
    have h3 : 3 / (d : ℝ) ^ 2 ≤ 3 := div_le_self (by norm_num) (one_le_pow₀ hd_ge1)
    have h96 : 3 ≤ 96 * L * Δ₀ / ε ^ 2 := by
      rw [le_div_iff₀ (sq_pos_of_pos hε0)]
      nlinarith only [hdom₁]
    calc 96 * L * Δ₀ / ε ^ 2 + 3 / (d : ℝ) ^ 2
        ≤ 96 * L * Δ₀ / ε ^ 2 + 96 * L * Δ₀ / ε ^ 2 := add_le_add le_rfl (h3.trans h96)
      _ = 192 * L * Δ₀ / ε ^ 2 := by ring
  have hK₀_dom : K₀ ≤ 16 * baseCp p * Real.sqrt d * (Real.sqrt (L * Δ₀) + σ) / ε := by
    have hhalf : (1 / 2 : ℝ) ≤ Real.sqrt d * (Real.sqrt (L * Δ₀) + σ) / ε :=
      (le_div_iff₀ hε0).mpr (by linarith only [hdom₂])
    rw [hK₀_eq]
    calc 8 * baseCp p * (Real.sqrt d * (Real.sqrt (L * Δ₀) + σ) / ε + 1 / 2)
        ≤ 8 * baseCp p * (2 * (Real.sqrt d * (Real.sqrt (L * Δ₀) + σ) / ε)) := by gcongr; linarith
      _ = 16 * baseCp p * Real.sqrt d * (Real.sqrt (L * Δ₀) + σ) / ε := by ring
  have hK₀_rpow : K₀ ^ (p / (p - 1)) ≤
      (16 * baseCp p) ^ (p / (p - 1)) * (d : ℝ) ^ (p / (2 * (p - 1))) *
        (Real.sqrt (L * Δ₀) + σ) ^ (p / (p - 1)) / ε ^ (p / (p - 1)) := by
    have h1 := Real.rpow_le_rpow hK₀_nn hK₀_dom (by positivity : 0 ≤ p / (p - 1))
    rw [Real.div_rpow (by positivity) hε0.le, Real.mul_rpow (by positivity) (by positivity),
      Real.mul_rpow (by positivity) (Real.sqrt_nonneg d), Real.sqrt_eq_rpow,
      ← Real.rpow_mul (Nat.cast_nonneg d),
      show (1 / 2 : ℝ) * (p / (p - 1)) = p / (2 * (p - 1)) by field_simp [hp_sub.ne']] at h1
    exact h1
  have hK₀_rpow_nn : 0 ≤ K₀ ^ (p / (p - 1)) := Real.rpow_nonneg hK₀_nn _
  have hlog_nn : 0 ≤ (4 * (5 + p / (2 * (p - 1))) *
      Real.log (K₀ ^ 2 * (5 + p / (2 * (p - 1))))) ^ (p / (2 * (p - 1))) :=
    Real.rpow_nonneg (mul_nonneg (by positivity) hlogK₀_nn) _
  have heps_pow : ε ^ (2 : ℝ) * ε ^ (p / (p - 1)) = ε ^ ((3 * p - 2) / (p - 1)) := by
    rw [← Real.rpow_add hε0]; congr 1; field_simp [hp_sub.ne']; ring
  refine hq_main.trans ?_
  calc 4 * lam * (96 * L * Δ₀ / ε ^ 2 + 3 / (d : ℝ) ^ 2) * K₀ ^ (p / (p - 1)) *
        (4 * (5 + p / (2 * (p - 1))) *
          Real.log (K₀ ^ 2 * (5 + p / (2 * (p - 1))))) ^ (p / (2 * (p - 1)))
      ≤ 4 * lam * (192 * L * Δ₀ / ε ^ 2) *
          ((16 * baseCp p) ^ (p / (p - 1)) * (d : ℝ) ^ (p / (2 * (p - 1))) *
            (Real.sqrt (L * Δ₀) + σ) ^ (p / (p - 1)) / ε ^ (p / (p - 1))) *
          (4 * (5 + p / (2 * (p - 1))) *
            Real.log (K₀ ^ 2 * (5 + p / (2 * (p - 1))))) ^ (p / (2 * (p - 1))) := by
        gcongr
    _ = 768 * lam * (16 * baseCp p) ^ (p / (p - 1)) *
          (4 * (5 + p / (2 * (p - 1))) *
            Real.log (K₀ ^ 2 * (5 + p / (2 * (p - 1))))) ^ (p / (2 * (p - 1))) *
          L * Δ₀ * (Real.sqrt (L * Δ₀) + σ) ^ (p / (p - 1)) *
          (d : ℝ) ^ (p / (2 * (p - 1))) / ε ^ ((3 * p - 2) / (p - 1)) := by
        rw [← Real.rpow_two ε, show ∀ A B C D : ℝ,
          4 * lam * (192 * L * Δ₀ / ε ^ (2 : ℝ)) * (A * B * C / ε ^ (p / (p - 1))) * D =
          768 * lam * A * D * L * Δ₀ * C * B / (ε ^ (2 : ℝ) * ε ^ (p / (p - 1))) by
            intro A B C D; ring,
          heps_pow]

/-- **Explicit query complexity of Base RSC-ZO** (`rem:complexity`, `rem:hp-shared-complexity`):
for `0 < μ ≤ ε / (8 * L * d)` and `M = ⌈log(T / δ) * logInvThreshold (2*(p-1)/p) K⌉₊` with
`K = max 1 (32 * C_p * d * S_μ / (4 * ε))`, we obtain `M ≥ log(T / δ)`, `1 ≤ M`,
`baseEta d M p L Δ̄₀ σ μ δ T ≤ ε / 4`, and explicit
`Õ(L Δ₀ (√(L Δ₀) + σ)^(p/(p-1)) d^(p/(2(p-1))) / ε^((3p-2)/(p-1)))` upper bounds on the total
query complexity `2 * M * T`. -/
theorem base_query_complexity_bound {d : ℕ} (hd : 1 ≤ d) {L p σ μ ε δ Δ₀ : ℝ}
    (hL : 0 < L) (hp1 : 1 < p) (hσ : 0 ≤ σ) (hΔ₀ : 0 ≤ Δ₀) (hε0 : 0 < ε)
    (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) (hμ0 : 0 < μ) (hμ : μ ≤ ε / (8 * L * d))
    (hεΔ : ε ^ 2 ≤ 32 * L * (Δ₀ + L * μ ^ 2 / 2)) :
    let Δbar₀ : ℝ := Δ₀ + L * μ ^ 2 / 2
    let T : ℕ := max 3 (Nat.ceil (32 * L * Δbar₀ / ε ^ 2))
    let lam : ℝ := Real.log ((T : ℝ) / δ)
    let r : ℝ := 2 * (p - 1) / p
    let K : ℝ := max 1 (32 * baseCp p * estScale d L Δbar₀ σ μ / (4 * ε))
    let M : ℕ := Nat.ceil (lam * logInvThreshold r K)
    let K₀ : ℝ := 8 * baseCp p * (Real.sqrt d * (Real.sqrt (L * Δ₀) + σ) / ε + 1 / 2)
    lam ≤ (M : ℝ) ∧ 1 ≤ M ∧ baseEta d M p L Δbar₀ σ μ δ T ≤ ε / 4 ∧
      (T : ℝ) ≤ 96 * L * Δ₀ / ε ^ 2 + 3 / (d : ℝ) ^ 2 ∧
      (2 * (M : ℝ) * (T : ℝ)) ≤
        4 * lam * (96 * L * Δ₀ / ε ^ 2 + 3 / (d : ℝ) ^ 2) *
          K₀ ^ (p / (p - 1)) *
          (4 * (5 + p / (2 * (p - 1))) *
            Real.log (K₀ ^ 2 * (5 + p / (2 * (p - 1))))) ^ (p / (2 * (p - 1))) ∧
      (ε ^ 2 ≤ 32 * L * Δ₀ → ε ≤ 2 * Real.sqrt d * (Real.sqrt (L * Δ₀) + σ) →
        (2 * (M : ℝ) * (T : ℝ)) ≤
          768 * lam * (16 * baseCp p) ^ (p / (p - 1)) *
            (4 * (5 + p / (2 * (p - 1))) *
              Real.log (K₀ ^ 2 * (5 + p / (2 * (p - 1))))) ^ (p / (2 * (p - 1))) *
            L * Δ₀ * (Real.sqrt (L * Δ₀) + σ) ^ (p / (p - 1)) *
            (d : ℝ) ^ (p / (2 * (p - 1))) / ε ^ ((3 * p - 2) / (p - 1))) := by
  intro Δbar₀ T lam r K M K₀
  obtain ⟨hM_ge, hM_ge1, hη_le, hT_le, hmain_ub, hlogK₀_nn⟩ :=
    base_complexity_main_ub hd hL hp1 hσ hΔ₀ hε0 hδ0 hδ1 hμ0 hμ hεΔ
  have hlam_nn : 0 ≤ lam := Real.log_nonneg ((one_le_div hδ0).mpr (by
    have hT3 : (3 : ℝ) ≤ (T : ℝ) := by exact_mod_cast le_max_left 3 _
    linarith))
  exact ⟨hM_ge, hM_ge1, hη_le, hT_le, hmain_ub, fun hdom₁ hdom₂ ↦
    base_complexity_dom_ub hd hL hp1 hσ hΔ₀ hε0 hlam_nn rfl hlogK₀_nn hmain_ub hdom₁ hdom₂⟩

/-- Finite-variance exponent specialization (`p = 2`) of `base_query_complexity_bound`
recovering the classical `Õ(L Δ₀ (√(L Δ₀) + σ)^2 d ε^(-4))` query complexity. -/
theorem base_query_complexity_p_two {d : ℕ} (hd : 1 ≤ d) {L σ μ ε δ Δ₀ : ℝ}
    (hL : 0 < L) (hσ : 0 ≤ σ) (hΔ₀ : 0 ≤ Δ₀) (hε0 : 0 < ε) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    (hμ0 : 0 < μ) (hμ : μ ≤ ε / (8 * L * d)) (hεΔ : ε ^ 2 ≤ 32 * L * Δ₀)
    (hdom : ε ≤ 2 * Real.sqrt d * (Real.sqrt (L * Δ₀) + σ)) :
    let Δbar₀ : ℝ := Δ₀ + L * μ ^ 2 / 2
    let T : ℕ := max 3 (Nat.ceil (32 * L * Δbar₀ / ε ^ 2))
    let lam : ℝ := Real.log ((T : ℝ) / δ)
    let K : ℝ := max 1 (32 * baseCp 2 * estScale d L Δbar₀ σ μ / (4 * ε))
    let M : ℕ := Nat.ceil (lam * logInvThreshold 1 K)
    let K₀ : ℝ := 8 * baseCp 2 * (Real.sqrt d * (Real.sqrt (L * Δ₀) + σ) / ε + 1 / 2)
    (2 * (M : ℝ) * (T : ℝ)) ≤
      768 * lam * (16 * baseCp 2) ^ 2 *
        (24 * Real.log (6 * K₀ ^ 2)) *
        L * Δ₀ * (Real.sqrt (L * Δ₀) + σ) ^ 2 * (d : ℝ) / ε ^ 4 := by
  intro Δbar₀ T lam K M K₀
  have hεΔ' : ε ^ 2 ≤ 32 * L * (Δ₀ + L * μ ^ 2 / 2) := hεΔ.trans (by
    linarith [mul_nonneg hL.le (div_nonneg (mul_nonneg hL.le (sq_nonneg μ)) zero_le_two)])
  have hq := (base_query_complexity_bound hd hL one_lt_two hσ hΔ₀ hε0 hδ0 hδ1
    hμ0 hμ hεΔ').2.2.2.2.2 hεΔ hdom
  norm_num at hq
  dsimp only [Δbar₀, T, lam, K, M, K₀] at hq ⊢
  push_cast at hq ⊢
  rwa [mul_comm _ (6 : ℝ)] at hq

end Remarks

end Papers.arxiv_2605_17394
