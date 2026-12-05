module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Clement Boateng Ampadu, "Derivative Type
   Mapping Theorem for the Interpolative Berinde Weak Contraction in Metric Spaces with
   Application", arXiv:2604.14157 (v1), https://arxiv.org/abs/2604.14157. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Topology.MetricSpace.Contracting

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.TangentCone.Real
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.MetricSpace.Bounded

/-!
# Definitions, Preliminaries, and Basic Properties (arXiv:2604.14157v1)

Formalizes Sections 1 and 2 definitions, Theorem 1.1 (Banach contraction principle), Definition 1.2
(interpolative Berinde weak operator), Definition 1.3 ($d$-bounded metric spaces via Mathlib's
`BoundedSpace` and `Metric.diam`), Definition 1.4 (contraction of the derivative type), Definition
2.1 (interpolative Berinde weak operator of the derivative type), Remark 2.2 (reduction to
Definition 1.2 for $\varphi(t) = t^2 / 2$), and sound structural lemmas (including fixed-point
existence for interpolative Berinde weak operators and nonnegativity of the right derivative at
$0$).

## Main declarations

- `Papers.«arxiv-2604.14157».thm_1_1_banach_contraction`: Theorem 1.1 (Banach contraction
  principle).
- `Papers.«arxiv-2604.14157».IsInterpolativeBerindeWeak`,
  `Papers.«arxiv-2604.14157».exists_fixedPt_tendsto_of_isInterpolativeBerindeWeak`,
  `Papers.«arxiv-2604.14157».exists_fixedPt_of_isInterpolativeBerindeWeak`: Definition 1.2 and
  fixed-point / Picard convergence theorems.
- `Papers.«arxiv-2604.14157».boundedSpace_iff_dist_bounded`,
  `Papers.«arxiv-2604.14157».boundedSpace_iff_bddAbove_dist`,
  `Papers.«arxiv-2604.14157».boundedSpace_iff_ediam_lt_top`: Definition 1.3 bridges to
  `BoundedSpace`, `BddAbove`, and `Metric.ediam`.
- `Papers.«arxiv-2604.14157».IsDerivativeKernel`,
  `Papers.«arxiv-2604.14157».IsDerivativeContraction`: Definition 1.4.
- `Papers.«arxiv-2604.14157».IsInterpolativeBerindeDerivative`: Definition 2.1.
- `Papers.«arxiv-2604.14157».isInterpolativeBerindeDerivativeWith_iff_weak_of_deriv_eq_id`,
  `Papers.«arxiv-2604.14157».isInterpolativeBerindeDerivativeWith_halfSqKernel_iff`,
  `Papers.«arxiv-2604.14157».isInterpolativeBerindeDerivative_halfSqKernel_iff`: Remark 2.2.
- `Papers.«arxiv-2604.14157».ShiftNat`, `Papers.«arxiv-2604.14157».shiftSucc`: complete,
  bounded, nonempty metric space on `ℕ` and its fixed-point-free successor self-map.

## Source correspondence

- Source: `Interpolative_Berind_Weak_of_the_Derivative_Type.tex`
  (`arXiv:2604.14157v1`).
- Theorem 1.1 (L103-L105): `thm_1_1_banach_contraction`.
- Definition 1.2 (L107-L109): `IsInterpolativeBerindeWeakWith`, `IsInterpolativeBerindeWeak`,
  `exists_fixedPt_tendsto_of_isInterpolativeBerindeWeak`,
  `exists_fixedPt_of_isInterpolativeBerindeWeak`.
- Definition 1.3 (L111-L112): `boundedSpace_iff_dist_bounded`, `boundedSpace_iff_bddAbove_dist`,
  `boundedSpace_iff_ediam_lt_top`, `dist_le_diam_univ`.
- Definition 1.4 (L114-L116): `IsDerivativeKernel`, `IsDerivativeContraction`.
- Definition 2.1 (L126-L128): `IsInterpolativeBerindeDerivativeWith`,
  `IsInterpolativeBerindeDerivative`.
- Remark 2.2 (L131-L133): `isInterpolativeBerindeDerivativeWith_iff_weak_of_deriv_eq_id`,
  `isInterpolativeBerindeDerivativeWith_halfSqKernel_iff`,
  `isInterpolativeBerindeDerivative_halfSqKernel_iff`.

## Formalization notes

- No divergences in the definitions and sound lemmas formalized in this module; see
  `Papers/arxiv-2604.14157/README.md` (`## Formalization Notes`) for Theorem 1.5, Theorem 2.3,
  Example 2.4, and Section 3 notes.
-/

public section

namespace Papers.arxiv_2604_14157

open Filter Function Metric Set
open scoped Topology

/-! ### Section 1: Preliminaries -/

/-- Banach contraction principle: a strict `k`-contraction (`0 ≤ k < 1`) on a nonempty complete
metric space admits a unique fixed point. -/
theorem thm_1_1_banach_contraction {X : Type*} [MetricSpace X] [CompleteSpace X] [Nonempty X]
    {T : X → X} {k : ℝ} (hk0 : 0 ≤ k) (hk1 : k < 1)
    (hT : ∀ x y : X, dist (T x) (T y) ≤ k * dist x y) :
    ∃! x : X, IsFixedPt T x := by
  let K : NNReal := ⟨k, hk0⟩
  have hK : K < 1 := NNReal.coe_lt_coe.mp hk1
  have hLip : LipschitzWith K T := LipschitzWith.of_dist_le_mul fun x y ↦ hT x y
  have hc : ContractingWith K T := ⟨hK, hLip⟩
  refine ⟨hc.fixedPoint T, hc.fixedPoint_isFixedPt, fun y hy ↦ ?_⟩
  exact hc.fixedPoint_unique hy

/-- Parameterized interpolative Berinde weak contraction condition with parameters `lam ∈ [0, 1)`
and `alpha ∈ (0, 1)`: for all non-fixed points `x, y` (`¬ IsFixedPt T x`, `¬ IsFixedPt T y`),
`dist (T x) (T y) ≤ lam * (dist x y)^alpha * (dist x (T x))^(1 - alpha)`. -/
def IsInterpolativeBerindeWeakWith {X : Type*} [PseudoMetricSpace X]
    (lam alpha : ℝ) (T : X → X) : Prop :=
  lam ∈ Ico (0 : ℝ) 1 ∧ alpha ∈ Ioo (0 : ℝ) 1 ∧
    ∀ x y : X, ¬ IsFixedPt T x → ¬ IsFixedPt T y →
      dist (T x) (T y) ≤ lam * dist x y ^ alpha * dist x (T x) ^ (1 - alpha)

/-- Unfolding identity for `IsInterpolativeBerindeWeakWith`. -/
lemma isInterpolativeBerindeWeakWith_def {X : Type*} [PseudoMetricSpace X]
    (lam alpha : ℝ) (T : X → X) :
    IsInterpolativeBerindeWeakWith lam alpha T =
      (lam ∈ Ico (0 : ℝ) 1 ∧ alpha ∈ Ioo (0 : ℝ) 1 ∧
        ∀ x y : X, ¬ IsFixedPt T x → ¬ IsFixedPt T y →
          dist (T x) (T y) ≤ lam * dist x y ^ alpha * dist x (T x) ^ (1 - alpha)) := by
  unfold IsInterpolativeBerindeWeakWith; rfl

/-- Unfolding characterization for `IsInterpolativeBerindeWeakWith`. -/
@[simp, grind =]
lemma isInterpolativeBerindeWeakWith_iff {X : Type*} [PseudoMetricSpace X]
    {lam alpha : ℝ} {T : X → X} :
    IsInterpolativeBerindeWeakWith lam alpha T ↔
      lam ∈ Ico (0 : ℝ) 1 ∧ alpha ∈ Ioo (0 : ℝ) 1 ∧
        ∀ x y : X, ¬ IsFixedPt T x → ¬ IsFixedPt T y →
          dist (T x) (T y) ≤ lam * dist x y ^ alpha * dist x (T x) ^ (1 - alpha) := by
  rw [isInterpolativeBerindeWeakWith_def]

/-- A self-map `T` on a pseudometric space is an interpolative Berinde weak operator if there
exist `lam ∈ [0, 1)` and `alpha ∈ (0, 1)` satisfying `IsInterpolativeBerindeWeakWith lam alpha T`.
-/
def IsInterpolativeBerindeWeak {X : Type*} [PseudoMetricSpace X] (T : X → X) : Prop :=
  ∃ lam alpha : ℝ, IsInterpolativeBerindeWeakWith lam alpha T

/-- Unfolding identity for `IsInterpolativeBerindeWeak`. -/
lemma isInterpolativeBerindeWeak_def {X : Type*} [PseudoMetricSpace X] (T : X → X) :
    IsInterpolativeBerindeWeak T = ∃ lam alpha : ℝ, IsInterpolativeBerindeWeakWith lam alpha T := by
  unfold IsInterpolativeBerindeWeak; rfl

/-- Unfolding characterization for `IsInterpolativeBerindeWeak`. -/
@[simp, grind =]
lemma isInterpolativeBerindeWeak_iff {X : Type*} [PseudoMetricSpace X] {T : X → X} :
    IsInterpolativeBerindeWeak T ↔ ∃ lam alpha : ℝ, IsInterpolativeBerindeWeakWith lam alpha T := by
  rw [isInterpolativeBerindeWeak_def]

/-- For any interpolative Berinde weak operator `T` on a complete metric space and any initial
point `x₀`, the Picard orbit `(T^[n] x₀)` converges to a fixed point `z` of `T`. -/
theorem exists_fixedPt_tendsto_of_isInterpolativeBerindeWeak {X : Type*} [MetricSpace X]
    [CompleteSpace X] {T : X → X} (hT : IsInterpolativeBerindeWeak T) (x₀ : X) :
    ∃ z : X, IsFixedPt T z ∧ Tendsto (fun n ↦ T^[n] x₀) atTop (𝓝 z) := by
  by_cases hex : ∃ N : ℕ, IsFixedPt T (T^[N] x₀)
  · obtain ⟨N, hN⟩ := hex
    refine ⟨T^[N] x₀, hN, ?_⟩
    refine tendsto_atTop_of_eventually_const (i₀ := N) fun n hn ↦ ?_
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn
    rw [Nat.add_comm, Function.iterate_add_apply]
    exact hN.iterate k
  · push Not at hex
    rw [isInterpolativeBerindeWeak_iff] at hT
    rcases hT with ⟨lam, alpha, h⟩
    rw [isInterpolativeBerindeWeakWith_iff] at h
    rcases h with ⟨hlam, halpha, hineq⟩
    have hlam0 : 0 ≤ lam := hlam.1
    have hlam1 : lam < 1 := hlam.2
    have halpha0 : 0 < alpha := halpha.1
    have hstep : ∀ n : ℕ,
        dist (T^[n + 1] x₀) (T^[n + 2] x₀) ≤ lam * dist (T^[n] x₀) (T^[n + 1] x₀) := by
      intro n
      have h1 := hineq (T^[n] x₀) (T^[n + 1] x₀) (hex n) (hex (n + 1))
      rw [← Function.iterate_succ_apply' T n x₀, ← Function.iterate_succ_apply' T (n + 1) x₀] at h1
      have hnn : 0 ≤ dist (T^[n] x₀) (T^[n + 1] x₀) := dist_nonneg
      have hrpow : dist (T^[n] x₀) (T^[n + 1] x₀) ^ alpha *
          dist (T^[n] x₀) (T^[n + 1] x₀) ^ (1 - alpha) = dist (T^[n] x₀) (T^[n + 1] x₀) := by
        rw [← Real.rpow_add' hnn (by linarith : alpha + (1 - alpha) ≠ 0)]
        simp
      calc dist (T^[n + 1] x₀) (T^[n + 2] x₀)
          ≤ lam * dist (T^[n] x₀) (T^[n + 1] x₀) ^ alpha *
              dist (T^[n] x₀) (T^[n + 1] x₀) ^ (1 - alpha) := h1
        _ = lam * (dist (T^[n] x₀) (T^[n + 1] x₀) ^ alpha *
              dist (T^[n] x₀) (T^[n + 1] x₀) ^ (1 - alpha)) := mul_assoc _ _ _
        _ = lam * dist (T^[n] x₀) (T^[n + 1] x₀) := by rw [hrpow]
    have hiter : ∀ n : ℕ, dist (T^[n] x₀) (T^[n + 1] x₀) ≤ dist x₀ (T x₀) * lam ^ n := by
      intro n
      induction n with
      | zero => simp
      | succ n ih =>
        calc dist (T^[n + 1] x₀) (T^[n + 2] x₀)
            ≤ lam * dist (T^[n] x₀) (T^[n + 1] x₀) := hstep n
          _ ≤ lam * (dist x₀ (T x₀) * lam ^ n) := mul_le_mul_of_nonneg_left ih hlam0
          _ = dist x₀ (T x₀) * lam ^ (n + 1) := by ring
    have hcauchy : CauchySeq (fun n ↦ T^[n] x₀) :=
      cauchySeq_of_le_geometric lam (dist x₀ (T x₀)) hlam1 fun n ↦ by
        simpa [Function.iterate_succ_apply'] using hiter n
    obtain ⟨z, hz⟩ := CompleteSpace.complete hcauchy
    have hfix : IsFixedPt T z := by
      by_contra hnotz
      have hlim_dist : Tendsto (fun n ↦ dist z (T^[n] x₀)) atTop (𝓝 0) := by
        simpa [dist_comm] using tendsto_iff_dist_tendsto_zero.mp hz
      have hz1 : Tendsto (fun n ↦ T^[n + 1] x₀) atTop (𝓝 z) :=
        Tendsto.comp hz (tendsto_add_atTop_nat 1)
      have hlim_T : Tendsto (fun n ↦ dist (T z) (T^[n + 1] x₀)) atTop (𝓝 (dist (T z) z)) :=
        tendsto_const_nhds.dist hz1
      have hbound : ∀ n : ℕ,
          dist (T z) (T^[n + 1] x₀) ≤
            lam * dist z (T^[n] x₀) ^ alpha * dist z (T z) ^ (1 - alpha) := by
        intro n
        rw [Function.iterate_succ_apply']
        exact hineq z (T^[n] x₀) hnotz (hex n)
      have hrhs : Tendsto
          (fun n ↦ lam * dist z (T^[n] x₀) ^ alpha * dist z (T z) ^ (1 - alpha))
          atTop (𝓝 0) := by
        have hpow : Tendsto (fun n ↦ dist z (T^[n] x₀) ^ alpha) atTop (𝓝 ((0 : ℝ) ^ alpha)) :=
          (continuous_id.rpow_const fun _ ↦ Or.inr halpha0.le).continuousAt.tendsto.comp hlim_dist
        rw [Real.zero_rpow halpha0.ne'] at hpow
        simpa using (tendsto_const_nhds.mul hpow).mul tendsto_const_nhds
      have hle0 : dist (T z) z ≤ 0 := le_of_tendsto_of_tendsto' hlim_T hrhs hbound
      exact hnotz (dist_le_zero.mp hle0)
    exact ⟨z, hfix, hz⟩

/-- Fixed-point existence for interpolative Berinde weak operators on a nonempty complete metric
space (uniqueness does not hold in general). -/
theorem exists_fixedPt_of_isInterpolativeBerindeWeak {X : Type*} [MetricSpace X] [CompleteSpace X]
    [Nonempty X] {T : X → X} (hT : IsInterpolativeBerindeWeak T) :
    ∃ x : X, IsFixedPt T x :=
  let ⟨z, hz, _⟩ := exists_fixedPt_tendsto_of_isInterpolativeBerindeWeak hT (Classical.arbitrary X)
  ⟨z, hz⟩

/-- A pseudometric space satisfies Mathlib's `BoundedSpace` class if and only if its pairwise
distances have a uniform upper bound. -/
theorem boundedSpace_iff_dist_bounded {X : Type*} [PseudoMetricSpace X] :
    BoundedSpace X ↔ ∃ C : ℝ, ∀ x y : X, dist x y ≤ C :=
  Metric.boundedSpace_iff

/-- A pseudometric space satisfies `BoundedSpace` if and only if the set of all pairwise
distances `{r : ℝ | ∃ x y : X, dist x y = r}` is bounded above. -/
theorem boundedSpace_iff_bddAbove_dist {X : Type*} [PseudoMetricSpace X] :
    BoundedSpace X ↔ BddAbove {r : ℝ | ∃ x y : X, dist x y = r} := by
  rw [Metric.boundedSpace_iff]
  constructor
  · rintro ⟨C, hC⟩
    exact ⟨C, by rintro r ⟨x, y, rfl⟩; exact hC x y⟩
  · rintro ⟨C, hC⟩
    exact ⟨C, fun x y ↦ hC ⟨x, y, rfl⟩⟩

/-- A pseudometric space satisfies `BoundedSpace` if and only if the extended diameter of
`Set.univ` is strictly less than `⊤`. -/
theorem boundedSpace_iff_ediam_lt_top {X : Type*} [PseudoMetricSpace X] :
    BoundedSpace X ↔ Metric.ediam (Set.univ : Set X) < ⊤ := by
  rw [← Bornology.isBounded_univ, Metric.isBounded_iff_ediam_ne_top, lt_top_iff_ne_top]

/-- In a `d`-bounded space, every pairwise distance is bounded by the global diameter
`Metric.diam Set.univ`. -/
theorem dist_le_diam_univ {X : Type*} [PseudoMetricSpace X] [BoundedSpace X] (x y : X) :
    dist x y ≤ Metric.diam (Set.univ : Set X) :=
  Metric.dist_le_diam_of_mem (Bornology.isBounded_univ.mpr inferInstance) (mem_univ x) (mem_univ y)

/-- Derivative kernel predicate: `φ` maps `[0, ∞)` into `[0, ∞)`, is differentiable within
`[0, ∞)` on `[0, ∞)`, and has strictly positive right derivative `derivWithin φ (Ici 0) ε > 0`
for every `ε > 0`. -/
def IsDerivativeKernel (φ : ℝ → ℝ) : Prop :=
  MapsTo φ (Ici 0) (Ici 0) ∧
    DifferentiableOn ℝ φ (Ici 0) ∧
    ∀ ε : ℝ, 0 < ε → 0 < derivWithin φ (Ici 0) ε

/-- Unfolding identity for `IsDerivativeKernel`. -/
lemma isDerivativeKernel_def (φ : ℝ → ℝ) :
    IsDerivativeKernel φ =
      (MapsTo φ (Ici 0) (Ici 0) ∧
        DifferentiableOn ℝ φ (Ici 0) ∧
        ∀ ε : ℝ, 0 < ε → 0 < derivWithin φ (Ici 0) ε) := by
  unfold IsDerivativeKernel; rfl

/-- Unfolding characterization for `IsDerivativeKernel`. -/
@[simp, grind =]
lemma isDerivativeKernel_iff {φ : ℝ → ℝ} :
    IsDerivativeKernel φ ↔
      MapsTo φ (Ici 0) (Ici 0) ∧
        DifferentiableOn ℝ φ (Ici 0) ∧
        ∀ ε : ℝ, 0 < ε → 0 < derivWithin φ (Ici 0) ε := by
  rw [isDerivativeKernel_def]

/-- Every `IsDerivativeKernel φ` maps `[0, ∞)` into `[0, ∞)`. -/
theorem IsDerivativeKernel.mapsTo {φ : ℝ → ℝ} (hφ : IsDerivativeKernel φ) :
    MapsTo φ (Ici 0) (Ici 0) :=
  (isDerivativeKernel_iff.mp hφ).1

/-- Every `IsDerivativeKernel φ` is differentiable within `[0, ∞)` on `[0, ∞)`. -/
theorem IsDerivativeKernel.differentiableOn {φ : ℝ → ℝ} (hφ : IsDerivativeKernel φ) :
    DifferentiableOn ℝ φ (Ici 0) :=
  (isDerivativeKernel_iff.mp hφ).2.1

/-- Every `IsDerivativeKernel φ` is differentiable within `[0, ∞)` at `0`. -/
theorem IsDerivativeKernel.differentiableWithinAt_zero {φ : ℝ → ℝ} (hφ : IsDerivativeKernel φ) :
    DifferentiableWithinAt ℝ φ (Ici 0) 0 :=
  hφ.differentiableOn 0 self_mem_Ici

/-- On `(0, ∞)`, `IsDerivativeKernel φ` implies `φ` is differentiable at every `ε > 0` and
`0 < deriv φ ε`. -/
theorem IsDerivativeKernel.pos_deriv_of_pos {φ : ℝ → ℝ} (hφ : IsDerivativeKernel φ)
    {ε : ℝ} (hε : 0 < ε) : 0 < deriv φ ε := by
  rw [isDerivativeKernel_iff] at hφ
  have h1 := hφ.2.2 ε hε
  have hmem : Ici (0 : ℝ) ∈ 𝓝 ε := Ici_mem_nhds hε
  rwa [derivWithin_of_mem_nhds hmem] at h1

/-- Every `IsDerivativeKernel φ` is differentiable at every `ε > 0`. -/
theorem IsDerivativeKernel.differentiableAt_of_pos {φ : ℝ → ℝ} (hφ : IsDerivativeKernel φ)
    {ε : ℝ} (hε : 0 < ε) : DifferentiableAt ℝ φ ε :=
  (hφ.differentiableOn ε hε.le).differentiableAt (Ici_mem_nhds hε)

/-- Every `IsDerivativeKernel φ` satisfies `0 ≤ derivWithin φ (Ici 0) 0` by differentiability
within `[0, ∞)` at `0`, the mean value theorem, and positivity of `deriv φ` on `(0, ∞)`. -/
theorem IsDerivativeKernel.derivWithin_zero_nonneg {φ : ℝ → ℝ} (hφ : IsDerivativeKernel φ) :
    0 ≤ derivWithin φ (Ici 0) 0 := by
  have hd := hφ.differentiableWithinAt_zero
  have hcont : ContinuousOn φ (Icc 0 1) :=
    hφ.differentiableOn.continuousOn.mono Icc_subset_Ici_self
  have hdiff : ∀ x ∈ Ioo (0 : ℝ) 1, DifferentiableAt ℝ φ x :=
    fun x hx ↦ hφ.differentiableAt_of_pos hx.1
  have hslope : ∀ t ∈ Ioo (0 : ℝ) 1, 0 < (φ t - φ 0) / t := by
    intro t ht
    obtain ⟨c, hc, hce⟩ := exists_hasDerivAt_eq_slope φ (fun x ↦ deriv φ x) ht.1
      (hcont.mono (Icc_subset_Icc_right ht.2.le))
      fun x hx ↦ (hdiff x ⟨hx.1, hx.2.trans ht.2⟩).hasDerivAt
    have hcpos := hφ.pos_deriv_of_pos hc.1
    rw [hce] at hcpos
    simpa using hcpos
  have hhas := hd.hasDerivWithinAt
  rw [hasDerivWithinAt_iff_tendsto_slope] at hhas
  have hhas' : Tendsto (slope φ 0) (𝓝[>] (0 : ℝ)) (𝓝 (derivWithin φ (Ici 0) 0)) :=
    hhas.mono_left (nhdsWithin_mono 0 fun x hx ↦ ⟨hx.le, hx.ne'⟩)
  have hmem : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 ≤ slope φ 0 t := by
    rw [eventually_nhdsWithin_iff]
    refine Filter.Eventually.mono (Iio_mem_nhds zero_lt_one) ?_
    intro t ht ht0
    have hs := (hslope t ⟨ht0, ht⟩).le
    simpa [slope, sub_zero, div_eq_inv_mul, mul_comm] using hs
  exact ge_of_tendsto hhas' hmem

/-- Contraction of the derivative type: `φ` is a derivative kernel and there exists `k ∈ [0, 1)`
such that `derivWithin φ (Ici 0) (dist (T x) (T y)) ≤ k * derivWithin φ (Ici 0) (dist x y)` for
all `x, y`. -/
def IsDerivativeContraction {X : Type*} [PseudoMetricSpace X]
    (φ : ℝ → ℝ) (T : X → X) : Prop :=
  IsDerivativeKernel φ ∧
    ∃ k ∈ Ico (0 : ℝ) 1, ∀ x y : X,
      derivWithin φ (Ici 0) (dist (T x) (T y)) ≤ k * derivWithin φ (Ici 0) (dist x y)

/-- Unfolding identity for `IsDerivativeContraction`. -/
lemma isDerivativeContraction_def {X : Type*} [PseudoMetricSpace X] (φ : ℝ → ℝ) (T : X → X) :
    IsDerivativeContraction φ T =
      (IsDerivativeKernel φ ∧ ∃ k ∈ Ico (0 : ℝ) 1, ∀ x y : X,
        derivWithin φ (Ici 0) (dist (T x) (T y)) ≤ k * derivWithin φ (Ici 0) (dist x y)) := by
  unfold IsDerivativeContraction; rfl

/-- Unfolding characterization for `IsDerivativeContraction`. -/
@[simp, grind =]
lemma isDerivativeContraction_iff {X : Type*} [PseudoMetricSpace X]
    {φ : ℝ → ℝ} {T : X → X} :
    IsDerivativeContraction φ T ↔
      IsDerivativeKernel φ ∧ ∃ k ∈ Ico (0 : ℝ) 1, ∀ x y : X,
        derivWithin φ (Ici 0) (dist (T x) (T y)) ≤ k * derivWithin φ (Ici 0) (dist x y) := by
  rw [isDerivativeContraction_def]

/-- Any derivative contraction on a nonempty space forces `derivWithin φ (Ici 0) 0 = 0`. -/
theorem IsDerivativeContraction.derivWithin_zero_eq_zero {X : Type*} [PseudoMetricSpace X]
    [Nonempty X] {φ : ℝ → ℝ} {T : X → X} (hT : IsDerivativeContraction φ T) :
    derivWithin φ (Ici 0) 0 = 0 := by
  rw [isDerivativeContraction_iff] at hT
  obtain ⟨hφ, k, hk, hineq⟩ := hT
  have hnn := hφ.derivWithin_zero_nonneg
  let x : X := Classical.arbitrary X
  have hxx := hineq x x
  simp only [dist_self] at hxx
  nlinarith [hk.2]

/-- Any derivative contraction on a metric space has at most one fixed point. -/
theorem IsDerivativeContraction.eq_of_isFixedPt {X : Type*} [MetricSpace X]
    {φ : ℝ → ℝ} {T : X → X} (hT : IsDerivativeContraction φ T)
    {p q : X} (hp : IsFixedPt T p) (hq : IsFixedPt T q) : p = q := by
  rw [isDerivativeContraction_iff] at hT
  obtain ⟨hφ, k, hk, hineq⟩ := hT
  by_contra hne
  have hpos : 0 < dist p q := dist_pos.mpr hne
  rw [isDerivativeKernel_iff] at hφ
  have hdpos : 0 < derivWithin φ (Ici 0) (dist p q) := hφ.2.2 (dist p q) hpos
  have hle := hineq p q
  rw [hp.eq, hq.eq] at hle
  nlinarith [hk.2]

/-! ### Section 2: Interpolative Berinde Weak Operator of the Derivative Type -/

/-- Parameterized interpolative Berinde weak contraction condition of the derivative type with
kernel `φ` and constants `lam ∈ [0, 1)`, `alpha ∈ (0, 1)`, quantified over all non-fixed points
`x, y`. -/
def IsInterpolativeBerindeDerivativeWith {X : Type*} [PseudoMetricSpace X]
    (φ : ℝ → ℝ) (lam alpha : ℝ) (T : X → X) : Prop :=
  IsDerivativeKernel φ ∧ lam ∈ Ico (0 : ℝ) 1 ∧ alpha ∈ Ioo (0 : ℝ) 1 ∧
    ∀ x y : X, ¬ IsFixedPt T x → ¬ IsFixedPt T y →
      derivWithin φ (Ici 0) (dist (T x) (T y)) ≤
        lam * (derivWithin φ (Ici 0) (dist x y)) ^ alpha *
          (derivWithin φ (Ici 0) (dist x (T x))) ^ (1 - alpha)

/-- Unfolding identity for `IsInterpolativeBerindeDerivativeWith`. -/
lemma isInterpolativeBerindeDerivativeWith_def {X : Type*} [PseudoMetricSpace X]
    (φ : ℝ → ℝ) (lam alpha : ℝ) (T : X → X) :
    IsInterpolativeBerindeDerivativeWith φ lam alpha T =
      (IsDerivativeKernel φ ∧ lam ∈ Ico (0 : ℝ) 1 ∧ alpha ∈ Ioo (0 : ℝ) 1 ∧
        ∀ x y : X, ¬ IsFixedPt T x → ¬ IsFixedPt T y →
          derivWithin φ (Ici 0) (dist (T x) (T y)) ≤
            lam * (derivWithin φ (Ici 0) (dist x y)) ^ alpha *
              (derivWithin φ (Ici 0) (dist x (T x))) ^ (1 - alpha)) := by
  unfold IsInterpolativeBerindeDerivativeWith; rfl

/-- Unfolding characterization for `IsInterpolativeBerindeDerivativeWith`. -/
@[simp, grind =]
lemma isInterpolativeBerindeDerivativeWith_iff {X : Type*} [PseudoMetricSpace X]
    {φ : ℝ → ℝ} {lam alpha : ℝ} {T : X → X} :
    IsInterpolativeBerindeDerivativeWith φ lam alpha T ↔
      IsDerivativeKernel φ ∧ lam ∈ Ico (0 : ℝ) 1 ∧ alpha ∈ Ioo (0 : ℝ) 1 ∧
        ∀ x y : X, ¬ IsFixedPt T x → ¬ IsFixedPt T y →
          derivWithin φ (Ici 0) (dist (T x) (T y)) ≤
            lam * (derivWithin φ (Ici 0) (dist x y)) ^ alpha *
              (derivWithin φ (Ici 0) (dist x (T x))) ^ (1 - alpha) := by
  rw [isInterpolativeBerindeDerivativeWith_def]

/-- A self-map `T` is an interpolative Berinde weak operator of the derivative type with kernel `φ`
if there exist `lam ∈ [0, 1)` and `alpha ∈ (0, 1)` satisfying
`IsInterpolativeBerindeDerivativeWith φ lam alpha T`. -/
def IsInterpolativeBerindeDerivative {X : Type*} [PseudoMetricSpace X]
    (φ : ℝ → ℝ) (T : X → X) : Prop :=
  ∃ lam alpha : ℝ, IsInterpolativeBerindeDerivativeWith φ lam alpha T

/-- Unfolding identity for `IsInterpolativeBerindeDerivative`. -/
lemma isInterpolativeBerindeDerivative_def {X : Type*} [PseudoMetricSpace X]
    (φ : ℝ → ℝ) (T : X → X) :
    IsInterpolativeBerindeDerivative φ T =
      ∃ lam alpha : ℝ, IsInterpolativeBerindeDerivativeWith φ lam alpha T := by
  unfold IsInterpolativeBerindeDerivative; rfl

/-- Unfolding characterization for `IsInterpolativeBerindeDerivative`. -/
@[simp, grind =]
lemma isInterpolativeBerindeDerivative_iff {X : Type*} [PseudoMetricSpace X]
    {φ : ℝ → ℝ} {T : X → X} :
    IsInterpolativeBerindeDerivative φ T ↔
      ∃ lam alpha : ℝ, IsInterpolativeBerindeDerivativeWith φ lam alpha T := by
  rw [isInterpolativeBerindeDerivative_def]

/-- Canonical quadratic kernel `t ↦ t^2 / 2` whose derivative on `[0, ∞)` is `t ↦ t`. -/
noncomputable def halfSqKernel (t : ℝ) : ℝ := t ^ 2 / 2

/-- Unfolding identity for `halfSqKernel`. -/
lemma halfSqKernel_def : halfSqKernel = fun t : ℝ ↦ t ^ 2 / 2 := by
  unfold halfSqKernel; rfl

/-- Evaluation lemma for `halfSqKernel`. -/
@[simp, grind =]
lemma halfSqKernel_apply (t : ℝ) : halfSqKernel t = t ^ 2 / 2 := by
  rw [halfSqKernel_def]

/-- On `[0, ∞)`, `derivWithin halfSqKernel (Ici 0) t = t` whenever `0 ≤ t`. -/
@[simp]
theorem derivWithin_halfSqKernel {t : ℝ} (ht : 0 ≤ t) :
    derivWithin halfSqKernel (Ici 0) t = t := by
  have hd : HasDerivAt halfSqKernel t t := by
    rw [halfSqKernel_def]
    have h := (hasDerivAt_pow 2 t).div_const 2
    convert h using 1
    ring
  exact hd.hasDerivWithinAt.derivWithin (uniqueDiffOn_Ici 0 t ht)

/-- `halfSqKernel` is a valid derivative kernel (`IsDerivativeKernel`). -/
theorem isDerivativeKernel_halfSqKernel : IsDerivativeKernel halfSqKernel := by
  rw [isDerivativeKernel_iff]
  refine ⟨fun t _ ↦ ?_, ?_, fun ε hε ↦ ?_⟩
  · change 0 ≤ halfSqKernel t
    rw [halfSqKernel_apply]
    positivity
  · rw [halfSqKernel_def]
    exact ((differentiable_pow 2).div_const 2).differentiableOn
  · rwa [derivWithin_halfSqKernel hε.le]

/-- Whenever `φ` maps `[0, ∞)` into `[0, ∞)`, is differentiable on `[0, ∞)`, and satisfies
`derivWithin φ (Ici 0) t = t` for all `t ≥ 0`, `IsInterpolativeBerindeDerivativeWith φ lam alpha T`
reduces directly to `IsInterpolativeBerindeWeakWith lam alpha T`. -/
theorem isInterpolativeBerindeDerivativeWith_iff_weak_of_deriv_eq_id {X : Type*}
    [PseudoMetricSpace X] {φ : ℝ → ℝ} (hmaps : MapsTo φ (Ici 0) (Ici 0))
    (hdiff : DifferentiableOn ℝ φ (Ici 0))
    (hderiv : ∀ t : ℝ, 0 ≤ t → derivWithin φ (Ici 0) t = t)
    {lam alpha : ℝ} {T : X → X} :
    IsInterpolativeBerindeDerivativeWith φ lam alpha T ↔
      IsInterpolativeBerindeWeakWith lam alpha T := by
  have hker : IsDerivativeKernel φ := by
    rw [isDerivativeKernel_iff]
    refine ⟨hmaps, hdiff, fun ε hε ↦ ?_⟩
    rw [hderiv ε hε.le]
    exact hε
  simp only [isInterpolativeBerindeDerivativeWith_iff, isInterpolativeBerindeWeakWith_iff,
    hker, true_and]
  constructor
  · rintro ⟨hlam, halpha, hineq⟩
    refine ⟨hlam, halpha, fun x y hx hy ↦ ?_⟩
    have h := hineq x y hx hy
    rwa [hderiv _ dist_nonneg, hderiv _ dist_nonneg, hderiv _ dist_nonneg] at h
  · rintro ⟨hlam, halpha, hineq⟩
    refine ⟨hlam, halpha, fun x y hx hy ↦ ?_⟩
    have h := hineq x y hx hy
    rwa [hderiv _ dist_nonneg, hderiv _ dist_nonneg, hderiv _ dist_nonneg]

/-- With the quadratic kernel `halfSqKernel` (`φ(t) = t^2 / 2`),
`IsInterpolativeBerindeDerivativeWith halfSqKernel lam alpha T` is equivalent to
`IsInterpolativeBerindeWeakWith lam alpha T`. -/
theorem isInterpolativeBerindeDerivativeWith_halfSqKernel_iff {X : Type*} [PseudoMetricSpace X]
    {lam alpha : ℝ} {T : X → X} :
    IsInterpolativeBerindeDerivativeWith halfSqKernel lam alpha T ↔
      IsInterpolativeBerindeWeakWith lam alpha T :=
  isInterpolativeBerindeDerivativeWith_iff_weak_of_deriv_eq_id
    isDerivativeKernel_halfSqKernel.mapsTo
    isDerivativeKernel_halfSqKernel.differentiableOn
    fun _ ht ↦ derivWithin_halfSqKernel ht

/-- With the quadratic kernel `halfSqKernel` (`φ(t) = t^2 / 2`),
`IsInterpolativeBerindeDerivative halfSqKernel T` is equivalent to
`IsInterpolativeBerindeWeak T`. -/
theorem isInterpolativeBerindeDerivative_halfSqKernel_iff {X : Type*} [PseudoMetricSpace X]
    {T : X → X} :
    IsInterpolativeBerindeDerivative halfSqKernel T ↔ IsInterpolativeBerindeWeak T := by
  simp only [isInterpolativeBerindeDerivative_iff, isInterpolativeBerindeWeak_iff,
    isInterpolativeBerindeDerivativeWith_halfSqKernel_iff]

/-! ### Counterexample Metric Space ShiftNat -/

private noncomputable def seqPt (r : ℕ) : ℝ := (1 / 2 : ℝ) + (1 / 2 : ℝ) ^ (r + 1)

private lemma seqPt_def (r : ℕ) : seqPt r = (1 / 2 : ℝ) + (1 / 2 : ℝ) ^ (r + 1) := by
  unfold seqPt; rfl

private lemma seqPt_apply (r : ℕ) : seqPt r = (1 / 2 : ℝ) + (1 / 2 : ℝ) ^ (r + 1) := by
  rw [seqPt_def]

private lemma one_half_lt_seqPt (r : ℕ) : (1 / 2 : ℝ) < seqPt r := by
  rw [seqPt_apply]
  have hp : (0 : ℝ) < (1 / 2 : ℝ) ^ (r + 1) := by positivity
  linarith

private lemma seqPt_le_one (r : ℕ) : seqPt r ≤ 1 := by
  rw [seqPt_apply]
  have hp : (1 / 2 : ℝ) ^ (r + 1) ≤ (1 / 2 : ℝ) ^ 1 :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
  linarith

/-- Metric distance function on `ℕ` assigning `0` on the diagonal and `1 / 2 + 2^(-(max m n + 1))`
off the diagonal. -/
noncomputable def shiftDistFun (m n : ℕ) : ℝ :=
  if m = n then 0 else seqPt (max m n)

/-- Unfolding identity for `shiftDistFun`. -/
lemma shiftDistFun_def (m n : ℕ) :
    shiftDistFun m n = if m = n then 0 else (1 / 2 : ℝ) + (1 / 2 : ℝ) ^ (max m n + 1) := by
  unfold shiftDistFun seqPt; rfl

/-- Distance from an index to itself under `shiftDistFun` is `0`. -/
@[simp]
lemma shiftDistFun_self (m : ℕ) : shiftDistFun m m = 0 := by
  rw [shiftDistFun_def]
  simp

/-- Distance between distinct indices under `shiftDistFun`. -/
lemma shiftDistFun_of_ne {m n : ℕ} (h : m ≠ n) :
    shiftDistFun m n = (1 / 2 : ℝ) + (1 / 2 : ℝ) ^ (max m n + 1) := by
  rw [shiftDistFun_def]
  split_ifs with heq
  · exact absurd heq h
  · rfl

private lemma shiftDistFun_of_ne_seqPt {m n : ℕ} (h : m ≠ n) :
    shiftDistFun m n = seqPt (max m n) := by
  unfold shiftDistFun
  split_ifs with heq
  · exact absurd heq h
  · rfl

private lemma shiftDistFun_comm (m n : ℕ) : shiftDistFun m n = shiftDistFun n m := by
  by_cases h : m = n
  · subst h; rfl
  · rw [shiftDistFun_of_ne_seqPt h, shiftDistFun_of_ne_seqPt (Ne.symm h), max_comm]

private lemma shiftDistFun_nonneg (m n : ℕ) : 0 ≤ shiftDistFun m n := by
  by_cases h : m = n
  · subst h; rw [shiftDistFun_self]
  · rw [shiftDistFun_of_ne_seqPt h]
    linarith [one_half_lt_seqPt (max m n)]

private lemma shiftDistFun_le_one (m n : ℕ) : shiftDistFun m n ≤ 1 := by
  by_cases h : m = n
  · subst h; rw [shiftDistFun_self]; norm_num
  · rw [shiftDistFun_of_ne_seqPt h]
    exact seqPt_le_one (max m n)

private lemma eq_of_shiftDistFun_eq_zero {m n : ℕ} (h : shiftDistFun m n = 0) : m = n := by
  by_contra hne
  rw [shiftDistFun_of_ne_seqPt hne] at h
  linarith [one_half_lt_seqPt (max m n)]

private lemma shiftDistFun_triangle (m p n : ℕ) :
    shiftDistFun m n ≤ shiftDistFun m p + shiftDistFun p n := by
  by_cases hmn : m = n
  · subst hmn
    simpa [shiftDistFun_self] using add_nonneg (shiftDistFun_nonneg m p) (shiftDistFun_nonneg p m)
  by_cases hmp : m = p
  · subst hmp; simp [shiftDistFun_self]
  by_cases hpn : p = n
  · subst hpn; simp [shiftDistFun_self]
  have h1 := shiftDistFun_le_one m n
  have h2 : (1 / 2 : ℝ) < shiftDistFun m p := by
    rw [shiftDistFun_of_ne_seqPt hmp]; exact one_half_lt_seqPt _
  have h3 : (1 / 2 : ℝ) < shiftDistFun p n := by
    rw [shiftDistFun_of_ne_seqPt hpn]; exact one_half_lt_seqPt _
  linarith

/-- Wrapper type around `ℕ` equipped with the complete bounded metric `shiftDistFun`. -/
@[ext]
structure ShiftNat where
  /-- Underlying natural number index. -/
  val : ℕ
  deriving DecidableEq

/-- Metric space structure on `ShiftNat` induced by `shiftDistFun`. -/
noncomputable instance instMetricSpaceShiftNat : MetricSpace ShiftNat where
  dist x y := shiftDistFun x.val y.val
  dist_self x := by exact shiftDistFun_self x.val
  dist_comm x y := by exact shiftDistFun_comm x.val y.val
  dist_triangle x y z := by exact shiftDistFun_triangle x.val y.val z.val
  eq_of_dist_eq_zero {x y} h := by exact ShiftNat.ext (eq_of_shiftDistFun_eq_zero h)
  edist_dist x y := by rw [ENNReal.ofReal_eq_coe_nnreal _]

/-- Distance on `ShiftNat` unfolds to `shiftDistFun` on the underlying indices. -/
@[simp]
lemma dist_shiftNat (x y : ShiftNat) : dist x y = shiftDistFun x.val y.val := rfl

/-- `ShiftNat` is nonempty (inhabited by `⟨0⟩`). -/
instance instNonemptyShiftNat : Nonempty ShiftNat := ⟨⟨0⟩⟩

/-- `ShiftNat` is bounded (every pairwise distance is at most `1`). -/
instance instBoundedSpaceShiftNat : BoundedSpace ShiftNat := by
  rw [Metric.boundedSpace_iff]
  exact ⟨1, fun x y ↦ shiftDistFun_le_one x.val y.val⟩

/-- `ShiftNat` is complete because every Cauchy sequence is eventually constant. -/
instance instCompleteSpaceShiftNat : CompleteSpace ShiftNat := by
  refine Metric.complete_of_cauchySeq_tendsto fun f hf ↦ ?_
  obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hf (1 / 2) (by norm_num)
  refine ⟨f N, tendsto_atTop.mpr fun ε hε ↦ ⟨N, fun n hn ↦ ?_⟩⟩
  have hlt := hN n hn N le_rfl
  rw [dist_shiftNat] at hlt
  have heq : (f n).val = (f N).val := by
    by_contra hne
    rw [shiftDistFun_of_ne_seqPt hne] at hlt
    linarith [one_half_lt_seqPt (max (f n).val (f N).val)]
  rw [ShiftNat.ext heq, dist_self]
  exact hε

/-- Successor map on `ShiftNat`, which has no fixed point. -/
def shiftSucc (x : ShiftNat) : ShiftNat := ⟨x.val + 1⟩

/-- Unfolding identity for `shiftSucc`. -/
lemma shiftSucc_def : shiftSucc = fun x : ShiftNat ↦ (⟨x.val + 1⟩ : ShiftNat) := by
  unfold shiftSucc; rfl

/-- Underlying natural-number value of `shiftSucc x`. -/
@[simp, grind =]
lemma shiftSucc_apply (x : ShiftNat) : (shiftSucc x).val = x.val + 1 := by
  rw [shiftSucc_def]

/-- `shiftSucc` has no fixed point on `ShiftNat`. -/
theorem not_isFixedPt_shiftSucc (x : ShiftNat) : ¬ IsFixedPt shiftSucc x := by
  intro h
  have hv := congrArg ShiftNat.val h
  simp only [shiftSucc_apply] at hv
  omega

end Papers.arxiv_2604_14157
