module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Balázs Maga, "On the approximation of
   permutons", arXiv:2605.02298 (v1), https://arxiv.org/abs/2605.02298. Original paper copyright
   (c) 2026 Balázs Maga, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2605_02298.BrownianTreeCoupling

import Mathlib.MeasureTheory.Constructions.BorelSpace.Metrizable
import Mathlib.MeasureTheory.Measure.Portmanteau
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.Maps.Proper.Basic
import Mathlib.Topology.Sequences
import TauCeti.MeasureTheory.Measure.ProbabilityMeasure.Separable

/-!
# Pointwise Lipschitz Regularity of the Biased Brownian Separable Permuton

This module proves that the biased Brownian separable permuton `μ^p` (`p : unitInterval`) almost
surely admits points of pointwise Lipschitz continuity, formalizing Section 6 (Claims 6.2 and 6.3)
and Lemma 1.4 from the Introduction of Balázs Maga, *"On the approximation of permutons"*,
`arXiv:2605.02298v1`:

1. **Good steps, good rays, and deterministic Lipschitz cones (Claim 6.2)**:
   defines `IsRGoodStep`, `IsRGoodRay`, `IsSupportLipschitzAt`, and `IsPointwiseLipschitzAt`, and
   proves that every `(r, n₀)`-good infinite ray `α : ℕ → Bool` determines a unique point
   `(x₀, y₀) ∈ ⋂ n, treeSquare ω (rayPrefix α n)` lying in `(limitTreePermuton ω).toMeasure.support`
   at which the support (and any supporting measure-preserving bijection modified on a null set)
   satisfies a two-sided pointwise Lipschitz bound (`claim_good_implies_lip`,
   `claim_good_implies_lip_bijection`).
2. **Supercritical binary percolation and existence of good rays (Claim 6.3)**:
   shows that the uniform node margin `goodMargin` is almost surely positive under `nodeMeasure p`,
   chooses `r ∈ (0, 1 / 2)` with open probability `q > 3 / 4`, establishes positive survival
   probability `≥ 2 - 1 / q` for binary open percolation via `map_rootSplit_infinitePi` and
   compactness of `ℕ → Bool`, and amplifies across countably many pairwise disjoint subtrees to
   prove `claim_exists_good_ray`.
3. **Transfer to `Permuton` and Lemma 1.4**:
   proves that for any permuton `μ` assigning mass `1` to a closed two-sided cone `{|y - y₀| ≤
   C |x - x₀|}`, the apex `(x₀, y₀)` automatically belongs to `μ.toMeasure.support`, shows that the
   corresponding cone-apex relation on `Permuton × ([0, 1] × [0, 1])` is closed, projects along the
   compact square `[0, 1] × [0, 1]` to obtain a Borel ($F_\sigma$) set on `Permuton`, and
   transfers along `hasLaw_limitTreePermuton` to obtain
   `ae_exists_support_lipschitzAt_brownianSeparable` and `ae_exists_lipschitzAt_brownianSeparable`.

## Main declarations

* `Papers.«arxiv-2605.02298».rayPrefix`, `Papers.«arxiv-2605.02298».IsRGoodStep`,
  `Papers.«arxiv-2605.02298».IsRGoodRay`, `Papers.«arxiv-2605.02298».IsSupportLipschitzAt`,
  `Papers.«arxiv-2605.02298».IsPointwiseLipschitzAt`.
* `Papers.«arxiv-2605.02298».claim_good_implies_lip`,
  `Papers.«arxiv-2605.02298».claim_good_implies_lip_bijection`.
* `Papers.«arxiv-2605.02298».claim_exists_good_ray`.
* `Papers.«arxiv-2605.02298».ae_exists_support_lipschitzAt_brownianSeparable`,
  `Papers.«arxiv-2605.02298».ae_exists_lipschitzAt_brownianSeparable`.

## Source correspondence

* Section 6, Conditions (I)–(II) and Claim 6.2 (`\label{claim:good_implies_lip}`):
  `IsRGoodStep`, `IsRGoodRay`, `claim_good_implies_lip`, `claim_good_implies_lip_bijection`.
* Section 6, Claim 6.3 (`\label{claim:exists_good}`): `claim_exists_good_ray`.
* Section 1.1, Lemma 1.4 (`\label{lemma:brownian_lip}`):
  `ae_exists_support_lipschitzAt_brownianSeparable`, `ae_exists_lipschitzAt_brownianSeparable`.
-/

public section

noncomputable section

open Filter Function MeasureTheory ProbabilityTheory Set TopologicalSpace Topology
open scoped ENNReal NNReal ProbabilityTheory

namespace Papers.arxiv_2605_02298

/-! ### 1. Local Topological and Borel Instances on `Permuton` -/

private instance : PseudoMetrizableSpace Permuton := by
  let _ : PseudoMetricSpace (ProbabilityMeasure (ℝ × ℝ)) :=
    TopologicalSpace.pseudoMetrizableSpacePseudoMetric (ProbabilityMeasure (ℝ × ℝ))
  let _ : PseudoMetricSpace Permuton :=
    PseudoMetricSpace.induced Permuton.toProbMeasure inferInstance
  exact inferInstance

private lemma measurableSpace_permuton_eq_comap' :
    Permuton.instMeasurableSpace =
      MeasurableSpace.comap Permuton.toProbMeasure inferInstance := by
  have hm1 : Measurable Permuton.toProbMeasure := by
    rw [show Permuton.toProbMeasure = fun ν : Permuton ↦ ⟨ν.toMeasure, inferInstance⟩ from
      funext fun ν ↦ Subtype.ext (Permuton.toMeasure_toProbMeasure ν)]
    exact Permuton.measurable_toMeasure.subtype_mk
  have hid : @Measurable Permuton Permuton
      (MeasurableSpace.comap Permuton.toProbMeasure inferInstance)
      Permuton.instMeasurableSpace _root_.id := by
    rw [@Permuton.measurable_iff Permuton
      (MeasurableSpace.comap Permuton.toProbMeasure inferInstance)]
    change @Measurable Permuton (Measure (ℝ × ℝ))
      (MeasurableSpace.comap Permuton.toProbMeasure inferInstance) _ Permuton.toMeasure
    rw [show Permuton.toMeasure = Subtype.val ∘ Permuton.toProbMeasure from
      funext fun ν ↦ (Permuton.toMeasure_toProbMeasure ν).symm]
    exact @Measurable.comp _ _ _ (MeasurableSpace.comap Permuton.toProbMeasure inferInstance) _ _
      _ _ measurable_subtype_coe ((@measurable_iff_comap_le _ _
        (MeasurableSpace.comap Permuton.toProbMeasure inferInstance) _ _).mpr le_rfl)
  exact le_antisymm (MeasurableSpace.comap_id.symm.trans_le hid.comap_le) hm1.comap_le

private instance : BorelSpace Permuton :=
  Permuton.isClosedEmbedding_toProbMeasure.isInducing.borelSpace_probabilityMeasure
    measurableSpace_permuton_eq_comap'

/-! ### 2. Good Rays and Deterministic Lipschitz Bounds -/

/-- Finite binary prefix `rayPrefix α n : List Bool` of length `n` along an infinite ray
`α : ℕ → Bool`. -/
def rayPrefix (α : ℕ → Bool) : ℕ → List Bool
  | 0 => []
  | n + 1 => rayPrefix α n ++ [α n]

/-- Definitional unfolding of `rayPrefix` at `0`. -/
@[simp, grind =]
theorem rayPrefix_zero (α : ℕ → Bool) : rayPrefix α 0 = [] := by rfl

/-- Definitional unfolding of `rayPrefix` at `n + 1`. -/
@[simp, grind =]
theorem rayPrefix_succ (α : ℕ → Bool) (n : ℕ) :
    rayPrefix α (n + 1) = rayPrefix α n ++ [α n] := by rfl

/-- Length of `rayPrefix α n`. -/
@[simp]
theorem rayPrefix_length (α : ℕ → Bool) (n : ℕ) : (rayPrefix α n).length = n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [ih]

/-- Step separation and width condition for the child subsquare `w ++ [b]` inside `w` to be
**`r`-good**: both `x`-endpoints stay strictly separated by `r` times the parent width from the
parent endpoints, and the child width exceeds `r` times the parent width. -/
def IsRGoodStep (ω : TreeSpace) (r : ℝ) (w : List Bool) (b : Bool) : Prop :=
  treeLeft ω w + r * (treeRight ω w - treeLeft ω w) < treeLeft ω (w ++ [b]) ∧
    treeRight ω (w ++ [b]) < treeRight ω w - r * (treeRight ω w - treeLeft ω w) ∧
    r * (treeRight ω w - treeLeft ω w) < treeRight ω (w ++ [b]) - treeLeft ω (w ++ [b])

/-- Definitional unfolding of `IsRGoodStep`. -/
theorem isRGoodStep_def (ω : TreeSpace) (r : ℝ) (w : List Bool) (b : Bool) :
    IsRGoodStep ω r w b ↔
      treeLeft ω w + r * (treeRight ω w - treeLeft ω w) < treeLeft ω (w ++ [b]) ∧
        treeRight ω (w ++ [b]) < treeRight ω w - r * (treeRight ω w - treeLeft ω w) ∧
        r * (treeRight ω w - treeLeft ω w) <
          treeRight ω (w ++ [b]) - treeLeft ω (w ++ [b]) := by rfl

/-- Equivalent formulation of `IsRGoodStep` using `treeSide`. -/
theorem isRGoodStep_iff_side (ω : TreeSpace) (r : ℝ) (w : List Bool) (b : Bool) :
    IsRGoodStep ω r w b ↔
      treeLeft ω w + r * treeSide ω w < treeLeft ω (w ++ [b]) ∧
        treeRight ω (w ++ [b]) < treeRight ω w - r * treeSide ω w ∧
        r * treeSide ω w < treeSide ω (w ++ [b]) := by
  simp only [isRGoodStep_def, treeRight_def, add_sub_cancel_left]

/-- An infinite binary ray `α : ℕ → Bool` is **`(r, n₀)`-good** on `ω` if every step along `α`
from depth `n₀` onward satisfies `IsRGoodStep`. -/
def IsRGoodRay (ω : TreeSpace) (r : ℝ) (n₀ : ℕ) (α : ℕ → Bool) : Prop :=
  ∀ n : ℕ, n₀ ≤ n → IsRGoodStep ω r (rayPrefix α n) (α n)

/-- Definitional unfolding of `IsRGoodRay`. -/
theorem isRGoodRay_def (ω : TreeSpace) (r : ℝ) (n₀ : ℕ) (α : ℕ → Bool) :
    IsRGoodRay ω r n₀ α ↔
      ∀ n : ℕ, n₀ ≤ n → IsRGoodStep ω r (rayPrefix α n) (α n) := by rfl

/-- Support-level pointwise Lipschitz regularity of a permuton `μ` at `(x₀, y₀) ∈ supp μ`:
every `(x, y) ∈ μ.toMeasure.support` satisfies `|y - y₀| ≤ C * |x - x₀|`. -/
def IsSupportLipschitzAt (μ : Permuton) (x₀ y₀ : ℝ) : Prop :=
  x₀ ∈ Set.Icc (0 : ℝ) 1 ∧ y₀ ∈ Set.Icc (0 : ℝ) 1 ∧ (x₀, y₀) ∈ μ.toMeasure.support ∧
    ∃ C : ℝ, 0 < C ∧ ∀ x y : ℝ, (x, y) ∈ μ.toMeasure.support → |y - y₀| ≤ C * |x - x₀|

/-- Definitional unfolding of `IsSupportLipschitzAt`. -/
theorem isSupportLipschitzAt_def (μ : Permuton) (x₀ y₀ : ℝ) :
    IsSupportLipschitzAt μ x₀ y₀ ↔
      x₀ ∈ Set.Icc (0 : ℝ) 1 ∧ y₀ ∈ Set.Icc (0 : ℝ) 1 ∧ (x₀, y₀) ∈ μ.toMeasure.support ∧
        ∃ C : ℝ, 0 < C ∧ ∀ x y : ℝ, (x, y) ∈ μ.toMeasure.support →
          |y - y₀| ≤ C * |x - x₀| := by rfl

/-- Pointwise Lipschitz continuity of `f : ℝ → ℝ` at `x₀` on `[0, 1]`. -/
def IsPointwiseLipschitzAt (f : ℝ → ℝ) (x₀ : ℝ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ x ∈ Set.Icc (0 : ℝ) 1, |f x - f x₀| ≤ C * |x - x₀|

/-- Definitional unfolding of `IsPointwiseLipschitzAt`. -/
theorem isPointwiseLipschitzAt_def (f : ℝ → ℝ) (x₀ : ℝ) :
    IsPointwiseLipschitzAt f x₀ ↔
      ∃ C : ℝ, 0 < C ∧ ∀ x ∈ Set.Icc (0 : ℝ) 1, |f x - f x₀| ≤ C * |x - x₀| := by rfl

private lemma rayPrefix_endpoints_mono {ω : TreeSpace} {α : ℕ → Bool} {m n : ℕ} (hmn : m ≤ n) :
    treeLeft ω (rayPrefix α m) ≤ treeLeft ω (rayPrefix α n) ∧
      treeRight ω (rayPrefix α n) ≤ treeRight ω (rayPrefix α m) ∧
      treeBottom ω (rayPrefix α m) ≤ treeBottom ω (rayPrefix α n) ∧
      treeTop ω (rayPrefix α n) ≤ treeTop ω (rayPrefix α m) := by
  induction hmn with
  | refl => exact ⟨le_rfl, le_rfl, le_rfl, le_rfl⟩
  | @step n h ih =>
    have hstep := (treeSquare_nested_and_unit ω (rayPrefix α n)).2.2.2.2 (α n)
    rw [← rayPrefix_succ] at hstep
    exact ⟨ih.1.trans hstep.1, hstep.2.1.trans ih.2.1, ih.2.2.1.trans hstep.2.2.1,
      hstep.2.2.2.trans ih.2.2.2⟩

private lemma mem_treeSquare_iff {ω : TreeSpace} {w : List Bool} {q : ℝ × ℝ} :
    q ∈ treeSquare ω w ↔
      q.1 ∈ Set.Icc (treeLeft ω w) (treeRight ω w) ∧
        q.2 ∈ Set.Icc (treeBottom ω w) (treeTop ω w) := by
  rw [treeSquare_def]; rfl

private lemma treeSide_rayPrefix_le_pow {ω : TreeSpace} {r : ℝ} {n₀ : ℕ} {α : ℕ → Bool}
    (hr1 : r < 1 / 2) (hgood : IsRGoodRay ω r n₀ α) (k : ℕ) :
    treeSide ω (rayPrefix α (n₀ + k)) ≤ (1 - 2 * r) ^ k * treeSide ω (rayPrefix α n₀) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hstep := (isRGoodStep_iff_side ω r _ _).mp (hgood (n₀ + k) (by omega))
    have h1 := hstep.1; have h2 := hstep.2.1
    rw [treeRight_def, treeRight_def] at h2
    rw [← rayPrefix_succ] at h1 h2
    have hshrink : treeSide ω (rayPrefix α (n₀ + k + 1)) ≤
        (1 - 2 * r) * treeSide ω (rayPrefix α (n₀ + k)) := by linarith
    calc treeSide ω (rayPrefix α (n₀ + (k + 1)))
        = treeSide ω (rayPrefix α (n₀ + k + 1)) := by rw [add_assoc]
      _ ≤ (1 - 2 * r) * treeSide ω (rayPrefix α (n₀ + k)) := hshrink
      _ ≤ (1 - 2 * r) * ((1 - 2 * r) ^ k * treeSide ω (rayPrefix α n₀)) :=
          mul_le_mul_of_nonneg_left ih (by linarith)
      _ = (1 - 2 * r) ^ (k + 1) * treeSide ω (rayPrefix α n₀) := by ring

/-- Deterministic Lipschitz cone from an `(r, n₀)`-good ray:
if `0 < r < 1 / 2`, `ω` has valid nodes with subsquare localization for `limitTreePermuton ω`, and
`IsRGoodRay ω r n₀ α`, then `⋂ n, treeSquare ω (rayPrefix α n)` consists of a unique point
`(x₀, y₀)`, and `IsSupportLipschitzAt (limitTreePermuton ω) x₀ y₀` holds. -/
theorem claim_good_implies_lip {ω : TreeSpace} {r : ℝ} {n₀ : ℕ} {α : ℕ → Bool}
    (hr0 : 0 < r) (hr1 : r < 1 / 2)
    (hvalid : ∀ w : List Bool, (∀ i : Fin 3, 0 < (ω w).1 i) ∧ (∑ i : Fin 3, (ω w).1 i = 1) ∧
      (ω w).2.1.2 ∈ Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (0 : ℝ) 1)
    (hloc : ∀ w : List Bool,
      (limitTreePermuton ω).toMeasure
          (Set.Icc (treeLeft ω w) (treeRight ω w) ×ˢ
            (Set.Icc (treeBottom ω w) (treeTop ω w))ᶜ) = 0 ∧
        (limitTreePermuton ω).toMeasure (treeSquare ω w) = ENNReal.ofReal (treeSide ω w))
    (hgood : IsRGoodRay ω r n₀ α) :
    ∃ x₀ y₀ : ℝ,
      (∀ n : ℕ, (x₀, y₀) ∈ treeSquare ω (rayPrefix α n)) ∧
      (∀ q : ℝ × ℝ, (∀ n : ℕ, q ∈ treeSquare ω (rayPrefix α n)) → q = (x₀, y₀)) ∧
      IsSupportLipschitzAt (limitTreePermuton ω) x₀ y₀ := by
  have hs_pos : ∀ w : List Bool, 0 < treeSide ω w := treeSide_pos_of_valid hvalid
  have hunit : ∀ n : ℕ, 0 ≤ treeLeft ω (rayPrefix α n) ∧
      treeRight ω (rayPrefix α n) ≤ 1 ∧ 0 ≤ treeBottom ω (rayPrefix α n) ∧
      treeTop ω (rayPrefix α n) ≤ 1 := fun n ↦
    ⟨(treeSquare_nested_and_unit ω _).1, (treeSquare_nested_and_unit ω _).2.1,
     (treeSquare_nested_and_unit ω _).2.2.1, (treeSquare_nested_and_unit ω _).2.2.2.1⟩
  have hs_tendsto : Tendsto (fun n : ℕ ↦ treeSide ω (rayPrefix α n)) atTop (𝓝 0) := by
    have hpow : Tendsto
        (fun k : ℕ ↦ (1 - 2 * r) ^ k * treeSide ω (rayPrefix α n₀)) atTop (𝓝 0) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by linarith) (by linarith)).mul_const
        (treeSide ω (rayPrefix α n₀))
    have hshift := hpow.comp (tendsto_sub_atTop_nat n₀)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hshift
      (.of_forall fun n ↦ (hs_pos (rayPrefix α n)).le) ?_
    filter_upwards [eventually_ge_atTop n₀] with n hn
    simpa [Function.comp_def, Nat.add_sub_cancel' hn] using
      treeSide_rayPrefix_le_pow hr1 hgood (n - n₀)
  let x₀ : ℝ := ⨆ n : ℕ, treeLeft ω (rayPrefix α n)
  let y₀ : ℝ := ⨆ n : ℕ, treeBottom ω (rayPrefix α n)
  have hL_le_R : ∀ m n : ℕ, treeLeft ω (rayPrefix α m) ≤ treeRight ω (rayPrefix α n) :=
    fun m n ↦ by
      have hm := rayPrefix_endpoints_mono (ω := ω) (α := α) (le_max_left m n)
      have hn := rayPrefix_endpoints_mono (ω := ω) (α := α) (le_max_right m n)
      have hs := (hs_pos (rayPrefix α (max m n))).le
      have hlr : treeLeft ω (rayPrefix α (max m n)) ≤ treeRight ω (rayPrefix α (max m n)) := by
        rw [treeRight_def]; linarith
      exact hm.1.trans (hlr.trans hn.2.1)
  have hB_le_T : ∀ m n : ℕ, treeBottom ω (rayPrefix α m) ≤ treeTop ω (rayPrefix α n) :=
    fun m n ↦ by
      have hm := rayPrefix_endpoints_mono (ω := ω) (α := α) (le_max_left m n)
      have hn := rayPrefix_endpoints_mono (ω := ω) (α := α) (le_max_right m n)
      have hs := (hs_pos (rayPrefix α (max m n))).le
      have hbt : treeBottom ω (rayPrefix α (max m n)) ≤ treeTop ω (rayPrefix α (max m n)) := by
        rw [treeTop_def]; linarith
      exact hm.2.2.1.trans (hbt.trans hn.2.2.2)
  have hbddL : BddAbove (Set.range fun n : ℕ ↦ treeLeft ω (rayPrefix α n)) :=
    ⟨1, Set.forall_mem_range.mpr fun n ↦ by
      have hlr : treeLeft ω (rayPrefix α n) ≤ treeRight ω (rayPrefix α n) := by
        rw [treeRight_def]; linarith [(hs_pos (rayPrefix α n)).le]
      exact hlr.trans (hunit n).2.1⟩
  have hbddB : BddAbove (Set.range fun n : ℕ ↦ treeBottom ω (rayPrefix α n)) :=
    ⟨1, Set.forall_mem_range.mpr fun n ↦ by
      have hbt : treeBottom ω (rayPrefix α n) ≤ treeTop ω (rayPrefix α n) := by
        rw [treeTop_def]; linarith [(hs_pos (rayPrefix α n)).le]
      exact hbt.trans (hunit n).2.2.2⟩
  have hmem_coord : ∀ n : ℕ,
      x₀ ∈ Set.Icc (treeLeft ω (rayPrefix α n)) (treeRight ω (rayPrefix α n)) ∧
      y₀ ∈ Set.Icc (treeBottom ω (rayPrefix α n)) (treeTop ω (rayPrefix α n)) := fun n ↦
    ⟨⟨le_ciSup hbddL n, ciSup_le fun m ↦ hL_le_R m n⟩,
     ⟨le_ciSup hbddB n, ciSup_le fun m ↦ hB_le_T m n⟩⟩
  have hmem_sq : ∀ n : ℕ, (x₀, y₀) ∈ treeSquare ω (rayPrefix α n) := fun n ↦
    mem_treeSquare_iff.mpr (hmem_coord n)
  have huniq : ∀ q : ℝ × ℝ, (∀ n : ℕ, q ∈ treeSquare ω (rayPrefix α n)) → q = (x₀, y₀) := by
    intro ⟨x, y⟩ hq
    have hx : ∀ n : ℕ, |x - x₀| ≤ treeSide ω (rayPrefix α n) := fun n ↦ by
      have hx1 := (mem_treeSquare_iff.mp (hq n)).1; have hx2 := (hmem_coord n).1
      rw [treeRight_def] at hx1 hx2
      rw [abs_le]; constructor <;> linarith [hx1.1, hx1.2, hx2.1, hx2.2]
    have hy : ∀ n : ℕ, |y - y₀| ≤ treeSide ω (rayPrefix α n) := fun n ↦ by
      have hy1 := (mem_treeSquare_iff.mp (hq n)).2; have hy2 := (hmem_coord n).2
      rw [treeTop_def] at hy1 hy2
      rw [abs_le]; constructor <;> linarith [hy1.1, hy1.2, hy2.1, hy2.2]
    have hx0 : |x - x₀| = 0 :=
      le_antisymm (le_of_tendsto_of_tendsto' tendsto_const_nhds hs_tendsto hx) (abs_nonneg _)
    have hy0 : |y - y₀| = 0 :=
      le_antisymm (le_of_tendsto_of_tendsto' tendsto_const_nhds hs_tendsto hy) (abs_nonneg _)
    ext <;> [exact sub_eq_zero.mp (abs_eq_zero.mp hx0); exact sub_eq_zero.mp (abs_eq_zero.mp hy0)]
  have hsupp : (x₀, y₀) ∈ (limitTreePermuton ω).toMeasure.support := by
    rw [Measure.support_eq_forall_isOpen]
    intro U hU_mem hU_open
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hU_open _ hU_mem
    obtain ⟨n, hn_raw⟩ := Metric.tendsto_atTop.mp hs_tendsto ε hε
    have hn := hn_raw n le_rfl
    have hsub : treeSquare ω (rayPrefix α n) ⊆ U := fun ⟨x, y⟩ hxy ↦ by
      refine hball ?_
      have hsn : treeSide ω (rayPrefix α n) < ε := by
        simpa [Real.dist_eq, abs_of_pos (hs_pos (rayPrefix α n))] using hn
      have hxy' := mem_treeSquare_iff.mp hxy
      have hx1 := hxy'.1; have hx2 := (hmem_coord n).1
      have hy1 := hxy'.2; have hy2 := (hmem_coord n).2
      dsimp only at hx1 hy1
      rw [treeRight_def] at hx1 hx2
      rw [treeTop_def] at hy1 hy2
      have hdx : |x - x₀| < ε :=
        (abs_le.mpr ⟨by linarith [hx1.1, hx2.2], by linarith [hx1.2, hx2.1]⟩).trans_lt hsn
      have hdy : |y - y₀| < ε :=
        (abs_le.mpr ⟨by linarith [hy1.1, hy2.2], by linarith [hy1.2, hy2.1]⟩).trans_lt hsn
      rw [Metric.mem_ball, Prod.dist_eq, Real.dist_eq, Real.dist_eq]
      exact max_lt hdx hdy
    have hpos_m : (0 : ℝ≥0∞) < (limitTreePermuton ω).toMeasure (treeSquare ω (rayPrefix α n)) := by
      rw [(hloc _).2, ENNReal.ofReal_pos]
      exact hs_pos _
    exact hpos_m.trans_le (measure_mono hsub)
  have hx₀_unit : x₀ ∈ Set.Icc (0 : ℝ) 1 := ⟨(hunit 0).1.trans (hmem_coord 0).1.1,
    (hmem_coord 0).1.2.trans (hunit 0).2.1⟩
  have hy₀_unit : y₀ ∈ Set.Icc (0 : ℝ) 1 := ⟨(hunit 0).2.2.1.trans (hmem_coord 0).2.1,
    (hmem_coord 0).2.2.trans (hunit 0).2.2.2⟩
  have hx₀_Ioo : ∀ n : ℕ, n₀ ≤ n →
      x₀ ∈ Set.Ioo (treeLeft ω (rayPrefix α n)) (treeRight ω (rayPrefix α n)) := fun n hn ↦ by
    have hstep := (isRGoodStep_iff_side ω r _ _).mp (hgood n hn)
    have hmem1 := (hmem_coord (n + 1)).1
    rw [rayPrefix_succ] at hmem1
    have hrs : 0 < r * treeSide ω (rayPrefix α n) := mul_pos hr0 (hs_pos _)
    exact ⟨lt_of_lt_of_le (by linarith [hstep.1]) hmem1.1,
      lt_of_le_of_lt hmem1.2 (by linarith [hstep.2.1])⟩
  let δ₀ : ℝ := min (x₀ - treeLeft ω (rayPrefix α n₀)) (treeRight ω (rayPrefix α n₀) - x₀)
  have hδ₀_pos : 0 < δ₀ := lt_min (sub_pos.mpr (hx₀_Ioo n₀ le_rfl).1)
    (sub_pos.mpr (hx₀_Ioo n₀ le_rfl).2)
  let C : ℝ := max (1 / r ^ 2) (1 / δ₀)
  have hC_pos : 0 < C := lt_max_of_lt_left (by positivity)
  refine ⟨x₀, y₀, hmem_sq, huniq, hx₀_unit, hy₀_unit, hsupp, C, hC_pos, ?_⟩
  intro x y hxy_supp
  have hxy_unit : (x, y) ∈ Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1 := by
    have hsub := Measure.support_subset_of_isClosed (isClosed_Icc.prod isClosed_Icc)
      (limitTreePermuton ω).isPermuton.measure_compl_Icc_prod_Icc
    exact hsub hxy_supp
  by_cases hx_eq : x = x₀
  · have hy_eq : y = y₀ := by
      have hy_bd : ∀ n : ℕ, n₀ ≤ n → |y - y₀| ≤ treeSide ω (rayPrefix α n) := fun n hn ↦ by
        have hy_mem := mem_Icc_of_mem_support_strip_compl_zero (hloc (rayPrefix α n)).1 hxy_supp
          (hx_eq ▸ hx₀_Ioo n hn)
        have hy₀_mem := (hmem_coord n).2
        rw [treeTop_def] at hy_mem hy₀_mem
        rw [abs_le]; constructor <;> linarith [hy_mem.1, hy_mem.2, hy₀_mem.1, hy₀_mem.2]
      have hle0 : |y - y₀| ≤ 0 :=
        le_of_tendsto_of_tendsto tendsto_const_nhds hs_tendsto (eventually_atTop.mpr ⟨n₀, hy_bd⟩)
      exact sub_eq_zero.mp (abs_eq_zero.mp (le_antisymm hle0 (abs_nonneg _)))
    simp [hx_eq, hy_eq]
  · have hx_ne : 0 < |x - x₀| := abs_pos.mpr (sub_ne_zero.mpr hx_eq)
    by_cases hx_in : x ∈ Set.Ioo (treeLeft ω (rayPrefix α n₀)) (treeRight ω (rayPrefix α n₀))
    · obtain ⟨M, hM_raw⟩ := Metric.tendsto_atTop.mp hs_tendsto (|x - x₀|) hx_ne
      have hM := hM_raw M le_rfl
      have hM_dist : treeSide ω (rayPrefix α M) < |x - x₀| := by
        simpa [Real.dist_eq, abs_of_pos (hs_pos _)] using hM
      have hM_out : x ∉ Set.Ioo (treeLeft ω (rayPrefix α M)) (treeRight ω (rayPrefix α M)) := by
        intro hxM
        have hx₀M := (hmem_coord M).1
        rw [treeRight_def] at hxM hx₀M
        have hlt : |x - x₀| < treeSide ω (rayPrefix α M) :=
          abs_lt.mpr ⟨by linarith [hxM.1, hx₀M.2], by linarith [hxM.2, hx₀M.1]⟩
        linarith
      let S : Finset ℕ := (Finset.range (M + 1)).filter
        fun n ↦ n₀ ≤ n ∧ x ∈ Set.Ioo (treeLeft ω (rayPrefix α n)) (treeRight ω (rayPrefix α n))
      have hn₀_lt_M : n₀ < M := by
        by_contra hle
        have hM_le : M ≤ n₀ := Nat.le_of_not_lt hle
        have hmon := rayPrefix_endpoints_mono (ω := ω) (α := α) hM_le
        exact hM_out ⟨hmon.1.trans_lt hx_in.1, hx_in.2.trans_le hmon.2.1⟩
      have hn₀_mem : n₀ ∈ S := Finset.mem_filter.mpr
        ⟨Finset.mem_range.mpr (by omega), le_rfl, hx_in⟩
      let n : ℕ := S.max' ⟨n₀, hn₀_mem⟩
      have hn_mem := Finset.mem_filter.mp (S.max'_mem ⟨n₀, hn₀_mem⟩)
      have hn_ge : n₀ ≤ n := hn_mem.2.1
      have hn_in : x ∈ Set.Ioo (treeLeft ω (rayPrefix α n)) (treeRight ω (rayPrefix α n)) :=
        hn_mem.2.2
      have hn_lt_M : n < M := by
        have hn_le_M : n ≤ M := Nat.lt_succ_iff.mp (Finset.mem_range.mp hn_mem.1)
        rcases eq_or_lt_of_le hn_le_M with heq | hlt
        · exact absurd (heq ▸ hn_in) hM_out
        · exact hlt
      have hn1_out : x ∉ Set.Ioo (treeLeft ω (rayPrefix α (n + 1)))
          (treeRight ω (rayPrefix α (n + 1))) := by
        intro hx1
        have h1_mem : n + 1 ∈ S := Finset.mem_filter.mpr
          ⟨Finset.mem_range.mpr (by omega), by omega, hx1⟩
        exact absurd (S.le_max' (n + 1) h1_mem) (Nat.not_succ_le_self n)
      have hy_mem := mem_Icc_of_mem_support_strip_compl_zero (hloc (rayPrefix α n)).1 hxy_supp hn_in
      have hy₀_mem := (hmem_coord n).2
      rw [treeTop_def] at hy_mem hy₀_mem
      have hy_diff : |y - y₀| ≤ treeSide ω (rayPrefix α n) :=
        abs_le.mpr ⟨by linarith [hy_mem.1, hy₀_mem.2], by linarith [hy_mem.2, hy₀_mem.1]⟩
      have hstep_n := (isRGoodStep_iff_side ω r _ _).mp (hgood n hn_ge)
      have hstep_n1 := (isRGoodStep_iff_side ω r _ _).mp (hgood (n + 1) (by omega))
      rw [← rayPrefix_succ] at hstep_n hstep_n1
      have hr2 : r ^ 2 * treeSide ω (rayPrefix α n) < r * treeSide ω (rayPrefix α (n + 1)) := by
        rw [sq, mul_assoc]; exact mul_lt_mul_of_pos_left hstep_n.2.2 hr0
      have hx₀_2 := (hmem_coord (n + 2)).1
      have hr2_pos : 0 < r ^ 2 * treeSide ω (rayPrefix α n) :=
        mul_pos (sq_pos_of_pos hr0) (hs_pos (rayPrefix α n))
      have hgap : r ^ 2 * treeSide ω (rayPrefix α n) < |x - x₀| := by
        rw [Set.mem_Ioo, not_and_or, not_lt, not_lt] at hn1_out
        rcases hn1_out with hle | hge
        · have hlt : r ^ 2 * treeSide ω (rayPrefix α n) < x₀ - x :=
            by linarith [hstep_n1.1, hx₀_2.1, hr2]
          rw [abs_of_neg (by linarith)]; linarith
        · have hlt : r ^ 2 * treeSide ω (rayPrefix α n) < x - x₀ :=
            by linarith [hstep_n1.2.1, hx₀_2.2, hr2]
          rw [abs_of_pos (by linarith)]; linarith
      have hsn_bd : treeSide ω (rayPrefix α n) ≤ (1 / r ^ 2) * |x - x₀| := by
        rw [one_div_mul_eq_div, le_div_iff₀ (sq_pos_of_pos hr0)]
        nlinarith [hgap]
      exact hy_diff.trans (hsn_bd.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hx_ne.le))
    · have hdx : δ₀ ≤ |x - x₀| := by
        rw [Set.mem_Ioo, not_and_or, not_lt, not_lt] at hx_in
        rcases hx_in with hle | hge
        · exact (min_le_left _ _).trans
            (by rw [abs_of_neg (by linarith [(hx₀_Ioo n₀ le_rfl).1])]; linarith)
        · exact (min_le_right _ _).trans
            (by rw [abs_of_pos (by linarith [(hx₀_Ioo n₀ le_rfl).2])]; linarith)
      have hdy : |y - y₀| ≤ 1 :=
        abs_le.mpr ⟨by linarith [hxy_unit.2.1, hy₀_unit.2], by linarith [hxy_unit.2.2, hy₀_unit.1]⟩
      have h1 : 1 ≤ (1 / δ₀) * |x - x₀| := by
        rw [one_div_mul_eq_div, le_div_iff₀ hδ₀_pos]; linarith
      exact hdy.trans (h1.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) hx_ne.le))

/-- Supporting-bijection corollary of `IsSupportLipschitzAt`: given `IsSupportLipschitzAt μ x₀ y₀`
and any almost-everywhere measure-preserving bijection `f₀` whose graph measure equals
`μ.toMeasure`, modifying `f₀` only on a `unitUniformMeasure`-null set produces a representative `f`
with `IsAEMeasurePreservingBijection f`, `μ = Permuton.ofMeasurePreserving f hf.measurePreserving`,
`f =ᵐ[unitUniformMeasure] f₀`, `f x₀ = y₀`, and `IsPointwiseLipschitzAt f x₀`. -/
theorem claim_good_implies_lip_bijection {μ : Permuton} {x₀ y₀ : ℝ}
    (hsupp : IsSupportLipschitzAt μ x₀ y₀) {f₀ : ℝ → ℝ} (hf₀ : IsAEMeasurePreservingBijection f₀)
    (hμ : μ = Permuton.ofMeasurePreserving f₀ hf₀.measurePreserving) :
    ∃ (f : ℝ → ℝ) (hf : IsAEMeasurePreservingBijection f),
      μ = Permuton.ofMeasurePreserving f hf.measurePreserving ∧
        f =ᵐ[unitUniformMeasure] f₀ ∧ f x₀ = y₀ ∧ IsPointwiseLipschitzAt f x₀ := by
  classical
  rcases hsupp with ⟨_, _, _, C, hC_pos, hlip⟩
  have hμ_meas : μ.toMeasure = graphMeasure f₀ := by
    rw [hμ, Permuton.toMeasure_ofMeasurePreserving]
  let f : ℝ → ℝ := fun x ↦
    if x = x₀ then y₀ else if (x, f₀ x) ∈ μ.toMeasure.support then f₀ x else y₀
  have hS_meas : MeasurableSet {x : ℝ | (x, f₀ x) ∈ μ.toMeasure.support} :=
    (Measure.isClosed_support (μ := μ.toMeasure)).measurableSet.preimage
      (measurable_id.prodMk hf₀.measurable)
  have hm_f : Measurable f :=
    Measurable.ite (measurableSet_singleton x₀) measurable_const
      (Measurable.ite hS_meas hf₀.measurable measurable_const)
  have hN₁ : unitUniformMeasure {x₀} = 0 := measure_singleton x₀
  have hN₂ : unitUniformMeasure {x : ℝ | (x, f₀ x) ∉ μ.toMeasure.support} = 0 := by
    have hmap := Measure.map_apply (measurable_id.prodMk hf₀.measurable)
      (Measure.isClosed_support (μ := μ.toMeasure)).measurableSet.compl (μ := unitUniformMeasure)
    dsimp only [id] at hmap
    rw [← graphMeasure_def, ← hμ_meas, Measure.measure_compl_support] at hmap
    simpa [Set.preimage, Set.mem_compl_iff] using hmap.symm
  let N_diff : Set ℝ := {x₀} ∪ {x : ℝ | (x, f₀ x) ∉ μ.toMeasure.support}
  have hN_diff_meas : MeasurableSet N_diff := (measurableSet_singleton x₀).union hS_meas.compl
  have hN_diff_null : unitUniformMeasure N_diff = 0 := measure_union_null hN₁ hN₂
  have hae_eq : f =ᵐ[unitUniformMeasure] f₀ := by
    rw [Filter.EventuallyEq, ae_iff]
    refine measure_mono_null (fun x hx ↦ ?_) hN_diff_null
    by_contra hnot
    apply hx
    have hx1 : x ≠ x₀ := fun h ↦ hnot (Or.inl h)
    have hx2 : (x, f₀ x) ∈ μ.toMeasure.support := by
      by_contra hnc; exact hnot (Or.inr hnc)
    simp [f, hx1, hx2]
  have hmp : MeasurePreserving f unitUniformMeasure unitUniformMeasure :=
    ⟨hm_f, by rw [Measure.map_congr hae_eq, hf₀.measurePreserving.map_eq]⟩
  obtain ⟨N₀, hN₀_meas, hN₀_null, hN₀_inj⟩ := hf₀.exists_null_injOn
  have hf_bij : IsAEMeasurePreservingBijection f := by
    rw [isAEMeasurePreservingBijection_def]
    refine ⟨hm_f, hmp, N₀ ∪ N_diff, hN₀_meas.union hN_diff_meas,
      measure_union_null hN₀_null hN_diff_null, fun x hx y hy hxy ↦ ?_⟩
    have hfx : f x = f₀ x := by
      have hx' : x ∉ N_diff := fun h ↦ hx.2 (Or.inr h)
      have hx1 : x ≠ x₀ := fun h ↦ hx' (Or.inl h)
      have hx2 : (x, f₀ x) ∈ μ.toMeasure.support := by by_contra hnc; exact hx' (Or.inr hnc)
      simp [f, hx1, hx2]
    have hfy : f y = f₀ y := by
      have hy' : y ∉ N_diff := fun h ↦ hy.2 (Or.inr h)
      have hy1 : y ≠ x₀ := fun h ↦ hy' (Or.inl h)
      have hy2 : (y, f₀ y) ∈ μ.toMeasure.support := by by_contra hnc; exact hy' (Or.inr hnc)
      simp [f, hy1, hy2]
    rw [hfx, hfy] at hxy
    exact hN₀_inj ⟨hx.1, fun h ↦ hx.2 (Or.inl h)⟩ ⟨hy.1, fun h ↦ hy.2 (Or.inl h)⟩ hxy
  have hμ_eq : μ = Permuton.ofMeasurePreserving f hf_bij.measurePreserving := by
    refine Permuton.ext ?_
    rw [Permuton.toMeasure_ofMeasurePreserving, hμ_meas, graphMeasure_def, graphMeasure_def]
    exact (Measure.map_congr (hae_eq.mono fun x hx ↦ by simp [hx])).symm
  have hfx₀ : f x₀ = y₀ := by simp [f]
  refine ⟨f, hf_bij, hμ_eq, hae_eq, hfx₀, C, hC_pos, fun x _ ↦ ?_⟩
  rw [hfx₀]
  by_cases hx1 : x = x₀
  · simp only [f, hx1, ↓reduceIte, sub_self, abs_zero]; positivity
  · by_cases hx2 : (x, f₀ x) ∈ μ.toMeasure.support
    · simp only [f, hx1, ↓reduceIte, hx2]
      exact hlip x (f₀ x) hx2
    · simp only [f, hx1, hx2, ↓reduceIte, sub_self, abs_zero]; positivity

/-! ### 3. Supercritical Binary Percolation and Survival Probability -/

private def goodMargin (s : NodeInnovation) : ℝ :=
  min (s.1 1) (min (s.1 2) (min (s.1 0 * s.2.1.2.1) (s.1 0 * (1 - s.2.1.2.1))))

private lemma measurable_goodMargin : Measurable goodMargin := by
  have hm_lp : Measurable (fun s : NodeInnovation ↦ s.1.ofLp) :=
    (EuclideanSpace.equiv (Fin 3) ℝ).continuous.measurable.comp measurable_fst
  have hm0 : Measurable (fun s : NodeInnovation ↦ s.1.ofLp 0) :=
    (measurable_pi_apply 0).comp hm_lp
  have hm1 : Measurable (fun s : NodeInnovation ↦ s.1.ofLp 1) :=
    (measurable_pi_apply 1).comp hm_lp
  have hm2 : Measurable (fun s : NodeInnovation ↦ s.1.ofLp 2) :=
    (measurable_pi_apply 2).comp hm_lp
  have hmx : Measurable (fun s : NodeInnovation ↦ s.2.1.2.1) :=
    measurable_fst.comp (measurable_snd.comp (measurable_fst.comp measurable_snd))
  exact hm1.min (hm2.min ((hm0.mul hmx).min (hm0.mul (measurable_const.sub hmx))))

private def IsAllRGoodNode (r : ℝ) (s : NodeInnovation) : Prop :=
  (∀ i : Fin 3, 0 < s.1 i) ∧ (∑ i : Fin 3, s.1 i = 1) ∧
    s.2.1.2 ∈ Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (0 : ℝ) 1 ∧ r < goodMargin s

private lemma measurableSet_isAllRGoodNode (r : ℝ) :
    MeasurableSet {s : NodeInnovation | IsAllRGoodNode r s} := by
  have hm_lp : Measurable (fun s : NodeInnovation ↦ s.1.ofLp) :=
    (EuclideanSpace.equiv (Fin 3) ℝ).continuous.measurable.comp measurable_fst
  have h1 : MeasurableSet {s : NodeInnovation | ∀ i : Fin 3, 0 < s.1 i} := by
    rw [show {s : NodeInnovation | ∀ i : Fin 3, 0 < s.1 i} =
        ⋂ i : Fin 3, {s : NodeInnovation | 0 < s.1.ofLp i} by ext; simp]
    exact .iInter fun i ↦ measurableSet_Ioi.preimage ((measurable_pi_apply i).comp hm_lp)
  have h2 : MeasurableSet {s : NodeInnovation | ∑ i : Fin 3, s.1 i = 1} :=
    (measurableSet_singleton (1 : ℝ)).preimage
      (Finset.measurable_sum Finset.univ fun i _ ↦ (measurable_pi_apply i).comp hm_lp)
  have h3 : MeasurableSet {s : NodeInnovation | s.2.1.2 ∈ Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (0 : ℝ) 1} :=
    (measurableSet_Ioo.prod measurableSet_Ioo).preimage
      (measurable_snd.comp (measurable_fst.comp measurable_snd))
  have h4 : MeasurableSet {s : NodeInnovation | r < goodMargin s} :=
    measurableSet_Ioi.preimage measurable_goodMargin
  exact h1.inter (h2.inter (h3.inter h4))

private lemma isRGoodStep_of_isAllRGoodNode {ω : TreeSpace} {r : ℝ}
    (hvalid : ∀ u : List Bool, (∀ i : Fin 3, 0 < (ω u).1 i) ∧ (∑ i : Fin 3, (ω u).1 i = 1) ∧
      (ω u).2.1.2 ∈ Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (0 : ℝ) 1)
    {w : List Bool} (hw : IsAllRGoodNode r (ω w)) (b : Bool) :
    IsRGoodStep ω r w b := by
  rw [isRGoodStep_iff_side, treeRight_def, treeRight_def,
    treeLeft_append_singleton_of_valid (hvalid w).1 (hvalid w).2.1 (hvalid w).2.2 b,
    treeSide_append_singleton_of_valid (hvalid w).1 (hvalid w).2.1 (hvalid w).2.2 b]
  have hS : 0 < treeSide ω w := treeSide_pos_of_valid hvalid w
  have hsum : (ω w).1.ofLp 0 + (ω w).1.ofLp 1 + (ω w).1.ofLp 2 = 1 := by
    simpa [Fin.sum_univ_three] using (hvalid w).2.1
  have hm := hw.2.2.2
  simp only [goodMargin, lt_min_iff] at hm
  rcases hm with ⟨hr1, hr2, hrx, hrx'⟩
  have h0 := (hvalid w).1 0; have h1 := (hvalid w).1 1; have h2 := (hvalid w).1 2
  have hx0 := (hvalid w).2.2.1.1; have hx1 := (hvalid w).2.2.1.2
  cases b <;> simp only [Bool.false_eq_true, ↓reduceIte]
  · refine ⟨by nlinarith, by nlinarith, by nlinarith⟩
  · refine ⟨by nlinarith, by nlinarith, by nlinarith⟩

private lemma exists_r_nodeMeasure_gt (p : unitInterval) :
    ∃ r : ℝ, 0 < r ∧ r < 1 / 2 ∧ (3 / 4 : ℝ) < (nodeMeasure p).real {s | IsAllRGoodNode r s} := by
  let A : ℕ → Set NodeInnovation := fun k ↦ {s | IsAllRGoodNode (1 / ((k : ℝ) + 4)) s}
  have hA_mono : Monotone A := fun i j hij s hs ↦ by
    refine ⟨hs.1, hs.2.1, hs.2.2.1, lt_of_le_of_lt ?_ hs.2.2.2⟩
    exact one_div_le_one_div_of_le (by positivity : (0 : ℝ) < (i : ℝ) + 4) (by gcongr)
  have hA_union : (⋃ k : ℕ, A k) =
      {s : NodeInnovation | (∀ i : Fin 3, 0 < s.1 i) ∧ (∑ i : Fin 3, s.1 i = 1) ∧
        s.2.1.2 ∈ Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (0 : ℝ) 1} := by
    ext s
    simp only [Set.mem_iUnion, Set.mem_ofPred_eq, A, IsAllRGoodNode]
    constructor
    · rintro ⟨k, h1, h2, h3, _⟩; exact ⟨h1, h2, h3⟩
    · rintro ⟨h1, h2, h3⟩
      have hgm : 0 < goodMargin s := by
        have h0 := h1 0; have hx0 := h3.1.1; have hx1 := h3.1.2
        exact lt_min (h1 1) (lt_min (h1 2) (lt_min (mul_pos h0 hx0) (mul_pos h0 (sub_pos.mpr hx1))))
      obtain ⟨k, hk⟩ := exists_nat_one_div_lt hgm
      refine ⟨k, h1, h2, h3, lt_of_le_of_lt
        (one_div_le_one_div_of_le (by positivity : (0 : ℝ) < (k : ℝ) + 1) ?_) hk⟩
      linarith
  have hU_one : nodeMeasure p (⋃ k : ℕ, A k) = 1 := by
    have hU_meas : MeasurableSet (⋃ k : ℕ, A k) :=
      MeasurableSet.iUnion fun k ↦ measurableSet_isAllRGoodNode _
    refine (prob_compl_eq_zero_iff hU_meas).mp ?_
    rw [hA_union, ← mem_ae_iff]
    exact ae_validNode_nodeMeasure p
  have htend : Tendsto (fun k : ℕ ↦ nodeMeasure p (A k)) atTop (𝓝 1) := by
    rw [← hU_one]; exact tendsto_measure_iUnion_atTop hA_mono
  have htend_real : Tendsto (fun k : ℕ ↦ (nodeMeasure p).real (A k)) atTop (𝓝 1) := by
    have ht := (ENNReal.continuousAt_toReal ENNReal.one_ne_top).tendsto.comp htend
    simpa only [Function.comp_def, measureReal_def, ENNReal.toReal_one] using ht
  obtain ⟨k, hk⟩ := (htend_real.eventually (Ioi_mem_nhds (by norm_num : (3 / 4 : ℝ) < 1))).exists
  refine ⟨1 / ((k : ℝ) + 4), by positivity, ?_, hk⟩
  rw [div_lt_div_iff₀ (by positivity) (by norm_num)]; linarith

private lemma measurable_decide_pred {α : Type*} [MeasurableSpace α] {P : α → Prop}
    [DecidablePred P] (hP : MeasurableSet {x : α | P x}) :
    Measurable fun x : α ↦ decide (P x) := by
  classical
  intro t _
  have heq : (fun x ↦ decide (P x)) ⁻¹' t =
      (if true ∈ t then {x | P x} else ∅) ∪ (if false ∈ t then {x | P x}ᶜ else ∅) := by
    ext x; by_cases hx : P x <;> simp [hx]
  rw [heq]
  split_ifs <;> simp [hP, hP.compl]

private lemma map_decide_eq_bernoulliSignMeasure {α : Type*} [MeasurableSpace α]
    (μ : Measure α) [IsProbabilityMeasure μ] {P : α → Prop} [DecidablePred P]
    (hP : MeasurableSet {x : α | P x}) :
    μ.map (fun x ↦ decide (P x)) =
      bernoulliSignMeasure ⟨μ.real {x | P x}, measureReal_nonneg, measureReal_le_one⟩ := by
  classical
  ext t ht_meas
  rw [Measure.map_apply (measurable_decide_pred hP) ht_meas, bernoulliSignMeasure_def,
    add_apply, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul,
    Measure.dirac_apply' _ ht_meas, Measure.dirac_apply' _ ht_meas]
  have hp_eq : (fun x ↦ decide (P x)) ⁻¹' t =
      (if true ∈ t then {x | P x} else ∅) ∪ (if false ∈ t then {x | P x}ᶜ else ∅) := by
    ext x; by_cases hx : P x <;> simp [hx]
  rw [hp_eq]
  have hmeas_real : ENNReal.ofReal (μ.real {x | P x}) = μ {x | P x} := by
    rw [measureReal_def, ENNReal.ofReal_toReal (measure_ne_top μ _)]
  have hmeas_compl : ENNReal.ofReal (1 - μ.real {x | P x}) = μ {x | P x}ᶜ := by
    rw [measureReal_def, ← ENNReal.toReal_one, ← measure_univ (μ := μ),
      ← ENNReal.toReal_sub_of_le (measure_mono (Set.subset_univ _)) (measure_ne_top μ _),
      ← measure_compl hP (measure_ne_top μ _), ENNReal.ofReal_toReal (measure_ne_top μ _)]
  by_cases ht : true ∈ t <;> by_cases hf : false ∈ t
  · simp only [ht, hf, ↓reduceIte, Set.union_compl_self, measure_univ, Set.indicator_of_mem,
      Pi.one_apply, mul_one, hmeas_real, hmeas_compl]
    rw [add_comm, measure_add_measure_compl hP, measure_univ]
  · simp [ht, hf, hmeas_real]
  · simp [ht, hf, hmeas_compl]
  · simp [ht, hf]

private lemma bernoulliSignMeasure_singleton_true (q : unitInterval) :
    bernoulliSignMeasure q {true} = ENNReal.ofReal (q : ℝ) := by
  rw [bernoulliSignMeasure_def, add_apply, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul,
    Measure.dirac_apply' _ (measurableSet_singleton true),
    Measure.dirac_apply' _ (measurableSet_singleton true)]
  simp

private def HasOpenPathTo (U : List Bool → Bool) : ℕ → List Bool → Prop
  | 0, w => U w = true
  | d + 1, w => U w = true ∧ (HasOpenPathTo U d (w ++ [false]) ∨ HasOpenPathTo U d (w ++ [true]))

private lemma hasOpenPathTo_shift (U : List Bool → Bool) (d : ℕ) (b : Bool) (w : List Bool) :
    HasOpenPathTo U d (b :: w) ↔ HasOpenPathTo (fun v ↦ U (b :: v)) d w := by
  induction d generalizing w with
  | zero => rfl
  | succ d ih =>
    simp only [HasOpenPathTo, List.cons_append]
    rw [ih (w ++ [false]), ih (w ++ [true])]

private lemma hasOpenPathTo_antitone {U : List Bool → Bool} {d : ℕ} {w : List Bool}
    (h : HasOpenPathTo U (d + 1) w) : HasOpenPathTo U d w := by
  induction d generalizing w with
  | zero => exact h.1
  | succ d ih =>
    rcases h with ⟨hw, h1 | h2⟩
    · exact ⟨hw, Or.inl (ih h1)⟩
    · exact ⟨hw, Or.inr (ih h2)⟩

private lemma measurableSet_hasOpenPathTo (d : ℕ) (w : List Bool) :
    MeasurableSet {U : List Bool → Bool | HasOpenPathTo U d w} := by
  induction d generalizing w with
  | zero => exact (measurableSet_singleton true).preimage (measurable_pi_apply w)
  | succ d ih =>
    exact ((measurableSet_singleton true).preimage (measurable_pi_apply w)).inter
      ((ih (w ++ [false])).union (ih (w ++ [true])))

private def survProb (q : ℝ) : ℕ → ℝ
  | 0 => q
  | d + 1 => q * (1 - (1 - survProb q d) ^ 2)

private lemma measureReal_hasOpenPathTo (q : unitInterval) (d : ℕ) :
    (Measure.infinitePi (fun _ : List Bool ↦ bernoulliSignMeasure q)).real
      {U : List Bool → Bool | HasOpenPathTo U d []} = survProb (q : ℝ) d := by
  let P := Measure.infinitePi (fun _ : List Bool ↦ bernoulliSignMeasure q)
  induction d with
  | zero =>
    have hpre0 : {U : List Bool → Bool | HasOpenPathTo U 0 []} =
        (fun U : List Bool → Bool ↦ U []) ⁻¹' ({true} : Set Bool) := by
      ext U; simp [HasOpenPathTo]
    rw [survProb, hpre0, measureReal_def,
      ← Measure.map_apply (measurable_pi_apply []) (measurableSet_singleton true)]
    have heval := Measure.infinitePi_map_eval (fun _ : List Bool ↦ bernoulliSignMeasure q) []
    rw [heval, bernoulliSignMeasure_singleton_true, ENNReal.toReal_ofReal (unitInterval.nonneg q)]
  | succ d ih =>
    let A : Set (List Bool → Bool) := {U | HasOpenPathTo U d []}
    have hA_meas : MeasurableSet A := measurableSet_hasOpenPathTo d []
    let split : (List Bool → Bool) → Bool × ((List Bool → Bool) × (List Bool → Bool)) :=
      fun U ↦ (U [], (fun v ↦ U (false :: v), fun v ↦ U (true :: v)))
    have hm_split : Measurable split :=
      (measurable_pi_apply []).prodMk
        ((measurable_pi_iff.mpr fun v ↦ measurable_pi_apply (false :: v)).prodMk
          (measurable_pi_iff.mpr fun v ↦ measurable_pi_apply (true :: v)))
    have hpre : {U : List Bool → Bool | HasOpenPathTo U (d + 1) []} =
        split ⁻¹' (({true} : Set Bool) ×ˢ (Aᶜ ×ˢ Aᶜ)ᶜ) := by
      ext U
      simp only [Set.mem_preimage, Set.mem_prod, Set.mem_singleton_iff, Set.mem_compl_iff,
        Set.mem_ofPred_eq, HasOpenPathTo, List.nil_append, split, A]
      rw [hasOpenPathTo_shift U d false [], hasOpenPathTo_shift U d true []]
      tauto
    have hmap := map_rootSplit_infinitePi (bernoulliSignMeasure q)
    rw [hpre, measureReal_def,
      ← Measure.map_apply hm_split
        ((measurableSet_singleton true).prod (hA_meas.compl.prod hA_meas.compl).compl),
      hmap, Measure.prod_prod]
    have hroot : (bernoulliSignMeasure q {true}).toReal = (q : ℝ) := by
      rw [bernoulliSignMeasure_singleton_true, ENNReal.toReal_ofReal (unitInterval.nonneg q)]
    have hcompl_pair : ((P.prod P) (Aᶜ ×ˢ Aᶜ)ᶜ).toReal = 1 - (1 - survProb (q : ℝ) d) ^ 2 := by
      have hp1 : (P.prod P) (Aᶜ ×ˢ Aᶜ)ᶜ = 1 - (P.prod P) (Aᶜ ×ˢ Aᶜ) := by
        rw [measure_compl (hA_meas.compl.prod hA_meas.compl) (measure_ne_top _ _), measure_univ]
      rw [hp1, Measure.prod_prod,
        ENNReal.toReal_sub_of_le (mul_le_one' prob_le_one prob_le_one) ENNReal.one_ne_top,
        ENNReal.toReal_one, ENNReal.toReal_mul]
      have hAc : (P Aᶜ).toReal = 1 - survProb (q : ℝ) d := by
        rw [measure_compl hA_meas (measure_ne_top _ _), measure_univ,
          ENNReal.toReal_sub_of_le prob_le_one ENNReal.one_ne_top,
          ENNReal.toReal_one, ← measureReal_def, ih]
      rw [hAc, sq]
    rw [ENNReal.toReal_mul, hroot, hcompl_pair, survProb]

private lemma survProb_ge {q : ℝ} (hq1 : 1 / 2 < q) (hq2 : q ≤ 1) (d : ℕ) :
    2 - 1 / q ≤ survProb q d ∧ survProb q d ≤ 1 := by
  have hq0 : 0 < q := by linarith
  induction d with
  | zero =>
    rw [survProb]
    refine ⟨?_, hq2⟩
    rw [sub_le_iff_le_add, ← mul_le_mul_iff_right₀ hq0]
    have hmul : (1 / q + survProb q 0) * q = 1 + q * q := by
      simp [survProb]; field_simp
    have hmul' : 1 + q * q = 1 + q ^ 2 := by ring
    nlinarith [sq_nonneg (q - 1), mul_div_cancel₀ (1 : ℝ) hq0.ne']
  | succ d ih =>
    rw [survProb]
    obtain ⟨hu1, hu2⟩ := ih
    refine ⟨?_, ?_⟩
    · have h1u : 0 ≤ 1 - survProb q d := sub_nonneg.mpr hu2
      have h1q : 1 / q - 1 ≥ 0 := by rw [ge_iff_le, sub_nonneg, one_le_div hq0]; exact hq2
      have hbd : 1 - survProb q d ≤ 1 / q - 1 := by linarith
      have hsq : (1 - survProb q d) ^ 2 ≤ (1 / q - 1) ^ 2 :=
        sq_le_sq' (by linarith) hbd
      have hid : q * (1 - (1 / q - 1) ^ 2) = 2 - 1 / q := by field_simp; ring
      nlinarith
    · nlinarith [sq_nonneg (1 - survProb q d)]

private lemma isClosed_apply_rayPrefix_eq_true (k : ℕ) :
    ∀ g : List Bool → Bool, IsClosed {α : ℕ → Bool | g (rayPrefix α k) = true} := by
  induction k with
  | zero =>
    intro g
    by_cases hg : g [] = true <;> simp [rayPrefix, hg]
  | succ k ih =>
    intro g
    have heq : {α : ℕ → Bool | g (rayPrefix α (k + 1)) = true} =
        ({α : ℕ → Bool | α k = false} ∩ {α | g (rayPrefix α k ++ [false]) = true}) ∪
          ({α : ℕ → Bool | α k = true} ∩ {α | g (rayPrefix α k ++ [true]) = true}) := by
      ext α; simp only [Set.mem_union, Set.mem_inter_iff, Set.mem_ofPred_eq, rayPrefix_succ]
      cases hα : α k <;> simp
    rw [heq]
    exact (((isClosed_singleton.preimage (continuous_apply k)).inter
        (ih fun u ↦ g (u ++ [false]))).union
      ((isClosed_singleton.preimage (continuous_apply k)).inter
        (ih fun u ↦ g (u ++ [true]))))

private lemma forall_hasOpenPathTo_iff_exists_ray (U : List Bool → Bool) :
    (∀ d : ℕ, HasOpenPathTo U d []) ↔ ∃ α : ℕ → Bool, ∀ n : ℕ, U (rayPrefix α n) = true := by
  constructor
  · intro hU
    have hfinite : ∀ (d : ℕ) (w : List Bool), HasOpenPathTo U d w →
        ∃ α : ℕ → Bool, ∀ k ≤ d, U (w ++ rayPrefix α k) = true := by
      intro d
      induction d with
      | zero =>
        intro w hw
        refine ⟨fun _ ↦ false, fun k hk ↦ ?_⟩
        obtain rfl : k = 0 := Nat.le_zero.mp hk
        simpa [HasOpenPathTo] using hw
      | succ d ih =>
        intro w ⟨hw, hch⟩
        have hstep_branch : ∀ (b : Bool), HasOpenPathTo U d (w ++ [b]) →
            ∃ α : ℕ → Bool, ∀ k ≤ d + 1, U (w ++ rayPrefix α k) = true := by
          intro b hb
          obtain ⟨α', hα'⟩ := ih (w ++ [b]) hb
          let α : ℕ → Bool := fun k ↦ Nat.casesOn k b α'
          have hpre_eq : ∀ k : ℕ, rayPrefix α (k + 1) = b :: rayPrefix α' k := fun k ↦ by
            induction k with
            | zero => rfl
            | succ k ihk => rw [rayPrefix_succ, ihk, rayPrefix_succ, List.cons_append]
          refine ⟨α, fun k hk ↦ ?_⟩
          cases k with
          | zero => simpa using hw
          | succ k =>
            rw [hpre_eq]
            simpa [List.singleton_append, List.append_assoc] using
              hα' k (Nat.succ_le_succ_iff.mp hk)
        rcases hch with h0 | h1
        · exact hstep_branch false h0
        · exact hstep_branch true h1
    let K : ℕ → Set (ℕ → Bool) := fun d ↦ {α | ∀ k ≤ d, U (rayPrefix α k) = true}
    have hK_cl : ∀ d, IsClosed (K d) := fun d ↦ by
      rw [show K d = ⋂ k ∈ Finset.range (d + 1), {α | U (rayPrefix α k) = true} by
        ext α; simp [K]]
      exact isClosed_biInter fun k _ ↦ isClosed_apply_rayPrefix_eq_true k U
    have hK_ne : ∀ d, (K d).Nonempty := fun d ↦ by
      obtain ⟨α, hα⟩ := hfinite d [] (hU d)
      exact ⟨α, fun k hk ↦ by simpa using hα k hk⟩
    have hK_anti : ∀ d, K (d + 1) ⊆ K d := fun d α hα k hk ↦ hα k (hk.trans (Nat.le_succ d))
    obtain ⟨α, hα⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
      K hK_anti hK_ne (hK_cl 0).isCompact hK_cl
    refine ⟨α, fun n ↦ ?_⟩
    exact (Set.mem_iInter.mp hα n) n le_rfl
  · rintro ⟨α, hα⟩ d
    have haux : ∀ (d k : ℕ), HasOpenPathTo U d (rayPrefix α k) := fun d ↦ by
      induction d with
      | zero => intro k; exact hα k
      | succ d ih =>
        intro k; refine ⟨hα k, ?_⟩
        cases hαk : α k
        · exact Or.inl (by simpa [rayPrefix_succ, hαk] using ih (k + 1))
        · exact Or.inr (by simpa [rayPrefix_succ, hαk] using ih (k + 1))
    exact haux d 0

/-! ### 4. Countable Disjoint Subtrees and Almost-Sure Existence of Good Rays -/

private def disjointWord (mv : ℕ × List Bool) : List Bool :=
  List.replicate mv.1 true ++ false :: mv.2

private lemma disjointWord_injective : Function.Injective disjointWord := by
  rintro ⟨m₁, v₁⟩ ⟨m₂, v₂⟩ h
  dsimp only [disjointWord] at h
  induction m₁ generalizing m₂ with
  | zero =>
    cases m₂ with
    | zero => simp_all
    | succ m₂ => simp [List.replicate_succ] at h
  | succ m₁ ih =>
    cases m₂ with
    | zero => simp [List.replicate_succ] at h
    | succ m₂ =>
      simp only [List.replicate_succ, List.cons_append, List.cons.injEq, true_and] at h
      obtain ⟨rfl, rfl⟩ := Prod.ext_iff.mp (ih m₂ h)
      rfl

/-- Almost-sure existence of an `(r, n₀)`-good binary ray:
for every `p : unitInterval`, there exists `r ∈ (0, 1 / 2)` such that `treeMeasure p`-almost
every `ω : TreeSpace` admits `n₀ : ℕ` and an `(r, n₀)`-good binary ray `α : ℕ → Bool`. -/
theorem claim_exists_good_ray (p : unitInterval) :
    ∃ r : ℝ, 0 < r ∧ r < 1 / 2 ∧
      ∀ᵐ ω ∂treeMeasure p, ∃ (n₀ : ℕ) (α : ℕ → Bool), IsRGoodRay ω r n₀ α := by
  classical
  obtain ⟨r, hr0, hr1, hq_gt⟩ := exists_r_nodeMeasure_gt p
  refine ⟨r, hr0, hr1, ?_⟩
  let A : Set NodeInnovation := {s | IsAllRGoodNode r s}
  have hA_meas : MeasurableSet A := measurableSet_isAllRGoodNode r
  let q : unitInterval := ⟨(nodeMeasure p).real A, measureReal_nonneg, measureReal_le_one⟩
  have hq_val : (q : ℝ) = (nodeMeasure p).real A := rfl
  let ν : Measure (List Bool → Bool) := Measure.infinitePi fun _ ↦ bernoulliSignMeasure q
  let B : Set (List Bool → Bool) := ⋂ d : ℕ, {U | HasOpenPathTo U d []}
  have hB_meas : MeasurableSet B := MeasurableSet.iInter fun d ↦ measurableSet_hasOpenPathTo d []
  let c : ℝ := 2 - 1 / (q : ℝ)
  have hq_half : 1 / 2 < (q : ℝ) := by linarith
  have hc_pos : 0 < c := by
    dsimp [c]; rw [sub_pos, div_lt_iff₀ (by linarith)]; linarith
  have hc_le_one : c ≤ 1 := by
    dsimp [c]
    have h1q : 1 ≤ 1 / (q : ℝ) := (one_le_div (by linarith)).mpr q.2.2
    linarith
  have hc_le_B : c ≤ ν.real B := by
    have hanti : Antitone fun d : ℕ ↦ {U : List Bool → Bool | HasOpenPathTo U d []} := by
      intro i j hij U hU
      induction hij with
      | refl => exact hU
      | @step k _ ih => exact ih (hasOpenPathTo_antitone hU)
    have hlim := tendsto_measure_iInter_atTop (μ := ν)
      (fun d ↦ (measurableSet_hasOpenPathTo d []).nullMeasurableSet) hanti
      ⟨0, measure_ne_top ν _⟩
    have hlim_real : Tendsto (fun d ↦ ν.real {U | HasOpenPathTo U d []}) atTop (𝓝 (ν.real B)) := by
      have ht := (ENNReal.continuousAt_toReal (measure_ne_top ν B)).tendsto.comp hlim
      simpa only [Function.comp_def, measureReal_def] using ht
    have hbound : ∀ d : ℕ, c ≤ ν.real {U | HasOpenPathTo U d []} := fun d ↦ by
      rw [measureReal_hasOpenPathTo]
      exact (survProb_ge hq_half q.2.2 d).1
    exact le_of_tendsto_of_tendsto' tendsto_const_nhds hlim_real hbound
  have hBc_le : ν Bᶜ ≤ ENNReal.ofReal (1 - c) := by
    have hcomp : ν Bᶜ = ENNReal.ofReal (1 - ν.real B) := by
      rw [measure_compl hB_meas (measure_ne_top ν _), measure_univ,
        ← ENNReal.ofReal_one, ← ENNReal.ofReal_toReal (measure_ne_top ν B),
        ← ENNReal.ofReal_sub 1 ENNReal.toReal_nonneg, measureReal_def]
    rw [hcomp]
    exact ENNReal.ofReal_le_ofReal (by linarith)
  let Φ : TreeSpace → ℕ → List Bool → Bool :=
    fun ω m v ↦ decide (IsAllRGoodNode r (ω (disjointWord (m, v))))
  have hm_Φ : Measurable Φ := by
    refine measurable_pi_iff.mpr fun m ↦ measurable_pi_iff.mpr fun v ↦ ?_
    exact (measurable_decide_pred hA_meas).comp (measurable_pi_apply (disjointWord (m, v)))
  have hlaw_Φ : (treeMeasure p).map Φ = Measure.infinitePi (fun _ : ℕ ↦ ν) := by
    let ψ₁ : TreeSpace → (ℕ × List Bool → NodeInnovation) := fun ω mv ↦ ω (disjointWord mv)
    let ψ₂ : (ℕ × List Bool → NodeInnovation) → (ℕ → TreeSpace) :=
      MeasurableEquiv.curry ℕ (List Bool) NodeInnovation
    let ψ₃ : (ℕ → TreeSpace) → (ℕ → List Bool → Bool) :=
      fun f m v ↦ decide (IsAllRGoodNode r (f m v))
    have hm1 : Measurable ψ₁ := measurable_pi_iff.mpr fun mv ↦ measurable_pi_apply _
    have hm2 : Measurable ψ₂ := (MeasurableEquiv.curry ℕ (List Bool) NodeInnovation).measurable
    have hm3 : Measurable ψ₃ := measurable_pi_iff.mpr fun m ↦
      measurable_pi_iff.mpr fun v ↦ (measurable_decide_pred hA_meas).comp
        ((measurable_pi_apply v).comp (measurable_pi_apply m))
    have hcomp : Φ = ψ₃ ∘ ψ₂ ∘ ψ₁ := rfl
    have hmap1 : (treeMeasure p).map ψ₁ =
        Measure.infinitePi (fun _ : ℕ × List Bool ↦ nodeMeasure p) := by
      rw [treeMeasure_def]
      exact Measure.map_infinitePi_infinitePi_of_inj
        (P := fun _ : List Bool ↦ nodeMeasure p) disjointWord_injective
    have hmap2 : ((treeMeasure p).map ψ₁).map ψ₂ =
        Measure.infinitePi (fun _ : ℕ ↦ treeMeasure p) := by
      rw [hmap1, treeMeasure_def]
      exact Measure.infinitePi_map_curry (fun (_ : ℕ) (_ : List Bool) ↦ nodeMeasure p)
    have hmap_sub : (treeMeasure p).map (fun ω v ↦ decide (IsAllRGoodNode r (ω v))) = ν := by
      rw [treeMeasure_def, Measure.infinitePi_map_pi (fun _ ↦ nodeMeasure p)
        (fun _ ↦ measurable_decide_pred hA_meas)]
      congr 1; funext _; exact map_decide_eq_bernoulliSignMeasure (nodeMeasure p) hA_meas
    rw [hcomp, ← Measure.map_map hm3 (hm2.comp hm1), ← Measure.map_map hm2 hm1, hmap2]
    exact (Measure.infinitePi_map_pi (μ := fun _ : ℕ ↦ treeMeasure p)
      (f := fun _ ω v ↦ decide (IsAllRGoodNode r (ω v))) fun _ ↦
        measurable_pi_iff.mpr fun v ↦
          (measurable_decide_pred hA_meas).comp (measurable_pi_apply v)).trans
      (by congr 1; funext _; exact hmap_sub)
  let Fail : ℕ → Set TreeSpace :=
    fun M ↦ {ω | ∀ m ∈ Finset.range M, Φ ω m ∉ B}
  have hFail_bd : ∀ M : ℕ, treeMeasure p (Fail M) ≤ (ENNReal.ofReal (1 - c)) ^ M := fun M ↦ by
    have hpre : Fail M = Φ ⁻¹' Set.pi (Finset.range M : Set ℕ) fun _ ↦ Bᶜ := rfl
    rw [hpre, ← Measure.map_apply hm_Φ
        (MeasurableSet.pi (Finset.countable_toSet _) fun _ _ ↦ hB_meas.compl),
      hlaw_Φ, Measure.infinitePi_pi _ fun _ _ ↦ hB_meas.compl, Finset.prod_const,
      Finset.card_range]
    exact pow_le_pow_left' hBc_le M
  have hFailAll : treeMeasure p (⋂ M : ℕ, Fail M) = 0 := by
    have hpow_lim : Tendsto (fun M : ℕ ↦ (ENNReal.ofReal (1 - c)) ^ M) atTop (𝓝 0) :=
      ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one (by
        rw [← ENNReal.ofReal_one, ENNReal.ofReal_lt_ofReal_iff zero_lt_one]; linarith)
    have hle0 : treeMeasure p (⋂ M : ℕ, Fail M) ≤ 0 :=
      le_of_tendsto_of_tendsto' tendsto_const_nhds hpow_lim fun M ↦
        (measure_mono (Set.iInter_subset Fail M)).trans (hFail_bd M)
    exact le_antisymm hle0 bot_le
  have hae_ex : ∀ᵐ ω ∂treeMeasure p, ∃ m : ℕ, Φ ω m ∈ B := by
    rw [ae_iff]
    refine measure_mono_null (fun ω hnot ↦ ?_) hFailAll
    rw [Set.mem_iInter]; intro M m _
    exact fun hmem ↦ hnot ⟨m, hmem⟩
  filter_upwards [hae_ex, ae_limitTreePermuton_subsquares p] with ω ⟨m, hmB⟩ ⟨hvalid, _, _⟩
  have hmU : ∀ d : ℕ, HasOpenPathTo (Φ ω m) d [] := Set.mem_iInter.mp hmB
  obtain ⟨α, hα⟩ := (forall_hasOpenPathTo_iff_exists_ray (Φ ω m)).mp hmU
  let β : ℕ → Bool := fun n ↦ if n < m then true else if n = m then false else α (n - (m + 1))
  have hβ_lt : ∀ t ≤ m, rayPrefix β t = List.replicate t true := fun t ht ↦ by
    induction t with
    | zero => rfl
    | succ t iht =>
      rw [rayPrefix_succ, iht (by omega), show β t = true by simp [β, show t < m by omega]]
      exact (List.replicate_add t 1 true).symm
  have hβ_m1 : rayPrefix β (m + 1) = List.replicate m true ++ [false] := by
    rw [rayPrefix_succ, hβ_lt m le_rfl]; simp [β]
  have hβ_shift : ∀ k : ℕ, rayPrefix β (m + 1 + k) = disjointWord (m, rayPrefix α k) := fun k ↦ by
    induction k with
    | zero => simpa [disjointWord] using hβ_m1
    | succ k ihk =>
      rw [← add_assoc, rayPrefix_succ, ihk]
      have hβ_k : β (m + 1 + k) = α k := by
        dsimp only [β]
        split_ifs with h1 h2
        · omega
        · omega
        · exact congrArg α (Nat.add_sub_cancel_left (m + 1) k)
      rw [hβ_k]
      dsimp only [disjointWord]
      rw [rayPrefix_succ, List.append_assoc, List.cons_append]
  refine ⟨m + 1, β, fun n hn ↦ ?_⟩
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn
  have hgood_node : IsAllRGoodNode r (ω (rayPrefix β (m + 1 + k))) := by
    rw [hβ_shift k]
    have hΦ := hα k
    simpa [Φ, decide_eq_true_eq] using hΦ
  exact isRGoodStep_of_isAllRGoodNode hvalid hgood_node (β (m + 1 + k))

/-! ### 5. Compact-Projection Measurability and Almost-Sure Lipschitz Points -/

private def ConeSet (x₀ y₀ C : ℝ) : Set (ℝ × ℝ) :=
  {p : ℝ × ℝ | |p.2 - y₀| ≤ C * |p.1 - x₀|}

private lemma isClosed_coneSet (x₀ y₀ C : ℝ) : IsClosed (ConeSet x₀ y₀ C) :=
  isClosed_le (continuous_abs.comp (continuous_snd.sub continuous_const))
    (continuous_const.mul (continuous_abs.comp (continuous_fst.sub continuous_const)))

private lemma mem_support_of_cone_measure_eq_one {μ : Permuton} {x₀ y₀ C : ℝ}
    (hx₀ : x₀ ∈ Set.Icc (0 : ℝ) 1) (hy₀ : y₀ ∈ Set.Icc (0 : ℝ) 1) (hC : 0 < C)
    (hcone : μ.toMeasure (ConeSet x₀ y₀ C) = 1) :
    IsSupportLipschitzAt μ x₀ y₀ := by
  have hcompl0 : μ.toMeasure (ConeSet x₀ y₀ C)ᶜ = 0 :=
    (prob_compl_eq_zero_iff (isClosed_coneSet x₀ y₀ C).measurableSet).mpr hcone
  have hsupp_sub : μ.toMeasure.support ⊆ ConeSet x₀ y₀ C :=
    Measure.support_subset_of_isClosed (isClosed_coneSet x₀ y₀ C) hcompl0
  have hpt_supp : (x₀, y₀) ∈ μ.toMeasure.support := by
    rw [Measure.support_eq_forall_isOpen]
    intro U hU_mem hU_open
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hU_open _ hU_mem
    let δ : ℝ := min (1 / 2) (min (ε / 2) (ε / (2 * C)))
    have hδ_pos : 0 < δ := lt_min (by positivity) (lt_min (by positivity) (by positivity))
    have hδ_half : δ ≤ 1 / 2 := min_le_left _ _
    let I : Set ℝ := Set.Ioo (x₀ - δ) (x₀ + δ) ∩ Set.Icc (0 : ℝ) 1
    have hsub_I : ∃ a : ℝ, Set.Icc a (a + δ / 2) ⊆ I ∧ 0 ≤ a ∧ a + δ / 2 ≤ 1 := by
      by_cases hx_half : x₀ ≤ 1 / 2
      · refine ⟨x₀ + δ / 4, fun t ht ↦ ⟨⟨by linarith [ht.1], by linarith [ht.2]⟩,
          ⟨by linarith [hx₀.1, ht.1], by linarith [ht.2, hδ_half]⟩⟩,
          by linarith [hx₀.1], by linarith [hδ_half]⟩
      · refine ⟨x₀ - 3 * δ / 4, fun t ht ↦ ⟨⟨by linarith [ht.1], by linarith [ht.2]⟩,
          ⟨by linarith [hx_half, hδ_half, ht.1], by linarith [hx₀.2, ht.2]⟩⟩,
          by linarith [hx_half, hδ_half], by linarith [hx₀.2]⟩
    obtain ⟨a, ha_sub, ha0, ha1⟩ := hsub_I
    have hstrip_pos : 0 < μ.toMeasure (I ×ˢ Set.univ) := by
      have hreal : μ.toMeasure.real (Set.Icc a (a + δ / 2) ×ˢ Set.Icc (0 : ℝ) 1) = δ / 2 := by
        have hr := μ.isPermuton.measureReal_Icc_prod_Icc_fst ha0 (by linarith) ha1
        linarith
      have hsub_strip : Set.Icc a (a + δ / 2) ×ˢ Set.Icc (0 : ℝ) 1 ⊆ I ×ˢ Set.univ :=
        Set.prod_mono ha_sub (Set.subset_univ _)
      have hpos_r : 0 < μ.toMeasure.real (I ×ˢ Set.univ) :=
        (by linarith : (0 : ℝ) < δ / 2).trans_le
          (hreal ▸ measureReal_mono hsub_strip (measure_ne_top _ _))
      by_contra h0
      have hz : μ.toMeasure (I ×ˢ Set.univ) = 0 := le_antisymm (not_lt.mp h0) bot_le
      simp [measureReal_def, hz] at hpos_r
    have hsub_ball : (I ×ˢ Set.univ) ∩ ConeSet x₀ y₀ C ⊆ U := by
      rintro ⟨x, y⟩ ⟨⟨hxI, _⟩, hcone_pt⟩
      refine hball ?_
      have hx_dist : |x - x₀| < δ := abs_lt.mpr ⟨by linarith [hxI.1.1], by linarith [hxI.1.2]⟩
      have hδ1 : δ ≤ ε / 2 := (min_le_right _ _).trans (min_le_left _ _)
      have hδ2 : δ ≤ ε / (2 * C) := (min_le_right _ _).trans (min_le_right _ _)
      have hdx : |x - x₀| < ε := hx_dist.trans_le (hδ1.trans (by linarith))
      have hdy : |y - y₀| < ε := by
        have h1 : C * |x - x₀| < C * (ε / (2 * C)) :=
          mul_lt_mul_of_pos_left (hx_dist.trans_le hδ2) hC
        have h2 : C * (ε / (2 * C)) = ε / 2 := by field_simp
        exact (hcone_pt.trans_lt (h2 ▸ h1)).trans (by linarith)
      rw [Metric.mem_ball, Prod.dist_eq, Real.dist_eq, Real.dist_eq]
      exact max_lt hdx hdy
    have hinter_eq :
        μ.toMeasure ((I ×ˢ Set.univ) ∩ ConeSet x₀ y₀ C) = μ.toMeasure (I ×ˢ Set.univ) := by
      have hdiff : μ.toMeasure ((I ×ˢ Set.univ) \ ConeSet x₀ y₀ C) = 0 :=
        measure_mono_null (fun _ hx ↦ hx.2) hcompl0
      have hu := measure_inter_add_sdiff (I ×ˢ Set.univ) (isClosed_coneSet x₀ y₀ C).measurableSet
        (μ := μ.toMeasure)
      rw [hdiff, add_zero] at hu
      exact hu
    exact hstrip_pos.trans_le (hinter_eq ▸ measure_mono hsub_ball)
  exact ⟨hx₀, hy₀, hpt_supp, C, hC, fun x y hxy ↦ hsupp_sub hxy⟩

private def closedLipRel (C : ℝ) :
    Set (Permuton × ↥(Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1)) :=
  {q | q.1.toMeasure (ConeSet q.2.1.1 q.2.1.2 C) = 1}

private lemma isClosed_closedLipRel {C : ℝ} (hC : 0 < C) : IsClosed (closedLipRel C) := by
  rw [← isSeqClosed_iff_isClosed]
  intro u q hu hlim
  have hμ : Tendsto (fun n ↦ (u n).1) atTop (𝓝 q.1) := continuous_fst.tendsto q |>.comp hlim
  have hz : Tendsto (fun n ↦ (u n).2.1) atTop (𝓝 q.2.1) :=
    (continuous_subtype_val.comp continuous_snd).tendsto q |>.comp hlim
  rw [Permuton.isClosedEmbedding_toProbMeasure.tendsto_nhds_iff] at hμ
  have hcompl_zero : q.1.toMeasure (ConeSet q.2.1.1 q.2.1.2 C)ᶜ = 0 := by
    let G : ℕ → Set (ℝ × ℝ) := fun m ↦
      {p : ℝ × ℝ | C * |p.1 - q.2.1.1| + 1 / ((m : ℝ) + 1) < |p.2 - q.2.1.2|}
    have hG_open : ∀ m, IsOpen (G m) := fun m ↦
      isOpen_lt
        ((continuous_const.mul (continuous_abs.comp (continuous_fst.sub continuous_const))).add
          continuous_const) (continuous_abs.comp (continuous_snd.sub continuous_const))
    have hG_zero : ∀ m, q.1.toMeasure (G m) = 0 := fun m ↦ by
      let ε : ℝ := 1 / ((1 + C) * ((m : ℝ) + 1))
      have hε : 0 < ε := by positivity
      have hev : ∀ᶠ n in atTop,
          ((u n).1.toProbMeasure : Measure (ℝ × ℝ)) (G m) = 0 := by
        filter_upwards [Metric.tendsto_nhds.mp hz ε hε] with n hn
        rw [Permuton.toMeasure_toProbMeasure]
        have hsub : G m ⊆ (ConeSet (u n).2.1.1 (u n).2.1.2 C)ᶜ := fun p hp ↦ by
          simp only [Set.mem_compl_iff, ConeSet, Set.mem_ofPred_eq, not_le]
          rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq] at hn
          have hx_err : |(u n).2.1.1 - q.2.1.1| < ε := (le_max_left _ _).trans_lt hn
          have hy_err : |(u n).2.1.2 - q.2.1.2| < ε := (le_max_right _ _).trans_lt hn
          have hC1 : C * |p.1 - (u n).2.1.1| ≤
              C * |p.1 - q.2.1.1| + C * |(u n).2.1.1 - q.2.1.1| := by
            have := mul_le_mul_of_nonneg_left (abs_sub_le p.1 q.2.1.1 (u n).2.1.1) hC.le
            rw [abs_sub_comm q.2.1.1 (u n).2.1.1] at this
            linarith
          have h2 : |p.2 - q.2.1.2| ≤ |p.2 - (u n).2.1.2| + |(u n).2.1.2 - q.2.1.2| := by
            have := abs_sub_le p.2 (u n).2.1.2 q.2.1.2
            linarith
          have hCx : C * |(u n).2.1.1 - q.2.1.1| < C * ε := mul_lt_mul_of_pos_left hx_err hC
          have herr : ε + C * ε = 1 / ((m : ℝ) + 1) := by dsimp [ε]; field_simp
          have hp' : C * |p.1 - q.2.1.1| + 1 / ((m : ℝ) + 1) < |p.2 - q.2.1.2| := hp
          linarith
        have hu_compl : (u n).1.toMeasure (ConeSet (u n).2.1.1 (u n).2.1.2 C)ᶜ = 0 :=
          (prob_compl_eq_zero_iff (isClosed_coneSet _ _ _).measurableSet).mpr (hu n)
        exact measure_mono_null hsub hu_compl
      have hlim_G := ProbabilityMeasure.le_liminf_measure_open_of_tendsto hμ (hG_open m)
      have h0 : (q.1.toProbMeasure : Measure (ℝ × ℝ)) (G m) = 0 := le_antisymm
        (hlim_G.trans_eq (Filter.Tendsto.liminf_eq
          (tendsto_const_nhds.congr' (hev.mono fun _ h ↦ h.symm)))) bot_le
      rwa [Permuton.toMeasure_toProbMeasure] at h0
    have hU_eq : (ConeSet q.2.1.1 q.2.1.2 C)ᶜ = ⋃ m : ℕ, G m := by
      ext p
      simp only [Set.mem_compl_iff, ConeSet, not_le, Set.mem_iUnion, Set.mem_ofPred_eq, G]
      constructor
      · intro h
        obtain ⟨m, hm⟩ := exists_nat_one_div_lt (sub_pos.mpr h)
        exact ⟨m, by linarith⟩
      · rintro ⟨m, hm⟩
        have hm_pos : (0 : ℝ) < 1 / ((m : ℝ) + 1) := by positivity
        linarith
    rw [hU_eq]
    exact measure_iUnion_null hG_zero
  exact (prob_compl_eq_zero_iff (isClosed_coneSet _ _ _).measurableSet).mp hcompl_zero

private def closedLipSet (C : ℝ) : Set Permuton :=
  Prod.fst '' closedLipRel C

private lemma isClosed_closedLipSet {C : ℝ} (hC : 0 < C) : IsClosed (closedLipSet C) := by
  have _ : CompactSpace ↥(Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1) :=
    isCompact_iff_compactSpace.mp (isCompact_Icc.prod isCompact_Icc)
  exact isClosedMap_fst_of_compactSpace _ (isClosed_closedLipRel hC)

/-- Almost surely under `biasedBrownianSeparablePermutonLaw p`, there exists a point
`(x₀, y₀) ∈ μ.toMeasure.support` satisfying `IsSupportLipschitzAt μ x₀ y₀`. -/
theorem ae_exists_support_lipschitzAt_brownianSeparable (p : unitInterval) :
    ∀ᵐ μ ∂(biasedBrownianSeparablePermutonLaw p),
      ∃ x₀ y₀ : ℝ, IsSupportLipschitzAt μ x₀ y₀ := by
  let E : Set Permuton := ⋃ k : ℕ, closedLipSet ((k : ℝ) + 1)
  have hE_meas : MeasurableSet E :=
    MeasurableSet.iUnion fun k ↦
      (isClosed_closedLipSet (by positivity : (0 : ℝ) < (k : ℝ) + 1)).measurableSet
  have hE_sub : ∀ μ ∈ E, ∃ x₀ y₀ : ℝ, IsSupportLipschitzAt μ x₀ y₀ := by
    rintro μ hμ
    rw [Set.mem_iUnion] at hμ
    obtain ⟨k, ⟨ν₀, ⟨z₀, hz₀_mem⟩⟩, hcone, hfst⟩ := hμ
    dsimp only at hfst
    subst hfst
    exact ⟨z₀.1, z₀.2, mem_support_of_cone_measure_eq_one hz₀_mem.1 hz₀_mem.2
      (by positivity : (0 : ℝ) < (k : ℝ) + 1) hcone⟩
  obtain ⟨r, hr0, hr1, hae_ray⟩ := claim_exists_good_ray p
  have hae_tree : ∀ᵐ ω ∂treeMeasure p, limitTreePermuton ω ∈ E := by
    filter_upwards [hae_ray, ae_limitTreePermuton_subsquares p] with ω ⟨n₀, α, hgood⟩
      ⟨hvalid, _, hloc⟩
    obtain ⟨x₀, y₀, _, _, hx₀, hy₀, _, C, _, hlip⟩ :=
      claim_good_implies_lip hr0 hr1 hvalid hloc hgood
    obtain ⟨k, hk⟩ := exists_nat_ge C
    have hcone : (limitTreePermuton ω).toMeasure (ConeSet x₀ y₀ ((k : ℝ) + 1)) = 1 := by
      have hcompl0 : (limitTreePermuton ω).toMeasure (ConeSet x₀ y₀ ((k : ℝ) + 1))ᶜ = 0 := by
        have hsub_compl : (ConeSet x₀ y₀ ((k : ℝ) + 1))ᶜ ⊆
            (limitTreePermuton ω).toMeasure.supportᶜ := fun ⟨x, y⟩ hnot hsupp ↦ hnot <| by
          have h1 : |y - y₀| ≤ C * |x - x₀| := hlip x y hsupp
          have h2 : C * |x - x₀| ≤ ((k : ℝ) + 1) * |x - x₀| :=
            mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)
          exact h1.trans h2
        exact measure_mono_null hsub_compl Measure.measure_compl_support
      exact (prob_compl_eq_zero_iff (isClosed_coneSet x₀ y₀ ((k : ℝ) + 1)).measurableSet).mp
        hcompl0
    exact Set.mem_iUnion.mpr
      ⟨k, ⟨limitTreePermuton ω, ⟨(x₀, y₀), hx₀, hy₀⟩⟩, hcone, rfl⟩
  have hE_one : biasedBrownianSeparablePermutonLaw p E = 1 := by
    rw [← (hasLaw_limitTreePermuton p).map_eq,
      Measure.map_apply measurable_limitTreePermuton hE_meas]
    have hpre_ae : limitTreePermuton ⁻¹' E ∈ ae (treeMeasure p) := hae_tree
    exact (prob_compl_eq_zero_iff (hE_meas.preimage measurable_limitTreePermuton)).mp
      (mem_ae_iff.mp hpre_ae)
  have hae_E : ∀ᵐ μ ∂(biasedBrownianSeparablePermutonLaw p), μ ∈ E :=
    mem_ae_iff.mpr ((prob_compl_eq_zero_iff hE_meas).mpr hE_one)
  exact hae_E.mono hE_sub

/-- Almost surely under `biasedBrownianSeparablePermutonLaw p`, there exists an almost-everywhere
measure-preserving bijection `f : ℝ → ℝ` whose graph measure equals `μ.toMeasure` and a point
`x₀ ∈ [0, 1]` at which `f` is pointwise Lipschitz on `[0, 1]`. -/
theorem ae_exists_lipschitzAt_brownianSeparable (p : unitInterval) :
    ∀ᵐ μ ∂(biasedBrownianSeparablePermutonLaw p),
      ∃ (f : ℝ → ℝ) (hf : IsAEMeasurePreservingBijection f),
        μ = Permuton.ofMeasurePreserving f hf.measurePreserving ∧
          ∃ x₀ ∈ Set.Icc (0 : ℝ) 1, IsPointwiseLipschitzAt f x₀ := by
  filter_upwards [ae_exists_support_lipschitzAt_brownianSeparable p,
    ae_exists_isAEMeasurePreservingBijection_biasedBrownianSeparable p]
    with μ ⟨x₀, y₀, hsupp⟩ ⟨f₀, hf₀, hμ⟩
  obtain ⟨f, hf, hμ', _, _, hlip⟩ := claim_good_implies_lip_bijection hsupp hf₀ hμ
  exact ⟨f, hf, hμ', x₀, hsupp.1, hlip⟩

end Papers.arxiv_2605_02298
