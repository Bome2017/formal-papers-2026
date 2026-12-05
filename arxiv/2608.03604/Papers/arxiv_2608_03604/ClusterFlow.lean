module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gabriel Dooley, Camden Kilton, Brynley
   Needham, Graham Walther, Todd R. Young, "Population Structures with Positive Feedback and
   Asymmetric Division", arXiv:2608.03604 (v1), https://arxiv.org/abs/2608.03604v1. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Convex.StdSimplex
public import Papers.arxiv_2608_03604.ClusterDynamics

import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Order.OrderClosed

/-!
# Time-Rescaled Cluster Flow and Standard-Simplex Return Map

This module constructs the time-rescaled cluster flow and Poincaré return map on Mathlib's
canonical standard simplex (`Convexity.StdSimplex ℝ (Fin q)`) used in the Brouwer fixed-point
proof of Theorem 2.5 (`GeneralExistence.lean`):

- `Papers.arxiv_2608_03604.initDaughter`, `Papers.arxiv_2608_03604.initMother`: cumulative
  phase coordinates induced by a gap vector `y` in the standard simplex.
- `Papers.arxiv_2608_03604.clusterFlow`, `Papers.arxiv_2608_03604.clusterTraj`: continuous
  monotone cluster ODE flow over all `t ≥ 0` under `HasPositiveClusterSpeed ρ p q`.
- `Papers.arxiv_2608_03604.divTime`, `Papers.arxiv_2608_03604.simplexMap`: continuous
  return-time function and self-map of the standard simplex.
- `Papers.arxiv_2608_03604.isClusterODESolutionOn_clusterTraj`: verification that
  `clusterTraj` solves `IsClusterODESolutionOn P ρ ... 0 τ` for any `0 ≤ τ`.
-/

public section

open Filter MeasureTheory
open scoped Topology Interval

namespace Papers.arxiv_2608_03604

section FlowConstruction

variable {p q : ℕ}

private lemma stdSimplex_sum_eq_one
    {y : Fin q → ℝ} (hy : y ∈ Set.range (fun t : Convexity.StdSimplex ℝ (Fin q) ↦
      (t.weights : Fin q → ℝ))) :
    ∑ i : Fin q, y i = 1 := by
  rcases hy with ⟨t, rfl⟩
  exact t.total_of_fintype

private lemma stdSimplex_nonneg
    {y : Fin q → ℝ} (hy : y ∈ Set.range (fun t : Convexity.StdSimplex ℝ (Fin q) ↦
      (t.weights : Fin q → ℝ))) (i : Fin q) :
    0 ≤ y i := by
  rcases hy with ⟨t, rfl⟩
  exact t.weights_nonneg i

private lemma continuous_finset_sum_real {α ι : Type*} [TopologicalSpace α]
    (s : Finset ι) (f : ι → α → ℝ) (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun a ↦ ∑ i ∈ s, f i a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [continuous_const]
  | @insert k s' hk ih =>
    have heq : (fun a ↦ ∑ i ∈ insert k s', f i a) = fun a ↦ f k a + ∑ i ∈ s', f i a := by
      ext a; exact Finset.sum_insert hk
    rw [heq]
    exact (hf k (Finset.mem_insert_self k s')).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma measurable_finset_sum_nat {α ι : Type*} [MeasurableSpace α]
    (s : Finset ι) (f : ι → α → ℕ) (hf : ∀ i ∈ s, Measurable (f i)) :
    Measurable (fun a ↦ ∑ i ∈ s, f i a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [measurable_const]
  | @insert k s' hk ih =>
    have heq : (fun a ↦ ∑ i ∈ insert k s', f i a) = fun a ↦ f k a + ∑ i ∈ s', f i a := by
      ext a; exact Finset.sum_insert hk
    rw [heq]
    exact (hf k (Finset.mem_insert_self k s')).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-! ### Uniform Speed Bounds -/

private noncomputable def respSpeedSet (ρ : ℝ → ℝ) (p q : ℕ) : Finset ℝ :=
  (Finset.range (p + q + 1)).image fun k : ℕ ↦ 1 + ρ ((k : ℝ) / ((p + q : ℕ) : ℝ))

private lemma respSpeedSet_nonempty (ρ : ℝ → ℝ) (p q : ℕ) : (respSpeedSet ρ p q).Nonempty :=
  ⟨1 + ρ ((0 : ℕ) / ((p + q : ℕ) : ℝ)),
    Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr (Nat.succ_pos _), rfl⟩⟩

private noncomputable def vmin (ρ : ℝ → ℝ) (p q : ℕ) : ℝ :=
  (respSpeedSet ρ p q).min' (respSpeedSet_nonempty ρ p q)

private noncomputable def vmax (ρ : ℝ → ℝ) (p q : ℕ) : ℝ :=
  (respSpeedSet ρ p q).max' (respSpeedSet_nonempty ρ p q)

private noncomputable def cmin (ρ : ℝ → ℝ) (p q : ℕ) : ℝ := min 1 (vmin ρ p q)

private lemma vmin_pos {ρ : ℝ → ℝ} (hspeed : HasPositiveClusterSpeed ρ p q) : 0 < vmin ρ p q := by
  rw [vmin, Finset.lt_min'_iff]; intro v hv
  rcases Finset.mem_image.mp hv with ⟨k, hk, rfl⟩
  exact hspeed k (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))

private lemma vmin_le_speed (ρ : ℝ → ℝ) {k : ℕ} (hk : k ≤ p + q) :
    vmin ρ p q ≤ 1 + ρ ((k : ℝ) / ((p + q : ℕ) : ℝ)) := by
  unfold vmin
  exact Finset.min'_le (respSpeedSet ρ p q) _
    (Finset.mem_image.mpr ⟨k, Finset.mem_range.mpr (Nat.lt_succ_of_le hk), rfl⟩)

private lemma speed_le_vmax (ρ : ℝ → ℝ) {k : ℕ} (hk : k ≤ p + q) :
    1 + ρ ((k : ℝ) / ((p + q : ℕ) : ℝ)) ≤ vmax ρ p q := by
  unfold vmax
  exact Finset.le_max' (respSpeedSet ρ p q) _
    (Finset.mem_image.mpr ⟨k, Finset.mem_range.mpr (Nat.lt_succ_of_le hk), rfl⟩)

private lemma cmin_pos {ρ : ℝ → ℝ} (hspeed : HasPositiveClusterSpeed ρ p q) : 0 < cmin ρ p q :=
  lt_min zero_lt_one (vmin_pos hspeed)

private lemma cmin_le_one (ρ : ℝ → ℝ) (p q : ℕ) : cmin ρ p q ≤ 1 := min_le_left _ _
private lemma cmin_le_vmin (ρ : ℝ → ℝ) (p q : ℕ) : cmin ρ p q ≤ vmin ρ p q := min_le_right _ _

attribute [local irreducible] vmin vmax cmin

/-! ### Initial Daughter and Mother Coordinates from Simplex Gaps -/

/-- Cumulative daughter phase $D_i(0) = \sum_{k < i} y_k$ induced by gap weights
`y : Fin q → ℝ`. -/
@[expose] def initDaughter (y : Fin q → ℝ) (i : Fin q) : ℝ :=
  ∑ k ∈ Finset.univ.filter (fun k : Fin q ↦ k.val < i.val), y k

/-- Initial mother phase $M_j(0) = D_{q - p + j}(0)$ synchronized with the last `p` daughter
clusters. -/
@[expose] def initMother (hpq : p ≤ q) (y : Fin q → ℝ) (j : Fin p) : ℝ :=
  initDaughter y ⟨q - p + j.val, by omega⟩

@[simp]
theorem initMother_apply (hpq : p ≤ q) (y : Fin q → ℝ) (j : Fin p) :
    initMother hpq y j = initDaughter y ⟨q - p + j.val, by omega⟩ := rfl

@[simp]
theorem initDaughter_zero (hq : 0 < q) (y : Fin q → ℝ) :
    initDaughter y ⟨0, hq⟩ = 0 := by simp [initDaughter]

theorem initDaughter_succ (y : Fin q → ℝ) (k : ℕ) (hk : k + 1 < q) :
    initDaughter y ⟨k + 1, hk⟩ = initDaughter y ⟨k, by omega⟩ + y ⟨k, by omega⟩ := by
  have hfilter : (Finset.univ.filter fun i : Fin q ↦ i.val < k + 1) =
      insert ⟨k, by omega⟩ (Finset.univ.filter fun i : Fin q ↦ i.val < k) := by
    ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Fin.ext_iff]; omega
  rw [initDaughter, hfilter, Finset.sum_insert (by simp), add_comm]; rfl

theorem initDaughter_last (hq : 0 < q) {y : Fin q → ℝ}
    (hy : y ∈ Set.range (fun t : Convexity.StdSimplex ℝ (Fin q) ↦ (t.weights : Fin q → ℝ))) :
    initDaughter y ⟨q - 1, by omega⟩ + y ⟨q - 1, by omega⟩ = 1 := by
  have hiff : ∀ i : Fin q, i.val < q - 1 ↔ i ≠ ⟨q - 1, by omega⟩ := by
    intro i; rw [ne_eq, Fin.ext_iff]; dsimp only; have := i.isLt; omega
  have hfilter : (Finset.univ.filter fun i : Fin q ↦ i.val < q - 1) =
      Finset.univ.erase ⟨q - 1, by omega⟩ := by
    ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, hiff]; tauto
  rw [initDaughter, hfilter, add_comm,
    Finset.add_sum_erase Finset.univ y (Finset.mem_univ _)]
  exact stdSimplex_sum_eq_one hy

theorem initDaughter_monotone {y : Fin q → ℝ}
    (hy : y ∈ Set.range (fun t : Convexity.StdSimplex ℝ (Fin q) ↦ (t.weights : Fin q → ℝ))) :
    Monotone (initDaughter y) := by
  intro i₁ i₂ hi
  refine Finset.sum_le_sum_of_subset_of_nonneg (fun k hk ↦ ?_)
    (fun k _ _ ↦ stdSimplex_nonneg hy k)
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢; exact hk.trans_le hi

theorem initDaughter_mem_Icc (hq : 0 < q) {y : Fin q → ℝ}
    (hy : y ∈ Set.range (fun t : Convexity.StdSimplex ℝ (Fin q) ↦ (t.weights : Fin q → ℝ)))
    (i : Fin q) : initDaughter y i ∈ Set.Icc (0 : ℝ) 1 := by
  refine ⟨Finset.sum_nonneg fun k _ ↦ stdSimplex_nonneg hy k, ?_⟩
  have hle : initDaughter y i ≤ initDaughter y ⟨q - 1, by omega⟩ :=
    initDaughter_monotone hy (Nat.le_pred_of_lt i.isLt)
  linarith [initDaughter_last hq hy, stdSimplex_nonneg hy ⟨q - 1, by omega⟩]

theorem initDaughter_strictMono_of_pos {y : Fin q → ℝ} (hy : ∀ i, 0 < y i) :
    StrictMono (initDaughter y) := by
  intro i₁ i₂ hi
  have hsub : insert i₁ (Finset.univ.filter fun k : Fin q ↦ k.val < i₁.val) ⊆
      Finset.univ.filter fun k : Fin q ↦ k.val < i₂.val := by
    intro k hk; simp only [Finset.mem_insert, Finset.mem_filter, Finset.mem_univ,
      true_and] at hk ⊢
    rcases hk with rfl | hk
    · exact hi
    · exact hk.trans hi
  have hsum : y i₁ + initDaughter y i₁ ≤ initDaughter y i₂ := by
    rw [initDaughter, ← Finset.sum_insert (by simp)]
    exact Finset.sum_le_sum_of_subset_of_nonneg hsub fun k _ _ ↦ le_of_lt (hy k)
  linarith [hy i₁]

private lemma continuous_initDaughter (i : Fin q) :
    Continuous (fun y : Fin q → ℝ ↦ initDaughter y i) :=
  continuous_finset_sum_real _ _ fun k _ ↦ continuous_apply k

/-! ### Time-Rescaled Responsive Clock and Cluster Flow -/

private noncomputable def unitSignalingCount (P : RegionParams) (hpq : p ≤ q)
    (y : Fin q → ℝ) (s : ℝ) : ℕ := by
  classical
  exact (Finset.univ.filter fun i : Fin q ↦ initDaughter y i + s ∈ P.signalingRegion).card +
    (Finset.univ.filter fun j : Fin p ↦ initMother hpq y j + s ∈ P.signalingRegion).card

private lemma unitSignalingCount_le (P : RegionParams) (hpq : p ≤ q)
    (y : Fin q → ℝ) (s : ℝ) : unitSignalingCount P hpq y s ≤ p + q := by
  classical
  unfold unitSignalingCount
  have hd :
      (Finset.univ.filter fun i : Fin q ↦ initDaughter y i + s ∈ P.signalingRegion).card ≤ q :=
    (Finset.card_filter_le _ _).trans_eq (Finset.card_fin q)
  have hm :
      (Finset.univ.filter fun j : Fin p ↦ initMother hpq y j + s ∈ P.signalingRegion).card ≤ p :=
    (Finset.card_filter_le _ _).trans_eq (Finset.card_fin p)
  omega

private noncomputable def respVel (P : RegionParams) (ρ : ℝ → ℝ) (hpq : p ≤ q)
    (y : Fin q → ℝ) (s : ℝ) : ℝ :=
  1 + ρ ((unitSignalingCount P hpq y s : ℝ) / ((p + q : ℕ) : ℝ))

private lemma vmin_le_respVel (P : RegionParams) (ρ : ℝ → ℝ) (hpq : p ≤ q)
    (y : Fin q → ℝ) (s : ℝ) : vmin ρ p q ≤ respVel P ρ hpq y s :=
  vmin_le_speed ρ (unitSignalingCount_le P hpq y s)

private lemma respVel_le_vmax (P : RegionParams) (ρ : ℝ → ℝ) (hpq : p ≤ q)
    (y : Fin q → ℝ) (s : ℝ) : respVel P ρ hpq y s ≤ vmax ρ p q :=
  speed_le_vmax ρ (unitSignalingCount_le P hpq y s)

private lemma norm_respVel_le (P : RegionParams) {ρ : ℝ → ℝ}
    (hspeed : HasPositiveClusterSpeed ρ p q) (hpq : p ≤ q) (y : Fin q → ℝ) (s : ℝ) :
    ‖respVel P ρ hpq y s‖ ≤ vmax ρ p q := by
  rw [Real.norm_eq_abs, abs_of_pos ((vmin_pos hspeed).trans_le (vmin_le_respVel P ρ hpq y s))]
  exact respVel_le_vmax P ρ hpq y s

private lemma measurable_respVel (P : RegionParams) (ρ : ℝ → ℝ) (hpq : p ≤ q)
    (y : Fin q → ℝ) : Measurable (respVel P ρ hpq y) := by
  classical
  have hterm : ∀ x₀ : ℝ,
      Measurable (fun s : ℝ ↦ if x₀ + s ∈ P.signalingRegion then (1 : ℕ) else 0) := fun x₀ ↦
    Measurable.ite (isClosed_Icc.measurableSet.preimage (measurable_const.add measurable_id))
      measurable_const measurable_const
  have hcount : Measurable (unitSignalingCount P hpq y) := by
    have heq : unitSignalingCount P hpq y = fun s ↦
        (∑ i : Fin q, if initDaughter y i + s ∈ P.signalingRegion then (1 : ℕ) else 0) +
        (∑ j : Fin p, if initMother hpq y j + s ∈ P.signalingRegion then (1 : ℕ) else 0) := by
      ext s; simp only [unitSignalingCount, Finset.card_filter]
    rw [heq]; exact (measurable_finset_sum_nat Finset.univ _ fun i _ ↦ hterm _).add
      (measurable_finset_sum_nat Finset.univ _ fun j _ ↦ hterm _)
  change Measurable ((fun k : ℕ ↦ 1 + ρ ((k : ℝ) / ((p + q : ℕ) : ℝ))) ∘
    unitSignalingCount P hpq y)
  exact measurable_from_nat.comp hcount

private lemma intervalIntegrable_respVel (P : RegionParams) {ρ : ℝ → ℝ}
    (hspeed : HasPositiveClusterSpeed ρ p q) (hpq : p ≤ q) (y : Fin q → ℝ) (a b : ℝ) :
    IntervalIntegrable (respVel P ρ hpq y) volume a b :=
  (intervalIntegrable_const (c := vmax ρ p q)).mono_fun'
    (measurable_respVel P ρ hpq y).aestronglyMeasurable
    (Eventually.of_forall fun s ↦ norm_respVel_le P hspeed hpq y s)

private noncomputable def respClock (P : RegionParams) (ρ : ℝ → ℝ) (hpq : p ≤ q)
    (y : Fin q → ℝ) (t : ℝ) : ℝ :=
  ∫ s in (0 : ℝ)..t, respVel P ρ hpq y s

private lemma respClock_zero (P : RegionParams) (ρ : ℝ → ℝ) (hpq : p ≤ q) (y : Fin q → ℝ) :
    respClock P ρ hpq y 0 = 0 := intervalIntegral.integral_same

private lemma respClock_sub (P : RegionParams) {ρ : ℝ → ℝ}
    (hspeed : HasPositiveClusterSpeed ρ p q) (hpq : p ≤ q) (y : Fin q → ℝ) (t₁ t₂ : ℝ) :
    respClock P ρ hpq y t₂ - respClock P ρ hpq y t₁ = ∫ s in t₁..t₂, respVel P ρ hpq y s := by
  have hadd := intervalIntegral.integral_add_adjacent_intervals
    (intervalIntegrable_respVel P hspeed hpq y 0 t₁)
    (intervalIntegrable_respVel P hspeed hpq y t₁ t₂)
  linarith [show respClock P ρ hpq y t₁ = ∫ s in (0 : ℝ)..t₁, respVel P ρ hpq y s from rfl,
    show respClock P ρ hpq y t₂ = ∫ s in (0 : ℝ)..t₂, respVel P ρ hpq y s from rfl]

private lemma vmin_mul_le_respClock_sub (P : RegionParams) {ρ : ℝ → ℝ}
    (hspeed : HasPositiveClusterSpeed ρ p q) (hpq : p ≤ q) (y : Fin q → ℝ)
    {t₁ t₂ : ℝ} (ht : t₁ ≤ t₂) :
    vmin ρ p q * (t₂ - t₁) ≤ respClock P ρ hpq y t₂ - respClock P ρ hpq y t₁ := by
  have hconst : ∫ _ in t₁..t₂, vmin ρ p q = vmin ρ p q * (t₂ - t₁) := by
    rw [intervalIntegral.integral_const, smul_eq_mul, mul_comm]
  rw [respClock_sub P hspeed hpq y t₁ t₂, ← hconst]
  exact intervalIntegral.integral_mono_on ht intervalIntegrable_const
    (intervalIntegrable_respVel P hspeed hpq y t₁ t₂) fun s _ ↦ vmin_le_respVel P ρ hpq y s

private lemma respClock_strictMono (P : RegionParams) {ρ : ℝ → ℝ}
    (hspeed : HasPositiveClusterSpeed ρ p q) (hpq : p ≤ q) (y : Fin q → ℝ) :
    StrictMono (respClock P ρ hpq y) := fun _ _ ht ↦ by
  have hsub := vmin_mul_le_respClock_sub P hspeed hpq y ht.le
  have hpos := mul_pos (vmin_pos hspeed) (sub_pos.mpr ht); linarith

private lemma abs_respClock_sub_le (P : RegionParams) {ρ : ℝ → ℝ}
    (hspeed : HasPositiveClusterSpeed ρ p q) (hpq : p ≤ q) (y : Fin q → ℝ) (t₁ t₂ : ℝ) :
    |respClock P ρ hpq y t₂ - respClock P ρ hpq y t₁| ≤ vmax ρ p q * |t₂ - t₁| := by
  rw [respClock_sub P hspeed hpq y t₁ t₂, ← Real.norm_eq_abs]
  exact intervalIntegral.norm_integral_le_of_norm_le_const
    fun s _ ↦ norm_respVel_le P hspeed hpq y s

private noncomputable def signalingJumpSet (P : RegionParams) (y : Fin q → ℝ) : Finset ℝ :=
  Finset.univ.biUnion fun i : Fin q ↦ {P.s₁ - initDaughter y i, P.s₂ - initDaughter y i}

private lemma eventually_eq_respVel_prod (P : RegionParams) (ρ : ℝ → ℝ) (hpq : p ≤ q)
    (y₀ : Fin q → ℝ) {t₀ : ℝ} (ht₀ : t₀ ∉ signalingJumpSet P y₀) :
    ∀ᶠ z : (Fin q → ℝ) × ℝ in 𝓝 (y₀, t₀), respVel P ρ hpq z.1 z.2 = respVel P ρ hpq y₀ t₀ := by
  have hd : ∀ i : Fin q, ∀ᶠ z : (Fin q → ℝ) × ℝ in 𝓝 (y₀, t₀),
      (initDaughter z.1 i + z.2 ∈ P.signalingRegion) ↔
        (initDaughter y₀ i + t₀ ∈ P.signalingRegion) := by
    intro i
    have hne1 : initDaughter y₀ i + t₀ ≠ P.s₁ := fun h ↦ ht₀ (Finset.mem_biUnion.mpr
      ⟨i, Finset.mem_univ i, by
        simp only [Finset.mem_insert, Finset.mem_singleton]; left; linarith⟩)
    have hne2 : initDaughter y₀ i + t₀ ≠ P.s₂ := fun h ↦ ht₀ (Finset.mem_biUnion.mpr
      ⟨i, Finset.mem_univ i, by
        simp only [Finset.mem_insert, Finset.mem_singleton]; right; linarith⟩)
    have hcont : Continuous (fun z : (Fin q → ℝ) × ℝ ↦ initDaughter z.1 i + z.2) :=
      ((continuous_initDaughter i).comp continuous_fst).add continuous_snd
    by_cases hmem : initDaughter y₀ i + t₀ ∈ P.signalingRegion
    · filter_upwards [hcont.continuousAt.preimage_mem_nhds
        (Ioo_mem_nhds (lt_of_le_of_ne hmem.1 hne1.symm) (lt_of_le_of_ne hmem.2 hne2))] with z hz
      simp only [Set.mem_preimage, Set.mem_Ioo] at hz
      exact iff_of_true ⟨hz.1.le, hz.2.le⟩ hmem
    · rw [RegionParams.mem_signalingRegion_iff, not_and_or, not_le, not_le] at hmem
      rcases hmem with hlt | hgt
      · filter_upwards [hcont.continuousAt.preimage_mem_nhds (Iio_mem_nhds hlt)] with z hz
        simp only [Set.mem_preimage, Set.mem_Iio] at hz
        exact iff_of_false (fun hm ↦ by linarith [hm.1]) (fun hm ↦ by linarith [hm.1])
      · filter_upwards [hcont.continuousAt.preimage_mem_nhds (Ioi_mem_nhds hgt)] with z hz
        simp only [Set.mem_preimage, Set.mem_Ioi] at hz
        exact iff_of_false (fun hm ↦ by linarith [hm.2]) (fun hm ↦ by linarith [hm.2])
  filter_upwards [Filter.eventually_all.mpr hd] with z hz
  classical
  have hcount : unitSignalingCount P hpq z.1 z.2 = unitSignalingCount P hpq y₀ t₀ := by
    unfold unitSignalingCount initMother; congr 1 <;> (congr 1; ext k; simp [hz])
  simp [respVel, hcount]

private lemma hasDerivAt_respClock (P : RegionParams) {ρ : ℝ → ℝ}
    (hspeed : HasPositiveClusterSpeed ρ p q) (hpq : p ≤ q) (y : Fin q → ℝ)
    {t : ℝ} (ht : t ∉ signalingJumpSet P y) :
    HasDerivAt (respClock P ρ hpq y) (respVel P ρ hpq y t) t := by
  have hev := (continuous_const.prodMk continuous_id).continuousAt.preimage_mem_nhds
    (eventually_eq_respVel_prod P ρ hpq y ht)
  have hcont : ContinuousAt (respVel P ρ hpq y) t :=
    continuousAt_const.congr (Filter.Eventually.mono hev fun _ h ↦ h.symm)
  exact intervalIntegral.integral_hasDerivAt_right
    (intervalIntegrable_respVel P hspeed hpq y 0 t)
    (measurable_respVel P ρ hpq y).stronglyMeasurable.stronglyMeasurableAtFilter hcont

private lemma continuous_respClock_left (P : RegionParams) {ρ : ℝ → ℝ}
    (hspeed : HasPositiveClusterSpeed ρ p q) (hpq : p ≤ q) (t : ℝ) :
    Continuous (fun y : Fin q → ℝ ↦ respClock P ρ hpq y t) := by
  rw [continuous_iff_continuousAt]; intro y₀
  refine intervalIntegral.continuousAt_of_dominated_interval
    (Eventually.of_forall fun y ↦ (measurable_respVel P ρ hpq y).aestronglyMeasurable)
    (Eventually.of_forall fun y ↦ Eventually.of_forall fun s _ ↦
      norm_respVel_le P hspeed hpq y s) intervalIntegrable_const ?_
  have hae : ∀ᵐ s ∂volume, s ∉ signalingJumpSet P y₀ := by
    simp only [ae_iff, Classical.not_not]
    exact (signalingJumpSet P y₀).countable_toSet.measure_zero volume
  filter_upwards [hae] with s hs _
  have hev := (continuous_id.prodMk continuous_const).continuousAt.preimage_mem_nhds
    (eventually_eq_respVel_prod P ρ hpq y₀ hs)
  exact continuousAt_const.congr (Filter.Eventually.mono hev fun _ h ↦ h.symm)

private lemma continuous_respClock (P : RegionParams) {ρ : ℝ → ℝ}
    (hspeed : HasPositiveClusterSpeed ρ p q) (hpq : p ≤ q) :
    Continuous (fun z : (Fin q → ℝ) × ℝ ↦ respClock P ρ hpq z.1 z.2) := by
  rw [continuous_iff_continuousAt]; intro z₀; rw [Metric.continuousAt_iff]; intro ε hε
  have hvmax_pos : 0 < vmax ρ p q := (vmin_pos hspeed).trans_le
    ((vmin_le_speed ρ (Nat.zero_le (p + q))).trans (speed_le_vmax ρ (Nat.zero_le (p + q))))
  rcases Metric.continuousAt_iff.mp
      ((continuous_respClock_left P hspeed hpq z₀.2).continuousAt : ContinuousAt _ z₀.1)
      (ε / 2) (half_pos hε) with ⟨δ₁, hδ₁, hbound₁⟩
  refine ⟨min δ₁ (ε / (2 * vmax ρ p q)), lt_min hδ₁ (by positivity), fun z hz ↦ ?_⟩
  have hz1 : dist z.1 z₀.1 < δ₁ := (le_max_left _ _).trans_lt (hz.trans_le (min_le_left _ _))
  have hz2 : |z.2 - z₀.2| < ε / (2 * vmax ρ p q) := by
    rw [← Real.dist_eq]; exact (le_max_right _ _).trans_lt (hz.trans_le (min_le_right _ _))
  have h1 : |respClock P ρ hpq z.1 z.2 - respClock P ρ hpq z.1 z₀.2| < ε / 2 :=
    (abs_respClock_sub_le P hspeed hpq z.1 z₀.2 z.2).trans_lt
      ((mul_lt_mul_of_pos_left hz2 hvmax_pos).trans_eq (by field_simp [hvmax_pos.ne']))
  have h2 : |respClock P ρ hpq z.1 z₀.2 - respClock P ρ hpq z₀.1 z₀.2| < ε / 2 := by
    rw [← Real.dist_eq]; exact hbound₁ hz1
  rw [Real.dist_eq]; linarith [abs_sub_le (respClock P ρ hpq z.1 z.2)
    (respClock P ρ hpq z.1 z₀.2) (respClock P ρ hpq z₀.1 z₀.2)]

attribute [local irreducible] respClock

private lemma exists_respClock_eq (P : RegionParams) {ρ : ℝ → ℝ}
    (hspeed : HasPositiveClusterSpeed ρ p q) (hpq : p ≤ q) (y : Fin q → ℝ) (u : ℝ) :
    ∃ t : ℝ, respClock P ρ hpq y t = u := by
  have hvpos := vmin_pos hspeed
  have hcont : Continuous (respClock P ρ hpq y) :=
    (continuous_respClock P hspeed hpq).comp (continuous_const.prodMk continuous_id)
  have ha : respClock P ρ hpq y (min 0 (u / vmin ρ p q)) ≤ u := by
    rcases le_total 0 (u / vmin ρ p q) with h | h
    · rw [min_eq_left h, respClock_zero]
      exact (div_nonneg_iff.mp h).resolve_right (fun hn ↦ by linarith [hn.2]) |>.1
    · have hsub := vmin_mul_le_respClock_sub P hspeed hpq y (min_le_left 0 (u / vmin ρ p q))
      rw [respClock_zero, min_eq_right h, zero_sub, mul_neg, mul_div_cancel₀ _ hvpos.ne'] at hsub
      rw [min_eq_right h]; linarith
  have hb : u ≤ respClock P ρ hpq y (max 0 (u / vmin ρ p q)) := by
    rcases le_total 0 (u / vmin ρ p q) with h | h
    · have hsub := vmin_mul_le_respClock_sub P hspeed hpq y (le_max_left 0 (u / vmin ρ p q))
      rw [respClock_zero, max_eq_right h, sub_zero, mul_div_cancel₀ _ hvpos.ne'] at hsub
      rw [max_eq_right h]; linarith
    · rw [max_eq_left h, respClock_zero]
      exact (div_nonpos_iff.mp h).resolve_left (fun hp ↦ by linarith [hp.2]) |>.1
  rcases intermediate_value_Icc (min_le_max : min 0 (u / vmin ρ p q) ≤ max 0 (u / vmin ρ p q))
    hcont.continuousOn ⟨ha, hb⟩ with ⟨t, _, ht⟩
  exact ⟨t, ht⟩

private noncomputable def invRespClock (P : RegionParams) {ρ : ℝ → ℝ}
    (hspeed : HasPositiveClusterSpeed ρ p q) (hpq : p ≤ q) (y : Fin q → ℝ) (u : ℝ) : ℝ :=
  Classical.choose (exists_respClock_eq P hspeed hpq y u)

private lemma respClock_invRespClock (P : RegionParams) {ρ : ℝ → ℝ}
    (hspeed : HasPositiveClusterSpeed ρ p q) (hpq : p ≤ q) (y : Fin q → ℝ) (u : ℝ) :
    respClock P ρ hpq y (invRespClock P hspeed hpq y u) = u :=
  Classical.choose_spec (exists_respClock_eq P hspeed hpq y u)

private lemma invRespClock_respClock (P : RegionParams) {ρ : ℝ → ℝ}
    (hspeed : HasPositiveClusterSpeed ρ p q) (hpq : p ≤ q) (y : Fin q → ℝ) (t : ℝ) :
    invRespClock P hspeed hpq y (respClock P ρ hpq y t) = t :=
  (respClock_strictMono P hspeed hpq y).injective (respClock_invRespClock P hspeed hpq y _)

private lemma invRespClock_strictMono (P : RegionParams) {ρ : ℝ → ℝ}
    (hspeed : HasPositiveClusterSpeed ρ p q) (hpq : p ≤ q) (y : Fin q → ℝ) :
    StrictMono (invRespClock P hspeed hpq y) := fun u₁ u₂ hu ↦ by
  by_contra hle; push Not at hle
  have hmono := (respClock_strictMono P hspeed hpq y).monotone hle
  rw [respClock_invRespClock, respClock_invRespClock] at hmono; linarith

attribute [local irreducible] invRespClock

private lemma continuous_invRespClock (P : RegionParams) {ρ : ℝ → ℝ}
    (hspeed : HasPositiveClusterSpeed ρ p q) (hpq : p ≤ q) :
    Continuous (fun z : (Fin q → ℝ) × ℝ ↦ invRespClock P hspeed hpq z.1 z.2) := by
  rw [continuous_iff_continuousAt]; intro z₀; rw [Metric.continuousAt_iff]; intro ε hε
  let t₀ : ℝ := invRespClock P hspeed hpq z₀.1 z₀.2
  have hvpos := vmin_pos hspeed
  have haux : Continuous (fun z : (Fin q → ℝ) × ℝ ↦
      |z.2 - z₀.2| + |respClock P ρ hpq z₀.1 t₀ - respClock P ρ hpq z.1 t₀|) :=
    (continuous_snd.sub continuous_const).abs.add
      (continuous_const.sub ((continuous_respClock P hspeed hpq).comp
        (continuous_fst.prodMk continuous_const))).abs
  rcases Metric.continuousAt_iff.mp (haux.continuousAt : ContinuousAt _ z₀)
      (vmin ρ p q * ε) (mul_pos hvpos hε) with ⟨δ, hδpos, hbound⟩
  refine ⟨δ, hδpos, fun z hz ↦ ?_⟩
  have hlt := hbound hz
  have haux0 :
      |z₀.2 - z₀.2| + |respClock P ρ hpq z₀.1 t₀ - respClock P ρ hpq z₀.1 t₀| = 0 := by simp
  rw [haux0, Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hlt
  set t : ℝ := invRespClock P hspeed hpq z.1 z.2
  have hbilip : vmin ρ p q * |t - t₀| ≤ |respClock P ρ hpq z.1 t - respClock P ρ hpq z.1 t₀| := by
    rcases le_total t₀ t with hle | hle
    · rw [abs_of_nonneg (sub_nonneg.mpr hle)]
      exact (vmin_mul_le_respClock_sub P hspeed hpq z.1 hle).trans (le_abs_self _)
    · rw [abs_of_nonpos (sub_nonpos.mpr hle), neg_sub, abs_sub_comm]
      exact (vmin_mul_le_respClock_sub P hspeed hpq z.1 hle).trans (le_abs_self _)
  have hz₀ : z₀.2 = respClock P ρ hpq z₀.1 t₀ :=
    (respClock_invRespClock P hspeed hpq z₀.1 z₀.2).symm
  have htri : |respClock P ρ hpq z.1 t - respClock P ρ hpq z.1 t₀| ≤
      |z.2 - z₀.2| + |respClock P ρ hpq z₀.1 t₀ - respClock P ρ hpq z.1 t₀| := by
    rw [respClock_invRespClock]
    calc |z.2 - respClock P ρ hpq z.1 t₀|
        = |(z.2 - z₀.2) + (respClock P ρ hpq z₀.1 t₀ - respClock P ρ hpq z.1 t₀)| := by
          rw [hz₀]; ring_nf
      _ ≤ |z.2 - z₀.2| + |respClock P ρ hpq z₀.1 t₀ - respClock P ρ hpq z.1 t₀| :=
          abs_add_le _ _
  rw [Real.dist_eq]
  exact (mul_lt_mul_iff_of_pos_left hvpos).mp ((hbilip.trans htri).trans_lt hlt)

private def entryTime (P : RegionParams) (x₀ : ℝ) : ℝ := max 0 (P.r₁ - x₀)

private noncomputable def exitTime (P : RegionParams) {ρ : ℝ → ℝ}
    (hspeed : HasPositiveClusterSpeed ρ p q) (hpq : p ≤ q) (y : Fin q → ℝ) (x₀ : ℝ) : ℝ :=
  invRespClock P hspeed hpq y
    (respClock P ρ hpq y (entryTime P x₀) + max 0 (P.r₂ - max P.r₁ x₀))

private lemma entryTime_nonneg (P : RegionParams) (x₀ : ℝ) : 0 ≤ entryTime P x₀ := le_max_left _ _

private lemma entryTime_le_exitTime (P : RegionParams) {ρ : ℝ → ℝ}
    (hspeed : HasPositiveClusterSpeed ρ p q) (hpq : p ≤ q) (y : Fin q → ℝ) (x₀ : ℝ) :
    entryTime P x₀ ≤ exitTime P hspeed hpq y x₀ := by
  unfold exitTime
  have hle : respClock P ρ hpq y (entryTime P x₀) ≤
      respClock P ρ hpq y (entryTime P x₀) + max 0 (P.r₂ - max P.r₁ x₀) :=
    le_add_of_nonneg_right (le_max_left _ _)
  have hmono := (invRespClock_strictMono P hspeed hpq y).monotone hle
  rwa [invRespClock_respClock] at hmono

private lemma exitTime_eq_zero_of_r₂_le (P : RegionParams) {ρ : ℝ → ℝ}
    (hspeed : HasPositiveClusterSpeed ρ p q) (hpq : p ≤ q) (y : Fin q → ℝ)
    {x₀ : ℝ} (hx₀ : P.r₂ ≤ x₀) : exitTime P hspeed hpq y x₀ = 0 := by
  unfold exitTime entryTime
  rw [max_eq_left (sub_nonpos.mpr (P.r₁_lt_r₂.le.trans hx₀)),
    max_eq_right (P.r₁_lt_r₂.le.trans hx₀),
    max_eq_left (sub_nonpos.mpr hx₀), add_zero, invRespClock_respClock]

private lemma continuous_entryTime (P : RegionParams) : Continuous (entryTime P) :=
  continuous_const.max (continuous_const.sub continuous_id)

private lemma continuous_exitTime (P : RegionParams) {ρ : ℝ → ℝ}
    (hspeed : HasPositiveClusterSpeed ρ p q) (hpq : p ≤ q) :
    Continuous (fun z : (Fin q → ℝ) × ℝ ↦ exitTime P hspeed hpq z.1 z.2) :=
  (continuous_invRespClock P hspeed hpq).comp (continuous_fst.prodMk
    (((continuous_respClock P hspeed hpq).comp
      (continuous_fst.prodMk ((continuous_entryTime P).comp continuous_snd))).add
      (continuous_const.max (continuous_const.sub (continuous_const.max continuous_snd)))))

/-- Time-rescaled phase flow of a cluster starting at initial phase `x₀` when the global
configuration is given by gap weights `y`. -/
noncomputable def clusterFlow (P : RegionParams) {ρ : ℝ → ℝ}
    (hspeed : HasPositiveClusterSpeed ρ p q) (hpq : p ≤ q)
    (y : Fin q → ℝ) (x₀ t : ℝ) : ℝ :=
  if t ≤ entryTime P x₀ then x₀ + t
  else if t ≤ exitTime P hspeed hpq y x₀ then
    max P.r₁ x₀ + respClock P ρ hpq y t - respClock P ρ hpq y (entryTime P x₀)
  else max P.r₂ x₀ + t - exitTime P hspeed hpq y x₀

private lemma clusterFlow_of_le_entryTime (P : RegionParams) {ρ : ℝ → ℝ}
    (hspeed : HasPositiveClusterSpeed ρ p q) (hpq : p ≤ q)
    (y : Fin q → ℝ) (x₀ t : ℝ) (ht : t ≤ entryTime P x₀) :
    clusterFlow P hspeed hpq y x₀ t = x₀ + t :=
  ite_eq_left_iff.mpr fun h ↦ absurd ht h

private lemma clusterFlow_of_mem_Icc_entry_exit (P : RegionParams) {ρ : ℝ → ℝ}
    (hspeed : HasPositiveClusterSpeed ρ p q) (hpq : p ≤ q)
    (y : Fin q → ℝ) (x₀ t : ℝ)
    (ht1 : entryTime P x₀ ≤ t) (ht2 : t ≤ exitTime P hspeed hpq y x₀) :
    clusterFlow P hspeed hpq y x₀ t =
      max P.r₁ x₀ + respClock P ρ hpq y t - respClock P ρ hpq y (entryTime P x₀) := by
  unfold clusterFlow; split_ifs with h1
  · obtain rfl := le_antisymm h1 ht1; rw [add_sub_cancel_right]
    rcases le_total x₀ P.r₁ with hx | hx
    · rw [entryTime, max_eq_right (sub_nonneg.mpr hx), max_eq_left hx]; ring
    · rw [entryTime, max_eq_left (sub_nonpos.mpr hx), max_eq_right hx]; ring
  · rfl

private lemma clusterFlow_of_exitTime_le (P : RegionParams) {ρ : ℝ → ℝ}
    (hspeed : HasPositiveClusterSpeed ρ p q) (hpq : p ≤ q)
    (y : Fin q → ℝ) (x₀ t : ℝ) (ht : exitTime P hspeed hpq y x₀ ≤ t) :
    clusterFlow P hspeed hpq y x₀ t = max P.r₂ x₀ + t - exitTime P hspeed hpq y x₀ := by
  by_cases heq : t = exitTime P hspeed hpq y x₀
  · subst heq
    rw [clusterFlow_of_mem_Icc_entry_exit P hspeed hpq y x₀ _
      (entryTime_le_exitTime P hspeed hpq y x₀) le_rfl, exitTime, respClock_invRespClock]
    have hmax : max P.r₁ x₀ + max 0 (P.r₂ - max P.r₁ x₀) = max P.r₂ x₀ := by
      rcases le_total x₀ P.r₁ with h1 | h1
      · rw [max_eq_left h1, max_eq_right (sub_nonneg.mpr P.r₁_lt_r₂.le),
          max_eq_left (h1.trans P.r₁_lt_r₂.le)]; ring
      · rw [max_eq_right h1]; rcases le_total x₀ P.r₂ with h2 | h2
        · rw [max_eq_right (sub_nonneg.mpr h2), max_eq_left h2]; ring
        · rw [max_eq_left (sub_nonpos.mpr h2), max_eq_right h2]; ring
    linarith
  · have hgt : exitTime P hspeed hpq y x₀ < t := lt_of_le_of_ne ht (Ne.symm heq)
    have hgt1 : entryTime P x₀ < t := (entryTime_le_exitTime P hspeed hpq y x₀).trans_lt hgt
    unfold clusterFlow; rw [ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.mpr hgt1),
      ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.mpr hgt)]

@[simp]
theorem clusterFlow_zero (P : RegionParams) {ρ : ℝ → ℝ}
    (hspeed : HasPositiveClusterSpeed ρ p q) (hpq : p ≤ q) (y : Fin q → ℝ) (x₀ : ℝ) :
    clusterFlow P hspeed hpq y x₀ 0 = x₀ := by
  rw [clusterFlow_of_le_entryTime P hspeed hpq y x₀ 0 (entryTime_nonneg P x₀), add_zero]

private lemma continuous_clusterFlow (P : RegionParams) {ρ : ℝ → ℝ}
    (hspeed : HasPositiveClusterSpeed ρ p q) (hpq : p ≤ q) :
    Continuous (fun z : (Fin q → ℝ) × ℝ × ℝ ↦ clusterFlow P hspeed hpq z.1 z.2.1 z.2.2) := by
  let f1 : (Fin q → ℝ) × ℝ × ℝ → ℝ := fun z ↦ z.2.1 + z.2.2
  let f2 : (Fin q → ℝ) × ℝ × ℝ → ℝ := fun z ↦
    max P.r₁ z.2.1 + respClock P ρ hpq z.1 z.2.2 - respClock P ρ hpq z.1 (entryTime P z.2.1)
  let f3 : (Fin q → ℝ) × ℝ × ℝ → ℝ := fun z ↦
    max P.r₂ z.2.1 + z.2.2 - exitTime P hspeed hpq z.1 z.2.1
  have hf1 : Continuous f1 := continuous_snd.fst.add continuous_snd.snd
  have hf2 : Continuous f2 := ((continuous_const.max continuous_snd.fst).add
    ((continuous_respClock P hspeed hpq).comp (continuous_fst.prodMk continuous_snd.snd))).sub
    ((continuous_respClock P hspeed hpq).comp
      (continuous_fst.prodMk ((continuous_entryTime P).comp continuous_snd.fst)))
  have hf3 : Continuous f3 := ((continuous_const.max continuous_snd.fst).add continuous_snd.snd).sub
    ((continuous_exitTime P hspeed hpq).comp (continuous_fst.prodMk continuous_snd.fst))
  have hinner :
      Continuous (fun z ↦ if z.2.2 ≤ exitTime P hspeed hpq z.1 z.2.1 then f2 z else f3 z) :=
    Continuous.if_le hf2 hf3 continuous_snd.snd
      ((continuous_exitTime P hspeed hpq).comp (continuous_fst.prodMk continuous_snd.fst))
      fun z hz ↦ (clusterFlow_of_mem_Icc_entry_exit P hspeed hpq z.1 z.2.1 z.2.2
        (hz ▸ entryTime_le_exitTime P hspeed hpq z.1 z.2.1) hz.le).symm.trans
        (clusterFlow_of_exitTime_le P hspeed hpq z.1 z.2.1 z.2.2 hz.ge)
  refine Continuous.if_le hf1 hinner continuous_snd.snd
    ((continuous_entryTime P).comp continuous_snd.fst) fun z hz ↦ ?_
  rw [ite_eq_left_iff.mpr fun h ↦ absurd (hz ▸ entryTime_le_exitTime P hspeed hpq z.1 z.2.1) h]
  exact (clusterFlow_of_le_entryTime P hspeed hpq z.1 z.2.1 z.2.2 hz.le).symm.trans
    (clusterFlow_of_mem_Icc_entry_exit P hspeed hpq z.1 z.2.1 z.2.2 hz.ge
      (hz ▸ entryTime_le_exitTime P hspeed hpq z.1 z.2.1))

private lemma cmin_mul_le_clusterFlow_sub (P : RegionParams) {ρ : ℝ → ℝ}
    (hspeed : HasPositiveClusterSpeed ρ p q) (hpq : p ≤ q)
    (y : Fin q → ℝ) (x₀ : ℝ) {t₁ t₂ : ℝ} (ht : t₁ ≤ t₂) :
    cmin ρ p q * (t₂ - t₁) ≤
      clusterFlow P hspeed hpq y x₀ t₂ - clusterFlow P hspeed hpq y x₀ t₁ := by
  set tin := entryTime P x₀; set tout := exitTime P hspeed hpq y x₀
  have hp1 : ∀ a b, a ≤ b → b ≤ tin →
      cmin ρ p q * (b - a) ≤ clusterFlow P hspeed hpq y x₀ b - clusterFlow P hspeed hpq y x₀ a := by
    intro a b hab hb; rw [clusterFlow_of_le_entryTime P hspeed hpq y x₀ b hb,
      clusterFlow_of_le_entryTime P hspeed hpq y x₀ a (hab.trans hb)]; nlinarith [cmin_le_one ρ p q]
  have hp2 : ∀ a b, tin ≤ a → a ≤ b → b ≤ tout →
      cmin ρ p q * (b - a) ≤ clusterFlow P hspeed hpq y x₀ b - clusterFlow P hspeed hpq y x₀ a := by
    intro a b ha hab hb
    rw [clusterFlow_of_mem_Icc_entry_exit P hspeed hpq y x₀ b (ha.trans hab) hb,
      clusterFlow_of_mem_Icc_entry_exit P hspeed hpq y x₀ a ha (hab.trans hb)]
    have hv := vmin_mul_le_respClock_sub P hspeed hpq y hab; nlinarith [cmin_le_vmin ρ p q]
  have hp3 : ∀ a b, tout ≤ a → a ≤ b →
      cmin ρ p q * (b - a) ≤ clusterFlow P hspeed hpq y x₀ b - clusterFlow P hspeed hpq y x₀ a := by
    intro a b ha hab; rw [clusterFlow_of_exitTime_le P hspeed hpq y x₀ b (ha.trans hab),
      clusterFlow_of_exitTime_le P hspeed hpq y x₀ a ha]; nlinarith [cmin_le_one ρ p q]
  set m₁ := max t₁ (min t₂ tin); set m₂ := max m₁ (min t₂ tout)
  have hm₁_ge : t₁ ≤ m₁ := le_max_left _ _; have hm₁_le : m₁ ≤ t₂ := max_le ht (min_le_left _ _)
  have hm₂_ge : m₁ ≤ m₂ := le_max_left _ _; have hm₂_le : m₂ ≤ t₂ := max_le hm₁_le (min_le_left _ _)
  have hs1 : cmin ρ p q * (m₁ - t₁) ≤
      clusterFlow P hspeed hpq y x₀ m₁ - clusterFlow P hspeed hpq y x₀ t₁ := by
    rcases le_total t₁ tin with h | h
    · exact hp1 t₁ m₁ hm₁_ge (max_le h (min_le_right _ _))
    · have hm₁_eq : m₁ = t₁ := max_eq_left (min_le_of_right_le h); simp [hm₁_eq]
  have hs2 : cmin ρ p q * (m₂ - m₁) ≤
      clusterFlow P hspeed hpq y x₀ m₂ - clusterFlow P hspeed hpq y x₀ m₁ := by
    rcases le_total t₂ tin with ht₂ | ht₂
    · have hm₁_eq : m₁ = t₂ := by
        change max t₁ (min t₂ tin) = t₂; rw [min_eq_left ht₂, max_eq_right ht]
      have hm₂_eq : m₂ = t₂ := le_antisymm hm₂_le (hm₁_eq ▸ hm₂_ge)
      simp [hm₁_eq, hm₂_eq]
    · rcases le_total m₁ tout with h | h
      · exact hp2 m₁ m₂ (le_max_of_le_right (le_min ht₂ le_rfl)) hm₂_ge
          (max_le h (min_le_right _ _))
      · have hm₂_eq : m₂ = m₁ := max_eq_left (min_le_of_right_le h); simp [hm₂_eq]
  have hs3 : cmin ρ p q * (t₂ - m₂) ≤
      clusterFlow P hspeed hpq y x₀ t₂ - clusterFlow P hspeed hpq y x₀ m₂ := by
    rcases le_total tout t₂ with h | h
    · exact hp3 m₂ t₂ (le_max_of_le_right (le_min h le_rfl)) hm₂_le
    · have hm₂_eq : m₂ = t₂ := by
        change max m₁ (min t₂ tout) = t₂; rw [min_eq_left h, max_eq_right hm₁_le]
      simp [hm₂_eq]
  linarith

theorem clusterFlow_strictMono_right (P : RegionParams) {ρ : ℝ → ℝ}
    (hspeed : HasPositiveClusterSpeed ρ p q) (hpq : p ≤ q) (y : Fin q → ℝ) (x₀ : ℝ) :
    StrictMono (clusterFlow P hspeed hpq y x₀) := fun _ _ ht ↦ by
  have hsub := cmin_mul_le_clusterFlow_sub P hspeed hpq y x₀ ht.le
  have hpos := mul_pos (cmin_pos hspeed) (sub_pos.mpr ht); linarith

private lemma clusterFlow_lt_r₁_iff (P : RegionParams) {ρ : ℝ → ℝ}
    (hspeed : HasPositiveClusterSpeed ρ p q) (hpq : p ≤ q)
    (y : Fin q → ℝ) (x₀ : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    clusterFlow P hspeed hpq y x₀ t < P.r₁ ↔ t < entryTime P x₀ := by
  constructor
  · intro hlt; by_contra hge; push Not at hge
    have hmono := (clusterFlow_strictMono_right P hspeed hpq y x₀).monotone hge
    rw [clusterFlow_of_le_entryTime P hspeed hpq y x₀ _ le_rfl] at hmono
    unfold entryTime at hmono; linarith [le_max_right (0 : ℝ) (P.r₁ - x₀)]
  · intro hlt; rw [clusterFlow_of_le_entryTime P hspeed hpq y x₀ t hlt.le]
    have hpos : 0 < entryTime P x₀ := ht.trans_lt hlt
    have heq : entryTime P x₀ = P.r₁ - x₀ := by
      unfold entryTime at hpos ⊢
      exact max_eq_right (lt_max_iff.mp hpos |>.resolve_left (lt_irrefl 0)).le
    linarith

private lemma r₂_lt_clusterFlow_iff (P : RegionParams) {ρ : ℝ → ℝ}
    (hspeed : HasPositiveClusterSpeed ρ p q) (hpq : p ≤ q)
    (y : Fin q → ℝ) (x₀ : ℝ) {t : ℝ} (ht : 0 < t) :
    P.r₂ < clusterFlow P hspeed hpq y x₀ t ↔ exitTime P hspeed hpq y x₀ < t := by
  constructor
  · intro hgt; by_contra hle; push Not at hle
    rcases le_or_gt x₀ P.r₂ with hx₀ | hx₀
    · have hmono := (clusterFlow_strictMono_right P hspeed hpq y x₀).monotone hle
      rw [clusterFlow_of_exitTime_le P hspeed hpq y x₀ _ le_rfl, add_sub_cancel_right,
        max_eq_left hx₀] at hmono; linarith
    · rw [exitTime_eq_zero_of_r₂_le P hspeed hpq y hx₀.le] at hle; linarith
  · intro hgt
    rw [clusterFlow_of_exitTime_le P hspeed hpq y x₀ t hgt.le]
    linarith [le_max_left P.r₂ x₀]

private lemma clusterFlow_mem_signalingRegion_iff (P : RegionParams) {ρ : ℝ → ℝ}
    (hspeed : HasPositiveClusterSpeed ρ p q) (hpq : p ≤ q)
    (y : Fin q → ℝ) (x₀ : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    clusterFlow P hspeed hpq y x₀ t ∈ P.signalingRegion ↔ x₀ + t ∈ P.signalingRegion := by
  constructor
  · intro hmem
    have hltt := (clusterFlow_lt_r₁_iff P hspeed hpq y x₀ ht).mp (hmem.2.trans_lt P.s₂_lt_r₁)
    rwa [clusterFlow_of_le_entryTime P hspeed hpq y x₀ t hltt.le] at hmem
  · intro hmem
    have hltr₁ : x₀ + t < P.r₁ := hmem.2.trans_lt P.s₂_lt_r₁
    rwa [clusterFlow_of_le_entryTime P hspeed hpq y x₀ t (le_max_of_le_right (by linarith))]

private lemma exitTime_strictAnti_Iic_r₂ (P : RegionParams) {ρ : ℝ → ℝ}
    (hspeed : HasPositiveClusterSpeed ρ p q) (hpq : p ≤ q) (y : Fin q → ℝ)
    {x₀ x₁ : ℝ} (hx : x₀ < x₁) (hx₁ : x₁ ≤ P.r₂) :
    exitTime P hspeed hpq y x₁ < exitTime P hspeed hpq y x₀ := by
  unfold exitTime; apply invRespClock_strictMono P hspeed hpq y
  rcases le_total x₁ P.r₁ with h1 | h1
  · have h0 : x₀ < P.r₁ := hx.trans_le h1
    rw [show entryTime P x₀ = P.r₁ - x₀ from max_eq_right (sub_nonneg.mpr h0.le),
      show entryTime P x₁ = P.r₁ - x₁ from max_eq_right (sub_nonneg.mpr h1),
      max_eq_left h0.le, max_eq_left h1]
    linarith [respClock_strictMono P hspeed hpq y (show P.r₁ - x₁ < P.r₁ - x₀ by linarith)]
  · rcases lt_or_ge x₀ P.r₁ with h0 | h0
    · rw [show entryTime P x₀ = P.r₁ - x₀ from max_eq_right (sub_nonneg.mpr h0.le),
        show entryTime P x₁ = 0 from max_eq_left (sub_nonpos.mpr h1),
        max_eq_left h0.le, max_eq_right h1, respClock_zero, zero_add,
        max_eq_right (sub_nonneg.mpr P.r₁_lt_r₂.le), max_eq_right (sub_nonneg.mpr hx₁)]
      have hsub := vmin_mul_le_respClock_sub P hspeed hpq y (show 0 ≤ P.r₁ - x₀ by linarith)
      rw [respClock_zero, sub_zero] at hsub
      have hpos := mul_pos (vmin_pos hspeed) (show 0 < P.r₁ - x₀ by linarith); linarith
    · rw [show entryTime P x₀ = 0 from max_eq_left (sub_nonpos.mpr h0),
        show entryTime P x₁ = 0 from max_eq_left (sub_nonpos.mpr h1),
        max_eq_right h0, max_eq_right h1, respClock_zero, zero_add, zero_add,
        max_eq_right (sub_nonneg.mpr (hx.le.trans hx₁)), max_eq_right (sub_nonneg.mpr hx₁)]
      linarith

theorem clusterFlow_strictMono_left (P : RegionParams) {ρ : ℝ → ℝ}
    (hspeed : HasPositiveClusterSpeed ρ p q) (hpq : p ≤ q)
    (y : Fin q → ℝ) {t : ℝ} (ht : 0 ≤ t) :
    StrictMono (fun x₀ : ℝ ↦ clusterFlow P hspeed hpq y x₀ t) := by
  rcases eq_or_lt_of_le ht with rfl | ht_pos
  · intro x₀ x₁ hx; dsimp only; rw [clusterFlow_zero, clusterFlow_zero]; exact hx
  have h_le_r₂ : ∀ x₀ x₁ : ℝ, x₀ < x₁ → x₁ ≤ P.r₂ →
      clusterFlow P hspeed hpq y x₀ t < clusterFlow P hspeed hpq y x₁ t := by
    intro x₀ x₁ hx hx₁
    have he_le : entryTime P x₁ ≤ entryTime P x₀ := max_le_max_left 0 (by linarith)
    have hout : exitTime P hspeed hpq y x₁ < exitTime P hspeed hpq y x₀ :=
      exitTime_strictAnti_Iic_r₂ P hspeed hpq y hx hx₁
    rcases le_total t (entryTime P x₁) with ht1 | ht1
    · rw [clusterFlow_of_le_entryTime P hspeed hpq y x₁ t ht1,
        clusterFlow_of_le_entryTime P hspeed hpq y x₀ t (ht1.trans he_le)]; linarith
    · rcases lt_or_ge t (entryTime P x₀) with ht0 | ht0
      · have h1 := (clusterFlow_lt_r₁_iff P hspeed hpq y x₀ ht).mpr ht0
        have h2 : P.r₁ ≤ clusterFlow P hspeed hpq y x₁ t := by
          by_contra hlt; push Not at hlt
          linarith [(clusterFlow_lt_r₁_iff P hspeed hpq y x₁ ht).mp hlt]
        linarith
      · rcases le_total t (exitTime P hspeed hpq y x₁) with ht2 | ht2
        · rw [clusterFlow_of_mem_Icc_entry_exit P hspeed hpq y x₀ t ht0 (ht2.trans hout.le),
            clusterFlow_of_mem_Icc_entry_exit P hspeed hpq y x₁ t ht1 ht2]
          rcases le_or_gt x₁ P.r₁ with hx1_r1 | hx1_r1
          · have hx0_r1 : x₀ < P.r₁ := hx.trans_le hx1_r1
            rw [max_eq_left hx0_r1.le, max_eq_left hx1_r1]
            have he_lt : entryTime P x₁ < entryTime P x₀ := by
              rw [show entryTime P x₀ = P.r₁ - x₀ from max_eq_right (sub_nonneg.mpr hx0_r1.le),
                show entryTime P x₁ = P.r₁ - x₁ from max_eq_right (sub_nonneg.mpr hx1_r1)]
              linarith
            linarith [respClock_strictMono P hspeed hpq y he_lt]
          · have he1 : entryTime P x₁ = 0 := max_eq_left (sub_nonpos.mpr hx1_r1.le)
            have hrc := (respClock_strictMono P hspeed hpq y).monotone (he1 ▸ he_le)
            rw [max_eq_right hx1_r1.le, he1]
            have hmax : max P.r₁ x₀ < x₁ := max_lt hx1_r1 hx
            linarith
        · rcases lt_or_ge t (exitTime P hspeed hpq y x₀) with ht3 | ht3
          · have hlt0 := clusterFlow_strictMono_right P hspeed hpq y x₀ ht3
            rw [clusterFlow_of_exitTime_le P hspeed hpq y x₀ _ le_rfl,
              max_eq_left (hx.le.trans hx₁), add_sub_cancel_right] at hlt0
            have hge1 : P.r₂ ≤ clusterFlow P hspeed hpq y x₁ t := by
              rw [clusterFlow_of_exitTime_le P hspeed hpq y x₁ t ht2]
              linarith [le_max_left P.r₂ x₁]
            exact hlt0.trans_le hge1
          · rw [clusterFlow_of_exitTime_le P hspeed hpq y x₀ t ht3,
              clusterFlow_of_exitTime_le P hspeed hpq y x₁ t (hout.le.trans ht3),
              max_eq_left (hx.le.trans hx₁), max_eq_left hx₁]; linarith
  have h_ge_r₂ : ∀ x₀ x₁ : ℝ, P.r₂ ≤ x₀ → x₀ < x₁ →
      clusterFlow P hspeed hpq y x₀ t < clusterFlow P hspeed hpq y x₁ t := by
    intro x₀ x₁ hr₀ hx
    have hout₀ := exitTime_eq_zero_of_r₂_le P hspeed hpq y hr₀
    have hout₁ := exitTime_eq_zero_of_r₂_le P hspeed hpq y (hr₀.trans hx.le)
    rw [clusterFlow_of_exitTime_le P hspeed hpq y x₀ t (hout₀ ▸ ht),
      clusterFlow_of_exitTime_le P hspeed hpq y x₁ t (hout₁ ▸ ht),
      hout₀, hout₁, max_eq_right hr₀, max_eq_right (hr₀.trans hx.le)]; linarith
  intro x₀ x₁ hx
  rcases le_total x₁ P.r₂ with h1 | h1
  · exact h_le_r₂ x₀ x₁ hx h1
  · rcases lt_or_ge x₀ P.r₂ with h0 | h0
    · rcases lt_or_eq_of_le h1 with h1_lt | rfl
      · exact (h_le_r₂ x₀ P.r₂ h0 le_rfl).trans (h_ge_r₂ P.r₂ x₁ le_rfl h1_lt)
      · exact h_le_r₂ x₀ P.r₂ h0 le_rfl
    · exact h_ge_r₂ x₀ x₁ h0 hx

/-- One-cycle cluster trajectory generated from simplex gap weights `y : Fin q → ℝ`. -/
@[expose] noncomputable def clusterTraj (P : RegionParams) {ρ : ℝ → ℝ}
    (hspeed : HasPositiveClusterSpeed ρ p q) (hpq : p ≤ q)
    (y : Fin q → ℝ) (t : ℝ) : ClusterState p q where
  daughter i := clusterFlow P hspeed hpq y (initDaughter y i) t
  mother j := clusterFlow P hspeed hpq y (initMother hpq y j) t

@[simp]
theorem clusterTraj_daughter (P : RegionParams) {ρ : ℝ → ℝ}
    (hspeed : HasPositiveClusterSpeed ρ p q) (hpq : p ≤ q)
    (y : Fin q → ℝ) (t : ℝ) (i : Fin q) :
    (clusterTraj P hspeed hpq y t).daughter i =
      clusterFlow P hspeed hpq y (initDaughter y i) t := rfl

@[simp]
theorem clusterTraj_mother (P : RegionParams) {ρ : ℝ → ℝ}
    (hspeed : HasPositiveClusterSpeed ρ p q) (hpq : p ≤ q)
    (y : Fin q → ℝ) (t : ℝ) (j : Fin p) :
    (clusterTraj P hspeed hpq y t).mother j =
      clusterFlow P hspeed hpq y (initMother hpq y j) t := rfl

private lemma clusterSignalingFraction_clusterTraj (P : RegionParams) {ρ : ℝ → ℝ}
    (hspeed : HasPositiveClusterSpeed ρ p q) (hpq : p ≤ q)
    (y : Fin q → ℝ) {t : ℝ} (ht : 0 ≤ t) :
    clusterSignalingFraction P (clusterTraj P hspeed hpq y t) =
      (unitSignalingCount P hpq y t : ℝ) / ((p + q : ℕ) : ℝ) := by
  classical
  rw [clusterSignalingFraction_def]
  have hcount :
      (Finset.univ.filter fun i : Fin q ↦ (clusterTraj P hspeed hpq y t).daughter i ∈
          P.signalingRegion).card +
        (Finset.univ.filter fun j : Fin p ↦ (clusterTraj P hspeed hpq y t).mother j ∈
          P.signalingRegion).card = unitSignalingCount P hpq y t := by
    unfold unitSignalingCount clusterTraj; congr 1 <;> (congr 1; ext k; simp only
      [Finset.mem_filter, Finset.mem_univ, true_and,
        clusterFlow_mem_signalingRegion_iff P hspeed hpq y _ ht])
  rw [hcount]

private lemma hasDerivAt_clusterFlow (P : RegionParams) {ρ : ℝ → ℝ}
    (hspeed : HasPositiveClusterSpeed ρ p q) (hpq : p ≤ q)
    (y : Fin q → ℝ) (x₀ : ℝ) {t : ℝ} (ht : 0 < t)
    (hjump : t ∉ signalingJumpSet P y)
    (hne_in : t ≠ entryTime P x₀) (hne_out : t ≠ exitTime P hspeed hpq y x₀) :
    HasDerivAt (clusterFlow P hspeed hpq y x₀)
      (clusterPointVelocity P ρ (clusterTraj P hspeed hpq y t)
        (clusterFlow P hspeed hpq y x₀ t)) t := by
  have hvel_eq : 1 + ρ (clusterSignalingFraction P (clusterTraj P hspeed hpq y t)) =
      respVel P ρ hpq y t := by
    rw [clusterSignalingFraction_clusterTraj P hspeed hpq y ht.le, respVel]
  rcases lt_or_gt_of_ne hne_in with hlt_in | hgt_in
  · have hnotmem : clusterFlow P hspeed hpq y x₀ t ∉ P.responsiveRegion := fun hmem ↦ by
      linarith [(clusterFlow_lt_r₁_iff P hspeed hpq y x₀ ht.le).mpr hlt_in, hmem.1]
    rw [clusterPointVelocity_of_notMem_responsiveRegion P ρ _ hnotmem]
    refine ((hasDerivAt_id t).const_add x₀).congr_of_eventuallyEq ?_
    filter_upwards [Iio_mem_nhds hlt_in] with s hs
    exact clusterFlow_of_le_entryTime P hspeed hpq y x₀ s hs.le
  · rcases lt_or_gt_of_ne hne_out with hlt_out | hgt_out
    · have hmem : clusterFlow P hspeed hpq y x₀ t ∈ P.responsiveRegion := ⟨by
        by_contra hlt; push Not at hlt
        linarith [(clusterFlow_lt_r₁_iff P hspeed hpq y x₀ ht.le).mp hlt], by
        by_contra hgt; push Not at hgt
        linarith [(r₂_lt_clusterFlow_iff P hspeed hpq y x₀ ht).mp hgt]⟩
      rw [clusterPointVelocity_of_mem_responsiveRegion P ρ _ hmem, hvel_eq]
      refine (((hasDerivAt_respClock P hspeed hpq y hjump).const_add (max P.r₁ x₀)).sub_const
        (respClock P ρ hpq y (entryTime P x₀))).congr_of_eventuallyEq ?_
      filter_upwards [Ioo_mem_nhds hgt_in hlt_out] with s hs
      exact clusterFlow_of_mem_Icc_entry_exit P hspeed hpq y x₀ s hs.1.le hs.2.le
    · have hnotmem : clusterFlow P hspeed hpq y x₀ t ∉ P.responsiveRegion := fun hmem ↦ by
        linarith [(r₂_lt_clusterFlow_iff P hspeed hpq y x₀ ht).mpr hgt_out, hmem.2]
      rw [clusterPointVelocity_of_notMem_responsiveRegion P ρ _ hnotmem]
      refine (((hasDerivAt_id t).const_add (max P.r₂ x₀)).sub_const
        (exitTime P hspeed hpq y x₀)).congr_of_eventuallyEq ?_
      filter_upwards [Ioi_mem_nhds hgt_out] with s hs
      exact clusterFlow_of_exitTime_le P hspeed hpq y x₀ s hs.le

/-- `clusterTraj P hspeed hpq y` solves `IsClusterODESolutionOn P ρ ... 0 τ` for any `τ ≥ 0`. -/
theorem isClusterODESolutionOn_clusterTraj (P : RegionParams) {ρ : ℝ → ℝ}
    (hspeed : HasPositiveClusterSpeed ρ p q) (hpq : p ≤ q) (y : Fin q → ℝ) (τ : ℝ) :
    IsClusterODESolutionOn P ρ (clusterTraj P hspeed hpq y) 0 τ := by
  refine ⟨fun _ ↦ ((continuous_clusterFlow P hspeed hpq).comp
      (continuous_const.prodMk (continuous_const.prodMk continuous_id))).continuousOn,
    fun _ ↦ ((continuous_clusterFlow P hspeed hpq).comp
      (continuous_const.prodMk (continuous_const.prodMk continuous_id))).continuousOn, ?_⟩
  let E : Finset ℝ := signalingJumpSet P y ∪ (Finset.univ.biUnion fun i : Fin q ↦
    {entryTime P (initDaughter y i), exitTime P hspeed hpq y (initDaughter y i)})
  refine ⟨E, fun t ht htE ↦ ?_⟩
  have hjump : t ∉ signalingJumpSet P y := fun h ↦ htE (Finset.mem_union_left _ h)
  have hne_in : ∀ i : Fin q, t ≠ entryTime P (initDaughter y i) := by
    intro i heq; apply htE; apply Finset.mem_union_right
    rw [Finset.mem_biUnion]; exact ⟨i, Finset.mem_univ i, by simp [heq]⟩
  have hne_out : ∀ i : Fin q, t ≠ exitTime P hspeed hpq y (initDaughter y i) := by
    intro i heq; apply htE; apply Finset.mem_union_right
    rw [Finset.mem_biUnion]; exact ⟨i, Finset.mem_univ i, by simp [heq]⟩
  exact ⟨fun i ↦ hasDerivAt_clusterFlow P hspeed hpq y (initDaughter y i)
      ht.1 hjump (hne_in i) (hne_out i),
    fun j ↦ hasDerivAt_clusterFlow P hspeed hpq y (initDaughter y ⟨q - p + j.val, by omega⟩)
      ht.1 hjump (hne_in _) (hne_out _)⟩

/-! ### Division Time and Standard-Simplex Return Map -/

private def clampLast (hq : 0 < q) (y : Fin q → ℝ) : ℝ :=
  min 1 (max 0 (initDaughter y ⟨q - 1, by omega⟩))

private lemma clampLast_mem_Icc (hq : 0 < q) (y : Fin q → ℝ) :
    clampLast hq y ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨le_min zero_le_one (le_max_left _ _), min_le_left _ _⟩

private lemma clampLast_eq_of_mem_stdSimplex (hq : 0 < q) {y : Fin q → ℝ}
    (hy : y ∈ Set.range (fun t : Convexity.StdSimplex ℝ (Fin q) ↦ (t.weights : Fin q → ℝ))) :
    clampLast hq y = initDaughter y ⟨q - 1, by omega⟩ := by
  have hmem := initDaughter_mem_Icc hq hy ⟨q - 1, by omega⟩
  rw [clampLast, max_eq_right hmem.1, min_eq_right hmem.2]

private lemma continuous_clampLast (hq : 0 < q) : Continuous (clampLast hq) :=
  continuous_const.min (continuous_const.max (continuous_initDaughter ⟨q - 1, by omega⟩))

private lemma exists_divTime (P : RegionParams) {ρ : ℝ → ℝ}
    (hspeed : HasPositiveClusterSpeed ρ p q) (hpq : p ≤ q) (hq : 0 < q) (y : Fin q → ℝ) :
    ∃ τ : ℝ, 0 ≤ τ ∧ clusterFlow P hspeed hpq y (clampLast hq y) τ = 1 := by
  have hmem := clampLast_mem_Icc hq y; have hcpos := cmin_pos hspeed
  have h0 : clusterFlow P hspeed hpq y (clampLast hq y) 0 ≤ 1 := by
    rw [clusterFlow_zero]; exact hmem.2
  have h1 : 1 ≤ clusterFlow P hspeed hpq y (clampLast hq y) (1 / cmin ρ p q) := by
    have hsub := cmin_mul_le_clusterFlow_sub P hspeed hpq y (clampLast hq y)
      (show (0 : ℝ) ≤ 1 / cmin ρ p q by positivity)
    rw [clusterFlow_zero, sub_zero, mul_div_cancel₀ _ hcpos.ne'] at hsub; linarith [hmem.1]
  have hcont : Continuous (clusterFlow P hspeed hpq y (clampLast hq y)) :=
    (continuous_clusterFlow P hspeed hpq).comp
      (continuous_const.prodMk (continuous_const.prodMk continuous_id))
  rcases intermediate_value_Icc (show (0 : ℝ) ≤ 1 / cmin ρ p q by positivity)
    hcont.continuousOn ⟨h0, h1⟩ with ⟨τ, hτ, heq⟩
  exact ⟨τ, hτ.1, heq⟩

/-- Return time $\tau(y) \ge 0$ at which the leading daughter cluster reaches phase $1$. -/
noncomputable def divTime (P : RegionParams) {ρ : ℝ → ℝ}
    (hspeed : HasPositiveClusterSpeed ρ p q) (hpq : p ≤ q) (hq : 0 < q) (y : Fin q → ℝ) : ℝ :=
  Classical.choose (exists_divTime P hspeed hpq hq y)

theorem divTime_nonneg (P : RegionParams) {ρ : ℝ → ℝ}
    (hspeed : HasPositiveClusterSpeed ρ p q) (hpq : p ≤ q) (hq : 0 < q) (y : Fin q → ℝ) :
    0 ≤ divTime P hspeed hpq hq y := (Classical.choose_spec (exists_divTime P hspeed hpq hq y)).1

private lemma clusterFlow_clampLast_divTime (P : RegionParams) {ρ : ℝ → ℝ}
    (hspeed : HasPositiveClusterSpeed ρ p q) (hpq : p ≤ q) (hq : 0 < q) (y : Fin q → ℝ) :
    clusterFlow P hspeed hpq y (clampLast hq y) (divTime P hspeed hpq hq y) = 1 :=
  (Classical.choose_spec (exists_divTime P hspeed hpq hq y)).2

theorem clusterFlow_last_divTime (P : RegionParams) {ρ : ℝ → ℝ}
    (hspeed : HasPositiveClusterSpeed ρ p q) (hpq : p ≤ q) (hq : 0 < q)
    {y : Fin q → ℝ}
    (hy : y ∈ Set.range (fun t : Convexity.StdSimplex ℝ (Fin q) ↦ (t.weights : Fin q → ℝ))) :
    clusterFlow P hspeed hpq y (initDaughter y ⟨q - 1, by omega⟩)
      (divTime P hspeed hpq hq y) = 1 := by
  rw [← clampLast_eq_of_mem_stdSimplex hq hy]
  exact clusterFlow_clampLast_divTime P hspeed hpq hq y

private lemma continuous_divTime (P : RegionParams) {ρ : ℝ → ℝ}
    (hspeed : HasPositiveClusterSpeed ρ p q) (hpq : p ≤ q) (hq : 0 < q) :
    Continuous (divTime P hspeed hpq hq) := by
  rw [continuous_iff_continuousAt]; intro y₀; rw [Metric.continuousAt_iff]; intro ε hε
  let τ₀ : ℝ := divTime P hspeed hpq hq y₀; have hcpos := cmin_pos hspeed
  have haux : Continuous (fun y : Fin q → ℝ ↦
      |clusterFlow P hspeed hpq y₀ (clampLast hq y₀) τ₀ -
        clusterFlow P hspeed hpq y (clampLast hq y) τ₀|) :=
    (continuous_const.sub ((continuous_clusterFlow P hspeed hpq).comp
      (continuous_id.prodMk ((continuous_clampLast hq).prodMk continuous_const)))).abs
  rcases Metric.continuousAt_iff.mp (haux.continuousAt : ContinuousAt _ y₀)
      (cmin ρ p q * ε) (mul_pos hcpos hε) with ⟨δ, hδpos, hbound⟩
  refine ⟨δ, hδpos, fun y hy ↦ ?_⟩
  have hlt := hbound hy
  have haux0 : |clusterFlow P hspeed hpq y₀ (clampLast hq y₀) τ₀ -
      clusterFlow P hspeed hpq y₀ (clampLast hq y₀) τ₀| = 0 := by simp
  rw [haux0, Real.dist_eq, sub_zero, abs_of_nonneg (abs_nonneg _)] at hlt
  set τ : ℝ := divTime P hspeed hpq hq y
  have hbilip : cmin ρ p q * |τ - τ₀| ≤
      |clusterFlow P hspeed hpq y (clampLast hq y) τ -
        clusterFlow P hspeed hpq y (clampLast hq y) τ₀| := by
    rcases le_total τ₀ τ with hle | hle
    · rw [abs_of_nonneg (sub_nonneg.mpr hle)]
      exact (cmin_mul_le_clusterFlow_sub P hspeed hpq y (clampLast hq y) hle).trans (le_abs_self _)
    · rw [abs_of_nonpos (sub_nonpos.mpr hle), neg_sub, abs_sub_comm]
      exact (cmin_mul_le_clusterFlow_sub P hspeed hpq y (clampLast hq y) hle).trans (le_abs_self _)
  have heq1 : clusterFlow P hspeed hpq y (clampLast hq y) τ =
      clusterFlow P hspeed hpq y₀ (clampLast hq y₀) τ₀ := by
    rw [clusterFlow_clampLast_divTime, clusterFlow_clampLast_divTime]
  rw [heq1] at hbilip
  rw [Real.dist_eq]; exact (mul_lt_mul_iff_of_pos_left hcpos).mp (hbilip.trans_lt hlt)

/-- Continuous Poincaré gap return self-map on the standard simplex in `Fin q → ℝ`. -/
@[expose] noncomputable def simplexMap (P : RegionParams) {ρ : ℝ → ℝ}
    (hspeed : HasPositiveClusterSpeed ρ p q) (hpq : p ≤ q) (hq : 0 < q)
    (y : Fin q → ℝ) (i : Fin q) : ℝ :=
  if _ : i.val = 0 then
    clusterFlow P hspeed hpq y (initDaughter y i) (divTime P hspeed hpq hq y)
  else
    clusterFlow P hspeed hpq y (initDaughter y i) (divTime P hspeed hpq hq y) -
      clusterFlow P hspeed hpq y (initDaughter y ⟨i.val - 1, by omega⟩)
        (divTime P hspeed hpq hq y)

@[simp]
theorem simplexMap_zero (P : RegionParams) {ρ : ℝ → ℝ}
    (hspeed : HasPositiveClusterSpeed ρ p q) (hpq : p ≤ q) (hq : 0 < q) (y : Fin q → ℝ) :
    simplexMap P hspeed hpq hq y ⟨0, hq⟩ =
      clusterFlow P hspeed hpq y 0 (divTime P hspeed hpq hq y) := by
  simp [simplexMap, initDaughter_zero]

theorem simplexMap_of_ne_zero (P : RegionParams) {ρ : ℝ → ℝ}
    (hspeed : HasPositiveClusterSpeed ρ p q) (hpq : p ≤ q) (hq : 0 < q)
    (y : Fin q → ℝ) {i : Fin q} (hi : i.val ≠ 0) :
    simplexMap P hspeed hpq hq y i =
      clusterFlow P hspeed hpq y (initDaughter y i) (divTime P hspeed hpq hq y) -
        clusterFlow P hspeed hpq y (initDaughter y ⟨i.val - 1, by omega⟩)
          (divTime P hspeed hpq hq y) := by
  simp [simplexMap, hi]

theorem continuous_simplexMap (P : RegionParams) {ρ : ℝ → ℝ}
    (hspeed : HasPositiveClusterSpeed ρ p q) (hpq : p ≤ q) (hq : 0 < q) :
    Continuous (simplexMap P hspeed hpq hq) := by
  refine continuous_pi fun i ↦ ?_
  have hterm : ∀ j : Fin q, Continuous (fun y : Fin q → ℝ ↦
      clusterFlow P hspeed hpq y (initDaughter y j) (divTime P hspeed hpq hq y)) := fun j ↦
    (continuous_clusterFlow P hspeed hpq).comp (continuous_id.prodMk
      ((continuous_initDaughter j).prodMk (continuous_divTime P hspeed hpq hq)))
  unfold simplexMap; split_ifs
  · exact hterm i
  · exact (hterm i).sub (hterm ⟨i.val - 1, by omega⟩)

theorem mapsTo_simplexMap (P : RegionParams) {ρ : ℝ → ℝ}
    (hspeed : HasPositiveClusterSpeed ρ p q) (hpq : p ≤ q) (hq : 0 < q) :
    Set.MapsTo (simplexMap P hspeed hpq hq)
      (Set.range (fun t : Convexity.StdSimplex ℝ (Fin q) ↦ (t.weights : Fin q → ℝ)))
      (Set.range (fun t : Convexity.StdSimplex ℝ (Fin q) ↦ (t.weights : Fin q → ℝ))) := by
  intro y hy; have hτ := divTime_nonneg P hspeed hpq hq y
  simp only [Convexity.StdSimplex.range_toFun_comp_weights, Set.mem_inter_iff, Set.mem_iInter,
    Set.mem_ofPred_eq]
  refine ⟨fun i ↦ ?_, ?_⟩
  · unfold simplexMap; split_ifs with h0
    · rw [show i = ⟨0, hq⟩ from Fin.ext h0, initDaughter_zero]
      have hmono := (clusterFlow_strictMono_right P hspeed hpq y 0).monotone hτ
      rwa [clusterFlow_zero] at hmono
    · have hle : initDaughter y ⟨i.val - 1, by omega⟩ ≤ initDaughter y i :=
        initDaughter_monotone hy (Nat.sub_le _ _)
      have hmono := (clusterFlow_strictMono_left P hspeed hpq y hτ).monotone hle
      linarith
  · have hpartial : ∀ m : ℕ, (hm : 1 ≤ m) → (hmq : m ≤ q) →
        (∑ i ∈ Finset.univ.filter (fun i : Fin q ↦ i.val < m), simplexMap P hspeed hpq hq y i) =
          clusterFlow P hspeed hpq y (initDaughter y ⟨m - 1, by omega⟩)
            (divTime P hspeed hpq hq y) := by
      intro m hm hmq; induction m, hm using Nat.le_induction with
      | base =>
        have hfilter : (Finset.univ.filter fun i : Fin q ↦ i.val < 1) = {⟨0, hq⟩} := by
          ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
            Fin.ext_iff]; omega
        rw [hfilter, Finset.sum_singleton]; simp [simplexMap]
      | succ k hk ih =>
        have hfilter : (Finset.univ.filter fun i : Fin q ↦ i.val < k + 1) =
            insert ⟨k, hmq⟩ (Finset.univ.filter fun i : Fin q ↦ i.val < k) := by
          ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
            Fin.ext_iff]; omega
        rw [hfilter, Finset.sum_insert (by simp), ih (Nat.le_of_succ_le hmq)]
        have hk_ne : k ≠ 0 := by omega
        simp [simplexMap, hk_ne]
    rw [← show (Finset.univ.filter fun i : Fin q ↦ i.val < q) = Finset.univ by ext i; simp,
      hpartial q hq le_rfl, clusterFlow_last_divTime P hspeed hpq hq hy]

end FlowConstruction

end Papers.arxiv_2608_03604
