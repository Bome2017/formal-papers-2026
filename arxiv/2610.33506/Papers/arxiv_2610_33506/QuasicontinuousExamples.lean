module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mandeep Kumar, Brij Kishore Tyagi, "On some
   bounds for cardinal invariants of the space of quasicontinuous functions with the topology of
   pointwise convergence", arXiv:2610.33506, https://arxiv.org/abs/2610.33506. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Topology.ContinuousMap.Quasicontinuous
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Section 1 Concrete Quasicontinuous Non-Continuous Functions

Formalization of the Section 1 examples of quasicontinuous maps that fail to be continuous from
Mandeep Kumar and Brij Kishore Tyagi, *On some bounds for cardinal invariants of the space of
quasicontinuous functions with the topology of pointwise convergence* (`arXiv:2610.33506`).

## Main declarations

- `Papers.arxiv_2610_33506.HalfOpenUnitInterval`,
  `Papers.arxiv_2610_33506.doublingMap`,
  `Papers.arxiv_2610_33506.coe_doublingMap`,
  `Papers.arxiv_2610_33506.isQuasicontinuous_doublingMap`,
  `Papers.arxiv_2610_33506.not_continuousAt_doublingMap_half`,
  `Papers.arxiv_2610_33506.not_continuous_doublingMap`:
  the doubling map $D : [0, 1) \to [0, 1)$, $D(x) = 2x \bmod 1$.
- `Papers.arxiv_2610_33506.sinInvExt`,
  `Papers.arxiv_2610_33506.isQuasicontinuous_sinInvExt`,
  `Papers.arxiv_2610_33506.not_continuousAt_sinInvExt_zero`,
  `Papers.arxiv_2610_33506.not_continuous_sinInvExt`:
  the extended topologist's sine function on $\mathbb{R}$.
- `Papers.arxiv_2610_33506.realFloorMap`,
  `Papers.arxiv_2610_33506.isQuasicontinuous_realFloorMap`,
  `Papers.arxiv_2610_33506.not_continuousAt_realFloorMap_zero`,
  `Papers.arxiv_2610_33506.not_continuous_realFloorMap`:
  the real floor function $x \mapsto \lfloor x \rfloor$.
- `Papers.arxiv_2610_33506.IsLeftContinuous`,
  `Papers.arxiv_2610_33506.IsRightContinuous`,
  `Papers.arxiv_2610_33506.IsLeftContinuous.isQuasicontinuous`,
  `Papers.arxiv_2610_33506.IsRightContinuous.isQuasicontinuous`,
  `Papers.arxiv_2610_33506.exists_monotone_isLeftContinuous_not_continuous`,
  `Papers.arxiv_2610_33506.exists_monotone_isRightContinuous_not_continuous`:
  left-continuous and right-continuous functions $\mathbb{R} \to Y$ are quasicontinuous, with
  concrete monotone discontinuous real-valued witnesses.

## Source correspondence

- `On_some_bounds_for_cardinal_invariants.tex`, Section 1
  (, lines 73–79).

## Formalization Notes

None.
-/

public section

open Filter Function Set TopologicalSpace Topology
open scoped Topology

namespace Papers.arxiv_2610_33506

/-- The half-open unit interval $[0, 1) \subseteq \mathbb{R}$. -/
abbrev HalfOpenUnitInterval : Type := ↥(Set.Ico (0 : ℝ) 1)

/-- The doubling map $D : [0, 1) \to [0, 1)$ defined by $D(x) = 2x \bmod 1$, i.e., $2x$ on
$[0, 1/2)$ and $2x - 1$ on $[1/2, 1)$. -/
@[expose] noncomputable def doublingMap (x : HalfOpenUnitInterval) : HalfOpenUnitInterval :=
  ⟨Int.fract (2 * (x : ℝ)), Int.fract_nonneg _, Int.fract_lt_one _⟩

/-- Definitional formula for `doublingMap`. -/
theorem doublingMap_def (x : HalfOpenUnitInterval) :
    doublingMap x = ⟨Int.fract (2 * (x : ℝ)), Int.fract_nonneg _, Int.fract_lt_one _⟩ :=
  rfl

/-- Explicit piecewise formula for `doublingMap` on $[0, 1/2)$ vs. $[1/2, 1)$. -/
@[simp, grind =] theorem coe_doublingMap (x : HalfOpenUnitInterval) :
    (doublingMap x : ℝ) = if (x : ℝ) < 1 / 2 then 2 * (x : ℝ) else 2 * (x : ℝ) - 1 := by
  rcases x with ⟨t, ht0, ht1⟩
  change Int.fract (2 * t) = _
  split_ifs with hlt
  · exact Int.fract_eq_self.mpr ⟨by linarith, by linarith⟩
  · have hfloor : ⌊2 * t⌋ = 1 :=
      Int.floor_eq_iff.mpr ⟨by norm_num; linarith, by norm_num; linarith⟩
    rw [Int.fract, hfloor]
    norm_num

/-- The doubling map $D : [0, 1) \to [0, 1)$ is quasicontinuous. -/
theorem isQuasicontinuous_doublingMap : IsQuasicontinuous doublingMap := by
  intro x
  rw [isQuasicontinuousAt_iff]
  intro U hUo hxU V hVo hfxV
  rcases Metric.isOpen_iff.mp hUo x hxU with ⟨ε₁, hε₁, hballU⟩
  rcases Metric.isOpen_iff.mp hVo (doublingMap x) hfxV with ⟨ε₂, hε₂, hballV⟩
  by_cases hlt : (x : ℝ) < 1 / 2
  · let δ : ℝ := min (min ε₁ (ε₂ / 2)) (1 / 2 - (x : ℝ))
    have hδ : 0 < δ := lt_min (lt_min hε₁ (half_pos hε₂)) (sub_pos.mpr hlt)
    let G : Set HalfOpenUnitInterval :=
      {y : HalfOpenUnitInterval | (y : ℝ) ∈ Set.Ioo (x : ℝ) ((x : ℝ) + δ)}
    have hGo : IsOpen G := isOpen_Ioo.preimage continuous_subtype_val
    have hGne : G.Nonempty := by
      refine ⟨⟨(x : ℝ) + δ / 2, ?_, ?_⟩, ?_⟩
      · linarith [x.2.1]
      · have hδle : δ ≤ 1 / 2 - (x : ℝ) := min_le_right _ _
        linarith
      · exact ⟨by linarith, by linarith⟩
    refine ⟨G, hGo, hGne, fun y hy ↦ ?_, fun y hy ↦ ?_⟩
    · refine hballU ?_
      rw [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq, abs_of_pos (sub_pos.mpr hy.1)]
      have hδ1 : δ ≤ ε₁ := (min_le_left _ _).trans (min_le_left _ _)
      linarith [hy.2]
    · refine hballV ?_
      have hy_half : (y : ℝ) < 1 / 2 := by
        have hδle : δ ≤ 1 / 2 - (x : ℝ) := min_le_right _ _
        linarith [hy.2]
      rw [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq, coe_doublingMap y, coe_doublingMap x,
        ite_eq_left hy_half, ite_eq_left hlt]
      have hpos : 0 < 2 * (y : ℝ) - 2 * (x : ℝ) := by linarith [hy.1]
      rw [abs_of_pos hpos]
      have hδ2 : δ ≤ ε₂ / 2 := (min_le_left _ _).trans (min_le_right _ _)
      linarith [hy.2]
  · let δ : ℝ := min (min ε₁ (ε₂ / 2)) (1 - (x : ℝ))
    have hδ : 0 < δ := lt_min (lt_min hε₁ (half_pos hε₂)) (sub_pos.mpr x.2.2)
    let G : Set HalfOpenUnitInterval :=
      {y : HalfOpenUnitInterval | (y : ℝ) ∈ Set.Ioo (x : ℝ) ((x : ℝ) + δ)}
    have hGo : IsOpen G := isOpen_Ioo.preimage continuous_subtype_val
    have hGne : G.Nonempty := by
      refine ⟨⟨(x : ℝ) + δ / 2, ?_, ?_⟩, ?_⟩
      · linarith [x.2.1]
      · have hδle : δ ≤ 1 - (x : ℝ) := min_le_right _ _
        linarith
      · exact ⟨by linarith, by linarith⟩
    refine ⟨G, hGo, hGne, fun y hy ↦ ?_, fun y hy ↦ ?_⟩
    · refine hballU ?_
      rw [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq, abs_of_pos (sub_pos.mpr hy.1)]
      have hδ1 : δ ≤ ε₁ := (min_le_left _ _).trans (min_le_left _ _)
      linarith [hy.2]
    · refine hballV ?_
      have hy_not_lt : ¬ (y : ℝ) < 1 / 2 := not_lt.mpr (by linarith [hy.1])
      rw [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq, coe_doublingMap y, coe_doublingMap x,
        ite_eq_right hy_not_lt, ite_eq_right hlt]
      have hpos : 0 < (2 * (y : ℝ) - 1) - (2 * (x : ℝ) - 1) := by linarith [hy.1]
      rw [abs_of_pos hpos]
      have hδ2 : δ ≤ ε₂ / 2 := (min_le_left _ _).trans (min_le_right _ _)
      linarith [hy.2]

/-- The doubling map $D : [0, 1) \to [0, 1)$ fails continuity at $x = 1/2$. -/
theorem not_continuousAt_doublingMap_half :
    ¬ ContinuousAt doublingMap ⟨1 / 2, by norm_num, by norm_num⟩ := by
  let x₀ : HalfOpenUnitInterval := ⟨1 / 2, by norm_num, by norm_num⟩
  intro hcont
  have hx₀val : (doublingMap x₀ : ℝ) = 0 := by
    rw [coe_doublingMap]; norm_num [x₀]
  let V : Set HalfOpenUnitInterval := {y : HalfOpenUnitInterval | (y : ℝ) < 1 / 2}
  have hVo : IsOpen V := isOpen_Iio.preimage continuous_subtype_val
  have hfx₀V : doublingMap x₀ ∈ V := by change (doublingMap x₀ : ℝ) < 1 / 2; linarith
  rcases Metric.mem_nhds_iff.mp (hcont (hVo.mem_nhds hfx₀V)) with ⟨ε, hε, hball⟩
  let δ : ℝ := min (ε / 2) (1 / 4)
  have hδ : 0 < δ := lt_min (half_pos hε) (by norm_num)
  let y : HalfOpenUnitInterval := ⟨1 / 2 - δ, by
    have : δ ≤ 1 / 4 := min_le_right _ _; linarith, by linarith⟩
  have hyball : y ∈ Metric.ball x₀ ε := by
    rw [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq]
    change |(1 / 2 - δ) - 1 / 2| < ε
    rw [show (1 / 2 - δ) - 1 / 2 = -δ by ring, abs_neg, abs_of_pos hδ]
    have : δ ≤ ε / 2 := min_le_left _ _
    linarith
  have hyV : doublingMap y ∈ V := hball hyball
  change (doublingMap y : ℝ) < 1 / 2 at hyV
  rw [coe_doublingMap, ite_eq_left (show (y : ℝ) < 1 / 2 by change 1 / 2 - δ < 1 / 2; linarith)]
    at hyV
  change 2 * (1 / 2 - δ) < 1 / 2 at hyV
  have : δ ≤ 1 / 4 := min_le_right _ _
  linarith

/-- The doubling map $D : [0, 1) \to [0, 1)$ is not continuous. -/
theorem not_continuous_doublingMap : ¬ Continuous doublingMap :=
  fun hc ↦ not_continuousAt_doublingMap_half hc.continuousAt

/-- The extended topologist's sine function $f : \mathbb{R} \to \mathbb{R}$ given by
$\sin(1/x)$ for $x \ne 0$ and $0$ at $x = 0$. -/
@[expose] noncomputable def sinInvExt (x : ℝ) : ℝ :=
  if x = 0 then 0 else Real.sin (1 / x)

/-- Definitional formula for `sinInvExt`. -/
theorem sinInvExt_def (x : ℝ) : sinInvExt x = if x = 0 then 0 else Real.sin (1 / x) := rfl

@[simp, grind =] theorem sinInvExt_zero : sinInvExt 0 = 0 := by simp [sinInvExt]

/-- Evaluation of `sinInvExt` away from $0$. -/
theorem sinInvExt_of_ne_zero {x : ℝ} (hx : x ≠ 0) : sinInvExt x = Real.sin (1 / x) :=
  ite_eq_right hx

/-- `sinInvExt` is continuous at every nonzero real number. -/
theorem continuousAt_sinInvExt_of_ne_zero {x : ℝ} (hx : x ≠ 0) : ContinuousAt sinInvExt x := by
  have hcongr : sinInvExt =ᶠ[𝓝 x] fun y : ℝ ↦ Real.sin (1 / y) := by
    filter_upwards [eventually_ne_nhds hx] with y hy
    exact sinInvExt_of_ne_zero hy
  exact ContinuousAt.congr
    (Real.continuous_sin.continuousAt.comp (continuousAt_const.div continuousAt_id hx)) hcongr.symm

/-- The extended $\sin(1/x)$ function is quasicontinuous on $\mathbb{R}$. -/
theorem isQuasicontinuous_sinInvExt : IsQuasicontinuous sinInvExt := by
  intro x
  by_cases hx : x = 0
  · subst hx
    rw [isQuasicontinuousAt_iff]
    intro U hUo h0U V hVo h0V
    rcases Metric.isOpen_iff.mp hUo 0 h0U with ⟨ε, hε, hballU⟩
    obtain ⟨k, hk⟩ := exists_nat_gt (1 / (ε * Real.pi))
    let x₁ : ℝ := 1 / (((k : ℝ) + 1) * Real.pi)
    have hdenom : 0 < ((k : ℝ) + 1) * Real.pi := by positivity
    have hx₁pos : 0 < x₁ := div_pos zero_lt_one hdenom
    have hx₁lt : x₁ < ε := by
      have hkpos : 1 / (ε * Real.pi) < (k : ℝ) + 1 := by linarith
      have h1 : 1 < ((k : ℝ) + 1) * (ε * Real.pi) :=
        (div_lt_iff₀ (mul_pos hε Real.pi_pos)).mp hkpos
      exact (div_lt_iff₀ hdenom).mpr (by linarith)
    have hx₁U : x₁ ∈ U := hballU (by
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hx₁pos]; exact hx₁lt)
    have hfx₁ : sinInvExt x₁ = 0 := by
      rw [sinInvExt_of_ne_zero (ne_of_gt hx₁pos), one_div_one_div,
        show ((k : ℝ) + 1) * Real.pi = ↑(k + 1) * Real.pi by push_cast; rfl]
      exact Real.sin_nat_mul_pi (k + 1)
    have hfx₁V : sinInvExt x₁ ∈ V := by rwa [hfx₁, ← sinInvExt_zero]
    have hnhds : U ∩ sinInvExt ⁻¹' V ∈ 𝓝 x₁ :=
      Filter.inter_mem (hUo.mem_nhds hx₁U)
        ((continuousAt_sinInvExt_of_ne_zero (ne_of_gt hx₁pos)) (hVo.mem_nhds hfx₁V))
    rcases mem_nhds_iff.mp hnhds with ⟨G, hGsub, hGo, hx₁G⟩
    exact ⟨G, hGo, ⟨x₁, hx₁G⟩, fun y hy ↦ (hGsub hy).1, fun y hy ↦ (hGsub hy).2⟩
  · exact (continuousAt_sinInvExt_of_ne_zero hx).isQuasicontinuousAt

/-- `sinInvExt` fails continuity at $0$. -/
theorem not_continuousAt_sinInvExt_zero : ¬ ContinuousAt sinInvExt 0 := by
  intro hcont
  have hmem : sinInvExt ⁻¹' Set.Ioo (-1 / 2 : ℝ) (1 / 2) ∈ 𝓝 (0 : ℝ) :=
    hcont (isOpen_Ioo.mem_nhds (by simp [sinInvExt]; norm_num))
  rcases Metric.mem_nhds_iff.mp hmem with ⟨ε, hε, hball⟩
  obtain ⟨k, hk⟩ := exists_nat_gt (1 / (ε * (2 * Real.pi)))
  let y : ℝ := 1 / (2 * Real.pi * ((k : ℝ) + 1) + Real.pi / 2)
  have hden : 0 < 2 * Real.pi * ((k : ℝ) + 1) + Real.pi / 2 := by positivity
  have hypos : 0 < y := div_pos zero_lt_one hden
  have hylt : y < ε := by
    have hk' : 1 < ((k : ℝ) + 1) * (ε * (2 * Real.pi)) :=
      (div_lt_iff₀ (mul_pos hε (by positivity))).mp (by linarith)
    refine (div_lt_iff₀ hden).mpr ?_
    nlinarith [Real.pi_pos]
  have hyball : y ∈ Metric.ball (0 : ℝ) ε := by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hypos]; exact hylt
  have hyIoo : sinInvExt y ∈ Set.Ioo (-1 / 2 : ℝ) (1 / 2) := hball hyball
  have hval : sinInvExt y = 1 := by
    rw [sinInvExt_of_ne_zero (ne_of_gt hypos), one_div_one_div,
      show 2 * Real.pi * ((k : ℝ) + 1) + Real.pi / 2 =
        Real.pi / 2 + ↑(k + 1) * (2 * Real.pi) by push_cast; ring,
      Real.sin_add_nat_mul_two_pi, Real.sin_pi_div_two]
  linarith [hyIoo.2]

/-- `sinInvExt` is not continuous on $\mathbb{R}$. -/
theorem not_continuous_sinInvExt : ¬ Continuous sinInvExt :=
  fun hc ↦ not_continuousAt_sinInvExt_zero hc.continuousAt

/-- The real floor function $x \mapsto (\lfloor x \rfloor : \mathbb{R})$. -/
@[expose] noncomputable def realFloorMap (x : ℝ) : ℝ := (⌊x⌋ : ℝ)

/-- Definitional formula for `realFloorMap`. -/
theorem realFloorMap_def : realFloorMap = fun x : ℝ ↦ (⌊x⌋ : ℝ) := rfl

@[simp, grind =] theorem realFloorMap_apply (x : ℝ) : realFloorMap x = (⌊x⌋ : ℝ) := rfl

/-- The floor function $x \mapsto (\lfloor x \rfloor : \mathbb{R})$ is quasicontinuous on
$\mathbb{R}$. -/
theorem isQuasicontinuous_realFloorMap : IsQuasicontinuous realFloorMap := by
  refine isQuasicontinuous_of_forall_mem_closure_open_const fun x ↦ ?_
  let n : ℤ := ⌊x⌋
  refine ⟨Set.Ioo (n : ℝ) ((n : ℝ) + 1), isOpen_Ioo, ?_, fun y hy ↦ ?_⟩
  · rw [closure_Ioo (by linarith : (n : ℝ) ≠ (n : ℝ) + 1)]
    exact ⟨Int.floor_le x, (Int.lt_floor_add_one x).le⟩
  · simp only [realFloorMap_apply]
    congr 1
    exact Int.floor_eq_iff.mpr ⟨hy.1.le, hy.2⟩

/-- The real floor function fails continuity at $0$. -/
theorem not_continuousAt_realFloorMap_zero : ¬ ContinuousAt realFloorMap 0 := by
  intro hcont
  have hmem : realFloorMap ⁻¹' Set.Ioo (-1 / 2 : ℝ) (1 / 2) ∈ 𝓝 (0 : ℝ) :=
    hcont (isOpen_Ioo.mem_nhds (by simp; norm_num))
  rcases Metric.mem_nhds_iff.mp hmem with ⟨ε, hε, hball⟩
  let δ : ℝ := min (ε / 2) (1 / 2)
  have hδpos : 0 < δ := lt_min (half_pos hε) (by norm_num)
  have hδle : δ ≤ 1 / 2 := min_le_right _ _
  let y : ℝ := -δ
  have hyball : y ∈ Metric.ball (0 : ℝ) ε := by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_neg, abs_of_pos hδpos]
    exact (min_le_left _ _).trans_lt (half_lt_self hε)
  have hyIoo : realFloorMap y ∈ Set.Ioo (-1 / 2 : ℝ) (1 / 2) := hball hyball
  have hfloor : ⌊y⌋ = -1 := by
    refine Int.floor_eq_iff.mpr ⟨?_, ?_⟩
    · norm_num [y]; linarith
    · norm_num [y]; linarith
  have hval : realFloorMap y = -1 := by simp [hfloor]
  linarith [hyIoo.1]

/-- The real floor function is not continuous on $\mathbb{R}$. -/
theorem not_continuous_realFloorMap : ¬ Continuous realFloorMap :=
  fun hc ↦ not_continuousAt_realFloorMap_zero hc.continuousAt

/-- A function $f : \mathbb{R} \to Y$ is *left-continuous* if it is continuous within $(-\infty, x]$
at every $x \in \mathbb{R}$. -/
@[expose] def IsLeftContinuous {Y : Type*} [TopologicalSpace Y] (f : ℝ → Y) : Prop :=
  ∀ x : ℝ, ContinuousWithinAt f (Set.Iic x) x

theorem isLeftContinuous_def {Y : Type*} [TopologicalSpace Y] (f : ℝ → Y) :
    IsLeftContinuous f = (∀ x : ℝ, ContinuousWithinAt f (Set.Iic x) x) := rfl

@[simp, grind =] theorem isLeftContinuous_iff {Y : Type*} [TopologicalSpace Y] {f : ℝ → Y} :
    IsLeftContinuous f ↔ ∀ x : ℝ, ContinuousWithinAt f (Set.Iic x) x := Iff.rfl

/-- A function $f : \mathbb{R} \to Y$ is *right-continuous* if it is continuous within $[x, \infty)$
at every $x \in \mathbb{R}$. -/
@[expose] def IsRightContinuous {Y : Type*} [TopologicalSpace Y] (f : ℝ → Y) : Prop :=
  ∀ x : ℝ, ContinuousWithinAt f (Set.Ici x) x

theorem isRightContinuous_def {Y : Type*} [TopologicalSpace Y] (f : ℝ → Y) :
    IsRightContinuous f = (∀ x : ℝ, ContinuousWithinAt f (Set.Ici x) x) := rfl

@[simp, grind =] theorem isRightContinuous_iff {Y : Type*} [TopologicalSpace Y] {f : ℝ → Y} :
    IsRightContinuous f ↔ ∀ x : ℝ, ContinuousWithinAt f (Set.Ici x) x := Iff.rfl

/-- Every left-continuous function $f : \mathbb{R} \to Y$ is quasicontinuous (in particular, every
monotone left-continuous real-valued function on $\mathbb{R}$ is quasicontinuous). -/
theorem IsLeftContinuous.isQuasicontinuous {Y : Type*} [TopologicalSpace Y] {f : ℝ → Y}
    (hf : IsLeftContinuous f) : IsQuasicontinuous f := by
  intro x
  rw [isQuasicontinuousAt_iff]
  intro U hUo hxU V hVo hfxV
  rcases Metric.isOpen_iff.mp hUo x hxU with ⟨ε₁, hε₁, hballU⟩
  rcases Metric.mem_nhdsWithin_iff.mp (hf x (hVo.mem_nhds hfxV)) with ⟨ε₂, hε₂, hballV⟩
  let δ : ℝ := min ε₁ ε₂
  have hδ : 0 < δ := lt_min hε₁ hε₂
  refine ⟨Set.Ioo (x - δ) x, isOpen_Ioo, Set.nonempty_Ioo.mpr (by linarith), ?_, ?_⟩
  · intro y hy
    refine hballU ?_
    rw [Metric.mem_ball, Real.dist_eq, abs_of_neg (sub_neg.mpr hy.2)]
    linarith [hy.1, min_le_left ε₁ ε₂]
  · intro y hy
    refine hballV ⟨?_, hy.2.le⟩
    rw [Metric.mem_ball, Real.dist_eq, abs_of_neg (sub_neg.mpr hy.2)]
    linarith [hy.1, min_le_right ε₁ ε₂]

/-- Every right-continuous function $f : \mathbb{R} \to Y$ is quasicontinuous (in particular, every
monotone right-continuous real-valued function on $\mathbb{R}$ is quasicontinuous). -/
theorem IsRightContinuous.isQuasicontinuous {Y : Type*} [TopologicalSpace Y] {f : ℝ → Y}
    (hf : IsRightContinuous f) : IsQuasicontinuous f := by
  intro x
  rw [isQuasicontinuousAt_iff]
  intro U hUo hxU V hVo hfxV
  rcases Metric.isOpen_iff.mp hUo x hxU with ⟨ε₁, hε₁, hballU⟩
  rcases Metric.mem_nhdsWithin_iff.mp (hf x (hVo.mem_nhds hfxV)) with ⟨ε₂, hε₂, hballV⟩
  let δ : ℝ := min ε₁ ε₂
  have hδ : 0 < δ := lt_min hε₁ hε₂
  refine ⟨Set.Ioo x (x + δ), isOpen_Ioo, Set.nonempty_Ioo.mpr (by linarith), ?_, ?_⟩
  · intro y hy
    refine hballU ?_
    rw [Metric.mem_ball, Real.dist_eq, abs_of_pos (sub_pos.mpr hy.1)]
    linarith [hy.2, min_le_left ε₁ ε₂]
  · intro y hy
    refine hballV ⟨?_, hy.1.le⟩
    rw [Metric.mem_ball, Real.dist_eq, abs_of_pos (sub_pos.mpr hy.1)]
    linarith [hy.2, min_le_right ε₁ ε₂]

/-- Concrete monotone left-continuous real function that is not continuous:
$\mathbf{1}_{(0, \infty)}$. -/
theorem exists_monotone_isLeftContinuous_not_continuous :
    ∃ f : ℝ → ℝ, Monotone f ∧ IsLeftContinuous f ∧ IsQuasicontinuous f ∧ ¬ Continuous f := by
  let f : ℝ → ℝ := Set.indicator (Set.Ioi (0 : ℝ)) 1
  have hmono : Monotone f := by
    intro a b hab
    by_cases ha : 0 < a
    · have hb : 0 < b := ha.trans_le hab
      simp [f, ha, hb]
    · by_cases hb : 0 < b
      · simp [f, ha, hb]
      · simp [f, ha, hb]
  have hleft : IsLeftContinuous f := by
    intro x
    by_cases hx : x ≤ 0
    · have heq : Set.EqOn f (fun _ ↦ (0 : ℝ)) (Set.Iic x) := fun y hy ↦
        Set.indicator_of_notMem (not_lt.mpr (hy.trans hx)) _
      exact continuousWithinAt_const.congr heq (heq (le_rfl : x ≤ x))
    · have hxpos : 0 < x := lt_of_not_ge hx
      have hev : f =ᶠ[𝓝[≤] x] fun _ ↦ (1 : ℝ) := by
        filter_upwards [nhdsWithin_le_nhds (isOpen_Ioi.mem_nhds hxpos)] with y hy
        exact Set.indicator_of_mem hy _
      exact continuousWithinAt_const.congr_of_eventuallyEq hev (Set.indicator_of_mem hxpos _)
  have hnotcont : ¬ Continuous f := by
    intro hc
    have hmem : f ⁻¹' Set.Ioo (-1 / 2 : ℝ) (1 / 2) ∈ 𝓝 (0 : ℝ) :=
      hc.continuousAt (isOpen_Ioo.mem_nhds (by simp [f]; norm_num))
    rcases Metric.mem_nhds_iff.mp hmem with ⟨ε, hε, hball⟩
    have hy : f (ε / 2) ∈ Set.Ioo (-1 / 2 : ℝ) (1 / 2) := hball (by
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos (half_pos hε)]
      exact half_lt_self hε)
    have hval : f (ε / 2) = 1 := Set.indicator_of_mem (half_pos hε) _
    linarith [hy.2]
  exact ⟨f, hmono, hleft, hleft.isQuasicontinuous, hnotcont⟩

/-- Concrete monotone right-continuous real function that is not continuous:
$\mathbf{1}_{[0, \infty)}$. -/
theorem exists_monotone_isRightContinuous_not_continuous :
    ∃ f : ℝ → ℝ, Monotone f ∧ IsRightContinuous f ∧ IsQuasicontinuous f ∧ ¬ Continuous f := by
  let f : ℝ → ℝ := Set.indicator (Set.Ici (0 : ℝ)) 1
  have hmono : Monotone f := by
    intro a b hab
    by_cases ha : 0 ≤ a
    · have hb : 0 ≤ b := ha.trans hab
      simp [f, ha, hb]
    · by_cases hb : 0 ≤ b
      · simp [f, ha, hb]
      · simp [f, ha, hb]
  have hright : IsRightContinuous f := by
    intro x
    by_cases hx : 0 ≤ x
    · have heq : Set.EqOn f (fun _ ↦ (1 : ℝ)) (Set.Ici x) := fun y hy ↦
        Set.indicator_of_mem (hx.trans hy) _
      exact continuousWithinAt_const.congr heq (heq (le_rfl : x ≤ x))
    · have hxneg : x < 0 := lt_of_not_ge hx
      have hev : f =ᶠ[𝓝[≥] x] fun _ ↦ (0 : ℝ) := by
        filter_upwards [nhdsWithin_le_nhds (isOpen_Iio.mem_nhds hxneg)] with y hy
        exact Set.indicator_of_notMem (not_le.mpr hy) _
      exact continuousWithinAt_const.congr_of_eventuallyEq hev (Set.indicator_of_notMem hx _)
  have hnotcont : ¬ Continuous f := by
    intro hc
    have hmem : f ⁻¹' Set.Ioo (1 / 2 : ℝ) (3 / 2) ∈ 𝓝 (0 : ℝ) :=
      hc.continuousAt (isOpen_Ioo.mem_nhds (by simp [f]; norm_num))
    rcases Metric.mem_nhds_iff.mp hmem with ⟨ε, hε, hball⟩
    have hy : f (-(ε / 2)) ∈ Set.Ioo (1 / 2 : ℝ) (3 / 2) := hball (by
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_neg, abs_of_pos (half_pos hε)]
      exact half_lt_self hε)
    have hnotmem : -(ε / 2) ∉ Set.Ici (0 : ℝ) := by
      change ¬ 0 ≤ -(ε / 2)
      linarith [half_pos hε]
    have hval : f (-(ε / 2)) = 0 := Set.indicator_of_notMem hnotmem _
    linarith [hy.1]
  exact ⟨f, hmono, hright, hright.isQuasicontinuous, hnotcont⟩

end Papers.arxiv_2610_33506
