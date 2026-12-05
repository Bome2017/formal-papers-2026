module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vinzenz Thoma, Zebang Shen, Niao He, "On
   the Connectedness of Sublevel Sets in Invex Optimization", arXiv:2604.12045v1,
   https://arxiv.org/abs/2604.12045. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Topology.Connected.Continuum
public import PaperLib.Topology.Semicontinuity.SetValued.Basic
public import Mathlib.Analysis.Normed.Group.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Topology.Compactness.Compact
public import Mathlib.Topology.MetricSpace.HausdorffDistance
public import Mathlib.Topology.MetricSpace.Thickening
public import Mathlib.Topology.Semicontinuity.Hemicontinuity

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Best-Response Regularity, Error Bounds, and Auxiliary Topological Lemmas

This module formalizes the set-valued regularity definitions and auxiliary topological lemmas used
across the minimax and $n$-player game sections of Vinzenz Thoma, Zebang Shen, and Niao He,
*On the Connectedness of Sublevel Sets in Invex Optimization* (`arXiv:2604.12045v1`), on canonical
`Mathlib` (`UpperHemicontinuous`, `LowerHemicontinuous`, `Metric.infDist`, `Metric.thickening`) and
`PaperLib` (`SetValued`, `TopologicalSpace.IsContinuum`) carriers under standard Lean axioms.

## Main declarations

- `upperHemicontinuousAt_iff_open`, `upperHemicontinuous_iff_open`,
  `upperHemicontinuousAt_iff_thickening`, `isPreconnected_imageOn_of_upperHemicontinuous`,
  `isConnected_imageOn_of_upperHemicontinuous`: open-neighborhood, metric thickening, and
  connected-image results for Mathlib's `UpperHemicontinuousAt` / `UpperHemicontinuous`.
- `lowerHemicontinuousAt_iff_open`, `lowerHemicontinuousAt_iff_ball`,
  `lowerHemicontinuousAt_iff_infDist`: open-neighborhood, ball, and infimum-distance
  characterizations of Mathlib's `LowerHemicontinuousAt`.
- `IsLocallyInnerHolderAt`, `IsLocallyInnerLipschitzAt`,
  `isLocallyInnerHolderAt_one_iff_isLocallyInnerLipschitzAt`,
  `isLocallyInnerLipschitzAt_iff_exists_isOpen`, `IsLocallyInnerHolderAt.of_exponent_ge`,
  `lowerHemicontinuousAt_of_forall_isLocallyInnerHolderAt`,
  `lowerHemicontinuousAt_of_forall_isLocallyInnerLipschitzAt`: local inner Hölder and Lipschitz
  continuity, exponent monotonicity, and implication to `LowerHemicontinuousAt`.
- `HasLocalErrorBoundOn`, `isLocallyInnerLipschitzAt_of_hasLocalErrorBoundOn`: residual-based
  local error bound and implication to local inner Lipschitz continuity.
- `continuousOn_compact_slice_uniform`, `uniformCont_compact_slice`: parametric uniform
  continuity on compact slices via `generalized_tube_lemma`.
- `isContinuum_iInter_antitone`: connected finite intersection property for antitone continua.

## Source correspondence (`arXiv:2604.12045v1`)

- Definition A.2 (`chapters/appendix.tex:381-384`): `upperHemicontinuousAt_iff_open`,
  `upperHemicontinuous_iff_open`, `upperHemicontinuousAt_iff_thickening`,
  `isPreconnected_imageOn_of_upperHemicontinuous`, `isConnected_imageOn_of_upperHemicontinuous`.
- Definition A.3 and Lemma 6 first part (`chapters/appendix.tex:417-420, 428-431`):
  `lowerHemicontinuousAt_iff_open`, `lowerHemicontinuousAt_iff_ball`,
  `lowerHemicontinuousAt_iff_infDist`.
- Definition 3.2 (`chapters/games.tex:81-87`) and local inner Hölder continuity in Appendix B
  (`chapters/appendix.tex:605-612`): `IsLocallyInnerHolderAt`, `IsLocallyInnerLipschitzAt`,
  `isLocallyInnerHolderAt_one_iff_isLocallyInnerLipschitzAt`,
  `isLocallyInnerLipschitzAt_iff_exists_isOpen`, `IsLocallyInnerHolderAt.of_exponent_ge`,
  `lowerHemicontinuousAt_of_forall_isLocallyInnerHolderAt`,
  `lowerHemicontinuousAt_of_forall_isLocallyInnerLipschitzAt`.
- Lemma 3 (`chapters/appendix.tex:339-349`): `HasLocalErrorBoundOn`,
  `isLocallyInnerLipschitzAt_of_hasLocalErrorBoundOn`.
- Lemma 4 (`chapters/appendix.tex:353-378`):
  `continuousOn_compact_slice_uniform`, `uniformCont_compact_slice`.
- Lemma 8 (`chapters/appendix.tex:503-517`):
  `isContinuum_iInter_antitone`.
-/

public section

noncomputable section

namespace Papers.arxiv_2604_12045

open Filter Set Topology
open PaperLib
open scoped NNReal

/-! ### Outer and inner semicontinuity via Mathlib hemicontinuity -/

section Hemicontinuity

/-- Open-neighborhood characterization of `UpperHemicontinuousAt` (Definition A.2 at a point,
`appendix.tex:381-384`). -/
theorem upperHemicontinuousAt_iff_open
    {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {S : X → Set Y} {xBar : X} :
    UpperHemicontinuousAt S xBar ↔
      ∀ V : Set Y, IsOpen V → S xBar ⊆ V →
        ∃ U : Set X, IsOpen U ∧ xBar ∈ U ∧ ∀ x ∈ U, S x ⊆ V := by
  rw [upperHemicontinuousAt_iff_forall_isOpen]
  refine forall₃_congr fun V _ _ ↦ ?_
  rw [eventually_nhds_iff]
  exact ⟨fun ⟨U, hsub, hUo, hxU⟩ ↦ ⟨U, hUo, hxU, hsub⟩,
    fun ⟨U, hUo, hxU, hsub⟩ ↦ ⟨U, hsub, hUo, hxU⟩⟩

/-- Global open-neighborhood characterization of `UpperHemicontinuous` (Definition A.2,
`appendix.tex:381-384`). -/
theorem upperHemicontinuous_iff_open
    {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {S : X → Set Y} :
    UpperHemicontinuous S ↔
      ∀ xBar : X, ∀ V : Set Y, IsOpen V → S xBar ⊆ V →
        ∃ U : Set X, IsOpen U ∧ xBar ∈ U ∧ ∀ x ∈ U, S x ⊆ V := by
  simp only [upperHemicontinuous_iff, upperHemicontinuousAt_iff_open]

/-- Metric thickening characterization of `UpperHemicontinuousAt` at a point with compact value
`S xBar`. -/
theorem upperHemicontinuousAt_iff_thickening
    {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]
    {S : X → Set Y} {xBar : X} (hK : IsCompact (S xBar)) :
    UpperHemicontinuousAt S xBar ↔
      ∀ ε > 0, ∃ δ > 0, ∀ x ∈ Metric.ball xBar δ, S x ⊆ Metric.thickening ε (S xBar) := by
  rw [upperHemicontinuousAt_iff_open]
  constructor
  · intro h ε hε
    obtain ⟨U, hUo, hxU, hsub⟩ := h (Metric.thickening ε (S xBar)) Metric.isOpen_thickening
      (Metric.self_subset_thickening hε _)
    obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp hUo xBar hxU
    exact ⟨δ, hδ, fun x hx ↦ hsub x (hball hx)⟩
  · intro h V hVo hSV
    obtain ⟨ε, hε, hthick⟩ := hK.exists_thickening_subset_open hVo hSV
    obtain ⟨δ, hδ, hball⟩ := h ε hε
    exact ⟨Metric.ball xBar δ, Metric.isOpen_ball, Metric.mem_ball_self hδ,
      fun x hx ↦ (hball x hx).trans hthick⟩

/-- Connected-image preservation under `UpperHemicontinuous` (preconnected form). -/
theorem isPreconnected_imageOn_of_upperHemicontinuous
    {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {A : Set X} {S : X → Set Y}
    (hdom : IsPreconnected (SetValued.domOn A S))
    (hval : ∀ x ∈ SetValued.domOn A S, IsPreconnected (S x))
    (huhc : UpperHemicontinuous S) :
    IsPreconnected (SetValued.imageOn A S) :=
  SetValued.isPreconnected_imageOn hdom hval (huhc.upperHemicontinuousOn _)

/-- Connected-image preservation under `UpperHemicontinuous` (connected form). -/
theorem isConnected_imageOn_of_upperHemicontinuous
    {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {A : Set X} {S : X → Set Y}
    (hdom : IsConnected (SetValued.domOn A S))
    (hval : ∀ x ∈ SetValued.domOn A S, IsConnected (S x))
    (huhc : UpperHemicontinuous S) :
    IsConnected (SetValued.imageOn A S) :=
  SetValued.isConnected_imageOn hdom hval (huhc.upperHemicontinuousOn _)

/-- Open-neighborhood characterization of `LowerHemicontinuousAt` (Definition A.3,
`appendix.tex:417-420`). -/
theorem lowerHemicontinuousAt_iff_open
    {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {S : X → Set Y} {xBar : X} :
    LowerHemicontinuousAt S xBar ↔
      ∀ V : Set Y, IsOpen V → (S xBar ∩ V).Nonempty →
        ∃ U : Set X, IsOpen U ∧ xBar ∈ U ∧ ∀ x ∈ U, (S x ∩ V).Nonempty := by
  rw [lowerHemicontinuousAt_iff]
  refine forall₃_congr fun V _ _ ↦ ?_
  rw [eventually_nhds_iff]
  exact ⟨fun ⟨U, hne, hUo, hxU⟩ ↦ ⟨U, hUo, hxU, hne⟩,
    fun ⟨U, hUo, hxU, hne⟩ ↦ ⟨U, hne, hUo, hxU⟩⟩

/-- Open-ball characterization of `LowerHemicontinuousAt` (Lemma 6 first part,
`appendix.tex:428-431`). -/
theorem lowerHemicontinuousAt_iff_ball
    {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]
    {S : X → Set Y} {xBar : X} :
    LowerHemicontinuousAt S xBar ↔
      ∀ yBar ∈ S xBar, ∀ ε > 0, ∃ δ > 0,
        ∀ x ∈ Metric.ball xBar δ, (S x ∩ Metric.ball yBar ε).Nonempty := by
  rw [lowerHemicontinuousAt_iff_open]
  constructor
  · intro h yBar hyBar ε hε
    obtain ⟨U, hUo, hxU, hne⟩ :=
      h (Metric.ball yBar ε) Metric.isOpen_ball ⟨yBar, hyBar, Metric.mem_ball_self hε⟩
    obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp hUo xBar hxU
    exact ⟨δ, hδ, fun x hx ↦ hne x (hball hx)⟩
  · intro h V hVo ⟨yBar, hyS, hyV⟩
    obtain ⟨ε, hε, hballV⟩ := Metric.isOpen_iff.mp hVo yBar hyV
    obtain ⟨δ, hδ, hne⟩ := h yBar hyS ε hε
    exact ⟨Metric.ball xBar δ, Metric.isOpen_ball, Metric.mem_ball_self hδ,
      fun x hx ↦ (hne x hx).mono (Set.inter_subset_inter_right _ hballV)⟩

/-- Infimum-distance characterization of `LowerHemicontinuousAt` when `S x` is eventually
nonempty near `xBar`. -/
theorem lowerHemicontinuousAt_iff_infDist
    {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]
    {S : X → Set Y} {xBar : X} (hne : ∀ᶠ x in 𝓝 xBar, (S x).Nonempty) :
    LowerHemicontinuousAt S xBar ↔
      ∀ yBar ∈ S xBar, ∀ ε > 0, ∃ δ > 0,
        ∀ x ∈ Metric.ball xBar δ, (S x).Nonempty ∧ Metric.infDist yBar (S x) < ε := by
  rw [lowerHemicontinuousAt_iff_ball]
  constructor
  · intro h yBar hyBar ε hε
    obtain ⟨δ₁, hδ₁, hneBall⟩ := Metric.eventually_nhds_iff.mp hne
    obtain ⟨δ₂, hδ₂, hmeet⟩ := h yBar hyBar ε hε
    refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun x hx ↦ ?_⟩
    have hx₁ : dist x xBar < δ₁ := lt_of_lt_of_le (Metric.mem_ball.mp hx) (min_le_left _ _)
    have hx₂ : x ∈ Metric.ball xBar δ₂ :=
      Metric.mem_ball.mpr (lt_of_lt_of_le (Metric.mem_ball.mp hx) (min_le_right _ _))
    have hxne : (S x).Nonempty := hneBall hx₁
    obtain ⟨y, hyS, hyBall⟩ := hmeet x hx₂
    exact ⟨hxne, (Metric.infDist_lt_iff hxne).mpr
      ⟨y, hyS, by rw [dist_comm]; exact Metric.mem_ball.mp hyBall⟩⟩
  · intro h yBar hyBar ε hε
    obtain ⟨δ, hδ, hinf⟩ := h yBar hyBar ε hε
    refine ⟨δ, hδ, fun x hx ↦ ?_⟩
    obtain ⟨hxne, hlt⟩ := hinf x hx
    obtain ⟨y, hyS, hdist⟩ := (Metric.infDist_lt_iff hxne).mp hlt
    exact ⟨y, hyS, Metric.mem_ball.mpr (by rw [dist_comm]; exact hdist)⟩

end Hemicontinuity

/-! ### Local inner Hölder and local inner Lipschitz continuity -/

section InnerHolderAndLipschitz

variable {E₁ E₂ : Type*} [PseudoMetricSpace E₁] [PseudoMetricSpace E₂]

/-- A set-valued map `S : E₁ → Set E₂` is *locally inner `α`-Hölder continuous* at `xBar` for
`yBar` (Appendix B, `appendix.tex:605-612`) if `yBar ∈ S xBar` and there exist
`κ ≥ 0` and a neighborhood `N ∈ 𝓝 xBar` such that `S x` is nonempty and
`Metric.infDist yBar (S x) ≤ κ * dist x xBar ^ α` for all `x ∈ N`. -/
def IsLocallyInnerHolderAt (S : E₁ → Set E₂) (α : ℝ) (xBar : E₁) (yBar : E₂) : Prop :=
  yBar ∈ S xBar ∧ ∃ κ ≥ 0, ∃ N ∈ 𝓝 xBar,
    ∀ x ∈ N, (S x).Nonempty ∧ Metric.infDist yBar (S x) ≤ κ * dist x xBar ^ α

/-- Definitional equality for `IsLocallyInnerHolderAt`. -/
theorem isLocallyInnerHolderAt_def (S : E₁ → Set E₂) (α : ℝ) (xBar : E₁) (yBar : E₂) :
    IsLocallyInnerHolderAt S α xBar yBar =
      (yBar ∈ S xBar ∧ ∃ κ ≥ 0, ∃ N ∈ 𝓝 xBar,
        ∀ x ∈ N, (S x).Nonempty ∧ Metric.infDist yBar (S x) ≤ κ * dist x xBar ^ α) := by rfl

@[simp, grind =]
theorem isLocallyInnerHolderAt_iff {S : E₁ → Set E₂} {α : ℝ} {xBar : E₁} {yBar : E₂} :
    IsLocallyInnerHolderAt S α xBar yBar ↔
      yBar ∈ S xBar ∧ ∃ κ ≥ 0, ∃ N ∈ 𝓝 xBar,
        ∀ x ∈ N, (S x).Nonempty ∧ Metric.infDist yBar (S x) ≤ κ * dist x xBar ^ α := by
  exact Iff.rfl

/-- A set-valued map `S : E₁ → Set E₂` is *locally inner Lipschitz continuous* at `xBar` for `yBar`
(Definition 3.2, `games.tex:81-87`) if `yBar ∈ S xBar` and there exist `κ ≥ 0` and a
neighborhood `N ∈ 𝓝 xBar` such that `S x` is nonempty and
`Metric.infDist yBar (S x) ≤ κ * dist x xBar` for all `x ∈ N`. -/
def IsLocallyInnerLipschitzAt (S : E₁ → Set E₂) (xBar : E₁) (yBar : E₂) : Prop :=
  yBar ∈ S xBar ∧ ∃ κ ≥ 0, ∃ N ∈ 𝓝 xBar,
    ∀ x ∈ N, (S x).Nonempty ∧ Metric.infDist yBar (S x) ≤ κ * dist x xBar

/-- Definitional equality for `IsLocallyInnerLipschitzAt`. -/
theorem isLocallyInnerLipschitzAt_def (S : E₁ → Set E₂) (xBar : E₁) (yBar : E₂) :
    IsLocallyInnerLipschitzAt S xBar yBar =
      (yBar ∈ S xBar ∧ ∃ κ ≥ 0, ∃ N ∈ 𝓝 xBar,
        ∀ x ∈ N, (S x).Nonempty ∧ Metric.infDist yBar (S x) ≤ κ * dist x xBar) := by rfl

@[simp, grind =]
theorem isLocallyInnerLipschitzAt_iff {S : E₁ → Set E₂} {xBar : E₁} {yBar : E₂} :
    IsLocallyInnerLipschitzAt S xBar yBar ↔
      yBar ∈ S xBar ∧ ∃ κ ≥ 0, ∃ N ∈ 𝓝 xBar,
        ∀ x ∈ N, (S x).Nonempty ∧ Metric.infDist yBar (S x) ≤ κ * dist x xBar := by exact Iff.rfl

/-- Local inner `1`-Hölder continuity coincides with local inner Lipschitz continuity. -/
theorem isLocallyInnerHolderAt_one_iff_isLocallyInnerLipschitzAt
    {S : E₁ → Set E₂} {xBar : E₁} {yBar : E₂} :
    IsLocallyInnerHolderAt S 1 xBar yBar ↔ IsLocallyInnerLipschitzAt S xBar yBar := by
  simp only [isLocallyInnerHolderAt_iff, isLocallyInnerLipschitzAt_iff, Real.rpow_one]

/-- Open-neighborhood formulation of `IsLocallyInnerLipschitzAt` matching the wording of
Definition 3.2 (`games.tex:81-87`). -/
theorem isLocallyInnerLipschitzAt_iff_exists_isOpen
    {S : E₁ → Set E₂} {xBar : E₁} {yBar : E₂} :
    IsLocallyInnerLipschitzAt S xBar yBar ↔
      yBar ∈ S xBar ∧ ∃ κ ≥ 0, ∃ U : Set E₁, IsOpen U ∧ xBar ∈ U ∧
        ∀ x ∈ U, (S x).Nonempty ∧ Metric.infDist yBar (S x) ≤ κ * dist x xBar := by
  rw [isLocallyInnerLipschitzAt_iff]
  refine and_congr_right fun _ ↦ exists_congr fun _ ↦ and_congr_right fun _ ↦ ?_
  constructor
  · rintro ⟨N, hN, hbound⟩
    obtain ⟨U, hUN, hUo, hxU⟩ := mem_nhds_iff.mp hN
    exact ⟨U, hUo, hxU, fun x hx ↦ hbound x (hUN hx)⟩
  · rintro ⟨U, hUo, hxU, hbound⟩
    exact ⟨U, hUo.mem_nhds hxU, hbound⟩

/-- Decreasing the exponent (`0 ≤ β ≤ α`) preserves local inner Hölder continuity. -/
theorem IsLocallyInnerHolderAt.of_exponent_ge
    {S : E₁ → Set E₂} {α β : ℝ} {xBar : E₁} {yBar : E₂}
    (h : IsLocallyInnerHolderAt S α xBar yBar) (hβ : 0 ≤ β) (hβα : β ≤ α) :
    IsLocallyInnerHolderAt S β xBar yBar := by
  obtain ⟨hyBar, κ, hκ, N, hN, hbound⟩ := h
  refine ⟨hyBar, κ, hκ, N ∩ Metric.closedBall xBar 1,
    Filter.inter_mem hN (Metric.closedBall_mem_nhds xBar zero_lt_one), fun x ⟨hxN, hx1⟩ ↦ ?_⟩
  obtain ⟨hxne, hle⟩ := hbound x hxN
  refine ⟨hxne, hle.trans (mul_le_mul_of_nonneg_left ?_ hκ)⟩
  exact Real.rpow_le_rpow_of_exponent_ge' dist_nonneg (Metric.mem_closedBall.mp hx1) hβ hβα

/-- Pointwise local inner `α`-Hölder continuity (`0 < α`) across `S xBar` implies
`LowerHemicontinuousAt S xBar`. -/
theorem lowerHemicontinuousAt_of_forall_isLocallyInnerHolderAt
    {S : E₁ → Set E₂} {α : ℝ} (hα : 0 < α) {xBar : E₁}
    (hhold : ∀ yBar ∈ S xBar, IsLocallyInnerHolderAt S α xBar yBar) :
    LowerHemicontinuousAt S xBar := by
  rw [lowerHemicontinuousAt_iff_ball]
  intro yBar hyBar ε hε
  obtain ⟨_, κ, hκ, N, hN, hbound⟩ := hhold yBar hyBar
  obtain ⟨δ₁, hδ₁, hball₁⟩ := Metric.nhds_basis_ball.mem_iff.mp hN
  have hκ1 : 0 < κ + 1 := by linarith
  have hdiv : 0 < ε / (κ + 1) := div_pos hε hκ1
  let δ₂ : ℝ := (ε / (κ + 1)) ^ (1 / α)
  have hδ₂ : 0 < δ₂ := Real.rpow_pos_of_pos hdiv (1 / α)
  refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun x hx ↦ ?_⟩
  have hx₁ : x ∈ N := hball₁ (Metric.mem_ball.mpr
    (lt_of_lt_of_le (Metric.mem_ball.mp hx) (min_le_left _ _)))
  have hx₂ : dist x xBar < δ₂ := lt_of_lt_of_le (Metric.mem_ball.mp hx) (min_le_right _ _)
  obtain ⟨hxne, hinf⟩ := hbound x hx₁
  have hrpow : dist x xBar ^ α < ε / (κ + 1) := by
    have hlt := Real.rpow_lt_rpow dist_nonneg hx₂ hα
    dsimp only [δ₂] at hlt
    rwa [one_div, Real.rpow_inv_rpow hdiv.le hα.ne'] at hlt
  have hinf_lt : Metric.infDist yBar (S x) < ε := by
    calc
      Metric.infDist yBar (S x) ≤ κ * dist x xBar ^ α := hinf
      _ ≤ κ * (ε / (κ + 1)) := mul_le_mul_of_nonneg_left hrpow.le hκ
      _ < (κ + 1) * (ε / (κ + 1)) := mul_lt_mul_of_pos_right (lt_add_one κ) hdiv
      _ = ε := mul_div_cancel₀ ε hκ1.ne'
  obtain ⟨y, hyS, hdist⟩ := (Metric.infDist_lt_iff hxne).mp hinf_lt
  exact ⟨y, hyS, Metric.mem_ball.mpr (by rw [dist_comm]; exact hdist)⟩

/-- Pointwise local inner Lipschitz continuity across `S xBar` implies
`LowerHemicontinuousAt S xBar`. -/
theorem lowerHemicontinuousAt_of_forall_isLocallyInnerLipschitzAt
    {S : E₁ → Set E₂} {xBar : E₁}
    (hlip : ∀ yBar ∈ S xBar, IsLocallyInnerLipschitzAt S xBar yBar) :
    LowerHemicontinuousAt S xBar :=
  lowerHemicontinuousAt_of_forall_isLocallyInnerHolderAt zero_lt_one fun yBar hyBar ↦
    isLocallyInnerHolderAt_one_iff_isLocallyInnerLipschitzAt.mpr (hlip yBar hyBar)

end InnerHolderAndLipschitz

/-! ### Local error bounds and the error-bound-to-LILC implication -/

section ErrorBounds

/-- A residual map `g : E₁ → E₂ → F` satisfies a *local error bound* for `S : E₁ → Set E₂` at
`(xBar, yBar)` if there exist `ν > 0` and a neighborhood `N ∈ 𝓝 xBar` such that `S x` is nonempty
and `Metric.infDist yBar (S x) ≤ ν * ‖g x yBar‖` for all `x ∈ N`. -/
def HasLocalErrorBoundOn {E₁ E₂ F : Type*} [TopologicalSpace E₁] [PseudoMetricSpace E₂]
    [SeminormedAddCommGroup F] (S : E₁ → Set E₂) (g : E₁ → E₂ → F)
    (xBar : E₁) (yBar : E₂) : Prop :=
  ∃ ν > 0, ∃ N ∈ 𝓝 xBar, ∀ x ∈ N, (S x).Nonempty ∧ Metric.infDist yBar (S x) ≤ ν * ‖g x yBar‖

/-- Definitional equality for `HasLocalErrorBoundOn`. -/
theorem hasLocalErrorBoundOn_def {E₁ E₂ F : Type*} [TopologicalSpace E₁] [PseudoMetricSpace E₂]
    [SeminormedAddCommGroup F] (S : E₁ → Set E₂) (g : E₁ → E₂ → F)
    (xBar : E₁) (yBar : E₂) :
    HasLocalErrorBoundOn S g xBar yBar =
      (∃ ν > 0, ∃ N ∈ 𝓝 xBar,
        ∀ x ∈ N, (S x).Nonempty ∧ Metric.infDist yBar (S x) ≤ ν * ‖g x yBar‖) := by rfl

@[simp, grind =]
theorem hasLocalErrorBoundOn_iff {E₁ E₂ F : Type*} [TopologicalSpace E₁] [PseudoMetricSpace E₂]
    [SeminormedAddCommGroup F] {S : E₁ → Set E₂} {g : E₁ → E₂ → F}
    {xBar : E₁} {yBar : E₂} :
    HasLocalErrorBoundOn S g xBar yBar ↔
      ∃ ν > 0, ∃ N ∈ 𝓝 xBar,
        ∀ x ∈ N, (S x).Nonempty ∧ Metric.infDist yBar (S x) ≤ ν * ‖g x yBar‖ := by exact Iff.rfl

/-- Core error-bound-to-LILC implication (Lemma 3, `appendix.tex:339-349`): a local
error bound together with a locally Lipschitz residual vanishing at `(xBar, yBar)` yields local
inner Lipschitz continuity of `S` at `(xBar, yBar)`. -/
theorem isLocallyInnerLipschitzAt_of_hasLocalErrorBoundOn
    {E₁ E₂ F : Type*} [PseudoMetricSpace E₁] [PseudoMetricSpace E₂] [SeminormedAddCommGroup F]
    {S : E₁ → Set E₂} {g : E₁ → E₂ → F} {xBar : E₁} {yBar : E₂}
    (hyBar : yBar ∈ S xBar) (heb : HasLocalErrorBoundOn S g xBar yBar) (hg0 : g xBar yBar = 0)
    (hlip : ∃ L : ℝ≥0, ∃ M ∈ 𝓝 xBar, LipschitzOnWith L (fun x ↦ g x yBar) M) :
    IsLocallyInnerLipschitzAt S xBar yBar := by
  obtain ⟨ν, hν, N, hN, hbound⟩ := heb
  obtain ⟨L, M, hM, hLM⟩ := hlip
  refine ⟨hyBar, ν * (L : ℝ), mul_nonneg hν.le (NNReal.coe_nonneg L),
    N ∩ M, Filter.inter_mem hN hM, fun x ⟨hxN, hxM⟩ ↦ ?_⟩
  obtain ⟨hxne, hinf⟩ := hbound x hxN
  have hdist : ‖g x yBar‖ ≤ (L : ℝ) * dist x xBar := by
    have hle := hLM.dist_le_mul x hxM xBar (mem_of_mem_nhds hM)
    rwa [hg0, dist_zero_right] at hle
  exact ⟨hxne, hinf.trans ((mul_le_mul_of_nonneg_left hdist hν.le).trans_eq (mul_assoc _ _ _).symm)⟩

end ErrorBounds

/-! ### Uniform continuity on compact slices and antitone continuum intersections -/

section CompactSliceAndContinuum

/-- Parametric uniform continuity on compact slices (Lemma 4, neighborhood form):
if `f : X → Y → ℝ` is jointly continuous and `K ⊆ Y` is compact, then for every `xBar : X` and
`ε > 0`, there exists a neighborhood `U ∈ 𝓝 xBar` such that `|f x y - f xBar y| < ε` for all
`y ∈ K` and `x ∈ U`. -/
theorem continuousOn_compact_slice_uniform
    {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {f : X → Y → ℝ} (hf : Continuous (Function.uncurry f))
    {K : Set Y} (hK : IsCompact K) (xBar : X) {ε : ℝ} (hε : 0 < ε) :
    ∃ U ∈ 𝓝 xBar, ∀ y ∈ K, ∀ x ∈ U, |f x y - f xBar y| < ε := by
  let g : X × Y → ℝ := fun p ↦ |Function.uncurry f p - Function.uncurry f (xBar, p.2)|
  have hg : Continuous g :=
    (hf.sub (hf.comp (continuous_const.prodMk continuous_snd))).abs
  let n : Set (X × Y) := g ⁻¹' Set.Iio ε
  have hn_open : IsOpen n := isOpen_Iio.preimage hg
  have hsub : ({xBar} : Set X) ×ˢ K ⊆ n := by
    rintro ⟨x, y⟩ ⟨rfl, _⟩
    simp [n, g, hε]
  obtain ⟨U, V, hUo, _, hxU, hKV, hUV⟩ :=
    generalized_tube_lemma isCompact_singleton hK hn_open hsub
  refine ⟨U, hUo.mem_nhds (hxU rfl), fun y hy x hx ↦ ?_⟩
  exact hUV (Set.mk_mem_prod hx (hKV hy))

/-- Parametric uniform continuity on compact slices (Lemma 4,
`appendix.tex:353-378`): metric ball form. -/
theorem uniformCont_compact_slice
    {X Y : Type*} [PseudoMetricSpace X] [TopologicalSpace Y]
    {f : X → Y → ℝ} (hf : Continuous (Function.uncurry f))
    {K : Set Y} (hK : IsCompact K) (xBar : X) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ y ∈ K, ∀ x ∈ Metric.ball xBar δ, |f x y - f xBar y| < ε := by
  obtain ⟨U, hU, hunif⟩ := continuousOn_compact_slice_uniform hf hK xBar hε
  obtain ⟨δ, hδ, hball⟩ := Metric.nhds_basis_ball.mem_iff.mp hU
  exact ⟨δ, hδ, fun y hy x hx ↦ hunif y hy x (hball hx)⟩

/-- Connected finite intersection property (Lemma 8,
`appendix.tex:503-517`): in a Hausdorff space, the intersection of an antitone sequence
`K (k + 1) ⊆ K k` of continua is nonempty, compact, and connected. -/
theorem isContinuum_iInter_antitone
    {X : Type*} [TopologicalSpace X] [T2Space X]
    {K : ℕ → Set X} (hK : ∀ k, TopologicalSpace.IsContinuum (K k))
    (hanti : ∀ k, K (k + 1) ⊆ K k) :
    TopologicalSpace.IsContinuum (⋂ k : ℕ, K k) := by
  have hmono : Antitone K := antitone_nat_of_succ_le hanti
  exact TopologicalSpace.isContinuum_iInter_of_directed hK
    fun i j ↦ ⟨max i j, hmono (le_max_left i j), hmono (le_max_right i j)⟩

end CompactSliceAndContinuum

end Papers.arxiv_2604_12045
