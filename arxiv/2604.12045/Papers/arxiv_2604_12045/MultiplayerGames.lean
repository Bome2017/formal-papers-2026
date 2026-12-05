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

public import PaperLib.Analysis.CalculusOfVariations.TopologicalMountainPass
public import PaperLib.Topology.Connected.Continuum
public import PaperLib.Topology.Semicontinuity.SetValued.Basic
public import Mathlib.Topology.Semicontinuity.Hemicontinuity
public import Papers.arxiv_2604_12045.BestResponse
public import Papers.arxiv_2604_12045.PotentialGames
public import Papers.arxiv_2604_12045.Sublevel

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.MetricSpace.Thickening

/-!
# Connected Solution Sets in $n$-Player Incave Games and Rationalizability

Formalization of Section 3.3 and the game-theoretic rationalizability results of Vinzenz Thoma,
Zebang Shen, and Niao He, *On the Connectedness of Sublevel Sets in Invex Optimization*
(`arXiv:2604.12045v1`), building on `Papers.arxiv_2604_12045.Sublevel`,
`Papers.arxiv_2604_12045.BestResponse`, and `Papers.arxiv_2604_12045.PotentialGames` under
standard Lean axioms.

## Main declarations

- `IsIncaveGame`, `isConnected_brOp`, `nonempty_brOp`, `isCompact_brOp`: $n$-player incave games
  with joint continuity and slicewise $C^1$ incavity and asymptotic decrease, yielding nonempty
  compact connected best-response sets.
- `figNashLiteralU`, `nashSet_figNashLiteralU_eq_singleton`, `figNashFixedU`,
  `isIncaveGame_figNashFixedU`, `nashSet_figNashFixedU_eq`,
  `not_isConnected_nashSet_figNashFixedU`: disconnected Nash equilibria in two-player concave
  games.
- `upperHemicontinuous_brOp`, `isPreconnected_graphOn_brOp`, `isConnected_graphOn_brOp`,
  `isPreconnected_jointBestResponseMap`, `isConnected_jointBestResponseMap`,
  `isPreconnected_ratK`, `isConnected_ratK`: upper hemicontinuity of best-response maps
  (`UpperHemicontinuous`), connected best-response graphs, and connectedness of $(S, k)$-
  rationalizable sets.
- `IsStrategicallyCompactFor`, `quadCoordU`, `empty_isStrategicallyCompactFor_quadCoordU`,
  `fourPoint_isStrategicallyCompactFor_quadCoordU`, `isCompact_jointBestResponseMap`,
  `isCompact_ratK`, `isContinuum_rationalizableSet_of_isConnected`,
  `unitSquare_isContinuum_rationalizableSet_quadCoordU`,
  `figNashFixedU_nonvacuity_rationalizable`: strategic compactness counterexamples, compactness
  preservation, and continuum $K$-rationalizable sets.
- `discontinuousIncaveSliceU`, `discontinuousIncaveSlice_counterexample`: counterexample showing
  that literal `\label{def:incavegames}` without joint continuity fails upper hemicontinuity,
  best-response graph connectedness, and
  both $1$- and $\infty$-rationalizable connectedness.

## Source correspondence (`arXiv:2604.12045v1`)

- `chapters/games.tex:189-248`, `chapters/appendix.tex:84-96, 381-415, 465-518` (with
  `uniformCont_compact_slice`, `upperHemicontinuousAt_iff_thickening`,
  `isPreconnected_imageOn_of_upperHemicontinuous`, `isConnected_imageOn_of_upperHemicontinuous`, and
  `isContinuum_iInter_antitone` imported from `Papers.arxiv_2604_12045.BestResponse`):
  - `\label{def:incavegames}`: `IsIncaveGame`, `discontinuousIncaveSliceU`,
    `discontinuousIncaveSlice_counterexample`.
  - `\label{fig:nash_disconnect_utilities}`: `figNashLiteralU`,
    `nashSet_figNashLiteralU_eq_singleton`, `figNashFixedU`, `isIncaveGame_figNashFixedU`,
    `nashSet_figNashFixedU_eq`, `not_isConnected_nashSet_figNashFixedU`.
  - `\label{lem:osc}`: `upperHemicontinuous_brOp`.
  - `\label{lem:connectedBRgraph}`: `isPreconnected_graphOn_brOp`, `isConnected_graphOn_brOp`.
  - `\label{prop:connected_k_rationalizable}`: `isPreconnected_ratK`, `isConnected_ratK`.
  - `\label{def:strategic_compactness}` & `\label{prop:connected_rationalizable}`:
    `IsStrategicallyCompactFor`, `empty_isStrategicallyCompactFor_quadCoordU`,
    `fourPoint_isStrategicallyCompactFor_quadCoordU`,
    `isContinuum_rationalizableSet_of_isConnected`,
    `unitSquare_isContinuum_rationalizableSet_quadCoordU`,
    `figNashFixedU_nonvacuity_rationalizable`.

## Formalization Notes

1. `\label{def:incavegames}` (`chapters/games.tex:203-206`) omits joint continuity of `u i`:
   `discontinuousIncaveSliceU` satisfies slicewise $C^1$ incavity and asymptotic decrease for all
   opponent profiles, yet disproves `\label{lem:osc}`, and `\label{prop:connected_rationalizable}`
   (`discontinuousIncaveSlice_counterexample`).
2. `\label{fig:nash_disconnect_utilities}` (`chapters/games.tex:212`) omits the factor $a_2$ in
   the linear term of $u_2$, leaving `(0, 0)` as the unique Nash equilibrium
   (`nashSet_figNashLiteralU_eq_singleton`); `figNashFixedU` restores $a_2$ and yields the three
   disconnected equilibria.
3. `\label{lem:osc}` (`chapters/appendix.tex:414`) cites superlevel connectedness of
   $u_i(\cdot, \bar{a}_{-i})$ where the perturbed slice $u_i(\cdot, a_{-i})$ is required
   (`upperHemicontinuous_brOp`).
4. `\label{def:strategic_compactness}` and `\label{prop:connected_rationalizable}`
   (`chapters/games.tex:240-248`) omit nonemptiness and connectedness of the seed set $K$, as
   witnessed by $K = \emptyset$ and $K = \{-1, 1\}^2$ on `quadCoordU`;
   `isContinuum_rationalizableSet_of_isConnected` establishes the conclusion under `IsConnected K`.
-/

public section

noncomputable section

namespace Papers.arxiv_2604_12045

open Filter Set Topology
open PaperLib

/-! ### One-dimensional quadratic, box, and coordinate-separation helpers -/

section Helpers

private def coord0 (x : EuclideanSpace ℝ (Fin 1)) : ℝ := x 0

private lemma continuous_coord0 : Continuous coord0 :=
  (EuclideanSpace.proj 0 : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ).continuous

private lemma eq_pt2 (a : JointAction (fun _ : Fin 2 ↦ 1)) : a = pt2 (a 0 0) (a 1 0) := by
  ext i j; fin_cases i <;> fin_cases j <;> simp

private def q1 (α β γ : ℝ) (x : EuclideanSpace ℝ (Fin 1)) : ℝ :=
  -α * x 0 ^ 2 + β * x 0 + γ

private lemma q1_contDiff (α β γ : ℝ) : ContDiff ℝ 1 (q1 α β γ) := by
  let p0 : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ := EuclideanSpace.proj 0
  exact (((contDiff_const.mul (p0.contDiff.pow 2)).add (contDiff_const.mul p0.contDiff)).add
    contDiff_const)

private lemma q1_fderiv (α β γ : ℝ) (x w : EuclideanSpace ℝ (Fin 1)) :
    fderiv ℝ (q1 α β γ) x w = (-2 * α * x 0 + β) * w 0 := by
  let p0 : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ := EuclideanSpace.proj 0
  have hd : HasDerivAt (fun t : ℝ ↦ -α * t ^ 2 + β * t + γ) (-2 * α * p0 x + β) (p0 x) := by
    have h1 : HasDerivAt (fun t : ℝ ↦ -α * t ^ 2) (-α * (2 * p0 x)) (p0 x) := by
      simpa using (hasDerivAt_pow 2 (p0 x)).const_mul (-α)
    exact ((h1.add ((hasDerivAt_id' (p0 x)).const_mul β)).add_const γ).congr_deriv (by ring)
  have hf : HasFDerivAt (q1 α β γ) ((-2 * α * p0 x + β) • p0) x :=
    hd.comp_hasFDerivAt x p0.hasFDerivAt
  rw [hf.fderiv]; simp [p0]

private lemma q1_isDiffIncave {α : ℝ} (hα : 0 < α) (β γ : ℝ) :
    VariationalAnalysis.IsDiffIncave (q1 α β γ) := by
  rw [VariationalAnalysis.isDiffIncave_iff_exists_bifun]
  refine ⟨(q1_contDiff α β γ).differentiable one_ne_zero, fun x y ↦ y - x, fun x y ↦ ?_⟩
  rw [q1_fderiv]; simp only [q1, PiLp.sub_apply]; nlinarith [sq_nonneg (x 0 - y 0)]

private lemma q1_decreasingAtInfinity {α : ℝ} (hα : 0 < α) (β γ : ℝ) :
    VariationalAnalysis.DecreasingAtInfinity (q1 α β γ) := by
  rw [VariationalAnalysis.decreasingAtInfinity_iff]
  intro x₀
  let c : ℝ := β / (2 * α)
  let r : ℝ := |x₀ 0 - c| + |c| + 1
  refine ⟨Metric.closedBall 0 r, isCompact_closedBall 0 r, fun z hz ↦ ?_⟩
  simp only [Metric.mem_closedBall, dist_zero_right, not_le, EuclideanSpace.norm_eq,
    Fin.sum_univ_one, Real.sqrt_sq_eq_abs, Real.norm_eq_abs, abs_abs] at hz
  have htri : |z 0| ≤ |z 0 - c| + |c| := by simpa using abs_add_le (z 0 - c) c
  have hsq : (x₀ 0 - c) ^ 2 < (z 0 - c) ^ 2 := sq_lt_sq.mpr (by linarith)
  have h2ac : 2 * α * c = β := mul_div_cancel₀ β (by linarith)
  have hval : ∀ w : EuclideanSpace ℝ (Fin 1),
      q1 α β γ w = -α * (w 0 - c) ^ 2 + (α * c ^ 2 + γ) := fun w ↦ by
    dsimp only [q1]; rw [← h2ac]; ring
  rw [hval z, hval x₀]; nlinarith

private lemma q1_isMaxOn_iff {α : ℝ} (hα : 0 < α) (β γ : ℝ) (x : EuclideanSpace ℝ (Fin 1)) :
    IsMaxOn (q1 α β γ) Set.univ x ↔ x 0 = β / (2 * α) := by
  have h2a : 2 * α * (β / (2 * α)) = β := mul_div_cancel₀ β (by linarith)
  have hcomp : ∀ t : ℝ, -α * t ^ 2 + β * t + γ =
      -α * (t - β / (2 * α)) ^ 2 + (α * (β / (2 * α)) ^ 2 + γ) := fun t ↦ by
    have hbt : β * t = (2 * α * (β / (2 * α))) * t := by rw [h2a]
    rw [hbt]; ring
  constructor
  · intro hmax
    have hle : q1 α β γ (WithLp.toLp 2 ![β / (2 * α)]) ≤ q1 α β γ x := hmax (Set.mem_univ _)
    simp only [q1, Matrix.cons_val_zero, hcomp, sub_self, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, zero_pow, mul_zero, zero_add] at hle
    have hsq : α * (x 0 - β / (2 * α)) ^ 2 ≤ 0 := by linarith
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp
      (le_antisymm (nonpos_of_mul_nonpos_right hsq hα) (sq_nonneg _)))
  · intro hx y _
    simp only [q1, hx, Set.mem_ofPred_eq]
    rw [hcomp (y 0), hcomp (β / (2 * α))]
    simp only [sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero,
      zero_add]
    have hneg : -α * (y 0 - β / (2 * α)) ^ 2 ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (by linarith) (sq_nonneg _)
    linarith

private def rect2 (a₀ b₀ a₁ b₁ : ℝ) : Set (JointAction (fun _ : Fin 2 ↦ 1)) :=
  {a | a 0 0 ∈ Set.Icc a₀ b₀ ∧ a 1 0 ∈ Set.Icc a₁ b₁}

private lemma isCompact_rect2 (a₀ b₀ a₁ b₁ : ℝ) : IsCompact (rect2 a₀ b₀ a₁ b₁) := by
  have hc0 : Continuous (fun a : JointAction (fun _ : Fin 2 ↦ 1) ↦ a 0 0) :=
    continuous_coord0.comp (continuous_apply 0)
  have hc1 : Continuous (fun a : JointAction (fun _ : Fin 2 ↦ 1) ↦ a 1 0) :=
    continuous_coord0.comp (continuous_apply 1)
  let r : ℝ := max (max |a₀| |b₀|) (max |a₁| |b₁|)
  have hr_nn : 0 ≤ r := le_trans (abs_nonneg a₀) (le_trans (le_max_left _ _) (le_max_left _ _))
  have hball : rect2 a₀ b₀ a₁ b₁ ⊆ Metric.closedBall 0 r := fun a ha ↦ by
    rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg hr_nn]
    intro i; fin_cases i <;>
      simp only [EuclideanSpace.norm_eq, Fin.sum_univ_one, Real.sqrt_sq_eq_abs,
        Real.norm_eq_abs, abs_abs, abs_le]
    · have ha0 : -|a₀| ≤ a 0 0 := (neg_abs_le a₀).trans ha.1.1
      have hb0 : a 0 0 ≤ |b₀| := ha.1.2.trans (le_abs_self b₀)
      exact ⟨(neg_le_neg ((le_max_left _ _).trans (le_max_left _ _))).trans ha0,
        hb0.trans ((le_max_right _ _).trans (le_max_left _ _))⟩
    · have ha1 : -|a₁| ≤ a 1 0 := (neg_abs_le a₁).trans ha.2.1
      have hb1 : a 1 0 ≤ |b₁| := ha.2.2.trans (le_abs_self b₁)
      exact ⟨(neg_le_neg ((le_max_left _ _).trans (le_max_right _ _))).trans ha1,
        hb1.trans ((le_max_right _ _).trans (le_max_right _ _))⟩
  exact (isCompact_closedBall 0 r).of_isClosed_subset
    ((isClosed_Icc.preimage hc0).inter (isClosed_Icc.preimage hc1)) hball

private lemma isConnected_rect2 {a₀ b₀ a₁ b₁ : ℝ} (h0 : a₀ ≤ b₀) (h1 : a₁ ≤ b₁) :
    IsConnected (rect2 a₀ b₀ a₁ b₁) :=
  Convex.isConnected (fun a ha b hb u v hu hv huv ↦
    ⟨convex_Icc a₀ b₀ ha.1 hb.1 hu hv huv, convex_Icc a₁ b₁ ha.2 hb.2 hu hv huv⟩)
    ⟨pt2 a₀ a₁, by simp [rect2, h0, h1]⟩

private lemma not_isConnected_sep0 {S : Set (JointAction (fun _ : Fin 2 ↦ 1))} (c : ℝ)
    (hcov : ∀ a ∈ S, a 0 0 < c ∨ c < a 0 0)
    {p₀ p₁ : JointAction (fun _ : Fin 2 ↦ 1)}
    (hp₀ : p₀ ∈ S) (hp₀_lt : p₀ 0 0 < c) (hp₁ : p₁ ∈ S) (hp₁_gt : c < p₁ 0 0) :
    ¬ IsConnected S := by
  intro hconn
  let U : Set (JointAction (fun _ : Fin 2 ↦ 1)) := {a | a 0 0 < c}
  let V : Set (JointAction (fun _ : Fin 2 ↦ 1)) := {a | c < a 0 0}
  have hcont : Continuous (fun a : JointAction (fun _ : Fin 2 ↦ 1) ↦ a 0 0) :=
    continuous_coord0.comp (continuous_apply 0)
  obtain ⟨w, _, hwU, hwV⟩ := hconn.isPreconnected U V (isOpen_lt hcont continuous_const)
    (isOpen_lt continuous_const hcont) (fun a ha ↦ hcov a ha)
    ⟨p₀, hp₀, hp₀_lt⟩ ⟨p₁, hp₁, hp₁_gt⟩
  linarith [show w 0 0 < c from hwU, show c < w 0 0 from hwV]

end Helpers

/-! ### $n$-player incave games and `fig:nash_disconnect_utilities` -/

section IncaveGames

/-- An $n$-player game `u` is *incave* if each `u i` is jointly
continuous and for every player `i` and opponent profile `aMinus`, the slice
`x ↦ u i (insertAction i x aMinus)` is $C^1$, differentiably incave, and decreasing at
infinity. -/
def IsIncaveGame {n : ℕ} {d : Fin n → ℕ} (u : Fin n → JointAction d → ℝ) : Prop :=
  (∀ i, Continuous (u i)) ∧
  ∀ (i : Fin n) (aMinus : OpponentProfile d i),
    ContDiff ℝ 1 (fun x ↦ u i (insertAction i x aMinus)) ∧
    VariationalAnalysis.IsDiffIncave (fun x ↦ u i (insertAction i x aMinus)) ∧
    VariationalAnalysis.DecreasingAtInfinity (fun x ↦ u i (insertAction i x aMinus))

/-- Definitional equality for `IsIncaveGame`. -/
theorem isIncaveGame_def {n : ℕ} {d : Fin n → ℕ} (u : Fin n → JointAction d → ℝ) :
    IsIncaveGame u =
      ((∀ i, Continuous (u i)) ∧
      ∀ (i : Fin n) (aMinus : OpponentProfile d i),
        ContDiff ℝ 1 (fun x ↦ u i (insertAction i x aMinus)) ∧
        VariationalAnalysis.IsDiffIncave (fun x ↦ u i (insertAction i x aMinus)) ∧
        VariationalAnalysis.DecreasingAtInfinity (fun x ↦ u i (insertAction i x aMinus))) := by
  rfl

@[simp, grind =]
theorem isIncaveGame_iff {n : ℕ} {d : Fin n → ℕ} {u : Fin n → JointAction d → ℝ} :
    IsIncaveGame u ↔
      (∀ i, Continuous (u i)) ∧
      ∀ (i : Fin n) (aMinus : OpponentProfile d i),
        ContDiff ℝ 1 (fun x ↦ u i (insertAction i x aMinus)) ∧
        VariationalAnalysis.IsDiffIncave (fun x ↦ u i (insertAction i x aMinus)) ∧
        VariationalAnalysis.DecreasingAtInfinity (fun x ↦ u i (insertAction i x aMinus)) := by
  exact Iff.rfl

private lemma isIncaveGame_twoPlayer1D
    {u : Fin 2 → JointAction (fun _ : Fin 2 ↦ 1) → ℝ}
    (α₀ α₁ : ℝ) (hα₀ : 0 < α₀) (hα₁ : 0 < α₁)
    (β₀ γ₀ β₁ γ₁ : ℝ → ℝ)
    (hβ₀ : Continuous β₀) (hγ₀ : Continuous γ₀)
    (hβ₁ : Continuous β₁) (hγ₁ : Continuous γ₁)
    (hu₀ : ∀ a, u 0 a = q1 α₀ (β₀ (a 1 0)) (γ₀ (a 1 0)) (a 0))
    (hu₁ : ∀ a, u 1 a = q1 α₁ (β₁ (a 0 0)) (γ₁ (a 0 0)) (a 1)) :
    IsIncaveGame u := by
  have hc0 : Continuous (fun a : JointAction (fun _ : Fin 2 ↦ 1) ↦ a 0 0) :=
    continuous_coord0.comp (continuous_apply 0)
  have hc1 : Continuous (fun a : JointAction (fun _ : Fin 2 ↦ 1) ↦ a 1 0) :=
    continuous_coord0.comp (continuous_apply 1)
  refine ⟨fun i ↦ ?_, fun i aMinus ↦ ?_⟩
  · fin_cases i
    · change Continuous (u 0)
      rw [show u 0 = fun a ↦ -α₀ * (a 0 0) ^ 2 + β₀ (a 1 0) * a 0 0 + γ₀ (a 1 0) from funext hu₀]
      exact ((continuous_const.mul (hc0.pow 2)).add ((hβ₀.comp hc1).mul hc0)).add (hγ₀.comp hc1)
    · change Continuous (u 1)
      rw [show u 1 = fun a ↦ -α₁ * (a 1 0) ^ 2 + β₁ (a 0 0) * a 1 0 + γ₁ (a 0 0) from funext hu₁]
      exact ((continuous_const.mul (hc1.pow 2)).add ((hβ₁.comp hc0).mul hc1)).add (hγ₁.comp hc0)
  · fin_cases i
    · have h0 : (fun x ↦ u 0 (insertAction 0 x aMinus)) =
          q1 α₀ (β₀ (aMinus ⟨1, by decide⟩ 0)) (γ₀ (aMinus ⟨1, by decide⟩ 0)) := by
        ext x; simp [hu₀, q1]
      change ContDiff ℝ 1 (fun x ↦ u 0 (insertAction 0 x aMinus)) ∧
        VariationalAnalysis.IsDiffIncave (fun x ↦ u 0 (insertAction 0 x aMinus)) ∧
        VariationalAnalysis.DecreasingAtInfinity (fun x ↦ u 0 (insertAction 0 x aMinus))
      rw [h0]; exact ⟨q1_contDiff _ _ _, q1_isDiffIncave hα₀ _ _, q1_decreasingAtInfinity hα₀ _ _⟩
    · have h1 : (fun x ↦ u 1 (insertAction 1 x aMinus)) =
          q1 α₁ (β₁ (aMinus ⟨0, by decide⟩ 0)) (γ₁ (aMinus ⟨0, by decide⟩ 0)) := by
        ext x; simp [hu₁, q1]
      change ContDiff ℝ 1 (fun x ↦ u 1 (insertAction 1 x aMinus)) ∧
        VariationalAnalysis.IsDiffIncave (fun x ↦ u 1 (insertAction 1 x aMinus)) ∧
        VariationalAnalysis.DecreasingAtInfinity (fun x ↦ u 1 (insertAction 1 x aMinus))
      rw [h1]; exact ⟨q1_contDiff _ _ _, q1_isDiffIncave hα₁ _ _, q1_decreasingAtInfinity hα₁ _ _⟩

/-- In an incave game, every best-response set `brOp u i aMinus` is nonempty and connected. -/
theorem isConnected_brOp {n : ℕ} {d : Fin n → ℕ} {u : Fin n → JointAction d → ℝ}
    (hu : IsIncaveGame u) (i : Fin n) (aMinus : OpponentProfile d i) :
    IsConnected (brOp u i aMinus) := by
  obtain ⟨hcd, hinc, hdec⟩ := hu.2 i aMinus
  rw [brOp_def]
  exact isConnected_globalMaxima_of_isDiffIncave hcd hinc hdec

/-- In an incave game, every best-response set `brOp u i aMinus` is nonempty. -/
theorem nonempty_brOp {n : ℕ} {d : Fin n → ℕ} {u : Fin n → JointAction d → ℝ}
    (hu : IsIncaveGame u) (i : Fin n) (aMinus : OpponentProfile d i) :
    (brOp u i aMinus).Nonempty :=
  (isConnected_brOp hu i aMinus).nonempty

/-- In an incave game, every best-response set `brOp u i aMinus` is compact. -/
theorem isCompact_brOp {n : ℕ} {d : Fin n → ℕ} {u : Fin n → JointAction d → ℝ}
    (hu : IsIncaveGame u) (i : Fin n) (aMinus : OpponentProfile d i) :
    IsCompact (brOp u i aMinus) := by
  obtain ⟨hcd, -, hdec⟩ := hu.2 i aMinus
  obtain ⟨x₀, hx₀⟩ := nonempty_brOp hu i aMinus
  rw [mem_brOp_iff] at hx₀
  obtain ⟨K, hK, hlt⟩ := VariationalAnalysis.decreasingAtInfinity_iff.mp hdec x₀
  have hsub : brOp u i aMinus ⊆ K := fun z hz ↦ by
    by_contra hzK; linarith [mem_brOp_iff.mp hz x₀, hlt z hzK]
  have hclosed : IsClosed (brOp u i aMinus) := by
    have heq : brOp u i aMinus =
        {z : EuclideanSpace ℝ (Fin (d i)) |
          u i (insertAction i x₀ aMinus) ≤ u i (insertAction i z aMinus)} := by
      ext z; rw [mem_brOp_iff]; exact ⟨fun h ↦ h x₀, fun h w ↦ (hx₀ w).trans h⟩
    rw [heq]; exact isClosed_le continuous_const hcd.continuous
  exact hK.of_isClosed_subset hclosed hsub

/-- Literal utility functions from the caption of `fig:nash_disconnect_utilities`:
$u_1(a_1, a_2) = -\frac{1}{2} a_1^2 + a_1 a_2$ and
$u_2(a_1, a_2) = -\frac{1}{2} a_2^2 + (a_1^3 - 2 a_1)$. -/
def figNashLiteralU (i : Fin 2) (a : JointAction (fun _ : Fin 2 ↦ 1)) : ℝ :=
  if i = 0 then -(1 / 2 : ℝ) * (a 0 0) ^ 2 + a 0 0 * a 1 0
  else -(1 / 2 : ℝ) * (a 1 0) ^ 2 + ((a 0 0) ^ 3 - 2 * a 0 0)

/-- Definitional equality for `figNashLiteralU`. -/
theorem figNashLiteralU_def (i : Fin 2) (a : JointAction (fun _ : Fin 2 ↦ 1)) :
    figNashLiteralU i a =
      if i = 0 then -(1 / 2 : ℝ) * (a 0 0) ^ 2 + a 0 0 * a 1 0
      else -(1 / 2 : ℝ) * (a 1 0) ^ 2 + ((a 0 0) ^ 3 - 2 * a 0 0) := by rfl

@[simp, grind =]
theorem figNashLiteralU_zero (a : JointAction (fun _ : Fin 2 ↦ 1)) :
    figNashLiteralU 0 a = -(1 / 2 : ℝ) * (a 0 0) ^ 2 + a 0 0 * a 1 0 := by rfl

@[simp, grind =]
theorem figNashLiteralU_one (a : JointAction (fun _ : Fin 2 ↦ 1)) :
    figNashLiteralU 1 a = -(1 / 2 : ℝ) * (a 1 0) ^ 2 + ((a 0 0) ^ 3 - 2 * a 0 0) := by rfl

/-- `figNashLiteralU` is an incave (in fact concave) two-player game, yet its literal caption
formula has `(0, 0)` as its unique Nash equilibrium. -/
theorem isIncaveGame_figNashLiteralU : IsIncaveGame figNashLiteralU :=
  isIncaveGame_twoPlayer1D (1 / 2) (1 / 2) (by norm_num) (by norm_num)
    id (fun _ ↦ 0) (fun _ ↦ 0) (fun x ↦ x ^ 3 - 2 * x)
    continuous_id continuous_const continuous_const
    ((continuous_id.pow 3).sub (continuous_const.mul continuous_id))
    (fun a ↦ by simp [figNashLiteralU_zero, q1, mul_comm])
    (fun a ↦ by simp [figNashLiteralU_one, q1])

/-- Disproof of the literal `fig:nash_disconnect_utilities` caption claim: `(0, 0)` is the unique
Nash equilibrium of `figNashLiteralU`. -/
theorem nashSet_figNashLiteralU_eq_singleton : nashSet figNashLiteralU = {0} := by
  ext a
  rw [mem_nashSet_iff, GameTheory.isNashEquilibrium_iff_forall_isBestResponse,
    Set.mem_singleton_iff]
  simp only [← mem_brAt_iff, ← brOp_piMinus_eq_brAt, brOp_def, Set.mem_ofPred_eq,
    Fin.forall_fin_two]
  have hs0 : (fun x ↦ figNashLiteralU 0 (insertAction 0 x (piMinus _ 0 a))) =
      q1 (1 / 2) (a 1 0) 0 := by ext x; simp [figNashLiteralU_zero, q1, mul_comm]
  have hs1 : (fun x ↦ figNashLiteralU 1 (insertAction 1 x (piMinus _ 1 a))) =
      q1 (1 / 2) 0 ((a 0 0) ^ 3 - 2 * a 0 0) := by ext x; simp [figNashLiteralU_one, q1]
  rw [hs0, hs1, q1_isMaxOn_iff (by norm_num), q1_isMaxOn_iff (by norm_num)]
  constructor
  · rintro ⟨h0, h1⟩
    rw [eq_pt2 a, show a 0 0 = 0 by linarith, show a 1 0 = 0 by linarith, pt2_zero_zero]
  · rintro rfl; simp

/-- Repaired utility functions for `fig:nash_disconnect_utilities`, restoring the factor $a_2$ in
player 2's linear term: $u_2(a_1, a_2) = -\frac{1}{2} a_2^2 + (a_1^3 - 2 a_1) a_2$. -/
def figNashFixedU (i : Fin 2) (a : JointAction (fun _ : Fin 2 ↦ 1)) : ℝ :=
  if i = 0 then -(1 / 2 : ℝ) * (a 0 0) ^ 2 + a 0 0 * a 1 0
  else -(1 / 2 : ℝ) * (a 1 0) ^ 2 + ((a 0 0) ^ 3 - 2 * a 0 0) * a 1 0

/-- Definitional equality for `figNashFixedU`. -/
theorem figNashFixedU_def (i : Fin 2) (a : JointAction (fun _ : Fin 2 ↦ 1)) :
    figNashFixedU i a =
      if i = 0 then -(1 / 2 : ℝ) * (a 0 0) ^ 2 + a 0 0 * a 1 0
      else -(1 / 2 : ℝ) * (a 1 0) ^ 2 + ((a 0 0) ^ 3 - 2 * a 0 0) * a 1 0 := by rfl

@[simp, grind =]
theorem figNashFixedU_zero (a : JointAction (fun _ : Fin 2 ↦ 1)) :
    figNashFixedU 0 a = -(1 / 2 : ℝ) * (a 0 0) ^ 2 + a 0 0 * a 1 0 := by rfl

@[simp, grind =]
theorem figNashFixedU_one (a : JointAction (fun _ : Fin 2 ↦ 1)) :
    figNashFixedU 1 a = -(1 / 2 : ℝ) * (a 1 0) ^ 2 + ((a 0 0) ^ 3 - 2 * a 0 0) * a 1 0 := by rfl

/-- `figNashFixedU` is an incave (in fact concave) two-player game. -/
theorem isIncaveGame_figNashFixedU : IsIncaveGame figNashFixedU :=
  isIncaveGame_twoPlayer1D (1 / 2) (1 / 2) (by norm_num) (by norm_num)
    id (fun _ ↦ 0) (fun x ↦ x ^ 3 - 2 * x) (fun _ ↦ 0)
    continuous_id continuous_const
    ((continuous_id.pow 3).sub (continuous_const.mul continuous_id)) continuous_const
    (fun a ↦ by simp [figNashFixedU_zero, q1, mul_comm])
    (fun a ↦ by simp [figNashFixedU_one, q1])

/-- The repaired incave game `figNashFixedU` has exact Nash equilibrium set
`{(0, 0), (-√3, -√3), (√3, √3)}`. -/
theorem nashSet_figNashFixedU_eq :
    nashSet figNashFixedU =
      {0, pt2 (-Real.sqrt 3) (-Real.sqrt 3), pt2 (Real.sqrt 3) (Real.sqrt 3)} := by
  ext a
  rw [mem_nashSet_iff, GameTheory.isNashEquilibrium_iff_forall_isBestResponse]
  simp only [← mem_brAt_iff, ← brOp_piMinus_eq_brAt, brOp_def, Set.mem_ofPred_eq,
    Fin.forall_fin_two, Set.mem_insert_iff, Set.mem_singleton_iff]
  have hs0 : (fun x ↦ figNashFixedU 0 (insertAction 0 x (piMinus _ 0 a))) =
      q1 (1 / 2) (a 1 0) 0 := by ext x; simp [figNashFixedU_zero, q1, mul_comm]
  have hs1 : (fun x ↦ figNashFixedU 1 (insertAction 1 x (piMinus _ 1 a))) =
      q1 (1 / 2) ((a 0 0) ^ 3 - 2 * a 0 0) 0 := by ext x; simp [figNashFixedU_one, q1, mul_comm]
  rw [hs0, hs1, q1_isMaxOn_iff (by norm_num), q1_isMaxOn_iff (by norm_num)]
  have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hcube : ∀ r : ℝ, r ^ 2 = 3 → r ^ 3 = 3 * r := fun r hr ↦ by linear_combination r * hr
  constructor
  · rintro ⟨h0, h1⟩
    have ha01 : a 0 0 = a 1 0 := by linarith
    have hcub : a 0 0 * (a 0 0 ^ 2 - Real.sqrt 3 ^ 2) = 0 := by rw [hsq3]; linarith
    rcases mul_eq_zero.mp hcub with hx0 | hsq
    · left; rw [eq_pt2 a, ← ha01, hx0, pt2_zero_zero]
    · rcases sq_eq_sq_iff_eq_or_eq_neg.mp (sub_eq_zero.mp hsq) with hpos | hneg
      · right; right; rw [eq_pt2 a, ← ha01, hpos]
      · right; left; rw [eq_pt2 a, ← ha01, hneg]
  · rintro (rfl | rfl | rfl)
    · simp
    · simp only [pt2_zero, pt2_one]; rw [hcube _ (by linarith)]; constructor <;> linarith
    · simp only [pt2_zero, pt2_one]; rw [hcube _ hsq3]; constructor <;> linarith

/-- The Nash equilibrium set of `figNashFixedU` is disconnected (`fig:nash_disconnect_utilities`).
-/
theorem not_isConnected_nashSet_figNashFixedU : ¬ IsConnected (nashSet figNashFixedU) := by
  rw [nashSet_figNashFixedU_eq]
  have hsqrt_gt : (1 : ℝ) < Real.sqrt 3 := by
    rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt zero_le_one (by norm_num)
  refine not_isConnected_sep0 1 ?_ (Or.inl rfl) (by simp)
    (Or.inr (Or.inr rfl)) (by simp [hsqrt_gt])
  rintro a (rfl | rfl | rfl)
  · left; simp
  · left; simp only [pt2_zero]; linarith
  · right; simp only [pt2_zero]; exact hsqrt_gt

end IncaveGames

/-! ### Upper hemicontinuity, best-response graphs, and rationalizability -/

section Rationalizability

/-- `\label{lem:osc}` (`appendix.tex:387-415`): in an incave game, every best-response
correspondence `brOp u i` is upper hemicontinuous (`UpperHemicontinuous`). -/
theorem upperHemicontinuous_brOp {n : ℕ} {d : Fin n → ℕ} {u : Fin n → JointAction d → ℝ}
    (hu : IsIncaveGame u) (i : Fin n) :
    UpperHemicontinuous (brOp u i) := by
  rw [upperHemicontinuous_iff]
  intro aBar
  rw [upperHemicontinuousAt_iff_thickening (isCompact_brOp hu i aBar)]
  intro ε hε
  let K : Set (EuclideanSpace ℝ (Fin (d i))) := brOp u i aBar
  have hK_ne : K.Nonempty := nonempty_brOp hu i aBar
  have hK_comp : IsCompact K := isCompact_brOp hu i aBar
  let r : ℝ := ε / 2
  have hr_pos : 0 < r := half_pos hε
  have hr_lt : r < ε := half_lt_self hε
  let S : Set (EuclideanSpace ℝ (Fin (d i))) := {y | Metric.infDist y K = r}
  have hS_comp : IsCompact S := by
    obtain ⟨R, hKR⟩ := hK_comp.isBounded.subset_closedBall (0 : EuclideanSpace ℝ (Fin (d i)))
    have hS_closed : IsClosed S := isClosed_singleton.preimage (Metric.continuous_infDist_pt K)
    have hS_ball : S ⊆ Metric.closedBall 0 (R + ε) := fun y hy ↦ by
      obtain ⟨z, hzK, hyz⟩ := (Metric.infDist_lt_iff hK_ne).mp (hy.symm ▸ hr_lt)
      have hzR : dist z 0 ≤ R := by simpa [Metric.mem_closedBall] using hKR hzK
      rw [Metric.mem_closedBall]; exact (dist_triangle y z 0).trans (by linarith)
    exact (isCompact_closedBall 0 (R + ε)).of_isClosed_subset hS_closed hS_ball
  obtain ⟨yBar, hyBar⟩ := hK_ne
  let g : OpponentProfile d i → EuclideanSpace ℝ (Fin (d i)) → ℝ :=
    fun aMinus y ↦ u i (insertAction i y aMinus)
  have hg_cont : Continuous (Function.uncurry g) :=
    (hu.1 i).comp ((continuous_insertAction i).comp continuous_swap)
  have hgap : ∃ c₁ > 0, ∀ y ∈ S, g aBar y ≤ g aBar yBar - c₁ := by
    rcases Set.eq_empty_or_nonempty S with hS_emp | hS_ne
    · exact ⟨1, zero_lt_one, fun y hy ↦ (hS_emp ▸ hy).elim⟩
    · obtain ⟨s₀, hs₀S, hs₀_max⟩ :=
        hS_comp.exists_isMaxOn hS_ne (hu.2 i aBar).1.continuous.continuousOn
      have hs₀_notK : s₀ ∉ K := fun hs₀K ↦ by
        linarith [Metric.infDist_zero_of_mem hs₀K, show Metric.infDist s₀ K = r from hs₀S]
      have hlt : g aBar s₀ < g aBar yBar := lt_of_not_ge fun hle ↦
        hs₀_notK (mem_brOp_iff.mpr fun z ↦ (mem_brOp_iff.mp hyBar z).trans hle)
      exact ⟨g aBar yBar - g aBar s₀, sub_pos.mpr hlt,
        fun y hyS ↦ by linarith [show g aBar y ≤ g aBar s₀ from hs₀_max hyS]⟩
  obtain ⟨c₁, hc₁, hS_bound⟩ := hgap
  obtain ⟨δ, hδ, hunif⟩ := uniformCont_compact_slice hg_cont
    (hS_comp.union isCompact_singleton) aBar (div_pos hc₁ (by norm_num : (0 : ℝ) < 3))
  refine ⟨δ, hδ, fun aMinus ha y hy ↦ ?_⟩
  by_contra hy_not
  have hy_ge : ε ≤ Metric.infDist y K :=
    not_lt.mp fun hlt ↦ hy_not ((Metric.mem_thickening_iff_infDist_lt ⟨yBar, hyBar⟩).mpr hlt)
  let L : Set (EuclideanSpace ℝ (Fin (d i))) := {z | g aMinus yBar ≤ g aMinus z}
  obtain ⟨hcd, hinc, hdec⟩ := hu.2 i aMinus
  have hL_pre : IsPreconnected L :=
    isPreconnected_superlevel_of_isDiffIncave hcd hinc hdec (g aMinus yBar)
  let U₀ : Set (EuclideanSpace ℝ (Fin (d i))) := {z | Metric.infDist z K < r}
  let U₁ : Set (EuclideanSpace ℝ (Fin (d i))) := {z | r < Metric.infDist z K}
  have hL_cov : L ⊆ U₀ ∪ U₁ := fun z hzL ↦ by
    rcases lt_trichotomy (Metric.infDist z K) r with hlt | heq | hgt
    · exact Or.inl hlt
    · exfalso
      have h1 := (abs_lt.mp (hunif z (Or.inl heq) aMinus ha)).2
      have h2 := (abs_lt.mp (hunif yBar (Or.inr rfl) aMinus ha)).1
      have h3 := hS_bound z heq
      have h4 : g aMinus yBar ≤ g aMinus z := hzL
      linarith
    · exact Or.inr hgt
  obtain ⟨w, _, hw₀, hw₁⟩ := hL_pre U₀ U₁
    (isOpen_lt (Metric.continuous_infDist_pt K) continuous_const)
    (isOpen_lt continuous_const (Metric.continuous_infDist_pt K)) hL_cov
    ⟨yBar, show g aMinus yBar ≤ g aMinus yBar from le_rfl,
      by simp [U₀, Metric.infDist_zero_of_mem hyBar, hr_pos]⟩
    ⟨y, mem_brOp_iff.mp hy yBar, by simp only [U₁, Set.mem_ofPred_eq]; linarith⟩
  linarith [show Metric.infDist w K < r from hw₀, show r < Metric.infDist w K from hw₁]

/-- `\label{lem:connectedBRgraph}` (`appendix.tex:465-497`, preconnected form): if `S` is
preconnected in an incave game, then `SetValued.graphOn (piMinus d i '' S) (brOp u i)` is
preconnected. -/
theorem isPreconnected_graphOn_brOp {n : ℕ} {d : Fin n → ℕ} {u : Fin n → JointAction d → ℝ}
    (hu : IsIncaveGame u) (i : Fin n) {S : Set (JointAction d)} (hS : IsPreconnected S) :
    IsPreconnected (SetValued.graphOn (piMinus d i '' S) (brOp u i)) := by
  let P : Set (OpponentProfile d i) := piMinus d i '' S
  let G : Set (OpponentProfile d i × EuclideanSpace ℝ (Fin (d i))) :=
    SetValued.graphOn P (brOp u i)
  have hP : IsPreconnected P := hS.image _ (continuous_piMinus d i).continuousOn
  by_contra hnot
  rw [IsPreconnected] at hnot
  push Not at hnot
  obtain ⟨A, B, hA, hB, hGAB, ⟨pA, hpAG, hpAA⟩, ⟨pB, hpBG, hpBB⟩, hdisj⟩ := hnot
  let AS : Set (OpponentProfile d i) :=
    {aMinus ∈ P | ({aMinus} : Set _) ×ˢ brOp u i aMinus ⊆ A}
  let BS : Set (OpponentProfile d i) :=
    {aMinus ∈ P | ({aMinus} : Set _) ×ˢ brOp u i aMinus ⊆ B}
  have hdich : ∀ aMinus ∈ P, aMinus ∈ AS ∨ aMinus ∈ BS := by
    intro aMinus haP
    let F : Set (OpponentProfile d i × EuclideanSpace ℝ (Fin (d i))) :=
      ({aMinus} : Set _) ×ˢ brOp u i aMinus
    have hFG : F ⊆ G := by
      rintro ⟨x, y⟩ ⟨rfl, hy⟩
      exact SetValued.mem_graphOn_iff.mpr ⟨haP, hy⟩
    have hF_pre : IsPreconnected F :=
      isPreconnected_singleton.prod (isConnected_brOp hu i aMinus).isPreconnected
    by_cases hFA : (F ∩ A).Nonempty
    · by_cases hFB : (F ∩ B).Nonempty
      · obtain ⟨q, hqF, hqA, hqB⟩ := hF_pre A B hA hB (hFG.trans hGAB) hFA hFB
        exact absurd (show q ∈ (∅ : Set _) from hdisj ▸ ⟨hFG hqF, hqA, hqB⟩) (notMem_empty q)
      · left; refine ⟨haP, fun q hqF ↦ (hGAB (hFG hqF)).resolve_right fun hqB ↦ hFB ⟨q, hqF, hqB⟩⟩
    · right; refine ⟨haP, fun q hqF ↦ (hGAB (hFG hqF)).resolve_left fun hqA ↦ hFA ⟨q, hqF, hqA⟩⟩
  have hopen_cover : ∀ (W : Set (OpponentProfile d i × EuclideanSpace ℝ (Fin (d i))))
      (hWo : IsOpen W) (T : Set (OpponentProfile d i)),
      (∀ aMinus ∈ T, ({aMinus} : Set _) ×ˢ brOp u i aMinus ⊆ W) →
      ∃ O : Set (OpponentProfile d i), IsOpen O ∧ T ⊆ O ∧
        ∀ a' ∈ O, ({a'} : Set _) ×ˢ brOp u i a' ⊆ W := by
    intro W hWo T hT
    have hpt : ∀ aMinus ∈ T, ∃ U : Set (OpponentProfile d i), IsOpen U ∧ aMinus ∈ U ∧
        ∀ a' ∈ U, ({a'} : Set _) ×ˢ brOp u i a' ⊆ W := by
      intro aMinus haT
      obtain ⟨U₀, V₀, hU₀, hV₀, haU₀, hbrV₀, hprod⟩ := generalized_tube_lemma
        isCompact_singleton (isCompact_brOp hu i aMinus) hWo (hT aMinus haT)
      obtain ⟨U₁, hU₁, haU₁, hosc⟩ :=
        upperHemicontinuousAt_iff_open.mp (upperHemicontinuous_brOp hu i aMinus) V₀ hV₀ hbrV₀
      refine ⟨U₀ ∩ U₁, hU₀.inter hU₁, ⟨haU₀ (Set.mem_singleton aMinus), haU₁⟩,
        fun a' ⟨ha'₀, ha'₁⟩ ↦ ?_⟩
      rintro ⟨x, y⟩ ⟨hx : x = a', hy⟩; subst hx; exact hprod ⟨ha'₀, hosc x ha'₁ hy⟩
    choose! U hUo haU hUsub using hpt
    refine ⟨⋃ aMinus ∈ T, U aMinus, isOpen_biUnion fun a ha ↦ hUo a ha,
      fun a ha ↦ Set.mem_biUnion ha (haU a ha), fun a' ha' ↦ ?_⟩
    obtain ⟨aMinus, haT, ha'U⟩ := Set.mem_iUnion₂.mp ha'
    exact hUsub aMinus haT a' ha'U
  obtain ⟨OA, hOA_open, hAS_OA, hOA_sub⟩ := hopen_cover A hA AS fun _ ha ↦ ha.2
  obtain ⟨OB, hOB_open, hBS_OB, hOB_sub⟩ := hopen_cover B hB BS fun _ ha ↦ ha.2
  have hpAG' := SetValued.mem_graphOn_iff.mp hpAG
  have hpBG' := SetValued.mem_graphOn_iff.mp hpBG
  have hpA_AS : pA.1 ∈ AS := (hdich pA.1 hpAG'.1).resolve_right fun h2 ↦
    absurd (show pA ∈ (∅ : Set _) from hdisj ▸ ⟨hpAG, hpAA, h2.2 ⟨rfl, hpAG'.2⟩⟩)
      (notMem_empty _)
  have hpB_BS : pB.1 ∈ BS := (hdich pB.1 hpBG'.1).resolve_left fun h1 ↦
    absurd (show pB ∈ (∅ : Set _) from hdisj ▸ ⟨hpBG, h1.2 ⟨rfl, hpBG'.2⟩, hpBB⟩)
      (notMem_empty _)
  obtain ⟨w, hwP, hwOA, hwOB⟩ := hP OA OB hOA_open hOB_open
    (fun aMinus haP ↦ (hdich aMinus haP).imp (fun h ↦ hAS_OA h) (fun h ↦ hBS_OB h))
    ⟨pA.1, hpAG'.1, hAS_OA hpA_AS⟩ ⟨pB.1, hpBG'.1, hBS_OB hpB_BS⟩
  obtain ⟨y, hy⟩ := nonempty_brOp hu i w
  exact absurd (show (w, y) ∈ (∅ : Set _) from
    hdisj ▸ ⟨SetValued.mem_graphOn_iff.mpr ⟨hwP, hy⟩,
      hOA_sub w hwOA ⟨rfl, hy⟩, hOB_sub w hwOB ⟨rfl, hy⟩⟩) (Set.notMem_empty _)

/-- `\label{lem:connectedBRgraph}` (`appendix.tex:465-497`, connected form). -/
theorem isConnected_graphOn_brOp {n : ℕ} {d : Fin n → ℕ} {u : Fin n → JointAction d → ℝ}
    (hu : IsIncaveGame u) (i : Fin n) {S : Set (JointAction d)} (hS : IsConnected S) :
    IsConnected (SetValued.graphOn (piMinus d i '' S) (brOp u i)) := by
  refine ⟨?_, isPreconnected_graphOn_brOp hu i hS.isPreconnected⟩
  obtain ⟨a, haS⟩ := hS.nonempty
  obtain ⟨b, hb⟩ := nonempty_brOp hu i (piMinus d i a)
  exact ⟨(piMinus d i a, b), SetValued.mem_graphOn_iff.mpr ⟨⟨a, haS, rfl⟩, hb⟩⟩

/-- The joint best-response map `jointBestResponseMap u` preserves preconnectedness. -/
theorem isPreconnected_jointBestResponseMap {n : ℕ} {d : Fin n → ℕ}
    {u : Fin n → JointAction d → ℝ} (hu : IsIncaveGame u)
    {S : Set (JointAction d)} (hS : IsPreconnected S) :
    IsPreconnected (jointBestResponseMap u S) := by
  rw [jointBestResponseMap_def]
  refine isPreconnected_univ_pi fun i ↦ ?_
  have hdom : SetValued.domOn (piMinus d i '' S) (brOp u i) = piMinus d i '' S := by
    ext aMinus; simp [nonempty_brOp hu i aMinus]
  refine isPreconnected_imageOn_of_upperHemicontinuous ?_ ?_ (upperHemicontinuous_brOp hu i)
  · rw [hdom]; exact hS.image _ (continuous_piMinus d i).continuousOn
  · intro aMinus _; exact (isConnected_brOp hu i aMinus).isPreconnected

/-- The joint best-response map `jointBestResponseMap u` preserves connectedness. -/
theorem isConnected_jointBestResponseMap {n : ℕ} {d : Fin n → ℕ}
    {u : Fin n → JointAction d → ℝ} (hu : IsIncaveGame u)
    {S : Set (JointAction d)} (hS : IsConnected S) :
    IsConnected (jointBestResponseMap u S) := by
  rw [jointBestResponseMap_def, isConnected_univ_pi]
  intro i
  have hdom : SetValued.domOn (piMinus d i '' S) (brOp u i) = piMinus d i '' S := by
    ext aMinus; simp [nonempty_brOp hu i aMinus]
  refine isConnected_imageOn_of_upperHemicontinuous ?_ ?_ (upperHemicontinuous_brOp hu i)
  · rw [hdom]; exact hS.image _ (continuous_piMinus d i).continuousOn
  · intro aMinus _; exact isConnected_brOp hu i aMinus

/-- `\label{prop:connected_k_rationalizable}` (`games.tex:229-232`, preconnected form): for all
$k \in \mathbb{N}$, if $S$ is preconnected then $\lambda^k(S)$ is preconnected. -/
theorem isPreconnected_ratK {n : ℕ} {d : Fin n → ℕ} {u : Fin n → JointAction d → ℝ}
    (hu : IsIncaveGame u) {S : Set (JointAction d)} (hS : IsPreconnected S) (k : ℕ) :
    IsPreconnected (ratK u k S) := by
  induction k with
  | zero => rw [ratK_zero]; exact hS
  | succ k ih => rw [ratK_succ]; exact isPreconnected_jointBestResponseMap hu ih

/-- `\label{prop:connected_k_rationalizable}` (`games.tex:229-232`, connected form): for all
$k \in \mathbb{N}$, if $S$ is connected then $\lambda^k(S)$ is connected. -/
theorem isConnected_ratK {n : ℕ} {d : Fin n → ℕ} {u : Fin n → JointAction d → ℝ}
    (hu : IsIncaveGame u) {S : Set (JointAction d)} (hS : IsConnected S) (k : ℕ) :
    IsConnected (ratK u k S) := by
  induction k with
  | zero => rw [ratK_zero]; exact hS
  | succ k ih => rw [ratK_succ]; exact isConnected_jointBestResponseMap hu ih

/-- Literal strategic compactness predicate (`\label{def:strategic_compactness}`,
`games.tex:240-243`): `K` is compact and $\lambda(K) \subseteq K$. -/
def IsStrategicallyCompactFor {n : ℕ} {d : Fin n → ℕ} (u : Fin n → JointAction d → ℝ)
    (K : Set (JointAction d)) : Prop :=
  IsCompact K ∧ jointBestResponseMap u K ⊆ K

/-- Definitional equality for `IsStrategicallyCompactFor`. -/
theorem isStrategicallyCompactFor_def {n : ℕ} {d : Fin n → ℕ} (u : Fin n → JointAction d → ℝ)
    (K : Set (JointAction d)) :
    IsStrategicallyCompactFor u K = (IsCompact K ∧ jointBestResponseMap u K ⊆ K) := by rfl

@[simp, grind =]
theorem isStrategicallyCompactFor_iff {n : ℕ} {d : Fin n → ℕ} {u : Fin n → JointAction d → ℝ}
    {K : Set (JointAction d)} :
    IsStrategicallyCompactFor u K ↔ IsCompact K ∧ jointBestResponseMap u K ⊆ K := by
  exact Iff.rfl

/-- Two-player coordination game $u_1(a_1, a_2) = -(a_1 - a_2)^2$,
$u_2(a_1, a_2) = -(a_2 - a_1)^2$ used to witness both empty and disconnected rationalizable sets
under literal strategic compactness. -/
def quadCoordU (i : Fin 2) (a : JointAction (fun _ : Fin 2 ↦ 1)) : ℝ :=
  if i = 0 then -((a 0 0 - a 1 0) ^ 2) else -((a 1 0 - a 0 0) ^ 2)

/-- Definitional equality for `quadCoordU`. -/
theorem quadCoordU_def (i : Fin 2) (a : JointAction (fun _ : Fin 2 ↦ 1)) :
    quadCoordU i a = if i = 0 then -((a 0 0 - a 1 0) ^ 2) else -((a 1 0 - a 0 0) ^ 2) := by
  rfl

@[simp, grind =]
theorem quadCoordU_zero (a : JointAction (fun _ : Fin 2 ↦ 1)) :
    quadCoordU 0 a = -((a 0 0 - a 1 0) ^ 2) := by rfl

@[simp, grind =]
theorem quadCoordU_one (a : JointAction (fun _ : Fin 2 ↦ 1)) :
    quadCoordU 1 a = -((a 1 0 - a 0 0) ^ 2) := by rfl

/-- `quadCoordU` is an incave (in fact concave) two-player game. -/
theorem isIncaveGame_quadCoordU : IsIncaveGame quadCoordU :=
  isIncaveGame_twoPlayer1D 1 1 zero_lt_one zero_lt_one
    (fun y ↦ 2 * y) (fun y ↦ -(y ^ 2)) (fun x ↦ 2 * x) (fun x ↦ -(x ^ 2))
    (continuous_const.mul continuous_id) (continuous_id.pow 2).neg
    (continuous_const.mul continuous_id) (continuous_id.pow 2).neg
    (fun a ↦ by simp [quadCoordU_zero, q1]; ring)
    (fun a ↦ by simp [quadCoordU_one, q1]; ring)

private lemma mem_brOp_quadCoordU_zero {aMinus : OpponentProfile (fun _ : Fin 2 ↦ 1) 0}
    {b : EuclideanSpace ℝ (Fin 1)} :
    b ∈ brOp quadCoordU 0 aMinus ↔ b 0 = aMinus ⟨1, by decide⟩ 0 := by
  let y := aMinus ⟨1, by decide⟩ 0
  have hslice : (fun x ↦ quadCoordU 0 (insertAction 0 x aMinus)) = q1 1 (2 * y) (-(y ^ 2)) := by
    ext x; simp [quadCoordU_zero, q1, y]; ring
  rw [brOp_def, Set.mem_ofPred_eq, hslice, q1_isMaxOn_iff zero_lt_one]; dsimp only [y]; ring_nf

private lemma mem_brOp_quadCoordU_one {aMinus : OpponentProfile (fun _ : Fin 2 ↦ 1) 1}
    {b : EuclideanSpace ℝ (Fin 1)} :
    b ∈ brOp quadCoordU 1 aMinus ↔ b 0 = aMinus ⟨0, by decide⟩ 0 := by
  let x := aMinus ⟨0, by decide⟩ 0
  have hslice : (fun z ↦ quadCoordU 1 (insertAction 1 z aMinus)) = q1 1 (2 * x) (-(x ^ 2)) := by
    ext z; simp [quadCoordU_one, q1, x]; ring
  rw [brOp_def, Set.mem_ofPred_eq, hslice, q1_isMaxOn_iff zero_lt_one]; dsimp only [x]; ring_nf

/-- First counterexample to literal `prop:connected_rationalizable`: `K = ∅` is strategically
compact for `quadCoordU`, yet `rationalizableSet quadCoordU ∅ = ∅` is empty. -/
theorem empty_isStrategicallyCompactFor_quadCoordU :
    IsStrategicallyCompactFor quadCoordU ∅ ∧ rationalizableSet quadCoordU ∅ = ∅ := by
  have hjbr : jointBestResponseMap quadCoordU ∅ = ∅ := by ext b; simp [mem_jointBestResponseMap_iff]
  refine ⟨⟨isCompact_empty, hjbr.subset⟩, Set.eq_empty_of_forall_notMem fun b hb ↦ ?_⟩
  have h0 : b ∈ ratK quadCoordU 0 ∅ :=
    ratK_antitone_of_subset quadCoordU hjbr.subset (Nat.zero_le 1)
      (mem_rationalizableSet_iff.mp hb 0)
  rwa [ratK_zero] at h0

/-- Second counterexample to literal `prop:connected_rationalizable`: the four-point corner set
`K = {-1, 1} × {-1, 1}` is nonempty, compact, and satisfies `jointBestResponseMap quadCoordU K ⊆ K`,
yet `rationalizableSet quadCoordU K = K` is disconnected. -/
theorem fourPoint_isStrategicallyCompactFor_quadCoordU :
    let K : Set (JointAction (fun _ : Fin 2 ↦ 1)) :=
      {pt2 (-1) (-1), pt2 (-1) 1, pt2 1 (-1), pt2 1 1}
    K.Nonempty ∧ IsStrategicallyCompactFor quadCoordU K ∧
      rationalizableSet quadCoordU K = K ∧ ¬ IsConnected (rationalizableSet quadCoordU K) := by
  intro K
  have hjbr : jointBestResponseMap quadCoordU K = K := by
    ext b; rw [mem_jointBestResponseMap_iff, Fin.forall_fin_two]
    simp only [mem_brOp_quadCoordU_zero, mem_brOp_quadCoordU_one, piMinus_apply, K,
      Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨⟨a, rfl | rfl | rfl | rfl, hb0⟩, ⟨c, rfl | rfl | rfl | rfl, hb1⟩⟩ <;>
        simp only [pt2_zero, pt2_one] at hb0 hb1 <;> rw [eq_pt2 b, hb0, hb1] <;> simp
    · rintro (rfl | rfl | rfl | rfl)
      · exact ⟨⟨pt2 (-1) (-1), Or.inl rfl, by simp⟩, ⟨pt2 (-1) (-1), Or.inl rfl, by simp⟩⟩
      · exact ⟨⟨pt2 (-1) (-1), Or.inl rfl, by simp⟩,
          ⟨pt2 1 1, Or.inr (Or.inr (Or.inr rfl)), by simp⟩⟩
      · exact ⟨⟨pt2 1 1, Or.inr (Or.inr (Or.inr rfl)), by simp⟩,
          ⟨pt2 (-1) (-1), Or.inl rfl, by simp⟩⟩
      · exact ⟨⟨pt2 1 1, Or.inr (Or.inr (Or.inr rfl)), by simp⟩,
          ⟨pt2 1 1, Or.inr (Or.inr (Or.inr rfl)), by simp⟩⟩
  have hratK : ∀ k : ℕ, ratK quadCoordU k K = K := fun k ↦ by
    induction k with | zero => exact ratK_zero _ _ | succ k ih => rw [ratK_succ, ih, hjbr]
  have hrat : rationalizableSet quadCoordU K = K := by
    ext b; simp only [mem_rationalizableSet_iff, hratK, forall_const]
  refine ⟨⟨pt2 1 1, Or.inr (Or.inr (Or.inr rfl))⟩,
    ⟨isCompact_singleton.insert _ |>.insert _ |>.insert _, hjbr.subset⟩, hrat, ?_⟩
  rw [hrat]
  refine not_isConnected_sep0 0 ?_ (Or.inl rfl) (by simp)
    (Or.inr (Or.inr (Or.inr rfl))) (by simp)
  rintro a (rfl | rfl | rfl | rfl) <;> simp

private lemma isCompact_imageOn_of_upperHemicontinuous {X Y : Type*}
    [TopologicalSpace X] [TopologicalSpace Y] {A : Set X} (hA : IsCompact A)
    {S : X → Set Y} (huhc : UpperHemicontinuous S) (hval : ∀ x ∈ A, IsCompact (S x)) :
    IsCompact (SetValued.imageOn A S) := by
  rw [isCompact_iff_finite_subcover]; intro ι c hco hcov
  have hpoint : ∀ x ∈ A, ∃ (t : Finset ι) (U : Set X),
      IsOpen U ∧ x ∈ U ∧ ∀ x' ∈ U, S x' ⊆ ⋃ i ∈ t, c i := fun x hxA ↦ by
    obtain ⟨t, ht⟩ := (hval x hxA).elim_finite_subcover c hco fun y hy ↦
      hcov (SetValued.mem_imageOn_iff.mpr ⟨x, hxA, hy⟩)
    obtain ⟨U, hUo, hxU, hsub⟩ :=
      upperHemicontinuousAt_iff_open.mp (huhc x) (⋃ i ∈ t, c i) (isOpen_biUnion fun i _ ↦ hco i) ht
    exact ⟨t, U, hUo, hxU, hsub⟩
  choose! t U hUo hxU hUsub using hpoint
  obtain ⟨s, hs⟩ := hA.elim_finite_subcover_image (fun x hx ↦ hUo x hx)
    (fun x hx ↦ Set.mem_iUnion₂_of_mem hx (hxU x hx))
  classical
  refine ⟨hs.2.1.toFinset.biUnion t, fun y hy ↦ ?_⟩
  obtain ⟨x, hxA, hyS⟩ := SetValued.mem_imageOn_iff.mp hy
  obtain ⟨x₀, hx₀s, hxU₀⟩ := Set.mem_iUnion₂.mp (hs.2.2 hxA)
  obtain ⟨i, hit, hyc⟩ := Set.mem_iUnion₂.mp (hUsub x₀ (hs.1 hx₀s) x hxU₀ hyS)
  exact Set.mem_iUnion₂.mpr
    ⟨i, Finset.mem_biUnion.mpr ⟨x₀, (hs.2.1.mem_toFinset).mpr hx₀s, hit⟩, hyc⟩

/-- In an incave game, `jointBestResponseMap u` preserves compactness. -/
theorem isCompact_jointBestResponseMap {n : ℕ} {d : Fin n → ℕ}
    {u : Fin n → JointAction d → ℝ} (hu : IsIncaveGame u)
    {S : Set (JointAction d)} (hS : IsCompact S) :
    IsCompact (jointBestResponseMap u S) := by
  rw [jointBestResponseMap_def]
  exact isCompact_univ_pi fun i ↦ isCompact_imageOn_of_upperHemicontinuous
    (hS.image (continuous_piMinus d i)) (upperHemicontinuous_brOp hu i)
    fun aMinus _ ↦ isCompact_brOp hu i aMinus

/-- In an incave game, `ratK u k S` is compact for every $k \in \mathbb{N}$ whenever $S$ is
compact. -/
theorem isCompact_ratK {n : ℕ} {d : Fin n → ℕ} {u : Fin n → JointAction d → ℝ}
    (hu : IsIncaveGame u) {S : Set (JointAction d)} (hS : IsCompact S) (k : ℕ) :
    IsCompact (ratK u k S) := by
  induction k with
  | zero => rw [ratK_zero]; exact hS
  | succ k ih => rw [ratK_succ]; exact isCompact_jointBestResponseMap hu ih

/-- Repaired `\label{prop:connected_rationalizable}` (`games.tex:245-248`): if an incave game `u`
admits a compact, connected (hence nonempty) seed set `K` satisfying
`jointBestResponseMap u K ⊆ K`, then the $K$-rationalizable set `rationalizableSet u K` is
nonempty, compact, and connected (`TopologicalSpace.IsContinuum`). -/
theorem isContinuum_rationalizableSet_of_isConnected {n : ℕ} {d : Fin n → ℕ}
    {u : Fin n → JointAction d → ℝ} (hu : IsIncaveGame u)
    {K : Set (JointAction d)} (hK_comp : IsCompact K) (hK_conn : IsConnected K)
    (hK_sub : jointBestResponseMap u K ⊆ K) :
    TopologicalSpace.IsContinuum (rationalizableSet u K) := by
  rw [rationalizableSet_def]
  exact isContinuum_iInter_antitone
    (fun k ↦ TopologicalSpace.isContinuum_iff.mpr
      ⟨(isConnected_ratK hu hK_conn (k + 1)).nonempty, isCompact_ratK hu hK_comp (k + 1),
        isConnected_ratK hu hK_conn (k + 1)⟩)
    (fun k ↦ ratK_antitone_of_subset u hK_sub (Nat.le_add_right (k + 1) 1))

/-- Intended-domain non-vacuity instantiation of `isContinuum_rationalizableSet_of_isConnected`
on `quadCoordU` with the connected compact box `K = [-1, 1] × [-1, 1]`. -/
theorem unitSquare_isContinuum_rationalizableSet_quadCoordU :
    let K : Set (JointAction (fun _ : Fin 2 ↦ 1)) :=
      {a | a 0 0 ∈ Set.Icc (-1) 1 ∧ a 1 0 ∈ Set.Icc (-1) 1}
    IsStrategicallyCompactFor quadCoordU K ∧ IsConnected K ∧
      TopologicalSpace.IsContinuum (rationalizableSet quadCoordU K) := by
  intro K
  have hK_eq : K = rect2 (-1) 1 (-1) 1 := rfl
  have hsub : jointBestResponseMap quadCoordU K ⊆ K := by
    intro b hb; rw [mem_jointBestResponseMap_iff, Fin.forall_fin_two] at hb
    obtain ⟨⟨a₀, ha₀, hb₀⟩, ⟨a₁, ha₁, hb₁⟩⟩ := hb
    rw [mem_brOp_quadCoordU_zero, piMinus_apply] at hb₀
    rw [mem_brOp_quadCoordU_one, piMinus_apply] at hb₁
    exact ⟨hb₀ ▸ ha₀.2, hb₁ ▸ ha₁.1⟩
  exact ⟨⟨hK_eq ▸ isCompact_rect2 (-1) 1 (-1) 1, hsub⟩,
    hK_eq ▸ isConnected_rect2 (by norm_num) (by norm_num),
    isContinuum_rationalizableSet_of_isConnected isIncaveGame_quadCoordU
      (hK_eq ▸ isCompact_rect2 (-1) 1 (-1) 1)
      (hK_eq ▸ isConnected_rect2 (by norm_num) (by norm_num)) hsub⟩

/-- Joint non-vacuity instantiation on `figNashFixedU`: the three disconnected Nash equilibria
`(0, 0)`, `(-√3, -√3)`, `(√3, √3)` are contained in the rationalizable continuum
`rationalizableSet figNashFixedU [-√3, √3]^2`. -/
theorem figNashFixedU_nonvacuity_rationalizable :
    let K : Set (JointAction (fun _ : Fin 2 ↦ 1)) :=
      {a | a 0 0 ∈ Set.Icc (-Real.sqrt 3) (Real.sqrt 3) ∧
        a 1 0 ∈ Set.Icc (-Real.sqrt 3) (Real.sqrt 3)}
    IsStrategicallyCompactFor figNashFixedU K ∧ IsConnected K ∧
      TopologicalSpace.IsContinuum (rationalizableSet figNashFixedU K) ∧
      nashSet figNashFixedU ⊆ rationalizableSet figNashFixedU K := by
  intro K
  have hK_eq : K = rect2 (-Real.sqrt 3) (Real.sqrt 3) (-Real.sqrt 3) (Real.sqrt 3) := rfl
  have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hsub : jointBestResponseMap figNashFixedU K ⊆ K := by
    intro b hb; rw [mem_jointBestResponseMap_iff, Fin.forall_fin_two] at hb
    obtain ⟨⟨a₀, ha₀, hb₀⟩, ⟨a₁, ha₁, hb₁⟩⟩ := hb
    have hs0 : (fun x ↦ figNashFixedU 0 (insertAction 0 x (piMinus _ 0 a₀))) =
        q1 (1 / 2) (a₀ 1 0) 0 := by ext x; simp [figNashFixedU_zero, q1, mul_comm]
    have hs1 : (fun x ↦ figNashFixedU 1 (insertAction 1 x (piMinus _ 1 a₁))) =
        q1 (1 / 2) ((a₁ 0 0) ^ 3 - 2 * a₁ 0 0) 0 := by ext x; simp [figNashFixedU_one, q1]
    rw [brOp_def, Set.mem_ofPred_eq, hs0, q1_isMaxOn_iff (by norm_num)] at hb₀
    rw [brOp_def, Set.mem_ofPred_eq, hs1, q1_isMaxOn_iff (by norm_num)] at hb₁
    have hb₀' : b 0 0 = a₀ 1 0 := by linarith
    have hb₁' : b 1 0 = (a₁ 0 0) ^ 3 - 2 * a₁ 0 0 := by linarith
    have hx_sq : (a₁ 0 0) ^ 2 ≤ 3 := by
      have h1 := ha₁.1.1; have h2 := ha₁.1.2; nlinarith [hsq3]
    have hcub_sq : ((a₁ 0 0) ^ 3 - 2 * a₁ 0 0) ^ 2 ≤ Real.sqrt 3 ^ 2 := by
      rw [hsq3]
      have hfac : ((a₁ 0 0) ^ 3 - 2 * a₁ 0 0) ^ 2 - 3 =
          ((a₁ 0 0) ^ 2 - 3) * (((a₁ 0 0) ^ 2 - 1 / 2) ^ 2 + 3 / 4) := by ring
      have hpos : 0 ≤ ((a₁ 0 0) ^ 2 - 1 / 2) ^ 2 + 3 / 4 := by positivity
      nlinarith
    have hcub_abs : |(a₁ 0 0) ^ 3 - 2 * a₁ 0 0| ≤ Real.sqrt 3 :=
      abs_le.mpr ⟨by nlinarith [Real.sqrt_nonneg 3], by nlinarith [Real.sqrt_nonneg 3]⟩
    exact ⟨hb₀' ▸ ha₀.2, hb₁' ▸ abs_le.mp hcub_abs⟩
  have hnash_sub : nashSet figNashFixedU ⊆ K := by
    rw [nashSet_figNashFixedU_eq]; rintro a (rfl | rfl | rfl) <;> simp [K]
  have hcompK : IsCompact K := hK_eq ▸ isCompact_rect2 _ _ _ _
  have hconnK : IsConnected K :=
    hK_eq ▸ isConnected_rect2 (neg_le_self (Real.sqrt_nonneg 3)) (neg_le_self (Real.sqrt_nonneg 3))
  exact ⟨⟨hcompK, hsub⟩, hconnK,
    isContinuum_rationalizableSet_of_isConnected isIncaveGame_figNashFixedU hcompK hconnK hsub,
    nashSet_subset_rationalizableSet hnash_sub⟩

end Rationalizability

/-! ### Counterexample for literal `\label{def:incavegames}` without joint continuity -/

section IncaveRegularityCounterexample

/-- Two-player game whose player-1 utility jumps at $a_2 = 0$,
$u_1(a_1, a_2) = -(a_1 - \mathbf{1}_{a_2 > 0})^2$, while
$u_2(a_1, a_2) = -(a_2 - (a_1 - \tfrac{1}{2}))^2$: every single-player slice in $a_i$ is a
smooth concave quadratic, yet `u 0` is not jointly continuous. -/
def discontinuousIncaveSliceU (i : Fin 2) (a : JointAction (fun _ : Fin 2 ↦ 1)) : ℝ :=
  if i = 0 then -((a 0 0 - (if 0 < a 1 0 then (1 : ℝ) else 0)) ^ 2)
  else -((a 1 0 - (a 0 0 - 1 / 2)) ^ 2)

/-- Definitional equality for `discontinuousIncaveSliceU`. -/
theorem discontinuousIncaveSliceU_def (i : Fin 2) (a : JointAction (fun _ : Fin 2 ↦ 1)) :
    discontinuousIncaveSliceU i a =
      if i = 0 then -((a 0 0 - (if 0 < a 1 0 then (1 : ℝ) else 0)) ^ 2)
      else -((a 1 0 - (a 0 0 - 1 / 2)) ^ 2) := by rfl

@[simp, grind =]
theorem discontinuousIncaveSliceU_zero (a : JointAction (fun _ : Fin 2 ↦ 1)) :
    discontinuousIncaveSliceU 0 a =
      -((a 0 0 - (if 0 < a 1 0 then (1 : ℝ) else 0)) ^ 2) := by rfl

@[simp, grind =]
theorem discontinuousIncaveSliceU_one (a : JointAction (fun _ : Fin 2 ↦ 1)) :
    discontinuousIncaveSliceU 1 a = -((a 1 0 - (a 0 0 - 1 / 2)) ^ 2) := by rfl

private lemma mem_brOp_discontinuousIncaveSliceU_zero
    {aMinus : OpponentProfile (fun _ : Fin 2 ↦ 1) 0} {b : EuclideanSpace ℝ (Fin 1)} :
    b ∈ brOp discontinuousIncaveSliceU 0 aMinus ↔
      b 0 = (if 0 < aMinus ⟨1, by decide⟩ 0 then (1 : ℝ) else 0) := by
  let c : ℝ := if 0 < aMinus ⟨1, by decide⟩ 0 then (1 : ℝ) else 0
  have hslice : (fun x ↦ discontinuousIncaveSliceU 0 (insertAction 0 x aMinus)) =
      q1 1 (2 * c) (-(c ^ 2)) := by
    ext x
    simp only [discontinuousIncaveSliceU_zero, insertAction_self, ne_eq, one_ne_zero,
      not_false_eq_true, insertAction_of_ne, q1]
    dsimp only [c]; ring
  rw [brOp_def, Set.mem_ofPred_eq, hslice, q1_isMaxOn_iff zero_lt_one]
  dsimp only [c]; ring_nf

private lemma mem_brOp_discontinuousIncaveSliceU_one
    {aMinus : OpponentProfile (fun _ : Fin 2 ↦ 1) 1} {b : EuclideanSpace ℝ (Fin 1)} :
    b ∈ brOp discontinuousIncaveSliceU 1 aMinus ↔ b 0 = aMinus ⟨0, by decide⟩ 0 - 1 / 2 := by
  let c : ℝ := aMinus ⟨0, by decide⟩ 0 - 1 / 2
  have hslice : (fun z ↦ discontinuousIncaveSliceU 1 (insertAction 1 z aMinus)) =
      q1 1 (2 * c) (-(c ^ 2)) := by
    ext z; simp [discontinuousIncaveSliceU_one, q1, c]; ring
  rw [brOp_def, Set.mem_ofPred_eq, hslice, q1_isMaxOn_iff zero_lt_one]
  dsimp only [c]; ring_nf

/-- Counterexample showing that literal `\label{def:incavegames}` without joint continuity fails
`\label{lem:osc}`, and
`\label{prop:connected_rationalizable}`: every player slice of `discontinuousIncaveSliceU` is $C^1$,
incave (`VariationalAnalysis.IsDiffIncave` and `IsIncaveEucl`), and decreasing at infinity, yet
`brOp discontinuousIncaveSliceU 0` fails `UpperHemicontinuous`, and on the nonempty compact
connected box `K = [0, 1] × [-1/2, 1/2]` satisfying `IsStrategicallyCompactFor`, the best-response
graph, `ratK ... 1 K`, and `rationalizableSet ... K` are all disconnected. -/
theorem discontinuousIncaveSlice_counterexample :
    (∀ (i : Fin 2) (aMinus : OpponentProfile (fun _ : Fin 2 ↦ 1) i),
      ContDiff ℝ 1 (fun x ↦ discontinuousIncaveSliceU i (insertAction i x aMinus)) ∧
      VariationalAnalysis.IsDiffIncave
        (fun x ↦ discontinuousIncaveSliceU i (insertAction i x aMinus)) ∧
      IsIncaveEucl (fun x ↦ discontinuousIncaveSliceU i (insertAction i x aMinus)) ∧
      VariationalAnalysis.DecreasingAtInfinity
        (fun x ↦ discontinuousIncaveSliceU i (insertAction i x aMinus))) ∧
    ¬ UpperHemicontinuous (brOp discontinuousIncaveSliceU 0) ∧
    (let K : Set (JointAction (fun _ : Fin 2 ↦ 1)) :=
      {a | a 0 0 ∈ Set.Icc (0 : ℝ) 1 ∧ a 1 0 ∈ Set.Icc (-1 / 2 : ℝ) (1 / 2)}
    K.Nonempty ∧ IsCompact K ∧ IsConnected K ∧
      IsStrategicallyCompactFor discontinuousIncaveSliceU K ∧
      ¬ IsConnected
        (SetValued.graphOn (piMinus _ 0 '' K) (brOp discontinuousIncaveSliceU 0)) ∧
      ¬ IsConnected (ratK discontinuousIncaveSliceU 1 K) ∧
      ¬ IsConnected (rationalizableSet discontinuousIncaveSliceU K)) := by
  have hslices : ∀ (i : Fin 2) (aMinus : OpponentProfile (fun _ : Fin 2 ↦ 1) i),
      ContDiff ℝ 1 (fun x ↦ discontinuousIncaveSliceU i (insertAction i x aMinus)) ∧
      VariationalAnalysis.IsDiffIncave
        (fun x ↦ discontinuousIncaveSliceU i (insertAction i x aMinus)) ∧
      IsIncaveEucl (fun x ↦ discontinuousIncaveSliceU i (insertAction i x aMinus)) ∧
      VariationalAnalysis.DecreasingAtInfinity
        (fun x ↦ discontinuousIncaveSliceU i (insertAction i x aMinus)) := by
    rw [Fin.forall_fin_two]
    constructor <;> intro aMinus
    · let c : ℝ := if 0 < aMinus ⟨1, by decide⟩ 0 then (1 : ℝ) else 0
      have h0 : (fun x ↦ discontinuousIncaveSliceU 0 (insertAction 0 x aMinus)) =
          q1 1 (2 * c) (-(c ^ 2)) := by
        ext x
        simp only [discontinuousIncaveSliceU_zero, insertAction_self, ne_eq, one_ne_zero,
          not_false_eq_true, insertAction_of_ne, q1]
        dsimp only [c]; ring
      rw [h0]
      exact ⟨q1_contDiff _ _ _, q1_isDiffIncave zero_lt_one _ _,
        isIncaveEucl_iff_isDiffIncave.mpr (q1_isDiffIncave zero_lt_one _ _),
        q1_decreasingAtInfinity zero_lt_one _ _⟩
    · let c : ℝ := aMinus ⟨0, by decide⟩ 0 - 1 / 2
      have h1 : (fun x ↦ discontinuousIncaveSliceU 1 (insertAction 1 x aMinus)) =
          q1 1 (2 * c) (-(c ^ 2)) := by
        ext x; simp [discontinuousIncaveSliceU_one, q1, c]; ring
      rw [h1]
      exact ⟨q1_contDiff _ _ _, q1_isDiffIncave zero_lt_one _ _,
        isIncaveEucl_iff_isDiffIncave.mpr (q1_isDiffIncave zero_lt_one _ _),
        q1_decreasingAtInfinity zero_lt_one _ _⟩
  have hnot_uhc : ¬ UpperHemicontinuous (brOp discontinuousIncaveSliceU 0) := by
    intro huhc
    let V : Set (EuclideanSpace ℝ (Fin 1)) := {b | b 0 < 1 / 2}
    have hVo : IsOpen V := isOpen_lt continuous_coord0 continuous_const
    have hsub0 : brOp discontinuousIncaveSliceU 0 0 ⊆ V := fun b hb ↦ by
      rw [mem_brOp_discontinuousIncaveSliceU_zero] at hb
      simp [V, hb]
    obtain ⟨U, hUo, h0U, hUsub⟩ :=
      upperHemicontinuousAt_iff_open.mp (huhc 0) V hVo hsub0
    obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp hUo 0 h0U
    let aMinus : OpponentProfile (fun _ : Fin 2 ↦ 1) 0 := fun _ ↦ WithLp.toLp 2 ![δ / 2]
    have ha_ball : aMinus ∈ Metric.ball (0 : OpponentProfile (fun _ : Fin 2 ↦ 1) 0) δ := by
      rw [Metric.mem_ball, dist_zero_right]
      have hle : ‖aMinus‖ ≤ δ / 2 :=
        (pi_norm_le_iff_of_nonneg (half_pos hδ).le).mpr fun _ ↦ by
          simp only [aMinus, EuclideanSpace.norm_eq, Fin.sum_univ_one, Matrix.cons_val_zero,
            Real.norm_eq_abs, sq_abs, Real.sqrt_sq (half_pos hδ).le, le_rfl]
      linarith
    have h1_mem : WithLp.toLp 2 ![(1 : ℝ)] ∈ brOp discontinuousIncaveSliceU 0 aMinus := by
      rw [mem_brOp_discontinuousIncaveSliceU_zero]
      simp [aMinus, half_pos hδ]
    have h1_in_V : (WithLp.toLp 2 ![(1 : ℝ)] : EuclideanSpace ℝ (Fin 1)) ∈ V :=
      hUsub aMinus (hball ha_ball) h1_mem
    simp only [V, Set.mem_ofPred_eq, Matrix.cons_val_zero] at h1_in_V
    linarith
  let K : Set (JointAction (fun _ : Fin 2 ↦ 1)) :=
    {a | a 0 0 ∈ Set.Icc (0 : ℝ) 1 ∧ a 1 0 ∈ Set.Icc (-1 / 2 : ℝ) (1 / 2)}
  have hK_eq : K = rect2 0 1 (-1 / 2) (1 / 2) := rfl
  have hK_ne : K.Nonempty := ⟨pt2 0 0, by simp [K]; norm_num⟩
  have hK_comp : IsCompact K := hK_eq ▸ isCompact_rect2 0 1 (-1 / 2) (1 / 2)
  have hK_conn : IsConnected K := hK_eq ▸ isConnected_rect2 (by norm_num) (by norm_num)
  have hK_sub : jointBestResponseMap discontinuousIncaveSliceU K ⊆ K := by
    intro b hb
    rw [mem_jointBestResponseMap_iff, Fin.forall_fin_two] at hb
    obtain ⟨⟨a₀, ha₀, hb₀⟩, ⟨a₁, ha₁, hb₁⟩⟩ := hb
    rw [mem_brOp_discontinuousIncaveSliceU_zero] at hb₀
    rw [mem_brOp_discontinuousIncaveSliceU_one] at hb₁
    refine ⟨?_, ?_⟩
    · rw [hb₀]; split_ifs <;> simp
    · rw [hb₁, piMinus_apply]; exact ⟨by linarith [ha₁.1.1], by linarith [ha₁.1.2]⟩
  have hnot_graph : ¬ IsConnected
      (SetValued.graphOn (piMinus _ 0 '' K) (brOp discontinuousIncaveSliceU 0)) := by
    intro hconn
    let U : Set (OpponentProfile (fun _ : Fin 2 ↦ 1) 0 × EuclideanSpace ℝ (Fin 1)) :=
      {p | p.2 0 < 1 / 2}
    let V : Set (OpponentProfile (fun _ : Fin 2 ↦ 1) 0 × EuclideanSpace ℝ (Fin 1)) :=
      {p | 1 / 2 < p.2 0}
    have hcont : Continuous
        (fun p : OpponentProfile (fun _ : Fin 2 ↦ 1) 0 × EuclideanSpace ℝ (Fin 1) ↦ p.2 0) :=
      continuous_coord0.comp continuous_snd
    have hcov : SetValued.graphOn (piMinus _ 0 '' K) (brOp discontinuousIncaveSliceU 0) ⊆
        U ∪ V := by
      rintro ⟨aMinus, b⟩ hp
      simp only [SetValued.mem_graphOn_iff, mem_brOp_discontinuousIncaveSliceU_zero] at hp
      rcases eq_or_ne (if 0 < aMinus ⟨1, by decide⟩ 0 then (1 : ℝ) else 0) 1 with h1 | h1
      · right; change (1 / 2 : ℝ) < b 0; rw [hp.2, h1]; norm_num
      · left; split_ifs at h1 <;> simp_all [U]
    have hp0 : (piMinus _ 0 (pt2 0 (-1 / 2)), WithLp.toLp 2 ![(0 : ℝ)]) ∈
        SetValued.graphOn (piMinus _ 0 '' K) (brOp discontinuousIncaveSliceU 0) ∩ U := by
      rw [Set.mem_inter_iff, SetValued.mem_graphOn_iff]
      refine ⟨⟨⟨pt2 0 (-1 / 2), by simp [K]; norm_num, rfl⟩, ?_⟩, by simp [U]⟩
      rw [mem_brOp_discontinuousIncaveSliceU_zero]; simp
    have hp1 : (piMinus _ 0 (pt2 0 (1 / 2)), WithLp.toLp 2 ![(1 : ℝ)]) ∈
        SetValued.graphOn (piMinus _ 0 '' K) (brOp discontinuousIncaveSliceU 0) ∩ V := by
      rw [Set.mem_inter_iff, SetValued.mem_graphOn_iff]
      refine ⟨⟨⟨pt2 0 (1 / 2), by simp [K]; norm_num, rfl⟩, ?_⟩, by simp [V]; norm_num⟩
      rw [mem_brOp_discontinuousIncaveSliceU_zero]; simp
    obtain ⟨w, -, hwU, hwV⟩ := hconn.isPreconnected U V (isOpen_lt hcont continuous_const)
      (isOpen_lt continuous_const hcont) hcov ⟨_, hp0⟩ ⟨_, hp1⟩
    linarith [show w.2 0 < 1 / 2 from hwU, show (1 / 2 : ℝ) < w.2 0 from hwV]
  have hnash0 : pt2 0 (-1 / 2) ∈ nashSet discontinuousIncaveSliceU := by
    rw [mem_nashSet_iff, GameTheory.isNashEquilibrium_iff_forall_isBestResponse, Fin.forall_fin_two]
    constructor
    · rw [← mem_brAt_iff, ← brOp_piMinus_eq_brAt, mem_brOp_discontinuousIncaveSliceU_zero]; simp
    · rw [← mem_brAt_iff, ← brOp_piMinus_eq_brAt, mem_brOp_discontinuousIncaveSliceU_one]
      simp; norm_num
  have hnash1 : pt2 1 (1 / 2) ∈ nashSet discontinuousIncaveSliceU := by
    rw [mem_nashSet_iff, GameTheory.isNashEquilibrium_iff_forall_isBestResponse, Fin.forall_fin_two]
    constructor
    · rw [← mem_brAt_iff, ← brOp_piMinus_eq_brAt, mem_brOp_discontinuousIncaveSliceU_zero]; simp
    · rw [← mem_brAt_iff, ← brOp_piMinus_eq_brAt, mem_brOp_discontinuousIncaveSliceU_one]
      simp; norm_num
  have hnash_sub : nashSet discontinuousIncaveSliceU ⊆ K := by
    intro a ha
    rw [mem_nashSet_iff, GameTheory.isNashEquilibrium_iff_forall_isBestResponse] at ha
    have h0 := ha 0
    have h1 := ha 1
    rw [← mem_brAt_iff, ← brOp_piMinus_eq_brAt, mem_brOp_discontinuousIncaveSliceU_zero] at h0
    rw [← mem_brAt_iff, ← brOp_piMinus_eq_brAt, mem_brOp_discontinuousIncaveSliceU_one] at h1
    rw [piMinus_apply] at h0 h1
    refine ⟨?_, ?_⟩
    · rw [h0]; split_ifs <;> simp
    · have ha0_mem : a 0 0 ∈ Set.Icc (0 : ℝ) 1 := by
        rw [h0]; split_ifs <;> simp
      rw [h1]; exact ⟨by linarith [ha0_mem.1], by linarith [ha0_mem.2]⟩
  have hrat_sub :
      nashSet discontinuousIncaveSliceU ⊆ rationalizableSet discontinuousIncaveSliceU K :=
    nashSet_subset_rationalizableSet hnash_sub
  have hrat1_cov : ∀ b ∈ ratK discontinuousIncaveSliceU 1 K, b 0 0 < 1 / 2 ∨ 1 / 2 < b 0 0 := by
    intro b hb
    rw [ratK_succ, ratK_zero, mem_jointBestResponseMap_iff] at hb
    obtain ⟨a, -, hba⟩ := hb 0
    rw [mem_brOp_discontinuousIncaveSliceU_zero] at hba
    rw [hba]; split_ifs <;> [right; left] <;> norm_num
  have hnot_rat1 : ¬ IsConnected (ratK discontinuousIncaveSliceU 1 K) :=
    not_isConnected_sep0 (1 / 2) hrat1_cov
      (mem_rationalizableSet_iff.mp (hrat_sub hnash0) 0) (by simp)
      (mem_rationalizableSet_iff.mp (hrat_sub hnash1) 0) (by simp; norm_num)
  have hnot_rat : ¬ IsConnected (rationalizableSet discontinuousIncaveSliceU K) :=
    not_isConnected_sep0 (1 / 2)
      (fun b hb ↦ hrat1_cov b (mem_rationalizableSet_iff.mp hb 0))
      (hrat_sub hnash0) (by simp) (hrat_sub hnash1) (by simp; norm_num)
  exact ⟨hslices, hnot_uhc,
    ⟨hK_ne, hK_comp, hK_conn, ⟨hK_comp, hK_sub⟩, hnot_graph, hnot_rat1, hnot_rat⟩⟩

end IncaveRegularityCounterexample

end Papers.arxiv_2604_12045

end

end
