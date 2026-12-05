module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pavjeet Singh, Vinay Kumar, S. K. Katiyar,
   "Recurrent Histopolating Fractal Functions", arXiv:2609.32557,
   https://arxiv.org/abs/2609.32557v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_32557.Defs
public import Papers.arxiv_2609_32557.BoundedRFF
public import Mathlib.Analysis.Oscillation
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import PaperLib.Probability.Renewal.DirectlyRiemannIntegrable

/-!
# Oscillation, Almost-Everywhere Continuity, and Riemann Integrability of Bounded RFFs

Formalizes the oscillation theory and Riemann integrability of bounded recurrent fractal functions
from Section 3 of `arXiv:2609.32557v1` (`RFH_Arxive.tex`) under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Oscillation and Continuity Characterization (`\label{def:oscillation}` and
   `\label{rem:oscillation-continuity}`)**:
   Defines real-valued set oscillation (`setOscillation`) and pointwise oscillation
   (`pointOscillation`), proves the pairwise-distance diameter identity
   (`setOscillation_eq_sSup_dist`), right-hand limit (`tendsto_setOscillation_nhdsGT`),
   canonical identification with `Mathlib.Analysis.Oscillation`
   (`ediam_image_eq_ofReal_setOscillation`, `ofReal_pointOscillation_eq_oscillation`), and
   continuity characterization (`continuousAt_iff_pointOscillation_eq_zero`).
2. **Discontinuity Set and Riemann Integrability of Bounded RFFs**:
   Extends `boundedRFF` by zero outside `P.baseInterval` (`extBoundedRFF`) and proves via uniform
   convergence of prefractal iterates that when each `q_i` is continuous on `J_i`, the set of
   discontinuity points is at most countable (`countable_discontinuitySetInBase`,
   `countable_not_continuousAt_extBoundedRFF`), has Lebesgue measure zero
   (`volume_discontinuitySet_eq_zero`), and `extBoundedRFF` is Riemann integrable on `[x_0, x_N]`
   (`boundedRFF_isRiemannIntegrableOn`), with Riemann box integral equal to the Lebesgue interval
   integral (`boundedRFF_riemannIntegral_eq_intervalIntegral`, `boundedRFF_intervalIntegrable`).

## Main declarations

- `Papers.arxiv_2609_32557.setOscillation`, `setOscillation_eq_sSup_dist`,
  `ediam_image_eq_ofReal_setOscillation`, `pointOscillation`, `tendsto_setOscillation_nhdsGT`,
  `ofReal_pointOscillation_eq_oscillation`, `continuousAt_iff_pointOscillation_eq_zero`.
- `Papers.arxiv_2609_32557.extBoundedOnInterval`, `extBoundedRFF`, `exists_bound_of_continuous`.
- `Papers.arxiv_2609_32557.countable_discontinuitySetInBase`,
  `countable_not_continuousAt_extBoundedRFF`, `volume_discontinuitySet_eq_zero`,
  `boundedRFF_isRiemannIntegrableOn`, `boundedRFF_riemannIntegral_eq_intervalIntegral`,
  `boundedRFF_intervalIntegrable`.

## Source correspondence

Corresponds to `arXiv:2609.32557v1` (version tag `v1` inferred from `SOURCE_LICENSE.txt`
publication date `2026-09-26`; `arxiv_metadata.json` absent;
`RFH_Arxive.tex`), Section 3:
- `\label{def:oscillation}` (lines 765–778): `setOscillation`, `setOscillation_eq_sSup_dist`,
  `pointOscillation`, `tendsto_setOscillation_nhdsGT`, `ofReal_pointOscillation_eq_oscillation`.
- `\label{rem:oscillation-continuity}` (lines 780–782):
  `continuousAt_iff_pointOscillation_eq_zero`.
- `\label{thm:rff-riemann}` (lines 783–790): `countable_discontinuitySetInBase`,
  `countable_not_continuousAt_extBoundedRFF`, `volume_discontinuitySet_eq_zero`,
  `boundedRFF_isRiemannIntegrableOn`, `boundedRFF_riemannIntegral_eq_intervalIntegral`,
  `boundedRFF_intervalIntegrable`.

## Formalization Notes

None.
-/

public section

open scoped ENNReal NNReal Topology
open MeasureTheory

namespace Papers.arxiv_2609_32557

/-! ### Oscillation and Continuity Characterization -/

/-- Oscillation `ω_f(U) = sup_{x ∈ U} f(x) - inf_{x ∈ U} f(x)` of `f : X → ℝ` on `U ⊆ X`. -/
@[expose] noncomputable def setOscillation {X : Type*} (f : X → ℝ) (U : Set X) : ℝ :=
  sSup (f '' U) - sInf (f '' U)

lemma setOscillation_def {X : Type*} (f : X → ℝ) (U : Set X) :
    setOscillation f U = sSup (f '' U) - sInf (f '' U) :=
  rfl

/-- Diameter form of set oscillation: on a nonempty set `U` where `f` is bounded below and above,
`ω_f(U) = sup_{x, y ∈ U} |f(x) - f(y)|`. -/
theorem setOscillation_eq_sSup_dist {X : Type*} {f : X → ℝ} {U : Set X}
    (hU : U.Nonempty) (hbdd_below : BddBelow (f '' U)) (hbdd_above : BddAbove (f '' U)) :
    setOscillation f U = sSup ((fun p : X × X ↦ |f p.1 - f p.2|) '' (U ×ˢ U)) := by
  rw [setOscillation_def]
  obtain ⟨x₀, hx₀⟩ := hU
  have hD_ne : ((fun p : X × X ↦ |f p.1 - f p.2|) '' (U ×ˢ U)).Nonempty :=
    ⟨|f x₀ - f x₀|, ⟨(x₀, x₀), ⟨hx₀, hx₀⟩, rfl⟩⟩
  obtain ⟨a, ha⟩ := hbdd_below
  obtain ⟨b, hb⟩ := hbdd_above
  have hD_bdd : BddAbove ((fun p : X × X ↦ |f p.1 - f p.2|) '' (U ×ˢ U)) := by
    refine ⟨b - a, ?_⟩
    rintro _ ⟨⟨x, y⟩, ⟨hx, hy⟩, rfl⟩
    have hfx_lo : a ≤ f x := ha ⟨x, hx, rfl⟩
    have hfx_hi : f x ≤ b := hb ⟨x, hx, rfl⟩
    have hfy_lo : a ≤ f y := ha ⟨y, hy, rfl⟩
    have hfy_hi : f y ≤ b := hb ⟨y, hy, rfl⟩
    rw [abs_le]
    constructor <;> linarith
  refine le_antisymm ?_ ?_
  · rw [sub_le_iff_le_add]
    refine csSup_le (Set.Nonempty.image f ⟨x₀, hx₀⟩) ?_
    rintro _ ⟨x, hx, rfl⟩
    rw [← sub_le_iff_le_add']
    refine le_csInf (Set.Nonempty.image f ⟨x₀, hx₀⟩) ?_
    rintro _ ⟨y, hy, rfl⟩
    have hle : f x - f y ≤ sSup ((fun p : X × X ↦ |f p.1 - f p.2|) '' (U ×ˢ U)) :=
      (le_abs_self _).trans (le_csSup hD_bdd ⟨(x, y), ⟨hx, hy⟩, rfl⟩)
    linarith
  · refine csSup_le hD_ne ?_
    rintro _ ⟨⟨x, y⟩, ⟨hx, hy⟩, rfl⟩
    have hx_le : f x ≤ sSup (f '' U) := le_csSup ⟨b, hb⟩ ⟨x, hx, rfl⟩
    have hy_le : f y ≤ sSup (f '' U) := le_csSup ⟨b, hb⟩ ⟨y, hy, rfl⟩
    have hx_ge : sInf (f '' U) ≤ f x := csInf_le ⟨a, ha⟩ ⟨x, hx, rfl⟩
    have hy_ge : sInf (f '' U) ≤ f y := csInf_le ⟨a, ha⟩ ⟨y, hy, rfl⟩
    rw [abs_le]
    constructor <;> linarith

private lemma setOscillation_nonneg {X : Type*} {f : X → ℝ} {U : Set X}
    (hU : U.Nonempty) (hbdd_below : BddBelow (f '' U)) (hbdd_above : BddAbove (f '' U)) :
    0 ≤ setOscillation f U :=
  sub_nonneg.mpr (csInf_le_csSup (Set.Nonempty.image f hU) hbdd_below hbdd_above)

private lemma setOscillation_mono {X : Type*} {f : X → ℝ} {U V : Set X}
    (hU : U.Nonempty) (hUV : U ⊆ V)
    (hbdd_below : BddBelow (f '' V)) (hbdd_above : BddAbove (f '' V)) :
    setOscillation f U ≤ setOscillation f V :=
  sub_le_sub (csSup_le_csSup hbdd_above (Set.Nonempty.image f hU) (Set.image_mono hUV))
    (csInf_le_csInf hbdd_below (Set.Nonempty.image f hU) (Set.image_mono hUV))

/-- Extended metric diameter of `f '' U` equals `ENNReal.ofReal (setOscillation f U)` whenever `U`
is nonempty and `f` is bounded below and above on `U`. -/
theorem ediam_image_eq_ofReal_setOscillation {X : Type*} {f : X → ℝ} {U : Set X}
    (hU : U.Nonempty) (hbdd_below : BddBelow (f '' U)) (hbdd_above : BddAbove (f '' U)) :
    Metric.ediam (f '' U) = ENNReal.ofReal (setOscillation f U) := by
  have hle : Metric.ediam (f '' U) ≤ ENNReal.ofReal (setOscillation f U) := by
    refine Metric.ediam_le ?_
    rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
    rw [edist_dist, Real.dist_eq]
    refine ENNReal.ofReal_le_ofReal ?_
    have hx_le : f x ≤ sSup (f '' U) := le_csSup hbdd_above ⟨x, hx, rfl⟩
    have hy_le : f y ≤ sSup (f '' U) := le_csSup hbdd_above ⟨y, hy, rfl⟩
    have hx_ge : sInf (f '' U) ≤ f x := csInf_le hbdd_below ⟨x, hx, rfl⟩
    have hy_ge : sInf (f '' U) ≤ f y := csInf_le hbdd_below ⟨y, hy, rfl⟩
    rw [setOscillation_def, abs_le]
    constructor <;> linarith
  refine le_antisymm hle ?_
  have hne_top : Metric.ediam (f '' U) ≠ ⊤ :=
    (hle.trans_lt ENNReal.ofReal_lt_top).ne
  rw [← ENNReal.ofReal_toReal hne_top]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [setOscillation_eq_sSup_dist hU hbdd_below hbdd_above]
  obtain ⟨x₀, hx₀⟩ := hU
  refine csSup_le ⟨|f x₀ - f x₀|, ⟨(x₀, x₀), ⟨hx₀, hx₀⟩, rfl⟩⟩ ?_
  rintro _ ⟨⟨x, y⟩, ⟨hx, hy⟩, rfl⟩
  have hedist : edist (f x) (f y) ≤ Metric.ediam (f '' U) :=
    Metric.edist_le_ediam_of_mem ⟨x, hx, rfl⟩ ⟨y, hy, rfl⟩
  rw [edist_dist, Real.dist_eq] at hedist
  exact (ENNReal.ofReal_le_iff_le_toReal hne_top).mp hedist

/-- Oscillation of `f : X → ℝ` at `x : X`, defined as the infimum of `setOscillation f (ball x ε)`
over positive radii `ε` on which `f` is bounded below and above. -/
@[expose] noncomputable def pointOscillation {X : Type*} [MetricSpace X] (f : X → ℝ) (x : X) : ℝ :=
  ⨅ ε : {r : ℝ // 0 < r ∧ BddBelow (f '' Metric.ball x r) ∧ BddAbove (f '' Metric.ball x r)},
    setOscillation f (Metric.ball x ε.1)

lemma pointOscillation_def {X : Type*} [MetricSpace X] (f : X → ℝ) (x : X) :
    pointOscillation f x =
      ⨅ ε : {r : ℝ // 0 < r ∧ BddBelow (f '' Metric.ball x r) ∧ BddAbove (f '' Metric.ball x r)},
        setOscillation f (Metric.ball x ε.1) :=
  rfl

private lemma pointOscillation_nonneg {X : Type*} [MetricSpace X] {f : X → ℝ} {x : X}
    (hbdd : ∃ δ > 0, BddBelow (f '' Metric.ball x δ) ∧ BddAbove (f '' Metric.ball x δ)) :
    0 ≤ pointOscillation f x := by
  obtain ⟨δ, hδ, hlo, hhi⟩ := hbdd
  have : Nonempty {r : ℝ // 0 < r ∧ BddBelow (f '' Metric.ball x r) ∧
      BddAbove (f '' Metric.ball x r)} := ⟨⟨δ, hδ, hlo, hhi⟩⟩
  rw [pointOscillation_def]
  exact le_ciInf fun ε ↦ setOscillation_nonneg ⟨x, Metric.mem_ball_self ε.2.1⟩ ε.2.2.1 ε.2.2.2

private lemma pointOscillation_le_of_mem {X : Type*} [MetricSpace X] {f : X → ℝ} {x : X}
    {ε : ℝ} (hε : 0 < ε) (hlo : BddBelow (f '' Metric.ball x ε))
    (hhi : BddAbove (f '' Metric.ball x ε)) :
    pointOscillation f x ≤ setOscillation f (Metric.ball x ε) := by
  rw [pointOscillation_def]
  refine ciInf_le
    (f := fun r : {r : ℝ // 0 < r ∧ BddBelow (f '' Metric.ball x r) ∧
      BddAbove (f '' Metric.ball x r)} ↦ setOscillation f (Metric.ball x r.1))
    ⟨0, ?_⟩ ⟨ε, hε, hlo, hhi⟩
  rintro _ ⟨r, rfl⟩
  exact setOscillation_nonneg ⟨x, Metric.mem_ball_self r.2.1⟩ r.2.2.1 r.2.2.2

/-- Right-hand limit formula: `ω_f(B_ε(x)) → ω_f(x)` as `ε → 0⁺` whenever `f` is bounded on some
open ball around `x`. -/
theorem tendsto_setOscillation_nhdsGT {X : Type*} [MetricSpace X] {f : X → ℝ} {x : X}
    (hbdd : ∃ δ > 0, BddBelow (f '' Metric.ball x δ) ∧ BddAbove (f '' Metric.ball x δ)) :
    Filter.Tendsto (fun ε : ℝ ↦ setOscillation f (Metric.ball x ε)) (𝓝[>] 0)
      (𝓝 (pointOscillation f x)) := by
  obtain ⟨δ, hδ, hlo, hhi⟩ := hbdd
  have : Nonempty {r : ℝ // 0 < r ∧ BddBelow (f '' Metric.ball x r) ∧
      BddAbove (f '' Metric.ball x r)} := ⟨⟨δ, hδ, hlo, hhi⟩⟩
  rw [tendsto_order]
  refine ⟨fun a ha ↦ ?_, fun b hb ↦ ?_⟩
  · filter_upwards [Ioo_mem_nhdsGT hδ] with ε hε
    have hsub : Metric.ball x ε ⊆ Metric.ball x δ := Metric.ball_subset_ball hε.2.le
    exact ha.trans_le (pointOscillation_le_of_mem hε.1 (hlo.mono (Set.image_mono hsub))
      (hhi.mono (Set.image_mono hsub)))
  · rw [pointOscillation_def] at hb
    obtain ⟨ε₀, hε₀⟩ := exists_lt_of_ciInf_lt hb
    filter_upwards [Ioo_mem_nhdsGT (lt_min ε₀.2.1 hδ)] with ε hε
    have hsub : Metric.ball x ε ⊆ Metric.ball x ε₀.1 :=
      Metric.ball_subset_ball (hε.2.trans_le (min_le_left _ _)).le
    exact (setOscillation_mono ⟨x, Metric.mem_ball_self hε.1⟩ hsub ε₀.2.2.1 ε₀.2.2.2).trans_lt hε₀

/-- Bridge between real-valued `pointOscillation` and Mathlib's `ENNReal`-valued `oscillation`:
whenever `f` is bounded on some ball around `x`, `ENNReal.ofReal (pointOscillation f x)` equals
`oscillation f x`. -/
theorem ofReal_pointOscillation_eq_oscillation {X : Type*} [MetricSpace X] {f : X → ℝ} {x : X}
    (hbdd : ∃ δ > 0, BddBelow (f '' Metric.ball x δ) ∧ BddAbove (f '' Metric.ball x δ)) :
    ENNReal.ofReal (pointOscillation f x) = oscillation f x := by
  obtain ⟨δ, hδ, hlo, hhi⟩ := hbdd
  let I := {r : ℝ // 0 < r ∧ BddBelow (f '' Metric.ball x r) ∧ BddAbove (f '' Metric.ball x r)}
  have hne : Nonempty I := ⟨⟨δ, hδ, hlo, hhi⟩⟩
  refine le_antisymm ?_ ?_
  · rw [oscillation]
    refine le_iInf₂ fun S hS ↦ ?_
    obtain ⟨r, hr, hrS⟩ := Metric.mem_nhds_iff.mp (Filter.mem_map.mp hS)
    let ε := min r δ
    have hε : 0 < ε := lt_min hr hδ
    have hsub_δ : Metric.ball x ε ⊆ Metric.ball x δ := Metric.ball_subset_ball (min_le_right _ _)
    have hlo_ε : BddBelow (f '' Metric.ball x ε) := hlo.mono (Set.image_mono hsub_δ)
    have hhi_ε : BddAbove (f '' Metric.ball x ε) := hhi.mono (Set.image_mono hsub_δ)
    have himg_sub : f '' Metric.ball x ε ⊆ S :=
      Set.image_subset_iff.mpr ((Metric.ball_subset_ball (min_le_left _ _)).trans hrS)
    calc
      ENNReal.ofReal (pointOscillation f x)
        ≤ ENNReal.ofReal (setOscillation f (Metric.ball x ε)) :=
          ENNReal.ofReal_le_ofReal (pointOscillation_le_of_mem hε hlo_ε hhi_ε)
      _ = Metric.ediam (f '' Metric.ball x ε) :=
          (ediam_image_eq_ofReal_setOscillation ⟨x, Metric.mem_ball_self hε⟩ hlo_ε hhi_ε).symm
      _ ≤ Metric.ediam S := Metric.ediam_mono himg_sub
  · have hosc_le : ∀ ε : I,
        oscillation f x ≤ ENNReal.ofReal (setOscillation f (Metric.ball x ε.1)) :=
      fun ε ↦ by
        rw [← ediam_image_eq_ofReal_setOscillation ⟨x, Metric.mem_ball_self ε.2.1⟩ ε.2.2.1 ε.2.2.2,
          oscillation]
        exact iInf₂_le (f '' Metric.ball x ε.1)
          (Filter.image_mem_map (Metric.ball_mem_nhds x ε.2.1))
    have hne_top : oscillation f x ≠ ⊤ :=
      ((hosc_le ⟨δ, hδ, hlo, hhi⟩).trans_lt ENNReal.ofReal_lt_top).ne
    rw [← ENNReal.ofReal_toReal hne_top]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [pointOscillation_def]
    exact le_ciInf fun ε ↦ (ENNReal.toReal_le_of_le_ofReal
      (setOscillation_nonneg ⟨x, Metric.mem_ball_self ε.2.1⟩ ε.2.2.1 ε.2.2.2) (hosc_le ε))

/-- A locally bounded real-valued function on a metric space is continuous at `x` if and only if
its oscillation at `x` vanishes. -/
theorem continuousAt_iff_pointOscillation_eq_zero {X : Type*} [MetricSpace X] {f : X → ℝ} {x : X}
    (hbdd : ∃ δ > 0, BddBelow (f '' Metric.ball x δ) ∧ BddAbove (f '' Metric.ball x δ)) :
    ContinuousAt f x ↔ pointOscillation f x = 0 := by
  rw [← Oscillation.eq_zero_iff_continuousAt, ← ofReal_pointOscillation_eq_oscillation hbdd,
    ENNReal.ofReal_eq_zero]
  exact ⟨fun h ↦ le_antisymm h (pointOscillation_nonneg hbdd), fun h ↦ h.le⟩

/-! ### Discontinuity Set and Riemann Integrability of Bounded RFFs -/

/-- Zero-extension of `g ∈ B(I)` from `P.baseInterval` to `ℝ`. -/
@[expose] noncomputable def extBoundedOnInterval {N : ℕ} {P : RecurrentPartition N}
    (g : BoundedOnInterval P) (x : ℝ) : ℝ := by
  classical
  exact if hx : x ∈ P.baseInterval then evalBounded g ⟨x, hx⟩ else 0

@[simp]
lemma extBoundedOnInterval_of_mem {N : ℕ} {P : RecurrentPartition N}
    (g : BoundedOnInterval P) {x : ℝ} (hx : x ∈ P.baseInterval) :
    extBoundedOnInterval g x = evalBounded g ⟨x, hx⟩ := by
  classical
  dsimp [extBoundedOnInterval]
  split_ifs
  rfl

@[simp]
lemma extBoundedOnInterval_of_notMem {N : ℕ} {P : RecurrentPartition N}
    (g : BoundedOnInterval P) {x : ℝ} (hx : x ∉ P.baseInterval) :
    extBoundedOnInterval g x = 0 := by
  classical
  dsimp [extBoundedOnInterval]
  split_ifs
  rfl

/-- Zero-extension of the bounded recurrent fractal function `boundedRFF hα hq` to `ℝ`. -/
@[expose] noncomputable def extBoundedRFF {N : ℕ} {P : RecurrentPartition N} {α : Fin N → ℝ}
    {q : ∀ i : Fin N, P.recurrentDomain i → ℝ} (hα : ∀ i : Fin N, |α i| < 1)
    (hq : ∃ C : ℝ, ∀ (i : Fin N) (t : P.recurrentDomain i), |q i t| ≤ C) (x : ℝ) : ℝ :=
  extBoundedOnInterval (boundedRFF hα hq) x

lemma extBoundedRFF_def {N : ℕ} {P : RecurrentPartition N} {α : Fin N → ℝ}
    {q : ∀ i : Fin N, P.recurrentDomain i → ℝ} (hα : ∀ i : Fin N, |α i| < 1)
    (hq : ∃ C : ℝ, ∀ (i : Fin N) (t : P.recurrentDomain i), |q i t| ≤ C) :
    extBoundedRFF hα hq = extBoundedOnInterval (boundedRFF hα hq) :=
  rfl

@[simp]
lemma extBoundedRFF_of_mem {N : ℕ} {P : RecurrentPartition N} {α : Fin N → ℝ}
    {q : ∀ i : Fin N, P.recurrentDomain i → ℝ} (hα : ∀ i : Fin N, |α i| < 1)
    (hq : ∃ C : ℝ, ∀ (i : Fin N) (t : P.recurrentDomain i), |q i t| ≤ C)
    {x : ℝ} (hx : x ∈ P.baseInterval) :
    extBoundedRFF hα hq x = evalBounded (boundedRFF hα hq) ⟨x, hx⟩ :=
  extBoundedOnInterval_of_mem _ hx

@[simp]
lemma extBoundedRFF_of_notMem {N : ℕ} {P : RecurrentPartition N} {α : Fin N → ℝ}
    {q : ∀ i : Fin N, P.recurrentDomain i → ℝ} (hα : ∀ i : Fin N, |α i| < 1)
    (hq : ∃ C : ℝ, ∀ (i : Fin N) (t : P.recurrentDomain i), |q i t| ≤ C)
    {x : ℝ} (hx : x ∉ P.baseInterval) :
    extBoundedRFF hα hq x = 0 :=
  extBoundedOnInterval_of_notMem _ hx

/-- Continuity of each `q_i` on the compact recurrent domain `J_i` yields a uniform bound. -/
lemma exists_bound_of_continuous {N : ℕ} (P : RecurrentPartition N)
    (q : ∀ i : Fin N, P.recurrentDomain i → ℝ) (hq_cont : ∀ i : Fin N, Continuous (q i)) :
    ∃ C : ℝ, ∀ (i : Fin N) (t : P.recurrentDomain i), |q i t| ≤ C := by
  have hi_bdd : ∀ i : Fin N, ∃ Cᵢ : ℝ, ∀ t : P.recurrentDomain i, |q i t| ≤ Cᵢ := fun i ↦ by
    obtain ⟨Cᵢ, hCᵢ⟩ := isCompact_univ.exists_bound_of_continuousOn (hq_cont i).continuousOn
    exact ⟨Cᵢ, fun t ↦ by simpa [Real.norm_eq_abs] using hCᵢ t (Set.mem_univ t)⟩
  exact ⟨Finset.univ.sup' (Finset.univ_nonempty_iff.mpr ⟨⟨0, P.pos⟩⟩) fun i ↦ (hi_bdd i).choose,
    fun i t ↦ ((hi_bdd i).choose_spec t).trans
      (Finset.le_sup' (fun j ↦ (hi_bdd j).choose) (Finset.mem_univ i))⟩

private noncomputable def prefractalIterate {N : ℕ} {P : RecurrentPartition N} (α : Fin N → ℝ)
    {q : ∀ i : Fin N, P.recurrentDomain i → ℝ}
    (hq : ∃ C : ℝ, ∀ (i : Fin N) (t : P.recurrentDomain i), |q i t| ≤ C) :
    ℕ → BoundedOnInterval P
  | 0 => mkBoundedOfBound (fun _ ↦ 1) 1 (fun _ ↦ by norm_num)
  | n + 1 => boundedRB P α q hq (prefractalIterate α hq n)

private lemma norm_boundedRFF_sub_prefractalIterate_le {N : ℕ} {P : RecurrentPartition N}
    {α : Fin N → ℝ} {q : ∀ i : Fin N, P.recurrentDomain i → ℝ} (hα : ∀ i : Fin N, |α i| < 1)
    (hq : ∃ C : ℝ, ∀ (i : Fin N) (t : P.recurrentDomain i), |q i t| ≤ C) (n : ℕ) :
    ‖boundedRFF hα hq - prefractalIterate α hq n‖ ≤
      (alphaInf P α) ^ n * ‖boundedRFF hα hq - prefractalIterate α hq 0‖ := by
  induction n with
  | zero => simp
  | succ k ih =>
    have hstep : ‖boundedRFF hα hq - prefractalIterate α hq (k + 1)‖ ≤
        alphaInf P α * ‖boundedRFF hα hq - prefractalIterate α hq k‖ := by
      have hfix : boundedRFF hα hq - prefractalIterate α hq (k + 1) =
          boundedRB P α q hq (boundedRFF hα hq) -
            boundedRB P α q hq (prefractalIterate α hq k) := by
        rw [boundedRFF_isFixedPt]; rfl
      rw [hfix]
      simpa [dist_eq_norm, coe_alphaInfNNReal] using
        (boundedRB_contractingWith hα hq).2.dist_le_mul
          (boundedRFF hα hq) (prefractalIterate α hq k)
    calc
      ‖boundedRFF hα hq - prefractalIterate α hq (k + 1)‖
        ≤ alphaInf P α * ‖boundedRFF hα hq - prefractalIterate α hq k‖ := hstep
      _ ≤ alphaInf P α * ((alphaInf P α) ^ k * ‖boundedRFF hα hq - prefractalIterate α hq 0‖) :=
          mul_le_mul_of_nonneg_left ih (alphaInf_nonneg P α)
      _ = (alphaInf P α) ^ (k + 1) * ‖boundedRFF hα hq - prefractalIterate α hq 0‖ := by
          rw [pow_succ']; ring

private lemma finite_discontinuitySet_prefractalIterate {N : ℕ} {P : RecurrentPartition N}
    (α : Fin N → ℝ) {q : ∀ i : Fin N, P.recurrentDomain i → ℝ}
    (hq : ∃ C : ℝ, ∀ (i : Fin N) (t : P.recurrentDomain i), |q i t| ≤ C)
    (hq_cont : ∀ i : Fin N, Continuous (q i)) (n : ℕ) :
    {x : P.baseInterval |
      ¬ ContinuousWithinAt (extBoundedOnInterval (prefractalIterate α hq n))
        P.baseInterval x.1}.Finite := by
  induction n with
  | zero =>
    have hemp : {x : P.baseInterval |
        ¬ ContinuousWithinAt (extBoundedOnInterval (prefractalIterate α hq 0))
          P.baseInterval x.1} = ∅ := by
      ext x
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_not]
      refine (continuousWithinAt_const (b := (1 : ℝ))).congr (fun y hy ↦ ?_) ?_
      · rw [extBoundedOnInterval_of_mem _ hy]; rfl
      · rw [extBoundedOnInterval_of_mem _ x.2]; rfl
    rw [hemp]
    exact Set.finite_empty
  | succ k ih =>
    let Dk : Set P.baseInterval := {x : P.baseInterval |
      ¬ ContinuousWithinAt (extBoundedOnInterval (prefractalIterate α hq k)) P.baseInterval x.1}
    let K : Set P.baseInterval :=
      Set.range fun j : Fin (N + 1) ↦ (⟨P.knot j, P.knot_mem_baseInterval j⟩ : P.baseInterval)
    have hsub : {x : P.baseInterval |
        ¬ ContinuousWithinAt (extBoundedOnInterval (prefractalIterate α hq (k + 1)))
          P.baseInterval x.1} ⊆
        K ∪ ⋃ i : Fin N, Subtype.val ⁻¹' (P.domainMap i '' (Subtype.val '' Dk)) := by
      intro x hx
      by_contra hnot
      rw [Set.mem_union, Set.mem_iUnion, not_or] at hnot
      push Not at hnot
      obtain ⟨hxK, hx_img⟩ := hnot
      let i := P.branchIndex x.2
      have hx_half : x.1 ∈ P.halfOpenSubInterval i := P.mem_halfOpenSubInterval_branchIndex x.2
      have hx_sub : x.1 ∈ P.subInterval i := P.halfOpenSubInterval_subset_subInterval i hx_half
      rw [P.subInterval_def, Set.mem_Icc] at hx_sub
      have hx_ne_left : x.1 ≠ P.knot i.castSucc := fun h ↦
        hxK ⟨i.castSucc, Subtype.ext h.symm⟩
      have hx_ne_right : x.1 ≠ P.knot i.succ := fun h ↦
        hxK ⟨i.succ, Subtype.ext h.symm⟩
      let U : Set ℝ := Set.Ioo (P.knot i.castSucc) (P.knot i.succ)
      have hxU : x.1 ∈ U :=
        ⟨lt_of_le_of_ne hx_sub.1 hx_ne_left.symm, lt_of_le_of_ne hx_sub.2 hx_ne_right⟩
      have hU_half : U ⊆ P.halfOpenSubInterval i := by
        intro y hy
        rw [P.halfOpenSubInterval_def]
        split_ifs
        · exact Set.Ioo_subset_Ico_self hy
        · exact Set.Ioo_subset_Icc_self hy
      have hU_base : U ⊆ P.baseInterval :=
        hU_half.trans (P.halfOpenSubInterval_subset_baseInterval i)
      let clamp : ℝ → P.recurrentDomain i := fun y ↦
        ⟨max (P.knot (P.domLeft i)) (min (P.domainMapInv i y) (P.knot (P.domRight i))), by
          rw [P.recurrentDomain_def, Set.mem_Icc]
          have hdom_le : P.knot (P.domLeft i) ≤ P.knot (P.domRight i) :=
            P.strictMono_knot.monotone (P.dom_lt i).le
          exact ⟨le_max_left _ _, max_le hdom_le (min_le_right _ _)⟩⟩
      have hclamp_cont : Continuous clamp := by
        refine Continuous.subtype_mk ?_ _
        fun_prop
      have hclamp_eq : ∀ y ∈ U, (clamp y).1 = P.domainMapInv i y := by
        intro y hy
        have ht_dom : P.domainMapInv i y ∈ P.recurrentDomain i :=
          P.mapsTo_domainMapInv i (Set.Ioo_subset_Icc_self hy)
        rw [P.recurrentDomain_def, Set.mem_Icc] at ht_dom
        dsimp only [clamp]
        rw [min_eq_left ht_dom.2, max_eq_right ht_dom.1]
      let t₀ : P.baseInterval := ⟨P.domainMapInv i x.1, P.recurrentDomain_subset_baseInterval i
        (P.mapsTo_domainMapInv i (Set.Ioo_subset_Icc_self hxU))⟩
      have ht₀_not : t₀ ∉ Dk := by
        intro ht₀_mem
        apply hx_img i
        exact ⟨t₀.1, ⟨t₀, ht₀_mem, rfl⟩, P.domainMap_domainMapInv i x.1⟩
      have ht₀_cont : ContinuousWithinAt (extBoundedOnInterval (prefractalIterate α hq k))
          P.baseInterval (P.domainMapInv i x.1) := by
        simpa [Dk, t₀] using ht₀_not
      have hmaps : Set.MapsTo (P.domainMapInv i) U P.baseInterval := fun y hy ↦
        P.recurrentDomain_subset_baseInterval i
          (P.mapsTo_domainMapInv i (Set.Ioo_subset_Icc_self hy))
      have hcomp_cont : ContinuousWithinAt
          (fun y ↦ extBoundedOnInterval (prefractalIterate α hq k) (P.domainMapInv i y)) U x.1 :=
        ht₀_cont.comp (P.continuous_domainMapInv i).continuousAt.continuousWithinAt hmaps
      have hq_cont_at : ContinuousWithinAt (fun y ↦ q i (clamp y)) U x.1 :=
        ((hq_cont i).comp hclamp_cont).continuousAt.continuousWithinAt
      have hsum_cont : ContinuousWithinAt
          (fun y ↦ α i * extBoundedOnInterval (prefractalIterate α hq k) (P.domainMapInv i y) +
            q i (clamp y)) U x.1 :=
        (continuousWithinAt_const.mul hcomp_cont).add hq_cont_at
      have heq_on : Set.EqOn
          (fun y ↦ α i * extBoundedOnInterval (prefractalIterate α hq k) (P.domainMapInv i y) +
            q i (clamp y))
          (extBoundedOnInterval (prefractalIterate α hq (k + 1))) U := by
        intro y hy
        have hy_half : y ∈ P.halfOpenSubInterval i := hU_half hy
        have hy_base : y ∈ P.baseInterval := hU_base hy
        rw [extBoundedOnInterval_of_mem _ hy_base]
        dsimp only [prefractalIterate]
        rw [evalBounded_boundedRB_of_mem P α q hq (prefractalIterate α hq k) hy_half]
        have ht_base : P.domainMapInv i y ∈ P.baseInterval := hmaps hy
        rw [extBoundedOnInterval_of_mem _ ht_base]
        congr 1
        exact congrArg (q i) (Subtype.ext (hclamp_eq y hy))
      have hU_cont : ContinuousWithinAt
          (extBoundedOnInterval (prefractalIterate α hq (k + 1))) U x.1 :=
        hsum_cont.congr (fun y hy ↦ (heq_on hy).symm) (heq_on hxU).symm
      have hat : ContinuousAt (extBoundedOnInterval (prefractalIterate α hq (k + 1))) x.1 :=
        hU_cont.continuousAt (isOpen_Ioo.mem_nhds hxU)
      exact hx hat.continuousWithinAt
    refine ((Set.finite_range _).union (Set.finite_iUnion fun i ↦ ?_)).subset hsub
    exact Set.Finite.preimage Subtype.val_injective.injOn ((ih.image _).image _)

/-- When each `q_i` is continuous on `J_i`, the set of points in `I = [x_0, x_N]` where `f` fails
to be continuous within `I` is at most countable. -/
theorem countable_discontinuitySetInBase {N : ℕ} {P : RecurrentPartition N} {α : Fin N → ℝ}
    {q : ∀ i : Fin N, P.recurrentDomain i → ℝ} (hα : ∀ i : Fin N, |α i| < 1)
    (hq_cont : ∀ i : Fin N, Continuous (q i)) :
    {x : P.baseInterval |
      ¬ ContinuousWithinAt (extBoundedRFF hα (exists_bound_of_continuous P q hq_cont))
        P.baseInterval x.1}.Countable := by
  let hq := exists_bound_of_continuous P q hq_cont
  let D : Set P.baseInterval := ⋃ n : ℕ, {x : P.baseInterval |
    ¬ ContinuousWithinAt (extBoundedOnInterval (prefractalIterate α hq n)) P.baseInterval x.1}
  have hD_count : D.Countable :=
    Set.countable_iUnion fun n ↦
      (finite_discontinuitySet_prefractalIterate α hq hq_cont n).countable
  refine hD_count.mono fun x hx ↦ ?_
  by_contra hxD
  rw [Set.mem_iUnion] at hxD
  push Not at hxD
  let fSub : P.baseInterval → ℝ := fun y ↦ evalBounded (boundedRFF hα hq) y
  let gSub : ℕ → P.baseInterval → ℝ := fun n y ↦ evalBounded (prefractalIterate α hq n) y
  have hf_bdd : ∀ y : P.baseInterval, |fSub y| ≤ ‖boundedRFF hα hq‖ := abs_evalBounded_le _
  have hf_ball_bdd : ∀ r > 0,
      BddBelow (fSub '' Metric.ball x r) ∧ BddAbove (fSub '' Metric.ball x r) :=
    fun _ _ ↦ ⟨⟨-‖boundedRFF hα hq‖, by
        rintro _ ⟨y, _, rfl⟩; exact (abs_le.mp (hf_bdd y)).1⟩,
      ⟨‖boundedRFF hα hq‖, by rintro _ ⟨y, _, rfl⟩; exact (abs_le.mp (hf_bdd y)).2⟩⟩
  have hg_ball_bdd : ∀ (n : ℕ) (r : ℝ), 0 < r →
      BddBelow (gSub n '' Metric.ball x r) ∧ BddAbove (gSub n '' Metric.ball x r) :=
    fun n _ _ ↦ ⟨⟨-‖prefractalIterate α hq n‖, by
        rintro _ ⟨y, _, rfl⟩; exact (abs_le.mp (abs_evalBounded_le _ y)).1⟩,
      ⟨‖prefractalIterate α hq n‖, by
        rintro _ ⟨y, _, rfl⟩; exact (abs_le.mp (abs_evalBounded_le _ y)).2⟩⟩
  have hg_osc_zero : ∀ n : ℕ, pointOscillation (gSub n) x = 0 := fun n ↦ by
    have hcont_within : ContinuousWithinAt (extBoundedOnInterval (prefractalIterate α hq n))
        P.baseInterval x.1 := by
      simpa using hxD n
    have hcont_at : ContinuousAt (gSub n) x := by
      have heq : P.baseInterval.domRestrict (extBoundedOnInterval (prefractalIterate α hq n)) =
          gSub n := by
        ext y; exact extBoundedOnInterval_of_mem _ y.2
      rwa [continuousWithinAt_iff_continuousAt_domRestrict _ x.2, heq] at hcont_within
    exact (continuousAt_iff_pointOscillation_eq_zero
      ⟨1, zero_lt_one, hg_ball_bdd n 1 zero_lt_one⟩).mp hcont_at
  have hf_osc_le : ∀ n : ℕ,
      pointOscillation fSub x ≤ 2 * ‖boundedRFF hα hq - prefractalIterate α hq n‖ := fun n ↦ by
    have hle_sum : pointOscillation fSub x ≤
        2 * ‖boundedRFF hα hq - prefractalIterate α hq n‖ + pointOscillation (gSub n) x := by
      rw [← sub_le_iff_le_add']
      let I := {r : ℝ //
        0 < r ∧ BddBelow (gSub n '' Metric.ball x r) ∧ BddAbove (gSub n '' Metric.ball x r)}
      have hne_g : Nonempty I := ⟨⟨1, zero_lt_one, hg_ball_bdd n 1 zero_lt_one⟩⟩
      rw [pointOscillation_def (f := gSub n)]
      refine le_ciInf (α := ℝ) (ι := I) fun ε ↦ ?_
      rw [sub_le_iff_le_add']
      have hfb := hf_ball_bdd ε.1 ε.2.1
      have hset_le : setOscillation fSub (Metric.ball x ε.1) ≤
          2 * ‖boundedRFF hα hq - prefractalIterate α hq n‖ +
            setOscillation (gSub n) (Metric.ball x ε.1) := by
        rw [setOscillation_eq_sSup_dist ⟨x, Metric.mem_ball_self ε.2.1⟩ hfb.1 hfb.2,
          setOscillation_eq_sSup_dist ⟨x, Metric.mem_ball_self ε.2.1⟩ ε.2.2.1 ε.2.2.2]
        refine csSup_le ⟨|fSub x - fSub x|, ⟨(x, x), ⟨Metric.mem_ball_self ε.2.1,
          Metric.mem_ball_self ε.2.1⟩, rfl⟩⟩ ?_
        rintro _ ⟨⟨u, v⟩, ⟨hu, hv⟩, rfl⟩
        obtain ⟨a, ha⟩ := ε.2.2.1
        obtain ⟨b, hb⟩ := ε.2.2.2
        have hDg_bdd : BddAbove ((fun p : P.baseInterval × P.baseInterval ↦
            |gSub n p.1 - gSub n p.2|) '' (Metric.ball x ε.1 ×ˢ Metric.ball x ε.1)) := by
          refine ⟨b - a, ?_⟩
          rintro _ ⟨⟨u', v'⟩, ⟨hu', hv'⟩, rfl⟩
          have hu_lo : a ≤ gSub n u' := ha ⟨u', hu', rfl⟩
          have hu_hi : gSub n u' ≤ b := hb ⟨u', hu', rfl⟩
          have hv_lo : a ≤ gSub n v' := ha ⟨v', hv', rfl⟩
          have hv_hi : gSub n v' ≤ b := hb ⟨v', hv', rfl⟩
          rw [abs_le]; constructor <;> linarith
        have h1 : |fSub u - gSub n u| ≤ ‖boundedRFF hα hq - prefractalIterate α hq n‖ :=
          abs_evalBounded_le (boundedRFF hα hq - prefractalIterate α hq n) u
        have h2 : |gSub n v - fSub v| ≤ ‖boundedRFF hα hq - prefractalIterate α hq n‖ := by
          rw [abs_sub_comm]
          exact abs_evalBounded_le (boundedRFF hα hq - prefractalIterate α hq n) v
        have h3 : |gSub n u - gSub n v| ≤ sSup ((fun p : P.baseInterval × P.baseInterval ↦
            |gSub n p.1 - gSub n p.2|) '' (Metric.ball x ε.1 ×ˢ Metric.ball x ε.1)) :=
          le_csSup hDg_bdd ⟨(u, v), ⟨hu, hv⟩, rfl⟩
        calc
          |fSub u - fSub v|
            = |(fSub u - gSub n u) + ((gSub n u - gSub n v) + (gSub n v - fSub v))| := by
              ring_nf
          _ ≤ |fSub u - gSub n u| + |(gSub n u - gSub n v) + (gSub n v - fSub v)| :=
              abs_add_le _ _
          _ ≤ |fSub u - gSub n u| + (|gSub n u - gSub n v| + |gSub n v - fSub v|) :=
              add_le_add le_rfl (abs_add_le _ _)
          _ ≤ 2 * ‖boundedRFF hα hq - prefractalIterate α hq n‖ +
                sSup ((fun p : P.baseInterval × P.baseInterval ↦ |gSub n p.1 - gSub n p.2|) ''
                  (Metric.ball x ε.1 ×ˢ Metric.ball x ε.1)) := by
              linarith
      exact (pointOscillation_le_of_mem ε.2.1 hfb.1 hfb.2).trans hset_le
    rwa [hg_osc_zero n, add_zero] at hle_sum
  have hf_osc_zero : pointOscillation fSub x = 0 := by
    refine le_antisymm ?_ (pointOscillation_nonneg ⟨1, zero_lt_one, hf_ball_bdd 1 zero_lt_one⟩)
    have htend : Filter.Tendsto
        (fun n : ℕ ↦ 2 * ((alphaInf P α) ^ n * ‖boundedRFF hα hq - prefractalIterate α hq 0‖))
        Filter.atTop (𝓝 0) := by
      simpa using ((tendsto_pow_atTop_nhds_zero_of_lt_one (alphaInf_nonneg P α)
        (alphaInf_lt_one P hα)).mul_const _).const_mul 2
    exact ge_of_tendsto htend (Filter.Eventually.of_forall fun n ↦
      (hf_osc_le n).trans (mul_le_mul_of_nonneg_left
        (norm_boundedRFF_sub_prefractalIterate_le hα hq n) (by norm_num)))
  have hf_cont_at : ContinuousAt fSub x :=
    (continuousAt_iff_pointOscillation_eq_zero
      ⟨1, zero_lt_one, hf_ball_bdd 1 zero_lt_one⟩).mpr hf_osc_zero
  have heq_f : P.baseInterval.domRestrict (extBoundedRFF hα hq) = fSub := by
    ext y; exact extBoundedRFF_of_mem hα hq y.2
  have hnot_cont : ¬ ContinuousWithinAt (extBoundedRFF hα hq) P.baseInterval x.1 := hx
  rw [continuousWithinAt_iff_continuousAt_domRestrict _ x.2, heq_f] at hnot_cont
  exact hnot_cont hf_cont_at

/-- When each `q_i` is continuous on `J_i`, the set of discontinuity points of the zero-extended
bounded recurrent fractal function on all of `ℝ` is at most countable. -/
theorem countable_not_continuousAt_extBoundedRFF {N : ℕ} {P : RecurrentPartition N}
    {α : Fin N → ℝ} {q : ∀ i : Fin N, P.recurrentDomain i → ℝ}
    (hα : ∀ i : Fin N, |α i| < 1) (hq_cont : ∀ i : Fin N, Continuous (q i)) :
    {x : ℝ |
      ¬ ContinuousAt (extBoundedRFF hα (exists_bound_of_continuous P q hq_cont)) x}.Countable := by
  let hq := exists_bound_of_continuous P q hq_cont
  have hcount : ({P.knot 0, P.knot (Fin.last N)} ∪
      Subtype.val '' {y : P.baseInterval |
        ¬ ContinuousWithinAt (extBoundedRFF hα hq) P.baseInterval y.1}).Countable :=
    ((Set.countable_singleton _).insert _).union
      ((countable_discontinuitySetInBase hα hq_cont).image Subtype.val)
  refine hcount.mono fun x hx ↦ ?_
  by_cases hx_base : x ∈ P.baseInterval
  · by_cases hx0 : x = P.knot 0
    · exact Set.mem_union_left _ (Set.mem_insert_iff.mpr (Or.inl hx0))
    · by_cases hxN : x = P.knot (Fin.last N)
      · exact Set.mem_union_left _ (Set.mem_insert_iff.mpr (Or.inr (Set.mem_singleton_iff.mpr hxN)))
      · refine Set.mem_union_right _ ⟨⟨x, hx_base⟩, ?_, rfl⟩
        have hx_sub := hx_base
        rw [P.baseInterval_def, Set.mem_Icc] at hx_sub
        have hx_ioo : x ∈ Set.Ioo (P.knot 0) (P.knot (Fin.last N)) :=
          ⟨lt_of_le_of_ne hx_sub.1 (Ne.symm hx0), lt_of_le_of_ne hx_sub.2 hxN⟩
        have hnhds : P.baseInterval ∈ 𝓝 x :=
          Filter.mem_of_superset (isOpen_Ioo.mem_nhds hx_ioo)
            (by rw [P.baseInterval_def]; exact Set.Ioo_subset_Icc_self)
        change ¬ ContinuousWithinAt (extBoundedRFF hα hq) P.baseInterval x
        rwa [continuousWithinAt_iff_continuousAt hnhds]
  · exfalso
    apply hx
    have hopen : IsOpen (P.baseInterval)ᶜ := by
      rw [P.baseInterval_def]
      exact isClosed_Icc.isOpen_compl
    refine (continuousAt_const (y := (0 : ℝ))).congr ?_
    filter_upwards [hopen.mem_nhds hx_base] with y hy
    exact (extBoundedRFF_of_notMem hα hq hy).symm

/-- The discontinuity set of `f` in `I = [x_0, x_N]` has Lebesgue measure zero. -/
theorem volume_discontinuitySet_eq_zero {N : ℕ} {P : RecurrentPartition N} {α : Fin N → ℝ}
    {q : ∀ i : Fin N, P.recurrentDomain i → ℝ} (hα : ∀ i : Fin N, |α i| < 1)
    (hq_cont : ∀ i : Fin N, Continuous (q i)) :
    volume {x ∈ P.baseInterval |
      ¬ ContinuousWithinAt (extBoundedRFF hα (exists_bound_of_continuous P q hq_cont))
        P.baseInterval x} = 0 := by
  let hq := exists_bound_of_continuous P q hq_cont
  have heq : {x ∈ P.baseInterval | ¬ ContinuousWithinAt (extBoundedRFF hα hq) P.baseInterval x} =
      Subtype.val '' {x : P.baseInterval |
        ¬ ContinuousWithinAt (extBoundedRFF hα hq) P.baseInterval x.1} := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_image, Subtype.exists, exists_and_right, exists_eq_right]
    exact ⟨fun ⟨hx, h⟩ ↦ ⟨hx, h⟩, fun ⟨hx, h⟩ ↦ ⟨hx, h⟩⟩
  rw [heq]
  exact ((countable_discontinuitySetInBase hα hq_cont).image Subtype.val).measure_zero volume

/-- When each `q_i` is continuous on `J_i`, the bounded recurrent fractal function is Riemann
integrable on `[x_0, x_N]`. -/
theorem boundedRFF_isRiemannIntegrableOn {N : ℕ} {P : RecurrentPartition N} {α : Fin N → ℝ}
    {q : ∀ i : Fin N, P.recurrentDomain i → ℝ} (hα : ∀ i : Fin N, |α i| < 1)
    (hq_cont : ∀ i : Fin N, Continuous (q i)) :
    MeasureTheory.IsRiemannIntegrableOn
      (extBoundedRFF hα (exists_bound_of_continuous P q hq_cont))
      (P.knot 0) (P.knot (Fin.last N)) := by
  let hq := exists_bound_of_continuous P q hq_cont
  refine MeasureTheory.isRiemannIntegrableOn_of_bdd_countable_not_continuousAt
    ⟨‖boundedRFF hα hq‖, fun x hx ↦ ?_⟩ (countable_not_continuousAt_extBoundedRFF hα hq_cont)
  rw [← P.baseInterval_def] at hx
  rw [extBoundedRFF_of_mem hα hq hx]
  exact abs_evalBounded_le _ _

/-- The Riemann box integral of `extBoundedRFF` over `[x_0, x_N]` coincides with its Lebesgue
interval integral. -/
theorem boundedRFF_riemannIntegral_eq_intervalIntegral {N : ℕ} {P : RecurrentPartition N}
    {α : Fin N → ℝ} {q : ∀ i : Fin N, P.recurrentDomain i → ℝ}
    (hα : ∀ i : Fin N, |α i| < 1) (hq_cont : ∀ i : Fin N, Continuous (q i)) :
    BoxIntegral.integral
        (TauCeti.BoxIntegral.intervalBox (P.knot 0) (P.knot (Fin.last N))
          (P.strictMono_knot (Fin.lt_def.mpr P.pos)))
        BoxIntegral.IntegrationParams.Riemann
        (fun x : Fin 1 → ℝ ↦
          extBoundedRFF hα (exists_bound_of_continuous P q hq_cont) (x 0))
        BoxIntegral.BoxAdditiveMap.volume =
      ∫ x in P.knot 0..P.knot (Fin.last N),
        extBoundedRFF hα (exists_bound_of_continuous P q hq_cont) x :=
  (boundedRFF_isRiemannIntegrableOn hα hq_cont).boxIntegral_eq_intervalIntegral
    (P.strictMono_knot (Fin.lt_def.mpr P.pos))

/-- When each `q_i` is continuous on `J_i`, `extBoundedRFF` is interval integrable on
`[x_0, x_N]`. -/
theorem boundedRFF_intervalIntegrable {N : ℕ} {P : RecurrentPartition N} {α : Fin N → ℝ}
    {q : ∀ i : Fin N, P.recurrentDomain i → ℝ} (hα : ∀ i : Fin N, |α i| < 1)
    (hq_cont : ∀ i : Fin N, Continuous (q i)) :
    IntervalIntegrable (extBoundedRFF hα (exists_bound_of_continuous P q hq_cont)) volume
      (P.knot 0) (P.knot (Fin.last N)) :=
  (boundedRFF_isRiemannIntegrableOn hα hq_cont).intervalIntegrable
    (P.strictMono_knot.monotone (Fin.zero_le _))

end Papers.arxiv_2609_32557
