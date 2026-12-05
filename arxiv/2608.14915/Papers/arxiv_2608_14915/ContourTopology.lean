module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from: Jens
Agerberg, Wojciech Chachólski, and Christina Kapatsori, "Choosing the Geometry: valuations, norms,
and contours.", arXiv:2608.14915 (v1), https://arxiv.org/abs/2608.14915v1. Original paper copyright
(c) 2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Mathlib.Analysis.Normed.Lp.PiLp
public import Mathlib.Topology.MetricSpace.ProperSpace.Real
public import Papers.arxiv_2608_14915.ContourCalculus

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Topology of Contours: Continuous and Lipschitz Contours

This module formalizes Section 9 of Agerberg–Chachólski–Kapatsori (`arXiv:2608.14915v1`),
studying the extended pseudometric topology on $[0, \infty)^\ell$ induced by a contour, its
subbase via step functions, comparisons with the standard $d_1, d_2, d_\infty$ metrics, continuous
and Lipschitz contours, strict coordinatewise increase, sufficient continuity criteria, and
preservation under the contour calculus operations.

## Main declarations

- `Persistence.Contour.paramPseudoEMetricSpace`, `Persistence.Contour.paramEMetricSpace`,
  `Persistence.Contour.paramTopology`, `Persistence.Contour.openBall`: the `d_N`-induced
  extended pseudometric (metric when unital) and topology on `ParamPoset ℓ`.
- `Persistence.Contour.isOpen_paramTopology_stepFunction_lt_left`,
  `Persistence.Contour.isOpen_paramTopology_stepFunction_lt_right`,
  `Persistence.Contour.isOpen_paramTopology_stepFunction_gt_left`,
  `Persistence.Contour.isOpen_paramTopology_stepFunction_gt_right`: openness of strict upper and
  lower step-function threshold sets in the `d_N`-topology.
- `Persistence.Contour.subbaseSets`, `Persistence.Contour.openBall_eq_iUnion`,
  `Persistence.Contour.paramTopology_eq_generateFrom`: generation of the `d_N`-topology by the
  strict sublevel sets `{w | δ(v, w) < t}` and `{w | δ(w, v) < t}`.
- `Persistence.ParamPoset.distOne`, `Persistence.ParamPoset.distTwo`,
  `Persistence.ParamPoset.distInf`, `Persistence.ParamPoset.metricSpaceOne`,
  `Persistence.ParamPoset.metricSpaceTwo`, `Persistence.ParamPoset.distTwo_le_distOne`,
  `Persistence.ParamPoset.distInf_le_distTwo`,
  `Persistence.ParamPoset.isCompact_iff_isClosed_bounded`,
  `Persistence.ParamPoset.isCompact_totallyBounded`: the standard metrics `d_1`, `d_2`, `d_∞`,
  the `1`-Lipschitz chain `(d_1) → (d_2) → (d_∞)`, and Heine–Borel / total boundedness on
  `ParamPoset ℓ`.
- `Persistence.Contour.IsContinuous`, `Persistence.Contour.isContinuous_iff_isOpen_subbase`,
  `Persistence.Contour.IsLipschitzWith`, `Persistence.Contour.IsLipschitz`,
  `Persistence.Contour.IsLipschitzWith.isContinuous`,
  `Persistence.Contour.isLipschitzWith_standard_two`: continuity and Lipschitzness of contours.
- `Persistence.Contour.IsStrictlyCoordIncreasing`,
  `Persistence.Contour.IsContinuous.isStrictlyCoordIncreasing`, `Persistence.cutOffLinear`,
  `Persistence.not_isContinuous_standard_reparam_cutOffLinear`: necessity of strict
  coordinatewise increase and the cutoff-linear counterexample.
- `Persistence.Contour.isContinuous_of_isStrictlyCoordIncreasing`: sufficient condition for
  contour continuity via openness of `{w | WayAbove (c ↑w t) ↑v}`.
- `Persistence.Contour.IsContinuous.conjOrderIso`,
  `Persistence.Contour.IsLipschitzWith.conjOrderIso`,
  `Persistence.Contour.IsContinuous.truncate`, `Persistence.Contour.IsLipschitzWith.truncate`,
  `Persistence.Contour.IsContinuous.translate`, `Persistence.Contour.IsLipschitzWith.translate`,
  `Persistence.Contour.IsContinuous.reparam`, `Persistence.Contour.IsLipschitzWith.reparam`:
  preservation of continuity and Lipschitzness under contour calculus operations.

## Source correspondence

* Source file: `arxiv.tex` (`arXiv:2608.14915v1`):
  - Section 9 preamble: `Persistence.Contour.paramPseudoEMetricSpace`,
    `Persistence.Contour.paramEMetricSpace`, `Persistence.Contour.paramTopology`,
    `Persistence.Contour.openBall`.
  - `\label{asdfgsdh}` (Proposition 9.1):
    `Persistence.Contour.stepFunction_lt_top_iff_of_symmDist_lt_top`,
    `Persistence.Contour.stepFunction_lt_top_iff_left_of_symmDist_lt_top`,
    `Persistence.Contour.isOpen_paramTopology_stepFunction_lt_left`,
    `Persistence.Contour.isOpen_paramTopology_stepFunction_lt_right`,
    `Persistence.Contour.isOpen_paramTopology_stepFunction_gt_left`,
    `Persistence.Contour.isOpen_paramTopology_stepFunction_gt_right`.
  - `\label{sasfddh}` (Proposition 9.2): `Persistence.Contour.subbaseSets`,
    `Persistence.Contour.openBall_eq_iUnion`,
    `Persistence.Contour.paramTopology_eq_generateFrom`.
  - Section 9.3 (standard metrics `d_1, d_2, d_∞` and compactness):
    `Persistence.ParamPoset.distOne`, `Persistence.ParamPoset.distTwo`,
    `Persistence.ParamPoset.distInf`, `Persistence.ParamPoset.metricSpaceOne`,
    `Persistence.ParamPoset.metricSpaceTwo`, `Persistence.ParamPoset.distTwo_le_distOne`,
    `Persistence.ParamPoset.distInf_le_distTwo`,
    `Persistence.ParamPoset.lipschitzWith_one_id_one_two`,
    `Persistence.ParamPoset.lipschitzWith_one_id_two_inf`,
    `Persistence.ParamPoset.isCompact_iff_isClosed_bounded`,
    `Persistence.ParamPoset.isCompact_totallyBounded`.
  - `\label{asvdgg}` (Section 9.4): `Persistence.Contour.IsContinuous`,
    `Persistence.Contour.isContinuous_iff_isOpen_subbase`,
    `Persistence.Contour.IsLipschitzWith`, `Persistence.Contour.IsLipschitz`,
    `Persistence.Contour.IsLipschitzWith.isContinuous`,
    `Persistence.Contour.isLipschitzWith_standard_two`,
    `Persistence.Contour.isContinuous_standard`.
  - `\label{asfghdfgjhdghjnghm}` (Section 9.5):
    `Persistence.Contour.IsStrictlyCoordIncreasing`,
    `Persistence.Contour.IsContinuous.isStrictlyCoordIncreasing`, `Persistence.cutOffLinear`,
    `Persistence.isContourType_cutOffLinear`,
    `Persistence.not_isStrictlyCoordIncreasing_standard_reparam_cutOffLinear`,
    `Persistence.not_isContinuous_standard_reparam_cutOffLinear`.
  - `\label{asdgdfhfg}` (Proposition 9.6):
    `Persistence.Contour.stepFunction_lt_left_eq_iUnion_wayAbove`,
    `Persistence.Contour.stepFunction_lt_right_eq_iUnion_wayAbove`,
    `Persistence.Contour.isContinuous_of_isStrictlyCoordIncreasing`.
  - `\label{asfhgfgjghjkg}` (Proposition 9.7):
    `Persistence.Contour.IsContinuous.conjOrderIso`,
    `Persistence.Contour.IsLipschitzWith.conjOrderIso`,
    `Persistence.Contour.IsContinuous.truncate`, `Persistence.Contour.IsLipschitzWith.truncate`,
    `Persistence.Contour.IsContinuous.translate`, `Persistence.Contour.IsLipschitzWith.translate`,
    `Persistence.Contour.IsContinuous.reparam`, `Persistence.Contour.IsLipschitzWith.reparam`.

## Formalization Notes

None.
-/

@[expose] public section

open scoped NNReal ENNReal Topology

namespace Papers.arxiv_2608_14915.Persistence

namespace Contour

variable {ℓ : ℕ}

/-! ### The `d_N`-induced pseudometric topology and subbase -/

/-- Extended pseudometric space structure on `[0, ∞)^ℓ` induced by `c.symmDist`. -/
@[instance_reducible]
noncomputable def paramPseudoEMetricSpace (c : Contour ℓ) : PseudoEMetricSpace (ParamPoset ℓ) where
  edist v w := c.symmDist (v : ExtParamPoset ℓ) (w : ExtParamPoset ℓ)
  edist_self v := c.symmDist_self (v : ExtParamPoset ℓ)
  edist_comm v w := c.symmDist_comm (v : ExtParamPoset ℓ) (w : ExtParamPoset ℓ)
  edist_triangle u v w := c.symmDist_triangle (u : ExtParamPoset ℓ) ↑v ↑w

lemma paramPseudoEMetricSpace_edist (c : Contour ℓ) (v w : ParamPoset ℓ) :
    @edist (ParamPoset ℓ) c.paramPseudoEMetricSpace.toEDist v w =
      c.symmDist (v : ExtParamPoset ℓ) (w : ExtParamPoset ℓ) := rfl

/-- When `c` is unital, `c.symmDist` defines an `EMetricSpace` on `[0, ∞)^ℓ`. -/
@[instance_reducible]
noncomputable def paramEMetricSpace {c : Contour ℓ} (hc : c.IsUnital) :
    EMetricSpace (ParamPoset ℓ) where
  toPseudoEMetricSpace := c.paramPseudoEMetricSpace
  eq_of_edist_eq_zero h :=
    WithTop.coe_inj.mp ((c.symmDist_eq_zero_iff_of_isUnital hc _ _).mp h)

/-- Topology on `[0, ∞)^ℓ` induced by `c.symmDist`. -/
@[instance_reducible]
noncomputable def paramTopology (c : Contour ℓ) : TopologicalSpace (ParamPoset ℓ) :=
  c.paramPseudoEMetricSpace.toUniformSpace.toTopologicalSpace

lemma paramTopology_def (c : Contour ℓ) :
    c.paramTopology = c.paramPseudoEMetricSpace.toUniformSpace.toTopologicalSpace := rfl

/-- Open ball `B_N(v, t) = {w ∈ [0, ∞)^ℓ | δ(v, w) + δ(w, v) < t}` for `c.symmDist`. -/
def openBall (c : Contour ℓ) (v : ParamPoset ℓ) (t : ℝ≥0∞) : Set (ParamPoset ℓ) :=
  {w : ParamPoset ℓ | c.symmDist (v : ExtParamPoset ℓ) (w : ExtParamPoset ℓ) < t}

lemma openBall_def (c : Contour ℓ) (v : ParamPoset ℓ) (t : ℝ≥0∞) :
    c.openBall v t =
      {w : ParamPoset ℓ | c.symmDist (v : ExtParamPoset ℓ) (w : ExtParamPoset ℓ) < t} := rfl

@[simp]
lemma mem_openBall_iff (c : Contour ℓ) (v w : ParamPoset ℓ) (t : ℝ≥0∞) :
    w ∈ c.openBall v t ↔ c.symmDist (v : ExtParamPoset ℓ) (w : ExtParamPoset ℓ) < t := Iff.rfl

private lemma openBall_eq_eball (c : Contour ℓ) (v : ParamPoset ℓ) (t : ℝ≥0∞) :
    c.openBall v t = @Metric.eball (ParamPoset ℓ) c.paramPseudoEMetricSpace.toEDist v t := by
  ext w
  simp only [mem_openBall_iff, Metric.mem_eball, paramPseudoEMetricSpace_edist]
  rw [c.symmDist_comm]

/-- Every open ball `B_N(v, t)` is open in `c.paramTopology`. -/
theorem isOpen_openBall (c : Contour ℓ) (v : ParamPoset ℓ) (t : ℝ≥0∞) :
    IsOpen[c.paramTopology] (c.openBall v t) := by
  rw [openBall_eq_eball]
  exact @Metric.isOpen_eball (ParamPoset ℓ) v c.paramPseudoEMetricSpace t

/-- Openness in `c.paramTopology` characterized via finite-radius `B_N`-balls. -/
theorem isOpen_paramTopology_iff (c : Contour ℓ) (s : Set (ParamPoset ℓ)) :
    IsOpen[c.paramTopology] s ↔
      ∀ v ∈ s, ∃ t : ℝ≥0, 0 < t ∧ c.openBall v (t : ℝ≥0∞) ⊆ s := by
  rw [paramTopology_def, @EMetric.isOpen_iff (ParamPoset ℓ) s c.paramPseudoEMetricSpace]
  refine ⟨fun h v hv ↦ ?_, fun h v hv ↦ ?_⟩
  · obtain ⟨ε, hε, hsub⟩ := h v hv
    obtain ⟨t, ht0, htε⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp hε
    exact ⟨t, ENNReal.coe_pos.mp ht0, fun w hw ↦ hsub (openBall_eq_eball c v ε ▸ lt_trans hw htε)⟩
  · obtain ⟨t, ht, hsub⟩ := h v hv
    exact ⟨t, ENNReal.coe_pos.mpr ht, fun w hw ↦ hsub (openBall_eq_eball c v ↑t ▸ hw)⟩

private lemma abs_toReal_sub_le_of_le_add {a b d : ℝ≥0∞} (ha : a ≠ ⊤) (hb : b ≠ ⊤)
    (hd : d ≠ ⊤) (hab : a ≤ b + d) (hba : b ≤ a + d) :
    |a.toReal - b.toReal| ≤ d.toReal := by
  have h1 := ENNReal.toReal_le_add hab hb hd
  have h2 := ENNReal.toReal_le_add hba ha hd
  exact abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩

private lemma lt_top_iff_and_abs_toReal_sub_le {a b d : ℝ≥0∞} (hd : d < ⊤)
    (hab : a ≤ b + d) (hba : b ≤ a + d) :
    (a < ⊤ ↔ b < ⊤) ∧ |a.toReal - b.toReal| ≤ d.toReal := by
  have hiff : a < ⊤ ↔ b < ⊤ :=
    ⟨fun h ↦ lt_of_le_of_lt hba (ENNReal.add_lt_top.mpr ⟨h, hd⟩),
     fun h ↦ lt_of_le_of_lt hab (ENNReal.add_lt_top.mpr ⟨h, hd⟩)⟩
  refine ⟨hiff, ?_⟩
  rcases eq_top_or_lt_top a with htop | ha
  · have hb : b = ⊤ := by
      by_contra hne; exact htop.not_lt (hiff.mpr (lt_top_iff_ne_top.mpr hne))
    simp [htop, hb]
  · exact abs_toReal_sub_le_of_le_add ha.ne (hiff.mp ha).ne hd.ne hab hba

/-- Lipschitz continuity of `δ(v, ·)` on pairs at finite `d_N`-distance. -/
theorem stepFunction_lt_top_iff_of_symmDist_lt_top (c : Contour ℓ) (v : ExtParamPoset ℓ)
    {w₀ w₁ : ParamPoset ℓ} (hd : c.symmDist (w₀ : ExtParamPoset ℓ) (w₁ : ExtParamPoset ℓ) < ⊤) :
    (c.stepFunction v ↑w₀ < ⊤ ↔ c.stepFunction v ↑w₁ < ⊤) ∧
      |(c.stepFunction v ↑w₀).toReal - (c.stepFunction v ↑w₁).toReal| ≤
        (c.symmDist ↑w₀ ↑w₁).toReal :=
  lt_top_iff_and_abs_toReal_sub_le hd
    ((c.stepFunction_triangle v ↑w₁ ↑w₀).trans
      (add_le_add le_rfl (c.stepFunction_le_symmDist_right ↑w₀ ↑w₁)))
    ((c.stepFunction_triangle v ↑w₀ ↑w₁).trans
      (add_le_add le_rfl (c.stepFunction_le_symmDist_left ↑w₀ ↑w₁)))

/-- Lipschitz continuity of `δ(·, v)` on pairs at finite `d_N`-distance. -/
theorem stepFunction_lt_top_iff_left_of_symmDist_lt_top (c : Contour ℓ) (v : ExtParamPoset ℓ)
    {w₀ w₁ : ParamPoset ℓ} (hd : c.symmDist (w₀ : ExtParamPoset ℓ) (w₁ : ExtParamPoset ℓ) < ⊤) :
    (c.stepFunction ↑w₀ v < ⊤ ↔ c.stepFunction ↑w₁ v < ⊤) ∧
      |(c.stepFunction ↑w₀ v).toReal - (c.stepFunction ↑w₁ v).toReal| ≤
        (c.symmDist ↑w₀ ↑w₁).toReal :=
  lt_top_iff_and_abs_toReal_sub_le hd
    ((c.stepFunction_triangle ↑w₀ ↑w₁ v).trans <| (add_comm _ _).le.trans <|
      add_le_add le_rfl (c.stepFunction_le_symmDist_left ↑w₀ ↑w₁))
    ((c.stepFunction_triangle ↑w₁ ↑w₀ v).trans <| (add_comm _ _).le.trans <|
      add_le_add le_rfl (c.stepFunction_le_symmDist_right ↑w₀ ↑w₁))

private lemma isOpen_paramTopology_lt_of_bound (c : Contour ℓ) (f : ParamPoset ℓ → ℝ≥0∞)
    (hf : ∀ w u : ParamPoset ℓ, f u ≤ f w + c.symmDist ↑w ↑u) (t : ℝ≥0) :
    IsOpen[c.paramTopology] {w : ParamPoset ℓ | f w < (t : ℝ≥0∞)} := by
  rw [isOpen_paramTopology_iff]
  intro w hw
  have hw' : f w < ↑t := hw
  have hne : f w ≠ ⊤ := (hw'.trans ENNReal.coe_lt_top).ne
  have hcoe : ((f w).toNNReal : ℝ≥0∞) = f w := ENNReal.coe_toNNReal hne
  have hlt : (f w).toNNReal < t := ENNReal.coe_lt_coe.mp (hcoe.symm ▸ hw')
  let ε : ℝ≥0 := t - (f w).toNNReal
  refine ⟨ε, tsub_pos_of_lt hlt, fun u hu ↦ ?_⟩
  calc f u ≤ f w + c.symmDist ↑w ↑u := hf w u
    _ < f w + ↑ε := ENNReal.add_lt_add_left hne hu
    _ = ↑t := by rw [← hcoe, ← ENNReal.coe_add, add_tsub_cancel_of_le hlt.le]

private lemma isOpen_paramTopology_gt_of_bound (c : Contour ℓ) (f : ParamPoset ℓ → ℝ≥0∞)
    (hf : ∀ w u : ParamPoset ℓ, f w ≤ f u + c.symmDist ↑w ↑u) (t : ℝ≥0) :
    IsOpen[c.paramTopology] {w : ParamPoset ℓ | (t : ℝ≥0∞) < f w} := by
  rw [isOpen_paramTopology_iff]
  intro w hw
  obtain ⟨ε, hε, hlt⟩ := ENNReal.lt_iff_exists_add_pos_lt.mp hw
  refine ⟨ε, hε, fun u hu ↦ ?_⟩
  change (t : ℝ≥0∞) < f u
  by_contra hnot
  exact not_lt_of_ge ((hf w u).trans (add_le_add (not_lt.mp hnot) (le_of_lt hu))) hlt

/-- `{w ∈ [0, ∞)^ℓ | δ(v, w) < t}` is open in `c.paramTopology`. -/
theorem isOpen_paramTopology_stepFunction_lt_left (c : Contour ℓ) (v : ParamPoset ℓ)
    (t : ℝ≥0) :
    IsOpen[c.paramTopology]
      {w : ParamPoset ℓ | c.stepFunction (v : ExtParamPoset ℓ) ↑w < (t : ℝ≥0∞)} :=
  isOpen_paramTopology_lt_of_bound c _ (fun w u ↦
    (c.stepFunction_triangle ↑v ↑w ↑u).trans
      (add_le_add le_rfl (c.stepFunction_le_symmDist_left ↑w ↑u))) t

/-- `{w ∈ [0, ∞)^ℓ | δ(w, v) < t}` is open in `c.paramTopology`. -/
theorem isOpen_paramTopology_stepFunction_lt_right (c : Contour ℓ) (v : ParamPoset ℓ)
    (t : ℝ≥0) :
    IsOpen[c.paramTopology]
      {w : ParamPoset ℓ | c.stepFunction (w : ExtParamPoset ℓ) ↑v < (t : ℝ≥0∞)} :=
  isOpen_paramTopology_lt_of_bound c _ (fun w u ↦
    (c.stepFunction_triangle ↑u ↑w ↑v).trans <| (add_comm _ _).le.trans <|
      add_le_add le_rfl (c.stepFunction_le_symmDist_right ↑w ↑u)) t

/-- `{w ∈ [0, ∞)^ℓ | δ(v, w) > t}` is open in `c.paramTopology`. -/
theorem isOpen_paramTopology_stepFunction_gt_left (c : Contour ℓ) (v : ParamPoset ℓ)
    (t : ℝ≥0) :
    IsOpen[c.paramTopology]
      {w : ParamPoset ℓ | (t : ℝ≥0∞) < c.stepFunction (v : ExtParamPoset ℓ) ↑w} :=
  isOpen_paramTopology_gt_of_bound c _ (fun w u ↦
    (c.stepFunction_triangle ↑v ↑u ↑w).trans
      (add_le_add le_rfl (c.stepFunction_le_symmDist_right ↑w ↑u))) t

/-- `{w ∈ [0, ∞)^ℓ | δ(w, v) > t}` is open in `c.paramTopology`. -/
theorem isOpen_paramTopology_stepFunction_gt_right (c : Contour ℓ) (v : ParamPoset ℓ)
    (t : ℝ≥0) :
    IsOpen[c.paramTopology]
      {w : ParamPoset ℓ | (t : ℝ≥0∞) < c.stepFunction (w : ExtParamPoset ℓ) ↑v} :=
  isOpen_paramTopology_gt_of_bound c _ (fun w u ↦
    (c.stepFunction_triangle ↑w ↑u ↑v).trans <| (add_comm _ _).le.trans <|
      add_le_add le_rfl (c.stepFunction_le_symmDist_left ↑w ↑u)) t

/-- Subbase of `{w | δ(v, w) < t}` and `{w | δ(w, v) < t}` (`v ∈ [0, ∞)^ℓ`, `0 < t`) for the
`d_N`-topology. -/
def subbaseSets (c : Contour ℓ) : Set (Set (ParamPoset ℓ)) :=
  {s : Set (ParamPoset ℓ) |
    ∃ (v : ParamPoset ℓ) (t : ℝ≥0), 0 < t ∧
      (s = {w : ParamPoset ℓ | c.stepFunction (v : ExtParamPoset ℓ) ↑w < (t : ℝ≥0∞)} ∨
       s = {w : ParamPoset ℓ | c.stepFunction (w : ExtParamPoset ℓ) ↑v < (t : ℝ≥0∞)})}

lemma subbaseSets_def (c : Contour ℓ) :
    c.subbaseSets =
      {s : Set (ParamPoset ℓ) |
        ∃ (v : ParamPoset ℓ) (t : ℝ≥0), 0 < t ∧
          (s = {w : ParamPoset ℓ | c.stepFunction (v : ExtParamPoset ℓ) ↑w < (t : ℝ≥0∞)} ∨
           s = {w : ParamPoset ℓ | c.stepFunction (w : ExtParamPoset ℓ) ↑v < (t : ℝ≥0∞)})} := rfl

/-- Decomposition of every open ball `B_N(v, t)` into finite intersections of subbase sets. -/
theorem openBall_eq_iUnion (c : Contour ℓ) (v : ParamPoset ℓ) (t : ℝ≥0) :
    c.openBall v (t : ℝ≥0∞) =
      ⋃ (a : ℝ≥0) (_ : 0 < a) (b : ℝ≥0) (_ : 0 < b) (_ : a + b < t),
        {w : ParamPoset ℓ | c.stepFunction (v : ExtParamPoset ℓ) ↑w < (a : ℝ≥0∞)} ∩
        {w : ParamPoset ℓ | c.stepFunction (w : ExtParamPoset ℓ) ↑v < (b : ℝ≥0∞)} := by
  ext w
  simp only [mem_openBall_iff, Set.mem_iUnion, Set.mem_inter_iff, Set.mem_ofPred_eq, exists_prop]
  constructor
  · intro hw
    have hsum_lt : c.stepFunction ↑v ↑w + c.stepFunction ↑w ↑v < ↑t := hw
    have hlt₁ : c.stepFunction ↑v ↑w < ⊤ :=
      lt_of_le_of_lt (c.stepFunction_le_symmDist_left ↑v ↑w) (hsum_lt.trans ENNReal.coe_lt_top)
    have hlt₂ : c.stepFunction ↑w ↑v < ⊤ :=
      lt_of_le_of_lt (c.stepFunction_le_symmDist_right ↑v ↑w) (hsum_lt.trans ENNReal.coe_lt_top)
    set r₁ := (c.stepFunction ↑v ↑w).toNNReal
    set r₂ := (c.stepFunction ↑w ↑v).toNNReal
    have hcoe₁ : (r₁ : ℝ≥0∞) = c.stepFunction ↑v ↑w := ENNReal.coe_toNNReal hlt₁.ne
    have hcoe₂ : (r₂ : ℝ≥0∞) = c.stepFunction ↑w ↑v := ENNReal.coe_toNNReal hlt₂.ne
    have hr_lt : r₁ + r₂ < t := by
      rw [← ENNReal.coe_lt_coe, ENNReal.coe_add, hcoe₁, hcoe₂]; exact hsum_lt
    let η : ℝ≥0 := (t - (r₁ + r₂)) / 3
    have hη : 0 < η := div_pos (tsub_pos_of_lt hr_lt) (by norm_num)
    refine ⟨r₁ + η, add_pos_of_nonneg_of_pos bot_le hη, r₂ + η,
      add_pos_of_nonneg_of_pos bot_le hη, ?_, ?_, ?_⟩
    · have h3 : 2 * η < 3 * η := mul_lt_mul_of_pos_right (by norm_num) hη
      have h3eq : 3 * η = t - (r₁ + r₂) := by dsimp only [η]; ring
      calc (r₁ + η) + (r₂ + η) = (r₁ + r₂) + 2 * η := by ring
        _ < (r₁ + r₂) + 3 * η := add_lt_add_right h3 (r₁ + r₂)
        _ = t := by rw [h3eq, add_tsub_cancel_of_le hr_lt.le]
    · rw [← hcoe₁, ENNReal.coe_lt_coe]; exact lt_add_of_pos_right r₁ hη
    · rw [← hcoe₂, ENNReal.coe_lt_coe]; exact lt_add_of_pos_right r₂ hη
  · rintro ⟨a, _, b, _, hab, ha, hb⟩
    calc c.symmDist ↑v ↑w = c.stepFunction ↑v ↑w + c.stepFunction ↑w ↑v := c.symmDist_def ↑v ↑w
      _ ≤ (a : ℝ≥0∞) + b := add_le_add ha.le hb.le
      _ = ↑(a + b) := (ENNReal.coe_add a b).symm
      _ < ↑t := ENNReal.coe_lt_coe.mpr hab

/-- Sublevel sets `{w | δ(v, w) < t}` and `{w | δ(w, v) < t}` (`0 < t`) generate
`c.paramTopology`. -/
theorem paramTopology_eq_generateFrom (c : Contour ℓ) :
    c.paramTopology = TopologicalSpace.generateFrom c.subbaseSets := by
  refine le_antisymm ?_ ?_
  · rw [TopologicalSpace.le_generateFrom_iff_subset_isOpen]
    rintro s ⟨v, t, _, rfl | rfl⟩
    · exact c.isOpen_paramTopology_stepFunction_lt_left v t
    · exact c.isOpen_paramTopology_stepFunction_lt_right v t
  · rw [TopologicalSpace.le_def]
    intro s hs
    rw [isOpen_paramTopology_iff] at hs
    let τ := TopologicalSpace.generateFrom c.subbaseSets
    rw [@isOpen_iff_forall_mem_open (ParamPoset ℓ) τ]
    intro v hv
    obtain ⟨t, ht, hsub⟩ := hs v hv
    refine ⟨c.openBall v (t : ℝ≥0∞), hsub, ?_, by simp [ht]⟩
    rw [openBall_eq_iUnion]
    refine @isOpen_iUnion _ _ τ _ fun a ↦ @isOpen_iUnion _ _ τ _ fun ha ↦
      @isOpen_iUnion _ _ τ _ fun b ↦ @isOpen_iUnion _ _ τ _ fun hb ↦
        @isOpen_iUnion _ _ τ _ fun _ ↦ @IsOpen.inter _ τ _ _ ?_ ?_
    · exact TopologicalSpace.isOpen_generateFrom_of_mem ⟨v, a, ha, Or.inl rfl⟩
    · exact TopologicalSpace.isOpen_generateFrom_of_mem ⟨v, b, hb, Or.inr rfl⟩

end Contour

/-! ### Standard metrics `d_1, d_2, d_∞` and compactness on `[0, ∞)^ℓ` -/

namespace ParamPoset

variable {ℓ : ℕ}

/-- Manhattan distance `d₁(v, w) = ∑ i, |v i - w i|` on `[0, ∞)^ℓ`. -/
noncomputable def distOne (v w : ParamPoset ℓ) : ℝ :=
  ∑ i : Fin ℓ, |(v i : ℝ) - (w i : ℝ)|

lemma distOne_def (v w : ParamPoset ℓ) :
    distOne v w = ∑ i : Fin ℓ, |(v i : ℝ) - (w i : ℝ)| := rfl

/-- Euclidean distance `d₂(v, w) = √(∑ i, (v i - w i)²)` on `[0, ∞)^ℓ`. -/
noncomputable def distTwo (v w : ParamPoset ℓ) : ℝ :=
  √(∑ i : Fin ℓ, ((v i : ℝ) - (w i : ℝ)) ^ 2)

lemma distTwo_def (v w : ParamPoset ℓ) :
    distTwo v w = √(∑ i : Fin ℓ, ((v i : ℝ) - (w i : ℝ)) ^ 2) := rfl

/-- Supremum distance `d_∞(v, w)` on `[0, ∞)^ℓ` (matching the canonical `MetricSpace` distance). -/
noncomputable def distInf (v w : ParamPoset ℓ) : ℝ :=
  dist v w

lemma distInf_def (v w : ParamPoset ℓ) : distInf v w = dist v w := rfl

lemma distInf_eq_sup (v w : ParamPoset ℓ) :
    distInf v w = ((Finset.univ.sup fun i : Fin ℓ ↦ nndist (v i) (w i) : ℝ≥0) : ℝ) :=
  dist_pi_def v w

lemma abs_sub_le_distInf (v w : ParamPoset ℓ) (i : Fin ℓ) :
    |(v i : ℝ) - (w i : ℝ)| ≤ distInf v w := by
  rw [← NNReal.dist_eq]
  exact dist_le_pi_dist v w i

lemma distOne_eq_piLp_dist (v w : ParamPoset ℓ) :
    distOne v w = dist (WithLp.toLp 1 v) (WithLp.toLp 1 w) := by
  have hp : 0 < (1 : ℝ≥0∞).toReal := by simp
  rw [PiLp.dist_eq_sum hp]
  simp [distOne, NNReal.dist_eq]

lemma distTwo_eq_piLp_dist (v w : ParamPoset ℓ) :
    distTwo v w = dist (WithLp.toLp 2 v) (WithLp.toLp 2 w) := by
  let vR : PiLp 2 (fun _ : Fin ℓ ↦ ℝ) := WithLp.toLp 2 (fun i : Fin ℓ ↦ (v i : ℝ))
  let wR : PiLp 2 (fun _ : Fin ℓ ↦ ℝ) := WithLp.toLp 2 (fun i : Fin ℓ ↦ (w i : ℝ))
  have hd : dist (WithLp.toLp 2 v) (WithLp.toLp 2 w) = dist vR wR := by
    have hp : 0 < (2 : ℝ≥0∞).toReal := by simp
    rw [PiLp.dist_eq_sum hp, PiLp.dist_eq_sum hp]
    rfl
  rw [hd, PiLp.dist_eq_of_L2, distTwo]
  simp [vR, wR, Real.dist_eq]

lemma distInf_eq_piLp_dist (v w : ParamPoset ℓ) :
    distInf v w = dist (WithLp.toLp ⊤ v) (WithLp.toLp ⊤ w) := by
  simpa [distInf] using
    (PiLp.isometry_ofLp_infty (fun _ : Fin ℓ ↦ ℝ≥0)).dist_eq
      (WithLp.toLp ⊤ v) (WithLp.toLp ⊤ w)

/-- Metric space structure on `ParamPoset ℓ` induced by `d₁`, whose topology coincides
definitionally with the standard product topology. -/
@[instance_reducible]
noncomputable def metricSpaceOne (ℓ : ℕ) : MetricSpace (ParamPoset ℓ) :=
  (PiLp.homeomorph 1 (fun _ : Fin ℓ ↦ ℝ≥0)).symm.isEmbedding.comapMetricSpace
    (WithLp.toLp 1)

/-- Metric space structure on `ParamPoset ℓ` induced by `d₂`, whose topology coincides
definitionally with the standard product topology. -/
@[instance_reducible]
noncomputable def metricSpaceTwo (ℓ : ℕ) : MetricSpace (ParamPoset ℓ) :=
  (PiLp.homeomorph 2 (fun _ : Fin ℓ ↦ ℝ≥0)).symm.isEmbedding.comapMetricSpace
    (WithLp.toLp 2)

lemma metricSpaceOne_toTopologicalSpace :
    (metricSpaceOne ℓ).toPseudoMetricSpace.toUniformSpace.toTopologicalSpace =
      (inferInstance : TopologicalSpace (ParamPoset ℓ)) := rfl

lemma metricSpaceTwo_toTopologicalSpace :
    (metricSpaceTwo ℓ).toPseudoMetricSpace.toUniformSpace.toTopologicalSpace =
      (inferInstance : TopologicalSpace (ParamPoset ℓ)) := rfl

lemma metricSpaceOne_dist (v w : ParamPoset ℓ) :
    @dist (ParamPoset ℓ) (metricSpaceOne ℓ).toDist v w = distOne v w :=
  (distOne_eq_piLp_dist v w).symm

lemma metricSpaceTwo_dist (v w : ParamPoset ℓ) :
    @dist (ParamPoset ℓ) (metricSpaceTwo ℓ).toDist v w = distTwo v w :=
  (distTwo_eq_piLp_dist v w).symm

/-- `d₂(v, w) ≤ d₁(v, w)` for all `v, w ∈ [0, ∞)^ℓ`. -/
theorem distTwo_le_distOne (v w : ParamPoset ℓ) : distTwo v w ≤ distOne v w := by
  rw [distTwo, distOne, Real.sqrt_le_iff]
  refine ⟨Finset.sum_nonneg fun _ _ ↦ abs_nonneg _, ?_⟩
  calc
    ∑ i : Fin ℓ, ((v i : ℝ) - (w i : ℝ)) ^ 2 =
        ∑ i : Fin ℓ, |(v i : ℝ) - (w i : ℝ)| ^ 2 := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [sq_abs]
    _ ≤ (∑ i : Fin ℓ, |(v i : ℝ) - (w i : ℝ)|) ^ 2 :=
      Finset.sum_sq_le_sq_sum_of_nonneg fun _ _ ↦ abs_nonneg _

/-- `d_∞(v, w) ≤ d₂(v, w)` for all `v, w ∈ [0, ∞)^ℓ`. -/
theorem distInf_le_distTwo (v w : ParamPoset ℓ) : distInf v w ≤ distTwo v w := by
  rw [distInf, dist_pi_def]
  rcases (Finset.univ : Finset (Fin ℓ)).eq_empty_or_nonempty with hemp | hne
  · simp [hemp, distTwo]
  · obtain ⟨i₀, _, hi₀⟩ := Finset.exists_mem_eq_sup' hne fun i : Fin ℓ ↦ nndist (v i) (w i)
    have hsup : Finset.univ.sup (fun i : Fin ℓ ↦ nndist (v i) (w i)) = nndist (v i₀) (w i₀) := by
      simpa [Finset.sup'_eq_sup] using hi₀
    rw [hsup, ← dist_nndist, NNReal.dist_eq, distTwo]
    refine Real.le_sqrt_of_sq_le ?_
    rw [sq_abs]
    exact Finset.single_le_sum (fun j _ ↦ sq_nonneg ((v j : ℝ) - (w j : ℝ))) (Finset.mem_univ i₀)

/-- `id : (ParamPoset ℓ, d₁) → (ParamPoset ℓ, d₂)` is `1`-Lipschitz. -/
theorem lipschitzWith_one_id_one_two (ℓ : ℕ) :
    @LipschitzWith (ParamPoset ℓ) (ParamPoset ℓ)
      (metricSpaceOne ℓ).toPseudoEMetricSpace (metricSpaceTwo ℓ).toPseudoEMetricSpace 1 id := by
  intro v w
  simp only [id_eq, ENNReal.coe_one, one_mul]
  rw [@edist_dist _ (metricSpaceTwo ℓ).toPseudoMetricSpace,
    @edist_dist _ (metricSpaceOne ℓ).toPseudoMetricSpace,
    metricSpaceTwo_dist, metricSpaceOne_dist]
  exact ENNReal.ofReal_le_ofReal (distTwo_le_distOne v w)

/-- `id : (ParamPoset ℓ, d₂) → (ParamPoset ℓ, d_∞)` is `1`-Lipschitz. -/
theorem lipschitzWith_one_id_two_inf (ℓ : ℕ) :
    @LipschitzWith (ParamPoset ℓ) (ParamPoset ℓ)
      (metricSpaceTwo ℓ).toPseudoEMetricSpace inferInstance 1 id := by
  intro v w
  simp only [id_eq, ENNReal.coe_one, one_mul]
  rw [edist_dist, @edist_dist _ (metricSpaceTwo ℓ).toPseudoMetricSpace, metricSpaceTwo_dist]
  exact ENNReal.ofReal_le_ofReal (distInf_le_distTwo v w)

/-- Heine–Borel on `[0, ∞)^ℓ`: a subset is compact iff it is closed and bounded in the
standard topology. -/
theorem isCompact_iff_isClosed_bounded (T : Set (ParamPoset ℓ)) :
    IsCompact T ↔ IsClosed T ∧ Bornology.IsBounded T :=
  Metric.isCompact_iff_isClosed_bounded

/-- Every compact subset of `[0, ∞)^ℓ` is totally bounded (and `[0, ∞)^ℓ` is complete). -/
theorem isCompact_totallyBounded {T : Set (ParamPoset ℓ)} (hT : IsCompact T) :
    TotallyBounded T :=
  hT.totallyBounded

end ParamPoset

/-! ### Continuous, Lipschitz, and strictly coordinatewise increasing contours -/

namespace Contour

variable {ℓ : ℕ}

/-- A contour `c` is continuous if `id : ([0, ∞)^ℓ, std) → ([0, ∞)^ℓ, d_N)` is continuous. -/
def IsContinuous (c : Contour ℓ) : Prop :=
  @Continuous (ParamPoset ℓ) (ParamPoset ℓ) inferInstance c.paramTopology id

lemma isContinuous_def (c : Contour ℓ) :
    c.IsContinuous ↔
      @Continuous (ParamPoset ℓ) (ParamPoset ℓ) inferInstance c.paramTopology id :=
  Iff.rfl

/-- Characterization of contour continuity via openness of subbase sets in the standard
topology. -/
theorem isContinuous_iff_isOpen_subbase (c : Contour ℓ) :
    c.IsContinuous ↔
      ∀ (v : ParamPoset ℓ) {t : ℝ≥0}, 0 < t →
        IsOpen {w : ParamPoset ℓ | c.stepFunction (v : ExtParamPoset ℓ) ↑w < (t : ℝ≥0∞)} ∧
          IsOpen {w : ParamPoset ℓ | c.stepFunction (w : ExtParamPoset ℓ) ↑v < (t : ℝ≥0∞)} := by
  rw [isContinuous_def, paramTopology_eq_generateFrom, continuous_generateFrom_iff]
  constructor
  · intro h v t ht
    exact ⟨h _ ⟨v, t, ht, Or.inl rfl⟩, h _ ⟨v, t, ht, Or.inr rfl⟩⟩
  · rintro h s ⟨v, t, ht, rfl | rfl⟩
    · exact (h v ht).1
    · exact (h v ht).2

/-- Characterization of contour continuity via openness of `B_N(v, t)` balls in the standard
topology. -/
theorem isContinuous_iff_isOpen_openBall (c : Contour ℓ) :
    c.IsContinuous ↔
      ∀ (v : ParamPoset ℓ) {t : ℝ≥0}, 0 < t → IsOpen (c.openBall v (t : ℝ≥0∞)) := by
  constructor
  · intro hc v t _
    exact @IsOpen.preimage (ParamPoset ℓ) (ParamPoset ℓ) inferInstance c.paramTopology id hc
      (c.openBall v (t : ℝ≥0∞)) (c.isOpen_openBall v (t : ℝ≥0∞))
  · intro h
    rw [isContinuous_def,
      @continuous_def (ParamPoset ℓ) (ParamPoset ℓ) inferInstance c.paramTopology]
    intro s hs
    rw [isOpen_paramTopology_iff] at hs
    rw [isOpen_iff_forall_mem_open]
    intro v hv
    obtain ⟨t, ht, hsub⟩ := hs v hv
    exact ⟨c.openBall v (t : ℝ≥0∞), hsub, h v ht, by simp [ht]⟩

/-- A contour `c` is `C`-Lipschitz (`C : ℝ`) if `d_N(v, w) ≤ C * d_∞(v, w)` for all
`v, w ∈ [0, ∞)^ℓ` (with `d_N(v, w) < ∞`). -/
def IsLipschitzWith (c : Contour ℓ) (C : ℝ) : Prop :=
  ∀ v w : ParamPoset ℓ,
    c.symmDist (v : ExtParamPoset ℓ) (w : ExtParamPoset ℓ) ≠ ⊤ ∧
      (c.symmDist (v : ExtParamPoset ℓ) (w : ExtParamPoset ℓ)).toReal ≤
        C * ParamPoset.distInf v w

lemma isLipschitzWith_def (c : Contour ℓ) (C : ℝ) :
    c.IsLipschitzWith C ↔
      ∀ v w : ParamPoset ℓ,
        c.symmDist (v : ExtParamPoset ℓ) (w : ExtParamPoset ℓ) ≠ ⊤ ∧
          (c.symmDist (v : ExtParamPoset ℓ) (w : ExtParamPoset ℓ)).toReal ≤
            C * ParamPoset.distInf v w :=
  Iff.rfl

/-- A contour `c` is Lipschitz if it is `C`-Lipschitz for some `C : ℝ`. -/
def IsLipschitz (c : Contour ℓ) : Prop :=
  ∃ C : ℝ, c.IsLipschitzWith C

lemma isLipschitz_def (c : Contour ℓ) : c.IsLipschitz ↔ ∃ C : ℝ, c.IsLipschitzWith C :=
  Iff.rfl

/-- In positive dimension `ℓ > 0`, any Lipschitz constant `C` for a contour is non-negative. -/
theorem IsLipschitzWith.nonneg {c : Contour ℓ} {C : ℝ} (hℓ : 0 < ℓ) (hc : c.IsLipschitzWith C) :
    0 ≤ C := by
  let v : ParamPoset ℓ := 0
  let w : ParamPoset ℓ := ParamPoset.diag ℓ 1
  have hdist : ParamPoset.distInf v w = 1 := by
    refine le_antisymm ?_ ?_
    · rw [ParamPoset.distInf_def, dist_pi_le_iff zero_le_one]
      intro i; simp [v, w, NNReal.dist_eq]
    · simpa [v, w] using ParamPoset.abs_sub_le_distInf v w ⟨0, hℓ⟩
  have hle := (hc v w).2
  rw [hdist, mul_one] at hle
  exact ENNReal.toReal_nonneg.trans hle

/-- Every `C`-Lipschitz contour is continuous. -/
theorem IsLipschitzWith.isContinuous {c : Contour ℓ} {C : ℝ} (hc : c.IsLipschitzWith C) :
    c.IsContinuous := by
  rw [isContinuous_iff_isOpen_openBall]
  intro v t _
  rw [Metric.isOpen_iff]
  intro w hw
  have hne : c.symmDist ↑v ↑w ≠ ⊤ := (hc v w).1
  let εr : ℝ := (t : ℝ) - (c.symmDist ↑v ↑w).toReal
  have hεr : 0 < εr := sub_pos.mpr
    (ENNReal.coe_toReal t ▸ ENNReal.toReal_strict_mono ENNReal.coe_ne_top hw)
  let K : ℝ := max C 1
  have hK : 0 < K := lt_of_lt_of_le zero_lt_one (le_max_right C 1)
  refine ⟨εr / K, div_pos hεr hK, fun u hu ↦ ?_⟩
  have hdu : ParamPoset.distInf w u < εr / K := by
    simpa [ParamPoset.distInf_def, Metric.mem_ball, dist_comm] using hu
  have hwu_real : (c.symmDist ↑w ↑u).toReal < εr := calc
    (c.symmDist ↑w ↑u).toReal ≤ C * ParamPoset.distInf w u := (hc w u).2
    _ ≤ K * ParamPoset.distInf w u := mul_le_mul_of_nonneg_right (le_max_left C 1) dist_nonneg
    _ < K * (εr / K) := mul_lt_mul_of_pos_left hdu hK
    _ = εr := mul_div_cancel₀ εr hK.ne'
  have hvu_ne : c.symmDist ↑v ↑u ≠ ⊤ := (hc v u).1
  have hvu_real : (c.symmDist ↑v ↑u).toReal < (t : ℝ) := by
    have htri := ENNReal.toReal_le_add (c.symmDist_triangle ↑v ↑w ↑u) hne (hc w u).1
    linarith
  change c.symmDist ↑v ↑u < (t : ℝ≥0∞)
  have hof : ENNReal.ofReal (c.symmDist ↑v ↑u).toReal < (t : ℝ≥0∞) :=
    (ENNReal.ofReal_lt_coe_iff ENNReal.toReal_nonneg).mpr hvu_real
  rwa [ENNReal.ofReal_toReal hvu_ne] at hof

/-- Every Lipschitz contour is continuous. -/
theorem IsLipschitz.isContinuous {c : Contour ℓ} (hc : c.IsLipschitz) : c.IsContinuous :=
  let ⟨_, hC⟩ := hc; hC.isContinuous

/-- The standard contour is `2`-Lipschitz. -/
theorem isLipschitzWith_standard_two (ℓ : ℕ) : (standard ℓ).IsLipschitzWith 2 := by
  intro v w
  have hsymm : (standard ℓ).symmDist (v : ExtParamPoset ℓ) ↑w =
      ↑((Finset.univ.sup fun i : Fin ℓ ↦ w i - v i) +
        (Finset.univ.sup fun i : Fin ℓ ↦ v i - w i)) := by
    rw [symmDist_def, stepFunction_standard_coe, stepFunction_standard_coe, ENNReal.coe_add]
  refine ⟨hsymm ▸ ENNReal.coe_ne_top, ?_⟩
  rw [hsymm, ENNReal.coe_toReal, NNReal.coe_add, ParamPoset.distInf_eq_sup]
  have hle₁ : (Finset.univ.sup fun i : Fin ℓ ↦ w i - v i) ≤
      Finset.univ.sup fun i : Fin ℓ ↦ nndist (v i) (w i) :=
    Finset.sup_le fun i _ ↦ le_trans (by rw [NNReal.nndist_eq]; exact le_max_right _ _)
      (Finset.le_sup (f := fun j : Fin ℓ ↦ nndist (v j) (w j)) (Finset.mem_univ i))
  have hle₂ : (Finset.univ.sup fun i : Fin ℓ ↦ v i - w i) ≤
      Finset.univ.sup fun i : Fin ℓ ↦ nndist (v i) (w i) :=
    Finset.sup_le fun i _ ↦ le_trans (by rw [NNReal.nndist_eq]; exact le_max_left _ _)
      (Finset.le_sup (f := fun j : Fin ℓ ↦ nndist (v j) (w j)) (Finset.mem_univ i))
  have h₁ := NNReal.coe_le_coe.mpr hle₁
  have h₂ := NNReal.coe_le_coe.mpr hle₂
  linarith

/-- The standard contour is continuous in every dimension `ℓ`. -/
theorem isContinuous_standard (ℓ : ℕ) : (standard ℓ).IsContinuous :=
  (isLipschitzWith_standard_two ℓ).isContinuous

/-- A contour `c` is strictly increasing in all coordinates if `c ↑v t ≫ ↑v` for every
`v ∈ [0, ∞)^ℓ` and `t > 0`. -/
def IsStrictlyCoordIncreasing (c : Contour ℓ) : Prop :=
  ∀ (v : ParamPoset ℓ) {t : ℝ≥0}, 0 < t → ExtParamPoset.WayAbove (c ↑v t) ↑v

lemma isStrictlyCoordIncreasing_def (c : Contour ℓ) :
    c.IsStrictlyCoordIncreasing ↔
      ∀ (v : ParamPoset ℓ) {t : ℝ≥0}, 0 < t → ExtParamPoset.WayAbove (c ↑v t) ↑v :=
  Iff.rfl

/-- Every continuous contour is strictly increasing in all coordinates. -/
theorem IsContinuous.isStrictlyCoordIncreasing {c : Contour ℓ} (hc : c.IsContinuous) :
    c.IsStrictlyCoordIncreasing := by
  intro v t ht
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp
    ((isContinuous_iff_isOpen_openBall c).mp hc v ht) v (by simp [ht])
  let halfR : ℝ≥0 := ⟨r / 2, by positivity⟩
  have hhalfR : 0 < halfR := NNReal.coe_pos.mp (half_pos hr)
  let v' : ParamPoset ℓ := v + ParamPoset.diag ℓ halfR
  have hv'_ball : v' ∈ Metric.ball v r := by
    rw [Metric.mem_ball, dist_pi_lt_iff hr]
    intro i; rw [NNReal.dist_eq]
    have hd : |(v' i : ℝ) - (v i : ℝ)| = r / 2 := by
      simp only [v', Pi.add_apply, ParamPoset.diag_apply, NNReal.coe_add, add_sub_cancel_left]
      exact abs_of_nonneg halfR.coe_nonneg
    rw [hd]; exact half_lt_self hr
  have hv'_le : (v' : ExtParamPoset ℓ) ≤ c ↑v t :=
    (c.stepFunction_le_coe_iff ↑v ↑v' t).mp
      ((c.stepFunction_le_symmDist_left ↑v ↑v').trans (hball hv'_ball).le)
  exact (ExtParamPoset.wayAbove_coe_coe.mpr (ParamPoset.coordLT_add_diag v hhalfR)).le_of_le_left
    hv'_le

end Contour

/-! ### Cutoff counterexample to continuity -/

/-- The cutoff-linear contour-type function `f(t) = max(0, t - 1)`. -/
noncomputable def cutOffLinear (t : ℝ≥0) : ℝ≥0∞ := ((t - 1 : ℝ≥0) : ℝ≥0∞)

lemma cutOffLinear_def (t : ℝ≥0) : cutOffLinear t = ((t - 1 : ℝ≥0) : ℝ≥0∞) := rfl

lemma cutOffLinear_of_le_one {t : ℝ≥0} (ht : t ≤ 1) : cutOffLinear t = 0 := by
  simp [cutOffLinear, tsub_eq_zero_of_le ht]

/-- `cutOffLinear` is of contour type. -/
theorem isContourType_cutOffLinear : IsContourType cutOffLinear where
  superadditive s t := by
    simp only [cutOffLinear, ← ENNReal.coe_add, ENNReal.coe_le_coe]
    rcases le_total s 1 with hs | hs
    · rw [tsub_eq_zero_of_le hs, zero_add]; exact tsub_le_tsub_right le_add_self 1
    · rcases le_total t 1 with ht | ht
      · rw [tsub_eq_zero_of_le ht, add_zero]; exact tsub_le_tsub_right le_self_add 1
      · rw [← NNReal.coe_le_coe, NNReal.coe_add, NNReal.coe_sub hs, NNReal.coe_sub ht,
          NNReal.coe_sub (hs.trans le_self_add)]; push_cast; linarith
  sInf_image T hT := by
    apply le_antisymm
    · refine ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_
      obtain ⟨t, htT, htd⟩ := exists_lt_of_csInf_lt hT (lt_add_of_pos_right (sInf T) hε)
      have htsub : t - 1 ≤ (sInf T - 1) + ε := tsub_le_iff_left.mpr <|
        htd.le.trans <| (add_le_add_left le_add_tsub ε).trans_eq (add_assoc _ _ _)
      have hmem : cutOffLinear t ∈ cutOffLinear '' T := ⟨t, htT, rfl⟩
      exact (sInf_le hmem).trans <| (ENNReal.coe_le_coe.mpr htsub).trans_eq (by simp [cutOffLinear])
    · refine le_sInf ?_
      rintro _ ⟨t, ht, rfl⟩
      exact ENNReal.coe_le_coe.mpr (tsub_le_tsub_right (csInf_le (OrderBot.bddBelow T) ht) 1)

/-- For `ℓ > 0`, the time-reparameterization of `standard ℓ` by `cutOffLinear` fails strict
coordinatewise increase (at `t = 1`). -/
theorem not_isStrictlyCoordIncreasing_standard_reparam_cutOffLinear {ℓ : ℕ} (hℓ : 0 < ℓ) :
    ¬ ((Contour.standard ℓ).reparam cutOffLinear
        isContourType_cutOffLinear).IsStrictlyCoordIncreasing := by
  intro hinc
  have h1 := hinc (0 : ParamPoset ℓ) zero_lt_one
  have hval : ((Contour.standard ℓ).reparam cutOffLinear isContourType_cutOffLinear)
      (0 : ParamPoset ℓ) 1 = (0 : ParamPoset ℓ) := by
    rw [Contour.reparam_apply, cutOffLinear_of_le_one le_rfl]
    change (Contour.standard ℓ).actENNReal ↑(0 : ParamPoset ℓ) ((0 : ℝ≥0) : ℝ≥0∞) =
      ↑(0 : ParamPoset ℓ)
    rw [Contour.actENNReal_coe, Contour.standard_apply_coe, ParamPoset.diag_zero, add_zero]
  rw [hval, ExtParamPoset.wayAbove_coe_coe] at h1
  exact lt_irrefl _ (h1 ⟨0, hℓ⟩)

/-- For `ℓ > 0`, the time-reparameterization of `standard ℓ` by `cutOffLinear` is not continuous. -/
theorem not_isContinuous_standard_reparam_cutOffLinear {ℓ : ℕ} (hℓ : 0 < ℓ) :
    ¬ ((Contour.standard ℓ).reparam cutOffLinear isContourType_cutOffLinear).IsContinuous :=
  fun hc ↦ not_isStrictlyCoordIncreasing_standard_reparam_cutOffLinear hℓ
    hc.isStrictlyCoordIncreasing

namespace Contour

variable {ℓ : ℕ}

/-! ### Sufficient condition for continuity -/

private lemma stepFunction_lt_coe_iff_exists_wayAbove {c : Contour ℓ}
    (hc : c.IsStrictlyCoordIncreasing) (x y : ParamPoset ℓ) (t : ℝ≥0) :
    c.stepFunction (x : ExtParamPoset ℓ) ↑y < (t : ℝ≥0∞) ↔
      ∃ s : ℝ≥0, 0 < s ∧ s < t ∧ ExtParamPoset.WayAbove (c ↑x s) ↑y := by
  constructor
  · intro hw
    obtain ⟨s₀, hs₀, hle⟩ := (c.stepFunction_lt_coe_iff ↑x ↑y t).mp hw
    let ε : ℝ≥0 := (t - s₀) / 2
    have hε : 0 < ε := half_pos (tsub_pos_of_lt hs₀)
    have hs_lt : s₀ + ε < t := calc
      s₀ + (t - s₀) / 2 < s₀ + (t - s₀) :=
        add_lt_add_right (NNReal.half_lt_self (tsub_pos_of_lt hs₀).ne') s₀
      _ = t := add_tsub_cancel_of_le hs₀.le
    exact ⟨s₀ + ε, add_pos_of_nonneg_of_pos bot_le hε, hs_lt,
      (hc y hε).le_of_le_left ((c.mono_left hle ε).trans (c.act_act_le ↑x s₀ ε))⟩
  · rintro ⟨s, _, hst, hway⟩
    exact lt_of_le_of_lt ((c.stepFunction_le_coe_iff ↑x ↑y s).mpr hway.le)
      (ENNReal.coe_lt_coe.mpr hst)

/-- For a strictly coordinatewise increasing contour `c`, `{w | δ(v, w) < t}` is the union over
`0 < s < t` of `{w | c ↑v s ≫ ↑w}`. -/
theorem stepFunction_lt_left_eq_iUnion_wayAbove {c : Contour ℓ}
    (hc : c.IsStrictlyCoordIncreasing) (v : ParamPoset ℓ) (t : ℝ≥0) :
    {w : ParamPoset ℓ | c.stepFunction (v : ExtParamPoset ℓ) ↑w < (t : ℝ≥0∞)} =
      ⋃ (s : ℝ≥0) (_ : 0 < s) (_ : s < t),
        {w : ParamPoset ℓ | ExtParamPoset.WayAbove (c ↑v s) ↑w} := by
  ext w
  simpa only [Set.mem_ofPred_eq, Set.mem_iUnion, exists_prop] using
    stepFunction_lt_coe_iff_exists_wayAbove hc v w t

/-- For a strictly coordinatewise increasing contour `c`, `{w | δ(w, v) < t}` is the union over
`0 < s < t` of `{w | c ↑w s ≫ ↑v}`. -/
theorem stepFunction_lt_right_eq_iUnion_wayAbove {c : Contour ℓ}
    (hc : c.IsStrictlyCoordIncreasing) (v : ParamPoset ℓ) (t : ℝ≥0) :
    {w : ParamPoset ℓ | c.stepFunction (w : ExtParamPoset ℓ) ↑v < (t : ℝ≥0∞)} =
      ⋃ (s : ℝ≥0) (_ : 0 < s) (_ : s < t),
        {w : ParamPoset ℓ | ExtParamPoset.WayAbove (c ↑w s) ↑v} := by
  ext w
  simpa only [Set.mem_ofPred_eq, Set.mem_iUnion, exists_prop] using
    stepFunction_lt_coe_iff_exists_wayAbove hc w v t

private lemma isOpen_wayAbove_left (c : Contour ℓ) (v : ParamPoset ℓ) (s : ℝ≥0) :
    IsOpen {w : ParamPoset ℓ | ExtParamPoset.WayAbove (c ↑v s) ↑w} := by
  rcases eq_or_ne (c (v : ExtParamPoset ℓ) s) ⊤ with htop | hne
  · have huniv : {w : ParamPoset ℓ | ExtParamPoset.WayAbove (c ↑v s) ↑w} = Set.univ := by
      ext w
      simp [htop]
    rw [huniv]
    exact isOpen_univ
  · obtain ⟨u, hu⟩ := WithTop.ne_top_iff_exists.mp hne
    have hinter : {w : ParamPoset ℓ | ExtParamPoset.WayAbove (c ↑v s) ↑w} =
        ⋂ i : Fin ℓ, (fun w : ParamPoset ℓ ↦ w i) ⁻¹' Set.Iio (u i) := by
      ext w
      simp [← hu, ExtParamPoset.wayAbove_coe_coe]
    rw [hinter]
    exact isOpen_iInter_of_finite fun i ↦ isOpen_Iio.preimage (continuous_apply i)

/-- Sufficient condition for continuity of a contour: if `c` is strictly increasing in all
coordinates and `{w ∈ [0, ∞)^ℓ | c ↑w t ≫ ↑v}` is open in the standard topology for all `v` and
`t > 0`, then `c` is continuous. -/
theorem isContinuous_of_isStrictlyCoordIncreasing {c : Contour ℓ}
    (hc : c.IsStrictlyCoordIncreasing)
    (hopen : ∀ (v : ParamPoset ℓ) {t : ℝ≥0}, 0 < t →
      IsOpen {w : ParamPoset ℓ | ExtParamPoset.WayAbove (c ↑w t) ↑v}) :
    c.IsContinuous := by
  rw [isContinuous_iff_isOpen_subbase]
  intro v t _
  constructor
  · rw [stepFunction_lt_left_eq_iUnion_wayAbove hc v t]
    exact isOpen_iUnion fun s ↦ isOpen_iUnion fun _ ↦ isOpen_iUnion fun _ ↦
      c.isOpen_wayAbove_left v s
  · rw [stepFunction_lt_right_eq_iUnion_wayAbove hc v t]
    exact isOpen_iUnion fun s ↦ isOpen_iUnion fun hs ↦ isOpen_iUnion fun _ ↦ hopen v hs

/-! ### Preservation of continuity and Lipschitzness under contour operations -/

/-- Conjugation by a continuous order isomorphism preserves contour continuity. -/
theorem IsContinuous.conjOrderIso {c : Contour ℓ} (hc : c.IsContinuous)
    {φ : ParamPoset ℓ ≃o ParamPoset ℓ} (hφ : Continuous φ) :
    (c.conjOrderIso φ).IsContinuous := by
  rw [isContinuous_iff_isOpen_openBall]
  intro v t ht
  have heq : (c.conjOrderIso φ).openBall v (t : ℝ≥0∞) = φ ⁻¹' (c.openBall (φ v) (t : ℝ≥0∞)) := by
    ext w; simp [symmDist_def, stepFunction_conjOrderIso, ExtParamPoset.liftOrderIso_coe]
  exact heq ▸ ((isContinuous_iff_isOpen_openBall c).mp hc (φ v) ht).preimage hφ

/-- Conjugation by a `D`-Lipschitz order isomorphism sends a `C`-Lipschitz contour to a
`(C * D)`-Lipschitz contour. -/
theorem IsLipschitzWith.conjOrderIso {c : Contour ℓ} {C : ℝ} (hc : c.IsLipschitzWith C)
    {φ : ParamPoset ℓ ≃o ParamPoset ℓ} {D : ℝ}
    (hφ : ∀ v w : ParamPoset ℓ, ParamPoset.distInf (φ v) (φ w) ≤ D * ParamPoset.distInf v w) :
    (c.conjOrderIso φ).IsLipschitzWith (C * D) := by
  intro v w
  have hsymm : (c.conjOrderIso φ).symmDist (v : ExtParamPoset ℓ) ↑w =
      c.symmDist ↑(φ v) ↑(φ w) := by
    simp [symmDist_def, stepFunction_conjOrderIso, ExtParamPoset.liftOrderIso_coe]
  rw [hsymm]
  refine ⟨(hc (φ v) (φ w)).1, ?_⟩
  rcases Nat.eq_zero_or_pos ℓ with rfl | hℓ
  · obtain rfl : v = w := Subsingleton.elim v w; simp [ParamPoset.distInf_def]
  · calc (c.symmDist ↑(φ v) ↑(φ w)).toReal ≤ C * ParamPoset.distInf (φ v) (φ w) :=
        (hc (φ v) (φ w)).2
      _ ≤ C * (D * ParamPoset.distInf v w) := mul_le_mul_of_nonneg_left (hφ v w) (hc.nonneg hℓ)
      _ = (C * D) * ParamPoset.distInf v w := (mul_assoc C D _).symm

/-- `LipschitzWith` variant of `IsLipschitzWith.conjOrderIso`. -/
theorem IsLipschitzWith.conjOrderIso_nnreal {c : Contour ℓ} {C : ℝ} (hc : c.IsLipschitzWith C)
    {φ : ParamPoset ℓ ≃o ParamPoset ℓ} {D : ℝ≥0} (hφ : LipschitzWith D φ) :
    (c.conjOrderIso φ).IsLipschitzWith (C * D) :=
  hc.conjOrderIso fun v w ↦ by simpa [ParamPoset.distInf_def] using hφ.dist_le_mul v w

private lemma isContinuous_of_stepFunction_le {c c' : Contour ℓ} (hc : c.IsContinuous)
    (hle : ∀ v w : ParamPoset ℓ, c'.stepFunction ↑v ↑w ≤ c.stepFunction ↑v ↑w) :
    c'.IsContinuous := by
  have hle_top : c.paramTopology ≤ c'.paramTopology := by
    rw [TopologicalSpace.le_def]; intro s hs; rw [isOpen_paramTopology_iff] at hs ⊢
    intro v hv; obtain ⟨t, ht, hsub⟩ := hs v hv
    exact ⟨t, ht, fun w hw ↦ hsub ((add_le_add (hle v w) (hle w v)).trans_lt hw)⟩
  rw [isContinuous_def,
    @continuous_def (ParamPoset ℓ) (ParamPoset ℓ) inferInstance c'.paramTopology]
  exact fun s hs ↦ @Continuous.isOpen_preimage (ParamPoset ℓ) (ParamPoset ℓ) inferInstance
    c.paramTopology id hc s (hle_top s hs)

private lemma isLipschitzWith_of_stepFunction_le {c c' : Contour ℓ} {C : ℝ}
    (hc : c.IsLipschitzWith C)
    (hle : ∀ v w : ParamPoset ℓ, c'.stepFunction ↑v ↑w ≤ c.stepFunction ↑v ↑w) :
    c'.IsLipschitzWith C := fun v w ↦
  have hsymm : c'.symmDist ↑v ↑w ≤ c.symmDist ↑v ↑w := add_le_add (hle v w) (hle w v)
  ⟨ne_top_of_le_ne_top (hc v w).1 hsymm,
    (ENNReal.toReal_mono (hc v w).1 hsymm).trans (hc v w).2⟩

/-- Finite truncation preserves contour continuity. -/
theorem IsContinuous.truncate {c : Contour ℓ} (hc : c.IsContinuous)
    (Γ : Finset (ParamPoset ℓ)) : (c.truncate Γ).IsContinuous :=
  isContinuous_of_stepFunction_le hc fun v w ↦ stepFunction_truncate c Γ ↑v ↑w ▸ min_le_left _ _

/-- Finite truncation preserves `C`-Lipschitzness. -/
theorem IsLipschitzWith.truncate {c : Contour ℓ} {C : ℝ} (hc : c.IsLipschitzWith C)
    (Γ : Finset (ParamPoset ℓ)) : (c.truncate Γ).IsLipschitzWith C :=
  isLipschitzWith_of_stepFunction_le hc fun v w ↦ stepFunction_truncate c Γ ↑v ↑w ▸ min_le_left _ _

/-- Join translation preserves contour continuity. -/
theorem IsContinuous.translate {c : Contour ℓ} (hc : c.IsContinuous) (x : ExtParamPoset ℓ) :
    (c.translate x).IsContinuous :=
  isContinuous_of_stepFunction_le hc fun v w ↦
    stepFunction_translate c x ↑v ↑w ▸ c.stepFunction_antitone_left le_sup_left ↑w

/-- Join translation preserves `C`-Lipschitzness. -/
theorem IsLipschitzWith.translate {c : Contour ℓ} {C : ℝ} (hc : c.IsLipschitzWith C)
    (x : ExtParamPoset ℓ) : (c.translate x).IsLipschitzWith C :=
  isLipschitzWith_of_stepFunction_le hc fun v w ↦
    stepFunction_translate c x ↑v ↑w ▸ c.stepFunction_antitone_left le_sup_left ↑w

private lemma midpoint_nnreal_strict {s t : ℝ≥0} (hst : s < t) :
    s < (s + t) / 2 ∧ (s + t) / 2 < t := by
  rw [← NNReal.coe_lt_coe] at hst
  exact ⟨NNReal.coe_lt_coe.mp (by push_cast; linarith),
    NNReal.coe_lt_coe.mp (by push_cast; linarith)⟩

private lemma isOpen_reparam_of_step {f : ℝ≥0 → ℝ≥0∞} (hf : IsContourType f)
    (hf_pos : ∀ {t : ℝ≥0}, 0 < t → 0 < f t) (g : ParamPoset ℓ → ℝ≥0∞)
    (hg_open : ∀ {r : ℝ≥0}, 0 < r → IsOpen {w : ParamPoset ℓ | g w < (r : ℝ≥0∞)}) (t : ℝ≥0) :
    IsOpen {w : ParamPoset ℓ | ∃ s : ℝ≥0, s < t ∧ g w ≤ f s} := by
  rw [isOpen_iff_forall_mem_open]
  rintro w ⟨s, hst, hle⟩
  let s' : ℝ≥0 := (s + t) / 2
  obtain ⟨hs_lt, hs'_lt⟩ := midpoint_nnreal_strict hst
  rcases eq_or_ne (f s') ⊤ with htop | hne
  · exact ⟨Set.univ, fun _ _ ↦ ⟨s', hs'_lt, htop ▸ le_top⟩, isOpen_univ, Set.mem_univ w⟩
  · have hfs_lt : f s < f s' := by
      have h := hf.superadditive s (s' - s); rw [add_tsub_cancel_of_le hs_lt.le] at h
      exact lt_of_lt_of_le
        (ENNReal.lt_add_right (ne_top_of_le_ne_top hne (hf.mono hs_lt.le))
          (hf_pos (tsub_pos_of_lt hs_lt)).ne') h
    let r : ℝ≥0 := (f s').toNNReal
    have hr_eq : (r : ℝ≥0∞) = f s' := ENNReal.coe_toNNReal hne
    refine ⟨{u : ParamPoset ℓ | g u < (r : ℝ≥0∞)}, fun u hu ↦ ⟨s', hs'_lt, (hr_eq ▸ hu).le⟩,
      hg_open (ENNReal.coe_pos.mp (hr_eq ▸ lt_of_le_of_lt bot_le hfs_lt)), ?_⟩
    change g w < ↑r; rw [hr_eq]; exact lt_of_le_of_lt hle hfs_lt

/-- Time-reparameterization by a contour-type function strictly positive on `(0, ∞)` preserves
contour continuity. -/
theorem IsContinuous.reparam {c : Contour ℓ} (hc : c.IsContinuous)
    {f : ℝ≥0 → ℝ≥0∞} (hf : IsContourType f) (hf_pos : ∀ {t : ℝ≥0}, 0 < t → 0 < f t) :
    (c.reparam f hf).IsContinuous := by
  rw [isContinuous_iff_isOpen_subbase]; intro v t _
  have hsub := (isContinuous_iff_isOpen_subbase c).mp hc
  refine ⟨?_, ?_⟩
  · convert isOpen_reparam_of_step hf hf_pos _ (fun hr ↦ (hsub v hr).1) t using 1
    ext w; exact c.stepFunction_reparam_lt_coe_iff f hf ↑v ↑w t
  · convert isOpen_reparam_of_step hf hf_pos _ (fun hr ↦ (hsub v hr).2) t using 1
    ext w; exact c.stepFunction_reparam_lt_coe_iff f hf ↑w ↑v t

/-- If `c` is `C`-Lipschitz and `D * f t ≥ t` for all `t > 0`, then `c.reparam f hf` is
`(C * D)`-Lipschitz. -/
theorem IsLipschitzWith.reparam {c : Contour ℓ} {C : ℝ} (hc : c.IsLipschitzWith C)
    {f : ℝ≥0 → ℝ≥0∞} (hf : IsContourType f) {D : ℝ}
    (hD : ∀ {t : ℝ≥0}, 0 < t → (t : ℝ≥0∞) ≤ ENNReal.ofReal D * f t) :
    (c.reparam f hf).IsLipschitzWith (C * D) := by
  have hD_pos : 0 < D := ENNReal.ofReal_ne_zero_iff.mp fun h0 ↦ by
    have h1 := hD zero_lt_one; rw [h0, zero_mul] at h1; exact absurd h1 (by simp)
  let D₀ : ℝ≥0 := ⟨D, hD_pos.le⟩
  have hD₀_pos : 0 < D₀ := NNReal.coe_pos.mp hD_pos
  have hD₀_eq : ENNReal.ofReal D = (D₀ : ℝ≥0∞) := ENNReal.ofReal_eq_coe_nnreal hD_pos.le
  have hstep : ∀ x y : ParamPoset ℓ,
      (c.reparam f hf).stepFunction (x : ExtParamPoset ℓ) ↑y ≤
        (D₀ : ℝ≥0∞) * c.stepFunction ↑x ↑y := fun x y ↦ by
    rcases eq_top_or_lt_top (c.stepFunction (x : ExtParamPoset ℓ) ↑y) with htop | hlt
    · rw [htop, ENNReal.mul_top (ENNReal.coe_ne_zero.mpr hD₀_pos.ne')]; exact le_top
    · set a : ℝ≥0 := (c.stepFunction (x : ExtParamPoset ℓ) ↑y).toNNReal
      have ha_eq : (a : ℝ≥0∞) = c.stepFunction ↑x ↑y := ENNReal.coe_toNNReal hlt.ne
      rw [← ha_eq]
      rcases eq_or_ne a 0 with ha0 | ha_ne
      · rw [ha0, ENNReal.coe_zero, mul_zero, ← ENNReal.coe_zero, stepFunction_le_coe_iff,
          reparam_apply, le_actENNReal_iff_stepFunction_le, ← ha_eq, ha0, ENNReal.coe_zero]
        exact bot_le
      · rw [← ENNReal.coe_mul, stepFunction_le_coe_iff, reparam_apply,
          le_actENNReal_iff_stepFunction_le, ← ha_eq]
        have hmul := hD (mul_pos hD₀_pos (pos_iff_ne_zero.mpr ha_ne))
        rwa [hD₀_eq, ENNReal.coe_mul,
          ENNReal.mul_le_mul_iff_right (ENNReal.coe_ne_zero.mpr hD₀_pos.ne')
            ENNReal.coe_ne_top] at hmul
  intro v w
  have hsymm_le : (c.reparam f hf).symmDist (v : ExtParamPoset ℓ) ↑w ≤
      (D₀ : ℝ≥0∞) * c.symmDist ↑v ↑w := by
    simpa only [symmDist_def, mul_add] using add_le_add (hstep v w) (hstep w v)
  have hmul_ne : (D₀ : ℝ≥0∞) * c.symmDist ↑v ↑w ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.coe_ne_top (hc v w).1
  refine ⟨ne_top_of_le_ne_top hmul_ne hsymm_le, ?_⟩
  have hreal_le : ((c.reparam f hf).symmDist ↑v ↑w).toReal ≤ D * (c.symmDist ↑v ↑w).toReal := by
    have hmono := ENNReal.toReal_mono hmul_ne hsymm_le
    rwa [ENNReal.toReal_mul, ENNReal.coe_toReal] at hmono
  linarith [mul_le_mul_of_nonneg_left (hc v w).2 hD_pos.le]

end Contour

end Papers.arxiv_2608_14915.Persistence
