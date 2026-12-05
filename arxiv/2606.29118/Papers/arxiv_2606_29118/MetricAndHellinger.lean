module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Brian Keith-Norambuena, "An
   Information-Geometric Justification for Composite Coherence in Event-Based Narrative
   Extraction", arXiv:2606.29118 (v1), https://arxiv.org/abs/2606.29118v1. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.FisherInformation.FisherRao.Geodesics
public import PaperLib.InformationTheory.KullbackLeibler.JensenShannonBounds
public import PaperLib.InformationTheory.KullbackLeibler.JensenShannonExpansion
public import PaperLib.InformationTheory.KullbackLeibler.FiniteJensenShannon
public import Papers.arxiv_2606_29118.Combinators
public import Papers.arxiv_2606_29118.InformationTheoryConnections

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Metric Structure of Bounded Dissimilarities and Hellinger Bounds

Formalization of Section 5.3 of arXiv:2606.29118v1, all proved under standard Lean axioms:

- **Bounded dissimilarity metrics (Proposition `prop:bounded-metrics`, Parts 1–2)**:
  For normalized bounded metrics $d_1, d_2 \in [0, 1]$ (in particular
  $d_1 = d_{\mathrm{ang}}/\pi$ on $\mathbb{S}$ and $d_2 = d_{\mathrm{JS}, 2}$ on
  $\Delta_\iota$), $1 - C_{\mathrm{AM}} = (d_1 + d_2)/2$ and
  $1 - C_{\min} = \max(d_1, d_2)$ satisfy all metric axioms on single and product spaces.
- **Triangle-inequality counterexamples for $1 - C_{\mathrm{GM}}$ (Proposition
  `prop:bounded-metrics`, Part 3 & Figure `fig:triangle-violation`)**:
  - Abstract three-point metric space on `Fin 3` with $(d_1, d_2)$ matching
    $(0.01, 0.99)$, $(0.01, 0.01)$, $(0.02, 1.00)$ and strict violation
    $D_{\mathrm{GM}}(x, z) = 1 > 0.901 + 0.010 > D_{\mathrm{GM}}(x, y) + D_{\mathrm{GM}}(y, z)$.
  - Genuine domain realization on $\mathbb{S} \times \Delta_2$ for any real inner product
    space $E$ with $2 \le \dim E$, using great-circle embeddings at angles $0, \pi/100, \pi/50$
    and topic vectors $(1, 0)$, $(1/100, 99/100)$, $(0, 1)$.
  - Open-simplex perturbation on $\mathbb{S} \times \Delta_2^\circ$ (`OpenProbSimplex (Fin 2)`)
    obtained by continuity of `finiteJSDistBase2`.
- **Hellinger distance and topic-cost sandwich (Proposition `prop:hellinger`)**:
  Unhalved Hellinger distance $H(p, q) = (\sum_k (\sqrt{p_k} - \sqrt{q_k})^2)^{1/2}$, exact
  chord identities $H^2 = 2(1 - \mathrm{BC})$ and $H = 2\sin(d_{\mathrm{FR}}/2)$, exact finite-
  distance sandwich $H / (2\sqrt{\ln 2}) \le d_{\mathrm{JS}, 2} \le H / \sqrt{2\ln 2}$ (with
  the tighter lower bound $H/\sqrt{2} \le d_{\mathrm{JS}, 2}$), first-order diagonal
  tightness ($d_{\mathrm{JS}, 2} - H / \sqrt{2\ln 2} = O(t^3)$ and
  $D_{\mathrm{JS}} - H^2 / 2 = O(t^4)$), topic-cost sandwich for $H < \sqrt{2\ln 2}$,
  pointwise Fisher–Rao bound $d_{\mathrm{JS}, 2} \le d_{\mathrm{FR}} / \sqrt{2\ln 2}$, and the
  disjoint-support counterexample showing $1 - H/\sqrt{2\ln 2} < 0$.

## Source correspondence

In `coherence_metric_paper_arxiv.tex` (`arXiv:2606.29118v1`):
- Section 5.3: `IsRealMetric`, `normAngularDist`, `dissimAM`,
  `dissimMin`, `dissimGM`, `prodDissimAM`, `prodDissimMin`, `prodDissimGM`,
  `sphereSimplexDissimAM`, `sphereSimplexDissimMin`, `sphereSimplexDissimGM`,
  `isRealMetric_sphereSimplexDissimAM`, `isRealMetric_sphereSimplexDissimMin`,
  `threePointD₁`, `threePointD₂`, `threePoint_dissimGM_triangle_violation`,
  `exists_sphereSimplex_dissimGM_triangle_violation`,
  `exists_openProbSimplex_dissimGM_triangle_violation`.
- Section 5.3: `unhalvedHellinger`,
  `unhalvedHellinger_sq`, `unhalvedHellinger_eq_two_mul_sin`, `hellinger_sandwich`,
  `isBigO_finiteJSDistBase2_sub_unhalvedHellinger_pow_three`,
  `isBigO_finiteJSD_sub_half_sq_unhalvedHellinger`, `hellinger_topicCost_sandwich`,
  `finiteJSDistBase2_le_bhattacharyyaAngle_div_sqrt_two_log_two`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Convexity Filter Finset Real Set Topology
open scoped InnerProductSpace

namespace Papers.arxiv_2606_29118

/-! ### Section 1: Normalized Angular Metric and Bounded Dissimilarities
(Proposition `prop:bounded-metrics`, Parts 1–2) -/

section MetricStructure

/-- Normalized geodesic angular distance $d_{\mathrm{ang}}(u, v) / \pi \in [0, 1]$ on the
unit sphere $\mathbb{S} \subseteq E$. -/
def normAngularDist {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (u v : Metric.sphere (0 : E) 1) : ℝ :=
  angularDist u v / Real.pi

theorem normAngularDist_def {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (u v : Metric.sphere (0 : E) 1) :
    normAngularDist u v = angularDist u v / Real.pi := (rfl)

@[simp, grind =]
theorem normAngularDist_self {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (u : Metric.sphere (0 : E) 1) : normAngularDist u u = 0 := by
  simp [normAngularDist_def]

theorem normAngularDist_comm {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (u v : Metric.sphere (0 : E) 1) : normAngularDist u v = normAngularDist v u := by
  rw [normAngularDist_def, angularDist_comm, ← normAngularDist_def]

theorem normAngularDist_nonneg {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (u v : Metric.sphere (0 : E) 1) : 0 ≤ normAngularDist u v :=
  div_nonneg (angularDist_nonneg u v) Real.pi_pos.le

theorem normAngularDist_le_one {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (u v : Metric.sphere (0 : E) 1) : normAngularDist u v ≤ 1 :=
  (div_le_one Real.pi_pos).mpr (angularDist_le_pi u v)

theorem normAngularDist_mem_Icc {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (u v : Metric.sphere (0 : E) 1) : normAngularDist u v ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨normAngularDist_nonneg u v, normAngularDist_le_one u v⟩

@[simp]
theorem normAngularDist_eq_zero_iff {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (u v : Metric.sphere (0 : E) 1) : normAngularDist u v = 0 ↔ u = v := by
  rw [normAngularDist_def, div_eq_zero_iff, or_iff_left Real.pi_ne_zero,
    angularDist_eq_zero_iff]

theorem normAngularDist_triangle {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (u v w : Metric.sphere (0 : E) 1) :
    normAngularDist u w ≤ normAngularDist u v + normAngularDist v w := by
  rw [normAngularDist_def, normAngularDist_def, normAngularDist_def, ← add_div]
  exact div_le_div_of_nonneg_right (angularDist_triangle u v w) Real.pi_pos.le

theorem angularSim_eq_one_sub_normAngularDist {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (u v : Metric.sphere (0 : E) 1) :
    angularSim u v = 1 - normAngularDist u v := by
  rw [angularSim_def, normAngularDist_def]

theorem normAngularDist_eq_one_sub_angularSim {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (u v : Metric.sphere (0 : E) 1) :
    normAngularDist u v = 1 - angularSim u v := by
  rw [angularSim_eq_one_sub_normAngularDist]; ring

/-- Metric-space axioms on a real-valued distance function `d : X → X → ℝ`: nonnegativity,
indiscernibility of identicals, symmetry, and the triangle inequality. -/
def IsRealMetric {X : Type*} (d : X → X → ℝ) : Prop :=
  (∀ x y : X, 0 ≤ d x y) ∧
  (∀ x y : X, d x y = 0 ↔ x = y) ∧
  (∀ x y : X, d x y = d y x) ∧
  (∀ x y z : X, d x z ≤ d x y + d y z)

theorem isRealMetric_def {X : Type*} (d : X → X → ℝ) :
    IsRealMetric d = ((∀ x y : X, 0 ≤ d x y) ∧ (∀ x y : X, d x y = 0 ↔ x = y) ∧
      (∀ x y : X, d x y = d y x) ∧ (∀ x y z : X, d x z ≤ d x y + d y z)) := (rfl)

@[simp]
theorem isRealMetric_iff {X : Type*} (d : X → X → ℝ) :
    IsRealMetric d ↔ ((∀ x y : X, 0 ≤ d x y) ∧ (∀ x y : X, d x y = 0 ↔ x = y) ∧
      (∀ x y : X, d x y = d y x) ∧ (∀ x y z : X, d x z ≤ d x y + d y z)) := Iff.rfl

theorem IsRealMetric.nonneg {X : Type*} {d : X → X → ℝ} (hd : IsRealMetric d) (x y : X) :
    0 ≤ d x y := hd.1 x y

theorem IsRealMetric.eq_zero_iff {X : Type*} {d : X → X → ℝ} (hd : IsRealMetric d)
    (x y : X) : d x y = 0 ↔ x = y := hd.2.1 x y

theorem IsRealMetric.self {X : Type*} {d : X → X → ℝ} (hd : IsRealMetric d) (x : X) :
    d x x = 0 := (hd.eq_zero_iff x x).mpr rfl

theorem IsRealMetric.comm {X : Type*} {d : X → X → ℝ} (hd : IsRealMetric d) (x y : X) :
    d x y = d y x := hd.2.2.1 x y

theorem IsRealMetric.triangle {X : Type*} {d : X → X → ℝ} (hd : IsRealMetric d) (x y z : X) :
    d x z ≤ d x y + d y z := hd.2.2.2 x y z

/-- Any Mathlib `MetricSpace` distance satisfies `IsRealMetric`. -/
theorem isRealMetric_of_metricSpace {X : Type*} [MetricSpace X] :
    IsRealMetric (dist : X → X → ℝ) :=
  ⟨fun _ _ ↦ dist_nonneg, fun _ _ ↦ dist_eq_zero, dist_comm, dist_triangle⟩

/-- Construct a Mathlib `MetricSpace` structure from any `IsRealMetric` distance function. -/
@[instance_reducible]
def IsRealMetric.toMetricSpace {X : Type*} {d : X → X → ℝ} (hd : IsRealMetric d) :
    MetricSpace X :=
  let _ : PseudoMetricSpace X :=
    { dist := d
      dist_self := hd.self
      dist_comm := hd.comm
      dist_triangle := hd.triangle }
  MetricSpace.mk fun h ↦ (hd.eq_zero_iff _ _).mp h

theorem isRealMetric_normAngularDist {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] :
    IsRealMetric (normAngularDist : Metric.sphere (0 : E) 1 → Metric.sphere (0 : E) 1 → ℝ) :=
  ⟨normAngularDist_nonneg, normAngularDist_eq_zero_iff, normAngularDist_comm,
    normAngularDist_triangle⟩

theorem isRealMetric_finiteJSDistBase2 {ι : Type*} [Fintype ι] :
    IsRealMetric (InformationTheory.finiteJSDistBase2 :
      InformationTheory.ProbSimplex ι → InformationTheory.ProbSimplex ι → ℝ) :=
  ⟨InformationTheory.finiteJSDistBase2_nonneg, InformationTheory.finiteJSDistBase2_eq_zero_iff,
    InformationTheory.finiteJSDistBase2_comm, InformationTheory.finiteJSDistBase2_triangle⟩

/-- Arithmetic-mean dissimilarity $1 - C_{\mathrm{AM}}(1 - d_1, 1 - d_2)$. -/
def dissimAM {X : Type*} (d₁ d₂ : X → X → ℝ) (x y : X) : ℝ :=
  1 - coherenceAM (1 - d₁ x y) (1 - d₂ x y)

theorem dissimAM_def {X : Type*} (d₁ d₂ : X → X → ℝ) (x y : X) :
    dissimAM d₁ d₂ x y = 1 - coherenceAM (1 - d₁ x y) (1 - d₂ x y) := (rfl)

theorem dissimAM_eq_half_add {X : Type*} (d₁ d₂ : X → X → ℝ) (x y : X) :
    dissimAM d₁ d₂ x y = (d₁ x y + d₂ x y) / 2 := by
  rw [dissimAM_def, coherenceAM_def]; ring

/-- Minimum-coherence dissimilarity $1 - C_{\min}(1 - d_1, 1 - d_2)$. -/
def dissimMin {X : Type*} (d₁ d₂ : X → X → ℝ) (x y : X) : ℝ :=
  1 - coherenceMin (1 - d₁ x y) (1 - d₂ x y)

theorem dissimMin_def {X : Type*} (d₁ d₂ : X → X → ℝ) (x y : X) :
    dissimMin d₁ d₂ x y = 1 - coherenceMin (1 - d₁ x y) (1 - d₂ x y) := (rfl)

theorem dissimMin_eq_max {X : Type*} (d₁ d₂ : X → X → ℝ) (x y : X) :
    dissimMin d₁ d₂ x y = max (d₁ x y) (d₂ x y) := by
  rw [dissimMin_def, coherenceMin_def]
  rcases le_total (d₁ x y) (d₂ x y) with h | h
  · rw [min_eq_right (by linarith), max_eq_right h]; ring
  · rw [min_eq_left (by linarith), max_eq_left h]; ring

/-- Geometric-mean dissimilarity $D_{\mathrm{GM}} = 1 - C_{\mathrm{GM}}(1 - d_1, 1 - d_2)$. -/
def dissimGM {X : Type*} (d₁ d₂ : X → X → ℝ) (x y : X) : ℝ :=
  1 - coherenceGM (1 - d₁ x y) (1 - d₂ x y)

theorem dissimGM_def {X : Type*} (d₁ d₂ : X → X → ℝ) (x y : X) :
    dissimGM d₁ d₂ x y = 1 - coherenceGM (1 - d₁ x y) (1 - d₂ x y) := (rfl)

/-- **Proposition `prop:bounded-metrics`, Part (1) (single space)**: for any two metrics
$d_1, d_2$ on `X`, $1 - C_{\mathrm{AM}}(1 - d_1, 1 - d_2) = (d_1 + d_2) / 2$ is a metric. -/
theorem isRealMetric_dissimAM {X : Type*} {d₁ d₂ : X → X → ℝ}
    (h₁ : IsRealMetric d₁) (h₂ : IsRealMetric d₂) :
    IsRealMetric (dissimAM d₁ d₂) := by
  refine ⟨fun x y ↦ ?_, fun x y ↦ ?_, fun x y ↦ ?_, fun x y z ↦ ?_⟩
  · rw [dissimAM_eq_half_add]
    exact div_nonneg (add_nonneg (h₁.nonneg x y) (h₂.nonneg x y)) zero_le_two
  · rw [dissimAM_eq_half_add, div_eq_zero_iff, or_iff_left two_ne_zero]
    constructor
    · intro hsum
      have hd₁ : d₁ x y = 0 := by linarith [h₁.nonneg x y, h₂.nonneg x y]
      exact (h₁.eq_zero_iff x y).mp hd₁
    · rintro rfl; rw [h₁.self, h₂.self, add_zero]
  · rw [dissimAM_eq_half_add, dissimAM_eq_half_add, h₁.comm, h₂.comm]
  · rw [dissimAM_eq_half_add, dissimAM_eq_half_add, dissimAM_eq_half_add]
    linarith [h₁.triangle x y z, h₂.triangle x y z]

/-- **Proposition `prop:bounded-metrics`, Part (2) (single space)**: for any two metrics
$d_1, d_2$ on `X`, $1 - C_{\min}(1 - d_1, 1 - d_2) = \max(d_1, d_2)$ is a metric. -/
theorem isRealMetric_dissimMin {X : Type*} {d₁ d₂ : X → X → ℝ}
    (h₁ : IsRealMetric d₁) (h₂ : IsRealMetric d₂) :
    IsRealMetric (dissimMin d₁ d₂) := by
  refine ⟨fun x y ↦ ?_, fun x y ↦ ?_, fun x y ↦ ?_, fun x y z ↦ ?_⟩
  · rw [dissimMin_eq_max]
    exact le_max_of_le_left (h₁.nonneg x y)
  · rw [dissimMin_eq_max]
    constructor
    · intro hmax
      have hd₁ : d₁ x y = 0 := le_antisymm (le_trans (le_max_left _ _) hmax.le) (h₁.nonneg x y)
      exact (h₁.eq_zero_iff x y).mp hd₁
    · rintro rfl; rw [h₁.self, h₂.self, max_self]
  · rw [dissimMin_eq_max, dissimMin_eq_max, h₁.comm, h₂.comm]
  · rw [dissimMin_eq_max, dissimMin_eq_max, dissimMin_eq_max, max_le_iff]
    exact ⟨le_trans (h₁.triangle x y z) (add_le_add (le_max_left _ _) (le_max_left _ _)),
      le_trans (h₂.triangle x y z) (add_le_add (le_max_right _ _) (le_max_right _ _))⟩

/-- Arithmetic-mean dissimilarity on a product space $X_1 \times X_2$. -/
def prodDissimAM {X₁ X₂ : Type*} (d₁ : X₁ → X₁ → ℝ) (d₂ : X₂ → X₂ → ℝ)
    (x y : X₁ × X₂) : ℝ :=
  dissimAM (fun a b ↦ d₁ a.1 b.1) (fun a b ↦ d₂ a.2 b.2) x y

theorem prodDissimAM_def {X₁ X₂ : Type*} (d₁ : X₁ → X₁ → ℝ) (d₂ : X₂ → X₂ → ℝ)
    (x y : X₁ × X₂) :
    prodDissimAM d₁ d₂ x y = 1 - coherenceAM (1 - d₁ x.1 y.1) (1 - d₂ x.2 y.2) := (rfl)

theorem prodDissimAM_eq_half_add {X₁ X₂ : Type*} (d₁ : X₁ → X₁ → ℝ) (d₂ : X₂ → X₂ → ℝ)
    (x y : X₁ × X₂) :
    prodDissimAM d₁ d₂ x y = (d₁ x.1 y.1 + d₂ x.2 y.2) / 2 :=
  dissimAM_eq_half_add _ _ x y

/-- Minimum-coherence dissimilarity on a product space $X_1 \times X_2$. -/
def prodDissimMin {X₁ X₂ : Type*} (d₁ : X₁ → X₁ → ℝ) (d₂ : X₂ → X₂ → ℝ)
    (x y : X₁ × X₂) : ℝ :=
  dissimMin (fun a b ↦ d₁ a.1 b.1) (fun a b ↦ d₂ a.2 b.2) x y

theorem prodDissimMin_def {X₁ X₂ : Type*} (d₁ : X₁ → X₁ → ℝ) (d₂ : X₂ → X₂ → ℝ)
    (x y : X₁ × X₂) :
    prodDissimMin d₁ d₂ x y = 1 - coherenceMin (1 - d₁ x.1 y.1) (1 - d₂ x.2 y.2) := (rfl)

theorem prodDissimMin_eq_max {X₁ X₂ : Type*} (d₁ : X₁ → X₁ → ℝ) (d₂ : X₂ → X₂ → ℝ)
    (x y : X₁ × X₂) :
    prodDissimMin d₁ d₂ x y = max (d₁ x.1 y.1) (d₂ x.2 y.2) :=
  dissimMin_eq_max _ _ x y

/-- Geometric-mean dissimilarity on a product space $X_1 \times X_2$. -/
def prodDissimGM {X₁ X₂ : Type*} (d₁ : X₁ → X₁ → ℝ) (d₂ : X₂ → X₂ → ℝ)
    (x y : X₁ × X₂) : ℝ :=
  dissimGM (fun a b ↦ d₁ a.1 b.1) (fun a b ↦ d₂ a.2 b.2) x y

theorem prodDissimGM_def {X₁ X₂ : Type*} (d₁ : X₁ → X₁ → ℝ) (d₂ : X₂ → X₂ → ℝ)
    (x y : X₁ × X₂) :
    prodDissimGM d₁ d₂ x y = 1 - coherenceGM (1 - d₁ x.1 y.1) (1 - d₂ x.2 y.2) := (rfl)

/-- **Proposition `prop:bounded-metrics`, Part (1) (product space)**: for any metrics `d₁` on
`X₁` and `d₂` on `X₂`, `prodDissimAM d₁ d₂` is a proper metric (scaled $\ell^1$ product). -/
theorem isRealMetric_prodDissimAM {X₁ X₂ : Type*} {d₁ : X₁ → X₁ → ℝ} {d₂ : X₂ → X₂ → ℝ}
    (h₁ : IsRealMetric d₁) (h₂ : IsRealMetric d₂) :
    IsRealMetric (prodDissimAM d₁ d₂) := by
  refine ⟨fun x y ↦ ?_, fun x y ↦ ?_, fun x y ↦ ?_, fun x y z ↦ ?_⟩
  · rw [prodDissimAM_eq_half_add]
    exact div_nonneg (add_nonneg (h₁.nonneg x.1 y.1) (h₂.nonneg x.2 y.2)) zero_le_two
  · rw [prodDissimAM_eq_half_add, div_eq_zero_iff, or_iff_left two_ne_zero]
    constructor
    · intro hsum
      have hd₁ : d₁ x.1 y.1 = 0 := by linarith [h₁.nonneg x.1 y.1, h₂.nonneg x.2 y.2]
      have hd₂ : d₂ x.2 y.2 = 0 := by linarith [h₁.nonneg x.1 y.1, h₂.nonneg x.2 y.2]
      exact Prod.ext ((h₁.eq_zero_iff x.1 y.1).mp hd₁) ((h₂.eq_zero_iff x.2 y.2).mp hd₂)
    · rintro rfl; rw [h₁.self, h₂.self, add_zero]
  · rw [prodDissimAM_eq_half_add, prodDissimAM_eq_half_add, h₁.comm, h₂.comm]
  · rw [prodDissimAM_eq_half_add, prodDissimAM_eq_half_add, prodDissimAM_eq_half_add]
    linarith [h₁.triangle x.1 y.1 z.1, h₂.triangle x.2 y.2 z.2]

/-- **Proposition `prop:bounded-metrics`, Part (2) (product space)**: for any metrics `d₁` on
`X₁` and `d₂` on `X₂`, `prodDissimMin d₁ d₂` is a proper metric ($\ell^\infty$ product). -/
theorem isRealMetric_prodDissimMin {X₁ X₂ : Type*} {d₁ : X₁ → X₁ → ℝ} {d₂ : X₂ → X₂ → ℝ}
    (h₁ : IsRealMetric d₁) (h₂ : IsRealMetric d₂) :
    IsRealMetric (prodDissimMin d₁ d₂) := by
  refine ⟨fun x y ↦ ?_, fun x y ↦ ?_, fun x y ↦ ?_, fun x y z ↦ ?_⟩
  · rw [prodDissimMin_eq_max]
    exact le_max_of_le_left (h₁.nonneg x.1 y.1)
  · rw [prodDissimMin_eq_max]
    constructor
    · intro hmax
      have hd₁ : d₁ x.1 y.1 = 0 :=
        le_antisymm (le_trans (le_max_left _ _) hmax.le) (h₁.nonneg x.1 y.1)
      have hd₂ : d₂ x.2 y.2 = 0 :=
        le_antisymm (le_trans (le_max_right _ _) hmax.le) (h₂.nonneg x.2 y.2)
      exact Prod.ext ((h₁.eq_zero_iff x.1 y.1).mp hd₁) ((h₂.eq_zero_iff x.2 y.2).mp hd₂)
    · rintro rfl; rw [h₁.self, h₂.self, max_self]
  · rw [prodDissimMin_eq_max, prodDissimMin_eq_max, h₁.comm, h₂.comm]
  · rw [prodDissimMin_eq_max, prodDissimMin_eq_max, prodDissimMin_eq_max, max_le_iff]
    exact ⟨le_trans (h₁.triangle x.1 y.1 z.1) (add_le_add (le_max_left _ _) (le_max_left _ _)),
      le_trans (h₂.triangle x.2 y.2 z.2) (add_le_add (le_max_right _ _) (le_max_right _ _))⟩

/-- Symmetry, nonnegativity, and identity of indiscernibles hold for `prodDissimGM` whenever
`d₁, d₂` are $[0, 1]$-valued metrics. -/
theorem prodDissimGM_nonneg {X₁ X₂ : Type*} {d₁ : X₁ → X₁ → ℝ} {d₂ : X₂ → X₂ → ℝ}
    (hb₁ : ∀ x y, d₁ x y ∈ Set.Icc (0 : ℝ) 1) (hb₂ : ∀ x y, d₂ x y ∈ Set.Icc (0 : ℝ) 1)
    (x y : X₁ × X₂) : 0 ≤ prodDissimGM d₁ d₂ x y := by
  rw [prodDissimGM_def, sub_nonneg]
  have hmem := coherenceGM_mem_Icc
    (show 1 - d₁ x.1 y.1 ∈ Set.Icc (0 : ℝ) 1 from
      ⟨sub_nonneg.mpr (hb₁ x.1 y.1).2, sub_le_self _ (hb₁ x.1 y.1).1⟩)
    (show 1 - d₂ x.2 y.2 ∈ Set.Icc (0 : ℝ) 1 from
      ⟨sub_nonneg.mpr (hb₂ x.2 y.2).2, sub_le_self _ (hb₂ x.2 y.2).1⟩)
  exact hmem.2

theorem prodDissimGM_comm {X₁ X₂ : Type*} {d₁ : X₁ → X₁ → ℝ} {d₂ : X₂ → X₂ → ℝ}
    (h₁ : IsRealMetric d₁) (h₂ : IsRealMetric d₂) (x y : X₁ × X₂) :
    prodDissimGM d₁ d₂ x y = prodDissimGM d₁ d₂ y x := by
  rw [prodDissimGM_def, prodDissimGM_def, h₁.comm, h₂.comm]

theorem prodDissimGM_eq_zero_iff {X₁ X₂ : Type*} {d₁ : X₁ → X₁ → ℝ} {d₂ : X₂ → X₂ → ℝ}
    (h₁ : IsRealMetric d₁) (h₂ : IsRealMetric d₂)
    (hb₁ : ∀ x y, d₁ x y ≤ 1) (hb₂ : ∀ x y, d₂ x y ≤ 1) (x y : X₁ × X₂) :
    prodDissimGM d₁ d₂ x y = 0 ↔ x = y := by
  rw [prodDissimGM_def, sub_eq_zero, eq_comm, coherenceGM_def]
  have ha0 : 0 ≤ 1 - d₁ x.1 y.1 := sub_nonneg.mpr (hb₁ x.1 y.1)
  have ha1 : 1 - d₁ x.1 y.1 ≤ 1 := sub_le_self _ (h₁.nonneg x.1 y.1)
  have hb0 : 0 ≤ 1 - d₂ x.2 y.2 := sub_nonneg.mpr (hb₂ x.2 y.2)
  have hb1 : 1 - d₂ x.2 y.2 ≤ 1 := sub_le_self _ (h₂.nonneg x.2 y.2)
  constructor
  · intro hsqrt
    have hmul : (1 - d₁ x.1 y.1) * (1 - d₂ x.2 y.2) = 1 := by
      have hsq := congrArg (· ^ 2) hsqrt
      rwa [Real.sq_sqrt (mul_nonneg ha0 hb0), one_pow] at hsq
    have hge1 : 1 ≤ 1 - d₁ x.1 y.1 := by
      nlinarith [mul_le_of_le_one_right ha0 hb1]
    have hge2 : 1 ≤ 1 - d₂ x.2 y.2 := by
      nlinarith [mul_le_of_le_one_left hb0 ha1]
    have hd₁ : d₁ x.1 y.1 = 0 := le_antisymm (by linarith) (h₁.nonneg x.1 y.1)
    have hd₂ : d₂ x.2 y.2 = 0 := le_antisymm (by linarith) (h₂.nonneg x.2 y.2)
    exact Prod.ext ((h₁.eq_zero_iff x.1 y.1).mp hd₁) ((h₂.eq_zero_iff x.2 y.2).mp hd₂)
  · rintro rfl
    rw [h₁.self, h₂.self, sub_zero, mul_one, Real.sqrt_one]

section ConcreteProduct

variable {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [Fintype ι]

/-- Concrete AM dissimilarity $1 - C_{\mathrm{AM}}(A, T) = (d_{\mathrm{ang}}/\pi +
d_{\mathrm{JS}, 2})/2$ on $\mathbb{S} \times \Delta_\iota$. -/
def sphereSimplexDissimAM
    (x y : Metric.sphere (0 : E) 1 × InformationTheory.ProbSimplex ι) : ℝ :=
  prodDissimAM (normAngularDist (E := E)) (InformationTheory.finiteJSDistBase2 (ι := ι)) x y

theorem sphereSimplexDissimAM_def
    (x y : Metric.sphere (0 : E) 1 × InformationTheory.ProbSimplex ι) :
    sphereSimplexDissimAM x y =
      prodDissimAM (normAngularDist (E := E)) (InformationTheory.finiteJSDistBase2 (ι := ι))
        x y := (rfl)

theorem sphereSimplexDissimAM_eq_one_sub_coherenceAM
    (x y : Metric.sphere (0 : E) 1 × InformationTheory.ProbSimplex ι) :
    sphereSimplexDissimAM x y = 1 - coherenceAM (angularSim x.1 y.1) (topicSim x.2 y.2) := by
  rw [sphereSimplexDissimAM_def, prodDissimAM_def, angularSim_eq_one_sub_normAngularDist,
    topicSim_def]

/-- Concrete $\min$ dissimilarity $1 - C_{\min}(A, T) = \max(d_{\mathrm{ang}}/\pi,
d_{\mathrm{JS}, 2})$ on $\mathbb{S} \times \Delta_\iota$. -/
def sphereSimplexDissimMin
    (x y : Metric.sphere (0 : E) 1 × InformationTheory.ProbSimplex ι) : ℝ :=
  prodDissimMin (normAngularDist (E := E)) (InformationTheory.finiteJSDistBase2 (ι := ι)) x y

theorem sphereSimplexDissimMin_def
    (x y : Metric.sphere (0 : E) 1 × InformationTheory.ProbSimplex ι) :
    sphereSimplexDissimMin x y =
      prodDissimMin (normAngularDist (E := E)) (InformationTheory.finiteJSDistBase2 (ι := ι))
        x y := (rfl)

theorem sphereSimplexDissimMin_eq_one_sub_coherenceMin
    (x y : Metric.sphere (0 : E) 1 × InformationTheory.ProbSimplex ι) :
    sphereSimplexDissimMin x y = 1 - coherenceMin (angularSim x.1 y.1) (topicSim x.2 y.2) := by
  rw [sphereSimplexDissimMin_def, prodDissimMin_def, angularSim_eq_one_sub_normAngularDist,
    topicSim_def]

/-- Concrete GM dissimilarity $D_{\mathrm{GM}} = 1 - C_{\mathrm{GM}}(A, T)$ on
$\mathbb{S} \times \Delta_\iota$. -/
def sphereSimplexDissimGM
    (x y : Metric.sphere (0 : E) 1 × InformationTheory.ProbSimplex ι) : ℝ :=
  prodDissimGM (normAngularDist (E := E)) (InformationTheory.finiteJSDistBase2 (ι := ι)) x y

theorem sphereSimplexDissimGM_def
    (x y : Metric.sphere (0 : E) 1 × InformationTheory.ProbSimplex ι) :
    sphereSimplexDissimGM x y =
      prodDissimGM (normAngularDist (E := E)) (InformationTheory.finiteJSDistBase2 (ι := ι))
        x y := (rfl)

theorem sphereSimplexDissimGM_eq_one_sub_compositeCoherence
    (x y : Metric.sphere (0 : E) 1 × InformationTheory.ProbSimplex ι) :
    sphereSimplexDissimGM x y = 1 - compositeCoherence x.1 y.1 x.2 y.2 := by
  rw [sphereSimplexDissimGM_def, prodDissimGM_def, compositeCoherence_def,
    angularSim_eq_one_sub_normAngularDist, topicSim_def]

/-- **Proposition `prop:bounded-metrics`, Part (1) on $\mathbb{S} \times \Delta_\iota$**. -/
theorem isRealMetric_sphereSimplexDissimAM :
    IsRealMetric (sphereSimplexDissimAM (E := E) (ι := ι)) :=
  isRealMetric_prodDissimAM isRealMetric_normAngularDist isRealMetric_finiteJSDistBase2

/-- **Proposition `prop:bounded-metrics`, Part (2) on $\mathbb{S} \times \Delta_\iota$**. -/
theorem isRealMetric_sphereSimplexDissimMin :
    IsRealMetric (sphereSimplexDissimMin (E := E) (ι := ι)) :=
  isRealMetric_prodDissimMin isRealMetric_normAngularDist isRealMetric_finiteJSDistBase2

theorem sphereSimplexDissimGM_nonneg
    (x y : Metric.sphere (0 : E) 1 × InformationTheory.ProbSimplex ι) :
    0 ≤ sphereSimplexDissimGM x y :=
  prodDissimGM_nonneg normAngularDist_mem_Icc
    (fun p q ↦ ⟨InformationTheory.finiteJSDistBase2_nonneg p q,
      InformationTheory.finiteJSDistBase2_le_one p q⟩) x y

theorem sphereSimplexDissimGM_comm
    (x y : Metric.sphere (0 : E) 1 × InformationTheory.ProbSimplex ι) :
    sphereSimplexDissimGM x y = sphereSimplexDissimGM y x :=
  prodDissimGM_comm isRealMetric_normAngularDist isRealMetric_finiteJSDistBase2 x y

theorem sphereSimplexDissimGM_eq_zero_iff
    (x y : Metric.sphere (0 : E) 1 × InformationTheory.ProbSimplex ι) :
    sphereSimplexDissimGM x y = 0 ↔ x = y :=
  prodDissimGM_eq_zero_iff isRealMetric_normAngularDist isRealMetric_finiteJSDistBase2
    normAngularDist_le_one InformationTheory.finiteJSDistBase2_le_one x y

theorem continuous_sphereSimplexDissimGM :
    Continuous (fun xy : (Metric.sphere (0 : E) 1 × InformationTheory.ProbSimplex ι) ×
        (Metric.sphere (0 : E) 1 × InformationTheory.ProbSimplex ι) ↦
      sphereSimplexDissimGM xy.1 xy.2) := by
  have h : (fun xy : (Metric.sphere (0 : E) 1 × InformationTheory.ProbSimplex ι) ×
        (Metric.sphere (0 : E) 1 × InformationTheory.ProbSimplex ι) ↦
      sphereSimplexDissimGM xy.1 xy.2) =
      fun xy ↦ 1 - √(angularSim xy.1.1 xy.2.1 * topicSim xy.1.2 xy.2.2) := by
    ext xy
    rw [sphereSimplexDissimGM_eq_one_sub_compositeCoherence, compositeCoherence_def,
      coherenceGM_def]
  rw [h]
  have hA : Continuous (fun xy : (Metric.sphere (0 : E) 1 × InformationTheory.ProbSimplex ι) ×
        (Metric.sphere (0 : E) 1 × InformationTheory.ProbSimplex ι) ↦
      angularSim xy.1.1 xy.2.1) :=
    continuous_angularSim.comp
      ((continuous_fst.comp continuous_fst).prodMk (continuous_fst.comp continuous_snd))
  have hT : Continuous (fun xy : (Metric.sphere (0 : E) 1 × InformationTheory.ProbSimplex ι) ×
        (Metric.sphere (0 : E) 1 × InformationTheory.ProbSimplex ι) ↦
      topicSim xy.1.2 xy.2.2) :=
    (continuous_topicSim (ι := ι)).comp
      ((continuous_snd.comp continuous_fst).prodMk (continuous_snd.comp continuous_snd))
  exact continuous_const.sub (hA.mul hT).sqrt

end ConcreteProduct

end MetricStructure

/-! ### Section 2: Triangle-Inequality Counterexamples for `1 - C_GM`
(Proposition `prop:bounded-metrics`, Part 3 & Figure `fig:triangle-violation`) -/

section Counterexamples

/-- Abstract three-point first-channel metric $d_1$ on `Fin 3` with pairwise distances
$(0.01, 0.01, 0.02)$. -/
def threePointD₁ (x y : Fin 3) : ℝ :=
  (![![0, 1 / 100, 2 / 100], ![1 / 100, 0, 1 / 100], ![2 / 100, 1 / 100, 0]] :
    Fin 3 → Fin 3 → ℝ) x y

theorem threePointD₁_def (x y : Fin 3) :
    threePointD₁ x y =
      (![![0, 1 / 100, 2 / 100], ![1 / 100, 0, 1 / 100], ![2 / 100, 1 / 100, 0]] :
        Fin 3 → Fin 3 → ℝ) x y := (rfl)

/-- Abstract three-point second-channel metric $d_2$ on `Fin 3` with pairwise distances
$(0.99, 0.01, 1.00)$. -/
def threePointD₂ (x y : Fin 3) : ℝ :=
  (![![0, 99 / 100, 1], ![99 / 100, 0, 1 / 100], ![1, 1 / 100, 0]] :
    Fin 3 → Fin 3 → ℝ) x y

theorem threePointD₂_def (x y : Fin 3) :
    threePointD₂ x y =
      (![![0, 99 / 100, 1], ![99 / 100, 0, 1 / 100], ![1, 1 / 100, 0]] :
        Fin 3 → Fin 3 → ℝ) x y := (rfl)

theorem threePointD₁_mem_Icc (x y : Fin 3) : threePointD₁ x y ∈ Set.Icc (0 : ℝ) 1 := by
  fin_cases x <;> fin_cases y <;> norm_num [threePointD₁_def]

theorem threePointD₂_mem_Icc (x y : Fin 3) : threePointD₂ x y ∈ Set.Icc (0 : ℝ) 1 := by
  fin_cases x <;> fin_cases y <;> norm_num [threePointD₂_def]

theorem isRealMetric_threePointD₁ : IsRealMetric threePointD₁ := by
  refine ⟨fun x y ↦ (threePointD₁_mem_Icc x y).1, fun x y ↦ ?_, fun x y ↦ ?_,
    fun x y z ↦ ?_⟩
  · fin_cases x <;> fin_cases y <;> norm_num [threePointD₁_def]
  · fin_cases x <;> fin_cases y <;> norm_num [threePointD₁_def]
  · fin_cases x <;> fin_cases y <;> fin_cases z <;> norm_num [threePointD₁_def]

theorem isRealMetric_threePointD₂ : IsRealMetric threePointD₂ := by
  refine ⟨fun x y ↦ (threePointD₂_mem_Icc x y).1, fun x y ↦ ?_, fun x y ↦ ?_,
    fun x y z ↦ ?_⟩
  · fin_cases x <;> fin_cases y <;> norm_num [threePointD₂_def]
  · fin_cases x <;> fin_cases y <;> norm_num [threePointD₂_def]
  · fin_cases x <;> fin_cases y <;> fin_cases z <;> norm_num [threePointD₂_def]

theorem threePoint_dissimGM_zero_two : dissimGM threePointD₁ threePointD₂ 0 2 = 1 := by
  norm_num [dissimGM_def, coherenceGM_def, threePointD₁_def, threePointD₂_def]

theorem threePoint_dissimGM_one_two : dissimGM threePointD₁ threePointD₂ 1 2 = 1 / 100 := by
  rw [dissimGM_def, coherenceGM_def,
    show threePointD₁ 1 2 = 1 / 100 by norm_num [threePointD₁_def],
    show threePointD₂ 1 2 = 1 / 100 by norm_num [threePointD₂_def],
    show (1 - 1 / 100 : ℝ) * (1 - 1 / 100) = (99 / 100 : ℝ) ^ 2 by norm_num,
    Real.sqrt_sq (by norm_num)]
  norm_num

theorem threePoint_dissimGM_zero_one_lt :
    dissimGM threePointD₁ threePointD₂ 0 1 < 901 / 1000 := by
  rw [dissimGM_def, coherenceGM_def,
    show threePointD₁ 0 1 = 1 / 100 by norm_num [threePointD₁_def],
    show threePointD₂ 0 1 = 99 / 100 by norm_num [threePointD₂_def]]
  have hsqrt : (99 / 1000 : ℝ) < √((1 - 1 / 100 : ℝ) * (1 - 99 / 100 : ℝ)) := by
    rw [Real.lt_sqrt (by norm_num)]
    norm_num
  linarith

/-- **Proposition `prop:bounded-metrics`, Part (3) (abstract 3-point space)**:
$D_{\mathrm{GM}}(0, 1) + D_{\mathrm{GM}}(1, 2) < 911/1000 < 1 = D_{\mathrm{GM}}(0, 2)$, so
`dissimGM threePointD₁ threePointD₂` fails the triangle inequality even though `threePointD₁`
and `threePointD₂` are proper $[0, 1]$-valued metrics. -/
theorem threePoint_dissimGM_triangle_violation :
    dissimGM threePointD₁ threePointD₂ 0 1 + dissimGM threePointD₁ threePointD₂ 1 2 <
      dissimGM threePointD₁ threePointD₂ 0 2 := by
  have h01 := threePoint_dissimGM_zero_one_lt
  have h12 := threePoint_dissimGM_one_two
  have h02 := threePoint_dissimGM_zero_two
  linarith

theorem not_isRealMetric_threePoint_dissimGM :
    ¬ IsRealMetric (dissimGM threePointD₁ threePointD₂) := by
  intro hm
  linarith [hm.triangle 0 1 2, threePoint_dissimGM_triangle_violation]

private def circleVec {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (e₀ e₁ : E) (θ : ℝ) : E :=
  Real.cos θ • e₀ + Real.sin θ • e₁

private lemma circleVec_mem_sphere {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {e₀ e₁ : E} (he₀ : ‖e₀‖ = 1) (he₁ : ‖e₁‖ = 1) (horth : ⟪e₀, e₁⟫_ℝ = 0) (θ : ℝ) :
    circleVec e₀ e₁ θ ∈ Metric.sphere (0 : E) 1 := by
  rw [mem_sphere_zero_iff_norm]
  have hsq : ‖circleVec e₀ e₁ θ‖ ^ 2 = 1 := by
    rw [← real_inner_self_eq_norm_sq]
    simp only [circleVec, inner_add_left, inner_add_right,
      real_inner_smul_left, real_inner_smul_right]
    have h00 : ⟪e₀, e₀⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, he₀, one_pow]
    have h11 : ⟪e₁, e₁⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, he₁, one_pow]
    have h10 : ⟪e₁, e₀⟫_ℝ = 0 := by rw [real_inner_comm, horth]
    rw [h00, h11, horth, h10]
    linear_combination Real.cos_sq_add_sin_sq θ
  nlinarith [norm_nonneg (circleVec e₀ e₁ θ)]

private lemma circleVec_inner {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {e₀ e₁ : E} (he₀ : ‖e₀‖ = 1) (he₁ : ‖e₁‖ = 1) (horth : ⟪e₀, e₁⟫_ℝ = 0)
    (θ₁ θ₂ : ℝ) :
    ⟪circleVec e₀ e₁ θ₁, circleVec e₀ e₁ θ₂⟫_ℝ = Real.cos (θ₂ - θ₁) := by
  simp only [circleVec, inner_add_left, inner_add_right,
    real_inner_smul_left, real_inner_smul_right]
  have h00 : ⟪e₀, e₀⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, he₀, one_pow]
  have h11 : ⟪e₁, e₁⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, he₁, one_pow]
  have h10 : ⟪e₁, e₀⟫_ℝ = 0 := by rw [real_inner_comm, horth]
  rw [h00, h11, horth, h10, Real.cos_sub]
  ring

private lemma angularDist_circleVec {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {e₀ e₁ : E} (he₀ : ‖e₀‖ = 1) (he₁ : ‖e₁‖ = 1) (horth : ⟪e₀, e₁⟫_ℝ = 0)
    {θ₁ θ₂ : ℝ} (hlo : 0 ≤ θ₂ - θ₁) (hhi : θ₂ - θ₁ ≤ Real.pi) :
    angularDist ⟨circleVec e₀ e₁ θ₁, circleVec_mem_sphere he₀ he₁ horth θ₁⟩
      ⟨circleVec e₀ e₁ θ₂, circleVec_mem_sphere he₀ he₁ horth θ₂⟩ = θ₂ - θ₁ := by
  rw [angularDist_def, Metric.sphericalDist_def]
  change Real.arccos ⟪circleVec e₀ e₁ θ₁, circleVec e₀ e₁ θ₂⟫_ℝ = θ₂ - θ₁
  rw [circleVec_inner he₀ he₁ horth θ₁ θ₂, Real.arccos_cos hlo hhi]

private def prob2 (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    InformationTheory.ProbSimplex (Fin 2) :=
  InformationTheory.ProbSimplex.ofFun ![a, b]
    (fun i ↦ by fin_cases i <;> simpa using ‹_›)
    (by simpa [Fin.sum_univ_two] using hab)

private lemma prob2_weights {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1)
    (i : Fin 2) :
    (prob2 a b ha hb hab).weights i = ![a, b] i :=
  InformationTheory.ProbSimplex.ofFun_weights _ _ _ i

private lemma finiteJSDBase2_px_py_lt :
    let px := prob2 1 0 zero_le_one le_rfl (by norm_num)
    let py := prob2 (1 / 100) (99 / 100) (by norm_num) (by norm_num) (by norm_num)
    InformationTheory.finiteJSDBase2 px py < 974 / 1000 := by
  intro px py
  have hsum : InformationTheory.finiteJSD px py =
      InformationTheory.finiteJSKernel 1 (1 / 100) +
        InformationTheory.finiteJSKernel 0 (99 / 100) := by
    rw [InformationTheory.finiteJSD_def, Fin.sum_univ_two]
    simp [px, py, prob2_weights]
  have hk0 : InformationTheory.finiteJSKernel 0 (99 / 100) = (99 / 100) * Real.log 2 / 2 := by
    rw [InformationTheory.finiteJSKernel_zero_left]
    ring
  have hlog_neg3 : Real.log (2 / 101 : ℝ) < -3 := by
    have hexp : Real.exp 3 < 101 / 2 := by
      have h3 : Real.exp 1 < 3 := Real.exp_one_lt_three
      have h0 : 0 ≤ Real.exp 1 := (Real.exp_pos 1).le
      rw [show (3 : ℝ) = (3 : ℕ) * (1 : ℝ) by norm_num, Real.exp_nat_mul]
      calc Real.exp 1 ^ 3 < 3 ^ 3 := pow_lt_pow_left₀ h3 h0 (by norm_num)
        _ < 101 / 2 := by norm_num
    have hlog_gt : 3 < Real.log (101 / 2 : ℝ) := (Real.lt_log_iff_exp_lt (by norm_num)).mpr hexp
    rw [show (2 / 101 : ℝ) = (101 / 2 : ℝ)⁻¹ by norm_num, Real.log_inv]
    linarith
  have hk1 : InformationTheory.finiteJSKernel 1 (1 / 100) <
      (1 / 2) * (Real.log 2 - 3 / 100) := by
    rw [InformationTheory.finiteJSKernel_of_add_pos (by norm_num : (0 : ℝ) < 1 + 1 / 100)]
    have hlog_lt2 : Real.log (2 * 1 / (1 + 1 / 100)) < Real.log 2 :=
      Real.log_lt_log (by norm_num) (by norm_num)
    have h2 : 2 * (1 / 100 : ℝ) / (1 + 1 / 100) = 2 / 101 := by norm_num
    rw [h2]
    linarith
  have hjsd : InformationTheory.finiteJSD px py <
      (199 / 200) * Real.log 2 - 3 / 200 := by
    linarith [hsum, hk0, hk1]
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hlog2_lt : Real.log 2 < 7 / 10 := lt_trans Real.log_two_lt_d9 (by norm_num)
  rw [InformationTheory.finiteJSDBase2_def, div_lt_iff₀ hlog2_pos]
  nlinarith

private lemma finiteJSDBase2_py_pz_lt :
    let py := prob2 (1 / 100) (99 / 100) (by norm_num) (by norm_num) (by norm_num)
    let pz := prob2 0 1 le_rfl zero_le_one (by norm_num)
    InformationTheory.finiteJSDBase2 py pz < 1 / 64 := by
  intro py pz
  have hle := InformationTheory.finiteJSD_le_simplexHellingerSq py pz
  rw [InformationTheory.simplexHellingerSq_eq_one_sub_simplexBhattacharyya] at hle
  have hBC : InformationTheory.simplexBhattacharyya py pz = √(99 / 100) := by
    rw [InformationTheory.simplexBhattacharyya_def, Fin.sum_univ_two]
    simp [py, pz, prob2_weights]
  have hsqrt : (99 / 100 : ℝ) < √(99 / 100) := by
    rw [Real.lt_sqrt (by norm_num)]; norm_num
  have hjsd : InformationTheory.finiteJSD py pz < 1 / 100 := by linarith
  have hlog2_gt : (69 / 100 : ℝ) < Real.log 2 := lt_trans (by norm_num) Real.log_two_gt_d9
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  rw [InformationTheory.finiteJSDBase2_def, div_lt_iff₀ hlog2_pos]
  nlinarith

private def clampProb (t : ℝ) : InformationTheory.ProbSimplex (Fin 2) :=
  let c := max 0 (min 1 t)
  have hc0 : 0 ≤ c := le_max_left _ _
  have hc1 : c ≤ 1 := max_le zero_le_one (min_le_left _ _)
  prob2 (1 - c) c (sub_nonneg.mpr hc1) hc0 (by ring)

private lemma clampProb_zero :
    clampProb 0 = prob2 1 0 zero_le_one le_rfl (by norm_num) := by
  apply InformationTheory.ProbSimplex.ext
  intro i
  simp only [clampProb, show min (1 : ℝ) 0 = 0 from min_eq_right zero_le_one,
    show max (0 : ℝ) 0 = 0 from max_self 0]
  fin_cases i <;> simp [prob2_weights]

private lemma clampProb_one :
    clampProb 1 = prob2 0 1 le_rfl zero_le_one (by norm_num) := by
  apply InformationTheory.ProbSimplex.ext
  intro i
  simp only [clampProb, show min (1 : ℝ) 1 = 1 from min_self 1,
    show max (0 : ℝ) 1 = 1 from max_eq_right zero_le_one]
  fin_cases i <;> simp [prob2_weights]

private lemma continuous_clampProb : Continuous clampProb := by
  rw [(Convexity.StdSimplex.isEmbedding_toFun_comp_weights ℝ (Fin 2)).continuous_iff,
    continuous_pi_iff]
  intro i
  dsimp only [Function.comp_apply]
  have hw : (fun t : ℝ ↦ (clampProb t).weights i) =
      fun t ↦ ![1 - max 0 (min 1 t), max 0 (min 1 t)] i := by
    ext t
    rw [clampProb, prob2_weights]
  rw [hw]
  fin_cases i
  · exact continuous_const.sub (continuous_const.max (continuous_const.min continuous_id))
  · exact continuous_const.max (continuous_const.min continuous_id)

private lemma clampProb_pos_of_mem_Ioo {t : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) 1) (i : Fin 2) :
    0 < (clampProb t).weights i := by
  have hc : max 0 (min 1 t) = t := by
    rw [min_eq_right ht.2.le, max_eq_right ht.1.le]
  rw [clampProb, prob2_weights, hc]
  fin_cases i
  · simpa using sub_pos.mpr ht.2
  · simpa using ht.1

/-- **Proposition `prop:bounded-metrics`, Part (3) (genuine $\mathbb{S} \times \Delta_2$
realization)**: on any real inner product space $E$ with $\dim E \ge 2$, the geometric-mean
dissimilarity `sphereSimplexDissimGM` violates the triangle inequality on
$\mathbb{S} \times \Delta_2$. -/
theorem exists_sphereSimplex_dissimGM_triangle_violation
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (hd : 2 ≤ Module.finrank ℝ E) :
    ∃ x y z : Metric.sphere (0 : E) 1 × InformationTheory.ProbSimplex (Fin 2),
      sphereSimplexDissimGM x y + sphereSimplexDissimGM y z < sphereSimplexDissimGM x z := by
  let _ : FiniteDimensional ℝ E := Module.finite_of_finrank_pos (by omega)
  let B := stdOrthonormalBasis ℝ E
  let e₀ : E := B ⟨0, by omega⟩
  let e₁ : E := B ⟨1, by omega⟩
  have he₀ : ‖e₀‖ = 1 := B.orthonormal.1 _
  have he₁ : ‖e₁‖ = 1 := B.orthonormal.1 _
  have horth : ⟪e₀, e₁⟫_ℝ = 0 := B.orthonormal.2 (by simp [Fin.ext_iff])
  let ux : Metric.sphere (0 : E) 1 :=
    ⟨circleVec e₀ e₁ 0, circleVec_mem_sphere he₀ he₁ horth 0⟩
  let uy : Metric.sphere (0 : E) 1 :=
    ⟨circleVec e₀ e₁ (Real.pi / 100), circleVec_mem_sphere he₀ he₁ horth (Real.pi / 100)⟩
  let uz : Metric.sphere (0 : E) 1 :=
    ⟨circleVec e₀ e₁ (Real.pi / 50), circleVec_mem_sphere he₀ he₁ horth (Real.pi / 50)⟩
  let px := prob2 1 0 zero_le_one le_rfl (by norm_num)
  let py := prob2 (1 / 100) (99 / 100) (by norm_num) (by norm_num) (by norm_num)
  let pz := prob2 0 1 le_rfl zero_le_one (by norm_num)
  refine ⟨(ux, px), (uy, py), (uz, pz), ?_⟩
  have hAxy : angularSim ux uy = 99 / 100 := by
    rw [angularSim_def, angularDist_circleVec he₀ he₁ horth
      (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])]
    have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
    field_simp [hpi]; ring
  have hAyz : angularSim uy uz = 99 / 100 := by
    rw [angularSim_def, angularDist_circleVec he₀ he₁ horth
      (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])]
    have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
    field_simp [hpi]; ring
  have hT_xz : topicSim px pz = 0 := by
    rw [topicSim_eq_zero_iff]
    intro i; fin_cases i <;> simp [px, pz, prob2_weights]
  have hD_xz : sphereSimplexDissimGM (ux, px) (uz, pz) = 1 := by
    rw [sphereSimplexDissimGM_eq_one_sub_compositeCoherence, compositeCoherence_def, hT_xz,
      coherenceGM_zero_right, sub_zero]
  have hT_xy : 13 / 1000 < topicSim px py := by
    rw [topicSim_def]
    have hsq : InformationTheory.finiteJSDistBase2 px py < 987 / 1000 := by
      rw [InformationTheory.finiteJSDistBase2_def, Real.sqrt_lt' (by norm_num)]
      exact lt_trans finiteJSDBase2_px_py_lt (by norm_num)
    linarith
  have hD_xy : sphereSimplexDissimGM (ux, px) (uy, py) < 89 / 100 := by
    rw [sphereSimplexDissimGM_eq_one_sub_compositeCoherence, compositeCoherence_def,
      coherenceGM_def, hAxy]
    have hsqrt : (11 / 100 : ℝ) < √((99 / 100 : ℝ) * topicSim px py) := by
      rw [Real.lt_sqrt (by norm_num)]
      nlinarith
    linarith
  have hT_yz : 6 / 7 < topicSim py pz := by
    rw [topicSim_def]
    have hsq : InformationTheory.finiteJSDistBase2 py pz < 1 / 7 := by
      rw [InformationTheory.finiteJSDistBase2_def, Real.sqrt_lt' (by norm_num)]
      exact lt_trans finiteJSDBase2_py_pz_lt (by norm_num)
    linarith
  have hD_yz : sphereSimplexDissimGM (uy, py) (uz, pz) < 1 / 10 := by
    rw [sphereSimplexDissimGM_eq_one_sub_compositeCoherence, compositeCoherence_def,
      coherenceGM_def, hAyz]
    have hsqrt : (9 / 10 : ℝ) < √((99 / 100 : ℝ) * topicSim py pz) := by
      rw [Real.lt_sqrt (by norm_num)]
      nlinarith
    linarith
  linarith

theorem not_isRealMetric_sphereSimplexDissimGM
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (hd : 2 ≤ Module.finrank ℝ E) :
    ¬ IsRealMetric (sphereSimplexDissimGM (E := E) (ι := Fin 2)) := by
  intro hm
  obtain ⟨x, y, z, hviol⟩ := exists_sphereSimplex_dissimGM_triangle_violation hd
  linarith [hm.triangle x y z]

/-- **Proposition `prop:bounded-metrics`, Part (3) (open-simplex perturbation on
$\mathbb{S} \times \Delta_2^\circ$)**: strict violation persists inside the strictly positive
open simplex `InformationTheory.OpenProbSimplex (Fin 2)` by continuity. -/
theorem exists_openProbSimplex_dissimGM_triangle_violation
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (hd : 2 ≤ Module.finrank ℝ E) :
    ∃ (ux uy uz : Metric.sphere (0 : E) 1)
      (px py pz : InformationTheory.OpenProbSimplex (Fin 2)),
      sphereSimplexDissimGM (ux, px.1) (uy, py.1) +
          sphereSimplexDissimGM (uy, py.1) (uz, pz.1) <
        sphereSimplexDissimGM (ux, px.1) (uz, pz.1) := by
  let _ : FiniteDimensional ℝ E := Module.finite_of_finrank_pos (by omega)
  let B := stdOrthonormalBasis ℝ E
  let e₀ : E := B ⟨0, by omega⟩
  let e₁ : E := B ⟨1, by omega⟩
  have he₀ : ‖e₀‖ = 1 := B.orthonormal.1 _
  have he₁ : ‖e₁‖ = 1 := B.orthonormal.1 _
  have horth : ⟪e₀, e₁⟫_ℝ = 0 := B.orthonormal.2 (by simp [Fin.ext_iff])
  let ux : Metric.sphere (0 : E) 1 :=
    ⟨circleVec e₀ e₁ 0, circleVec_mem_sphere he₀ he₁ horth 0⟩
  let uy : Metric.sphere (0 : E) 1 :=
    ⟨circleVec e₀ e₁ (Real.pi / 100), circleVec_mem_sphere he₀ he₁ horth (Real.pi / 100)⟩
  let uz : Metric.sphere (0 : E) 1 :=
    ⟨circleVec e₀ e₁ (Real.pi / 50), circleVec_mem_sphere he₀ he₁ horth (Real.pi / 50)⟩
  let py0 := prob2 (1 / 100) (99 / 100) (by norm_num) (by norm_num) (by norm_num)
  have hpy0_pos : ∀ i : Fin 2, 0 < py0.weights i := fun i ↦ by
    fin_cases i <;> norm_num [py0, prob2_weights]
  let pyOpen : InformationTheory.OpenProbSimplex (Fin 2) := ⟨py0, hpy0_pos⟩
  let gap : ℝ → ℝ := fun t ↦
    sphereSimplexDissimGM (ux, clampProb t) (uz, clampProb (1 - t)) -
      (sphereSimplexDissimGM (ux, clampProb t) (uy, py0) +
        sphereSimplexDissimGM (uy, py0) (uz, clampProb (1 - t)))
  have hgap_cont : Continuous gap := by
    have hx : Continuous (fun t : ℝ ↦ (ux, clampProb t)) :=
      continuous_const.prodMk continuous_clampProb
    have hz : Continuous (fun t : ℝ ↦ (uz, clampProb (1 - t))) :=
      continuous_const.prodMk (continuous_clampProb.comp (continuous_const.sub continuous_id))
    have hxz : Continuous (fun t : ℝ ↦ sphereSimplexDissimGM (ux, clampProb t)
        (uz, clampProb (1 - t))) :=
      continuous_sphereSimplexDissimGM.comp (hx.prodMk hz)
    have hxy : Continuous (fun t : ℝ ↦ sphereSimplexDissimGM (ux, clampProb t) (uy, py0)) :=
      continuous_sphereSimplexDissimGM.comp (hx.prodMk continuous_const)
    have hyz : Continuous (fun t : ℝ ↦ sphereSimplexDissimGM (uy, py0)
        (uz, clampProb (1 - t))) :=
      continuous_sphereSimplexDissimGM.comp (continuous_const.prodMk hz)
    exact hxz.sub (hxy.add hyz)
  have hgap0 : 0 < gap 0 := by
    dsimp [gap]
    simp only [sub_zero]
    rw [clampProb_zero, clampProb_one]
    have hAxy : angularSim ux uy = 99 / 100 := by
      rw [angularSim_def, angularDist_circleVec he₀ he₁ horth
        (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])]
      have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
      field_simp [hpi]; ring
    have hAyz : angularSim uy uz = 99 / 100 := by
      rw [angularSim_def, angularDist_circleVec he₀ he₁ horth
        (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])]
      have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
      field_simp [hpi]; ring
    have hT_xz : topicSim (prob2 1 0 zero_le_one le_rfl (by norm_num))
        (prob2 0 1 le_rfl zero_le_one (by norm_num)) = 0 := by
      rw [topicSim_eq_zero_iff]
      intro i; fin_cases i <;> simp [prob2_weights]
    have hD_xz : sphereSimplexDissimGM
        (ux, prob2 1 0 zero_le_one le_rfl (by norm_num))
        (uz, prob2 0 1 le_rfl zero_le_one (by norm_num)) = 1 := by
      rw [sphereSimplexDissimGM_eq_one_sub_compositeCoherence, compositeCoherence_def, hT_xz,
        coherenceGM_zero_right, sub_zero]
    have hT_xy : 13 / 1000 < topicSim (prob2 1 0 zero_le_one le_rfl (by norm_num)) py0 := by
      rw [topicSim_def]
      have hsq : InformationTheory.finiteJSDistBase2
          (prob2 1 0 zero_le_one le_rfl (by norm_num)) py0 < 987 / 1000 := by
        rw [InformationTheory.finiteJSDistBase2_def, Real.sqrt_lt' (by norm_num)]
        exact lt_trans finiteJSDBase2_px_py_lt (by norm_num)
      linarith
    have hD_xy : sphereSimplexDissimGM
        (ux, prob2 1 0 zero_le_one le_rfl (by norm_num)) (uy, py0) < 89 / 100 := by
      rw [sphereSimplexDissimGM_eq_one_sub_compositeCoherence, compositeCoherence_def,
        coherenceGM_def, hAxy]
      have hsqrt : (11 / 100 : ℝ) < √((99 / 100 : ℝ) *
          topicSim (prob2 1 0 zero_le_one le_rfl (by norm_num)) py0) := by
        rw [Real.lt_sqrt (by norm_num)]; nlinarith
      linarith
    have hT_yz : 6 / 7 < topicSim py0 (prob2 0 1 le_rfl zero_le_one (by norm_num)) := by
      rw [topicSim_def]
      have hsq : InformationTheory.finiteJSDistBase2 py0
          (prob2 0 1 le_rfl zero_le_one (by norm_num)) < 1 / 7 := by
        rw [InformationTheory.finiteJSDistBase2_def, Real.sqrt_lt' (by norm_num)]
        exact lt_trans finiteJSDBase2_py_pz_lt (by norm_num)
      linarith
    have hD_yz : sphereSimplexDissimGM (uy, py0)
        (uz, prob2 0 1 le_rfl zero_le_one (by norm_num)) < 1 / 10 := by
      rw [sphereSimplexDissimGM_eq_one_sub_compositeCoherence, compositeCoherence_def,
        coherenceGM_def, hAyz]
      have hsqrt : (9 / 10 : ℝ) < √((99 / 100 : ℝ) *
          topicSim py0 (prob2 0 1 le_rfl zero_le_one (by norm_num))) := by
        rw [Real.lt_sqrt (by norm_num)]; nlinarith
      linarith
    linarith
  have hev : ∀ᶠ t in 𝓝 (0 : ℝ), 0 < gap t :=
    hgap_cont.continuousAt.eventually (Ioi_mem_nhds hgap0)
  have hIoo : ∀ᶠ t in 𝓝[>] (0 : ℝ), t ∈ Set.Ioo (0 : ℝ) 1 :=
    Ioo_mem_nhdsGT zero_lt_one
  obtain ⟨t, hgap_t, ht_Ioo⟩ := ((hev.filter_mono nhdsWithin_le_nhds).and hIoo).exists
  let pxOpen : InformationTheory.OpenProbSimplex (Fin 2) :=
    ⟨clampProb t, clampProb_pos_of_mem_Ioo ht_Ioo⟩
  let pzOpen : InformationTheory.OpenProbSimplex (Fin 2) :=
    ⟨clampProb (1 - t), clampProb_pos_of_mem_Ioo ⟨sub_pos.mpr ht_Ioo.2, by linarith [ht_Ioo.1]⟩⟩
  refine ⟨ux, uy, uz, pxOpen, pyOpen, pzOpen, ?_⟩
  exact sub_pos.mp hgap_t

end Counterexamples

/-! ### Section 3: Connection to the Hellinger Distance (Proposition `prop:hellinger`) -/

section HellingerConnection

variable {ι : Type*} [Fintype ι]

/-- Unhalved Euclidean Hellinger distance
$H(p, q) = \bigl(\sum_k (\sqrt{p_k} - \sqrt{q_k})^2\bigr)^{1/2} =
\sqrt{2}\,\mathrm{simplexHellingerDist}(p, q)$ used in Proposition `prop:hellinger`. -/
def unhalvedHellinger (p q : InformationTheory.ProbSimplex ι) : ℝ :=
  √(∑ i : ι, (√(p.weights i) - √(q.weights i)) ^ 2)

theorem unhalvedHellinger_def (p q : InformationTheory.ProbSimplex ι) :
    unhalvedHellinger p q = √(∑ i : ι, (√(p.weights i) - √(q.weights i)) ^ 2) := (rfl)

theorem unhalvedHellinger_eq_sqrt_two_mul_simplexHellingerDist
    (p q : InformationTheory.ProbSimplex ι) :
    unhalvedHellinger p q = √2 * InformationTheory.simplexHellingerDist p q := by
  rw [unhalvedHellinger_def, InformationTheory.simplexHellingerDist_def,
    InformationTheory.simplexHellingerSq_def, ← Real.sqrt_mul zero_le_two]
  congr 1
  ring

theorem unhalvedHellinger_nonneg (p q : InformationTheory.ProbSimplex ι) :
    0 ≤ unhalvedHellinger p q := Real.sqrt_nonneg _

@[simp, grind =]
theorem unhalvedHellinger_self (p : InformationTheory.ProbSimplex ι) :
    unhalvedHellinger p p = 0 := by
  simp [unhalvedHellinger_def]

theorem unhalvedHellinger_comm (p q : InformationTheory.ProbSimplex ι) :
    unhalvedHellinger p q = unhalvedHellinger q p := by
  rw [unhalvedHellinger_eq_sqrt_two_mul_simplexHellingerDist,
    InformationTheory.simplexHellingerDist_comm,
    ← unhalvedHellinger_eq_sqrt_two_mul_simplexHellingerDist]

@[simp]
theorem unhalvedHellinger_eq_zero_iff (p q : InformationTheory.ProbSimplex ι) :
    unhalvedHellinger p q = 0 ↔ p = q := by
  rw [unhalvedHellinger_eq_sqrt_two_mul_simplexHellingerDist, mul_eq_zero,
    or_iff_right (Real.sqrt_ne_zero'.mpr zero_lt_two),
    InformationTheory.simplexHellingerDist_eq_zero_iff]

/-- **Chord–Bhattacharyya identity (Proposition `prop:hellinger`, Eq. `eq:hellinger-chord`)**:
$H(p, q)^2 = 2(1 - \mathrm{BC}(p, q))$. -/
theorem unhalvedHellinger_sq (p q : InformationTheory.ProbSimplex ι) :
    unhalvedHellinger p q ^ 2 = 2 * (1 - InformationTheory.simplexBhattacharyya p q) := by
  rw [unhalvedHellinger_def, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _),
    InformationTheory.sum_sq_sqrt_sub_eq_two_mul_one_sub_simplexBhattacharyya]

theorem unhalvedHellinger_le_sqrt_two (p q : InformationTheory.ProbSimplex ι) :
    unhalvedHellinger p q ≤ √2 := by
  rw [← Real.sqrt_sq (unhalvedHellinger_nonneg p q), unhalvedHellinger_sq]
  refine Real.sqrt_le_sqrt ?_
  linarith [InformationTheory.simplexBhattacharyya_nonneg p q]

/-- **Chordal arc-length identity (Proposition `prop:hellinger`, Eq. `eq:hellinger-chord`)**:
$H(p, q) = 2\sin(d_{\mathrm{FR}}(p, q) / 2)$. -/
theorem unhalvedHellinger_eq_two_mul_sin (p q : InformationTheory.ProbSimplex ι) :
    unhalvedHellinger p q = 2 * Real.sin (InformationTheory.bhattacharyyaAngle p q / 2) := by
  rw [InformationTheory.bhattacharyyaAngle_def]
  exact InformationTheory.sqrt_sum_sq_sqrt_sub_eq_two_mul_sin_arccos_div_two p q

/-- Sharper lower bound $H(p, q) / \sqrt{2} \le d_{\mathrm{JS}, 2}(p, q)$ coming from
$\ln 2 \cdot H_{\mathrm{half}}^2 \le \mathrm{JSD}_{\mathrm{nat}}$. -/
theorem unhalvedHellinger_div_sqrt_two_le_finiteJSDistBase2
    (p q : InformationTheory.ProbSimplex ι) :
    unhalvedHellinger p q / √2 ≤ InformationTheory.finiteJSDistBase2 p q := by
  have hsqrt2 : (0 : ℝ) < √2 := Real.sqrt_pos.mpr zero_lt_two
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hle : √(Real.log 2) * InformationTheory.simplexHellingerDist p q ≤
      InformationTheory.finiteJSDist p q :=
    InformationTheory.sqrt_log_two_mul_simplexHellingerDist_le_finiteJSDist p q
  rw [div_le_iff₀ hsqrt2, unhalvedHellinger_eq_sqrt_two_mul_simplexHellingerDist,
    InformationTheory.finiteJSDistBase2_def, InformationTheory.finiteJSDBase2_def,
    Real.sqrt_div (InformationTheory.finiteJSD_nonneg p q), ← InformationTheory.finiteJSDist_def,
    div_mul_eq_mul_div, le_div_iff₀ (Real.sqrt_pos.mpr hlog2)]
  calc √2 * InformationTheory.simplexHellingerDist p q * √(Real.log 2)
      = √2 * (√(Real.log 2) * InformationTheory.simplexHellingerDist p q) := by ring
    _ ≤ √2 * InformationTheory.finiteJSDist p q := by nlinarith
    _ = InformationTheory.finiteJSDist p q * √2 := mul_comm _ _

/-- **Hellinger sandwich (Proposition `prop:hellinger`, Eq. `eq:hellinger-sandwich`)**:
$\frac{H(p, q)}{2\sqrt{\ln 2}} \le d_{\mathrm{JS}, 2}(p, q) \le
\frac{H(p, q)}{\sqrt{2\ln 2}}$ for all $p, q \in \Delta_\iota$. -/
theorem hellinger_sandwich (p q : InformationTheory.ProbSimplex ι) :
    unhalvedHellinger p q / (2 * √(Real.log 2)) ≤ InformationTheory.finiteJSDistBase2 p q ∧
      InformationTheory.finiteJSDistBase2 p q ≤ unhalvedHellinger p q / √(2 * Real.log 2) := by
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hlog2_gt_half : (1 / 2 : ℝ) < Real.log 2 := lt_trans (by norm_num) Real.log_two_gt_d9
  have hdenom_pos : 0 < √(2 * Real.log 2) := Real.sqrt_pos.mpr (by positivity)
  constructor
  · have hlower := unhalvedHellinger_div_sqrt_two_le_finiteJSDistBase2 p q
    have hsqrt_le : √2 ≤ 2 * √(Real.log 2) := by
      rw [← Real.sqrt_sq (by positivity : 0 ≤ 2 * √(Real.log 2))]
      refine Real.sqrt_le_sqrt ?_
      rw [mul_pow, Real.sq_sqrt hlog2_pos.le]
      linarith
    exact le_trans (div_le_div_of_nonneg_left (unhalvedHellinger_nonneg p q)
      (Real.sqrt_pos.mpr zero_lt_two) hsqrt_le) hlower
  · have hsq_le : InformationTheory.finiteJSD p q ≤
        (1 / 2) * unhalvedHellinger p q ^ 2 := by
      have h1 := InformationTheory.finiteJSD_le_simplexHellingerSq p q
      rw [InformationTheory.simplexHellingerSq_eq_one_sub_simplexBhattacharyya] at h1
      linarith [unhalvedHellinger_sq p q]
    rw [← Real.sqrt_sq (InformationTheory.finiteJSDistBase2_nonneg p q),
      ← Real.sqrt_sq (div_nonneg (unhalvedHellinger_nonneg p q) hdenom_pos.le)]
    refine Real.sqrt_le_sqrt ?_
    rw [InformationTheory.sq_finiteJSDistBase2, InformationTheory.finiteJSDBase2_def,
      div_pow, Real.sq_sqrt (by positivity : 0 ≤ 2 * Real.log 2)]
    rw [div_le_div_iff₀ hlog2_pos (by positivity)]
    nlinarith

/-- Unconditional validity of the lower topic-cost bound: $H(p, q) / (2\sqrt{\ln 2}) < 1$
for all $p, q \in \Delta_\iota$. -/
theorem unhalvedHellinger_div_two_sqrt_log_two_lt_one
    (p q : InformationTheory.ProbSimplex ι) :
    unhalvedHellinger p q / (2 * √(Real.log 2)) < 1 := by
  have hlog2_gt_half : (1 / 2 : ℝ) < Real.log 2 := lt_trans (by norm_num) Real.log_two_gt_d9
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hden_pos : 0 < 2 * √(Real.log 2) := by positivity
  rw [div_lt_one hden_pos]
  have hlt : √2 < 2 * √(Real.log 2) := by
    rw [← Real.sqrt_sq hden_pos.le]
    refine Real.sqrt_lt_sqrt zero_le_two ?_
    rw [mul_pow, Real.sq_sqrt hlog2_pos.le]
    linarith
  exact lt_of_le_of_lt (unhalvedHellinger_le_sqrt_two p q) hlt

/-- **Topic-cost Hellinger sandwich (Proposition `prop:hellinger`)**: wherever
$H(p, q) < \sqrt{2\ln 2}$,
$-\log\bigl(1 - H/(2\sqrt{\ln 2})\bigr) \le -\log(1 - d_{\mathrm{JS}, 2}) \le
-\log\bigl(1 - H/\sqrt{2\ln 2}\bigr)$. -/
theorem hellinger_topicCost_sandwich (p q : InformationTheory.ProbSimplex ι)
    (hH : unhalvedHellinger p q < √(2 * Real.log 2)) :
    -Real.log (1 - unhalvedHellinger p q / (2 * √(Real.log 2))) ≤
        -Real.log (topicSim p q) ∧
      -Real.log (topicSim p q) ≤
        -Real.log (1 - unhalvedHellinger p q / √(2 * Real.log 2)) := by
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hden_pos : 0 < √(2 * Real.log 2) := Real.sqrt_pos.mpr (by positivity)
  have hup_lt : unhalvedHellinger p q / √(2 * Real.log 2) < 1 := (div_lt_one hden_pos).mpr hH
  have hpos_up : 0 < 1 - unhalvedHellinger p q / √(2 * Real.log 2) := sub_pos.mpr hup_lt
  obtain ⟨hlo, hhi⟩ := hellinger_sandwich p q
  rw [topicSim_def]
  have hpos_T : 0 < 1 - InformationTheory.finiteJSDistBase2 p q := by linarith
  have hpos_lo : 0 < 1 - unhalvedHellinger p q / (2 * √(Real.log 2)) :=
    sub_pos.mpr (unhalvedHellinger_div_two_sqrt_log_two_lt_one p q)
  refine ⟨neg_le_neg (Real.log_le_log hpos_T (by linarith)),
    neg_le_neg (Real.log_le_log hpos_up (by linarith))⟩

/-- **Pointwise exact Fisher–Rao bound (Proposition `prop:hellinger`, Interpretation)**:
$d_{\mathrm{JS}, 2}(p, q) \le d_{\mathrm{FR}}(p, q) / \sqrt{2\ln 2}$ for all
$p, q \in \Delta_\iota$. -/
theorem finiteJSDistBase2_le_bhattacharyyaAngle_div_sqrt_two_log_two
    (p q : InformationTheory.ProbSimplex ι) :
    InformationTheory.finiteJSDistBase2 p q ≤
      InformationTheory.bhattacharyyaAngle p q / √(2 * Real.log 2) := by
  rw [InformationTheory.bhattacharyyaAngle_def]
  exact InformationTheory.finiteJSDistBase2_le_arccos_div_sqrt_two_log_two p q

/-- Pointwise chord-vs-arc inequality $H(p, q) \le d_{\mathrm{FR}}(p, q)$ with cubic remainder
$0 \le d_{\mathrm{FR}}(p, q) - H(p, q) \le d_{\mathrm{FR}}(p, q)^3 / 24$. -/
theorem bhattacharyyaAngle_sub_unhalvedHellinger_bounds
    (p q : InformationTheory.ProbSimplex ι) :
    0 ≤ InformationTheory.bhattacharyyaAngle p q - unhalvedHellinger p q ∧
      InformationTheory.bhattacharyyaAngle p q - unhalvedHellinger p q ≤
        InformationTheory.bhattacharyyaAngle p q ^ 3 / 24 := by
  have hu0 : 0 ≤ InformationTheory.bhattacharyyaAngle p q / 2 :=
    div_nonneg (InformationTheory.bhattacharyyaAngle_nonneg p q) zero_le_two
  rw [unhalvedHellinger_eq_two_mul_sin]
  have hsin_le : Real.sin (InformationTheory.bhattacharyyaAngle p q / 2) ≤
      InformationTheory.bhattacharyyaAngle p q / 2 :=
    Real.sin_le hu0
  refine ⟨by linarith, ?_⟩
  rcases eq_or_lt_of_le hu0 with hu_eq | hu_pos
  · have h0 : InformationTheory.bhattacharyyaAngle p q = 0 := by linarith
    simp [h0]
  · have hcube := Real.sin_gt_sub_cube hu_pos
    linarith

/-- **First-order diagonal tightness of the Hellinger upper bound (Proposition
`prop:hellinger`, squared form)**: along any affine path $q(t) = p + t v$ from an interior point
$p \in \Delta_\iota^\circ$, $D_{\mathrm{JS}}(p, q(t)) - \frac{1}{2} H(p, q(t))^2 = O(t^4)$
as $t \to 0$. -/
theorem isBigO_finiteJSD_sub_half_sq_unhalvedHellinger
    {p : InformationTheory.ProbSimplex ι} (hp : ∀ i : ι, 0 < p.weights i) {v : ι → ℝ}
    {q : ℝ → InformationTheory.ProbSimplex ι}
    (hq : ∀ᶠ t in 𝓝 (0 : ℝ), ∀ i : ι, (q t).weights i = p.weights i + t * v i) :
    (fun t : ℝ ↦ InformationTheory.finiteJSD p (q t) -
        (1 / 2) * unhalvedHellinger p (q t) ^ 2) =O[𝓝 0] (fun t : ℝ ↦ t ^ 4) := by
  have h_jsd := InformationTheory.isBigO_finiteJSD_sub_half_sq_arccos hp hq
  have hq0 : q 0 = p := by
    have h0 := hq.self_of_nhds
    exact Convexity.StdSimplex.ext (Finsupp.ext fun i ↦ by simpa using h0 i)
  have hqv : ∀ i : ι, HasDerivAt (fun t : ℝ ↦ (q t).weights i) (v i) 0 := fun i ↦
    (((hasDerivAt_id (0 : ℝ)).mul_const (v i)).const_add (p.weights i)).congr_of_eventuallyEq
      (hq.mono fun t hqt ↦ hqt i) |>.congr_deriv (by ring)
  obtain ⟨L, hL⟩ : ∃ L : ℝ, Tendsto (fun t : ℝ ↦
      Real.arccos (InformationTheory.simplexBhattacharyya p (q t)) / |t|) (𝓝[≠] 0) (𝓝 L) :=
    ⟨_, InformationTheory.tendsto_arccos_simplexBhattacharyya_div_abs hp hq0 hqv⟩
  have h_dFR_O :
      (fun t : ℝ ↦ InformationTheory.bhattacharyyaAngle p (q t)) =O[𝓝 0] (fun t : ℝ ↦ t) := by
    have hbound : ∀ᶠ t in 𝓝[≠] (0 : ℝ),
        abs (Real.arccos (InformationTheory.simplexBhattacharyya p (q t)) / |t|) ≤ |L| + 1 := by
      have h1 : ∀ᶠ t in 𝓝[≠] (0 : ℝ),
          Real.arccos (InformationTheory.simplexBhattacharyya p (q t)) / |t| ∈
            Metric.ball L 1 :=
        hL.eventually (Metric.ball_mem_nhds L zero_lt_one)
      refine h1.mono fun t ht ↦ ?_
      rw [Metric.mem_ball, Real.dist_eq] at ht
      linarith [abs_sub_abs_le_abs_sub
        (Real.arccos (InformationTheory.simplexBhattacharyya p (q t)) / |t|) L]
    rw [Asymptotics.isBigO_iff]
    refine ⟨|L| + 1, ?_⟩
    rw [eventually_nhdsWithin_iff] at hbound
    filter_upwards [hbound] with t ht
    rw [Real.norm_eq_abs, Real.norm_eq_abs]
    by_cases ht0 : t = 0
    · subst ht0; simp [hq0]
    · have htab : 0 < |t| := abs_pos.mpr ht0
      have hle := ht ht0
      rw [abs_div, abs_abs, div_le_iff₀ htab] at hle
      simpa [InformationTheory.bhattacharyyaAngle_def] using hle
  have h_pow4 :
      (fun t : ℝ ↦ InformationTheory.bhattacharyyaAngle p (q t) ^ 4) =O[𝓝 0]
        (fun t : ℝ ↦ t ^ 4) := by
    simpa using h_dFR_O.pow 4
  have h_sq_diff : (fun t : ℝ ↦ (1 / 2) * InformationTheory.bhattacharyyaAngle p (q t) ^ 2 -
      (1 / 2) * unhalvedHellinger p (q t) ^ 2) =O[𝓝 0] (fun t : ℝ ↦ t ^ 4) := by
    refine (Asymptotics.IsBigO.of_bound (1 / 24 : ℝ) (Eventually.of_forall fun t ↦ ?_)).trans
      h_pow4
    obtain ⟨h0, h1⟩ := bhattacharyyaAngle_sub_unhalvedHellinger_bounds p (q t)
    have hd_nn : 0 ≤ InformationTheory.bhattacharyyaAngle p (q t) :=
      InformationTheory.bhattacharyyaAngle_nonneg p (q t)
    have hH_nn : 0 ≤ unhalvedHellinger p (q t) := unhalvedHellinger_nonneg p (q t)
    have hH_le : unhalvedHellinger p (q t) ≤ InformationTheory.bhattacharyyaAngle p (q t) := by
      linarith
    have hdiff_nn : 0 ≤ (1 / 2) * InformationTheory.bhattacharyyaAngle p (q t) ^ 2 -
        (1 / 2) * unhalvedHellinger p (q t) ^ 2 := by nlinarith
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hdiff_nn,
      abs_of_nonneg (pow_nonneg hd_nn 4)]
    calc (1 / 2) * InformationTheory.bhattacharyyaAngle p (q t) ^ 2 -
            (1 / 2) * unhalvedHellinger p (q t) ^ 2
        = (1 / 2) * (InformationTheory.bhattacharyyaAngle p (q t) - unhalvedHellinger p (q t)) *
            (InformationTheory.bhattacharyyaAngle p (q t) + unhalvedHellinger p (q t)) := by ring
      _ ≤ (1 / 2) * (InformationTheory.bhattacharyyaAngle p (q t) ^ 3 / 24) *
            (2 * InformationTheory.bhattacharyyaAngle p (q t)) := by
          exact mul_le_mul (mul_le_mul_of_nonneg_left h1 (by positivity)) (by linarith)
            (by positivity) (by positivity)
      _ = (1 / 24) * InformationTheory.bhattacharyyaAngle p (q t) ^ 4 := by ring
  exact (h_jsd.add h_sq_diff).congr_left fun t ↦ by
    simp [InformationTheory.bhattacharyyaAngle_def]

/-- **First-order diagonal tightness of the Hellinger upper bound (Proposition
`prop:hellinger`, distance form)**:
$d_{\mathrm{JS}, 2}(p, q(t)) - H(p, q(t)) / \sqrt{2\ln 2} = O(t^3)$ as $t \to 0$. -/
theorem isBigO_finiteJSDistBase2_sub_unhalvedHellinger_pow_three
    {p : InformationTheory.ProbSimplex ι} (hp : ∀ i : ι, 0 < p.weights i) {v : ι → ℝ}
    {q : ℝ → InformationTheory.ProbSimplex ι}
    (hq : ∀ᶠ t in 𝓝 (0 : ℝ), ∀ i : ι, (q t).weights i = p.weights i + t * v i) :
    (fun t : ℝ ↦ InformationTheory.finiteJSDistBase2 p (q t) -
        unhalvedHellinger p (q t) / √(2 * Real.log 2)) =O[𝓝 0] (fun t : ℝ ↦ t ^ 3) := by
  have h_jsd := InformationTheory.isBigO_finiteJSDistBase2_sub_arccos_pow_three hp hq
  have hq0 : q 0 = p := by
    have h0 := hq.self_of_nhds
    exact Convexity.StdSimplex.ext (Finsupp.ext fun i ↦ by simpa using h0 i)
  have hqv : ∀ i : ι, HasDerivAt (fun t : ℝ ↦ (q t).weights i) (v i) 0 := fun i ↦
    (((hasDerivAt_id (0 : ℝ)).mul_const (v i)).const_add (p.weights i)).congr_of_eventuallyEq
      (hq.mono fun t hqt ↦ hqt i) |>.congr_deriv (by ring)
  obtain ⟨L, hL⟩ : ∃ L : ℝ, Tendsto (fun t : ℝ ↦
      Real.arccos (InformationTheory.simplexBhattacharyya p (q t)) / |t|) (𝓝[≠] 0) (𝓝 L) :=
    ⟨_, InformationTheory.tendsto_arccos_simplexBhattacharyya_div_abs hp hq0 hqv⟩
  have h_dFR_O :
      (fun t : ℝ ↦ InformationTheory.bhattacharyyaAngle p (q t)) =O[𝓝 0] (fun t : ℝ ↦ t) := by
    have hbound : ∀ᶠ t in 𝓝[≠] (0 : ℝ),
        abs (Real.arccos (InformationTheory.simplexBhattacharyya p (q t)) / |t|) ≤ |L| + 1 := by
      have h1 : ∀ᶠ t in 𝓝[≠] (0 : ℝ),
          Real.arccos (InformationTheory.simplexBhattacharyya p (q t)) / |t| ∈
            Metric.ball L 1 :=
        hL.eventually (Metric.ball_mem_nhds L zero_lt_one)
      refine h1.mono fun t ht ↦ ?_
      rw [Metric.mem_ball, Real.dist_eq] at ht
      linarith [abs_sub_abs_le_abs_sub
        (Real.arccos (InformationTheory.simplexBhattacharyya p (q t)) / |t|) L]
    rw [Asymptotics.isBigO_iff]
    refine ⟨|L| + 1, ?_⟩
    rw [eventually_nhdsWithin_iff] at hbound
    filter_upwards [hbound] with t ht
    rw [Real.norm_eq_abs, Real.norm_eq_abs]
    by_cases ht0 : t = 0
    · subst ht0; simp [hq0]
    · have htab : 0 < |t| := abs_pos.mpr ht0
      have hle := ht ht0
      rw [abs_div, abs_abs, div_le_iff₀ htab] at hle
      simpa [InformationTheory.bhattacharyyaAngle_def] using hle
  have h_pow3 :
      (fun t : ℝ ↦ InformationTheory.bhattacharyyaAngle p (q t) ^ 3) =O[𝓝 0]
        (fun t : ℝ ↦ t ^ 3) := by
    simpa using h_dFR_O.pow 3
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hden_pos : 0 < √(2 * Real.log 2) := Real.sqrt_pos.mpr (by positivity)
  have h_diff : (fun t : ℝ ↦ InformationTheory.bhattacharyyaAngle p (q t) / √(2 * Real.log 2) -
      unhalvedHellinger p (q t) / √(2 * Real.log 2)) =O[𝓝 0] (fun t : ℝ ↦ t ^ 3) := by
    refine (Asymptotics.IsBigO.of_bound (1 / (24 * √(2 * Real.log 2)))
      (Eventually.of_forall fun t ↦ ?_)).trans h_pow3
    obtain ⟨h0, h1⟩ := bhattacharyyaAngle_sub_unhalvedHellinger_bounds p (q t)
    have hd_nn : 0 ≤ InformationTheory.bhattacharyyaAngle p (q t) :=
      InformationTheory.bhattacharyyaAngle_nonneg p (q t)
    rw [← sub_div, Real.norm_eq_abs, Real.norm_eq_abs, abs_div, abs_of_pos hden_pos,
      abs_of_nonneg h0, abs_of_nonneg (pow_nonneg hd_nn 3)]
    calc (InformationTheory.bhattacharyyaAngle p (q t) - unhalvedHellinger p (q t)) /
            √(2 * Real.log 2)
        ≤ (InformationTheory.bhattacharyyaAngle p (q t) ^ 3 / 24) / √(2 * Real.log 2) :=
          div_le_div_of_nonneg_right h1 hden_pos.le
      _ = (1 / (24 * √(2 * Real.log 2))) * InformationTheory.bhattacharyyaAngle p (q t) ^ 3 := by
          ring
  exact (h_jsd.add h_diff).congr_left fun t ↦ by
    simp [InformationTheory.bhattacharyyaAngle_def]

/-- **First-order diagonal tightness of the topic cost (Proposition `prop:hellinger`)**:
$-\log T(p, q(t)) - \bigl(-\log(1 - H(p, q(t))/\sqrt{2\ln 2})\bigr) = O(t^3)$ as $t \to 0$. -/
theorem isBigO_neg_log_topicSim_sub_hellinger_pow_three
    {p : InformationTheory.ProbSimplex ι} (hp : ∀ i : ι, 0 < p.weights i) {v : ι → ℝ}
    {q : ℝ → InformationTheory.ProbSimplex ι}
    (hq : ∀ᶠ t in 𝓝 (0 : ℝ), ∀ i : ι, (q t).weights i = p.weights i + t * v i) :
    (fun t : ℝ ↦ -Real.log (topicSim p (q t)) -
        (-Real.log (1 - unhalvedHellinger p (q t) / √(2 * Real.log 2)))) =O[𝓝 0]
      (fun t : ℝ ↦ t ^ 3) := by
  have hO := isBigO_finiteJSDistBase2_sub_unhalvedHellinger_pow_three hp hq
  have hq0 : q 0 = p := by
    have h0 := hq.self_of_nhds
    exact Convexity.StdSimplex.ext (Finsupp.ext fun i ↦ by simpa using h0 i)
  have hq_cont : ContinuousAt q 0 := by
    rw [(Convexity.StdSimplex.isEmbedding_toFun_comp_weights ℝ ι).continuousAt_iff,
      continuousAt_pi]
    intro i
    have hlin : ContinuousAt (fun t : ℝ ↦ p.weights i + t * v i) 0 := by fun_prop
    exact hlin.congr (hq.mono fun t hqt ↦ (hqt i).symm)
  have hjsd_cont : ContinuousAt (fun t : ℝ ↦ InformationTheory.finiteJSDistBase2 p (q t)) 0 :=
    ((continuous_finiteJSDistBase2 (ι := ι)).comp
      (continuous_const.prodMk continuous_id)).continuousAt.comp hq_cont
  have hjsd_0 : InformationTheory.finiteJSDistBase2 p (q 0) = 0 := by simp [hq0]
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hden_pos : 0 < √(2 * Real.log 2) := Real.sqrt_pos.mpr (by positivity)
  have hH_cont : ContinuousAt (fun t : ℝ ↦ unhalvedHellinger p (q t) / √(2 * Real.log 2)) 0 := by
    have hc : Continuous (fun r : InformationTheory.ProbSimplex ι ↦
        unhalvedHellinger p r / √(2 * Real.log 2)) := by
      simp only [unhalvedHellinger_def]
      refine (Continuous.sqrt ?_).div_const _
      refine continuous_finsetSum Finset.univ fun i _ ↦ ?_
      exact (continuous_const.sub
        (Convexity.StdSimplex.continuous_weights_apply ℝ i).sqrt).pow 2
    exact hc.continuousAt.comp hq_cont
  have hH_0 : unhalvedHellinger p (q 0) / √(2 * Real.log 2) = 0 := by simp [hq0]
  have hev_a : ∀ᶠ t in 𝓝 (0 : ℝ), InformationTheory.finiteJSDistBase2 p (q t) ≤ 1 / 2 :=
    hjsd_cont.eventually (Iic_mem_nhds (by linarith [hjsd_0]))
  have hev_b : ∀ᶠ t in 𝓝 (0 : ℝ), unhalvedHellinger p (q t) / √(2 * Real.log 2) ≤ 1 / 2 :=
    hH_cont.eventually (Iic_mem_nhds (by linarith [hH_0]))
  obtain ⟨C, hC⟩ := hO.bound
  rw [Asymptotics.isBigO_iff]
  refine ⟨2 * C, ?_⟩
  filter_upwards [hev_a, hev_b, hC] with t ha hb hCt
  have hlog_lip : ∀ {a b : ℝ}, a ≤ 1 / 2 → b ≤ 1 / 2 →
      |(-Real.log (1 - a)) - (-Real.log (1 - b))| ≤ 2 * |a - b| := by
    intro a b ha' hb'
    have h1a : 1 / 2 ≤ 1 - a := by linarith
    have h1b : 1 / 2 ≤ 1 - b := by linarith
    have hsub : ∀ {u v : ℝ}, 1 / 2 ≤ u → u ≤ v →
        Real.log v - Real.log u ≤ 2 * (v - u) := by
      intro u v hu huv
      have hu_pos : 0 < u := by linarith
      have hv_pos : 0 < v := by linarith
      rw [← Real.log_div hv_pos.ne' hu_pos.ne']
      calc Real.log (v / u) ≤ v / u - 1 := Real.log_le_sub_one_of_pos (div_pos hv_pos hu_pos)
        _ = (v - u) / u := by field_simp [hu_pos.ne']
        _ ≤ (v - u) / (1 / 2) := div_le_div_of_nonneg_left (sub_nonneg.mpr huv) (by norm_num) hu
        _ = 2 * (v - u) := by ring
    rcases le_total a b with hab | hba
    · have h := hsub h1b (by linarith : 1 - b ≤ 1 - a)
      have hpos : 0 ≤ Real.log (1 - a) - Real.log (1 - b) :=
        sub_nonneg.mpr (Real.log_le_log (by linarith) (by linarith))
      rw [show |(-Real.log (1 - a)) - (-Real.log (1 - b))| =
          |Real.log (1 - a) - Real.log (1 - b)| by rw [← abs_neg]; ring_nf,
        abs_of_nonneg hpos, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hab)]
      linarith
    · have h := hsub h1a (by linarith : 1 - a ≤ 1 - b)
      have hpos : 0 ≤ Real.log (1 - b) - Real.log (1 - a) :=
        sub_nonneg.mpr (Real.log_le_log (by linarith) (by linarith))
      rw [show |(-Real.log (1 - a)) - (-Real.log (1 - b))| =
          |Real.log (1 - b) - Real.log (1 - a)| by ring_nf,
        abs_of_nonneg hpos, abs_of_nonneg (sub_nonneg.mpr hba)]
      linarith
  rw [topicSim_def]
  rw [Real.norm_eq_abs, Real.norm_eq_abs] at hCt ⊢
  calc |-Real.log (1 - InformationTheory.finiteJSDistBase2 p (q t)) -
          (-Real.log (1 - unhalvedHellinger p (q t) / √(2 * Real.log 2)))|
      ≤ 2 * |InformationTheory.finiteJSDistBase2 p (q t) -
          unhalvedHellinger p (q t) / √(2 * Real.log 2)| := hlog_lip ha hb
    _ ≤ 2 * (C * |t ^ 3|) := mul_le_mul_of_nonneg_left hCt zero_le_two
    _ = (2 * C) * |t ^ 3| := by ring

/-- Exact disjoint-support value $H(\delta_{\mathrm{false}}, \delta_{\mathrm{true}}) = \sqrt{2}$,
exceeding $\sqrt{2\ln 2}$ so that $1 - H/\sqrt{2\ln 2} < 0$ (showing why the Hellinger
substitute fails $[0, 1]$-boundedness). -/
theorem unhalvedHellinger_single_bool_false_true :
    unhalvedHellinger (Convexity.StdSimplex.single false)
      (Convexity.StdSimplex.single true) = √2 := by
  rw [unhalvedHellinger_def, Fintype.sum_bool]
  simp; norm_num

theorem unhalvedHellinger_single_bool_false_true_gt_sqrt_two_log_two :
    √(2 * Real.log 2) <
      unhalvedHellinger (Convexity.StdSimplex.single false)
        (Convexity.StdSimplex.single true) := by
  rw [unhalvedHellinger_single_bool_false_true]
  refine Real.sqrt_lt_sqrt (by positivity) ?_
  linarith [Real.log_two_lt_d9]

theorem one_sub_unhalvedHellinger_div_sqrt_two_log_two_neg_single_bool :
    1 - unhalvedHellinger (Convexity.StdSimplex.single false)
        (Convexity.StdSimplex.single true) / √(2 * Real.log 2) < 0 := by
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hden_pos : 0 < √(2 * Real.log 2) := Real.sqrt_pos.mpr (by positivity)
  rw [sub_neg, one_lt_div hden_pos]
  exact unhalvedHellinger_single_bool_false_true_gt_sqrt_two_log_two

end HellingerConnection

end Papers.arxiv_2606_29118
