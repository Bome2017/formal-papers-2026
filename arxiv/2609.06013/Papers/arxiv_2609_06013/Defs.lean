module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Raúl Fierro, Gastón Vergara-Hermosilla,
   "Remarks on a Liouville-type theorem by Chae and Wolf for stationary Navier-Stokes
   equations", arXiv:2609.06013v1, https://arxiv.org/abs/2609.06013. Original paper copyright
   (c) 2026 Raúl Fierro, Gaston Vergara-Hermosilla, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Measure.Real

import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

/-!
# Core Definitions: Three-Dimensional Dyadic Annuli and Weight Classes

This module defines the Euclidean carrier $\mathbb{R}^3$, the dyadic open spherical shells
$A_R = \{ x \in \mathbb{R}^3 : R / 2 < \|x\| < R \}$ together with their topological,
measurability, pairwise-disjointness, and exact three-dimensional Lebesgue volume properties, the
`(H1)`–`(H2)` weight class `IsBoundedMonotoneWeight` of continuous, positive, nondecreasing, bounded
weights $\omega : (0, +\infty) \to (0, +\infty)$, the full `IsAdmissibleWeight` class adding `(H3)`,
and the constant-tail truncation operator `truncatedWeight`.

All declarations in this module rely solely on standard Lean axioms.

## Main declarations

* `Papers.arxiv_2609_06013.Vec3`: three-dimensional Euclidean space `EuclideanSpace ℝ (Fin 3)`.
* `Papers.arxiv_2609_06013.annulusAR`: the open dyadic spherical shell
  $A_R = \{ x \in \mathbb{R}^3 : R / 2 < \|x\| < R \}$.
* `Papers.arxiv_2609_06013.disjoint_annulusAR_of_le`: disjointness of $A_{R_1}$ and $A_{R_2}$
  whenever $R_1 \le R_2 / 2$.
* `Papers.arxiv_2609_06013.annulusAvgConst`,
  `Papers.arxiv_2609_06013.volume_real_annulusAR`: the normalization constant
  $\mathcal{C} = \frac{8}{7}(\frac{4}{3}\pi)^{-1}$ and the exact identity
  $\mathrm{vol}(A_R) = \mathcal{C}^{-1} R^3$ for $R > 0$.
* `Papers.arxiv_2609_06013.IsBoundedMonotoneWeight`: structural `(H1)`–`(H2)` predicate encoding
  continuity, positivity, monotonicity, and uniform upper boundedness on $(0, +\infty)$.
* `Papers.arxiv_2609_06013.IsAdmissibleWeight`,
  `Papers.arxiv_2609_06013.IsAdmissibleWeight.toIsBoundedMonotoneWeight`: full admissibility
  predicate adding logarithmic inverse control `(H3)` near $0^+$ and forgetful projection.
* `Papers.arxiv_2609_06013.truncatedWeight`: constant-tail extension $\omega(t) = \eta(t)$ for
  $t \le \delta$ and $\eta(\delta)$ for $t > \delta$.

## Source correspondence

* `v1.tex` (`arXiv:2609.06013v1`):
  * Section 1, `Assumption \ref{ass:omega}` (lines 276–286) & Section 2, `Lemma \ref{lem.phiq}`
    (lines 508–517): `IsBoundedMonotoneWeight`, `isBoundedMonotoneWeight_iff`, `IsAdmissibleWeight`,
    `isAdmissibleWeight_iff`, `IsAdmissibleWeight.toIsBoundedMonotoneWeight`.
  * Section 1, notation (lines 449–452): `Vec3`, `annulusAR`, `disjoint_annulusAR_of_le`.
  * Section 3.2, `Control of I_1` (line 650): `annulusAvgConst`, `volume_real_ball_vec3`,
    `volume_real_annulusAR`.
  * Section 4.4 (`\ref{subsec.4new}`), `Lemma \ref{forexamples}` (lines 1034–1050):
    `truncatedWeight`, `truncatedWeight_of_le`, `truncatedWeight_of_gt`.
-/

public section

noncomputable section

namespace Papers.arxiv_2609_06013

open MeasureTheory Set

/-! ### Three-Dimensional Euclidean Carrier and Dyadic Spherical Shells -/

/-- Three-dimensional real Euclidean space $\mathbb{R}^3$. -/
abbrev Vec3 : Type := EuclideanSpace ℝ (Fin 3)

/-- The open dyadic spherical shell $A_R := \{ x \in \mathbb{R}^3 : R / 2 < \|x\| < R \}$. -/
def annulusAR (R : ℝ) : Set Vec3 :=
  { x : Vec3 | R / 2 < ‖x‖ ∧ ‖x‖ < R }

/-- Set-comprehension formula for `annulusAR`. -/
theorem annulusAR_def (R : ℝ) :
    annulusAR R = { x : Vec3 | R / 2 < ‖x‖ ∧ ‖x‖ < R } := by
  rfl

/-- Membership characterization for the open spherical shell `annulusAR`. -/
@[simp]
theorem mem_annulusAR {R : ℝ} {x : Vec3} :
    x ∈ annulusAR R ↔ R / 2 < ‖x‖ ∧ ‖x‖ < R := by
  rfl

/-- Representation of `annulusAR R` as the set difference between the open ball of radius $R$
and the closed ball of radius $R / 2$ centered at the origin. -/
theorem annulusAR_eq_ball_sdiff_closedBall (R : ℝ) :
    annulusAR R = Metric.ball (0 : Vec3) R \ Metric.closedBall (0 : Vec3) (R / 2) := by
  ext x
  simp [mem_annulusAR, Metric.mem_ball, Metric.mem_closedBall, and_comm]

/-- Every dyadic spherical shell `annulusAR R` is an open subset of $\mathbb{R}^3$. -/
theorem isOpen_annulusAR (R : ℝ) : IsOpen (annulusAR R) := by
  rw [annulusAR_eq_ball_sdiff_closedBall]
  exact Metric.isOpen_ball.sdiff Metric.isClosed_closedBall

/-- Every dyadic spherical shell `annulusAR R` is Borel measurable in $\mathbb{R}^3$. -/
theorem measurableSet_annulusAR (R : ℝ) : MeasurableSet (annulusAR R) :=
  (isOpen_annulusAR R).measurableSet

/-- Inclusion of `annulusAR R` in the open ball of radius $R$ centered at the origin. -/
theorem annulusAR_subset_ball (R : ℝ) :
    annulusAR R ⊆ Metric.ball (0 : Vec3) R := by
  intro x hx
  rw [mem_annulusAR] at hx
  simpa using hx.2

/-- Inclusion of `annulusAR R` in the complement of the closed ball of radius $R / 2$ centered at
the origin. -/
theorem annulusAR_subset_compl_closedBall (R : ℝ) :
    annulusAR R ⊆ (Metric.closedBall (0 : Vec3) (R / 2))ᶜ := by
  intro x hx
  rw [mem_annulusAR] at hx
  simp only [mem_compl_iff, Metric.mem_closedBall, dist_zero_right, not_le]
  exact hx.1

/-- Two dyadic spherical shells $A_{R_1}$ and $A_{R_2}$ are disjoint whenever $R_1 \le R_2 / 2$. -/
theorem disjoint_annulusAR_of_le {R₁ R₂ : ℝ} (h : R₁ ≤ R₂ / 2) :
    Disjoint (annulusAR R₁) (annulusAR R₂) := by
  rw [Set.disjoint_left]
  intro x hx₁ hx₂
  rw [mem_annulusAR] at hx₁ hx₂
  linarith

/-! ### Exact Three-Dimensional Volume of Balls and Dyadic Shells -/

/-- Reciprocal shell-volume constant $\mathcal{C} := \frac{8}{7}\left(\frac{4}{3}\pi\right)^{-1}$
such that $\mathrm{vol}(A_R) = \mathcal{C}^{-1} R^3$ for $R > 0$. -/
def annulusAvgConst : ℝ :=
  (8 / 7) * ((4 / 3) * Real.pi)⁻¹

/-- Defining formula for `annulusAvgConst`. -/
theorem annulusAvgConst_def :
    annulusAvgConst = (8 / 7) * ((4 / 3) * Real.pi)⁻¹ := by
  rfl

/-- Strict positivity of `annulusAvgConst`. -/
theorem annulusAvgConst_pos : 0 < annulusAvgConst := by
  rw [annulusAvgConst_def]
  have hpi : 0 < Real.pi := Real.pi_pos
  positivity

/-- Real-valued Lebesgue volume of the open ball of radius $r \ge 0$ in $\mathbb{R}^3$. -/
theorem volume_real_ball_vec3 {r : ℝ} (hr : 0 ≤ r) :
    volume.real (Metric.ball (0 : Vec3) r) = (4 / 3) * Real.pi * r ^ 3 := by
  have hpi : 0 ≤ Real.pi * 4 / 3 := by
    have := Real.pi_pos
    positivity
  rw [MeasureTheory.measureReal_def, EuclideanSpace.volume_ball_fin_three, ENNReal.toReal_mul,
    ENNReal.toReal_pow, ENNReal.toReal_ofReal hr, ENNReal.toReal_ofReal hpi]
  ring

private lemma volume_real_closedBall_vec3 {r : ℝ} (hr : 0 ≤ r) :
    volume.real (Metric.closedBall (0 : Vec3) r) = (4 / 3) * Real.pi * r ^ 3 := by
  have hpi : 0 ≤ Real.pi * 4 / 3 := by
    have := Real.pi_pos
    positivity
  rw [MeasureTheory.measureReal_def, EuclideanSpace.volume_closedBall_fin_three, ENNReal.toReal_mul,
    ENNReal.toReal_pow, ENNReal.toReal_ofReal hr, ENNReal.toReal_ofReal hpi]
  ring

/-- Every dyadic spherical shell `annulusAR R` has finite three-dimensional Lebesgue measure. -/
theorem volume_annulusAR_lt_top (R : ℝ) : volume (annulusAR R) < ⊤ :=
  (measure_mono (annulusAR_subset_ball R)).trans_lt measure_ball_lt_top

/-- Non-infinite three-dimensional Lebesgue measure of `annulusAR R`. -/
theorem volume_annulusAR_ne_top (R : ℝ) : volume (annulusAR R) ≠ ⊤ :=
  (volume_annulusAR_lt_top R).ne

/-- Exact real-valued three-dimensional Lebesgue volume of $A_R$ for $R > 0$:
$\mathrm{vol}(A_R) = \mathcal{C}^{-1} R^3$. -/
theorem volume_real_annulusAR {R : ℝ} (hR : 0 < R) :
    volume.real (annulusAR R) = annulusAvgConst⁻¹ * R ^ 3 := by
  rw [annulusAR_eq_ball_sdiff_closedBall,
    measureReal_sdiff (Metric.closedBall_subset_ball (half_lt_self hR)) measurableSet_closedBall
      measure_ball_lt_top.ne,
    volume_real_ball_vec3 hR.le, volume_real_closedBall_vec3 (half_pos hR).le,
    annulusAvgConst_def]
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  field_simp
  ring

/-- Strict positivity of the real-valued Lebesgue volume of $A_R$ for $R > 0$. -/
theorem volume_real_annulusAR_pos {R : ℝ} (hR : 0 < R) :
    0 < volume.real (annulusAR R) := by
  rw [volume_real_annulusAR hR]
  exact mul_pos (inv_pos.mpr annulusAvgConst_pos) (pow_pos hR 3)

/-- Every dyadic spherical shell $A_R$ with $R > 0$ has nonzero three-dimensional Lebesgue
measure. -/
theorem volume_annulusAR_ne_zero {R : ℝ} (hR : 0 < R) :
    volume (annulusAR R) ≠ 0 :=
  (measureReal_ne_zero_iff (volume_annulusAR_ne_top R)).mp (volume_real_annulusAR_pos hR).ne'

/-! ### `(H1)`–`(H2)` Bounded Monotone Weights and Admissible Weight Functions -/

/-- Structural `(H1)`–`(H2)` predicate for a weight $\omega : (0, +\infty) \to (0, +\infty)$:
continuous and strictly positive on $(0, +\infty)$, nondecreasing on $(0, +\infty)$, and uniformly
bounded above on $(0, +\infty)$ by some $C_\omega > 0$ (without assuming `(H3)`). -/
structure IsBoundedMonotoneWeight (ω : ℝ → ℝ) : Prop where
  /-- Continuity of $\omega$ on $(0, +\infty)$. -/
  continuousOn : ContinuousOn ω (Set.Ioi 0)
  /-- Strict positivity of $\omega(t)$ for all $t > 0$. -/
  pos : ∀ ⦃t : ℝ⦄, 0 < t → 0 < ω t
  /-- Monotonicity `(H1)` of $\omega$ on $(0, +\infty)$. -/
  monotoneOn : MonotoneOn ω (Set.Ioi 0)
  /-- Uniform upper bound `(H2)` $\omega(t) \le C_\omega$ on $(0, +\infty)$ with $C_\omega > 0$. -/
  bddAbove : ∃ Cω : ℝ, 0 < Cω ∧ ∀ ⦃t : ℝ⦄, 0 < t → ω t ≤ Cω

/-- Logical characterization of `IsBoundedMonotoneWeight` in terms of its four defining
conditions. -/
@[simp]
theorem isBoundedMonotoneWeight_iff {ω : ℝ → ℝ} :
    IsBoundedMonotoneWeight ω ↔
      ContinuousOn ω (Set.Ioi 0) ∧
      (∀ ⦃t : ℝ⦄, 0 < t → 0 < ω t) ∧
      MonotoneOn ω (Set.Ioi 0) ∧
      (∃ Cω : ℝ, 0 < Cω ∧ ∀ ⦃t : ℝ⦄, 0 < t → ω t ≤ Cω) :=
  ⟨fun h ↦ ⟨h.continuousOn, h.pos, h.monotoneOn, h.bddAbove⟩,
    fun ⟨hc, hp, hm, hb⟩ ↦ ⟨hc, hp, hm, hb⟩⟩

namespace IsBoundedMonotoneWeight

/-- Continuity of an `(H1)`–`(H2)` weight $\omega$ at any $t > 0$. -/
theorem continuousAt {ω : ℝ → ℝ} (hω : IsBoundedMonotoneWeight ω) {t : ℝ} (ht : 0 < t) :
    ContinuousAt ω t :=
  hω.continuousOn.continuousAt (isOpen_Ioi.mem_nhds ht)

/-- Nonnegativity of $\omega(t)$ for $t > 0$. -/
theorem nonneg {ω : ℝ → ℝ} (hω : IsBoundedMonotoneWeight ω) {t : ℝ} (ht : 0 < t) :
    0 ≤ ω t :=
  (hω.pos ht).le

/-- Congruence of `IsBoundedMonotoneWeight` under pointwise equality on $(0, +\infty)$. -/
theorem congr {ω₁ ω₂ : ℝ → ℝ} (hω₁ : IsBoundedMonotoneWeight ω₁)
    (heq : ∀ ⦃t : ℝ⦄, 0 < t → ω₁ t = ω₂ t) : IsBoundedMonotoneWeight ω₂ := by
  refine ⟨hω₁.continuousOn.congr (fun t ht ↦ (heq ht).symm), fun t ht ↦ ?_, ?_, ?_⟩
  · simpa only [← heq ht] using hω₁.pos ht
  · intro a ha b hb hab
    simpa only [← heq ha, ← heq hb] using hω₁.monotoneOn ha hb hab
  · obtain ⟨Cω, hCω, hb⟩ := hω₁.bddAbove
    exact ⟨Cω, hCω, fun t ht ↦ by simpa only [← heq ht] using hb ht⟩

end IsBoundedMonotoneWeight

/-- Structural admissibility predicate for a weight $\omega : (0, +\infty) \to (0, +\infty)$:
continuous and strictly positive on $(0, +\infty)$, nondecreasing on $(0, +\infty)$, uniformly
bounded above on $(0, +\infty)$, and satisfying $\omega(t)^{-1} \le C \log(1 / t)$ on $(0, t_0)$
for some $C > 0$ and $t_0 \in (0, 1)$. -/
structure IsAdmissibleWeight (ω : ℝ → ℝ) : Prop where
  /-- Continuity of $\omega$ on $(0, +\infty)$. -/
  continuousOn : ContinuousOn ω (Set.Ioi 0)
  /-- Strict positivity of $\omega(t)$ for all $t > 0$. -/
  pos : ∀ ⦃t : ℝ⦄, 0 < t → 0 < ω t
  /-- Monotonicity of $\omega$ on $(0, +\infty)$. -/
  monotoneOn : MonotoneOn ω (Set.Ioi 0)
  /-- Uniform upper bound $\omega(t) \le C_\omega$ on $(0, +\infty)$ with $C_\omega > 0$. -/
  bddAbove : ∃ Cω : ℝ, 0 < Cω ∧ ∀ ⦃t : ℝ⦄, 0 < t → ω t ≤ Cω
  /-- Inverse logarithmic growth bound $\omega(t)^{-1} \le C \log(1 / t)$ on $(0, t_0)$ for some
  $C > 0$ and $t_0 \in (0, 1)$. -/
  growthNearOrigin : ∃ C t₀ : ℝ, 0 < C ∧ t₀ ∈ Set.Ioo 0 1 ∧
    ∀ ⦃t : ℝ⦄, 0 < t → t < t₀ → (ω t)⁻¹ ≤ C * Real.log (1 / t)

/-- Logical characterization of `IsAdmissibleWeight` in terms of its five defining conditions. -/
@[simp]
theorem isAdmissibleWeight_iff {ω : ℝ → ℝ} :
    IsAdmissibleWeight ω ↔
      ContinuousOn ω (Set.Ioi 0) ∧
      (∀ ⦃t : ℝ⦄, 0 < t → 0 < ω t) ∧
      MonotoneOn ω (Set.Ioi 0) ∧
      (∃ Cω : ℝ, 0 < Cω ∧ ∀ ⦃t : ℝ⦄, 0 < t → ω t ≤ Cω) ∧
      (∃ C t₀ : ℝ, 0 < C ∧ t₀ ∈ Set.Ioo 0 1 ∧
        ∀ ⦃t : ℝ⦄, 0 < t → t < t₀ → (ω t)⁻¹ ≤ C * Real.log (1 / t)) :=
  ⟨fun h ↦ ⟨h.continuousOn, h.pos, h.monotoneOn, h.bddAbove, h.growthNearOrigin⟩,
    fun ⟨hc, hp, hm, hb, hg⟩ ↦ ⟨hc, hp, hm, hb, hg⟩⟩

namespace IsAdmissibleWeight

/-- Forgetful projection dropping condition `(H3)` from `IsAdmissibleWeight` to
`IsBoundedMonotoneWeight`. -/
theorem toIsBoundedMonotoneWeight {ω : ℝ → ℝ} (hω : IsAdmissibleWeight ω) :
    IsBoundedMonotoneWeight ω :=
  ⟨hω.continuousOn, hω.pos, hω.monotoneOn, hω.bddAbove⟩

/-- Continuity of an admissible weight $\omega$ at any $t > 0$. -/
theorem continuousAt {ω : ℝ → ℝ} (hω : IsAdmissibleWeight ω) {t : ℝ} (ht : 0 < t) :
    ContinuousAt ω t :=
  hω.continuousOn.continuousAt (isOpen_Ioi.mem_nhds ht)

/-- Nonnegativity of $\omega(t)$ for $t > 0$. -/
theorem nonneg {ω : ℝ → ℝ} (hω : IsAdmissibleWeight ω) {t : ℝ} (ht : 0 < t) :
    0 ≤ ω t :=
  (hω.pos ht).le

/-- Congruence of `IsAdmissibleWeight` under pointwise equality on $(0, +\infty)$. -/
theorem congr {ω₁ ω₂ : ℝ → ℝ} (hω₁ : IsAdmissibleWeight ω₁)
    (heq : ∀ ⦃t : ℝ⦄, 0 < t → ω₁ t = ω₂ t) : IsAdmissibleWeight ω₂ := by
  refine ⟨hω₁.continuousOn.congr (fun t ht ↦ (heq ht).symm), fun t ht ↦ ?_, ?_, ?_, ?_⟩
  · simpa only [← heq ht] using hω₁.pos ht
  · intro a ha b hb hab
    simpa only [← heq ha, ← heq hb] using hω₁.monotoneOn ha hb hab
  · obtain ⟨Cω, hCω, hb⟩ := hω₁.bddAbove
    exact ⟨Cω, hCω, fun t ht ↦ by simpa only [← heq ht] using hb ht⟩
  · obtain ⟨C, t₀, hC, ht₀, hg⟩ := hω₁.growthNearOrigin
    exact ⟨C, t₀, hC, ht₀, fun t ht htt₀ ↦ by simpa only [← heq ht] using hg ht htt₀⟩

end IsAdmissibleWeight

/-! ### Constant-Tail Truncated Weights -/

/-- Constant-tail truncation extending $\eta$ from $(0, \delta]$ to $(0, +\infty)$ by setting
$\omega(t) = \eta(t)$ for $t \le \delta$ and $\omega(t) = \eta(\delta)$ for $t > \delta$. -/
def truncatedWeight (η : ℝ → ℝ) (δ t : ℝ) : ℝ :=
  if t ≤ δ then η t else η δ

/-- Function-level formula for `truncatedWeight`. -/
theorem truncatedWeight_def (η : ℝ → ℝ) (δ : ℝ) :
    truncatedWeight η δ = fun t ↦ if t ≤ δ then η t else η δ := by
  rfl

/-- Pointwise evaluation formula for `truncatedWeight`. -/
theorem truncatedWeight_apply (η : ℝ → ℝ) (δ t : ℝ) :
    truncatedWeight η δ t = if t ≤ δ then η t else η δ := by
  rfl

/-- Evaluation of `truncatedWeight` on $(-\infty, \delta]$. -/
@[simp]
theorem truncatedWeight_of_le {η : ℝ → ℝ} {δ t : ℝ} (h : t ≤ δ) :
    truncatedWeight η δ t = η t :=
  ite_eq_left_iff.mpr fun hn ↦ absurd h hn

/-- Evaluation of `truncatedWeight` on $(\delta, +\infty)$. -/
@[simp]
theorem truncatedWeight_of_gt {η : ℝ → ℝ} {δ t : ℝ} (h : δ < t) :
    truncatedWeight η δ t = η δ :=
  ite_eq_right_iff.mpr fun hn ↦ absurd hn (not_le.mpr h)

end Papers.arxiv_2609_06013
