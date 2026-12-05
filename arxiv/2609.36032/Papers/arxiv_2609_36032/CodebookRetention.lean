module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ran Ben Basat, Michael Mitzenmacher, Shay
   Vargaftik, "TORQUE: Optimizing What (not) to Quantize Before and After Rotation",
   arXiv:2609.36032, https://arxiv.org/abs/2609.36032. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Ran Ben Basat, Michael Mitzenmacher,
Shay Vargaftik, "TORQUE: Optimizing What (not) to Quantize Before and After Rotation",
arXiv:2609.36032 (v1), https://arxiv.org/abs/2609.36032.
Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5
of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied. See Papers/arxiv-2609.36032/README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-!
# Codebook-Dependent Outlier Retention

This module formalizes Appendix E (`\label{app:codebook-retention}`) of
*TORQUE: Optimizing What (not) to Quantize Before and After Rotation*
(arXiv:2609.36032v1):

1. **Distance to the nearest codeword** (`codebookDist`):
   $$d_Q(g) = \min_{a \in Q} \|g - a\|_2$$
   on `EuclideanSpace ℝ (Fin q)` for a finite codebook `Q : Finset (EuclideanSpace ℝ (Fin q))`.
2. **Codebook inlier region** (`codebookInlierRegion`, Equation (8)):
   $$A_Q(\tau_Q) = \{g \in \mathbb{R}^q : d_Q(g) \le \tau_Q\} = \bigcup_{a \in Q} B(a, \tau_Q).$$
3. **Optimality of the distance-threshold inlier region**:
   Among all measurable inlier regions of equal (or larger) probability, the sublevel set
   `codebookInlierRegion Q τ` minimizes the expected squared quantization error of inliers.
4. **Gaussian-model per-coordinate error and truncated-distance identity** (`codebookModelError`):
   $$\epsilon(Q, p) = \frac{1}{q}\mathbb{E}\!\left[d_Q(G)^2 \mathbf{1}_{\{G \in A_Q\}}\right]
     = \frac{\mathbb{E}[\min\{d_Q(G)^2, \tau_Q^2\}] - p\tau_Q^2}{q}.$$
5. **Monotonicity of the alternating joint offline optimization steps**:
   - Step 1 (threshold selection) minimizes expected inlier quantization error for a fixed codebook
     and target inlier probability $1 - p$.
   - Step 2 (Voronoi-cell conditional centroid update) reduces the cell squared quantization error
     by $\mathbb{P}(V)\,\|a - c\|_2^2$, and reassigning each inlier to its nearest updated codeword
     further preserves or reduces the objective.

## Main declarations

* `Papers.«arxiv-2609.36032».codebookDist`: nearest-codeword Euclidean distance $d_Q(g)$.
* `Papers.«arxiv-2609.36032».codebookInlierRegion`: threshold inlier region $A_Q(\tau)$.
* `Papers.«arxiv-2609.36032».codebookInlierRegion_eq_biUnion_closedBall`: Equation (8),
  $A_Q(\tau) = \bigcup_{a \in Q} B(a, \tau)$.
* `Papers.«arxiv-2609.36032».codebookInlierRegion_indicator_sq_sub_le`: pointwise variational
  inequality showing that exchanging a higher-error inlier for an equal-probability lower-error
  outlier reduces quantization error.
* `Papers.«arxiv-2609.36032».codebookError_le_of_measure_le` and
  `Papers.«arxiv-2609.36032».codebookError_le_of_measure_eq`: integral optimality of $A_Q(\tau)$.
* `Papers.«arxiv-2609.36032».codebookModelError`: per-coordinate expected squared inlier error
  $\epsilon(Q, p)$.
* `Papers.«arxiv-2609.36032».codebookModelError_eq_truncated`: truncated-distance identity for
  $\epsilon(Q, p)$.
* `Papers.«arxiv-2609.36032».voronoiCell_centroid_sq_error_eq` and
  `Papers.«arxiv-2609.36032».voronoiCell_centroid_sq_error_le`: bias-variance decomposition and
  monotonicity of the Voronoi-cell conditional centroid update.
* `Papers.«arxiv-2609.36032».twoPointCodebook_fin2_strict_error_reduction`: concrete 2-point
  codebook non-vacuity benchmark on `EuclideanSpace ℝ (Fin 2)` demonstrating Equation (8) and
  strict quantization error reduction.

## Source correspondence

* Appendix E (`\label{app:codebook-retention}`), lines 962–1024 of `main_iclr_2027_arvix.tex`.
* Equation (8) (`\label{eq:codebook-inlier-region}`), lines 974–978.
* Unnumbered display equation on line 970 (`codebookDist`).
* Unnumbered display equation on lines 987–989 (`codebookModelError`,
  `codebookModelError_eq_truncated`).

## Formalization notes

None.
-/

public section

open MeasureTheory Set
open scoped RealInnerProductSpace

namespace Papers.arxiv_2609_36032

/-! ### 1. Distance to Nearest Codeword -/

/-- Distance from a vector $g \in \mathbb{R}^q$ to the nearest codeword in a finite codebook
$Q \subset \mathbb{R}^q$:
$$d_Q(g) = \min_{a \in Q} \|g - a\|_2,$$
defaulting to $0$ when $Q$ is empty (Appendix E, line 970). -/
noncomputable def codebookDist {q : ℕ} (Q : Finset (EuclideanSpace ℝ (Fin q)))
    (g : EuclideanSpace ℝ (Fin q)) : ℝ :=
  if h : Q.Nonempty then Q.inf' h (fun a ↦ ‖g - a‖) else 0

theorem codebookDist_def {q : ℕ} (Q : Finset (EuclideanSpace ℝ (Fin q)))
    (g : EuclideanSpace ℝ (Fin q)) :
    codebookDist Q g = if h : Q.Nonempty then Q.inf' h (fun a ↦ ‖g - a‖) else 0 := by
  rfl

@[simp, grind =]
theorem codebookDist_of_nonempty {q : ℕ} {Q : Finset (EuclideanSpace ℝ (Fin q))}
    (hQ : Q.Nonempty) (g : EuclideanSpace ℝ (Fin q)) :
    codebookDist Q g = Q.inf' hQ (fun a ↦ ‖g - a‖) := by
  simp [codebookDist, hQ]

@[simp, grind =]
theorem codebookDist_empty {q : ℕ} (g : EuclideanSpace ℝ (Fin q)) :
    codebookDist (∅ : Finset (EuclideanSpace ℝ (Fin q))) g = 0 := by
  simp [codebookDist]

/-- The nearest-codeword distance $d_Q(g)$ is always nonnegative. -/
theorem codebookDist_nonneg {q : ℕ} (Q : Finset (EuclideanSpace ℝ (Fin q)))
    (g : EuclideanSpace ℝ (Fin q)) :
    0 ≤ codebookDist Q g := by
  by_cases hQ : Q.Nonempty
  · rw [codebookDist_of_nonempty hQ, Finset.le_inf'_iff]
    intro a _
    exact norm_nonneg (g - a)
  · simp [codebookDist, hQ]

/-- The nearest-codeword distance $d_Q(g)$ is bounded above by $\|g - a\|_2$ for every
codeword $a \in Q$. -/
theorem codebookDist_le_of_mem {q : ℕ} {Q : Finset (EuclideanSpace ℝ (Fin q))}
    {a : EuclideanSpace ℝ (Fin q)} (ha : a ∈ Q) (g : EuclideanSpace ℝ (Fin q)) :
    codebookDist Q g ≤ ‖g - a‖ := by
  have hQ : Q.Nonempty := ⟨a, ha⟩
  rw [codebookDist_of_nonempty hQ]
  exact Finset.inf'_le (fun x ↦ ‖g - x‖) ha

/-- When the codebook $Q$ is nonempty, the minimum distance $d_Q(g)$ is attained at some
codeword $a \in Q$. -/
theorem exists_mem_codebookDist_eq {q : ℕ} {Q : Finset (EuclideanSpace ℝ (Fin q))}
    (hQ : Q.Nonempty) (g : EuclideanSpace ℝ (Fin q)) :
    ∃ a ∈ Q, codebookDist Q g = ‖g - a‖ := by
  rw [codebookDist_of_nonempty hQ]
  exact Finset.exists_mem_eq_inf' hQ (fun a ↦ ‖g - a‖)

/-- For a nonempty codebook $Q$, $d_Q(g) \le \tau$ holds if and only if $g$ lies within
Euclidean distance $\tau$ of at least one codeword $a \in Q$. -/
theorem codebookDist_le_iff {q : ℕ} {Q : Finset (EuclideanSpace ℝ (Fin q))}
    (hQ : Q.Nonempty) (g : EuclideanSpace ℝ (Fin q)) (τ : ℝ) :
    codebookDist Q g ≤ τ ↔ ∃ a ∈ Q, ‖g - a‖ ≤ τ := by
  rw [codebookDist_of_nonempty hQ, Finset.inf'_le_iff]

/-- Every codeword $a \in Q$ has zero distance to the codebook $Q$. -/
@[simp, grind =]
theorem codebookDist_eq_zero_of_mem {q : ℕ} {Q : Finset (EuclideanSpace ℝ (Fin q))}
    {a : EuclideanSpace ℝ (Fin q)} (ha : a ∈ Q) :
    codebookDist Q a = 0 := by
  apply le_antisymm
  · simpa using codebookDist_le_of_mem ha a
  · exact codebookDist_nonneg Q a

/-- Enlarging a nonempty codebook can only decrease or preserve the nearest-codeword distance:
if $\emptyset \neq Q_1 \subseteq Q_2$, then $d_{Q_2}(g) \le d_{Q_1}(g)$. -/
theorem codebookDist_le_codebookDist_of_subset {q : ℕ}
    {Q₁ Q₂ : Finset (EuclideanSpace ℝ (Fin q))}
    (hQ₁ : Q₁.Nonempty) (hsub : Q₁ ⊆ Q₂) (g : EuclideanSpace ℝ (Fin q)) :
    codebookDist Q₂ g ≤ codebookDist Q₁ g := by
  have hQ₂ : Q₂.Nonempty := hQ₁.mono hsub
  rw [codebookDist_of_nonempty hQ₁, codebookDist_of_nonempty hQ₂, Finset.le_inf'_iff]
  intro a ha
  exact Finset.inf'_le (fun x ↦ ‖g - x‖) (hsub ha)

/-! ### 2. Codebook Inlier Region (Equation 8) -/

/-- The codebook inlier region $A_Q(\tau) = \{g \in \mathbb{R}^q : d_Q(g) \le \tau\}$ consisting
of blocks quantized to their nearest codeword rather than stored at full precision
(Appendix E, Equation (8), line 975). -/
def codebookInlierRegion {q : ℕ} (Q : Finset (EuclideanSpace ℝ (Fin q))) (τ : ℝ) :
    Set (EuclideanSpace ℝ (Fin q)) :=
  {g | codebookDist Q g ≤ τ}

theorem codebookInlierRegion_def {q : ℕ} (Q : Finset (EuclideanSpace ℝ (Fin q))) (τ : ℝ) :
    codebookInlierRegion Q τ = {g | codebookDist Q g ≤ τ} := by
  rfl

@[simp, grind =]
theorem mem_codebookInlierRegion {q : ℕ} (Q : Finset (EuclideanSpace ℝ (Fin q))) (τ : ℝ)
    (g : EuclideanSpace ℝ (Fin q)) :
    g ∈ codebookInlierRegion Q τ ↔ codebookDist Q g ≤ τ := by
  rfl

/-- **Equation (8)** (`\label{eq:codebook-inlier-region}`, Appendix E, lines 975–977):
For a nonempty finite codebook $Q \subset \mathbb{R}^q$, the threshold inlier region
$A_Q(\tau_Q) = \{g : d_Q(g) \le \tau_Q\}$ is the union of closed Euclidean balls of radius
$\tau_Q$ centered at the codewords $a \in Q$:
$$A_Q = \{g : d_Q(g) \le \tau_Q\} = \bigcup_{a \in Q} B(a, \tau_Q).$$ -/
theorem codebookInlierRegion_eq_biUnion_closedBall {q : ℕ}
    {Q : Finset (EuclideanSpace ℝ (Fin q))} (hQ : Q.Nonempty) (τ : ℝ) :
    codebookInlierRegion Q τ = ⋃ a ∈ Q, Metric.closedBall a τ := by
  ext g
  simp [mem_codebookInlierRegion, codebookDist_le_iff hQ, Metric.mem_closedBall, dist_eq_norm]

/-- Increasing the distance threshold $\tau$ enlarges the codebook inlier region. -/
theorem codebookInlierRegion_mono {q : ℕ} (Q : Finset (EuclideanSpace ℝ (Fin q)))
    {τ₁ τ₂ : ℝ} (hτ : τ₁ ≤ τ₂) :
    codebookInlierRegion Q τ₁ ⊆ codebookInlierRegion Q τ₂ :=
  fun _ hg ↦ le_trans hg hτ

/-- Enlarging a nonempty codebook enlarges the inlier region at any fixed threshold $\tau$. -/
theorem codebookInlierRegion_subset_of_subset {q : ℕ}
    {Q₁ Q₂ : Finset (EuclideanSpace ℝ (Fin q))}
    (hQ₁ : Q₁.Nonempty) (hsub : Q₁ ⊆ Q₂) (τ : ℝ) :
    codebookInlierRegion Q₁ τ ⊆ codebookInlierRegion Q₂ τ :=
  fun g hg ↦ le_trans (codebookDist_le_codebookDist_of_subset hQ₁ hsub g) hg

/-- The codebook inlier region $A_Q(\tau)$ is always a closed subset of $\mathbb{R}^q$. -/
theorem isClosed_codebookInlierRegion {q : ℕ}
    (Q : Finset (EuclideanSpace ℝ (Fin q))) (τ : ℝ) :
    IsClosed (codebookInlierRegion Q τ) := by
  by_cases hQ : Q.Nonempty
  · rw [codebookInlierRegion_eq_biUnion_closedBall hQ τ]
    exact Q.finite_toSet.isClosed_biUnion (fun _ _ ↦ Metric.isClosed_closedBall)
  · by_cases hτ : (0 : ℝ) ≤ τ
    · have h_univ : codebookInlierRegion Q τ = Set.univ := by
        ext g
        simp [codebookInlierRegion, codebookDist, hQ, hτ]
      rw [h_univ]
      exact isClosed_univ
    · have h_empty : codebookInlierRegion Q τ = ∅ := by
        ext g
        simp [codebookInlierRegion, codebookDist, hQ, hτ]
      rw [h_empty]
      exact isClosed_empty

/-! ### 3. Optimality of the Distance-Threshold Inlier Region -/

/-- Auxiliary bound: for $g \in A_Q(\tau)$ with $\tau \ge 0$, the squared quantization distance
satisfies $d_Q(g)^2 \le \tau^2$. -/
theorem codebookDist_sq_le_of_mem_codebookInlierRegion {q : ℕ}
    {Q : Finset (EuclideanSpace ℝ (Fin q))} {τ : ℝ} {g : EuclideanSpace ℝ (Fin q)}
    (hg : g ∈ codebookInlierRegion Q τ) :
    (codebookDist Q g) ^ 2 ≤ τ ^ 2 := by
  have hnonneg : 0 ≤ codebookDist Q g := codebookDist_nonneg Q g
  exact sq_le_sq.mpr (by rw [abs_of_nonneg hnonneg, abs_of_nonneg (le_trans hnonneg hg)]; exact hg)

/-- Auxiliary bound: for $g \notin A_Q(\tau)$ with $\tau \ge 0$, the squared quantization distance
satisfies $\tau^2 \le d_Q(g)^2$. -/
theorem sq_le_codebookDist_sq_of_notMem_codebookInlierRegion {q : ℕ}
    {Q : Finset (EuclideanSpace ℝ (Fin q))} {τ : ℝ} (hτ : 0 ≤ τ)
    {g : EuclideanSpace ℝ (Fin q)} (hg : g ∉ codebookInlierRegion Q τ) :
    τ ^ 2 ≤ (codebookDist Q g) ^ 2 := by
  have hlt : τ < codebookDist Q g := not_le.mp hg
  have hnonneg : 0 ≤ codebookDist Q g := codebookDist_nonneg Q g
  exact sq_le_sq.mpr (by rw [abs_of_nonneg hτ, abs_of_nonneg hnonneg]; exact le_of_lt hlt)

/-- **Pointwise threshold variational inequality** (Appendix E, lines 980–982):
For any threshold $\tau \ge 0$ and any candidate inlier region $S \subseteq \mathbb{R}^q$,
$$d_Q(g)^2 \mathbf{1}_{A_Q(\tau)}(g) - d_Q(g)^2 \mathbf{1}_S(g)
  \le \tau^2 \bigl(\mathbf{1}_{A_Q(\tau)}(g) - \mathbf{1}_S(g)\bigr).$$
Equivalently, exchanging an inlier outside $A_Q(\tau)$ (where $d_Q(g) > \tau$) for an outlier
inside $A_Q(\tau)$ (where $d_Q(g) \le \tau$) strictly reduces the squared quantization error. -/
theorem codebookInlierRegion_indicator_sq_sub_le {q : ℕ}
    (Q : Finset (EuclideanSpace ℝ (Fin q))) {τ : ℝ} (hτ : 0 ≤ τ)
    (S : Set (EuclideanSpace ℝ (Fin q))) (g : EuclideanSpace ℝ (Fin q)) :
    (codebookInlierRegion Q τ).indicator (fun x ↦ (codebookDist Q x) ^ 2) g -
      S.indicator (fun x ↦ (codebookDist Q x) ^ 2) g ≤
    τ ^ 2 * ((codebookInlierRegion Q τ).indicator (fun _ ↦ (1 : ℝ)) g -
      S.indicator (fun _ ↦ (1 : ℝ)) g) := by
  by_cases hgA : g ∈ codebookInlierRegion Q τ
  · by_cases hgS : g ∈ S
    · simp [hgA, hgS]
    · simp only [indicator_of_mem hgA, indicator_of_notMem hgS, sub_zero, mul_one]
      exact codebookDist_sq_le_of_mem_codebookInlierRegion hgA
  · by_cases hgS : g ∈ S
    · simp only [indicator_of_notMem hgA, indicator_of_mem hgS, zero_sub, mul_neg, mul_one,
        neg_le_neg_iff]
      exact sq_le_codebookDist_sq_of_notMem_codebookInlierRegion hτ hgA
    · simp [hgA, hgS]

/-- Factored form of the pointwise threshold variational inequality:
$(d_Q(g)^2 - \tau^2)(\mathbf{1}_{A_Q(\tau)}(g) - \mathbf{1}_S(g)) \le 0$. -/
theorem codebookInlierRegion_mul_indicator_sub_nonpos {q : ℕ}
    (Q : Finset (EuclideanSpace ℝ (Fin q))) {τ : ℝ} (hτ : 0 ≤ τ)
    (S : Set (EuclideanSpace ℝ (Fin q))) (g : EuclideanSpace ℝ (Fin q)) :
    ((codebookDist Q g) ^ 2 - τ ^ 2) *
      ((codebookInlierRegion Q τ).indicator (fun _ ↦ (1 : ℝ)) g -
        S.indicator (fun _ ↦ (1 : ℝ)) g) ≤ 0 := by
  have h := codebookInlierRegion_indicator_sq_sub_le Q hτ S g
  by_cases hgA : g ∈ codebookInlierRegion Q τ <;> by_cases hgS : g ∈ S
  · simp [hgA, hgS]
  · simp only [indicator_of_mem hgA, indicator_of_notMem hgS, sub_zero, mul_one] at h ⊢
    linarith
  · simp only [indicator_of_notMem hgA, indicator_of_mem hgS, zero_sub, mul_neg, mul_one] at h ⊢
    linarith
  · simp [hgA, hgS]

/-- Helper lemma: integrating the indicator of a measurable preimage `{ω | G ω ∈ B}` of constant `1`
yields `μ.real {ω | G ω ∈ B}`. -/
theorem integral_indicator_preimage_one {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) {q : ℕ} (G : Ω → EuclideanSpace ℝ (Fin q))
    (B : Set (EuclideanSpace ℝ (Fin q)))
    (hMeas : MeasurableSet {ω | G ω ∈ B}) :
    (∫ ω, B.indicator (fun _ ↦ (1 : ℝ)) (G ω) ∂μ) = μ.real {ω | G ω ∈ B} := by
  have h_eq : (fun ω ↦ B.indicator (fun _ ↦ (1 : ℝ)) (G ω)) =
      ({ω | G ω ∈ B} : Set Ω).indicator (1 : Ω → ℝ) := by
    ext ω
    by_cases hω : G ω ∈ B
    · have hmem : ω ∈ ({ω | G ω ∈ B} : Set Ω) := hω
      rw [indicator_of_mem hω, indicator_of_mem hmem, Pi.one_apply]
    · have hnot : ω ∉ ({ω | G ω ∈ B} : Set Ω) := hω
      rw [indicator_of_notMem hω, indicator_of_notMem hnot]
  rw [h_eq, integral_indicator_one hMeas]

/-- **Integral optimality of the codebook inlier region $A_Q(\tau)$** (Appendix E, lines 980–982):
If a candidate inlier region $S \subseteq \mathbb{R}^q$ captures at least as much probability mass
of $G$ as $A_Q(\tau)$ (i.e., $\mathbb{P}(G \in A_Q(\tau)) \le \mathbb{P}(G \in S)$), then the
expected squared quantization error over $A_Q(\tau)$ does not exceed that over $S$. -/
theorem codebookError_le_of_measure_le {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) {q : ℕ} (Q : Finset (EuclideanSpace ℝ (Fin q)))
    {τ : ℝ} (hτ : 0 ≤ τ) (G : Ω → EuclideanSpace ℝ (Fin q))
    (S : Set (EuclideanSpace ℝ (Fin q)))
    (hMeasA : MeasurableSet {ω | G ω ∈ codebookInlierRegion Q τ})
    (hMeasS : MeasurableSet {ω | G ω ∈ S})
    (hIntA : Integrable (fun ω ↦ (codebookInlierRegion Q τ).indicator
      (fun g ↦ (codebookDist Q g) ^ 2) (G ω)) μ)
    (hIntS : Integrable (fun ω ↦ S.indicator
      (fun g ↦ (codebookDist Q g) ^ 2) (G ω)) μ)
    (hInt1A : Integrable (fun ω ↦ (codebookInlierRegion Q τ).indicator
      (fun _ ↦ (1 : ℝ)) (G ω)) μ)
    (hInt1S : Integrable (fun ω ↦ S.indicator (fun _ ↦ (1 : ℝ)) (G ω)) μ)
    (hprob : μ.real {ω | G ω ∈ codebookInlierRegion Q τ} ≤ μ.real {ω | G ω ∈ S}) :
    (∫ ω, (codebookInlierRegion Q τ).indicator (fun g ↦ (codebookDist Q g) ^ 2) (G ω) ∂μ) ≤
      ∫ ω, S.indicator (fun g ↦ (codebookDist Q g) ^ 2) (G ω) ∂μ := by
  have hdiff :
      (∫ ω, ((codebookInlierRegion Q τ).indicator (fun g ↦ (codebookDist Q g) ^ 2) (G ω) -
        S.indicator (fun g ↦ (codebookDist Q g) ^ 2) (G ω)) ∂μ) ≤
      ∫ ω, τ ^ 2 * ((codebookInlierRegion Q τ).indicator (fun _ ↦ (1 : ℝ)) (G ω) -
        S.indicator (fun _ ↦ (1 : ℝ)) (G ω)) ∂μ := by
    apply integral_mono (hIntA.sub hIntS) ((hInt1A.sub hInt1S).const_mul (τ ^ 2))
    intro ω
    exact codebookInlierRegion_indicator_sq_sub_le Q hτ S (G ω)
  rw [integral_sub hIntA hIntS, integral_const_mul, integral_sub hInt1A hInt1S,
    integral_indicator_preimage_one μ G (codebookInlierRegion Q τ) hMeasA,
    integral_indicator_preimage_one μ G S hMeasS] at hdiff
  have hnonpos : τ ^ 2 * (μ.real {ω | G ω ∈ codebookInlierRegion Q τ} -
      μ.real {ω | G ω ∈ S}) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (sq_nonneg τ) (sub_nonpos.mpr hprob)
  linarith

/-- **Equal-probability optimality of $A_Q(\tau)$** (Appendix E, lines 980–982):
Among all candidate inlier regions $S \subseteq \mathbb{R}^q$ with the same inlier probability
$\mathbb{P}(G \in S) = \mathbb{P}(G \in A_Q(\tau)) = 1 - p$, the threshold region $A_Q(\tau)$
minimizes the expected squared quantization error. -/
theorem codebookError_le_of_measure_eq {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) {q : ℕ} (Q : Finset (EuclideanSpace ℝ (Fin q)))
    {τ : ℝ} (hτ : 0 ≤ τ) (G : Ω → EuclideanSpace ℝ (Fin q))
    (S : Set (EuclideanSpace ℝ (Fin q)))
    (hMeasA : MeasurableSet {ω | G ω ∈ codebookInlierRegion Q τ})
    (hMeasS : MeasurableSet {ω | G ω ∈ S})
    (hIntA : Integrable (fun ω ↦ (codebookInlierRegion Q τ).indicator
      (fun g ↦ (codebookDist Q g) ^ 2) (G ω)) μ)
    (hIntS : Integrable (fun ω ↦ S.indicator
      (fun g ↦ (codebookDist Q g) ^ 2) (G ω)) μ)
    (hInt1A : Integrable (fun ω ↦ (codebookInlierRegion Q τ).indicator
      (fun _ ↦ (1 : ℝ)) (G ω)) μ)
    (hInt1S : Integrable (fun ω ↦ S.indicator (fun _ ↦ (1 : ℝ)) (G ω)) μ)
    (hprob : μ.real {ω | G ω ∈ codebookInlierRegion Q τ} = μ.real {ω | G ω ∈ S}) :
    (∫ ω, (codebookInlierRegion Q τ).indicator (fun g ↦ (codebookDist Q g) ^ 2) (G ω) ∂μ) ≤
      ∫ ω, S.indicator (fun g ↦ (codebookDist Q g) ^ 2) (G ω) ∂μ :=
  codebookError_le_of_measure_le μ Q hτ G S hMeasA hMeasS hIntA hIntS hInt1A hInt1S (le_of_eq hprob)

/-! ### 4. Gaussian-Model Codebook Error and Truncated-Distance Identity -/

/-- The per-coordinate expected squared quantization error of inliers under codebook $Q$ and
distance threshold $\tau$ (Appendix E, lines 987–988):
$$\epsilon(Q, p)
  = \frac{1}{q}\mathbb{E}\!\left[d_Q(G)^2 \mathbf{1}_{\{G \in A_Q(\tau)\}}\right].$$ -/
noncomputable def codebookModelError {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) {q : ℕ} (Q : Finset (EuclideanSpace ℝ (Fin q))) (τ : ℝ)
    (G : Ω → EuclideanSpace ℝ (Fin q)) : ℝ :=
  (1 / (q : ℝ)) * ∫ ω, (codebookInlierRegion Q τ).indicator
    (fun g ↦ (codebookDist Q g) ^ 2) (G ω) ∂μ

theorem codebookModelError_def {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) {q : ℕ} (Q : Finset (EuclideanSpace ℝ (Fin q))) (τ : ℝ)
    (G : Ω → EuclideanSpace ℝ (Fin q)) :
    codebookModelError μ Q τ G =
      (1 / (q : ℝ)) * ∫ ω, (codebookInlierRegion Q τ).indicator
        (fun g ↦ (codebookDist Q g) ^ 2) (G ω) ∂μ := by
  rfl

/-- The per-coordinate codebook model error $\epsilon(Q, p)$ is always nonnegative. -/
theorem codebookModelError_nonneg {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) {q : ℕ} (Q : Finset (EuclideanSpace ℝ (Fin q))) (τ : ℝ)
    (G : Ω → EuclideanSpace ℝ (Fin q)) :
    0 ≤ codebookModelError μ Q τ G := by
  unfold codebookModelError
  apply mul_nonneg (by positivity)
  apply integral_nonneg
  intro ω
  exact indicator_nonneg (fun g _ ↦ sq_nonneg (codebookDist Q g)) (G ω)

/-- **Pointwise truncated-distance decomposition** (Appendix E, line 989):
For $\tau \ge 0$ and any $g \in \mathbb{R}^q$,
$$\min\{d_Q(g)^2, \tau^2\} = d_Q(g)^2 \mathbf{1}_{A_Q(\tau)}(g)
  + \tau^2 \mathbf{1}_{A_Q(\tau)^c}(g).$$ -/
theorem min_codebookDist_sq_eq_indicator_add {q : ℕ}
    (Q : Finset (EuclideanSpace ℝ (Fin q))) {τ : ℝ} (hτ : 0 ≤ τ)
    (g : EuclideanSpace ℝ (Fin q)) :
    min ((codebookDist Q g) ^ 2) (τ ^ 2) =
      (codebookInlierRegion Q τ).indicator (fun x ↦ (codebookDist Q x) ^ 2) g +
        (codebookInlierRegion Q τ)ᶜ.indicator (fun _ ↦ τ ^ 2) g := by
  by_cases hg : g ∈ codebookInlierRegion Q τ
  · have hle : (codebookDist Q g) ^ 2 ≤ τ ^ 2 :=
      codebookDist_sq_le_of_mem_codebookInlierRegion hg
    simp [hg, min_eq_left hle]
  · have hge : τ ^ 2 ≤ (codebookDist Q g) ^ 2 :=
      sq_le_codebookDist_sq_of_notMem_codebookInlierRegion hτ hg
    simp [hg, min_eq_right hge]

/-- **Truncated-distance identity for the codebook model error** (Appendix E, lines 987–989):
When $\tau \ge 0$ and $p = \mathbb{P}(G \notin A_Q(\tau))$ is the outlier retention fraction,
$$\epsilon(Q, p)
  = \frac{1}{q}\mathbb{E}\!\left[d_Q(G)^2 \mathbf{1}_{\{G \in A_Q(\tau)\}}\right]
  = \frac{\mathbb{E}[\min\{d_Q(G)^2, \tau^2\}] - p\tau^2}{q}.$$ -/
theorem codebookModelError_eq_truncated {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) {q : ℕ} (Q : Finset (EuclideanSpace ℝ (Fin q)))
    {τ : ℝ} (hτ : 0 ≤ τ) (G : Ω → EuclideanSpace ℝ (Fin q))
    (hMeasA : MeasurableSet {ω | G ω ∈ codebookInlierRegion Q τ}) {p : ℝ}
    (hp : p = μ.real {ω | G ω ∉ codebookInlierRegion Q τ})
    (hIntA : Integrable (fun ω ↦ (codebookInlierRegion Q τ).indicator
      (fun g ↦ (codebookDist Q g) ^ 2) (G ω)) μ)
    (hIntAc : Integrable (fun ω ↦ (codebookInlierRegion Q τ)ᶜ.indicator
      (fun _ ↦ (1 : ℝ)) (G ω)) μ) :
    codebookModelError μ Q τ G =
      ((∫ ω, min ((codebookDist Q (G ω)) ^ 2) (τ ^ 2) ∂μ) - p * τ ^ 2) / (q : ℝ) := by
  have h_eq : (fun ω ↦ (codebookInlierRegion Q τ)ᶜ.indicator (fun _ ↦ τ ^ 2) (G ω)) =
      fun ω ↦ τ ^ 2 * (codebookInlierRegion Q τ)ᶜ.indicator (fun _ ↦ (1 : ℝ)) (G ω) := by
    ext ω
    by_cases hω : G ω ∈ (codebookInlierRegion Q τ)ᶜ
    · rw [indicator_of_mem hω, indicator_of_mem hω, mul_one]
    · rw [indicator_of_notMem hω, indicator_of_notMem hω, mul_zero]
  have hIntAc_tau : Integrable (fun ω ↦ (codebookInlierRegion Q τ)ᶜ.indicator
      (fun _ ↦ τ ^ 2) (G ω)) μ := by
    rw [h_eq]
    exact hIntAc.const_mul (τ ^ 2)
  have hmin : (∫ ω, min ((codebookDist Q (G ω)) ^ 2) (τ ^ 2) ∂μ) =
      (∫ ω, (codebookInlierRegion Q τ).indicator (fun g ↦ (codebookDist Q g) ^ 2) (G ω) ∂μ) +
        (∫ ω, (codebookInlierRegion Q τ)ᶜ.indicator (fun _ ↦ τ ^ 2) (G ω) ∂μ) := by
    have hpt : (fun ω ↦ min ((codebookDist Q (G ω)) ^ 2) (τ ^ 2)) =
        fun ω ↦ (codebookInlierRegion Q τ).indicator (fun g ↦ (codebookDist Q g) ^ 2) (G ω) +
          (codebookInlierRegion Q τ)ᶜ.indicator (fun _ ↦ τ ^ 2) (G ω) := by
      ext ω
      exact min_codebookDist_sq_eq_indicator_add Q hτ (G ω)
    rw [hpt, integral_add hIntA hIntAc_tau]
  have hMeasGAc : MeasurableSet {ω | G ω ∈ (codebookInlierRegion Q τ)ᶜ} :=
    hMeasA.compl
  have hAc_eval : (∫ ω, (codebookInlierRegion Q τ)ᶜ.indicator (fun _ ↦ τ ^ 2) (G ω) ∂μ) =
      p * τ ^ 2 := by
    rw [h_eq, integral_const_mul,
      integral_indicator_preimage_one μ G (codebookInlierRegion Q τ)ᶜ hMeasGAc]
    have hset : ({ω | G ω ∈ (codebookInlierRegion Q τ)ᶜ} : Set Ω) =
        {ω | G ω ∉ codebookInlierRegion Q τ} := rfl
    rw [hset, ← hp, mul_comm]
  rw [codebookModelError_def, hmin, hAc_eval]
  ring

/-! ### 5. Alternating Joint Offline Optimization Steps -/

/-- **Step 1 of joint offline optimization (threshold update optimality)**
(Appendix E, lines 991–994):
For a fixed codebook $Q$, choosing $\tau$ so that $A_Q(\tau)$ has inlier probability $1 - p$
yields a per-coordinate error $\epsilon(Q, p)$ no larger than that of any other candidate inlier
region $A \subseteq \mathbb{R}^q$ of equal (or larger) inlier probability. -/
theorem codebookModelError_le_of_measure_le {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) {q : ℕ} (Q : Finset (EuclideanSpace ℝ (Fin q)))
    {τ : ℝ} (hτ : 0 ≤ τ) (G : Ω → EuclideanSpace ℝ (Fin q))
    (A : Set (EuclideanSpace ℝ (Fin q)))
    (hMeasA : MeasurableSet {ω | G ω ∈ codebookInlierRegion Q τ})
    (hMeasCand : MeasurableSet {ω | G ω ∈ A})
    (hIntA : Integrable (fun ω ↦ (codebookInlierRegion Q τ).indicator
      (fun g ↦ (codebookDist Q g) ^ 2) (G ω)) μ)
    (hIntCand : Integrable (fun ω ↦ A.indicator
      (fun g ↦ (codebookDist Q g) ^ 2) (G ω)) μ)
    (hInt1A : Integrable (fun ω ↦ (codebookInlierRegion Q τ).indicator
      (fun _ ↦ (1 : ℝ)) (G ω)) μ)
    (hInt1Cand : Integrable (fun ω ↦ A.indicator (fun _ ↦ (1 : ℝ)) (G ω)) μ)
    (hprob : μ.real {ω | G ω ∈ codebookInlierRegion Q τ} ≤ μ.real {ω | G ω ∈ A}) :
    codebookModelError μ Q τ G ≤
      (1 / (q : ℝ)) * ∫ ω, A.indicator (fun g ↦ (codebookDist Q g) ^ 2) (G ω) ∂μ := by
  unfold codebookModelError
  exact mul_le_mul_of_nonneg_left
    (codebookError_le_of_measure_le μ Q hτ G A hMeasA hMeasCand hIntA hIntCand hInt1A hInt1Cand
      hprob)
    (by positivity)

/-- Equal-probability specialization of `codebookModelError_le_of_measure_le`:
among all candidate inlier regions $A \subseteq \mathbb{R}^q$ with the same inlier probability
$\mathbb{P}(G \in A) = \mathbb{P}(G \in A_Q(\tau)) = 1 - p$, the threshold region $A_Q(\tau)$
minimizes the per-coordinate codebook model error. -/
theorem codebookModelError_le_of_measure_eq {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) {q : ℕ} (Q : Finset (EuclideanSpace ℝ (Fin q)))
    {τ : ℝ} (hτ : 0 ≤ τ) (G : Ω → EuclideanSpace ℝ (Fin q))
    (A : Set (EuclideanSpace ℝ (Fin q)))
    (hMeasA : MeasurableSet {ω | G ω ∈ codebookInlierRegion Q τ})
    (hMeasCand : MeasurableSet {ω | G ω ∈ A})
    (hIntA : Integrable (fun ω ↦ (codebookInlierRegion Q τ).indicator
      (fun g ↦ (codebookDist Q g) ^ 2) (G ω)) μ)
    (hIntCand : Integrable (fun ω ↦ A.indicator
      (fun g ↦ (codebookDist Q g) ^ 2) (G ω)) μ)
    (hInt1A : Integrable (fun ω ↦ (codebookInlierRegion Q τ).indicator
      (fun _ ↦ (1 : ℝ)) (G ω)) μ)
    (hInt1Cand : Integrable (fun ω ↦ A.indicator (fun _ ↦ (1 : ℝ)) (G ω)) μ)
    (hprob : μ.real {ω | G ω ∈ codebookInlierRegion Q τ} = μ.real {ω | G ω ∈ A}) :
    codebookModelError μ Q τ G ≤
      (1 / (q : ℝ)) * ∫ ω, A.indicator (fun g ↦ (codebookDist Q g) ^ 2) (G ω) ∂μ :=
  codebookModelError_le_of_measure_le μ Q hτ G A hMeasA hMeasCand hIntA hIntCand hInt1A hInt1Cand
    (le_of_eq hprob)

/-- Pointwise inner-product expansion of the difference of squared distances to two candidate
codewords $a$ and $c$:
$$\|g - a\|_2^2 - \|g - c\|_2^2
  = 2\langle c - a, g\rangle - 2\langle c - a, c\rangle + \|a - c\|_2^2.$$ -/
theorem norm_sub_sq_sub_norm_sub_sq {q : ℕ}
    (g a c : EuclideanSpace ℝ (Fin q)) :
    ‖g - a‖ ^ 2 - ‖g - c‖ ^ 2 =
      2 * ⟪c - a, g⟫ - 2 * ⟪c - a, c⟫ + ‖a - c‖ ^ 2 := by
  have hsplit : g - a = (g - c) + (c - a) := by abel
  have hnorm_ac : ‖c - a‖ = ‖a - c‖ := norm_sub_rev c a
  rw [hsplit, norm_add_sq_real, real_inner_comm (c - a) (g - c), inner_sub_right, hnorm_ac]
  ring

/-- **Step 2 of joint offline optimization (Voronoi-cell centroid bias-variance decomposition)**
(Appendix E, lines 992–994):
For any Voronoi-cell inlier event $V \subseteq \Omega$, old codeword
$a \in \mathbb{R}^q$, and cell centroid $c \in \mathbb{R}^q$ satisfying
$\mu(V) \cdot c = \int_{\omega \in V} G(\omega)\,d\mu(\omega)$,
$$\int_{\omega \in V} \|G(\omega) - c\|_2^2\,d\mu(\omega)
  = \left(\int_{\omega \in V} \|G(\omega) - a\|_2^2\,d\mu(\omega)\right)
    - \mu(V)\,\|a - c\|_2^2.$$ -/
theorem voronoiCell_centroid_sq_error_eq {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) {q : ℕ} (V : Set Ω)
    (G : Ω → EuclideanSpace ℝ (Fin q)) (a c : EuclideanSpace ℝ (Fin q))
    (hIntG : IntegrableOn G V μ)
    (hIntA : IntegrableOn (fun ω ↦ ‖G ω - a‖ ^ 2) V μ)
    (hIntC : IntegrableOn (fun ω ↦ ‖G ω - c‖ ^ 2) V μ)
    (hcentroid : (μ.real V) • c = ∫ ω in V, G ω ∂μ) :
    (∫ ω in V, ‖G ω - c‖ ^ 2 ∂μ) =
      (∫ ω in V, ‖G ω - a‖ ^ 2 ∂μ) - (μ.real V) * ‖a - c‖ ^ 2 := by
  have hL : (∫ ω in V, ⟪c - a, G ω⟫ ∂μ) = (μ.real V) * ⟪c - a, c⟫ := by
    have hcomm := (innerSL ℝ (c - a)).integral_comp_comm hIntG
    simp only [innerSL_apply_apply] at hcomm
    rw [hcomm, ← hcentroid, real_inner_smul_right]
  have hIntInner : IntegrableOn (fun ω ↦ ⟪c - a, G ω⟫) V μ :=
    (innerSL ℝ (c - a)).integrable_comp hIntG
  have hIntSub : IntegrableOn (fun ω ↦ ‖G ω - a‖ ^ 2 - ‖G ω - c‖ ^ 2) V μ :=
    hIntA.sub hIntC
  have hpt : (fun ω ↦ (‖G ω - a‖ ^ 2 - ‖G ω - c‖ ^ 2) - 2 * ⟪c - a, G ω⟫) =
      fun _ ↦ -2 * ⟪c - a, c⟫ + ‖a - c‖ ^ 2 := by
    ext ω
    linarith [norm_sub_sq_sub_norm_sub_sq (G ω) a c]
  have hdiff :
      (∫ ω in V, ‖G ω - a‖ ^ 2 ∂μ) - (∫ ω in V, ‖G ω - c‖ ^ 2 ∂μ) -
        2 * (∫ ω in V, ⟪c - a, G ω⟫ ∂μ) =
      (μ.real V) * (-2 * ⟪c - a, c⟫ + ‖a - c‖ ^ 2) := by
    rw [← integral_sub hIntA hIntC, ← integral_const_mul,
      ← integral_sub hIntSub (hIntInner.const_mul 2), hpt,
      setIntegral_const, smul_eq_mul]
  rw [hL] at hdiff
  linarith

/-- **Step 2 of joint offline optimization (centroid update does not increase cell error)**
(Appendix E, lines 992–994):
Replacing a codeword $a$ on its inlier Voronoi cell $V$ by the conditional centroid $c$
(satisfying $\mu(V) \cdot c = \int_{\omega \in V} G(\omega)\,d\mu(\omega)$) never increases the
expected squared quantization error on $V$. -/
theorem voronoiCell_centroid_sq_error_le {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) {q : ℕ} (V : Set Ω)
    (G : Ω → EuclideanSpace ℝ (Fin q)) (a c : EuclideanSpace ℝ (Fin q))
    (hIntG : IntegrableOn G V μ)
    (hIntA : IntegrableOn (fun ω ↦ ‖G ω - a‖ ^ 2) V μ)
    (hIntC : IntegrableOn (fun ω ↦ ‖G ω - c‖ ^ 2) V μ)
    (hcentroid : (μ.real V) • c = ∫ ω in V, G ω ∂μ) :
    (∫ ω in V, ‖G ω - c‖ ^ 2 ∂μ) ≤ ∫ ω in V, ‖G ω - a‖ ^ 2 ∂μ := by
  rw [voronoiCell_centroid_sq_error_eq μ V G a c hIntG hIntA hIntC hcentroid]
  have hnonneg : 0 ≤ (μ.real V) * ‖a - c‖ ^ 2 :=
    mul_nonneg ENNReal.toReal_nonneg (sq_nonneg ‖a - c‖)
  linarith

/-- Reassigning any vector $g$ from an updated cell centroid $c \in Q'$ to its nearest codeword in
the updated codebook $Q'$ can only decrease or preserve the squared quantization distance:
$d_{Q'}(g)^2 \le \|g - c\|_2^2$. -/
theorem codebookDist_sq_le_norm_sub_sq_of_mem {q : ℕ}
    {Q' : Finset (EuclideanSpace ℝ (Fin q))} {c : EuclideanSpace ℝ (Fin q)}
    (hc : c ∈ Q') (g : EuclideanSpace ℝ (Fin q)) :
    (codebookDist Q' g) ^ 2 ≤ ‖g - c‖ ^ 2 := by
  have hle : codebookDist Q' g ≤ ‖g - c‖ := codebookDist_le_of_mem hc g
  have h0 : 0 ≤ codebookDist Q' g := codebookDist_nonneg Q' g
  exact sq_le_sq.mpr (by rw [abs_of_nonneg h0, abs_of_nonneg (norm_nonneg (g - c))]; exact hle)

/-- **Combined Voronoi-cell update bound** (Appendix E, lines 992–994):
On any inlier Voronoi cell $V$ whose codeword $a$ is updated to its conditional centroid
$c \in Q'$, the expected squared nearest-codeword distance under the updated codebook $Q'$
is bounded above by the cell's squared error under the old codeword $a$:
$$\int_{\omega \in V} d_{Q'}(G(\omega))^2\,d\mu(\omega)
  \le \int_{\omega \in V} \|G(\omega) - c\|_2^2\,d\mu(\omega)
  \le \int_{\omega \in V} \|G(\omega) - a\|_2^2\,d\mu(\omega).$$ -/
theorem voronoiCell_codebookDist_sq_integral_le {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) {q : ℕ} (V : Set Ω)
    (G : Ω → EuclideanSpace ℝ (Fin q))
    {Q' : Finset (EuclideanSpace ℝ (Fin q))} (a c : EuclideanSpace ℝ (Fin q))
    (hc : c ∈ Q')
    (hIntG : IntegrableOn G V μ)
    (hIntQ' : IntegrableOn (fun ω ↦ (codebookDist Q' (G ω)) ^ 2) V μ)
    (hIntA : IntegrableOn (fun ω ↦ ‖G ω - a‖ ^ 2) V μ)
    (hIntC : IntegrableOn (fun ω ↦ ‖G ω - c‖ ^ 2) V μ)
    (hcentroid : (μ.real V) • c = ∫ ω in V, G ω ∂μ) :
    (∫ ω in V, (codebookDist Q' (G ω)) ^ 2 ∂μ) ≤ ∫ ω in V, ‖G ω - a‖ ^ 2 ∂μ := by
  calc
    (∫ ω in V, (codebookDist Q' (G ω)) ^ 2 ∂μ) ≤ ∫ ω in V, ‖G ω - c‖ ^ 2 ∂μ := by
      apply integral_mono hIntQ' hIntC
      intro ω
      exact codebookDist_sq_le_norm_sub_sq_of_mem hc (G ω)
    _ ≤ ∫ ω in V, ‖G ω - a‖ ^ 2 ∂μ :=
      voronoiCell_centroid_sq_error_le μ V G a c hIntG hIntA hIntC hcentroid

/-! ### 6. Concrete Non-Vacuity Benchmarks on `EuclideanSpace ℝ (Fin 2)` -/

/-- Concrete benchmark on `EuclideanSpace ℝ (Fin 2)` (matching $q = 2$ in
Figure 6 / Appendix E, lines 1014–1022): for the nonempty codebook $Q = \{0\}$, the origin lies
in the inlier region $A_Q(1)$ with zero quantization error, and $A_Q(1) = B(0, 1)$. -/
theorem codebookInlierRegion_benchmark_fin2 :
    let Q : Finset (EuclideanSpace ℝ (Fin 2)) := {0}
    (0 : EuclideanSpace ℝ (Fin 2)) ∈ codebookInlierRegion Q 1 ∧
      codebookDist Q (0 : EuclideanSpace ℝ (Fin 2)) = 0 ∧
      codebookInlierRegion Q 1 = Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 := by
  dsimp only
  have hmem : (0 : EuclideanSpace ℝ (Fin 2)) ∈ ({0} : Finset (EuclideanSpace ℝ (Fin 2))) :=
    Finset.mem_singleton_self 0
  have h0 : codebookDist ({0} : Finset (EuclideanSpace ℝ (Fin 2))) 0 = 0 :=
    codebookDist_eq_zero_of_mem hmem
  refine ⟨?_, h0, ?_⟩
  · rw [mem_codebookInlierRegion, h0]
    norm_num
  · rw [codebookInlierRegion_eq_biUnion_closedBall (Finset.singleton_nonempty 0) 1]
    simp

/-- **Concrete 2-point codebook non-vacuity theorem on `EuclideanSpace ℝ (Fin 2)`**:
For the 2-point codebook $Q_2 = \{a_0, a_1\} \subset \mathbb{R}^2$ with $a_0 = (0, 0)$ and
$a_1 = (3, 0)$:
1. $Q_2$ has cardinality $2$, and its threshold inlier region $A_{Q_2}(1)$ is the union of the two
   closed balls $B(a_0, 1) \cup B(a_1, 1)$.
2. Both $a_0$ and $a_1$ lie in $A_{Q_2}(1)$, whereas $a_1 \notin A_{\{a_0\}}(1)$.
3. Enlarging the codebook from $\{a_0\}$ to $Q_2$ strictly reduces the squared quantization error
   at $a_1$ from $9$ to $0$. -/
theorem twoPointCodebook_fin2_strict_error_reduction :
    let a₀ : EuclideanSpace ℝ (Fin 2) := 0
    let a₁ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 3
    let Q₂ : Finset (EuclideanSpace ℝ (Fin 2)) := {a₀, a₁}
    Q₂.card = 2 ∧
      codebookInlierRegion Q₂ 1 = Metric.closedBall a₀ 1 ∪ Metric.closedBall a₁ 1 ∧
      a₀ ∈ codebookInlierRegion Q₂ 1 ∧
      a₁ ∈ codebookInlierRegion Q₂ 1 ∧
      a₁ ∉ codebookInlierRegion ({a₀} : Finset (EuclideanSpace ℝ (Fin 2))) 1 ∧
      (codebookDist Q₂ a₁) ^ 2 <
        (codebookDist ({a₀} : Finset (EuclideanSpace ℝ (Fin 2))) a₁) ^ 2 := by
  intro a₀ a₁ Q₂
  have hnorm_a1 : ‖a₁‖ = 3 := by
    dsimp [a₁, EuclideanSpace.single]
    rw [PiLp.norm_single]
    norm_num
  have hne : a₀ ≠ a₁ := by
    intro h
    have h0 : ‖a₀‖ = 0 := norm_zero
    rw [h, hnorm_a1] at h0
    norm_num at h0
  have hcard : Q₂.card = 2 := Finset.card_pair hne
  have hQ₂_nonempty : Q₂.Nonempty := ⟨a₀, by simp [Q₂]⟩
  have hRegion : codebookInlierRegion Q₂ 1 =
      Metric.closedBall a₀ 1 ∪ Metric.closedBall a₁ 1 := by
    rw [codebookInlierRegion_eq_biUnion_closedBall hQ₂_nonempty 1]
    simp [Q₂]
  have ha0_mem : a₀ ∈ codebookInlierRegion Q₂ 1 := by
    rw [mem_codebookInlierRegion, codebookDist_eq_zero_of_mem (by simp [Q₂])]
    norm_num
  have ha1_mem : a₁ ∈ codebookInlierRegion Q₂ 1 := by
    rw [mem_codebookInlierRegion, codebookDist_eq_zero_of_mem (by simp [Q₂])]
    norm_num
  have hdist_single : codebookDist ({a₀} : Finset (EuclideanSpace ℝ (Fin 2))) a₁ = 3 := by
    rw [codebookDist_of_nonempty (Finset.singleton_nonempty a₀), Finset.inf'_singleton]
    dsimp [a₀]
    rw [sub_zero, hnorm_a1]
  have ha1_notMem : a₁ ∉ codebookInlierRegion ({a₀} : Finset (EuclideanSpace ℝ (Fin 2))) 1 := by
    rw [mem_codebookInlierRegion, hdist_single]
    norm_num
  have hstrict : (codebookDist Q₂ a₁) ^ 2 <
      (codebookDist ({a₀} : Finset (EuclideanSpace ℝ (Fin 2))) a₁) ^ 2 := by
    rw [codebookDist_eq_zero_of_mem (by simp [Q₂]), hdist_single]
    norm_num
  exact ⟨hcard, hRegion, ha0_mem, ha1_mem, ha1_notMem, hstrict⟩

end Papers.arxiv_2609_36032

end
