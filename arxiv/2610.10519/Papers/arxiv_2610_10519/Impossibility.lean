module
/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Luka Radić, Vikrant Singhal, Amartya Sanyal,
"Why Forget-Only Unlearning Needs Memorization", arXiv:2610.10519 (v1),
https://arxiv.org/abs/2610.10519. Original paper copyright (c) 2026 the author(s), licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section
5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See Papers/arxiv-2610.10519/README.md.
-/

public import Papers.arxiv_2610_10519.Preliminaries

/-!
# Impossibility of Forget-Only Unlearning from Shared-Deletion Examples

This module formalizes Section 3 (`\label{sec:impossibility}`) and Appendix B
(`\label{sec:impossibility-proofs}`, Lemma B.1 and Theorem 3.1) of Radić, Singhal, and Sanyal,
*Why Forget-Only Unlearning Needs Memorization* (`arXiv:2610.10519`):

1. **Lemma B.1 — Concentration and disjointness of empty-request neighborhoods
   (`\label{lem:renyi-from-concentration}`)**:
   For $E \subseteq \mathcal{W}$ in a seminormed space $\mathcal{W}$, we define the closed
   $r$-neighborhood $B_r(E) = \{w \in \mathcal{W} \mid \exists z \in E, \|w - z\| \le r\}$
   (`Papers.«arxiv-2610.10519».closedNormNeighborhood`) and the open $r$-neighborhood
   $U_r(E) = \{w \in \mathcal{W} \mid \exists z \in E, \|w - z\| < r\}$
   (`Papers.«arxiv-2610.10519».openNormNeighborhood`). Whenever $\|z_1 - z_2\| > 2r$ for all
   $z_1 \in E_1, z_2 \in E_2$, the neighborhoods $B_r(E_1)$ and $B_r(E_2)$ are disjoint
   (`Papers.«arxiv-2610.10519».disjoint_closedNormNeighborhood`), and under $(\|\cdot\|,
   \Gamma)$-utility
   on empty requests (`Papers.«arxiv-2610.10519».HasNormEmptyRequestUtility`), any distribution $P$
   with
   $P(E) \ge 1 - \kappa$ satisfies $Q(B_r(E)) \ge 1 - \kappa - \Gamma(r)$ for
   $Q = \mathrm{unlearn}(\emptyset) \circ P$
   (`HasNormEmptyRequestUtility.one_sub_le_measureReal_closedNormNeighborhood`
   and `HasNormEmptyRequestUtility.disjoint_and_one_sub_le_measureReal`).
2. **Definition 3 — Shared-deletion example (`\label{def:deletion-gap}`)**:
   An $(N, m, \Delta, \|\cdot\|; \delta_\alpha, \kappa)$-shared-deletion example (s.d.e.) at
   dataset size $n$ (`Papers.«arxiv-2610.10519».IsSharedDeletionExample` and its existential
   predicate
   `Papers.«arxiv-2610.10519».AdmitsSharedDeletionExample`), together with the deterministic-learner
   constructor `Papers.«arxiv-2610.10519».isSharedDeletionExample_deterministicLearner`.
3. **Theorem 3.1 — Impossibility of forget-only unlearning
   (`\label{thm:concentration-impossibility}`)**:
   Over the admissible radius set
   $R = \{r \in (0, \Delta/2) \mid 0 < \kappa + \Gamma(r) < 1\}$
   (`Papers.«arxiv-2610.10519».sdeRadiusSet`), with $u(r) = \kappa + \Gamma(r)$ and
   $\gamma = \frac{\alpha - 1}{\alpha}$, any pair `(learn, unlearn)` satisfying
   $(\alpha, \varepsilon)$-Rényi unlearning and $(\|\cdot\|, \Gamma)$-utility on empty requests on
   an $(N, m, \Delta, \|\cdot\|; \delta_\alpha, \kappa)$-s.d.e. must obey:
   * **Exact collision ($\delta_\alpha = 0$)**:
     $$\varepsilon \ge \sup_{r \in R} \max\left\{
       \log N + \frac{1}{\gamma} \log(1 - u(r)),\;
       \frac{1}{\gamma} \log \frac{N - 1}{N} - \log u(r)
     \right\}$$
     (`Papers.«arxiv-2610.10519».exactCollisionLowerBoundTerm_le_of_isSharedDeletionExample`,
     `Papers.«arxiv-2610.10519».sSup_exactCollisionLowerBoundTerm_le_of_isSharedDeletionExample`,
     `sSup_exactCollisionLowerBoundTerm_le_of_admitsSharedDeletionExample`).
   * **Approximate collision ($\delta_\alpha \ge 0$)**:
     $$\varepsilon \ge \sup_{r \in R} \max\left\{
       \gamma (\log N - \delta_\alpha) + \frac{1}{\gamma} \log(1 - u(r)),\;
       \frac{1}{\gamma^2} \log \frac{N - 1}{N} - \frac{1}{\gamma} \delta_\alpha - \log u(r)
     \right\}$$
     (`Papers.«arxiv-2610.10519».approxCollisionLowerBoundTerm_le_of_isSharedDeletionExample`,
     `Papers.«arxiv-2610.10519».sSup_approxCollisionLowerBoundTerm_le_of_isSharedDeletionExample`,
     `sSup_approxCollisionLowerBoundTerm_le_of_admitsSharedDeletionExample`).

## Main declarations

* `Papers.«arxiv-2610.10519».closedNormNeighborhood`,
  `Papers.«arxiv-2610.10519».openNormNeighborhood`,
  `Papers.«arxiv-2610.10519».isOpen_openNormNeighborhood`,
  `Papers.«arxiv-2610.10519».measurableSet_openNormNeighborhood`,
  `Papers.«arxiv-2610.10519».closedNormNeighborhood_subset_openNormNeighborhood`,
  `Papers.«arxiv-2610.10519».disjoint_closedNormNeighborhood`,
  `Papers.«arxiv-2610.10519».disjoint_openNormNeighborhood`,
  `HasNormEmptyRequestUtility.one_sub_le_measureReal_closedNormNeighborhood`,
  `HasNormEmptyRequestUtility.one_sub_le_measureReal_openNormNeighborhood`,
  `HasNormEmptyRequestUtility.disjoint_and_one_sub_le_measureReal`:
  norm neighborhoods of sets and Lemma B.1 (`\label{lem:renyi-from-concentration}`).
* `Papers.«arxiv-2610.10519».IsSharedDeletionExample`,
  `Papers.«arxiv-2610.10519».isSharedDeletionExample_def`,
  `Papers.«arxiv-2610.10519».isSharedDeletionExample_iff`,
  `Papers.«arxiv-2610.10519».AdmitsSharedDeletionExample`,
  `Papers.«arxiv-2610.10519».admitsSharedDeletionExample_def`,
  `Papers.«arxiv-2610.10519».admitsSharedDeletionExample_iff`,
  `Papers.«arxiv-2610.10519».isSharedDeletionExample_deterministicLearner`:
  Definition 3 (`\label{def:deletion-gap}`, shared-deletion example).
* `Papers.«arxiv-2610.10519».sdeRadiusSet`,
  `Papers.«arxiv-2610.10519».exactCollisionLowerBoundTerm`,
  `Papers.«arxiv-2610.10519».approxCollisionLowerBoundTerm`,
  `Papers.«arxiv-2610.10519».exactCollisionLowerBoundTerm_le_of_isSharedDeletionExample`,
  `Papers.«arxiv-2610.10519».sSup_exactCollisionLowerBoundTerm_le_of_isSharedDeletionExample`,
  `Papers.«arxiv-2610.10519».sSup_exactCollisionLowerBoundTerm_le_of_admitsSharedDeletionExample`,
  `Papers.«arxiv-2610.10519».approxCollisionLowerBoundTerm_le_of_isSharedDeletionExample`,
  `Papers.«arxiv-2610.10519».sSup_approxCollisionLowerBoundTerm_le_of_isSharedDeletionExample`,
  `Papers.«arxiv-2610.10519».sSup_approxCollisionLowerBoundTerm_le_of_admitsSharedDeletionExample`,
  `Papers.«arxiv-2610.10519».gaussian_exactCollision_le_of_admitsSharedDeletionExample`:
  Theorem 3.1 (`\label{thm:concentration-impossibility}`, exact and approximate collision lower
  bounds on $\varepsilon$, and Gaussian empty-request specialization).

## Source correspondence

* `appendix_impossibility_proofs.tex`:
  - `\label{lem:renyi-from-concentration}` (Lemma B.1, lines 4–88):
    `Papers.«arxiv-2610.10519».closedNormNeighborhood`,
    `Papers.«arxiv-2610.10519».disjoint_closedNormNeighborhood`,
    `HasNormEmptyRequestUtility.one_sub_le_measureReal_closedNormNeighborhood`,
    `HasNormEmptyRequestUtility.disjoint_and_one_sub_le_measureReal`.
  - `\label{app:proof-concentration-impossibility}` (Proof of Theorem 3.1, lines 94–224):
    `Papers.«arxiv-2610.10519».exactCollisionLowerBoundTerm_le_of_isSharedDeletionExample`,
    `Papers.«arxiv-2610.10519».approxCollisionLowerBoundTerm_le_of_isSharedDeletionExample`.
* `section_impossibility.tex`:
  - `\label{def:deletion-gap}` (Definition 3, lines 23–51):
    `Papers.«arxiv-2610.10519».IsSharedDeletionExample`,
    `Papers.«arxiv-2610.10519».AdmitsSharedDeletionExample`.
  - `\label{thm:concentration-impossibility}` (Theorem 3.1, lines 67–94 and 203–212):
    `Papers.«arxiv-2610.10519».sdeRadiusSet`,
    `Papers.«arxiv-2610.10519».exactCollisionLowerBoundTerm`,
    `Papers.«arxiv-2610.10519».approxCollisionLowerBoundTerm`,
    `Papers.«arxiv-2610.10519».sSup_exactCollisionLowerBoundTerm_le_of_isSharedDeletionExample`,
    `Papers.«arxiv-2610.10519».sSup_approxCollisionLowerBoundTerm_le_of_isSharedDeletionExample`,
    `Papers.«arxiv-2610.10519».gaussian_exactCollision_le_of_admitsSharedDeletionExample`.

## Formalization notes

None.
-/

public section

open MeasureTheory ProbabilityTheory Set
open InformationTheory
open scoped ENNReal NNReal

namespace Papers.arxiv_2610_10519

/-! ### 1. Lemma B.1 — Concentration & disjointness of empty-request neighborhoods -/

section NormNeighborhoods

variable {X W : Type*} [SeminormedAddCommGroup W]

/-- The closed $r$-neighborhood
$B_r(E) \coloneqq \{w \in W \mid \exists z \in E,\; \|w - z\| \le r\}$ of a subset $E \subseteq W$
(`appendix_impossibility_proofs.tex` lines 31–38). -/
def closedNormNeighborhood (E : Set W) (r : ℝ) : Set W :=
  {w : W | ∃ z ∈ E, ‖w - z‖ ≤ r}

/-- Definitional unfolding of `Papers.«arxiv-2610.10519».closedNormNeighborhood`. -/
theorem closedNormNeighborhood_def (E : Set W) (r : ℝ) :
    closedNormNeighborhood E r = {w : W | ∃ z ∈ E, ‖w - z‖ ≤ r} := by
  rfl

/-- Membership in `Papers.«arxiv-2610.10519».closedNormNeighborhood`. -/
@[simp, grind =]
theorem mem_closedNormNeighborhood {E : Set W} {r : ℝ} {w : W} :
    w ∈ closedNormNeighborhood E r ↔ ∃ z ∈ E, ‖w - z‖ ≤ r :=
  Iff.rfl

/-- The open $r$-neighborhood
$U_r(E) \coloneqq \{w \in W \mid \exists z \in E,\; \|w - z\| < r\}$ of a subset $E \subseteq W$. -/
def openNormNeighborhood (E : Set W) (r : ℝ) : Set W :=
  {w : W | ∃ z ∈ E, ‖w - z‖ < r}

/-- Definitional unfolding of `Papers.«arxiv-2610.10519».openNormNeighborhood`. -/
theorem openNormNeighborhood_def (E : Set W) (r : ℝ) :
    openNormNeighborhood E r = {w : W | ∃ z ∈ E, ‖w - z‖ < r} := by
  rfl

/-- Membership in `Papers.«arxiv-2610.10519».openNormNeighborhood`. -/
@[simp, grind =]
theorem mem_openNormNeighborhood {E : Set W} {r : ℝ} {w : W} :
    w ∈ openNormNeighborhood E r ↔ ∃ z ∈ E, ‖w - z‖ < r :=
  Iff.rfl

/-- For $r \ge 0$, every set $E$ is contained in its closed $r$-neighborhood. -/
theorem subset_closedNormNeighborhood (E : Set W) {r : ℝ} (hr : 0 ≤ r) :
    E ⊆ closedNormNeighborhood E r :=
  fun z hz ↦ ⟨z, hz, by simpa using hr⟩

/-- For $r > 0$, every set $E$ is contained in its open $r$-neighborhood. -/
theorem subset_openNormNeighborhood (E : Set W) {r : ℝ} (hr : 0 < r) :
    E ⊆ openNormNeighborhood E r :=
  fun z hz ↦ ⟨z, hz, by simpa using hr⟩

/-- Closed ball around any $z \in E$ is contained in `closedNormNeighborhood E r`. -/
theorem closedBall_norm_subset_closedNormNeighborhood {E : Set W} {z : W} (hz : z ∈ E) (r : ℝ) :
    {w : W | ‖w - z‖ ≤ r} ⊆ closedNormNeighborhood E r :=
  fun _ hw ↦ ⟨z, hz, hw⟩

/-- The open $r$-neighborhood is contained in the closed $r$-neighborhood. -/
theorem openNormNeighborhood_subset_closedNormNeighborhood (E : Set W) (r : ℝ) :
    openNormNeighborhood E r ⊆ closedNormNeighborhood E r :=
  fun _ ⟨z, hz, hlt⟩ ↦ ⟨z, hz, hlt.le⟩

/-- For $r < R$, the closed $r$-neighborhood of $E$ is contained in the open $R$-neighborhood of
$E$. -/
theorem closedNormNeighborhood_subset_openNormNeighborhood (E : Set W) {r R : ℝ} (hrR : r < R) :
    closedNormNeighborhood E r ⊆ openNormNeighborhood E R :=
  fun _ ⟨z, hz, hle⟩ ↦ ⟨z, hz, hle.trans_lt hrR⟩

/-- `openNormNeighborhood E r` is the union of open metric balls of radius $r$ centered at points
$z \in E$. -/
theorem openNormNeighborhood_eq_biUnion_ball (E : Set W) (r : ℝ) :
    openNormNeighborhood E r = ⋃ z ∈ E, Metric.ball z r := by
  ext w
  simp [openNormNeighborhood, Metric.mem_ball, dist_eq_norm]

/-- The open $r$-neighborhood of any set $E$ is open. -/
theorem isOpen_openNormNeighborhood (E : Set W) (r : ℝ) :
    IsOpen (openNormNeighborhood E r) := by
  rw [openNormNeighborhood_eq_biUnion_ball]
  exact isOpen_biUnion fun _ _ ↦ Metric.isOpen_ball

/-- In a measurable space with `OpensMeasurableSpace`, the open $r$-neighborhood of any set $E$ is
measurable. -/
theorem measurableSet_openNormNeighborhood [MeasurableSpace W] [OpensMeasurableSpace W]
    (E : Set W) (r : ℝ) :
    MeasurableSet (openNormNeighborhood E r) :=
  (isOpen_openNormNeighborhood E r).measurableSet

/-- **Disjointness of closed $r$-neighborhoods (`\label{lem:renyi-from-concentration}`)**:
if $\|z_1 - z_2\| > 2r$ for all $z_1 \in E_1$ and $z_2 \in E_2$, then
`closedNormNeighborhood E₁ r` and `closedNormNeighborhood E₂ r` are disjoint. -/
theorem disjoint_closedNormNeighborhood {E₁ E₂ : Set W} {r : ℝ}
    (hsep : ∀ z₁ ∈ E₁, ∀ z₂ ∈ E₂, 2 * r < ‖z₁ - z₂‖) :
    Disjoint (closedNormNeighborhood E₁ r) (closedNormNeighborhood E₂ r) := by
  rw [Set.disjoint_left]
  rintro w ⟨z₁, hz₁, hw₁⟩ ⟨z₂, hz₂, hw₂⟩
  have hlt := hsep z₁ hz₁ z₂ hz₂
  have htri : ‖z₁ - z₂‖ ≤ ‖w - z₁‖ + ‖w - z₂‖ := by
    calc
      ‖z₁ - z₂‖ = ‖(z₁ - w) + (w - z₂)‖ := by congr 1; abel
      _ ≤ ‖z₁ - w‖ + ‖w - z₂‖ := norm_add_le _ _
      _ = ‖w - z₁‖ + ‖w - z₂‖ := by rw [norm_sub_rev z₁ w]
  linarith

/-- Intersection form of `Papers.«arxiv-2610.10519».disjoint_closedNormNeighborhood`:
$B_r(E_1) \cap B_r(E_2) = \emptyset$. -/
theorem inter_closedNormNeighborhood_eq_empty {E₁ E₂ : Set W} {r : ℝ}
    (hsep : ∀ z₁ ∈ E₁, ∀ z₂ ∈ E₂, 2 * r < ‖z₁ - z₂‖) :
    closedNormNeighborhood E₁ r ∩ closedNormNeighborhood E₂ r = ∅ :=
  (disjoint_closedNormNeighborhood hsep).inter_eq

/-- **Disjointness of open $(\Delta / 2)$-neighborhoods**:
if $\|z_1 - z_2\| \ge \Delta$ for all $z_1 \in E_1$ and $z_2 \in E_2$, then
`openNormNeighborhood E₁ (Δ / 2)` and `openNormNeighborhood E₂ (Δ / 2)` are disjoint. -/
theorem disjoint_openNormNeighborhood {E₁ E₂ : Set W} {Δ : ℝ}
    (hsep : ∀ z₁ ∈ E₁, ∀ z₂ ∈ E₂, Δ ≤ ‖z₁ - z₂‖) :
    Disjoint (openNormNeighborhood E₁ (Δ / 2)) (openNormNeighborhood E₂ (Δ / 2)) := by
  rw [Set.disjoint_left]
  rintro w ⟨z₁, hz₁, hw₁⟩ ⟨z₂, hz₂, hw₂⟩
  have hle := hsep z₁ hz₁ z₂ hz₂
  have htri : ‖z₁ - z₂‖ ≤ ‖w - z₁‖ + ‖w - z₂‖ := by
    calc
      ‖z₁ - z₂‖ = ‖(z₁ - w) + (w - z₂)‖ := by congr 1; abel
      _ ≤ ‖z₁ - w‖ + ‖w - z₂‖ := norm_add_le _ _
      _ = ‖w - z₁‖ + ‖w - z₂‖ := by rw [norm_sub_rev z₁ w]
  linarith

variable [MeasurableSpace W] [OpensMeasurableSpace W]

/-- Under $(\|\cdot\|, \Gamma)$-utility on empty requests, for any probability measure $P$,
measurable event $E$, and radius $r \ge 0$, the pushforward
$Q = \mathrm{unlearn}(\emptyset) \circ P$ assigns mass at least $(1 - \Gamma(r)) P(E)$ to the
closed $r$-neighborhood $B_r(E)$ (`appendix_impossibility_proofs.tex` lines 62–77). -/
theorem HasNormEmptyRequestUtility.mul_measureReal_le_closedNormNeighborhood
    {Γ : ℝ → ℝ} {unlearn : Multiset X → Kernel W W} [IsMarkovKernel (unlearn 0)]
    (hΓ : HasNormEmptyRequestUtility Γ unlearn)
    (P : Measure W) [IsProbabilityMeasure P] {E : Set W} (hE : MeasurableSet E)
    {r : ℝ} (hr : 0 ≤ r) :
    (1 - Γ r) * P.real E ≤ ((unlearn 0) ∘ₘ P).real (closedNormNeighborhood E r) := by
  let Q : Measure W := (unlearn 0) ∘ₘ P
  have hΓ_mem : Γ r ∈ Set.Icc (0 : ℝ) 1 :=
    (hasEmptyRequestUtility_iff.1 (hasNormEmptyRequestUtility_iff.1 hΓ)).1 r hr
  have h1Γ_nn : 0 ≤ 1 - Γ r := sub_nonneg.2 hΓ_mem.2
  have h_enn : ENNReal.ofReal (1 - Γ r) * P E ≤ Q (closedNormNeighborhood E r) := by
    rw [measure_eq_iInf (μ := Q) (closedNormNeighborhood E r)]
    refine le_iInf fun T ↦ le_iInf fun hBT ↦ le_iInf fun hT ↦ ?_
    rw [Measure.bind_apply hT (unlearn 0).aemeasurable]
    have h_pt : ∀ z ∈ E, ENNReal.ofReal (1 - Γ r) ≤ unlearn 0 z T := by
      intro z hz
      have hsub : {w : W | ‖w - z‖ ≤ r} ⊆ T :=
        (closedBall_norm_subset_closedNormNeighborhood hz r).trans hBT
      have hreal : 1 - Γ r ≤ (unlearn 0 z).real T :=
        (hΓ.one_sub_le_measureReal_norm_sub_le z hr).trans (measureReal_mono hsub)
      exact (ENNReal.ofReal_le_ofReal hreal).trans_eq (ENNReal.ofReal_toReal (measure_ne_top _ _))
    calc
      ENNReal.ofReal (1 - Γ r) * P E
        = ∫⁻ _ in E, ENNReal.ofReal (1 - Γ r) ∂P := by rw [setLIntegral_const]
      _ ≤ ∫⁻ z in E, unlearn 0 z T ∂P := setLIntegral_mono' hE h_pt
      _ ≤ ∫⁻ z, unlearn 0 z T ∂P := setLIntegral_le_lintegral E _
  have h_real := ENNReal.toReal_mono (measure_ne_top Q _) h_enn
  rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal h1Γ_nn, ← Measure.real, ← Measure.real] at h_real

/-- **Concentration on closed $r$-neighborhoods (`\label{lem:renyi-from-concentration}`)**:
if `unlearn` has $(\|\cdot\|, \Gamma)$-utility on empty requests and $P(E) \ge 1 - \kappa$ with
$r \ge 0$ and $\kappa \ge 0$, then for $Q = \mathrm{unlearn}(\emptyset) \circ P$,
$Q(B_r(E)) \ge 1 - \kappa - \Gamma(r)$. -/
theorem HasNormEmptyRequestUtility.one_sub_le_measureReal_closedNormNeighborhood
    {Γ : ℝ → ℝ} {unlearn : Multiset X → Kernel W W} [IsMarkovKernel (unlearn 0)]
    (hΓ : HasNormEmptyRequestUtility Γ unlearn)
    (P : Measure W) [IsProbabilityMeasure P] {E : Set W} (hE : MeasurableSet E)
    {r κ : ℝ} (hr : 0 ≤ r) (hκ : 0 ≤ κ) (hPE : 1 - κ ≤ P.real E) :
    1 - κ - Γ r ≤ ((unlearn 0) ∘ₘ P).real (closedNormNeighborhood E r) := by
  have hΓ_mem : Γ r ∈ Set.Icc (0 : ℝ) 1 :=
    (hasEmptyRequestUtility_iff.1 (hasNormEmptyRequestUtility_iff.1 hΓ)).1 r hr
  have h1Γ_nn : 0 ≤ 1 - Γ r := sub_nonneg.2 hΓ_mem.2
  have hΓ_nn : 0 ≤ Γ r := hΓ_mem.1
  calc
    1 - κ - Γ r ≤ (1 - Γ r) * (1 - κ) := by nlinarith
    _ ≤ (1 - Γ r) * P.real E := mul_le_mul_of_nonneg_left hPE h1Γ_nn
    _ ≤ ((unlearn 0) ∘ₘ P).real (closedNormNeighborhood E r) :=
      hΓ.mul_measureReal_le_closedNormNeighborhood P hE hr

/-- Concentration on open $R$-neighborhoods for $R > r \ge 0$: if `unlearn` has
$(\|\cdot\|, \Gamma)$-utility on empty requests and $P(E) \ge 1 - \kappa$ with $\kappa \ge 0$, then
$Q(U_R(E)) \ge 1 - \kappa - \Gamma(r)$ for $Q = \mathrm{unlearn}(\emptyset) \circ P$. -/
theorem HasNormEmptyRequestUtility.one_sub_le_measureReal_openNormNeighborhood
    {Γ : ℝ → ℝ} {unlearn : Multiset X → Kernel W W} [IsMarkovKernel (unlearn 0)]
    (hΓ : HasNormEmptyRequestUtility Γ unlearn)
    (P : Measure W) [IsProbabilityMeasure P] {E : Set W} (hE : MeasurableSet E)
    {r R κ : ℝ} (hr : 0 ≤ r) (hrR : r < R) (hκ : 0 ≤ κ) (hPE : 1 - κ ≤ P.real E) :
    1 - κ - Γ r ≤ ((unlearn 0) ∘ₘ P).real (openNormNeighborhood E R) :=
  (hΓ.one_sub_le_measureReal_closedNormNeighborhood P hE hr hκ hPE).trans
    (measureReal_mono (closedNormNeighborhood_subset_openNormNeighborhood E hrR))

/-- **Lemma B.1 (`\label{lem:renyi-from-concentration}`)**:
suppose `unlearn` has $(\|\cdot\|, \Gamma)$-utility on empty requests, $P_1, P_2$ are probability
measures on $W$, and $E_1, E_2 \subseteq W$ are measurable sets such that $\|z_1 - z_2\| > 2r$ for
all $z_1 \in E_1, z_2 \in E_2$, with $P_1(E_1) \ge 1 - \kappa$ and $P_2(E_2) \ge 1 - \kappa$
($r \ge 0$, $\kappa \ge 0$). Then $B_1 = B_r(E_1)$ and $B_2 = B_r(E_2)$ satisfy
$B_1 \cap B_2 = \emptyset$, $Q_1(B_1) \ge 1 - \kappa - \Gamma(r)$, and
$Q_2(B_2) \ge 1 - \kappa - \Gamma(r)$ for $Q_i = \mathrm{unlearn}(\emptyset) \circ P_i$. -/
theorem HasNormEmptyRequestUtility.disjoint_and_one_sub_le_measureReal
    {Γ : ℝ → ℝ} {unlearn : Multiset X → Kernel W W} [IsMarkovKernel (unlearn 0)]
    (hΓ : HasNormEmptyRequestUtility Γ unlearn)
    (P₁ P₂ : Measure W) [IsProbabilityMeasure P₁] [IsProbabilityMeasure P₂]
    {E₁ E₂ : Set W} (hE₁ : MeasurableSet E₁) (hE₂ : MeasurableSet E₂)
    {r κ : ℝ} (hr : 0 ≤ r) (hκ : 0 ≤ κ)
    (hsep : ∀ z₁ ∈ E₁, ∀ z₂ ∈ E₂, 2 * r < ‖z₁ - z₂‖)
    (hP₁ : 1 - κ ≤ P₁.real E₁) (hP₂ : 1 - κ ≤ P₂.real E₂) :
    closedNormNeighborhood E₁ r ∩ closedNormNeighborhood E₂ r = ∅ ∧
      1 - κ - Γ r ≤ ((unlearn 0) ∘ₘ P₁).real (closedNormNeighborhood E₁ r) ∧
      1 - κ - Γ r ≤ ((unlearn 0) ∘ₘ P₂).real (closedNormNeighborhood E₂ r) :=
  ⟨inter_closedNormNeighborhood_eq_empty hsep,
   hΓ.one_sub_le_measureReal_closedNormNeighborhood P₁ hE₁ hr hκ hP₁,
   hΓ.one_sub_le_measureReal_closedNormNeighborhood P₂ hE₂ hr hκ hP₂⟩

end NormNeighborhoods

/-! ### 2. Definition 3 — Shared-deletion example (`\label{def:deletion-gap}`) -/

section SharedDeletionExample

variable {X W : Type*} [MeasurableSpace W] [SeminormedAddCommGroup W]

/-- **Definition 3 (Shared-deletion example, `\label{def:deletion-gap}`)**:
a tuple of $N$ datasets $S \colon \mathrm{Fin}\, N \to \mathrm{Multiset}\, X$ of size $n$ and a
common deletion request $U \le S_i$ of size at most $m$ form an
$(N, m, \Delta, \|\cdot\|; \delta_\alpha, \kappa)$-shared-deletion example (s.d.e.) at dataset
size $n$ for a learner `learn : Multiset X → Measure W` if:
* $N \ge 2$, $\alpha > 1$, $\Delta > 0$, $\delta_\alpha \ge 0$, and $\kappa \in [0, 1]$;
* $|S_i| = n$ and $U \le S_i$ for all $i \in [N]$, with $|U| \le m$;
* for all distinct $i, j \in [N]$,
  $d_\alpha(\mathrm{learn}(S_i), \mathrm{learn}(S_j)) \le \delta_\alpha$;
* there exist measurable sets $E_1, \dots, E_N \subseteq W$ such that $\|x - z\| \ge \Delta$ for
  all distinct $i, j$ and $x \in E_i, z \in E_j$, and
  $\mathbb{P}_{W \sim \mathrm{learn}(S_i \setminus U)}[W \in E_i] \ge 1 - \kappa$ for all
  $i \in [N]$. -/
def IsSharedDeletionExample (n N m : ℕ) (α Δ δα κ : ℝ)
    (learn : Multiset X → Measure W) (S : Fin N → Multiset X) (U : Multiset X) : Prop :=
  2 ≤ N ∧ 1 < α ∧ 0 < Δ ∧ 0 ≤ δα ∧ κ ∈ Set.Icc (0 : ℝ) 1 ∧
    ((∀ i : Fin N, (S i).card = n) ∧ (∀ i : Fin N, U ≤ S i) ∧ U.card ≤ m) ∧
    (∀ i j : Fin N, i ≠ j → symMaxRenyiDiv α (learn (S i)) (learn (S j)) ≤ ENNReal.ofReal δα) ∧
    ∃ E : Fin N → Set W,
      (∀ i : Fin N, MeasurableSet (E i)) ∧
      (∀ i j : Fin N, i ≠ j → ∀ x ∈ E i, ∀ z ∈ E j, Δ ≤ ‖x - z‖) ∧
      (∀ i : Fin N, 1 - κ ≤ (learn (retainedDataset (S i) U)).real (E i))

/-- Definitional unfolding of `Papers.«arxiv-2610.10519».IsSharedDeletionExample`. -/
theorem isSharedDeletionExample_def (n N m : ℕ) (α Δ δα κ : ℝ)
    (learn : Multiset X → Measure W) (S : Fin N → Multiset X) (U : Multiset X) :
    IsSharedDeletionExample n N m α Δ δα κ learn S U =
      (2 ≤ N ∧ 1 < α ∧ 0 < Δ ∧ 0 ≤ δα ∧ κ ∈ Set.Icc (0 : ℝ) 1 ∧
        ((∀ i : Fin N, (S i).card = n) ∧ (∀ i : Fin N, U ≤ S i) ∧ U.card ≤ m) ∧
        (∀ i j : Fin N, i ≠ j → symMaxRenyiDiv α (learn (S i)) (learn (S j)) ≤ ENNReal.ofReal δα) ∧
        ∃ E : Fin N → Set W,
          (∀ i : Fin N, MeasurableSet (E i)) ∧
          (∀ i j : Fin N, i ≠ j → ∀ x ∈ E i, ∀ z ∈ E j, Δ ≤ ‖x - z‖) ∧
          (∀ i : Fin N, 1 - κ ≤ (learn (retainedDataset (S i) U)).real (E i))) := by
  rfl

/-- Logical equivalence unfolding `Papers.«arxiv-2610.10519».IsSharedDeletionExample`. -/
@[simp, grind =]
theorem isSharedDeletionExample_iff {n N m : ℕ} {α Δ δα κ : ℝ}
    {learn : Multiset X → Measure W} {S : Fin N → Multiset X} {U : Multiset X} :
    IsSharedDeletionExample n N m α Δ δα κ learn S U ↔
      2 ≤ N ∧ 1 < α ∧ 0 < Δ ∧ 0 ≤ δα ∧ κ ∈ Set.Icc (0 : ℝ) 1 ∧
        ((∀ i : Fin N, (S i).card = n) ∧ (∀ i : Fin N, U ≤ S i) ∧ U.card ≤ m) ∧
        (∀ i j : Fin N, i ≠ j → symMaxRenyiDiv α (learn (S i)) (learn (S j)) ≤ ENNReal.ofReal δα) ∧
        ∃ E : Fin N → Set W,
          (∀ i : Fin N, MeasurableSet (E i)) ∧
          (∀ i j : Fin N, i ≠ j → ∀ x ∈ E i, ∀ z ∈ E j, Δ ≤ ‖x - z‖) ∧
          (∀ i : Fin N, 1 - κ ≤ (learn (retainedDataset (S i) U)).real (E i)) :=
  Iff.rfl

/-- A learner `learn` admits an $(N, m, \Delta, \|\cdot\|; \delta_\alpha, \kappa)$-shared-deletion
example at dataset size $n$ if there exist datasets
$S \colon \mathrm{Fin}\, N \to \mathrm{Multiset}\, X$ and a deletion request $U$ satisfying
`Papers.«arxiv-2610.10519».IsSharedDeletionExample`. -/
def AdmitsSharedDeletionExample (n N m : ℕ) (α Δ δα κ : ℝ)
    (learn : Multiset X → Measure W) : Prop :=
  ∃ (S : Fin N → Multiset X) (U : Multiset X),
    IsSharedDeletionExample n N m α Δ δα κ learn S U

/-- Definitional unfolding of `Papers.«arxiv-2610.10519».AdmitsSharedDeletionExample`. -/
theorem admitsSharedDeletionExample_def (n N m : ℕ) (α Δ δα κ : ℝ)
    (learn : Multiset X → Measure W) :
    AdmitsSharedDeletionExample n N m α Δ δα κ learn =
      ∃ (S : Fin N → Multiset X) (U : Multiset X),
        IsSharedDeletionExample n N m α Δ δα κ learn S U := by
  rfl

/-- Logical equivalence unfolding `Papers.«arxiv-2610.10519».AdmitsSharedDeletionExample`. -/
@[simp, grind =]
theorem admitsSharedDeletionExample_iff {n N m : ℕ} {α Δ δα κ : ℝ}
    {learn : Multiset X → Measure W} :
    AdmitsSharedDeletionExample n N m α Δ δα κ learn ↔
      ∃ (S : Fin N → Multiset X) (U : Multiset X),
        IsSharedDeletionExample n N m α Δ δα κ learn S U :=
  Iff.rfl

/-- Any witness of `IsSharedDeletionExample` yields `AdmitsSharedDeletionExample`. -/
theorem IsSharedDeletionExample.admitsSharedDeletionExample
    {n N m : ℕ} {α Δ δα κ : ℝ} {learn : Multiset X → Measure W}
    {S : Fin N → Multiset X} {U : Multiset X}
    (h : IsSharedDeletionExample n N m α Δ δα κ learn S U) :
    AdmitsSharedDeletionExample n N m α Δ δα κ learn :=
  ⟨S, U, h⟩

/-- Deterministic-learner constructor for `Papers.«arxiv-2610.10519».IsSharedDeletionExample` with
exact
collision ($\delta_\alpha = 0$) and zero concentration slack ($\kappa = 0$): if a deterministic
learner $f \colon \mathrm{Multiset}\, X \to W$ maps $S_1, \dots, S_N$ to the same pretrained model
$f(S_i) = f(S_j)$ while its retrained outputs $f(S_i \setminus U)$ are pairwise separated by at
least $\Delta > 0$, then $(S_1, \dots, S_N, U)$ is an
$(N, m, \Delta, \|\cdot\|; 0, 0)$-shared-deletion example for `deterministicLearner f`. -/
theorem isSharedDeletionExample_deterministicLearner [MeasurableSingletonClass W]
    {n N m : ℕ} {α Δ : ℝ} (hN : 2 ≤ N) (hα : 1 < α) (hΔ : 0 < Δ)
    (f : Multiset X → W) {S : Fin N → Multiset X} {U : Multiset X}
    (hcard : ∀ i : Fin N, (S i).card = n)
    (hUS : ∀ i : Fin N, U ≤ S i) (hUm : U.card ≤ m)
    (hcoll : ∀ i j : Fin N, f (S i) = f (S j))
    (hsep : ∀ i j : Fin N, i ≠ j →
      Δ ≤ ‖f (retainedDataset (S i) U) - f (retainedDataset (S j) U)‖) :
    IsSharedDeletionExample n N m α Δ 0 0 (deterministicLearner f) S U := by
  refine ⟨hN, hα, hΔ, le_rfl, ⟨le_rfl, zero_le_one⟩, ⟨hcard, hUS, hUm⟩, ?_, ?_⟩
  · intro i j _
    rw [deterministicLearner_apply, deterministicLearner_apply, hcoll i j,
      symMaxRenyiDiv_self, ENNReal.ofReal_zero]
  · refine ⟨fun i ↦ {f (retainedDataset (S i) U)},
      fun _ ↦ measurableSet_singleton _, ?_, ?_⟩
    · intro i j hij x hx z hz
      rw [Set.mem_singleton_iff] at hx hz
      subst hx hz
      exact hsep i j hij
    · intro i
      rw [deterministicLearner_apply, Measure.real,
        Measure.dirac_apply_of_mem (Set.mem_singleton _)]
      simp

end SharedDeletionExample

/-! ### 3. Theorem 3.1 — Impossibility of forget-only unlearning -/

section ConcentrationImpossibility

/-- The admissible radius set
$R \coloneqq \{r \in (0, \Delta/2) \mid 0 < \kappa + \Gamma(r) < 1\}$ from Theorem 3.1
(`section_impossibility.tex` line 93). -/
def sdeRadiusSet (Δ κ : ℝ) (Γ : ℝ → ℝ) : Set ℝ :=
  {r : ℝ | r ∈ Set.Ioo 0 (Δ / 2) ∧ 0 < κ + Γ r ∧ κ + Γ r < 1}

/-- Definitional unfolding of `Papers.«arxiv-2610.10519».sdeRadiusSet`. -/
theorem sdeRadiusSet_def (Δ κ : ℝ) (Γ : ℝ → ℝ) :
    sdeRadiusSet Δ κ Γ = {r : ℝ | r ∈ Set.Ioo 0 (Δ / 2) ∧ 0 < κ + Γ r ∧ κ + Γ r < 1} := by
  rfl

/-- Membership in `Papers.«arxiv-2610.10519».sdeRadiusSet`. -/
@[simp, grind =]
theorem mem_sdeRadiusSet {Δ κ : ℝ} {Γ : ℝ → ℝ} {r : ℝ} :
    r ∈ sdeRadiusSet Δ κ Γ ↔ (0 < r ∧ r < Δ / 2) ∧ 0 < κ + Γ r ∧ κ + Γ r < 1 :=
  Iff.rfl

/-- The exact-collision ($\delta_\alpha = 0$) lower-bound objective of Theorem 3.1 at radius $r$:
$$\max\left\{\log N + \frac{1}{\gamma} \log(1 - u(r)),\;
\frac{1}{\gamma} \log \frac{N - 1}{N} - \log u(r)\right\}$$
where $\gamma = \frac{\alpha - 1}{\alpha}$ and $u(r) = \kappa + \Gamma(r)$
(`section_impossibility.tex` lines 75–82). -/
noncomputable def exactCollisionLowerBoundTerm (N : ℕ) (α κ : ℝ) (Γ : ℝ → ℝ) (r : ℝ) : ℝ :=
  let γ := (α - 1) / α
  let u := κ + Γ r
  max (Real.log N + (1 / γ) * Real.log (1 - u))
    ((1 / γ) * Real.log (((N : ℝ) - 1) / N) - Real.log u)

/-- Definitional unfolding of `Papers.«arxiv-2610.10519».exactCollisionLowerBoundTerm`. -/
theorem exactCollisionLowerBoundTerm_def (N : ℕ) (α κ : ℝ) (Γ : ℝ → ℝ) (r : ℝ) :
    exactCollisionLowerBoundTerm N α κ Γ r =
      max (Real.log N + (1 / ((α - 1) / α)) * Real.log (1 - (κ + Γ r)))
        ((1 / ((α - 1) / α)) * Real.log (((N : ℝ) - 1) / N) - Real.log (κ + Γ r)) := by
  rfl

/-- The approximate-collision ($\delta_\alpha \ge 0$) lower-bound objective of Theorem 3.1 at
radius $r$:
$$\max\left\{\gamma (\log N - \delta_\alpha) + \frac{1}{\gamma} \log(1 - u(r)),\;
\frac{1}{\gamma^2} \log \frac{N - 1}{N} - \frac{1}{\gamma} \delta_\alpha - \log u(r)\right\}$$
where $\gamma = \frac{\alpha - 1}{\alpha}$ and $u(r) = \kappa + \Gamma(r)$
(`section_impossibility.tex` lines 83–93). -/
noncomputable def approxCollisionLowerBoundTerm (N : ℕ) (α δα κ : ℝ) (Γ : ℝ → ℝ) (r : ℝ) : ℝ :=
  let γ := (α - 1) / α
  let u := κ + Γ r
  max (γ * (Real.log N - δα) + (1 / γ) * Real.log (1 - u))
    ((1 / γ ^ 2) * Real.log (((N : ℝ) - 1) / N) - (1 / γ) * δα - Real.log u)

/-- Definitional unfolding of `Papers.«arxiv-2610.10519».approxCollisionLowerBoundTerm`. -/
theorem approxCollisionLowerBoundTerm_def (N : ℕ) (α δα κ : ℝ) (Γ : ℝ → ℝ) (r : ℝ) :
    approxCollisionLowerBoundTerm N α δα κ Γ r =
      max (((α - 1) / α) * (Real.log N - δα) +
          (1 / ((α - 1) / α)) * Real.log (1 - (κ + Γ r)))
        ((1 / ((α - 1) / α) ^ 2) * Real.log (((N : ℝ) - 1) / N) -
          (1 / ((α - 1) / α)) * δα - Real.log (κ + Γ r)) := by
  rfl

variable {X W : Type*} [MeasurableSpace W]

private lemma sum_measureReal_le_one_of_pairwise_disjoint {N : ℕ}
    (μ : Measure W) [IsProbabilityMeasure μ]
    {U : Fin N → Set W} (hmeas : ∀ i : Fin N, MeasurableSet (U i))
    (hdisj : ∀ i j : Fin N, i ≠ j → Disjoint (U i) (U j)) :
    ∑ i : Fin N, μ.real (U i) ≤ 1 := by
  have hpd : (↑(Finset.univ : Finset (Fin N)) : Set (Fin N)).PairwiseDisjoint U :=
    fun i _ j _ hij ↦ hdisj i j hij
  rw [← measureReal_biUnion_finset hpd (fun i _ ↦ hmeas i)]
  exact measureReal_le_one

private lemma le_of_rpow_le_rpow_pos {x y p : ℝ} (hy : 0 ≤ y) (hp : 0 < p)
    (hle : x ^ p ≤ y ^ p) : x ≤ y := by
  by_contra hlt
  push Not at hlt
  exact hle.not_gt (Real.rpow_lt_rpow hy hlt hp)

variable [SeminormedAddCommGroup W] [OpensMeasurableSpace W]

/-- **Theorem 3.1 (Exact collision, pointwise witness form,
`\label{thm:concentration-impossibility}`)**:
same lower bound as `exactCollisionLowerBoundTerm_le_of_isSharedDeletionExample`, requiring
$(\alpha, \varepsilon)$-Rényi unlearning only on the $N$ witness pairs $(S_i, U)$. -/
theorem exactCollisionLowerBoundTerm_le_of_isSharedDeletionExample_pointwise
    {n N m : ℕ} {α ε Δ κ : ℝ} (hε : 0 ≤ ε)
    {learn : Multiset X → Measure W} {unlearn : Multiset X → Kernel W W}
    [∀ D, IsProbabilityMeasure (learn D)] [∀ D, IsMarkovKernel (unlearn D)]
    {Γ : ℝ → ℝ}
    (hΓ : HasNormEmptyRequestUtility Γ unlearn)
    {S : Fin N → Multiset X} {U : Multiset X}
    (hsde : IsSharedDeletionExample n N m α Δ 0 κ learn S U)
    (hunlearn_witness : ∀ i : Fin N,
      symMaxRenyiDiv α ((unlearn U) ∘ₘ (learn (S i)))
        ((unlearn 0) ∘ₘ (learn (retainedDataset (S i) U))) ≤ ENNReal.ofReal ε)
    {r : ℝ} (hr : r ∈ sdeRadiusSet Δ κ Γ) :
    exactCollisionLowerBoundTerm N α κ Γ r ≤ ε := by
  rcases hsde with ⟨hN, hα, _, _, hκ, ⟨hcard, hUS, hUm⟩, hcoll, ⟨E, hE_meas, hE_sep, hE_prob⟩⟩
  rcases hr with ⟨⟨hr0, hrΔ⟩, hu_pos, hu_lt1⟩
  have hα0 : 0 < α := zero_lt_one.trans hα
  have hα1 : 0 < α - 1 := sub_pos.2 hα
  set γ : ℝ := (α - 1) / α
  have hγ_pos : 0 < γ := div_pos hα1 hα0
  have hγ_ne : γ ≠ 0 := hγ_pos.ne'
  set u : ℝ := κ + Γ r
  have h1u_pos : 0 < 1 - u := sub_pos.2 hu_lt1
  have hN_pos : 0 < (N : ℝ) := by positivity
  have hN1_pos : 0 < ((N : ℝ) - 1) / N := by
    have : (1 : ℝ) < N := by exact_mod_cast (Nat.lt_of_lt_of_le Nat.one_lt_two hN)
    exact div_pos (sub_pos.2 this) hN_pos
  let i₀ : Fin N := ⟨0, by omega⟩
  let M : Fin N → Measure W := fun i ↦ learn (S i)
  let P : Fin N → Measure W := fun i ↦ learn (retainedDataset (S i) U)
  let Q : Fin N → Measure W := fun i ↦ (unlearn 0) ∘ₘ (P i)
  let T : Fin N → Measure W := fun i ↦ (unlearn U) ∘ₘ (M i)
  let Uset : Fin N → Set W := fun i ↦ openNormNeighborhood (E i) (Δ / 2)
  have hU_meas : ∀ i : Fin N, MeasurableSet (Uset i) :=
    fun i ↦ measurableSet_openNormNeighborhood (E i) (Δ / 2)
  have hU_disj : ∀ i j : Fin N, i ≠ j → Disjoint (Uset i) (Uset j) :=
    fun i j hij ↦ disjoint_openNormNeighborhood (hE_sep i j hij)
  have hsum_le : ∑ i : Fin N, (T i₀).real (Uset i) ≤ 1 :=
    sum_measureReal_le_one_of_pairwise_disjoint (T i₀) hU_meas hU_disj
  have hQ_lb : ∀ i : Fin N, 1 - u ≤ (Q i).real (Uset i) := by
    intro i
    have h := hΓ.one_sub_le_measureReal_openNormNeighborhood (P i) (hE_meas i) hr0.le hrΔ
      hκ.1 (hE_prob i)
    linarith
  have hQ_compl_ub : ∀ i : Fin N, (Q i).real (Uset i)ᶜ ≤ u := by
    intro i
    rw [measureReal_compl (hU_meas i), probReal_univ]
    linarith [hQ_lb i]
  have hT_eq : ∀ i : Fin N, T i = T i₀ := by
    intro i
    by_cases hi : i = i₀
    · rw [hi]
    · have hM_div := hcoll i i₀ hi
      rw [ENNReal.ofReal_zero, nonpos_iff_eq_zero, symMaxRenyiDiv_eq_zero_iff hα0] at hM_div
      dsimp only [T, M]
      rw [hM_div]
  have hdiv_T0_Qi : ∀ i : Fin N, symMaxRenyiDiv α (T i₀) (Q i) ≤ ENNReal.ofReal ε := by
    intro i
    rw [← hT_eq i]
    exact hunlearn_witness i
  rw [exactCollisionLowerBoundTerm_def, max_le_iff]
  constructor
  · -- First exact-collision bound: log N + (1 / γ) * log (1 - u) ≤ ε
    change Real.log N + (1 / γ) * Real.log (1 - u) ≤ ε
    set c : ℝ := Real.exp (-ε + (1 / γ) * Real.log (1 - u))
    have hc_le : ∀ i : Fin N, c ≤ (T i₀).real (Uset i) := by
      intro i
      have htr := (measureReal_le_exp_mul_rpow_of_symMaxRenyiDiv_le hα hε
        (hdiv_T0_Qi i) (hU_meas i)).2
      have h1u_le : 1 - u ≤ Real.exp (γ * ε) * ((T i₀).real (Uset i)) ^ γ :=
        (hQ_lb i).trans htr
      have hc_id : Real.exp (γ * ε) * c ^ γ = 1 - u := by
        dsimp only [c]
        rw [← Real.exp_mul, ← Real.exp_add]
        have hexp_eq : γ * ε + (-ε + 1 / γ * Real.log (1 - u)) * γ = Real.log (1 - u) := by
          field_simp [hγ_ne]
          ring
        rw [hexp_eq, Real.exp_log h1u_pos]
      rw [← hc_id] at h1u_le
      have hrpow_le : c ^ γ ≤ ((T i₀).real (Uset i)) ^ γ :=
        le_of_mul_le_mul_left h1u_le (Real.exp_pos _)
      exact le_of_rpow_le_rpow_pos measureReal_nonneg hγ_pos hrpow_le
    have hN_c : (N : ℝ) * c ≤ 1 := by
      calc
        (N : ℝ) * c = ∑ _ : Fin N, c := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        _ ≤ ∑ i : Fin N, (T i₀).real (Uset i) := Finset.sum_le_sum fun i _ ↦ hc_le i
        _ ≤ 1 := hsum_le
    have hexp_le : Real.exp (Real.log N + (-ε + (1 / γ) * Real.log (1 - u))) ≤ Real.exp 0 := by
      rw [Real.exp_add, Real.exp_log hN_pos, Real.exp_zero]
      exact hN_c
    have hlog_le := Real.exp_le_exp.1 hexp_le
    linarith
  · -- Second exact-collision bound: (1 / γ) * log ((N - 1) / N) - log u ≤ ε
    change (1 / γ) * Real.log (((N : ℝ) - 1) / N) - Real.log u ≤ ε
    have hT_lb : ∀ i : Fin N, 1 - Real.exp (γ * ε) * u ^ γ ≤ (T i₀).real (Uset i) := by
      intro i
      have htr := (measureReal_le_exp_mul_rpow_of_symMaxRenyiDiv_le hα hε
        (hdiv_T0_Qi i) (hU_meas i).compl).1
      have hrpow_ub : ((Q i).real (Uset i)ᶜ) ^ γ ≤ u ^ γ :=
        Real.rpow_le_rpow measureReal_nonneg (hQ_compl_ub i) hγ_pos.le
      have hcompl_ub : (T i₀).real (Uset i)ᶜ ≤ Real.exp (γ * ε) * u ^ γ :=
        htr.trans (mul_le_mul_of_nonneg_left hrpow_ub (Real.exp_nonneg _))
      rw [measureReal_compl (hU_meas i), probReal_univ] at hcompl_ub
      linarith
    have hN_lb : (N : ℝ) * (1 - Real.exp (γ * ε) * u ^ γ) ≤ 1 := by
      calc
        (N : ℝ) * (1 - Real.exp (γ * ε) * u ^ γ) =
            ∑ _ : Fin N, (1 - Real.exp (γ * ε) * u ^ γ) := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        _ ≤ ∑ i : Fin N, (T i₀).real (Uset i) := Finset.sum_le_sum fun i _ ↦ hT_lb i
        _ ≤ 1 := hsum_le
    have hdiv_le : ((N : ℝ) - 1) / N ≤ Real.exp (γ * ε) * u ^ γ := by
      rw [div_le_iff₀ hN_pos]
      linarith
    have hexp_le :
        Real.exp (Real.log (((N : ℝ) - 1) / N)) ≤ Real.exp (γ * ε + Real.log u * γ) := by
      rw [Real.exp_log hN1_pos, Real.exp_add, ← Real.rpow_def_of_pos hu_pos]
      exact hdiv_le
    have hlog_le := Real.exp_le_exp.1 hexp_le
    have hdiv_γ := (div_le_div_iff_of_pos_right hγ_pos).2 hlog_le
    have h_lhs :
        Real.log (((N : ℝ) - 1) / N) / γ = (1 / γ) * Real.log (((N : ℝ) - 1) / N) := by
      ring
    have h_rhs : (γ * ε + Real.log u * γ) / γ = ε + Real.log u := by
      field_simp [hγ_ne]
    linarith

/-- **Theorem 3.1 (Exact collision, pointwise form, `\label{thm:concentration-impossibility}`)**:
if `(learn, unlearn)` satisfies $(\alpha, \varepsilon)$-Rényi unlearning at dataset size $n$ for
deletion requests of size at most $m$, `unlearn` has $(\|\cdot\|, \Gamma)$-utility on empty
requests, and $(S_1, \dots, S_N, U)$ is an $(N, m, \Delta, \|\cdot\|; 0, \kappa)$-shared-deletion
example at size $n$, then for every admissible radius $r \in R$,
`exactCollisionLowerBoundTerm N α κ Γ r ≤ ε`. -/
theorem exactCollisionLowerBoundTerm_le_of_isSharedDeletionExample
    {n N m : ℕ} {α ε Δ κ : ℝ} (hε : 0 ≤ ε)
    {learn : Multiset X → Measure W} {unlearn : Multiset X → Kernel W W}
    [∀ D, IsProbabilityMeasure (learn D)] [∀ D, IsMarkovKernel (unlearn D)]
    {Γ : ℝ → ℝ}
    (hunlearn : IsRenyiUnlearningAtSize n m α ε learn unlearn)
    (hΓ : HasNormEmptyRequestUtility Γ unlearn)
    {S : Fin N → Multiset X} {U : Multiset X}
    (hsde : IsSharedDeletionExample n N m α Δ 0 κ learn S U)
    {r : ℝ} (hr : r ∈ sdeRadiusSet Δ κ Γ) :
    exactCollisionLowerBoundTerm N α κ Γ r ≤ ε := by
  have hcard := hsde.2.2.2.2.2.1.1
  have hUS := hsde.2.2.2.2.2.1.2.1
  have hUm := hsde.2.2.2.2.2.1.2.2
  exact exactCollisionLowerBoundTerm_le_of_isSharedDeletionExample_pointwise hε hΓ hsde
    (fun i ↦ isRenyiUnlearningAtSize_iff.1 hunlearn (S i) (hcard i) U (hUS i) hUm) hr

/-- **Theorem 3.1 (Exact collision, supremum form, `\label{thm:concentration-impossibility}`)**:
under $(\alpha, \varepsilon)$-Rényi unlearning ($\varepsilon \ge 0$), $(\|\cdot\|, \Gamma)$-utility
on empty requests, and an $(N, m, \Delta, \|\cdot\|; 0, \kappa)$-shared-deletion example at dataset
size $n$,
$$\sup_{r \in R} \max\left\{\log N + \frac{1}{\gamma} \log(1 - u(r)),\;
\frac{1}{\gamma} \log \frac{N - 1}{N} - \log u(r)\right\} \le \varepsilon.$$ -/
theorem sSup_exactCollisionLowerBoundTerm_le_of_isSharedDeletionExample
    {n N m : ℕ} {α ε Δ κ : ℝ} (hε : 0 ≤ ε)
    {learn : Multiset X → Measure W} {unlearn : Multiset X → Kernel W W}
    [∀ D, IsProbabilityMeasure (learn D)] [∀ D, IsMarkovKernel (unlearn D)]
    {Γ : ℝ → ℝ}
    (hunlearn : IsRenyiUnlearningAtSize n m α ε learn unlearn)
    (hΓ : HasNormEmptyRequestUtility Γ unlearn)
    {S : Fin N → Multiset X} {U : Multiset X}
    (hsde : IsSharedDeletionExample n N m α Δ 0 κ learn S U) :
    sSup (exactCollisionLowerBoundTerm N α κ Γ '' sdeRadiusSet Δ κ Γ) ≤ ε := by
  refine Real.sSup_le ?_ hε
  rintro _ ⟨r, hr, rfl⟩
  exact exactCollisionLowerBoundTerm_le_of_isSharedDeletionExample hε hunlearn hΓ hsde hr

/-- Existential (`AdmitsSharedDeletionExample`) form of Theorem 3.1 in the exact-collision case
($\delta_\alpha = 0$). -/
theorem sSup_exactCollisionLowerBoundTerm_le_of_admitsSharedDeletionExample
    {n N m : ℕ} {α ε Δ κ : ℝ} (hε : 0 ≤ ε)
    {learn : Multiset X → Measure W} {unlearn : Multiset X → Kernel W W}
    [∀ D, IsProbabilityMeasure (learn D)] [∀ D, IsMarkovKernel (unlearn D)]
    {Γ : ℝ → ℝ}
    (hunlearn : IsRenyiUnlearningAtSize n m α ε learn unlearn)
    (hΓ : HasNormEmptyRequestUtility Γ unlearn)
    (hadm : AdmitsSharedDeletionExample n N m α Δ 0 κ learn) :
    sSup (exactCollisionLowerBoundTerm N α κ Γ '' sdeRadiusSet Δ κ Γ) ≤ ε := by
  rcases hadm with ⟨S, U, hsde⟩
  exact sSup_exactCollisionLowerBoundTerm_le_of_isSharedDeletionExample hε hunlearn hΓ hsde

/-- **Theorem 3.1 (Approximate collision, pointwise form,
`\label{thm:concentration-impossibility}`)**:
if `(learn, unlearn)` satisfies $(\alpha, \varepsilon)$-Rényi unlearning at dataset size $n$ for
deletion requests of size at most $m$, `unlearn` has $(\|\cdot\|, \Gamma)$-utility on empty
requests, and $(S_1, \dots, S_N, U)$ is an
$(N, m, \Delta, \|\cdot\|; \delta_\alpha, \kappa)$-shared-deletion example at size $n$, then for
every admissible radius $r \in R$,
`approxCollisionLowerBoundTerm N α δα κ Γ r ≤ ε`. -/
theorem approxCollisionLowerBoundTerm_le_of_isSharedDeletionExample
    {n N m : ℕ} {α ε Δ δα κ : ℝ} (hε : 0 ≤ ε)
    {learn : Multiset X → Measure W} {unlearn : Multiset X → Kernel W W}
    [∀ D, IsProbabilityMeasure (learn D)] [∀ D, IsMarkovKernel (unlearn D)]
    {Γ : ℝ → ℝ}
    (hunlearn : IsRenyiUnlearningAtSize n m α ε learn unlearn)
    (hΓ : HasNormEmptyRequestUtility Γ unlearn)
    {S : Fin N → Multiset X} {U : Multiset X}
    (hsde : IsSharedDeletionExample n N m α Δ δα κ learn S U)
    {r : ℝ} (hr : r ∈ sdeRadiusSet Δ κ Γ) :
    approxCollisionLowerBoundTerm N α δα κ Γ r ≤ ε := by
  rcases hsde with ⟨hN, hα, _, hδα, hκ, ⟨hcard, hUS, hUm⟩, hcoll, ⟨E, hE_meas, hE_sep, hE_prob⟩⟩
  rcases hr with ⟨⟨hr0, hrΔ⟩, hu_pos, hu_lt1⟩
  have hα0 : 0 < α := zero_lt_one.trans hα
  have hα1 : 0 < α - 1 := sub_pos.2 hα
  set γ : ℝ := (α - 1) / α
  have hγ_pos : 0 < γ := div_pos hα1 hα0
  have hγ_ne : γ ≠ 0 := hγ_pos.ne'
  have hγ2_pos : 0 < γ ^ 2 := sq_pos_of_pos hγ_pos
  set u : ℝ := κ + Γ r
  have h1u_pos : 0 < 1 - u := sub_pos.2 hu_lt1
  have hN_pos : 0 < (N : ℝ) := by positivity
  have hN1_pos : 0 < ((N : ℝ) - 1) / N := by
    have : (1 : ℝ) < N := by exact_mod_cast (Nat.lt_of_lt_of_le Nat.one_lt_two hN)
    exact div_pos (sub_pos.2 this) hN_pos
  let i₀ : Fin N := ⟨0, by omega⟩
  let M : Fin N → Measure W := fun i ↦ learn (S i)
  let P : Fin N → Measure W := fun i ↦ learn (retainedDataset (S i) U)
  let Q : Fin N → Measure W := fun i ↦ (unlearn 0) ∘ₘ (P i)
  let T : Fin N → Measure W := fun i ↦ (unlearn U) ∘ₘ (M i)
  let Uset : Fin N → Set W := fun i ↦ openNormNeighborhood (E i) (Δ / 2)
  have hU_meas : ∀ i : Fin N, MeasurableSet (Uset i) :=
    fun i ↦ measurableSet_openNormNeighborhood (E i) (Δ / 2)
  have hU_disj : ∀ i j : Fin N, i ≠ j → Disjoint (Uset i) (Uset j) :=
    fun i j hij ↦ disjoint_openNormNeighborhood (hE_sep i j hij)
  have hsum_le : ∑ i : Fin N, (T i₀).real (Uset i) ≤ 1 :=
    sum_measureReal_le_one_of_pairwise_disjoint (T i₀) hU_meas hU_disj
  have hQ_lb : ∀ i : Fin N, 1 - u ≤ (Q i).real (Uset i) := by
    intro i
    have h := hΓ.one_sub_le_measureReal_openNormNeighborhood (P i) (hE_meas i) hr0.le hrΔ
      hκ.1 (hE_prob i)
    linarith
  have hQ_compl_ub : ∀ i : Fin N, (Q i).real (Uset i)ᶜ ≤ u := by
    intro i
    rw [measureReal_compl (hU_meas i), probReal_univ]
    linarith [hQ_lb i]
  have hdiv_Ti_Qi : ∀ i : Fin N, symMaxRenyiDiv α (T i) (Q i) ≤ ENNReal.ofReal ε :=
    fun i ↦ isRenyiUnlearningAtSize_iff.1 hunlearn (S i) (hcard i) U (hUS i) hUm
  have hdiv_T0_Ti : ∀ i : Fin N, symMaxRenyiDiv α (T i₀) (T i) ≤ ENNReal.ofReal δα := by
    intro i
    by_cases hi : i₀ = i
    · subst hi
      rw [symMaxRenyiDiv_self]
      exact zero_le
    · exact (symMaxRenyiDiv_comp_right_le α (M i₀) (M i) (unlearn U)).trans (hcoll i₀ i hi)
  rw [approxCollisionLowerBoundTerm_def, max_le_iff]
  constructor
  · -- First approximate-collision bound: γ * (log N - δα) + (1 / γ) * log (1 - u) ≤ ε
    change γ * (Real.log N - δα) + (1 / γ) * Real.log (1 - u) ≤ ε
    set c : ℝ := Real.exp (-(ε / γ) - δα + (1 / γ ^ 2) * Real.log (1 - u))
    have hc_le : ∀ i : Fin N, c ≤ (T i₀).real (Uset i) := by
      intro i
      have htr1 := (measureReal_le_exp_mul_rpow_of_symMaxRenyiDiv_le hα hε
        (hdiv_Ti_Qi i) (hU_meas i)).2
      have htr2 := (measureReal_le_exp_mul_rpow_of_symMaxRenyiDiv_le hα hδα
        (hdiv_T0_Ti i) (hU_meas i)).2
      have htr2_rpow :
          ((T i).real (Uset i)) ^ γ ≤
            (Real.exp (γ * δα) * ((T i₀).real (Uset i)) ^ γ) ^ γ :=
        Real.rpow_le_rpow measureReal_nonneg htr2 hγ_pos.le
      rw [Real.mul_rpow (Real.exp_nonneg _) (Real.rpow_nonneg measureReal_nonneg _),
        ← Real.exp_mul, ← Real.rpow_mul measureReal_nonneg, ← sq] at htr2_rpow
      have h1u_le :
          1 - u ≤ Real.exp (γ * ε + γ ^ 2 * δα) * ((T i₀).real (Uset i)) ^ (γ ^ 2) := by
        calc
          1 - u ≤ (Q i).real (Uset i) := hQ_lb i
          _ ≤ Real.exp (γ * ε) * ((T i).real (Uset i)) ^ γ := htr1
          _ ≤ Real.exp (γ * ε) *
                (Real.exp (γ * δα * γ) * ((T i₀).real (Uset i)) ^ (γ ^ 2)) :=
            mul_le_mul_of_nonneg_left htr2_rpow (Real.exp_nonneg _)
          _ = Real.exp (γ * ε + γ ^ 2 * δα) * ((T i₀).real (Uset i)) ^ (γ ^ 2) := by
            rw [← mul_assoc, ← Real.exp_add]
            ring_nf
      have hc_id : Real.exp (γ * ε + γ ^ 2 * δα) * c ^ (γ ^ 2) = 1 - u := by
        dsimp only [c]
        rw [← Real.exp_mul, ← Real.exp_add]
        have hexp_eq :
            (γ * ε + γ ^ 2 * δα) +
              (-(ε / γ) - δα + 1 / γ ^ 2 * Real.log (1 - u)) * γ ^ 2 =
            Real.log (1 - u) := by
          field_simp [hγ_ne]
          ring
        rw [hexp_eq, Real.exp_log h1u_pos]
      rw [← hc_id] at h1u_le
      have hrpow_le : c ^ (γ ^ 2) ≤ ((T i₀).real (Uset i)) ^ (γ ^ 2) :=
        le_of_mul_le_mul_left h1u_le (Real.exp_pos _)
      exact le_of_rpow_le_rpow_pos measureReal_nonneg hγ2_pos hrpow_le
    have hN_c : (N : ℝ) * c ≤ 1 := by
      calc
        (N : ℝ) * c = ∑ _ : Fin N, c := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        _ ≤ ∑ i : Fin N, (T i₀).real (Uset i) := Finset.sum_le_sum fun i _ ↦ hc_le i
        _ ≤ 1 := hsum_le
    have hexp_le :
        Real.exp (Real.log N + (-(ε / γ) - δα + (1 / γ ^ 2) * Real.log (1 - u))) ≤
          Real.exp 0 := by
      rw [Real.exp_add, Real.exp_log hN_pos, Real.exp_zero]
      exact hN_c
    have hlog_le := Real.exp_le_exp.1 hexp_le
    have hmul_γ := mul_le_mul_of_nonneg_left hlog_le hγ_pos.le
    have h_expand :
        γ * (Real.log N + (-(ε / γ) - δα + 1 / γ ^ 2 * Real.log (1 - u))) =
          (γ * (Real.log N - δα) + 1 / γ * Real.log (1 - u)) - ε := by
      field_simp [hγ_ne]
      ring
    rw [h_expand, mul_zero] at hmul_γ
    linarith
  · -- Second approximate-collision bound:
    -- (1 / γ ^ 2) * log ((N - 1) / N) - (1 / γ) * δα - log u ≤ ε
    change (1 / γ ^ 2) * Real.log (((N : ℝ) - 1) / N) - (1 / γ) * δα - Real.log u ≤ ε
    have hT_lb :
        ∀ i : Fin N,
          1 - Real.exp (γ ^ 2 * ε + γ * δα) * u ^ (γ ^ 2) ≤ (T i₀).real (Uset i) := by
      intro i
      have htr1 := (measureReal_le_exp_mul_rpow_of_symMaxRenyiDiv_le hα hδα
        (hdiv_T0_Ti i) (hU_meas i).compl).1
      have htr2 := (measureReal_le_exp_mul_rpow_of_symMaxRenyiDiv_le hα hε
        (hdiv_Ti_Qi i) (hU_meas i).compl).1
      have hTi_compl : (T i).real (Uset i)ᶜ ≤ Real.exp (γ * ε) * u ^ γ :=
        htr2.trans (mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow measureReal_nonneg (hQ_compl_ub i) hγ_pos.le)
          (Real.exp_nonneg _))
      have hTi_rpow :
          ((T i).real (Uset i)ᶜ) ^ γ ≤ (Real.exp (γ * ε) * u ^ γ) ^ γ :=
        Real.rpow_le_rpow measureReal_nonneg hTi_compl hγ_pos.le
      rw [Real.mul_rpow (Real.exp_nonneg _) (Real.rpow_nonneg hu_pos.le _),
        ← Real.exp_mul, ← Real.rpow_mul hu_pos.le, ← sq] at hTi_rpow
      have hT0_compl :
          (T i₀).real (Uset i)ᶜ ≤ Real.exp (γ ^ 2 * ε + γ * δα) * u ^ (γ ^ 2) := by
        calc
          (T i₀).real (Uset i)ᶜ ≤ Real.exp (γ * δα) * ((T i).real (Uset i)ᶜ) ^ γ := htr1
          _ ≤ Real.exp (γ * δα) * (Real.exp (γ * ε * γ) * u ^ (γ ^ 2)) :=
            mul_le_mul_of_nonneg_left hTi_rpow (Real.exp_nonneg _)
          _ = Real.exp (γ ^ 2 * ε + γ * δα) * u ^ (γ ^ 2) := by
            rw [← mul_assoc, ← Real.exp_add]
            ring_nf
      rw [measureReal_compl (hU_meas i), probReal_univ] at hT0_compl
      linarith
    have hN_lb :
        (N : ℝ) * (1 - Real.exp (γ ^ 2 * ε + γ * δα) * u ^ (γ ^ 2)) ≤ 1 := by
      calc
        (N : ℝ) * (1 - Real.exp (γ ^ 2 * ε + γ * δα) * u ^ (γ ^ 2)) =
            ∑ _ : Fin N, (1 - Real.exp (γ ^ 2 * ε + γ * δα) * u ^ (γ ^ 2)) := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        _ ≤ ∑ i : Fin N, (T i₀).real (Uset i) := Finset.sum_le_sum fun i _ ↦ hT_lb i
        _ ≤ 1 := hsum_le
    have hdiv_le : ((N : ℝ) - 1) / N ≤ Real.exp (γ ^ 2 * ε + γ * δα) * u ^ (γ ^ 2) := by
      rw [div_le_iff₀ hN_pos]
      linarith
    have hexp_le :
        Real.exp (Real.log (((N : ℝ) - 1) / N)) ≤
          Real.exp ((γ ^ 2 * ε + γ * δα) + Real.log u * γ ^ 2) := by
      rw [Real.exp_log hN1_pos, Real.exp_add, ← Real.rpow_def_of_pos hu_pos]
      exact hdiv_le
    have hlog_le := Real.exp_le_exp.1 hexp_le
    have hdiv_γ2 := (div_le_div_iff_of_pos_right hγ2_pos).2 hlog_le
    have h_lhs :
        Real.log (((N : ℝ) - 1) / N) / γ ^ 2 = (1 / γ ^ 2) * Real.log (((N : ℝ) - 1) / N) := by
      ring
    have h_rhs :
        ((γ ^ 2 * ε + γ * δα) + Real.log u * γ ^ 2) / γ ^ 2 =
          ε + (1 / γ) * δα + Real.log u := by
      field_simp [hγ_ne]
    linarith

/-- **Theorem 3.1 (Approximate collision, supremum form,
`\label{thm:concentration-impossibility}`)**:
under $(\alpha, \varepsilon)$-Rényi unlearning ($\varepsilon \ge 0$), $(\|\cdot\|, \Gamma)$-utility
on empty requests, and an $(N, m, \Delta, \|\cdot\|; \delta_\alpha, \kappa)$-shared-deletion
example at dataset size $n$,
$$\sup_{r \in R} \max\left\{
  \gamma (\log N - \delta_\alpha) + \frac{1}{\gamma} \log(1 - u(r)),\;
  \frac{1}{\gamma^2} \log \frac{N - 1}{N} - \frac{1}{\gamma} \delta_\alpha - \log u(r)
\right\} \le \varepsilon.$$ -/
theorem sSup_approxCollisionLowerBoundTerm_le_of_isSharedDeletionExample
    {n N m : ℕ} {α ε Δ δα κ : ℝ} (hε : 0 ≤ ε)
    {learn : Multiset X → Measure W} {unlearn : Multiset X → Kernel W W}
    [∀ D, IsProbabilityMeasure (learn D)] [∀ D, IsMarkovKernel (unlearn D)]
    {Γ : ℝ → ℝ}
    (hunlearn : IsRenyiUnlearningAtSize n m α ε learn unlearn)
    (hΓ : HasNormEmptyRequestUtility Γ unlearn)
    {S : Fin N → Multiset X} {U : Multiset X}
    (hsde : IsSharedDeletionExample n N m α Δ δα κ learn S U) :
    sSup (approxCollisionLowerBoundTerm N α δα κ Γ '' sdeRadiusSet Δ κ Γ) ≤ ε := by
  refine Real.sSup_le ?_ hε
  rintro _ ⟨r, hr, rfl⟩
  exact approxCollisionLowerBoundTerm_le_of_isSharedDeletionExample hε hunlearn hΓ hsde hr

/-- Existential (`AdmitsSharedDeletionExample`) form of Theorem 3.1 in the approximate-collision
case ($\delta_\alpha \ge 0$). -/
theorem sSup_approxCollisionLowerBoundTerm_le_of_admitsSharedDeletionExample
    {n N m : ℕ} {α ε Δ δα κ : ℝ} (hε : 0 ≤ ε)
    {learn : Multiset X → Measure W} {unlearn : Multiset X → Kernel W W}
    [∀ D, IsProbabilityMeasure (learn D)] [∀ D, IsMarkovKernel (unlearn D)]
    {Γ : ℝ → ℝ}
    (hunlearn : IsRenyiUnlearningAtSize n m α ε learn unlearn)
    (hΓ : HasNormEmptyRequestUtility Γ unlearn)
    (hadm : AdmitsSharedDeletionExample n N m α Δ δα κ learn) :
    sSup (approxCollisionLowerBoundTerm N α δα κ Γ '' sdeRadiusSet Δ κ Γ) ≤ ε := by
  rcases hadm with ⟨S, U, hsde⟩
  exact sSup_approxCollisionLowerBoundTerm_le_of_isSharedDeletionExample hε hunlearn hΓ hsde

/-- Pointwise-witness Gaussian post-processing lower bound for Theorem 3.1, requiring $(\alpha,
\varepsilon)$-Rényi unlearning only on the 2 shared-deletion witness pairs `(S i, U)`. -/
theorem gaussian_exactCollision_le_of_isSharedDeletionExample_pointwise {d n m : ℕ}
    {α ε Δ σ : ℝ} (hε : 0 ≤ ε) (hσ : 0 < σ) (hΔ : 4 * (σ * Real.sqrt d) < Δ)
    {learn : Multiset X → Measure (EuclideanSpace ℝ (Fin d))}
    {unlearn : Multiset X → Kernel (EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin d))}
    [∀ D, IsProbabilityMeasure (learn D)] [∀ D, IsMarkovKernel (unlearn D)]
    (hΓ : HasNormEmptyRequestUtility (gaussianUtilityGamma d σ) unlearn)
    {S : Fin 2 → Multiset X} {U : Multiset X}
    (hsde : IsSharedDeletionExample n 2 m α Δ 0 0 learn S U)
    (hunlearn_witness : ∀ i : Fin 2,
      symMaxRenyiDiv α ((unlearn U) ∘ₘ (learn (S i)))
        ((unlearn 0) ∘ₘ (learn (retainedDataset (S i) U))) ≤ ENNReal.ofReal ε) :
    (Δ / 4 - σ * Real.sqrt d) ^ 2 / (2 * σ ^ 2) - Real.log 2 / ((α - 1) / α) ≤ ε := by
  set r : ℝ := Δ / 4
  have hσd_nn : 0 ≤ σ * Real.sqrt d := mul_nonneg hσ.le (Real.sqrt_nonneg d)
  have hσd_lt : σ * Real.sqrt d < r := by dsimp [r]; linarith
  have hr_pos : 0 < r := hσd_nn.trans_lt hσd_lt
  have hr_lt : r < Δ / 2 := by dsimp [r]; linarith
  have hΓ_eq : gaussianUtilityGamma d σ r =
      Real.exp (-(r - σ * Real.sqrt d) ^ 2 / (2 * σ ^ 2)) :=
    gaussianUtilityGamma_of_le hσd_lt.le
  set z : ℝ := -(r - σ * Real.sqrt d) ^ 2 / (2 * σ ^ 2)
  have hz_neg : z < 0 := by
    dsimp [z]
    have hdiff_pos : 0 < r - σ * Real.sqrt d := sub_pos.2 hσd_lt
    exact div_neg_of_neg_of_pos (neg_neg_of_pos (sq_pos_of_pos hdiff_pos)) (by positivity)
  have hr_mem : r ∈ sdeRadiusSet Δ 0 (gaussianUtilityGamma d σ) := by
    rw [mem_sdeRadiusSet, zero_add, hΓ_eq]
    exact ⟨⟨hr_pos, hr_lt⟩, Real.exp_pos z, Real.exp_lt_one_iff.2 hz_neg⟩
  have hpt := exactCollisionLowerBoundTerm_le_of_isSharedDeletionExample_pointwise hε hΓ hsde
    hunlearn_witness hr_mem
  rw [exactCollisionLowerBoundTerm_def] at hpt
  have h2 := (le_max_right _ _).trans hpt
  have hhalf : (((2 : ℕ) : ℝ) - 1) / ((2 : ℕ) : ℝ) = (2 : ℝ)⁻¹ := by norm_num
  rw [zero_add, hΓ_eq, Real.log_exp, hhalf, Real.log_inv] at h2
  have h_eq :
      (Δ / 4 - σ * Real.sqrt d) ^ 2 / (2 * σ ^ 2) - Real.log 2 / ((α - 1) / α) =
        1 / ((α - 1) / α) * -Real.log 2 - -(r - σ * Real.sqrt d) ^ 2 / (2 * σ ^ 2) := by
    dsimp [r]
    ring
  exact h_eq.trans_le h2

/-- **Gaussian empty-request exact-collision lower bound (`section_impossibility.tex` lines
203–212)**:
under $(\alpha, \varepsilon)$-Rényi unlearning ($\varepsilon \ge 0$) and Gaussian empty-request
utility `gaussianUtilityGamma d σ` ($\sigma > 0$) on `EuclideanSpace ℝ (Fin d)`, if `learn` admits
a $(2, m, \Delta, \|\cdot\|_2; 0, 0)$-shared-deletion example at size $n$ with
$\Delta > 4\sigma\sqrt{d}$, evaluating the second exact-collision bound at $r = \Delta / 4$ gives
$$\frac{(\Delta / 4 - \sigma \sqrt{d})^2}{2\sigma^2} - \frac{\log 2}{(\alpha - 1) / \alpha}
  \le \varepsilon.$$ -/
theorem gaussian_exactCollision_le_of_admitsSharedDeletionExample {d n m : ℕ}
    {α ε Δ σ : ℝ} (hε : 0 ≤ ε) (hσ : 0 < σ) (hΔ : 4 * (σ * Real.sqrt d) < Δ)
    {learn : Multiset X → Measure (EuclideanSpace ℝ (Fin d))}
    {unlearn : Multiset X → Kernel (EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin d))}
    [∀ D, IsProbabilityMeasure (learn D)] [∀ D, IsMarkovKernel (unlearn D)]
    (hunlearn : IsRenyiUnlearningAtSize n m α ε learn unlearn)
    (hΓ : HasNormEmptyRequestUtility (gaussianUtilityGamma d σ) unlearn)
    (hadm : AdmitsSharedDeletionExample n 2 m α Δ 0 0 learn) :
    (Δ / 4 - σ * Real.sqrt d) ^ 2 / (2 * σ ^ 2) - Real.log 2 / ((α - 1) / α) ≤ ε := by
  rcases hadm with ⟨S, U, hsde⟩
  set r : ℝ := Δ / 4
  have hσd_nn : 0 ≤ σ * Real.sqrt d := mul_nonneg hσ.le (Real.sqrt_nonneg d)
  have hσd_lt : σ * Real.sqrt d < r := by dsimp [r]; linarith
  have hr_pos : 0 < r := hσd_nn.trans_lt hσd_lt
  have hr_lt : r < Δ / 2 := by dsimp [r]; linarith
  have hΓ_eq : gaussianUtilityGamma d σ r =
      Real.exp (-(r - σ * Real.sqrt d) ^ 2 / (2 * σ ^ 2)) :=
    gaussianUtilityGamma_of_le hσd_lt.le
  set z : ℝ := -(r - σ * Real.sqrt d) ^ 2 / (2 * σ ^ 2)
  have hz_neg : z < 0 := by
    dsimp [z]
    have hdiff_pos : 0 < r - σ * Real.sqrt d := sub_pos.2 hσd_lt
    exact div_neg_of_neg_of_pos (neg_neg_of_pos (sq_pos_of_pos hdiff_pos)) (by positivity)
  have hr_mem : r ∈ sdeRadiusSet Δ 0 (gaussianUtilityGamma d σ) := by
    rw [mem_sdeRadiusSet, zero_add, hΓ_eq]
    exact ⟨⟨hr_pos, hr_lt⟩, Real.exp_pos z, Real.exp_lt_one_iff.2 hz_neg⟩
  have hpt := exactCollisionLowerBoundTerm_le_of_isSharedDeletionExample hε hunlearn hΓ hsde hr_mem
  rw [exactCollisionLowerBoundTerm_def] at hpt
  have h2 := (le_max_right _ _).trans hpt
  have hhalf : (((2 : ℕ) : ℝ) - 1) / ((2 : ℕ) : ℝ) = (2 : ℝ)⁻¹ := by norm_num
  rw [zero_add, hΓ_eq, Real.log_exp, hhalf, Real.log_inv] at h2
  have h_eq :
      (Δ / 4 - σ * Real.sqrt d) ^ 2 / (2 * σ ^ 2) - Real.log 2 / ((α - 1) / α) =
        1 / ((α - 1) / α) * -Real.log 2 - -(r - σ * Real.sqrt d) ^ 2 / (2 * σ ^ 2) := by
    dsimp [r]
    ring
  exact h_eq.trans_le h2

end ConcentrationImpossibility

end Papers.arxiv_2610_10519
