module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pietro Lorenzetti, George Weiss, "The
   strong stability of the Perron-Frobenius semigroup and almost global attractivity",
   arXiv:2607.07331 (arXiv:2607.07331v1), https://arxiv.org/abs/2607.07331, DOI:
   https://doi.org/10.1016/j.sysconle.2025.106029. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2607_07331.Flow
public import TauCeti.Topology.MetricSpace.HausdorffDistance

/-!
# Invariant Sets, Almost Global Attractivity, and Lyapunov Stability Definitions

This module formalizes the stability and attractivity predicates (Sections 4 and 6) of Pietro
Lorenzetti and George Weiss, *"The strong stability of the Perron-Frobenius semigroup and almost
global attractivity"* (`arXiv:2607.07331v1`), under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2607_07331.IsInvariantSet`, `Papers.arxiv_2607_07331.ConvergesToSet`,
  `Papers.arxiv_2607_07331.IsGlobalAttractor`,
  `Papers.arxiv_2607_07331.IsAlmostGlobalAttractor`
- `Papers.arxiv_2607_07331.isInvariantSet_empty`,
  `Papers.arxiv_2607_07331.not_isAlmostGlobalAttractor_empty`,
  `Papers.arxiv_2607_07331.not_isGlobalAttractor_empty`,
  `Papers.arxiv_2607_07331.isGlobalAttractor_univ_of_isForwardComplete`
- `Papers.arxiv_2607_07331.IsLyapunovStable`,
  `Papers.arxiv_2607_07331.IsAlmostGlobalAttractorInFiniteTime`,
  `Papers.arxiv_2607_07331.attractorNeighborhood`,
  `Papers.arxiv_2607_07331.IsAlmostForwardComplete`

## Source correspondence

- `art165.tex` (`arXiv:2607.07331v1`):
  - Definition 4.1 (L520–526): `IsInvariantSet`, `ConvergesToSet`, `IsGlobalAttractor`.
  - Definition 4.2, Eq. (4.1) (L528–535): `IsAlmostGlobalAttractor`.
  - Remark 4.3 (L543–548): `isInvariantSet_empty`, `not_isGlobalAttractor_empty`,
    `not_isAlmostGlobalAttractor_empty`, `isGlobalAttractor_univ_of_isForwardComplete`.
  - Definition 4.4 (L550–555): `IsLyapunovStable`.
  - Definition 6.1 (L962–967): `IsAlmostGlobalAttractorInFiniteTime`.
  - Eq. (6.1) (L972–975): `attractorNeighborhood`.
  - Definition 6.5 (L1149–1154): `IsAlmostForwardComplete`.
-/

public section

noncomputable section

namespace Papers.arxiv_2607_07331

open Filter Function Manifold MeasureTheory Metric Set TauCeti ODE
open scoped ContDiff Manifold Topology ENNReal NNReal

/-! ### 3. Invariant Sets, Almost Global Attractors, and Lyapunov Stability -/

section AttractivityDefs

variable {n : ℕ}

/-- A closed subset $\Lambda \subseteq \mathbb{R}^n$ is an invariant set for $\dot{x} = f(x)$ if
every forward trajectory starting in $\Lambda$ remains in $\Lambda$ throughout its forward domain
of existence. -/
def IsInvariantSet (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (Λ : Set (EuclideanSpace ℝ (Fin n))) : Prop :=
  IsClosed Λ ∧ ∀ x ∈ Λ, ∀ t : ℝ, 0 ≤ t → t ∈ flowInterval f x → flow f t x ∈ Λ

/-- Unfolding equation for `IsInvariantSet`. -/
theorem isInvariantSet_def (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (Λ : Set (EuclideanSpace ℝ (Fin n))) :
    IsInvariantSet f Λ =
      (IsClosed Λ ∧ ∀ x ∈ Λ, ∀ t : ℝ, 0 ≤ t → t ∈ flowInterval f x → flow f t x ∈ Λ) := by
  rfl

@[simp, grind =]
theorem isInvariantSet_iff {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {Λ : Set (EuclideanSpace ℝ (Fin n))} :
    IsInvariantSet f Λ ↔
      IsClosed Λ ∧ ∀ x ∈ Λ, ∀ t : ℝ, 0 ≤ t → t ∈ flowInterval f x → flow f t x ∈ Λ := by
  rfl

theorem IsInvariantSet.isClosed {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {Λ : Set (EuclideanSpace ℝ (Fin n))} (hΛ : IsInvariantSet f Λ) :
    IsClosed Λ :=
  hΛ.1

theorem IsInvariantSet.flow_mem {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {Λ : Set (EuclideanSpace ℝ (Fin n))} (hΛ : IsInvariantSet f Λ)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ Λ) {t : ℝ} (ht0 : 0 ≤ t)
    (ht : t ∈ flowInterval f x) :
    flow f t x ∈ Λ :=
  hΛ.2 x hx t ht0 ht

/-- Forward invariance of $\Lambda$ is equivalent to closedness of $\Lambda$ together with
$\phi_t^{-1}(\Lambda^c) \subseteq \Lambda^c$ for all $t \ge 0$. -/
theorem isInvariantSet_iff_flowPreimageSet_compl_subset
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {Λ : Set (EuclideanSpace ℝ (Fin n))} :
    IsInvariantSet f Λ ↔
      IsClosed Λ ∧ ∀ t : ℝ, 0 ≤ t → flowPreimageSet f t Λᶜ ⊆ Λᶜ := by
  rw [isInvariantSet_iff]
  refine and_congr_right' ⟨fun hinv t ht x hx hxΛ ↦ ?_, fun hpre x hxΛ t ht hdom ↦ ?_⟩
  · rcases mem_flowPreimageSet.mp hx with ⟨hdom, hnot⟩
    exact hnot (hinv x hxΛ t ht hdom)
  · exact by_contra fun hnot ↦ hpre t ht (mem_flowPreimageSet.mpr ⟨hdom, hnot⟩) hxΛ

/-- Forward trajectory convergence $\lim_{t \to \infty} d(\phi_t(x_0), \Lambda) = 0$: the forward
trajectory starting from $x_0$ exists for all $t \ge 0$ and its extended distance `infEDist` to
$\Lambda$ (taking value $\infty$ when $\Lambda = \emptyset$) converges to $0$ as $t \to \infty$. -/
def ConvergesToSet (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (Λ : Set (EuclideanSpace ℝ (Fin n))) (x₀ : EuclideanSpace ℝ (Fin n)) : Prop :=
  (∀ t : ℝ, 0 ≤ t → t ∈ flowInterval f x₀) ∧
    Tendsto (fun t : ℝ ↦ infEDist (flow f t x₀) Λ) atTop (𝓝 0)

/-- Unfolding equation for `ConvergesToSet`. -/
theorem convergesToSet_def (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (Λ : Set (EuclideanSpace ℝ (Fin n))) (x₀ : EuclideanSpace ℝ (Fin n)) :
    ConvergesToSet f Λ x₀ =
      ((∀ t : ℝ, 0 ≤ t → t ∈ flowInterval f x₀) ∧
        Tendsto (fun t : ℝ ↦ infEDist (flow f t x₀) Λ) atTop (𝓝 0)) := by
  rfl

@[simp, grind =]
theorem convergesToSet_iff {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {Λ : Set (EuclideanSpace ℝ (Fin n))} {x₀ : EuclideanSpace ℝ (Fin n)} :
    ConvergesToSet f Λ x₀ ↔
      (∀ t : ℝ, 0 ≤ t → t ∈ flowInterval f x₀) ∧
        Tendsto (fun t : ℝ ↦ infEDist (flow f t x₀) Λ) atTop (𝓝 0) := by
  rfl

/-- For nonempty $\Lambda$, `ConvergesToSet f Λ x₀` is equivalent to forward existence for all
$t \ge 0$ together with real-valued $\lim_{t \to \infty} \mathrm{infDist}(\phi_t(x_0), \Lambda) =
0$. -/
theorem convergesToSet_iff_infDist {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {Λ : Set (EuclideanSpace ℝ (Fin n))} (hΛ : Λ.Nonempty) {x₀ : EuclideanSpace ℝ (Fin n)} :
    ConvergesToSet f Λ x₀ ↔
      (∀ t : ℝ, 0 ≤ t → t ∈ flowInterval f x₀) ∧
        Tendsto (fun t : ℝ ↦ infDist (flow f t x₀) Λ) atTop (𝓝 0) := by
  rw [convergesToSet_iff]
  refine and_congr_right' ?_
  have heq : (fun t : ℝ ↦ infEDist (flow f t x₀) Λ) =
      fun t : ℝ ↦ ENNReal.ofReal (infDist (flow f t x₀) Λ) := by
    ext t
    exact (infEDist_eq_ofReal_iff hΛ infDist_nonneg).mpr rfl
  rw [heq]
  constructor
  · intro h
    have hto : Tendsto (fun t : ℝ ↦ (ENNReal.ofReal (infDist (flow f t x₀) Λ)).toReal) atTop
        (𝓝 (0 : ℝ≥0∞).toReal) :=
      (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp h
    rw [ENNReal.toReal_zero] at hto
    refine hto.congr fun t ↦ ?_
    exact ENNReal.toReal_ofReal infDist_nonneg
  · intro h
    simpa only [ENNReal.ofReal_zero] using ENNReal.tendsto_ofReal h

/-- Global attractor: $\Lambda$ is an invariant set and every trajectory $x_0 \in \mathbb{R}^n$
converges to $\Lambda$ as $t \to \infty$. -/
def IsGlobalAttractor (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (Λ : Set (EuclideanSpace ℝ (Fin n))) : Prop :=
  IsInvariantSet f Λ ∧ ∀ x₀ : EuclideanSpace ℝ (Fin n), ConvergesToSet f Λ x₀

/-- Unfolding equation for `IsGlobalAttractor`. -/
theorem isGlobalAttractor_def (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (Λ : Set (EuclideanSpace ℝ (Fin n))) :
    IsGlobalAttractor f Λ =
      (IsInvariantSet f Λ ∧ ∀ x₀ : EuclideanSpace ℝ (Fin n), ConvergesToSet f Λ x₀) := by
  rfl

@[simp, grind =]
theorem isGlobalAttractor_iff {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {Λ : Set (EuclideanSpace ℝ (Fin n))} :
    IsGlobalAttractor f Λ ↔
      IsInvariantSet f Λ ∧ ∀ x₀ : EuclideanSpace ℝ (Fin n), ConvergesToSet f Λ x₀ := by
  rfl

/-- Almost global attractor: $\Lambda$ is an invariant set and the set of initial states failing to
converge to $\Lambda$ has Lebesgue measure zero. -/
def IsAlmostGlobalAttractor (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (Λ : Set (EuclideanSpace ℝ (Fin n))) : Prop :=
  IsInvariantSet f Λ ∧
    (volume : Measure (EuclideanSpace ℝ (Fin n)))
      {x₀ : EuclideanSpace ℝ (Fin n) | ¬ ConvergesToSet f Λ x₀} = 0

/-- Unfolding equation for `IsAlmostGlobalAttractor`. -/
theorem isAlmostGlobalAttractor_def (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (Λ : Set (EuclideanSpace ℝ (Fin n))) :
    IsAlmostGlobalAttractor f Λ =
      (IsInvariantSet f Λ ∧
        (volume : Measure (EuclideanSpace ℝ (Fin n)))
          {x₀ : EuclideanSpace ℝ (Fin n) | ¬ ConvergesToSet f Λ x₀} = 0) := by
  rfl

@[simp, grind =]
theorem isAlmostGlobalAttractor_iff {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {Λ : Set (EuclideanSpace ℝ (Fin n))} :
    IsAlmostGlobalAttractor f Λ ↔
      IsInvariantSet f Λ ∧
        (volume : Measure (EuclideanSpace ℝ (Fin n)))
          {x₀ : EuclideanSpace ℝ (Fin n) | ¬ ConvergesToSet f Λ x₀} = 0 := by
  rfl

/-- Almost-everywhere formulation of `IsAlmostGlobalAttractor`. -/
theorem isAlmostGlobalAttractor_iff_ae
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {Λ : Set (EuclideanSpace ℝ (Fin n))} :
    IsAlmostGlobalAttractor f Λ ↔
      IsInvariantSet f Λ ∧
        ∀ᵐ x₀ ∂(volume : Measure (EuclideanSpace ℝ (Fin n))), ConvergesToSet f Λ x₀ := by
  rw [isAlmostGlobalAttractor_iff, ae_iff]

/-- Every global attractor is an almost global attractor. -/
theorem IsGlobalAttractor.isAlmostGlobalAttractor
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {Λ : Set (EuclideanSpace ℝ (Fin n))} (h : IsGlobalAttractor f Λ) :
    IsAlmostGlobalAttractor f Λ := by
  rw [isAlmostGlobalAttractor_iff_ae]
  exact ⟨h.1, Filter.Eventually.of_forall h.2⟩

/-- The empty set $\Lambda = \emptyset$ is always an invariant set. -/
theorem isInvariantSet_empty (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) :
    IsInvariantSet f ∅ :=
  ⟨isClosed_empty, fun _ hx ↦ False.elim hx⟩

/-- The empty set $\Lambda = \emptyset$ can never be an almost global attractor. -/
theorem not_isAlmostGlobalAttractor_empty
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) :
    ¬ IsAlmostGlobalAttractor f ∅ := by
  intro ⟨_, hnull⟩
  have hnot : ∀ x₀ : EuclideanSpace ℝ (Fin n), ¬ ConvergesToSet f ∅ x₀ := by
    intro x₀ ⟨_, hlim⟩
    simp only [infEDist_empty] at hlim
    exact ENNReal.top_ne_zero (tendsto_nhds_unique tendsto_const_nhds hlim)
  have huniv : {x₀ : EuclideanSpace ℝ (Fin n) | ¬ ConvergesToSet f ∅ x₀} = univ :=
    eq_univ_of_forall hnot
  rw [huniv] at hnull
  have hne : (volume : Measure (EuclideanSpace ℝ (Fin n))) (ball 0 1) ≠ 0 :=
    isOpen_ball.measure_ne_zero volume (nonempty_ball.mpr zero_lt_one)
  exact hne (measure_mono_null (subset_univ _) hnull)

/-- The empty set $\Lambda = \emptyset$ can never be a global attractor. -/
theorem not_isGlobalAttractor_empty
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) :
    ¬ IsGlobalAttractor f ∅ :=
  fun h ↦ not_isAlmostGlobalAttractor_empty f h.isAlmostGlobalAttractor

/-- When $\dot{x} = f(x)$ is forward complete, $\Lambda = \mathbb{R}^n$ is a global attractor
(and conversely). -/
theorem isGlobalAttractor_univ_of_isForwardComplete
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} (hfc : IsForwardComplete f) :
    IsGlobalAttractor f univ := by
  refine ⟨⟨isClosed_univ, fun _ _ _ _ _ ↦ mem_univ _⟩,
    fun x₀ ↦ ⟨isForwardComplete_iff.mp hfc x₀, ?_⟩⟩
  have hzero : (fun t : ℝ ↦ infEDist (flow f t x₀) univ) = fun _ ↦ 0 := by
    ext t
    exact infEDist_zero_of_mem (mem_univ _)
  rw [hzero]
  exact tendsto_const_nhds

/-- Lyapunov stability of an invariant set $\Lambda \subseteq \mathbb{R}^n$: for every
$\varepsilon > 0$ there exists $\delta > 0$ such that every initial state with
$d(x_0, \Lambda) < \delta$ has a forward trajectory defined on $[0, \infty)$ satisfying
$d(\phi_t(x_0), \Lambda) < \varepsilon$ for all $t \ge 0$. -/
def IsLyapunovStable (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (Λ : Set (EuclideanSpace ℝ (Fin n))) : Prop :=
  IsInvariantSet f Λ ∧
    ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
      ∀ x₀ : EuclideanSpace ℝ (Fin n), infEDist x₀ Λ < ENNReal.ofReal δ →
        ∀ t : ℝ, 0 ≤ t →
          t ∈ flowInterval f x₀ ∧ infEDist (flow f t x₀) Λ < ENNReal.ofReal ε

/-- Unfolding equation for `IsLyapunovStable`. -/
theorem isLyapunovStable_def (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (Λ : Set (EuclideanSpace ℝ (Fin n))) :
    IsLyapunovStable f Λ =
      (IsInvariantSet f Λ ∧
        ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
          ∀ x₀ : EuclideanSpace ℝ (Fin n), infEDist x₀ Λ < ENNReal.ofReal δ →
            ∀ t : ℝ, 0 ≤ t →
              t ∈ flowInterval f x₀ ∧ infEDist (flow f t x₀) Λ < ENNReal.ofReal ε) := by
  rfl

@[simp, grind =]
theorem isLyapunovStable_iff {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {Λ : Set (EuclideanSpace ℝ (Fin n))} :
    IsLyapunovStable f Λ ↔
      IsInvariantSet f Λ ∧
        ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
          ∀ x₀ : EuclideanSpace ℝ (Fin n), infEDist x₀ Λ < ENNReal.ofReal δ →
            ∀ t : ℝ, 0 ≤ t →
              t ∈ flowInterval f x₀ ∧ infEDist (flow f t x₀) Λ < ENNReal.ofReal ε := by
  rfl

/-- Real-valued `infDist` characterization of `IsLyapunovStable` when $\Lambda$ is nonempty. -/
theorem isLyapunovStable_iff_infDist {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {Λ : Set (EuclideanSpace ℝ (Fin n))} (hΛ : Λ.Nonempty) :
    IsLyapunovStable f Λ ↔
      IsInvariantSet f Λ ∧
        ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
          ∀ x₀ : EuclideanSpace ℝ (Fin n), infDist x₀ Λ < δ →
            ∀ t : ℝ, 0 ≤ t →
              t ∈ flowInterval f x₀ ∧ infDist (flow f t x₀) Λ < ε := by
  rw [isLyapunovStable_iff]
  refine and_congr_right' (forall₂_congr fun ε hε ↦ exists_congr fun δ ↦ and_congr_right fun hδ ↦
    forall_congr' fun x₀ ↦ ?_)
  have hd₀ : infEDist x₀ Λ = ENNReal.ofReal (infDist x₀ Λ) :=
    (infEDist_eq_ofReal_iff hΛ infDist_nonneg).mpr rfl
  rw [hd₀, ENNReal.ofReal_lt_ofReal_iff hδ]
  refine imp_congr_right fun _ ↦ forall₂_congr fun t _ ↦ and_congr_right' ?_
  have hdt : infEDist (flow f t x₀) Λ = ENNReal.ofReal (infDist (flow f t x₀) Λ) :=
    (infEDist_eq_ofReal_iff hΛ infDist_nonneg).mpr rfl
  rw [hdt, ENNReal.ofReal_lt_ofReal_iff hε]

/-- Almost global attractor in finite time: $\Lambda$ is an invariant set and for almost every
$x_0 \in \mathbb{R}^n$ there exists $T \ge 0$ with $T \in I_{x_0}$ and $\phi_T(x_0) \in \Lambda$. -/
def IsAlmostGlobalAttractorInFiniteTime
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (Λ : Set (EuclideanSpace ℝ (Fin n))) : Prop :=
  IsInvariantSet f Λ ∧
    ∀ᵐ x₀ ∂(volume : Measure (EuclideanSpace ℝ (Fin n))),
      ∃ T : ℝ, 0 ≤ T ∧ x₀ ∈ flowPreimageSet f T Λ

/-- Unfolding equation for `IsAlmostGlobalAttractorInFiniteTime`. -/
theorem isAlmostGlobalAttractorInFiniteTime_def
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (Λ : Set (EuclideanSpace ℝ (Fin n))) :
    IsAlmostGlobalAttractorInFiniteTime f Λ =
      (IsInvariantSet f Λ ∧
        ∀ᵐ x₀ ∂(volume : Measure (EuclideanSpace ℝ (Fin n))),
          ∃ T : ℝ, 0 ≤ T ∧ x₀ ∈ flowPreimageSet f T Λ) := by
  rfl

@[simp, grind =]
theorem isAlmostGlobalAttractorInFiniteTime_iff
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {Λ : Set (EuclideanSpace ℝ (Fin n))} :
    IsAlmostGlobalAttractorInFiniteTime f Λ ↔
      IsInvariantSet f Λ ∧
        ∀ᵐ x₀ ∂(volume : Measure (EuclideanSpace ℝ (Fin n))),
          ∃ T : ℝ, 0 ≤ T ∧ x₀ ∈ flowPreimageSet f T Λ := by
  rfl

/-- Forward $\varepsilon$-trapping set $\Lambda_\varepsilon = \{x \in \mathbb{R}^n \mid
d(\phi_t(x), \Lambda) \le \varepsilon\ \forall t \ge 0\}$ along maximal forward trajectories. -/
def attractorNeighborhood (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (Λ : Set (EuclideanSpace ℝ (Fin n))) (ε : ℝ) : Set (EuclideanSpace ℝ (Fin n)) :=
  {x : EuclideanSpace ℝ (Fin n) |
    ∀ t : ℝ, 0 ≤ t → t ∈ flowInterval f x → infEDist (flow f t x) Λ ≤ ENNReal.ofReal ε}

/-- Unfolding equation for `attractorNeighborhood`. -/
theorem attractorNeighborhood_def (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (Λ : Set (EuclideanSpace ℝ (Fin n))) (ε : ℝ) :
    attractorNeighborhood f Λ ε =
      {x : EuclideanSpace ℝ (Fin n) |
        ∀ t : ℝ, 0 ≤ t → t ∈ flowInterval f x → infEDist (flow f t x) Λ ≤ ENNReal.ofReal ε} := by
  rfl

@[simp, grind =]
theorem mem_attractorNeighborhood {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {Λ : Set (EuclideanSpace ℝ (Fin n))} {ε : ℝ} {x : EuclideanSpace ℝ (Fin n)} :
    x ∈ attractorNeighborhood f Λ ε ↔
      ∀ t : ℝ, 0 ≤ t → t ∈ flowInterval f x → infEDist (flow f t x) Λ ≤ ENNReal.ofReal ε := by
  rfl

/-- Real-valued `infDist` characterization of membership in $\Lambda_\varepsilon$ when $\Lambda$ is
nonempty and $\varepsilon \ge 0$. -/
theorem mem_attractorNeighborhood_iff_infDist
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {Λ : Set (EuclideanSpace ℝ (Fin n))} (hΛ : Λ.Nonempty) {ε : ℝ} (hε : 0 ≤ ε)
    {x : EuclideanSpace ℝ (Fin n)} :
    x ∈ attractorNeighborhood f Λ ε ↔
      ∀ t : ℝ, 0 ≤ t → t ∈ flowInterval f x → infDist (flow f t x) Λ ≤ ε := by
  rw [mem_attractorNeighborhood]
  refine forall₃_congr fun t _ _ ↦ ?_
  have hdt : infEDist (flow f t x) Λ = ENNReal.ofReal (infDist (flow f t x) Λ) :=
    (infEDist_eq_ofReal_iff hΛ infDist_nonneg).mpr rfl
  rw [hdt, ENNReal.ofReal_le_ofReal_iff hε]

/-- Almost forward completeness of $\dot{x} = f(x)$: the set of initial states whose forward
maximal interval is bounded above ($\sup I_{x_0} < \infty$) has Lebesgue measure zero. -/
def IsAlmostForwardComplete (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) : Prop :=
  (volume : Measure (EuclideanSpace ℝ (Fin n)))
    {x₀ : EuclideanSpace ℝ (Fin n) | BddAbove (flowInterval f x₀)} = 0

/-- Unfolding equation for `IsAlmostForwardComplete`. -/
theorem isAlmostForwardComplete_def
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) :
    IsAlmostForwardComplete f =
      ((volume : Measure (EuclideanSpace ℝ (Fin n)))
        {x₀ : EuclideanSpace ℝ (Fin n) | BddAbove (flowInterval f x₀)} = 0) := by
  rfl

@[simp, grind =]
theorem isAlmostForwardComplete_iff
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} :
    IsAlmostForwardComplete f ↔
      (volume : Measure (EuclideanSpace ℝ (Fin n)))
        {x₀ : EuclideanSpace ℝ (Fin n) | BddAbove (flowInterval f x₀)} = 0 := by
  rfl

/-- For $f \in C^1(\mathbb{R}^n; \mathbb{R}^n)$, almost forward completeness is equivalent to
$\phi_t(x_0)$ being defined for all $t \ge 0$ for almost every $x_0 \in \mathbb{R}^n$. -/
theorem isAlmostForwardComplete_iff_ae_forall_nonneg_mem
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} (hf : ContDiff ℝ 1 f) :
    IsAlmostForwardComplete f ↔
      ∀ᵐ x₀ ∂(volume : Measure (EuclideanSpace ℝ (Fin n))),
        ∀ t : ℝ, 0 ≤ t → t ∈ flowInterval f x₀ := by
  rw [isAlmostForwardComplete_iff, ae_iff]
  refine iff_of_eq (congrArg ((volume : Measure (EuclideanSpace ℝ (Fin n))) · = 0) ?_)
  ext x₀
  simp only [Set.mem_ofPred_eq, flowInterval_def,
    ODE.bddAbove_flowInterval_iff_not_Ici_subset hf x₀]
  rfl

/-- Every forward-complete $C^1$ system is almost forward complete. -/
theorem IsForwardComplete.isAlmostForwardComplete
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} (hf : ContDiff ℝ 1 f)
    (hfc : IsForwardComplete f) :
    IsAlmostForwardComplete f :=
  (isAlmostForwardComplete_iff_ae_forall_nonneg_mem hf).mpr
    (Filter.Eventually.of_forall (isForwardComplete_iff.mp hfc))

end AttractivityDefs

end Papers.arxiv_2607_07331
