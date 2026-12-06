module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Benjamin Vejnar, "The circle as a
   topological fractal", arXiv:2609.21611, https://arxiv.org/abs/2609.21611. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Dynamics.IteratedFunctionSystem.TopologicalFractal
public import PaperLib.Dynamics.Circle.ExpandingMap
public import PaperLib.Topology.Connected.Continuum
public import TauCeti.Topology.JordanCurve.Separation
public import TauCeti.Topology.JordanCurve.Subcontinuum

import Mathlib.Topology.MetricSpace.HausdorffDistance

/-!
# Common Nonexpanding Remetrization and Covering Numbers on Metric Circles

Formalization of Section 1 (open-cover characterization of topological contractivity), Section 3
(Eq. (3.1), Eq. (3.2), Lemma 3.1), and Section 4 definitions and basic covering-number lemmas
(Lemmas 4.1, 4.2, 4.4) of Benjamin Vejnar, *The circle as a topological fractal*
(`arXiv:2609.21611v1`).

## Main declarations
- `maxWordDiam`: the maximal level-$n$ cylinder diameter $D_n(d, \mathcal{F})$ (Eq. (3.1)).
- `maxWordDiam_antitone`, `isTopologicallyContractive_iff_tendsto_maxWordDiam`,
  `isTopologicallyContractive_iff_openCover`: monotonicity, vanishing limit, and open-cover
  characterization of topological contractivity.
- `commonNonexpandingMetric`, `dist_commonNonexpandingMetric`,
  `commonNonexpandingMetric_toTopologicalSpace`, `lipschitzWith_commonNonexpandingMetric`,
  `lem_common_nonexpanding_metric`: Hata's explicit supremum metric
  $\rho(x, y) = \sup_{w \in W} d(w(x), w(y))$ (Eq. (3.2)), topological compatibility, and
  $1$-Lipschitz property for every map in a finite topologically contractive family
  (Lemma 3.1).
- `IsClosedArc`, `arcEndpoints`, `subcontinuum_trichotomy`: closed arcs, intrinsic endpoints,
  and the classification of subcontinua on a circle.
- `unitAddCircleHomeomorphCircle`: canonical homeomorphism $\mathbb{R}/\mathbb{Z} \simeq_t S^1$.
- `IsEpsCover`, `coveringNumber`, `coveringNumber_biUnion_le`,
  `coveringNumber_image_le_of_lipschitzWith_one`, `dist_le_mul_coveringNumber_of_isClosedArc`:
  $\varepsilon$-covers, covering numbers $N_\varepsilon(K)$, restriction subadditivity
  (Lemma 4.1), nonexpanding monotonicity (Lemma 4.2), and endpoint lower bound (Lemma 4.4).

## Axioms
Proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source correspondence
- `main.tex`:
  - Section 1 (`lines 70--74`): `isTopologicallyContractive_iff_openCover`.
  - Eq. (3.1): `maxWordDiam`, `maxWordDiam_antitone`,
    `isTopologicallyContractive_iff_tendsto_maxWordDiam`.
  - Eq. (3.2), Lemma 3.1: `commonNonexpandingMetric`,
    `dist_commonNonexpandingMetric`, `commonNonexpandingMetric_toTopologicalSpace`,
    `lipschitzWith_commonNonexpandingMetric`, `lem_common_nonexpanding_metric`.
  - Section 4 (`lines 333--350`): `IsClosedArc`, `arcEndpoints`, `subcontinuum_trichotomy`,
    `IsEpsCover`, `coveringNumber`, `coveringNumber_singleton`,
    `exists_closed_isEpsCover_card_eq_coveringNumber`.
  - Lemma 4.1: `coveringNumber_mono`, `coveringNumber_union_le`,
    `coveringNumber_biUnion_le`.
  - Lemma 4.2: `coveringNumber_image_le_of_lipschitzWith_one`.
  - Lemma 4.4: `dist_le_mul_coveringNumber_of_isClosedArc`,
    `tendsto_coveringNumber_atTop_of_isClosedArc`.
-/

public section

namespace Papers.arxiv_2609_21611

noncomputable section

open Set Filter
open scoped NNReal

section NonexpandingMetric

/-- The maximal level-$n$ cylinder diameter $D_n(d, \mathcal{F}) = \sup_{w \in \mathcal{F}^n}
\mathrm{diam}_d(w(X))$ from Eq. (3.1). -/
@[expose, nolint defsWithUnderscore]
def maxWordDiam {X : Type*} [PseudoMetricSpace X] {ι : Type*} (f : ι → X → X)
    (n : ℕ) : ℝ :=
  ⨆ w : Fin n → ι, Metric.diam (Dynamics.evalUnaryWord f w '' Set.univ)

/-- Definitional equation for `maxWordDiam`. -/
theorem maxWordDiam_def {X : Type*} [PseudoMetricSpace X] {ι : Type*} (f : ι → X → X) (n : ℕ) :
    maxWordDiam f n = ⨆ w : Fin n → ι, Metric.diam (Dynamics.evalUnaryWord f w '' Set.univ) := rfl

private lemma bddAbove_range_wordDiam {X : Type*} [PseudoMetricSpace X] [CompactSpace X]
    {ι : Type*} (f : ι → X → X) (n : ℕ) :
    BddAbove (Set.range fun w : Fin n → ι ↦
      Metric.diam (Dynamics.evalUnaryWord f w '' Set.univ)) := by
  refine ⟨Metric.diam (Set.univ : Set X), ?_⟩
  rintro _ ⟨w, rfl⟩
  exact Metric.diam_mono (Set.subset_univ _) Metric.isBounded_of_compactSpace

private lemma evalUnaryWord_init_eq {X : Type*} {ι : Type*} (f : ι → X → X) :
    ∀ {n : ℕ} (w : Fin (n + 1) → ι) (x : X),
      Dynamics.evalUnaryWord f w x =
        Dynamics.evalUnaryWord f (Fin.init w) (f (w (Fin.last n)) x)
  | 0, w, x => by
    rw [Dynamics.evalUnaryWord_succ, Dynamics.evalUnaryWord_zero, Dynamics.evalUnaryWord_zero]
    rfl
  | n + 1, w, x => by
    rw [Dynamics.evalUnaryWord_succ, Dynamics.evalUnaryWord_succ]
    have h0 : w 0 = Fin.init w 0 := rfl
    have htail : Fin.tail (Fin.init w) = Fin.init (Fin.tail w) := by
      ext j; rfl
    have hlast : w (Fin.last (n + 1)) = (Fin.tail w) (Fin.last n) := rfl
    rw [h0, hlast]
    congr 1
    rw [htail]
    exact evalUnaryWord_init_eq f (Fin.tail w) x

private lemma evalUnaryWord_init_image_subset {X : Type*} {ι : Type*} (f : ι → X → X)
    {n : ℕ} (w : Fin (n + 1) → ι) :
    Dynamics.evalUnaryWord f w '' Set.univ ⊆
      Dynamics.evalUnaryWord f (Fin.init w) '' Set.univ := by
  rintro _ ⟨x, _, rfl⟩
  rw [evalUnaryWord_init_eq]
  exact ⟨f (w (Fin.last n)) x, Set.mem_univ _, rfl⟩

/-- Monotonicity of $D_n(d, \mathcal{F})$ in $n$ when $\mathcal{F}$ is nonempty
(Eq. (3.1)). -/
theorem maxWordDiam_antitone {X : Type*} [PseudoMetricSpace X] [CompactSpace X]
    {ι : Type*} [Nonempty ι] (f : ι → X → X) {m n : ℕ} (hmn : m ≤ n) :
    maxWordDiam f n ≤ maxWordDiam f m := by
  induction n, hmn using Nat.le_induction with
  | base => exact le_rfl
  | succ k hmk ih =>
    refine le_trans ?_ ih
    have : Nonempty (Fin (k + 1) → ι) := ⟨fun _ ↦ Classical.arbitrary ι⟩
    rw [maxWordDiam_def, maxWordDiam_def]
    refine ciSup_le fun w ↦ ?_
    have hle : Metric.diam (Dynamics.evalUnaryWord f w '' Set.univ) ≤
        Metric.diam (Dynamics.evalUnaryWord f (Fin.init w) '' Set.univ) :=
      Metric.diam_mono (evalUnaryWord_init_image_subset f w) Metric.isBounded_of_compactSpace
    exact hle.trans (le_ciSup (bddAbove_range_wordDiam f k) (Fin.init w))

/-- On a compact pseudometric space, a finite nonempty family $\mathcal{F}$ is topologically
contractive if and only if $D_n(d, \mathcal{F}) \to 0$ as $n \to \infty$ (Eq. (3.1)). -/
theorem isTopologicallyContractive_iff_tendsto_maxWordDiam {X : Type*} [PseudoMetricSpace X]
    [CompactSpace X] {ι : Type*} [Nonempty ι] (f : ι → X → X) :
    Dynamics.IsTopologicallyContractive f ↔
      Filter.Tendsto (maxWordDiam f) Filter.atTop (nhds 0) := by
  have hnonneg : ∀ n : ℕ, 0 ≤ maxWordDiam f n := fun n ↦ by
    have : Nonempty (Fin n → ι) := ⟨fun _ ↦ Classical.arbitrary ι⟩
    rw [maxWordDiam_def]
    exact le_ciSup_of_le (bddAbove_range_wordDiam f n) (fun _ ↦ Classical.arbitrary ι)
      Metric.diam_nonneg
  constructor
  · intro htc
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨N, _, hN⟩ := htc (ε / 2) (half_pos hε)
    refine ⟨N, fun n hn ↦ ?_⟩
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (hnonneg n)]
    refine lt_of_le_of_lt (maxWordDiam_antitone f hn) ?_
    have : Nonempty (Fin N → ι) := ⟨fun _ ↦ Classical.arbitrary ι⟩
    rw [maxWordDiam_def]
    have hle : (⨆ w : Fin N → ι, Metric.diam (Dynamics.evalUnaryWord f w '' Set.univ)) ≤ ε / 2 :=
      ciSup_le fun w ↦ le_of_lt (hN w)
    linarith
  · intro htend ε hε
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp htend ε hε
    refine ⟨max N 1, le_max_right N 1, fun w ↦ ?_⟩
    have hN' := hN (max N 1) (le_max_left N 1)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (hnonneg _)] at hN'
    have hle : Metric.diam (Dynamics.evalUnaryWord f w '' Set.univ) ≤
        maxWordDiam f (max N 1) := by
      rw [maxWordDiam_def]
      exact le_ciSup (bddAbove_range_wordDiam f (max N 1)) w
    exact lt_of_le_of_lt hle hN'

/-- Open-cover characterization of topological contractivity on compact metric spaces (Section 1,
`lines 70--74`): $\mathcal{F}$ is topologically contractive if and only if for every open cover
$\mathcal{U}$ of $X$, there exists $n \ge 1$ such that every $w(X)$ ($w \in \mathcal{F}^n$) lies in
a single member of $\mathcal{U}$. -/
theorem isTopologicallyContractive_iff_openCover.{u} {X : Type u} [MetricSpace X] [CompactSpace X]
    [Nonempty X] {ι : Type*} (f : ι → X → X) :
    Dynamics.IsTopologicallyContractive f ↔
      ∀ {κ : Type u} (U : κ → Set X), (∀ i, IsOpen (U i)) → (⋃ i, U i) = Set.univ →
        ∃ n : ℕ, 1 ≤ n ∧
          ∀ w : Fin n → ι, ∃ i : κ, Dynamics.evalUnaryWord f w '' Set.univ ⊆ U i := by
  constructor
  · intro htc κ U hopen hcov
    obtain ⟨δ, hδ, hleb⟩ := lebesgue_number_lemma_of_metric isCompact_univ hopen hcov.ge
    obtain ⟨n, hn, hdiam⟩ := htc δ hδ
    refine ⟨n, hn, fun w ↦ ?_⟩
    by_cases hemp : (Dynamics.evalUnaryWord f w '' Set.univ).Nonempty
    · obtain ⟨x, hx⟩ := hemp
      obtain ⟨i, hi⟩ := hleb x (Set.mem_univ x)
      refine ⟨i, fun y hy ↦ hi (Metric.mem_ball.mpr ?_)⟩
      exact lt_of_le_of_lt (Metric.dist_le_diam_of_mem Metric.isBounded_of_compactSpace hy hx)
        (hdiam w)
    · rw [Set.not_nonempty_iff_eq_empty] at hemp
      rw [hemp]
      by_cases hκ : Nonempty κ
      · obtain ⟨i⟩ := hκ; exact ⟨i, Set.empty_subset _⟩
      · exfalso
        rw [not_nonempty_iff] at hκ
        have : (⋃ i : κ, U i) = ∅ := Set.iUnion_of_empty U
        rw [this] at hcov
        obtain ⟨x⟩ := ‹Nonempty X›
        have hx : x ∈ (∅ : Set X) := hcov ▸ Set.mem_univ x
        exact hx
  · intro hcov ε hε
    have hball_cov : (⋃ x : X, Metric.ball x (ε / 3)) = Set.univ := by
      ext x
      rw [Set.mem_iUnion]
      exact ⟨fun _ ↦ Set.mem_univ x, fun _ ↦ ⟨x, Metric.mem_ball_self (div_pos hε zero_lt_three)⟩⟩
    obtain ⟨n, hn, hw⟩ := hcov (κ := X) (fun x : X ↦ Metric.ball x (ε / 3))
      (fun _ ↦ Metric.isOpen_ball) hball_cov
    refine ⟨n, hn, fun w ↦ ?_⟩
    obtain ⟨x₀, hx₀⟩ := hw w
    have hle : Metric.diam (Dynamics.evalUnaryWord f w '' Set.univ) ≤ 2 * (ε / 3) := by
      refine Metric.diam_le_of_forall_dist_le (by linarith) fun a ha b hb ↦ ?_
      have ha' := Metric.mem_ball.mp (hx₀ ha)
      have hb' := Metric.mem_ball.mp (hx₀ hb)
      calc dist a b ≤ dist a x₀ + dist x₀ b := dist_triangle a x₀ b
        _ = dist a x₀ + dist b x₀ := by rw [dist_comm x₀ b]
        _ ≤ ε / 3 + ε / 3 := by linarith
        _ = 2 * (ε / 3) := by ring
    linarith

private lemma bddAbove_range_dist_evalUnaryWord {X : Type*} [PseudoMetricSpace X]
    [CompactSpace X] {ι : Type*} (f : ι → X → X) (x y : X) :
    BddAbove (Set.range fun w : Σ n : ℕ, Fin n → ι ↦
      dist (Dynamics.evalUnaryWord f w.2 x) (Dynamics.evalUnaryWord f w.2 y)) := by
  refine ⟨Metric.diam (Set.univ : Set X), ?_⟩
  rintro _ ⟨w, rfl⟩
  exact Metric.dist_le_diam_of_mem Metric.isBounded_of_compactSpace
    (Set.mem_univ _) (Set.mem_univ _)

private lemma dist_le_nonexpandingDist {X : Type*} [PseudoMetricSpace X] [CompactSpace X]
    {ι : Type*} (f : ι → X → X) (x y : X) :
    dist x y ≤ Dynamics.nonexpandingDist f x y := by
  have h0 : dist (Dynamics.evalUnaryWord f (⟨0, Fin.elim0⟩ : Σ n : ℕ, Fin n → ι).2 x)
      (Dynamics.evalUnaryWord f (⟨0, Fin.elim0⟩ : Σ n : ℕ, Fin n → ι).2 y) = dist x y := rfl
  rw [← h0, Dynamics.nonexpandingDist_def]
  exact le_ciSup (bddAbove_range_dist_evalUnaryWord f x y) ⟨0, Fin.elim0⟩

private lemma nonexpandingDist_self {X : Type*} [PseudoMetricSpace X] {ι : Type*}
    (f : ι → X → X) (x : X) : Dynamics.nonexpandingDist f x x = 0 := by
  have : Nonempty (Σ n : ℕ, Fin n → ι) := ⟨⟨0, Fin.elim0⟩⟩
  simp [Dynamics.nonexpandingDist_def]

private lemma nonexpandingDist_comm {X : Type*} [PseudoMetricSpace X] {ι : Type*}
    (f : ι → X → X) (x y : X) :
    Dynamics.nonexpandingDist f x y = Dynamics.nonexpandingDist f y x := by
  simp only [Dynamics.nonexpandingDist_def]
  exact iSup_congr fun w ↦ dist_comm _ _

private lemma nonexpandingDist_triangle {X : Type*} [PseudoMetricSpace X] [CompactSpace X]
    {ι : Type*} (f : ι → X → X) (x y z : X) :
    Dynamics.nonexpandingDist f x z ≤
      Dynamics.nonexpandingDist f x y + Dynamics.nonexpandingDist f y z := by
  have : Nonempty (Σ n : ℕ, Fin n → ι) := ⟨⟨0, Fin.elim0⟩⟩
  rw [Dynamics.nonexpandingDist_def]
  refine ciSup_le fun w ↦ ?_
  calc dist (Dynamics.evalUnaryWord f w.2 x) (Dynamics.evalUnaryWord f w.2 z)
      ≤ dist (Dynamics.evalUnaryWord f w.2 x) (Dynamics.evalUnaryWord f w.2 y) +
          dist (Dynamics.evalUnaryWord f w.2 y) (Dynamics.evalUnaryWord f w.2 z) :=
        dist_triangle _ _ _
    _ ≤ Dynamics.nonexpandingDist f x y + Dynamics.nonexpandingDist f y z :=
        add_le_add (le_ciSup (bddAbove_range_dist_evalUnaryWord f x y) w)
          (le_ciSup (bddAbove_range_dist_evalUnaryWord f y z) w)

private lemma eq_of_nonexpandingDist_eq_zero {X : Type*} [MetricSpace X] [CompactSpace X]
    {ι : Type*} {f : ι → X → X} {x y : X} (h : Dynamics.nonexpandingDist f x y = 0) :
    x = y := by
  have hle : dist x y ≤ 0 := h ▸ dist_le_nonexpandingDist f x y
  exact eq_of_dist_eq_zero (le_antisymm hle dist_nonneg)

private lemma continuous_evalUnaryWord {X : Type*} [TopologicalSpace X] {ι : Type*}
    {f : ι → X → X} (hf : ∀ i, Continuous (f i)) :
    ∀ {n : ℕ} (w : Fin n → ι), Continuous (Dynamics.evalUnaryWord f w)
  | 0, _ => continuous_id
  | n + 1, w => by
    rw [Dynamics.evalUnaryWord_succ_def]
    exact (hf (w 0)).comp (continuous_evalUnaryWord hf (Fin.tail w))

private lemma evalUnaryWord_congr {X : Type*} {ι : Type*} (f : ι → X → X) {k₁ k₂ : ℕ}
    (hk : k₁ = k₂) (w₁ : Fin k₁ → ι) (w₂ : Fin k₂ → ι)
    (hw : ∀ i : Fin k₁, w₁ i = w₂ (Fin.cast hk i)) (x : X) :
    Dynamics.evalUnaryWord f w₁ x = Dynamics.evalUnaryWord f w₂ x := by
  subst hk
  have : w₁ = w₂ := funext hw
  subst this
  rfl

private lemma evalUnaryWord_eq_prefix_suffix {X : Type*} {ι : Type*} (f : ι → X → X) :
    ∀ {N m : ℕ} (hNm : N ≤ m) (u : Fin m → ι) (x : X),
      Dynamics.evalUnaryWord f u x =
        Dynamics.evalUnaryWord f (fun i : Fin N ↦ u (Fin.castLE hNm i))
          (Dynamics.evalUnaryWord f (fun j : Fin (m - N) ↦ u ⟨N + j, by omega⟩) x)
  | 0, m, _, u, x => by
    rw [Dynamics.evalUnaryWord_zero]
    exact evalUnaryWord_congr f (Nat.sub_zero m).symm u _
      (fun i ↦ by congr 1; ext; simp) x
  | N + 1, m, hNm, u, x => by
    have hm : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
    obtain ⟨k, rfl⟩ := hm
    rw [Dynamics.evalUnaryWord_succ, Dynamics.evalUnaryWord_succ]
    congr 1
    have hNk : N ≤ k := Nat.succ_le_succ_iff.mp hNm
    rw [evalUnaryWord_eq_prefix_suffix f hNk (Fin.tail u) x]
    congr 1
    exact evalUnaryWord_congr f (Nat.succ_sub_succ k N).symm _ _
      (fun j ↦ by
        simp only [Fin.tail, Fin.val_cast]
        congr 1
        ext
        dsimp
        omega) x

private lemma nonexpandingDist_isOpen_iff {X : Type*} [MetricSpace X] [CompactSpace X]
    {ι : Type*} [Finite ι] {f : ι → X → X} (hf_cont : ∀ i, Continuous (f i))
    (hf_tc : Dynamics.IsTopologicallyContractive f) (s : Set X) :
    IsOpen s ↔ ∀ x ∈ s, ∃ ε > 0, ∀ y, Dynamics.nonexpandingDist f x y < ε → y ∈ s := by
  constructor
  · intro hs x hx
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hs x hx
    refine ⟨ε, hε, fun y hy ↦ hball (Metric.mem_ball.mpr ?_)⟩
    rw [dist_comm]
    exact lt_of_le_of_lt (dist_le_nonexpandingDist f x y) hy
  · intro h
    rw [Metric.isOpen_iff]
    intro x hx
    obtain ⟨ε, hε, hy_mem⟩ := h x hx
    obtain ⟨N, hN_pos, hdiam⟩ := hf_tc (ε / 2) (half_pos hε)
    have huc : ∀ p : Σ m : Fin N, Fin m → ι,
        UniformContinuous (Dynamics.evalUnaryWord f p.2) :=
      fun p ↦ CompactSpace.uniformContinuous_of_continuous (continuous_evalUnaryWord hf_cont p.2)
    choose δ hδ_pos hδ_spec using fun p : Σ m : Fin N, Fin m → ι ↦
      Metric.uniformContinuous_iff.mp (huc p) (ε / 2) (half_pos hε)
    have : Fintype (Σ m : Fin N, Fin m → ι) := Fintype.ofFinite _
    have : Nonempty (Σ m : Fin N, Fin m → ι) := ⟨⟨⟨0, hN_pos⟩, Fin.elim0⟩⟩
    let δ₀ : ℝ := Finset.univ.inf' Finset.univ_nonempty δ
    have hδ₀_pos : 0 < δ₀ :=
      (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun p _ ↦ hδ_pos p
    refine ⟨δ₀, hδ₀_pos, fun y hy_ball ↦ hy_mem y ?_⟩
    have hy_dist : dist x y < δ₀ := by rw [dist_comm]; exact Metric.mem_ball.mp hy_ball
    have : Nonempty (Σ n : ℕ, Fin n → ι) := ⟨⟨0, Fin.elim0⟩⟩
    have hle_half : Dynamics.nonexpandingDist f x y ≤ ε / 2 := by
      rw [Dynamics.nonexpandingDist_def]
      refine ciSup_le fun w ↦ ?_
      by_cases hw : w.1 < N
      · let p : Σ m : Fin N, Fin m → ι := ⟨⟨w.1, hw⟩, w.2⟩
        have hlt : dist x y < δ p :=
          lt_of_lt_of_le hy_dist (Finset.inf'_le δ (Finset.mem_univ p))
        exact le_of_lt (hδ_spec p hlt)
      · have hNw : N ≤ w.1 := Nat.not_lt.mp hw
        let u₀ : Fin N → ι := fun i ↦ w.2 (Fin.castLE hNw i)
        let u₁ : Fin (w.1 - N) → ι := fun j ↦ w.2 ⟨N + j, by omega⟩
        have hx_mem : Dynamics.evalUnaryWord f w.2 x ∈
            Dynamics.evalUnaryWord f u₀ '' Set.univ :=
          ⟨Dynamics.evalUnaryWord f u₁ x, Set.mem_univ _,
            (evalUnaryWord_eq_prefix_suffix f hNw w.2 x).symm⟩
        have hy_mem_img : Dynamics.evalUnaryWord f w.2 y ∈
            Dynamics.evalUnaryWord f u₀ '' Set.univ :=
          ⟨Dynamics.evalUnaryWord f u₁ y, Set.mem_univ _,
            (evalUnaryWord_eq_prefix_suffix f hNw w.2 y).symm⟩
        have hd_le : dist (Dynamics.evalUnaryWord f w.2 x) (Dynamics.evalUnaryWord f w.2 y) ≤
            Metric.diam (Dynamics.evalUnaryWord f u₀ '' Set.univ) :=
          Metric.dist_le_diam_of_mem Metric.isBounded_of_compactSpace hx_mem hy_mem_img
        exact le_of_lt (lt_of_le_of_lt hd_le (hdiam u₀))
    linarith

/-- Explicit supremum metric $\rho(x, y) = \sup_{w \in W} d(w(x), w(y))$ from Eq. (3.2)
on a compact metric space $(X, d)$ for a finite topologically contractive family $\mathcal{F}$. -/
@[instance_reducible, nolint defsWithUnderscore]
def commonNonexpandingMetric {X : Type*} [MetricSpace X]
    [CompactSpace X] {ι : Type*} [Finite ι] {f : ι → X → X}
    (hf_cont : ∀ i, Continuous (f i)) (hf_tc : Dynamics.IsTopologicallyContractive f) :
    MetricSpace X :=
  MetricSpace.ofDistTopology (Dynamics.nonexpandingDist f) (nonexpandingDist_self f)
    (nonexpandingDist_comm f) (nonexpandingDist_triangle f)
    (nonexpandingDist_isOpen_iff hf_cont hf_tc) (fun _ _ ↦ eq_of_nonexpandingDist_eq_zero)

private lemma dist_commonNonexpandingMetric_aux {X : Type*} [mX : MetricSpace X] [CompactSpace X]
    {ι : Type*} [Finite ι] {f : ι → X → X}
    (hf_cont : ∀ i, Continuous (f i)) (hf_tc : Dynamics.IsTopologicallyContractive f)
    (x y : X) :
    @dist X (commonNonexpandingMetric hf_cont hf_tc).toDist x y =
      @Dynamics.nonexpandingDist X mX.toPseudoMetricSpace ι f x y :=
  rfl

/-- Explicit distance formula (Eq. (3.2)) for `commonNonexpandingMetric`:
$\rho(x, y) = \sup_{w \in W} d(w(x), w(y))$. -/
theorem dist_commonNonexpandingMetric {X : Type*} [mX : MetricSpace X] [CompactSpace X]
    {ι : Type*} [Finite ι] {f : ι → X → X}
    (hf_cont : ∀ i, Continuous (f i)) (hf_tc : Dynamics.IsTopologicallyContractive f)
    (x y : X) :
    @dist X (commonNonexpandingMetric hf_cont hf_tc).toDist x y =
      ⨆ w : Σ n : ℕ, Fin n → ι,
        @dist X mX.toDist (Dynamics.evalUnaryWord f w.2 x)
          (Dynamics.evalUnaryWord f w.2 y) :=
  (dist_commonNonexpandingMetric_aux hf_cont hf_tc x y).trans
    (@Dynamics.nonexpandingDist_def X mX.toPseudoMetricSpace ι f x y)

/-- The topology induced by `commonNonexpandingMetric` (Eq. (3.2)) agrees with the original
topology on $X$ (Lemma 3.1). -/
theorem commonNonexpandingMetric_toTopologicalSpace {X : Type*} [mX : MetricSpace X]
    [CompactSpace X] {ι : Type*} [Finite ι] {f : ι → X → X}
    (hf_cont : ∀ i, Continuous (f i)) (hf_tc : Dynamics.IsTopologicallyContractive f) :
    (commonNonexpandingMetric hf_cont hf_tc).toUniformSpace.toTopologicalSpace =
      mX.toUniformSpace.toTopologicalSpace := by
  refine TopologicalSpace.ext (funext fun s ↦ propext ?_)
  let ρ := commonNonexpandingMetric hf_cont hf_tc
  conv_lhs => rw [@Metric.isOpen_iff X ρ.toPseudoMetricSpace s]
  conv_rhs =>
    rw [@nonexpandingDist_isOpen_iff X mX ‹CompactSpace X› ι ‹Finite ι› f hf_cont hf_tc s]
  have hdist_eq : ∀ u v : X,
      @dist X ρ.toDist u v = @Dynamics.nonexpandingDist X mX.toPseudoMetricSpace ι f u v :=
    @dist_commonNonexpandingMetric_aux X mX ‹CompactSpace X› ι ‹Finite ι› f hf_cont hf_tc
  constructor
  · intro h x hx
    obtain ⟨ε, hε, hb⟩ := h x hx
    refine ⟨ε, hε, fun y hy ↦ hb ((@Metric.mem_ball X ρ.toPseudoMetricSpace x y ε).mpr ?_)⟩
    rw [hdist_eq, @nonexpandingDist_comm X mX.toPseudoMetricSpace]
    exact hy
  · intro h x hx
    obtain ⟨ε, hε, hb⟩ := h x hx
    refine ⟨ε, hε, fun y hy ↦ ?_⟩
    have hy' : @dist X ρ.toDist y x < ε :=
      (@Metric.mem_ball X ρ.toPseudoMetricSpace x y ε).mp hy
    rw [hdist_eq, @nonexpandingDist_comm X mX.toPseudoMetricSpace] at hy'
    exact hb y hy'

private def appendWord {ι : Type*} {n : ℕ} (w : Fin n → ι) (i : ι) : Fin (n + 1) → ι :=
  fun j ↦ if h : j.1 < n then w ⟨j.1, h⟩ else i

private lemma evalUnaryWord_appendWord {X : Type*} {ι : Type*} (f : ι → X → X) :
    ∀ {n : ℕ} (w : Fin n → ι) (i : ι) (x : X),
      Dynamics.evalUnaryWord f (appendWord w i) x = Dynamics.evalUnaryWord f w (f i x)
  | 0, w, i, x => by
    rw [Dynamics.evalUnaryWord_succ, Dynamics.evalUnaryWord_zero, Dynamics.evalUnaryWord_zero]
    simp [appendWord]
  | n + 1, w, i, x => by
    rw [Dynamics.evalUnaryWord_succ, Dynamics.evalUnaryWord_succ]
    have h0 : appendWord w i 0 = w 0 := by simp [appendWord]
    have htail : Fin.tail (appendWord w i) = appendWord (Fin.tail w) i := by
      ext j
      simp only [Fin.tail, appendWord, Fin.val_succ, Nat.add_lt_add_iff_right]
      split_ifs <;> rfl
    rw [h0, htail]
    congr 1
    exact evalUnaryWord_appendWord f (Fin.tail w) i x

/-- Every map $f_i$ is nonexpanding ($1$-Lipschitz) with respect to `commonNonexpandingMetric`
(Lemma 3.1). -/
theorem lipschitzWith_commonNonexpandingMetric {X : Type*} [mX : MetricSpace X] [CompactSpace X]
    {ι : Type*} [Finite ι] {f : ι → X → X}
    (hf_cont : ∀ i, Continuous (f i)) (hf_tc : Dynamics.IsTopologicallyContractive f) (i : ι) :
    @LipschitzWith X X
      (commonNonexpandingMetric hf_cont hf_tc).toPseudoEMetricSpace
      (commonNonexpandingMetric hf_cont hf_tc).toPseudoEMetricSpace 1 (f i) := by
  refine @LipschitzWith.of_dist_le_mul X X
    (commonNonexpandingMetric hf_cont hf_tc).toPseudoMetricSpace
    (commonNonexpandingMetric hf_cont hf_tc).toPseudoMetricSpace 1 (f i) fun x y ↦ ?_
  rw [NNReal.coe_one, one_mul, dist_commonNonexpandingMetric, dist_commonNonexpandingMetric]
  have : Nonempty (Σ n : ℕ, Fin n → ι) := ⟨⟨0, Fin.elim0⟩⟩
  refine ciSup_le fun w ↦ ?_
  let w' : Σ n : ℕ, Fin n → ι := ⟨w.1 + 1, appendWord w.2 i⟩
  have h1 : @dist X mX.toDist (Dynamics.evalUnaryWord f w.2 (f i x))
        (Dynamics.evalUnaryWord f w.2 (f i y)) =
      @dist X mX.toDist (Dynamics.evalUnaryWord f w'.2 x)
        (Dynamics.evalUnaryWord f w'.2 y) := by
    rw [evalUnaryWord_appendWord, evalUnaryWord_appendWord]
  rw [h1]
  exact le_ciSup (bddAbove_range_dist_evalUnaryWord f x y) w'

/-- **Lemma 3.1 (Eq. (3.2))**: Let $(X, d)$ be a nonempty compact
metric space and let $\mathcal{F}$ be a finite topologically contractive family of continuous
self-maps of $X$. Defining $\rho(x, y) = \sup_{w \in W} d(w(x), w(y))$ over
$W = \bigcup_{n \ge 0} \mathcal{F}^n$, $\rho$ is a compatible metric on $X$ inducing the same
topology as $d$, and every map in $\mathcal{F}$ is nonexpanding ($1$-Lipschitz) with respect to
$\rho$. -/
theorem lem_common_nonexpanding_metric {X : Type*} [mX : MetricSpace X] [CompactSpace X]
    {ι : Type*} [Finite ι] {f : ι → X → X}
    (hf_cont : ∀ i, Continuous (f i)) (hf_tc : Dynamics.IsTopologicallyContractive f) :
    ∃ (ρ : MetricSpace X),
      (∀ x y : X, @dist X ρ.toDist x y =
        ⨆ w : Σ n : ℕ, Fin n → ι,
          @dist X mX.toDist (Dynamics.evalUnaryWord f w.2 x)
            (Dynamics.evalUnaryWord f w.2 y)) ∧
      ρ.toUniformSpace.toTopologicalSpace = mX.toUniformSpace.toTopologicalSpace ∧
      ∀ i : ι, @LipschitzWith X X ρ.toPseudoEMetricSpace ρ.toPseudoEMetricSpace 1 (f i) :=
  ⟨commonNonexpandingMetric hf_cont hf_tc,
    dist_commonNonexpandingMetric hf_cont hf_tc,
    commonNonexpandingMetric_toTopologicalSpace hf_cont hf_tc,
    lipschitzWith_commonNonexpandingMetric hf_cont hf_tc⟩

end NonexpandingMetric

section CircleAndArcs

private def unitAddCircleToCircleFun (u : UnitAddCircle) : Circle :=
  AddCircle.liftIco 1 0 (fun x ↦ Circle.exp (2 * Real.pi * x)) u

private lemma unitAddCircleToCircleFun_coe (x : ℝ) :
    unitAddCircleToCircleFun (x : UnitAddCircle) = Circle.exp (2 * Real.pi * x) := by
  let y : ℝ := (AddCircle.equivIco (1 : ℝ) 0 (x : UnitAddCircle) : ℝ)
  have hy0 : 0 ≤ y := (AddCircle.equivIco (1 : ℝ) 0 (x : UnitAddCircle)).2.1
  have hy1 : y < 1 := by
    simpa only [zero_add] using (AddCircle.equivIco (1 : ℝ) 0 (x : UnitAddCircle)).2.2
  have hyx : (y : UnitAddCircle) = (x : UnitAddCircle) := AddCircle.coe_equivIco
  rw [← hyx]
  have hlift : unitAddCircleToCircleFun (y : UnitAddCircle) = Circle.exp (2 * Real.pi * y) :=
    AddCircle.liftIco_zero_coe_apply (by simp [hy0, hy1])
  rw [hlift]
  have hmem : y - x ∈ AddSubgroup.zmultiples (1 : ℝ) :=
    QuotientAddGroup.eq_iff_sub_mem.mp hyx
  obtain ⟨k, hk⟩ := AddSubgroup.mem_zmultiples_iff.mp hmem
  have hyk : y = x + (k : ℝ) := by
    have : (k : ℝ) * 1 = y - x := by simpa [zsmul_eq_mul] using hk
    linarith
  rw [hyk, mul_add]
  have hk2pi : 2 * Real.pi * (k : ℝ) = (k : ℤ) • (2 * Real.pi) := by
    simp [zsmul_eq_mul]; ring
  rw [Circle.exp_add, hk2pi, Circle.exp_zsmul, Circle.exp_two_pi, one_zpow, mul_one]

/-- Canonical homeomorphism between `UnitAddCircle = AddCircle (1 : ℝ)` and `Circle`. -/
@[nolint defsWithUnderscore]
def unitAddCircleHomeomorphCircle : UnitAddCircle ≃ₜ Circle := by
  have hg_cont : Continuous unitAddCircleToCircleFun := by
    refine AddCircle.liftIco_zero_continuous ?_ (by fun_prop)
    simp [mul_one, Circle.exp_two_pi]
  have hg_inj : Function.Injective unitAddCircleToCircleFun := by
    intro u v huv
    let x : ℝ := (AddCircle.equivIco (1 : ℝ) 0 u : ℝ)
    let y : ℝ := (AddCircle.equivIco (1 : ℝ) 0 v : ℝ)
    have hx0 : 0 ≤ x := (AddCircle.equivIco (1 : ℝ) 0 u).2.1
    have hx1 : x < 1 := by simpa only [zero_add] using (AddCircle.equivIco (1 : ℝ) 0 u).2.2
    have hy0 : 0 ≤ y := (AddCircle.equivIco (1 : ℝ) 0 v).2.1
    have hy1 : y < 1 := by simpa only [zero_add] using (AddCircle.equivIco (1 : ℝ) 0 v).2.2
    have hxu : (x : UnitAddCircle) = u := AddCircle.coe_equivIco
    have hyv : (y : UnitAddCircle) = v := AddCircle.coe_equivIco
    rw [← hxu, ← hyv, unitAddCircleToCircleFun_coe, unitAddCircleToCircleFun_coe] at huv
    obtain ⟨k, hk⟩ := Circle.exp_eq_exp.mp huv
    have h2pi : (0 : ℝ) < 2 * Real.pi := by positivity
    have hdiff : x - y = (k : ℝ) := by
      apply mul_left_cancel₀ h2pi.ne'
      linarith [show (k : ℝ) * (2 * Real.pi) = 2 * Real.pi * (k : ℝ) by ring]
    have hklt : k < 1 := by exact_mod_cast (show (k : ℝ) < 1 by linarith)
    have hkgt : -1 < k := by exact_mod_cast (show (-1 : ℝ) < (k : ℝ) by linarith)
    have hk0 : k = 0 := by omega
    subst hk0
    simp at hdiff
    have hxeq : x = y := by linarith
    rw [← hxu, ← hyv, hxeq]
  have hg_surj : Function.Surjective unitAddCircleToCircleFun := by
    intro z
    refine ⟨((Complex.arg z / (2 * Real.pi) : ℝ) : UnitAddCircle), ?_⟩
    rw [unitAddCircleToCircleFun_coe]
    have h2pi : (2 * Real.pi : ℝ) ≠ 0 := by positivity
    rw [mul_div_cancel₀ _ h2pi]
    exact Circle.exp_arg z
  exact hg_cont.homeoOfEquivCompactToT2
    (f := Equiv.ofBijective unitAddCircleToCircleFun ⟨hg_inj, hg_surj⟩)

/-- Evaluation of `unitAddCircleHomeomorphCircle` on real representatives. -/
@[simp] theorem unitAddCircleHomeomorphCircle_coe (x : ℝ) :
    unitAddCircleHomeomorphCircle (x : UnitAddCircle) = Circle.exp (2 * Real.pi * x) :=
  unitAddCircleToCircleFun_coe x

/-- A *closed arc* in a topological space $S$ is a subset homeomorphic to $[0, 1]$
(`unitInterval`). -/
@[expose, nolint defsWithUnderscore]
def IsClosedArc (S : Type*) [TopologicalSpace S] (A : Set S) : Prop :=
  Nonempty (A ≃ₜ unitInterval)

/-- Definitional equation for `IsClosedArc`. -/
theorem isClosedArc_def (S : Type*) [TopologicalSpace S] (A : Set S) :
    IsClosedArc S A = Nonempty (A ≃ₜ unitInterval) := rfl

/-- The intrinsic *endpoints* of a subset $A \subseteq S$: points of $A$ whose removal leaves a
connected complement in $A$. For a closed arc $A \simeq_t [0, 1]$, these are precisely the two
boundary points corresponding to $0$ and $1$. -/
@[expose, nolint defsWithUnderscore]
def arcEndpoints {S : Type*} [TopologicalSpace S] (A : Set S) : Set S :=
  {x ∈ A | IsConnected (A \ {x})}

/-- Definitional equation for `arcEndpoints`. -/
theorem arcEndpoints_def {S : Type*} [TopologicalSpace S] (A : Set S) :
    arcEndpoints A = {x ∈ A | IsConnected (A \ {x})} := rfl

/-- Every closed arc is nonempty. -/
theorem IsClosedArc.nonempty {S : Type*} [TopologicalSpace S] {A : Set S}
    (hA : IsClosedArc S A) : A.Nonempty := by
  obtain ⟨e⟩ := hA
  exact ⟨(e.symm 0 : A), (e.symm 0).2⟩

/-- Every closed arc is compact. -/
theorem IsClosedArc.isCompact {S : Type*} [TopologicalSpace S] {A : Set S}
    (hA : IsClosedArc S A) : IsCompact A := by
  obtain ⟨e⟩ := hA
  have : CompactSpace A := e.symm.compactSpace
  exact isCompact_iff_compactSpace.mpr this

/-- Every closed arc is connected. -/
theorem IsClosedArc.isConnected {S : Type*} [TopologicalSpace S] {A : Set S}
    (hA : IsClosedArc S A) : IsConnected A := by
  obtain ⟨e⟩ := hA
  have hconn : ConnectedSpace A :=
    { toNonempty := ⟨e.symm 0⟩
      isPreconnected_univ := by
        rw [← e.symm.surjective.range_eq, ← Set.image_univ]
        exact isPreconnected_univ.image e.symm e.symm.continuous.continuousOn }
  exact isConnected_iff_connectedSpace.mpr hconn

/-- Every closed arc is a continuum. -/
theorem IsClosedArc.isContinuum {S : Type*} [TopologicalSpace S] {A : Set S}
    (hA : IsClosedArc S A) : TopologicalSpace.IsContinuum A :=
  ⟨hA.nonempty, hA.isCompact, hA.isConnected⟩

/-- Every closed arc in a $T_2$ space is closed. -/
theorem IsClosedArc.isClosed {S : Type*} [TopologicalSpace S] [T2Space S] {A : Set S}
    (hA : IsClosedArc S A) : IsClosed A :=
  hA.isCompact.isClosed

/-- Being a closed arc is invariant under ambient homeomorphisms. -/
theorem IsClosedArc.image_homeomorph {S S' : Type*} [TopologicalSpace S] [TopologicalSpace S']
    (e : S ≃ₜ S') {A : Set S} (hA : IsClosedArc S A) : IsClosedArc S' (e '' A) := by
  obtain ⟨φ⟩ := hA
  have hmem_pre : ∀ y : (e '' A), e.symm y.1 ∈ A := by
    rintro ⟨_, x, hx, rfl⟩
    rw [e.symm_apply_apply]
    exact hx
  let ψ : A ≃ₜ (e '' A) :=
    { toFun := fun x ↦ ⟨e x.1, x.1, x.2, rfl⟩
      invFun := fun y ↦ ⟨e.symm y.1, hmem_pre y⟩
      left_inv := fun x ↦ Subtype.ext (e.symm_apply_apply x.1)
      right_inv := fun y ↦ Subtype.ext (e.apply_symm_apply y.1)
      continuous_toFun := (e.continuous.comp continuous_subtype_val).subtype_mk _
      continuous_invFun :=
        (e.symm.continuous.comp continuous_subtype_val).subtype_mk hmem_pre }
  exact ⟨ψ.symm.trans φ⟩

/-- Under an ambient homeomorphism $e : S \simeq_t S'$,
`arcEndpoints (e '' A) = e '' arcEndpoints A`. -/
theorem arcEndpoints_image_homeomorph {S S' : Type*} [TopologicalSpace S] [TopologicalSpace S']
    (e : S ≃ₜ S') (A : Set S) :
    arcEndpoints (e '' A) = e '' arcEndpoints A := by
  ext y
  simp only [arcEndpoints_def, Set.mem_ofPred_eq, Set.mem_image]
  constructor
  · rintro ⟨⟨x, hx, rfl⟩, hconn⟩
    refine ⟨x, ⟨hx, ?_⟩, rfl⟩
    have himg : e '' (A \ {x}) = e '' A \ {e x} := by
      rw [Set.image_sdiff e.injective, Set.image_singleton]
    have hpre : IsPreconnected (A \ {x}) :=
      e.isInducing.isPreconnected_image.mp (himg ▸ hconn.isPreconnected)
    have hne : (A \ {x}).Nonempty := by
      obtain ⟨z, hz⟩ := hconn.nonempty
      rw [← himg] at hz
      obtain ⟨w, hw, _⟩ := hz
      exact ⟨w, hw⟩
    exact ⟨hne, hpre⟩
  · rintro ⟨x, ⟨hx, hconn⟩, rfl⟩
    refine ⟨⟨x, hx, rfl⟩, ?_⟩
    have himg : e '' (A \ {x}) = e '' A \ {e x} := by
      rw [Set.image_sdiff e.injective, Set.image_singleton]
    rw [← himg]
    exact hconn.image e e.continuous.continuousOn

/-- Every closed arc has two distinct endpoints, and for any homeomorphism $e : A \simeq_t [0, 1]$
these are $e^{-1}(0)$ and $e^{-1}(1)$. -/
theorem IsClosedArc.arcEndpoints_eq_pair {S : Type*} [TopologicalSpace S] {A : Set S}
    (e : A ≃ₜ unitInterval) :
    arcEndpoints A = {((e.symm 0 : A) : S), ((e.symm 1 : A) : S)} ∧
      ((e.symm 0 : A) : S) ≠ ((e.symm 1 : A) : S) := by
  have hne : ((e.symm 0 : A) : S) ≠ ((e.symm 1 : A) : S) := by
    intro h
    have h01 : (0 : unitInterval) = 1 := e.symm.injective (Subtype.ext h)
    exact zero_ne_one (congrArg Subtype.val h01)
  refine ⟨?_, hne⟩
  ext x
  simp only [arcEndpoints_def, Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨hx, hconn⟩
    let t : unitInterval := e ⟨x, hx⟩
    by_cases ht0 : t = 0
    · left; exact (congrArg Subtype.val (e.symm_apply_eq.mpr ht0.symm)).symm
    · by_cases ht1 : t = 1
      · right; exact (congrArg Subtype.val (e.symm_apply_eq.mpr ht1.symm)).symm
      · exfalso
        have ht_mem : t ∈ Set.Ioo (0 : unitInterval) 1 :=
          ⟨lt_of_le_of_ne t.2.1 (Ne.symm ht0), lt_of_le_of_ne t.2.2 ht1⟩
        have hcut : (Set.univ : Set unitInterval).IsCutPoint t :=
          (Set.isCutPoint_univ_unitInterval_iff t).mpr ht_mem
        have himg : ((↑) : A → S) '' (e ⁻¹' ((Set.univ : Set unitInterval) \ {t})) = A \ {x} := by
          ext z; constructor
          · rintro ⟨a, ha, rfl⟩
            refine ⟨a.2, fun hzx ↦ ha.2 ?_⟩
            have : a = ⟨x, hx⟩ := Subtype.ext hzx
            simp [t, this]
          · rintro ⟨hz, hzx⟩
            refine ⟨⟨z, hz⟩, ⟨Set.mem_univ _, fun hzt ↦ hzx ?_⟩, rfl⟩
            have : (⟨z, hz⟩ : A) = ⟨x, hx⟩ := e.injective hzt
            exact congrArg Subtype.val this
        have hpre_u : IsPreconnected ((Set.univ : Set unitInterval) \ {t}) := by
          have hpreA : IsPreconnected (e ⁻¹' ((Set.univ : Set unitInterval) \ {t})) :=
            Topology.IsInducing.subtypeVal.isPreconnected_image.mp (himg ▸ hconn.isPreconnected)
          have hsurj : e '' (e ⁻¹' ((Set.univ : Set unitInterval) \ {t})) =
              (Set.univ : Set unitInterval) \ {t} := Set.image_preimage_eq _ e.surjective
          rw [← hsurj]
          exact hpreA.image e e.continuous.continuousOn
        exact hcut.2.2 hpre_u
  · rintro (rfl | rfl)
    · refine ⟨(e.symm 0).2, ?_⟩
      have himg : ((↑) : A → S) '' (e.symm '' ((Set.univ : Set unitInterval) \ {0})) =
          A \ {((e.symm 0 : A) : S)} := by
        ext z; constructor
        · rintro ⟨a, ⟨u, hu, rfl⟩, rfl⟩
          refine ⟨(e.symm u).2, fun h ↦ hu.2 ?_⟩
          exact e.symm.injective (Subtype.ext h)
        · rintro ⟨hz, hzne⟩
          refine ⟨⟨z, hz⟩, ⟨e ⟨z, hz⟩, ⟨Set.mem_univ _, fun h0 ↦ hzne ?_⟩, e.symm_apply_apply _⟩,
            rfl⟩
          have h0' : e.symm (e ⟨z, hz⟩) = e.symm 0 := congrArg e.symm h0
          rw [e.symm_apply_apply] at h0'
          exact congrArg Subtype.val h0'
      rw [← himg]
      have hconn0 : IsConnected ((Set.univ : Set unitInterval) \ {0}) := by
        have hconv : Convex ℝ (Set.Ioc (0 : ℝ) 1) := convex_Ioc 0 1
        have himg0 : ((↑) : unitInterval → ℝ) '' ((Set.univ : Set unitInterval) \ {0}) =
            Set.Ioc (0 : ℝ) 1 := by
          ext r; constructor
          · rintro ⟨u, hu, rfl⟩
            refine ⟨lt_of_le_of_ne u.2.1 (fun h ↦ hu.2 (Subtype.ext h.symm)), u.2.2⟩
          · rintro ⟨hr0, hr1⟩
            exact ⟨⟨r, ⟨hr0.le, hr1⟩⟩, ⟨Set.mem_univ _, fun h ↦ hr0.ne' (congrArg Subtype.val h)⟩,
              rfl⟩
        refine ⟨⟨1, Set.mem_univ _, zero_ne_one.symm⟩, ?_⟩
        exact Topology.IsInducing.subtypeVal.isPreconnected_image.mp (himg0 ▸ hconv.isPreconnected)
      exact (hconn0.image e.symm e.symm.continuous.continuousOn).image _
        continuous_subtype_val.continuousOn
    · refine ⟨(e.symm 1).2, ?_⟩
      have himg : ((↑) : A → S) '' (e.symm '' ((Set.univ : Set unitInterval) \ {1})) =
          A \ {((e.symm 1 : A) : S)} := by
        ext z; constructor
        · rintro ⟨a, ⟨u, hu, rfl⟩, rfl⟩
          refine ⟨(e.symm u).2, fun h ↦ hu.2 ?_⟩
          exact e.symm.injective (Subtype.ext h)
        · rintro ⟨hz, hzne⟩
          refine ⟨⟨z, hz⟩, ⟨e ⟨z, hz⟩, ⟨Set.mem_univ _, fun h1 ↦ hzne ?_⟩, e.symm_apply_apply _⟩,
            rfl⟩
          have h1' : e.symm (e ⟨z, hz⟩) = e.symm 1 := congrArg e.symm h1
          rw [e.symm_apply_apply] at h1'
          exact congrArg Subtype.val h1'
      rw [← himg]
      have hconn1 : IsConnected ((Set.univ : Set unitInterval) \ {1}) := by
        have hconv : Convex ℝ (Set.Ico (0 : ℝ) 1) := convex_Ico 0 1
        have himg1 : ((↑) : unitInterval → ℝ) '' ((Set.univ : Set unitInterval) \ {1}) =
            Set.Ico (0 : ℝ) 1 := by
          ext r; constructor
          · rintro ⟨u, hu, rfl⟩
            refine ⟨u.2.1, lt_of_le_of_ne u.2.2 (fun h ↦ hu.2 (Subtype.ext h))⟩
          · rintro ⟨hr0, hr1⟩
            exact ⟨⟨r, ⟨hr0, hr1.le⟩⟩, ⟨Set.mem_univ _, fun h ↦ hr1.ne (congrArg Subtype.val h)⟩,
              rfl⟩
        refine ⟨⟨0, Set.mem_univ _, zero_ne_one⟩, ?_⟩
        exact Topology.IsInducing.subtypeVal.isPreconnected_image.mp (himg1 ▸ hconv.isPreconnected)
      exact (hconn1.image e.symm e.symm.continuous.continuousOn).image _
        continuous_subtype_val.continuousOn

/-- Every closed arc has two distinct endpoints (`a ≠ b`). -/
theorem IsClosedArc.exists_pair_ne_arcEndpoints {S : Type*} [TopologicalSpace S] {A : Set S}
    (hA : IsClosedArc S A) :
    ∃ a b : S, a ≠ b ∧ arcEndpoints A = {a, b} := by
  obtain ⟨e⟩ := hA
  obtain ⟨heq, hne⟩ := IsClosedArc.arcEndpoints_eq_pair e
  exact ⟨((e.symm 0 : A) : S), ((e.symm 1 : A) : S), hne, heq⟩

/-- Every nondegenerate interval `[a, b]` ($a < b$) in $\mathbb{R}$ is a closed arc with endpoints
`{a, b}`. -/
theorem isClosedArc_Icc {a b : ℝ} (hab : a < b) :
    IsClosedArc ℝ (Set.Icc a b) ∧ arcEndpoints (Set.Icc a b) = {a, b} := by
  have hba : 0 < b - a := sub_pos.mpr hab
  let φ : Set.Icc a b ≃ₜ unitInterval :=
    { toFun := fun x ↦ ⟨(x.1 - a) / (b - a),
        ⟨div_nonneg (sub_nonneg.mpr x.2.1) hba.le,
         (div_le_one hba).mpr (sub_le_sub_right x.2.2 a)⟩⟩
      invFun := fun t ↦ ⟨a + (t : ℝ) * (b - a),
        ⟨by nlinarith [t.2.1], by nlinarith [t.2.2]⟩⟩
      left_inv := fun x ↦ Subtype.ext (by field_simp; ring)
      right_inv := fun t ↦ Subtype.ext (by field_simp; ring)
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  obtain ⟨heq, _⟩ := IsClosedArc.arcEndpoints_eq_pair φ
  refine ⟨⟨φ⟩, ?_⟩
  rw [heq]
  have h0 : ((φ.symm 0 : Set.Icc a b) : ℝ) = a := by simp [φ]
  have h1 : ((φ.symm 1 : Set.Icc a b) : ℝ) = b := by simp [φ]
  rw [h0, h1]

/-- For $a < b$ with $b - a < 2\pi$, `Circle.exp '' Set.Icc a b` is a closed arc in `Circle`
with endpoints `{Circle.exp a, Circle.exp b}`. -/
theorem isClosedArc_circleExp_Icc {a b : ℝ} (hab : a < b) (hab2pi : b - a < 2 * Real.pi) :
    IsClosedArc Circle (Circle.exp '' Set.Icc a b) ∧
      arcEndpoints (Circle.exp '' Set.Icc a b) = {Circle.exp a, Circle.exp b} := by
  have hcomp : CompactSpace (Set.Icc a b) := isCompact_iff_compactSpace.mp isCompact_Icc
  let g : Set.Icc a b → (Circle.exp '' Set.Icc a b) :=
    fun x ↦ ⟨Circle.exp x.1, x.1, x.2, rfl⟩
  have hg_cont : Continuous g := by fun_prop
  have hg_inj : Function.Injective g := by
    intro x y hxy
    have hexp : Circle.exp x.1 = Circle.exp y.1 := congrArg Subtype.val hxy
    obtain ⟨k, hk⟩ := Circle.exp_eq_exp.mp hexp
    have h2pi : (0 : ℝ) < 2 * Real.pi := by positivity
    have hdiff : (x : ℝ) - (y : ℝ) = (k : ℝ) * (2 * Real.pi) := by linarith
    have hklt : (k : ℝ) < 1 := by
      apply lt_of_mul_lt_mul_right _ h2pi.le
      linarith [x.2.2, y.2.1]
    have hkgt : (-1 : ℝ) < (k : ℝ) := by
      apply lt_of_mul_lt_mul_right _ h2pi.le
      linarith [x.2.1, y.2.2]
    have hk1 : k < 1 := by exact_mod_cast hklt
    have hk2 : -1 < k := by exact_mod_cast hkgt
    have hk0 : k = 0 := by omega
    subst hk0
    simp at hdiff
    exact Subtype.ext (by linarith)
  have hg_surj : Function.Surjective g := by
    rintro ⟨_, x, hx, rfl⟩; exact ⟨⟨x, hx⟩, rfl⟩
  let e : Set.Icc a b ≃ₜ (Circle.exp '' Set.Icc a b) :=
    hg_cont.homeoOfEquivCompactToT2 (f := Equiv.ofBijective g ⟨hg_inj, hg_surj⟩)
  obtain ⟨harc_Icc, hend_Icc⟩ := isClosedArc_Icc hab
  obtain ⟨φ⟩ := harc_Icc
  let ψ : (Circle.exp '' Set.Icc a b) ≃ₜ unitInterval := e.symm.trans φ
  obtain ⟨heq, _⟩ := IsClosedArc.arcEndpoints_eq_pair ψ
  obtain ⟨heq', _⟩ := IsClosedArc.arcEndpoints_eq_pair φ
  have h01_set : ({a, b} : Set ℝ) = {((φ.symm 0 : Set.Icc a b) : ℝ),
      ((φ.symm 1 : Set.Icc a b) : ℝ)} := hend_Icc.symm.trans heq'
  have ha_mem : a ∈ ({((φ.symm 0 : Set.Icc a b) : ℝ),
      ((φ.symm 1 : Set.Icc a b) : ℝ)} : Set ℝ) := h01_set ▸ Or.inl rfl
  have hb_mem : b ∈ ({((φ.symm 0 : Set.Icc a b) : ℝ),
      ((φ.symm 1 : Set.Icc a b) : ℝ)} : Set ℝ) := h01_set ▸ Or.inr rfl
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ha_mem hb_mem
  have hpair_img :
      ({Circle.exp ((φ.symm 0 : Set.Icc a b) : ℝ),
        Circle.exp ((φ.symm 1 : Set.Icc a b) : ℝ)} : Set Circle) =
      {Circle.exp a, Circle.exp b} := by
    rcases ha_mem with ha0 | ha1 <;> rcases hb_mem with hb0 | hb1
    · exfalso; exact hab.ne (ha0.trans hb0.symm)
    · rw [← ha0, ← hb1]
    · rw [← ha1, ← hb0, Set.pair_comm]
    · exfalso; exact hab.ne (ha1.trans hb1.symm)
  refine ⟨⟨ψ⟩, ?_⟩
  rw [heq, ← hpair_img]
  rfl

/-- **Subcontinuum classification on a circle** (Section 4, `lines 334--335`): every subcontinuum
$K$ of a space $S$ homeomorphic to the circle is a singleton, a closed arc, or $S$ itself. -/
theorem subcontinuum_trichotomy {S : Type*} [TopologicalSpace S] (e : S ≃ₜ Circle)
    {K : Set S} (hK : TopologicalSpace.IsContinuum K) :
    K.Subsingleton ∨ IsClosedArc S K ∨ K = Set.univ := by
  have hK' : TopologicalSpace.IsContinuum (e '' K) := hK.image e.continuous.continuousOn
  by_cases huniv : e '' K = Set.univ
  · right; right
    ext x
    constructor
    · intro _; exact Set.mem_univ x
    · intro _
      have : e x ∈ e '' K := huniv.symm ▸ Set.mem_univ (e x)
      obtain ⟨y, _, hyx⟩ := this
      rwa [← e.injective hyx]
  · obtain ⟨a, b, hab, hab2pi, heq⟩ :=
      TauCeti.exists_eq_circleExp_image_Icc hK'.isClosed hK'.isPreconnected hK'.nonempty huniv
    rcases eq_or_lt_of_le hab with rfl | hlt
    · left
      intro x hx y hy
      have hx' : e x ∈ Circle.exp '' Set.Icc a a := heq ▸ ⟨x, hx, rfl⟩
      have hy' : e y ∈ Circle.exp '' Set.Icc a a := heq ▸ ⟨y, hy, rfl⟩
      simp only [Set.Icc_self, Set.image_singleton, Set.mem_singleton_iff] at hx' hy'
      exact e.injective (hx'.trans hy'.symm)
    · right; left
      obtain ⟨harc, _⟩ := isClosedArc_circleExp_Icc hlt hab2pi
      rw [← heq] at harc
      have hpre : e.symm '' (e '' K) = K := by
        ext x
        simp [e.symm_apply_apply]
      rw [← hpre]
      exact harc.image_homeomorph e.symm

end CircleAndArcs

section CoveringNumbers

/-- An *$\varepsilon$-cover* of a subset $K \subseteq S$ is a finite family $\mathcal{C}$ of
connected subsets of $S$, each of diameter at most $\varepsilon$, whose union contains $K$. -/
@[expose, nolint defsWithUnderscore]
def IsEpsCover {S : Type*} [PseudoMetricSpace S] (ε : ℝ) (K : Set S)
    (C : Finset (Set S)) : Prop :=
  (∀ c ∈ C, IsConnected c ∧ Metric.diam c ≤ ε) ∧ K ⊆ ⋃ c ∈ C, c

/-- Definitional equation for `IsEpsCover`. -/
theorem isEpsCover_def {S : Type*} [PseudoMetricSpace S] (ε : ℝ) (K : Set S) (C : Finset (Set S)) :
    IsEpsCover ε K C =
      ((∀ c ∈ C, IsConnected c ∧ Metric.diam c ≤ ε) ∧ K ⊆ ⋃ c ∈ C, c) := rfl

private lemma exists_isEpsCover_univ_of_circle {S : Type*} [MetricSpace S]
    (e : S ≃ₜ Circle) {ε : ℝ} (hε : 0 < ε) :
    ∃ C : Finset (Set S), IsEpsCover ε Set.univ C := by
  let γ : unitInterval → S := fun t ↦ e.symm (Circle.exp (2 * Real.pi * (t : ℝ)))
  have hγ_cont : Continuous γ := by fun_prop
  have hγ_surj : Function.Surjective γ := by
    intro x
    let θ := Complex.arg (e x)
    let t : ℝ := if 0 ≤ θ then θ / (2 * Real.pi) else (θ + 2 * Real.pi) / (2 * Real.pi)
    have harg1 : -Real.pi < θ := Complex.neg_pi_lt_arg (e x)
    have harg2 : θ ≤ Real.pi := Complex.arg_le_pi (e x)
    have h2pi : (0 : ℝ) < 2 * Real.pi := by positivity
    have ht0 : 0 ≤ t := by
      dsimp [t]
      split_ifs with h0
      · exact div_nonneg h0 h2pi.le
      · exact div_nonneg (by linarith) h2pi.le
    have ht1 : t ≤ 1 := by
      dsimp [t]
      split_ifs with h0
      · rw [div_le_one h2pi]; linarith
      · rw [div_le_one h2pi]; linarith
    refine ⟨⟨t, ⟨ht0, ht1⟩⟩, ?_⟩
    dsimp [γ, t]
    split_ifs with h0
    · rw [mul_div_cancel₀ _ h2pi.ne']
      exact congrArg e.symm (Circle.exp_arg (e x)) |>.trans (e.symm_apply_apply x)
    · rw [mul_div_cancel₀ _ h2pi.ne', Circle.exp_add, Circle.exp_two_pi, mul_one]
      exact congrArg e.symm (Circle.exp_arg (e x)) |>.trans (e.symm_apply_apply x)
  have huc : UniformContinuous γ := CompactSpace.uniformContinuous_of_continuous hγ_cont
  obtain ⟨δ, hδ, hdist⟩ := Metric.uniformContinuous_iff.mp huc ε hε
  obtain ⟨M, hM⟩ := exists_nat_gt (1 / δ)
  let N : ℕ := max M 1
  have hN_pos : 0 < N := lt_of_lt_of_le Nat.zero_lt_one (le_max_right M 1)
  have hN_real : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN_pos
  have hMN : (M : ℝ) ≤ (N : ℝ) := by exact_mod_cast le_max_left M 1
  have hN_inv : 1 / (N : ℝ) < δ := by
    rw [div_lt_iff₀ hN_real]
    have h1 : 1 < (M : ℝ) * δ := (div_lt_iff₀ hδ).mp hM
    nlinarith
  let seg : Fin N → Set S := fun k ↦
    γ '' {t : unitInterval | (t : ℝ) ∈ Set.Icc ((k : ℝ) / (N : ℝ)) (((k : ℝ) + 1) / (N : ℝ))}
  refine ⟨Finset.univ.image seg, ?_, ?_⟩
  · intro c hc
    obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hc
    have hsub_ne : {t : unitInterval |
        (t : ℝ) ∈ Set.Icc ((k : ℝ) / (N : ℝ)) (((k : ℝ) + 1) / (N : ℝ))}.Nonempty := by
      have hk0 : (0 : ℝ) ≤ (k : ℝ) / (N : ℝ) := div_nonneg (Nat.cast_nonneg k) hN_real.le
      have hk1 : (k : ℝ) / (N : ℝ) ≤ 1 := by
        rw [div_le_one hN_real]
        have : (k : ℕ) ≤ N := k.2.le
        exact_mod_cast this
      exact ⟨⟨(k : ℝ) / (N : ℝ), ⟨hk0, hk1⟩⟩, Set.left_mem_Icc.mpr
        (div_le_div_of_nonneg_right (by linarith) hN_real.le)⟩
    have hsub_pre : IsPreconnected {t : unitInterval |
        (t : ℝ) ∈ Set.Icc ((k : ℝ) / (N : ℝ)) (((k : ℝ) + 1) / (N : ℝ))} := by
      refine Topology.IsInducing.subtypeVal.isPreconnected_image.mp ?_
      have himg : ((↑) : unitInterval → ℝ) '' {t : unitInterval |
          (t : ℝ) ∈ Set.Icc ((k : ℝ) / (N : ℝ)) (((k : ℝ) + 1) / (N : ℝ))} =
          Set.Icc (0 : ℝ) 1 ∩ Set.Icc ((k : ℝ) / (N : ℝ)) (((k : ℝ) + 1) / (N : ℝ)) := by
        ext r; constructor
        · rintro ⟨t, ht, rfl⟩; exact ⟨t.2, ht⟩
        · rintro ⟨hr01, hr⟩; exact ⟨⟨r, hr01⟩, hr, rfl⟩
      rw [himg]
      exact ((convex_Icc 0 1).inter (convex_Icc _ _)).isPreconnected
    have hconn_seg : IsConnected (seg k) :=
      IsConnected.image ⟨hsub_ne, hsub_pre⟩ γ hγ_cont.continuousOn
    refine ⟨hconn_seg, ?_⟩
    refine Metric.diam_le_of_forall_dist_le hε.le ?_
    rintro _ ⟨t₁, ht₁, rfl⟩ _ ⟨t₂, ht₂, rfl⟩
    have htdist : dist t₁ t₂ < δ := by
      rw [Subtype.dist_eq, Real.dist_eq, abs_lt]
      have hdiff1 : (t₁ : ℝ) - (t₂ : ℝ) ≤ 1 / (N : ℝ) := by
        have := ht₁.2; have := ht₂.1
        have heq : (((k : ℝ) + 1) / (N : ℝ)) - (k : ℝ) / (N : ℝ) = 1 / (N : ℝ) := by ring
        linarith
      have hdiff2 : (t₂ : ℝ) - (t₁ : ℝ) ≤ 1 / (N : ℝ) := by
        have := ht₂.2; have := ht₁.1
        have heq : (((k : ℝ) + 1) / (N : ℝ)) - (k : ℝ) / (N : ℝ) = 1 / (N : ℝ) := by ring
        linarith
      exact ⟨by linarith, by linarith⟩
    exact le_of_lt (hdist htdist)
  · intro x _
    obtain ⟨t, rfl⟩ := hγ_surj x
    have ht_nonneg : 0 ≤ (t : ℝ) * (N : ℝ) := mul_nonneg t.2.1 hN_real.le
    by_cases ht1_eq : (t : ℝ) = 1
    · let kLast : Fin N := ⟨N - 1, Nat.sub_lt hN_pos Nat.zero_lt_one⟩
      refine Set.mem_iUnion.mpr ⟨seg kLast,
        Set.mem_iUnion.mpr ⟨Finset.mem_image_of_mem _ (Finset.mem_univ kLast), ?_⟩⟩
      refine ⟨t, ⟨?_, ?_⟩, rfl⟩
      · rw [div_le_iff₀ hN_real, ht1_eq, one_mul]
        have : (N - 1 : ℕ) ≤ N := Nat.sub_le N 1
        exact_mod_cast this
      · rw [le_div_iff₀ hN_real, ht1_eq, one_mul]
        have hcast : ((N - 1 : ℕ) : ℝ) + 1 = (N : ℝ) := by
          have : (N - 1) + 1 = N := Nat.sub_add_cancel hN_pos
          exact_mod_cast this
        linarith
    · have ht_lt1 : (t : ℝ) < 1 := lt_of_le_of_ne t.2.2 ht1_eq
      have ht_lt : (t : ℝ) * (N : ℝ) < (N : ℝ) := by nlinarith
      let k0 : ℕ := Nat.floor ((t : ℝ) * (N : ℝ))
      have hk0_lt : k0 < N := (Nat.floor_lt ht_nonneg).mpr (by exact_mod_cast ht_lt)
      let k : Fin N := ⟨k0, hk0_lt⟩
      refine Set.mem_iUnion.mpr ⟨seg k,
        Set.mem_iUnion.mpr ⟨Finset.mem_image_of_mem _ (Finset.mem_univ k), ?_⟩⟩
      refine ⟨t, ⟨?_, ?_⟩, rfl⟩
      · rw [div_le_iff₀ hN_real]
        exact Nat.floor_le ht_nonneg
      · rw [le_div_iff₀ hN_real]
        have hlt_succ : (t : ℝ) * (N : ℝ) < (k0 : ℝ) + 1 := Nat.lt_floor_add_one _
        linarith

private lemma exists_coveringNumber_witness {S : Type*} [MetricSpace S]
    (e : S ≃ₜ Circle) {ε : ℝ} (hε : 0 < ε) (K : Set S) :
    ∃ n : ℕ, ∃ C : Finset (Set S), C.card = n ∧ IsEpsCover ε K C := by
  obtain ⟨C, hC⟩ := exists_isEpsCover_univ_of_circle e hε
  exact ⟨C.card, C, rfl, hC.1, (Set.subset_univ K).trans hC.2⟩

/-- The *covering number* $N_\varepsilon(K)$ (Section 4): the minimum cardinality of a finite
family of connected subsets of $S$ of diameter at most $\varepsilon$ covering $K$ (and $0$ when
$\varepsilon \le 0$ or $S$ is not homeomorphic to `Circle`). -/
@[nolint defsWithUnderscore]
noncomputable def coveringNumber {S : Type*} [MetricSpace S] (ε : ℝ) (K : Set S) : ℕ :=
  @dite _ (CompactSpace S ∧ Nonempty (S ≃ₜ Circle) ∧ 0 < ε) (Classical.propDecidable _)
    (fun h ↦
      @Nat.find (fun n ↦ ∃ C : Finset (Set S), C.card = n ∧ IsEpsCover ε K C)
        (Classical.decPred _)
        (exists_coveringNumber_witness (Classical.choice h.2.1) h.2.2 K))
    (fun _ ↦ 0)

/-- Any $\varepsilon$-cover $\mathcal{C}$ of $K$ satisfies $N_\varepsilon(K) \le |\mathcal{C}|$. -/
theorem coveringNumber_le_card {S : Type*} [MetricSpace S] [CompactSpace S]
    (e : S ≃ₜ Circle) {ε : ℝ} (hε : 0 < ε) {K : Set S} {C : Finset (Set S)}
    (hC : IsEpsCover ε K C) :
    coveringNumber ε K ≤ C.card := by
  classical
  have hcond : CompactSpace S ∧ Nonempty (S ≃ₜ Circle) ∧ 0 < ε := ⟨inferInstance, ⟨e⟩, hε⟩
  dsimp [coveringNumber]
  rw [dite_eq_left hcond]
  exact Nat.find_min' _ ⟨C, rfl, hC⟩

/-- Existence of an optimal $\varepsilon$-cover of $K$ of cardinality $N_\varepsilon(K)$. -/
theorem exists_isEpsCover_card_eq_coveringNumber {S : Type*} [MetricSpace S] [CompactSpace S]
    (e : S ≃ₜ Circle) {ε : ℝ} (hε : 0 < ε) (K : Set S) :
    ∃ C : Finset (Set S), C.card = coveringNumber ε K ∧ IsEpsCover ε K C := by
  classical
  have hcond : CompactSpace S ∧ Nonempty (S ≃ₜ Circle) ∧ 0 < ε := ⟨inferInstance, ⟨e⟩, hε⟩
  dsimp [coveringNumber]
  rw [dite_eq_left hcond]
  exact Nat.find_spec (exists_coveringNumber_witness (Classical.choice hcond.2.1) hcond.2.2 K)

/-- Existence of an optimal $\varepsilon$-cover of $K$ consisting of **closed** connected subsets
of $S$ (Section 4, `lines 347--348`). -/
theorem exists_closed_isEpsCover_card_eq_coveringNumber {S : Type*} [MetricSpace S]
    [CompactSpace S] (e : S ≃ₜ Circle) {ε : ℝ} (hε : 0 < ε) (K : Set S) :
    ∃ C : Finset (Set S), C.card = coveringNumber ε K ∧
      (∀ c ∈ C, IsClosed c) ∧ IsEpsCover ε K C := by
  classical
  obtain ⟨C₀, hcard₀, hcov₀⟩ := exists_isEpsCover_card_eq_coveringNumber e hε K
  let C : Finset (Set S) := C₀.image closure
  have hcov : IsEpsCover ε K C := by
    refine ⟨?_, ?_⟩
    · intro c hc
      obtain ⟨c₀, hc₀, rfl⟩ := Finset.mem_image.mp hc
      refine ⟨(hcov₀.1 c₀ hc₀).1.closure, ?_⟩
      rw [Metric.diam_closure]
      exact (hcov₀.1 c₀ hc₀).2
    · intro x hx
      obtain ⟨c₀, hc₀, hxc₀⟩ := Set.mem_iUnion₂.mp (hcov₀.2 hx)
      exact Set.mem_iUnion₂.mpr
        ⟨closure c₀, Finset.mem_image_of_mem closure hc₀, subset_closure hxc₀⟩
  have hle : coveringNumber ε K ≤ C.card := coveringNumber_le_card e hε hcov
  have hge : C.card ≤ C₀.card := Finset.card_image_le
  refine ⟨C, by omega, ?_, hcov⟩
  intro c hc
  obtain ⟨c₀, _, rfl⟩ := Finset.mem_image.mp hc
  exact isClosed_closure

/-- Every nonempty subset has covering number at least $1$. -/
theorem coveringNumber_pos_of_nonempty {S : Type*} [MetricSpace S] [CompactSpace S]
    (e : S ≃ₜ Circle) {ε : ℝ} (hε : 0 < ε) {K : Set S} (hK : K.Nonempty) :
    1 ≤ coveringNumber ε K := by
  obtain ⟨C, hcard, hcov⟩ := exists_isEpsCover_card_eq_coveringNumber e hε K
  by_contra h0
  have hcard0 : C.card = 0 := by omega
  have hCempty : C = ∅ := Finset.card_eq_zero.mp hcard0
  obtain ⟨x, hx⟩ := hK
  have hmem := hcov.2 hx
  rw [hCempty] at hmem
  simp at hmem

/-- Every singleton $\{x\} \subseteq S$ has $N_\varepsilon(\{x\}) = 1$ (Section 4, `line 345`). -/
theorem coveringNumber_singleton {S : Type*} [MetricSpace S] [CompactSpace S]
    (e : S ≃ₜ Circle) {ε : ℝ} (hε : 0 < ε) (x : S) :
    coveringNumber ε ({x} : Set S) = 1 := by
  refine le_antisymm ?_ (coveringNumber_pos_of_nonempty e hε (Set.singleton_nonempty x))
  have hcov : IsEpsCover ε ({x} : Set S) {{x}} := by
    refine ⟨?_, ?_⟩
    · intro c hc
      rw [Finset.mem_singleton] at hc
      subst hc
      exact ⟨isConnected_singleton, by simp [hε.le]⟩
    · intro y hy
      rw [Set.mem_singleton_iff] at hy
      subst hy
      simp
  simpa using coveringNumber_le_card e hε hcov

/-- Monotonicity of the covering number: $K_1 \subseteq K_2 \implies N_\varepsilon(K_1) \le
N_\varepsilon(K_2)$. -/
theorem coveringNumber_mono {S : Type*} [MetricSpace S] [CompactSpace S]
    (e : S ≃ₜ Circle) {ε : ℝ} (hε : 0 < ε) {K₁ K₂ : Set S} (hsub : K₁ ⊆ K₂) :
    coveringNumber ε K₁ ≤ coveringNumber ε K₂ := by
  obtain ⟨C, hcard, hcov⟩ := exists_isEpsCover_card_eq_coveringNumber e hε K₂
  rw [← hcard]
  exact coveringNumber_le_card e hε ⟨hcov.1, hsub.trans hcov.2⟩

/-- Binary subadditivity of the covering number. -/
theorem coveringNumber_union_le {S : Type*} [MetricSpace S] [CompactSpace S]
    (e : S ≃ₜ Circle) {ε : ℝ} (hε : 0 < ε) (K₁ K₂ : Set S) :
    coveringNumber ε (K₁ ∪ K₂) ≤ coveringNumber ε K₁ + coveringNumber ε K₂ := by
  classical
  obtain ⟨C₁, hcard₁, hcov₁⟩ := exists_isEpsCover_card_eq_coveringNumber e hε K₁
  obtain ⟨C₂, hcard₂, hcov₂⟩ := exists_isEpsCover_card_eq_coveringNumber e hε K₂
  have hcov : IsEpsCover ε (K₁ ∪ K₂) (C₁ ∪ C₂) := by
    refine ⟨?_, ?_⟩
    · intro c hc
      rcases Finset.mem_union.mp hc with h1 | h2
      · exact hcov₁.1 c h1
      · exact hcov₂.1 c h2
    · rintro x (hx1 | hx2)
      · obtain ⟨c, hc, hxc⟩ := Set.mem_iUnion₂.mp (hcov₁.2 hx1)
        exact Set.mem_iUnion₂.mpr ⟨c, Finset.mem_union_left C₂ hc, hxc⟩
      · obtain ⟨c, hc, hxc⟩ := Set.mem_iUnion₂.mp (hcov₂.2 hx2)
        exact Set.mem_iUnion₂.mpr ⟨c, Finset.mem_union_right C₁ hc, hxc⟩
  calc coveringNumber ε (K₁ ∪ K₂) ≤ (C₁ ∪ C₂).card := coveringNumber_le_card e hε hcov
    _ ≤ C₁.card + C₂.card := Finset.card_union_le C₁ C₂
    _ = coveringNumber ε K₁ + coveringNumber ε K₂ := by rw [hcard₁, hcard₂]

/-- **Lemma 4.1**: If $\varepsilon > 0$ and $K \subseteq \bigcup_{i \in s}
K_i$, then $N_\varepsilon(K) \le \sum_{i \in s} N_\varepsilon(K_i)$. -/
theorem coveringNumber_biUnion_le {S : Type*} [MetricSpace S] [CompactSpace S]
    (e : S ≃ₜ Circle) {ε : ℝ} (hε : 0 < ε) {ι : Type*} (s : Finset ι) (K : ι → Set S)
    {K₀ : Set S} (hsub : K₀ ⊆ ⋃ i ∈ s, K i) :
    coveringNumber ε K₀ ≤ ∑ i ∈ s, coveringNumber ε (K i) := by
  classical
  refine le_trans (coveringNumber_mono e hε hsub) ?_
  clear hsub
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.notMem_empty, Set.iUnion_of_empty, Set.iUnion_empty, Finset.sum_empty]
    have hemp : IsEpsCover ε (∅ : Set S) ∅ := ⟨by simp, by simp⟩
    simpa using coveringNumber_le_card e hε hemp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha]
    have hunion : (⋃ i ∈ insert a s, K i) = K a ∪ ⋃ i ∈ s, K i := by
      ext x; simp
    rw [hunion]
    exact (coveringNumber_union_le e hε _ _).trans (Nat.add_le_add_left ih _)

/-- **Lemma 4.2**: If $h : S \to S$ is nonexpanding (`LipschitzWith 1 h`)
and $\varepsilon > 0$, then $N_\varepsilon(h(K)) \le N_\varepsilon(K)$ for every $K \subseteq S$. -/
theorem coveringNumber_image_le_of_lipschitzWith_one {S : Type*} [MetricSpace S] [CompactSpace S]
    (e : S ≃ₜ Circle) {ε : ℝ} (hε : 0 < ε) {h : S → S} (hh : LipschitzWith 1 h) (K : Set S) :
    coveringNumber ε (h '' K) ≤ coveringNumber ε K := by
  classical
  obtain ⟨C, hcard, hcov⟩ := exists_isEpsCover_card_eq_coveringNumber e hε K
  let C' : Finset (Set S) := C.image (Set.image h)
  have hcov' : IsEpsCover ε (h '' K) C' := by
    refine ⟨?_, ?_⟩
    · intro c' hc'
      obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp hc'
      refine ⟨(hcov.1 c hc).1.image h hh.continuous.continuousOn, ?_⟩
      have hdiam : Metric.diam (h '' c) ≤ (1 : ℝ≥0) * Metric.diam c := by
        refine Metric.diam_le_of_forall_dist_le (mul_nonneg zero_le_one Metric.diam_nonneg) ?_
        rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
        exact (hh.dist_le_mul x y).trans
          (mul_le_mul_of_nonneg_left (Metric.dist_le_diam_of_mem
            Metric.isBounded_of_compactSpace hx hy) zero_le_one)
      rw [NNReal.coe_one, one_mul] at hdiam
      exact hdiam.trans (hcov.1 c hc).2
    · rintro _ ⟨x, hx, rfl⟩
      obtain ⟨c, hc, hxc⟩ := Set.mem_iUnion₂.mp (hcov.2 hx)
      exact Set.mem_iUnion₂.mpr ⟨h '' c, Finset.mem_image_of_mem _ hc, ⟨x, hxc, rfl⟩⟩
  calc coveringNumber ε (h '' K) ≤ C'.card := coveringNumber_le_card e hε hcov'
    _ ≤ C.card := Finset.card_image_le
    _ = coveringNumber ε K := hcard

private def reachableCoverSet {S : Type*} (C : Finset (Set S)) (a : S) : ℕ → Set (Set S)
  | 0 => {c | c ∈ C ∧ a ∈ c}
  | k + 1 =>
      reachableCoverSet C a k ∪
        {c | c ∈ C ∧ ∃ c' ∈ reachableCoverSet C a k, (c ∩ c').Nonempty}

private lemma reachableCoverSet_subset {S : Type*} (C : Finset (Set S)) (a : S) :
    ∀ k : ℕ, reachableCoverSet C a k ⊆ (C : Set (Set S))
  | 0 => fun _ hc ↦ hc.1
  | k + 1 => fun _ hc ↦ hc.elim (reachableCoverSet_subset C a k ·) (fun h ↦ h.1)

private lemma reachableCoverSet_mono {S : Type*} (C : Finset (Set S)) (a : S) (k : ℕ) :
    reachableCoverSet C a k ⊆ reachableCoverSet C a (k + 1) :=
  fun _ hc ↦ Or.inl hc

private lemma dist_le_of_mem_reachableCoverSet {S : Type*} [PseudoMetricSpace S] [CompactSpace S]
    {ε : ℝ} (hε : 0 < ε) {C : Finset (Set S)} (hdiam : ∀ c ∈ C, Metric.diam c ≤ ε) (a : S) :
    ∀ (k : ℕ) {c : Set S}, c ∈ reachableCoverSet C a k → ∀ y ∈ c,
      dist a y ≤ ((k + 1 : ℕ) : ℝ) * ε
  | 0, c, hc, y, hy => by
    calc dist a y ≤ Metric.diam c :=
          Metric.dist_le_diam_of_mem Metric.isBounded_of_compactSpace hc.2 hy
      _ ≤ ε := hdiam c hc.1
      _ = ((0 + 1 : ℕ) : ℝ) * ε := by simp
  | k + 1, c, hc, y, hy => by
    rcases hc with hk | ⟨hcC, c', hc'R, z, hzc, hzc'⟩
    · have ih := dist_le_of_mem_reachableCoverSet hε hdiam a k hk y hy
      have hk_le : ((k + 1 : ℕ) : ℝ) * ε ≤ ((k + 2 : ℕ) : ℝ) * ε := by
        push_cast; nlinarith
      exact ih.trans hk_le
    · have haz : dist a z ≤ ((k + 1 : ℕ) : ℝ) * ε :=
        dist_le_of_mem_reachableCoverSet hε hdiam a k hc'R z hzc'
      have hzy : dist z y ≤ ε :=
        (Metric.dist_le_diam_of_mem Metric.isBounded_of_compactSpace hzc hy).trans (hdiam c hcC)
      calc dist a y ≤ dist a z + dist z y := dist_triangle a z y
        _ ≤ ((k + 1 : ℕ) : ℝ) * ε + ε := add_le_add haz hzy
        _ = ((k + 2 : ℕ) : ℝ) * ε := by push_cast; ring

private lemma reachableCoverSet_stabilizes {S : Type*}
    (C : Finset (Set S)) (a : S) (hne : (reachableCoverSet C a 0).Nonempty) :
    reachableCoverSet C a C.card = reachableCoverSet C a (C.card - 1) := by
  classical
  let Rfin : ℕ → Finset (Set S) := fun k ↦ C.filter (fun c ↦ c ∈ reachableCoverSet C a k)
  have hmem_Rfin : ∀ k c, c ∈ Rfin k ↔ c ∈ reachableCoverSet C a k := by
    intro k c
    simp only [Rfin, Finset.mem_filter]
    exact ⟨fun h ↦ h.2, fun h ↦ ⟨reachableCoverSet_subset C a k h, h⟩⟩
  by_contra hdiff
  have hstrict : ∀ k ≤ C.card - 1, Rfin k ⊂ Rfin (k + 1) := by
    intro k hk
    refine ⟨fun c hc ↦ (hmem_Rfin _ _).mpr
      (reachableCoverSet_mono C a k ((hmem_Rfin _ _).mp hc)), ?_⟩
    intro hrev
    have heq_set : reachableCoverSet C a (k + 1) = reachableCoverSet C a k := by
      ext c
      rw [← hmem_Rfin, ← hmem_Rfin]
      exact ⟨fun h ↦ hrev h, fun h ↦ (hmem_Rfin _ _).mpr
        (reachableCoverSet_mono C a k ((hmem_Rfin _ _).mp h))⟩
    have hconst : ∀ m : ℕ, reachableCoverSet C a (k + m) = reachableCoverSet C a k := by
      intro m
      induction m with
      | zero => simp
      | succ m ihm =>
        have hstep : reachableCoverSet C a (k + (m + 1)) =
            reachableCoverSet C a (k + m) ∪
              {c | c ∈ C ∧ ∃ c' ∈ reachableCoverSet C a (k + m), (c ∩ c').Nonempty} := rfl
        rw [hstep, ihm]
        exact heq_set
    have h1 : reachableCoverSet C a C.card = reachableCoverSet C a k := by
      have hm : k + (C.card - k) = C.card := by omega
      rw [← hm, hconst]
    have h2 : reachableCoverSet C a (C.card - 1) = reachableCoverSet C a k := by
      have hm : k + (C.card - 1 - k) = C.card - 1 := by omega
      rw [← hm, hconst]
    exact hdiff (h1.trans h2.symm)
  have hcard_growth : ∀ k ≤ C.card, k + 1 ≤ (Rfin k).card := by
    intro k
    induction k with
    | zero =>
      intro _
      obtain ⟨c, hc⟩ := hne
      exact Finset.card_pos.mpr ⟨c, (hmem_Rfin 0 c).mpr hc⟩
    | succ k ih =>
      intro hk
      have hlt := Finset.card_lt_card (hstrict k (by omega))
      have ih' := ih (by omega)
      omega
  obtain ⟨c₀, hc₀⟩ := hne
  have hpos : 1 ≤ C.card := Finset.card_pos.mpr ⟨c₀, reachableCoverSet_subset C a 0 hc₀⟩
  have hbig := hcard_growth C.card le_rfl
  have hle : (Rfin C.card).card ≤ C.card := Finset.card_filter_le _ _
  omega

/-- **Lemma 4.4**: If $L \subseteq S$ is a closed arc with endpoints $a, b$,
then $\rho(a, b) \le \varepsilon N_\varepsilon(L)$ for every $\varepsilon > 0$. -/
theorem dist_le_mul_coveringNumber_of_isClosedArc {S : Type*} [MetricSpace S] [CompactSpace S]
    (e : S ≃ₜ Circle) {ε : ℝ} (hε : 0 < ε) {L : Set S} (hL : IsClosedArc S L)
    {a b : S} (ha : a ∈ arcEndpoints L) (hb : b ∈ arcEndpoints L) :
    dist a b ≤ ε * (coveringNumber ε L : ℝ) := by
  classical
  obtain ⟨C, hcard, hclosed, hcov⟩ := exists_closed_isEpsCover_card_eq_coveringNumber e hε L
  have haL : a ∈ L := ha.1
  have hbL : b ∈ L := hb.1
  have hne0 : (reachableCoverSet C a 0).Nonempty := by
    obtain ⟨c, hc, hac⟩ := Set.mem_iUnion₂.mp (hcov.2 haL)
    exact ⟨c, hc, hac⟩
  have hstab := reachableCoverSet_stabilizes C a hne0
  let R : Finset (Set S) := C.filter (fun c ↦ c ∈ reachableCoverSet C a C.card)
  let U : Set S := L ∩ ⋃ c ∈ R, c
  let V : Set S := L ∩ ⋃ c ∈ C \ R, c
  have hU_closed : IsClosed U :=
    hL.isClosed.inter (R.finite_toSet.isClosed_biUnion fun c hc ↦
      hclosed c (Finset.mem_of_mem_filter c hc))
  have hV_closed : IsClosed V :=
    hL.isClosed.inter ((C \ R).finite_toSet.isClosed_biUnion fun c hc ↦
      hclosed c (Finset.sdiff_subset hc))
  have hUV_union : U ∪ V = L := by
    ext x
    simp only [U, V, Set.mem_union, Set.mem_inter_iff, Set.mem_iUnion, exists_prop]
    constructor
    · rintro (⟨hx, _⟩ | ⟨hx, _⟩) <;> exact hx
    · intro hx
      obtain ⟨c, hc, hxc⟩ := Set.mem_iUnion₂.mp (hcov.2 hx)
      by_cases hcR : c ∈ R
      · exact Or.inl ⟨hx, c, hcR, hxc⟩
      · exact Or.inr ⟨hx, c, Finset.mem_sdiff.mpr ⟨hc, hcR⟩, hxc⟩
  have hUV_disj : Disjoint U V := by
    rw [Set.disjoint_left]
    rintro x ⟨_, hU'⟩ ⟨_, hV'⟩
    obtain ⟨c', hc'R, hxc'⟩ := Set.mem_iUnion₂.mp hU'
    obtain ⟨c, hc_sdiff, hxc⟩ := Set.mem_iUnion₂.mp hV'
    obtain ⟨hcC, hc_not_R⟩ := Finset.mem_sdiff.mp hc_sdiff
    have hc'Set : c' ∈ reachableCoverSet C a C.card := (Finset.mem_filter.mp hc'R).2
    have hc_next : c ∈ reachableCoverSet C a (C.card + 1) :=
      Or.inr ⟨hcC, c', hc'Set, ⟨x, hxc, hxc'⟩⟩
    have hpos : 1 ≤ C.card := Finset.card_pos.mpr
      ⟨c', reachableCoverSet_subset C a C.card hc'Set⟩
    have hsucc : C.card - 1 + 1 = C.card := by omega
    have hstab2 : reachableCoverSet C a (C.card + 1) = reachableCoverSet C a C.card := by
      have h1 : reachableCoverSet C a (C.card + 1) =
          reachableCoverSet C a C.card ∪
            {d | d ∈ C ∧ ∃ d' ∈ reachableCoverSet C a C.card, (d ∩ d').Nonempty} := rfl
      have h2 : reachableCoverSet C a C.card =
          reachableCoverSet C a (C.card - 1) ∪
            {d | d ∈ C ∧ ∃ d' ∈ reachableCoverSet C a (C.card - 1), (d ∩ d').Nonempty} := by
        rw [← hsucc]; rfl
      rw [h1]
      nth_rw 1 [hstab]
      nth_rw 1 [hstab]
      exact h2.symm
    exact hc_not_R (Finset.mem_filter.mpr ⟨hcC, hstab2 ▸ hc_next⟩)
  have hU_ne : U.Nonempty := by
    obtain ⟨c, hc⟩ := hne0
    have hsub : reachableCoverSet C a 0 ⊆ reachableCoverSet C a C.card := by
      clear hstab R U V hU_closed hV_closed hUV_union hUV_disj
      induction C.card with
      | zero => exact Subset.rfl
      | succ k ih => exact ih.trans (reachableCoverSet_mono C a k)
    have hcR : c ∈ R := Finset.mem_filter.mpr ⟨hc.1, hsub hc⟩
    exact ⟨a, haL, Set.mem_iUnion₂.mpr ⟨c, hcR, hc.2⟩⟩
  have hV_empty : V = ∅ := by
    by_contra hV_ne
    have hV_ne' : V.Nonempty := Set.nonempty_iff_ne_empty.mpr hV_ne
    have hpre := hL.isConnected.isPreconnected (Uᶜ) (Vᶜ)
      hU_closed.isOpen_compl hV_closed.isOpen_compl
      (fun x hxL ↦ by
        by_cases hxU : x ∈ U
        · right
          intro hxV
          exact Set.disjoint_left.mp hUV_disj hxU hxV
        · left; exact hxU)
      (by
        obtain ⟨y, hyV⟩ := hV_ne'
        have hyL : y ∈ L := hUV_union ▸ Set.mem_union_right U hyV
        exact ⟨y, hyL, fun hyU ↦ Set.disjoint_left.mp hUV_disj hyU hyV⟩)
      (by
        obtain ⟨y, hyU⟩ := hU_ne
        have hyL : y ∈ L := hUV_union ▸ Set.mem_union_left V hyU
        exact ⟨y, hyL, fun hyV ↦ Set.disjoint_left.mp hUV_disj hyU hyV⟩)
    obtain ⟨z, hzL, hz_not_U, hz_not_V⟩ := hpre
    rcases hUV_union ▸ hzL with hzU | hzV
    · exact hz_not_U hzU
    · exact hz_not_V hzV
  have hb_mem : b ∈ U := by
    have hbUV : b ∈ U ∪ V := hUV_union.symm ▸ hbL
    rw [hV_empty, Set.union_empty] at hbUV
    exact hbUV
  obtain ⟨c, hcR, hbc⟩ := Set.mem_iUnion₂.mp hb_mem.2
  have hcSet : c ∈ reachableCoverSet C a (C.card - 1) :=
    hstab ▸ (Finset.mem_filter.mp hcR).2
  obtain ⟨c₀, hc₀⟩ := hne0
  have hpos : 1 ≤ C.card := Finset.card_pos.mpr ⟨c₀, reachableCoverSet_subset C a 0 hc₀⟩
  have hbound := dist_le_of_mem_reachableCoverSet hε (fun d hd ↦ (hcov.1 d hd).2) a
    (C.card - 1) hcSet b hbc
  have hsucc : C.card - 1 + 1 = C.card := by omega
  rw [hsucc, hcard] at hbound
  linarith

/-- As $\varepsilon \downarrow 0$, $N_\varepsilon(L) \to \infty$ for any closed arc $L$
(Lemma 4.4). -/
theorem tendsto_coveringNumber_atTop_of_isClosedArc {S : Type*} [MetricSpace S] [CompactSpace S]
    (e : S ≃ₜ Circle) {L : Set S} (hL : IsClosedArc S L) :
    Filter.Tendsto (fun ε : ℝ ↦ (coveringNumber ε L : ℝ))
      (nhdsWithin 0 (Set.Ioi 0)) Filter.atTop := by
  obtain ⟨a, b, hab, hend⟩ := hL.exists_pair_ne_arcEndpoints
  have ha : a ∈ arcEndpoints L := by simp [hend]
  have hb : b ∈ arcEndpoints L := by simp [hend]
  have hdist : 0 < dist a b := dist_pos.mpr hab
  rw [Filter.tendsto_atTop]
  intro M
  let B : ℝ := max M 1
  have hB : 0 < B := lt_of_lt_of_le zero_lt_one (le_max_right M 1)
  have hnhds : Set.Ioo (0 : ℝ) (dist a b / B) ∈ nhdsWithin (0 : ℝ) (Set.Ioi 0) :=
    Ioo_mem_nhdsGT (div_pos hdist hB)
  filter_upwards [hnhds] with ε hε
  have hbound := dist_le_mul_coveringNumber_of_isClosedArc e hε.1 hL ha hb
  have hle : ε * B < dist a b := (lt_div_iff₀ hB).mp hε.2
  have hle' : B ≤ (coveringNumber ε L : ℝ) := by
    by_contra hlt
    push Not at hlt
    have : ε * (coveringNumber ε L : ℝ) < ε * B := mul_lt_mul_of_pos_left hlt hε.1
    linarith
  exact (le_max_left M 1).trans hle'

end CoveringNumbers

end

end Papers.arxiv_2609_21611
