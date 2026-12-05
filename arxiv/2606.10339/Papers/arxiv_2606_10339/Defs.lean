module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Douglas S. Bridges, "A Constructive Version
   of Ekeland's Variational Principle", arXiv:2606.10339, https://arxiv.org/abs/2606.10339.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Set.Countable
public import Mathlib.Topology.MetricSpace.Bounded
public import Mathlib.Topology.MetricSpace.ProperSpace
public import Mathlib.Topology.UniformSpace.Cauchy

import Mathlib.Topology.UniformSpace.HeineCantor

/-!
# Definitions for a Constructive Version of Ekeland's Variational Principle

Foundational metric-space definitions from Sections 1 and 2 of Douglas S. Bridges,
*A Constructive Version of Ekeland's Variational Principle* (`arXiv:2606.10339`), including
metric inequality and complement, locatedness, total boundedness, compactness, local
compactness, compact images, Bishop continuity, lower sections, epigraphs, and properties
holding for all but countably many real numbers, together with equivalences to standard
Mathlib metric and topological predicates.

## Main declarations

- `Papers.arxiv_2606_10339.bishopNeq` and `Papers.arxiv_2606_10339.bishopCompl`: metric
  apartness $\rho(x, y) > 0$ and metric complement.
- `Papers.arxiv_2606_10339.HasRealInfimum` and `Papers.arxiv_2606_10339.IsLocated`: existence
  of a real greatest lower bound and metric locatedness.
- `Papers.arxiv_2606_10339.IsBishopTotallyBounded`, `Papers.arxiv_2606_10339.IsBishopCompact`,
  and `Papers.arxiv_2606_10339.IsBishopLocallyCompact`: Bishop-style metric compactness notions
  and their equivalences with `TotallyBounded`, `IsCompact`, and `ProperSpace`.
- `Papers.arxiv_2606_10339.IsCompactImage`, `Papers.arxiv_2606_10339.UniformlyContinuousNear`,
  and `Papers.arxiv_2606_10339.IsBishopContinuous`: Bishop continuity via uniform continuity
  near compact images and its equivalence with `Continuous` on locally compact metric spaces.
- `Papers.arxiv_2606_10339.lowerSection` and `Papers.arxiv_2606_10339.epigraph`: lower
  sections $\mathsf{L}(f, \lambda)$ and epigraph $\mathsf{epi}(f)$ of a real-valued function.
- `Papers.arxiv_2606_10339.HoldsAllButCountablyMany`: sequence-avoidance formulation of holding
  for all but countably many real numbers and its equivalence with `Set.Countable`.

## Source correspondence

- Section 1 (`ArXiv_EKELAND_100626.tex`, lines 166–253): metric inequality, complement,
  inhabited, located, totally bounded, compact, locally compact, compact image, and Bishop
  continuity.
- Section 2 (`ArXiv_EKELAND_100626.tex`, lines 257–267, 308–311): `lowerSection`, `epigraph`, and
  `HoldsAllButCountablyMany`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2606_10339

universe u v

section MetricNotions

variable {X : Type u} [MetricSpace X]

/-- Metric inequality (apartness) $x \neq y \Leftrightarrow \rho(x, y) > 0$. -/
@[expose] def bishopNeq (x y : X) : Prop :=
  0 < dist x y

theorem bishopNeq_def (x y : X) : bishopNeq x y = (0 < dist x y) := rfl

@[simp]
theorem bishopNeq_iff (x y : X) : bishopNeq x y ↔ x ≠ y :=
  dist_pos

/-- Metric complement $X \sim S = \{x \in X : \forall s \in S,\, \rho(x, s) > 0\}$. -/
@[expose] def bishopCompl (S : Set X) : Set X :=
  {x : X | ∀ s ∈ S, bishopNeq x s}

theorem bishopCompl_def (S : Set X) :
    bishopCompl S = {x : X | ∀ s ∈ S, bishopNeq x s} := rfl

@[simp]
theorem mem_bishopCompl_iff {S : Set X} {x : X} :
    x ∈ bishopCompl S ↔ ∀ s ∈ S, bishopNeq x s := Iff.rfl

theorem bishopCompl_eq_compl (S : Set X) : bishopCompl S = Sᶜ := by
  ext x
  simp only [mem_bishopCompl_iff, bishopNeq_iff, Set.mem_compl_iff]
  exact ⟨fun h hx ↦ h x hx rfl, fun hx s hs hxs ↦ hx (hxs ▸ hs)⟩

/-- A subset $S \subseteq \mathbb{R}$ has a real infimum when it admits a greatest lower bound
in $\mathbb{R}$. -/
@[expose] def HasRealInfimum (S : Set ℝ) : Prop :=
  ∃ m : ℝ, IsGLB S m

theorem hasRealInfimum_def (S : Set ℝ) : HasRealInfimum S = ∃ m : ℝ, IsGLB S m := rfl

theorem hasRealInfimum_iff {S : Set ℝ} : HasRealInfimum S ↔ S.Nonempty ∧ BddBelow S := by
  constructor
  · rintro ⟨m, hm⟩
    refine ⟨?_, ⟨m, hm.1⟩⟩
    by_contra hne
    rw [Set.not_nonempty_iff_eq_empty] at hne
    subst hne
    have h1 : m + 1 ∈ lowerBounds (∅ : Set ℝ) := fun x hx ↦ False.elim hx
    have hle : m + 1 ≤ m := hm.2 h1
    linarith
  · rintro ⟨hne, hbdd⟩
    exact ⟨sInf S, isGLB_csInf hne hbdd⟩

/-- A subset $S \subseteq X$ is located if $\inf\{\rho(x, s) : s \in S\}$ exists in $\mathbb{R}$
for every $x \in X$. -/
@[expose] def IsLocated (S : Set X) : Prop :=
  ∀ x : X, HasRealInfimum (dist x '' S)

theorem isLocated_def (S : Set X) :
    IsLocated S = ∀ x : X, HasRealInfimum (dist x '' S) := rfl

theorem isLocated_iff_nonempty [Nonempty X] {S : Set X} : IsLocated S ↔ S.Nonempty := by
  constructor
  · intro hloc
    obtain ⟨x₀⟩ := ‹Nonempty X›
    obtain ⟨hne, _⟩ := hasRealInfimum_iff.mp (hloc x₀)
    exact hne.of_image
  · intro hS x
    refine hasRealInfimum_iff.mpr ⟨hS.image (dist x), ⟨0, ?_⟩⟩
    rintro _ ⟨s, _, rfl⟩
    exact dist_nonneg

theorem IsLocated.of_nonempty {S : Set X} (hS : S.Nonempty) : IsLocated S :=
  fun x ↦ hasRealInfimum_iff.mpr ⟨hS.image (dist x), ⟨0, by
    rintro _ ⟨s, _, rfl⟩
    exact dist_nonneg⟩⟩

theorem IsLocated.nonempty [Nonempty X] {S : Set X} (hloc : IsLocated S) : S.Nonempty :=
  isLocated_iff_nonempty.mp hloc

/-- A nonempty finite subset $F \subseteq S$ is an $\varepsilon$-approximation to $S$ when every
$x \in S$ lies within distance $< \varepsilon$ of some $y \in F$. -/
@[expose] def IsEpsilonApprox (S : Set X) (ε : ℝ) (F : Finset X) : Prop :=
  F.Nonempty ∧ (↑F : Set X) ⊆ S ∧ ∀ x ∈ S, ∃ y ∈ F, dist x y < ε

theorem isEpsilonApprox_def (S : Set X) (ε : ℝ) (F : Finset X) :
    IsEpsilonApprox S ε F =
      (F.Nonempty ∧ (↑F : Set X) ⊆ S ∧ ∀ x ∈ S, ∃ y ∈ F, dist x y < ε) := rfl

/-- Bishop total boundedness: for every $\varepsilon > 0$ there exists an inhabited finite
$\varepsilon$-approximation $F \subseteq S$ to $S$. -/
@[expose] def IsBishopTotallyBounded (S : Set X) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ F : Finset X, IsEpsilonApprox S ε F

theorem isBishopTotallyBounded_def (S : Set X) :
    IsBishopTotallyBounded S = ∀ ε : ℝ, 0 < ε → ∃ F : Finset X, IsEpsilonApprox S ε F := rfl

theorem isBishopTotallyBounded_iff {S : Set X} :
    IsBishopTotallyBounded S ↔ S.Nonempty ∧ TotallyBounded S := by
  constructor
  · intro htb
    obtain ⟨F, hFne, hFS, _⟩ := htb 1 zero_lt_one
    obtain ⟨x₀, hx₀⟩ := hFne
    refine ⟨⟨x₀, hFS hx₀⟩, Metric.totallyBounded_iff.mpr fun ε hε ↦ ?_⟩
    obtain ⟨G, _, _, hGcov⟩ := htb ε hε
    refine ⟨(↑G : Set X), G.finite_toSet, fun x hx ↦ ?_⟩
    obtain ⟨y, hyG, hxy⟩ := hGcov x hx
    exact Set.mem_iUnion₂.mpr ⟨y, hyG, Metric.mem_ball.mpr hxy⟩
  · rintro ⟨⟨x₀, hx₀⟩, htb⟩ ε hε
    obtain ⟨t, htfin, htcov⟩ := Metric.totallyBounded_iff.mp htb (ε / 2) (half_pos hε)
    classical
    let t' := htfin.toFinset.filter (fun y ↦ ∃ x ∈ S, dist x y < ε / 2)
    have hchoose : ∀ y ∈ t', ∃ x ∈ S, dist x y < ε / 2 := by
      intro y hy
      exact (Finset.mem_filter.mp hy).2
    choose g hgS hgd using hchoose
    let F : Finset X := insert x₀ (t'.attach.image fun y ↦ g y.1 y.2)
    refine ⟨F, ⟨x₀, Finset.mem_insert_self _ _⟩, ?_, ?_⟩
    · intro z hz
      rcases Finset.mem_insert.mp hz with rfl | hz'
      · exact hx₀
      · obtain ⟨y, _, rfl⟩ := Finset.mem_image.mp hz'
        exact hgS y.1 y.2
    · intro x hx
      obtain ⟨y, hyt, hxy⟩ := Set.mem_iUnion₂.mp (htcov hx)
      rw [Metric.mem_ball] at hxy
      have hy_t' : y ∈ t' :=
        Finset.mem_filter.mpr ⟨htfin.mem_toFinset.mpr hyt, ⟨x, hx, hxy⟩⟩
      refine ⟨g y hy_t', Finset.mem_insert_of_mem ?_, ?_⟩
      · exact Finset.mem_image.mpr ⟨⟨y, hy_t'⟩, Finset.mem_attach _ _, rfl⟩
      · calc
          dist x (g y hy_t') ≤ dist x y + dist y (g y hy_t') := dist_triangle _ _ _
          _ = dist x y + dist (g y hy_t') y := by rw [dist_comm (g y hy_t') y]
          _ < ε / 2 + ε / 2 := add_lt_add hxy (hgd y hy_t')
          _ = ε := add_halves ε

/-- Bishop compactness: inhabited, totally bounded, and complete. -/
@[expose] def IsBishopCompact (S : Set X) : Prop :=
  IsBishopTotallyBounded S ∧ IsComplete S

theorem isBishopCompact_def (S : Set X) :
    IsBishopCompact S = (IsBishopTotallyBounded S ∧ IsComplete S) := rfl

theorem isBishopCompact_iff {S : Set X} :
    IsBishopCompact S ↔ S.Nonempty ∧ IsCompact S := by
  rw [IsBishopCompact, isBishopTotallyBounded_iff, isCompact_iff_totallyBounded_isComplete]
  tauto

/-- Bishop local compactness: inhabited and every bounded subset of $S$ is contained in a
Bishop-compact subset of $S$. -/
@[expose] def IsBishopLocallyCompact (S : Set X) : Prop :=
  S.Nonempty ∧ ∀ B : Set X, B ⊆ S → Bornology.IsBounded B →
    ∃ K : Set X, K ⊆ S ∧ IsBishopCompact K ∧ B ⊆ K

theorem isBishopLocallyCompact_def (S : Set X) :
    IsBishopLocallyCompact S =
      (S.Nonempty ∧ ∀ B : Set X, B ⊆ S → Bornology.IsBounded B →
        ∃ K : Set X, K ⊆ S ∧ IsBishopCompact K ∧ B ⊆ K) := rfl

theorem isBishopLocallyCompact_univ_iff :
    IsBishopLocallyCompact (Set.univ : Set X) ↔ Nonempty X ∧ ProperSpace X := by
  constructor
  · rintro ⟨hne, hlc⟩
    refine ⟨Set.nonempty_iff_univ_nonempty.mpr hne, ⟨fun x r ↦ ?_⟩⟩
    obtain ⟨K, _, hKcomp, hsub⟩ :=
      hlc (Metric.closedBall x r) (Set.subset_univ _) Metric.isBounded_closedBall
    rw [isBishopCompact_iff] at hKcomp
    exact hKcomp.2.of_isClosed_subset Metric.isClosed_closedBall hsub
  · rintro ⟨⟨x₀⟩, hprop⟩
    have : Nonempty X := ⟨x₀⟩
    refine ⟨Set.univ_nonempty, fun B _ hBbdd ↦ ?_⟩
    let K := closure (insert x₀ B)
    have hKbdd : Bornology.IsBounded (insert x₀ B) := hBbdd.insert x₀
    refine ⟨K, Set.subset_univ _, isBishopCompact_iff.mpr ?_, ?_⟩
    · exact ⟨⟨x₀, subset_closure (Set.mem_insert x₀ B)⟩, hKbdd.isCompact_closure⟩
    · exact (Set.subset_insert x₀ B).trans subset_closure

end MetricNotions

section BishopContinuity

/-- A subset $S \subseteq X$ is a compact image if it is the image of an inhabited compact metric
space under a uniformly continuous map. -/
@[expose] def IsCompactImage {X : Type u} [MetricSpace X] (S : Set X) : Prop :=
  ∃ (K : Type u) (_ : MetricSpace K) (_ : Nonempty K) (_ : CompactSpace K) (φ : K → X),
    UniformContinuous φ ∧ Set.range φ = S

/-- Uniform continuity near a subset $K \subseteq X$: for every $\varepsilon > 0$ there exists
$\delta > 0$ such that $x \in K$, $x' \in X$, and $\rho(x, x') < \delta$ imply
$\rho(f(x), f(x')) < \varepsilon$. -/
@[expose] def UniformlyContinuousNear {X : Type u} {Y : Type v} [MetricSpace X] [MetricSpace Y]
    (f : X → Y) (K : Set X) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
    ∀ x ∈ K, ∀ x' : X, dist x x' < δ → dist (f x) (f x') < ε

/-- Bishop continuity: $f : X \to Y$ is uniformly continuous near every compact image in $X$. -/
@[expose] def IsBishopContinuous {X : Type u} {Y : Type v} [MetricSpace X] [MetricSpace Y]
    (f : X → Y) : Prop :=
  ∀ K : Set X, IsCompactImage K → UniformlyContinuousNear f K

theorem isBishopCompact_isCompactImage {X : Type u} [MetricSpace X] {K : Set X}
    (hK : IsBishopCompact K) : IsCompactImage K := by
  obtain ⟨hne, hcomp⟩ := isBishopCompact_iff.mp hK
  have : Nonempty K := hne.to_subtype
  have : CompactSpace K := isCompact_iff_compactSpace.mp hcomp
  exact ⟨K, inferInstance, inferInstance, inferInstance, Subtype.val,
    uniformContinuous_subtype_val, Subtype.range_val⟩

theorem isBishopContinuous_iff_continuous {X : Type u} {Y : Type v}
    [MetricSpace X] [MetricSpace Y] [ProperSpace X] (f : X → Y) :
    IsBishopContinuous f ↔ Continuous f := by
  constructor
  · intro hbc
    rw [Metric.continuous_iff]
    intro x₀ ε hε
    have hK : IsBishopCompact ({x₀} : Set X) :=
      isBishopCompact_iff.mpr ⟨Set.singleton_nonempty x₀, isCompact_singleton⟩
    obtain ⟨δ, hδ, hnear⟩ := hbc {x₀} (isBishopCompact_isCompactImage hK) ε hε
    exact ⟨δ, hδ, fun x hx ↦ by rw [dist_comm]; exact hnear x₀ rfl x (by rwa [dist_comm])⟩
  · intro hcont K hKimg ε hε
    obtain ⟨M, _, hMne, _, φ, hφuc, rfl⟩ := hKimg
    obtain ⟨m₀⟩ := hMne
    have hcompK : IsCompact (Set.range φ) := isCompact_range hφuc.continuous
    let R := Metric.diam (Set.range φ) + 1
    have hucB : UniformContinuousOn f (Metric.closedBall (φ m₀) R) :=
      (isCompact_closedBall (φ m₀) R).uniformContinuousOn_of_continuous hcont.continuousOn
    obtain ⟨δ₀, hδ₀, hδ₀spec⟩ := Metric.uniformContinuousOn_iff.mp hucB ε hε
    refine ⟨min δ₀ 1, lt_min hδ₀ zero_lt_one, fun x hx x' hxx' ↦ ?_⟩
    have hxB : x ∈ Metric.closedBall (φ m₀) R := by
      rw [Metric.mem_closedBall]
      have hle := Metric.dist_le_diam_of_mem hcompK.isBounded hx ⟨m₀, rfl⟩
      linarith
    have hx'B : x' ∈ Metric.closedBall (φ m₀) R := by
      rw [Metric.mem_closedBall]
      have hxle : dist x (φ m₀) ≤ Metric.diam (Set.range φ) :=
        Metric.dist_le_diam_of_mem hcompK.isBounded hx ⟨m₀, rfl⟩
      have hx'x : dist x' x < 1 := by
        rw [dist_comm]
        exact lt_of_lt_of_le hxx' (min_le_right _ _)
      linarith [dist_triangle x' x (φ m₀)]
    exact hδ₀spec x hxB x' hx'B (lt_of_lt_of_le hxx' (min_le_left _ _))

theorem isBishopContinuous_tfae {X : Type u} {Y : Type v}
    [MetricSpace X] [MetricSpace Y] [Nonempty X] [ProperSpace X] (f : X → Y) :
    List.TFAE [
      IsBishopContinuous f,
      ∀ K : Set X, IsBishopCompact K → UniformlyContinuousNear f K,
      ∀ K : Set X, IsBishopCompact K → UniformContinuousOn f K,
      ∀ B : Set X, Bornology.IsBounded B → UniformContinuousOn f B,
      Continuous f
    ] := by
  tfae_have 1 → 2 := fun h K hK ↦ h K (isBishopCompact_isCompactImage hK)
  tfae_have 2 → 3 := by
    intro h K hK
    rw [Metric.uniformContinuousOn_iff]
    intro ε hε
    obtain ⟨δ, hδ, hnear⟩ := h K hK ε hε
    exact ⟨δ, hδ, fun x hx y _ hxy ↦ hnear x hx y hxy⟩
  tfae_have 3 → 4 := by
    intro h B hB
    obtain ⟨x₀⟩ := ‹Nonempty X›
    let K := closure (insert x₀ B)
    have hK : IsBishopCompact K := isBishopCompact_iff.mpr
      ⟨⟨x₀, subset_closure (Set.mem_insert x₀ B)⟩, (hB.insert x₀).isCompact_closure⟩
    exact (h K hK).mono ((Set.subset_insert x₀ B).trans subset_closure)
  tfae_have 4 → 5 := by
    intro h
    rw [Metric.continuous_iff]
    intro x₀ ε hε
    obtain ⟨δ, hδ, huc⟩ := Metric.uniformContinuousOn_iff.mp
      (h (Metric.closedBall x₀ 1) Metric.isBounded_closedBall) ε hε
    refine ⟨min δ 1, lt_min hδ zero_lt_one, fun x hx ↦ ?_⟩
    have hxmem : x ∈ Metric.closedBall x₀ 1 :=
      Metric.mem_closedBall.mpr (le_of_lt (lt_of_lt_of_le hx (min_le_right _ _)))
    have hx₀mem : x₀ ∈ Metric.closedBall x₀ 1 := Metric.mem_closedBall_self zero_le_one
    exact huc x hxmem x₀ hx₀mem (lt_of_lt_of_le hx (min_le_left _ _))
  tfae_have 5 → 1 := (isBishopContinuous_iff_continuous f).mpr
  tfae_finish

theorem isBounded_image_of_isBishopLocallyCompact {X : Type u} {Y : Type v}
    [MetricSpace X] [MetricSpace Y] [Nonempty X] [ProperSpace X]
    {f : X → Y} (hf : IsBishopContinuous f) {B : Set X} (hB : Bornology.IsBounded B) :
    Bornology.IsBounded (f '' B) := by
  have hcont : Continuous f := (isBishopContinuous_iff_continuous f).mp hf
  obtain ⟨x₀⟩ := ‹Nonempty X›
  have hcomp : IsCompact (closure (insert x₀ B)) := (hB.insert x₀).isCompact_closure
  exact (hcomp.image hcont).isBounded.subset
    (Set.image_mono ((Set.subset_insert x₀ B).trans subset_closure))

end BishopContinuity

section LowerSectionsAndCountability

variable {X : Type u}

/-- The lower section $\mathsf{L}(f, \lambda) = \{x \in X : f(x) \le \lambda\}$. -/
@[expose] def lowerSection (f : X → ℝ) (lam : ℝ) : Set X :=
  {x : X | f x ≤ lam}

theorem lowerSection_def (f : X → ℝ) (lam : ℝ) :
    lowerSection f lam = {x : X | f x ≤ lam} := rfl

@[simp]
theorem mem_lowerSection_iff {f : X → ℝ} {lam : ℝ} {x : X} :
    x ∈ lowerSection f lam ↔ f x ≤ lam := Iff.rfl

/-- The epigraph $\mathsf{epi}(f) = \{(x, \lambda) \in X \times \mathbb{R} : f(x) \le \lambda\}$. -/
@[expose] def epigraph (f : X → ℝ) : Set (X × ℝ) :=
  {p : X × ℝ | f p.1 ≤ p.2}

theorem epigraph_def (f : X → ℝ) :
    epigraph f = {p : X × ℝ | f p.1 ≤ p.2} := rfl

@[simp]
theorem mem_epigraph_iff {f : X → ℝ} {p : X × ℝ} :
    p ∈ epigraph f ↔ f p.1 ≤ p.2 := Iff.rfl

/-- A property $P(\lambda)$ holds for all but countably many $\lambda \in \mathbb{R}$ when there
exists a sequence $(\lambda_m)_{m \ge 0}$ in $\mathbb{R}$ such that $P(\lambda)$ holds whenever
$\lambda \neq \lambda_m$ for all $m$. -/
@[expose] def HoldsAllButCountablyMany (P : ℝ → Prop) : Prop :=
  ∃ seq : ℕ → ℝ, ∀ lam : ℝ, (∀ m : ℕ, lam ≠ seq m) → P lam

theorem holdsAllButCountablyMany_def (P : ℝ → Prop) :
    HoldsAllButCountablyMany P =
      ∃ seq : ℕ → ℝ, ∀ lam : ℝ, (∀ m : ℕ, lam ≠ seq m) → P lam := rfl

theorem holdsAllButCountablyMany_of_forall {P : ℝ → Prop} (h : ∀ lam : ℝ, P lam) :
    HoldsAllButCountablyMany P :=
  ⟨fun _ ↦ 0, fun lam _ ↦ h lam⟩

theorem holdsAllButCountablyMany_iff_countable_compl {P : ℝ → Prop} :
    HoldsAllButCountablyMany P ↔ {lam : ℝ | ¬ P lam}.Countable := by
  constructor
  · rintro ⟨seq, hseq⟩
    refine (Set.countable_range seq).mono fun lam hlam ↦ ?_
    by_contra hnot
    exact hlam (hseq lam fun m hm ↦ hnot ⟨m, hm.symm⟩)
  · intro hc
    by_cases hne : {lam : ℝ | ¬ P lam}.Nonempty
    · obtain ⟨seq, hseq⟩ := hc.exists_eq_range hne
      refine ⟨seq, fun lam havoid ↦ ?_⟩
      by_contra hnot
      have hmem : lam ∈ Set.range seq := hseq ▸ hnot
      obtain ⟨m, hm⟩ := hmem
      exact havoid m hm.symm
    · rw [Set.not_nonempty_iff_eq_empty] at hne
      refine ⟨fun _ ↦ 0, fun lam _ ↦ ?_⟩
      by_contra hnot
      have : lam ∈ (∅ : Set ℝ) := hne ▸ hnot
      exact this

end LowerSectionsAndCountability

end Papers.arxiv_2606_10339
