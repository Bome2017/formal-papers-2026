module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yinfeng Zhu, "Paths maximize the expected
   range of graph-indexed random walks", arXiv:2609.19728, https://arxiv.org/abs/2609.19728.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Basic.Real.Basic
public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Combinatorics.SimpleGraph.Bipartite
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Combinatorics.SimpleGraph.Hasse
public import Mathlib.Combinatorics.SimpleGraph.Maps
public import Mathlib.Data.Finset.Basic
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Data.Fintype.Pi
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
public import Mathlib.Probability.ProbabilityMassFunction.Basic
public import Mathlib.Probability.ProbabilityMassFunction.Constructions
public import Mathlib.Probability.ProbabilityMassFunction.Monad

import Mathlib.Combinatorics.SimpleGraph.Coloring.Constructions
import Mathlib.Combinatorics.SimpleGraph.Metric
import Mathlib.Combinatorics.SimpleGraph.Paths
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Fintype.BigOperators
import Mathlib.MeasureTheory.Integral.IntegrableOn
import Mathlib.Probability.ProbabilityMassFunction.Integrals
import Mathlib.Tactic

/-!
# Rooted Height Functions, Ranges, and Path Expectations

This module formalizes the definitions, finite enumeration, rerooting and isomorphism
invariances, uniform probability measures, and path-graph expected range formulas from the
introduction and the lazy-contraction setup of Yinfeng Zhu,
"Paths maximize the expected range of graph-indexed random walks" (`arXiv:2609.19728`).

For a finite connected simple graph `G = (V, E)` with root `o : V`:
- A *standard height function* `f : V → ℤ` satisfies `f o = 0` and `|f u - f v| = 1` on every
  edge `G.Adj u v`. Such functions exist if and only if `G` is bipartite.
- A *lazy height function* `f : V → ℤ` satisfies `f o = 0` and `|f u - f v| ≤ 1` on every edge
  `G.Adj u v`.
- Since `|f v| ≤ \mathrm{dist}_G(o, v) < |V|` on a connected graph, both sets of rooted height
  functions are finite, and the uniform expected ranges `expectedStandardRange G` and
  `expectedLazyRange G` are independent of the choice of root `o` via `f ↦ f - f o'`.
- On the path graph `pathGraph (m + 1)` on `m + 1` vertices, `expectedStandardRange` coincides
  with the expected range `walkExpectedRange m` of an `m`-step simple symmetric random walk,
  and `expectedLazyRange` is the binomial mixture of `walkExpectedRange k` with parameter `2 / 3`.

## Main declarations

- `Papers.«arxiv-2609.19728».isLipschitzHeight`, `Papers.«arxiv-2609.19728».isStandardHeight`,
  `Papers.«arxiv-2609.19728».isLazyHeight`: height predicates and basic structural lemmas,
  including `isStandardHeight.isBipartite` and `exists_isStandardHeight_of_isBipartite`.
- `Papers.«arxiv-2609.19728».intHeightRange`, `Papers.«arxiv-2609.19728».heightRange`: integer
  and natural-number height ranges with translation, negation, and equivalence invariance API.
- `Papers.«arxiv-2609.19728».lazyHeights`, `Papers.«arxiv-2609.19728».standardHeights`: finite
  enumerations of rooted height functions, membership characterizations, nonemptiness criteria,
  and range-preserving rerooting (`rerootStandardEquiv`, `rerootLazyEquiv`) and graph-isomorphism
  (`isoStandardEquiv`, `isoLazyEquiv`) bijections.
- `Papers.«arxiv-2609.19728».expectedStandardRange`,
  `Papers.«arxiv-2609.19728».expectedLazyRange`,
  `Papers.«arxiv-2609.19728».standardHeightPMF`, `Papers.«arxiv-2609.19728».lazyHeightPMF`,
  `Papers.«arxiv-2609.19728».integral_standardHeightPMF`,
  `Papers.«arxiv-2609.19728».integral_lazyHeightPMF`: root-independent expected ranges, PMF
  realizations, expectation identities, and isomorphism invariance.
- `Papers.«arxiv-2609.19728».walkPartialSum`, `Papers.«arxiv-2609.19728».walkRange`,
  `Papers.«arxiv-2609.19728».walkExpectedRange`,
  `Papers.«arxiv-2609.19728».expectedStandardRange_pathGraph`,
  `Papers.«arxiv-2609.19728».expectedLazyRange_pathGraph`: simple random walk expected range
  and exact path-graph formulas for both models.

## Source correspondence

- `main.tex`, Section 1 (`\label{sec:intro}`): definitions of
  `\mathcal{H}(G, o)`, `\mathcal{L}(G, o)`, `R(f)`, `\widehat{h}(G)`, `h(G)`, bipartiteness
  characterization, finiteness via `\mathrm{dist}_G(o, v)`, root independence, and path-graph
  identification `b_m = \widehat{h}(P_{m+1})`.
- `lnr_corollary.tex`, Section 5 (`\label{eq:lazy-path}`):
  binomial mixture identity `h(P_{d+1}) = \mathbb{E}[b_{Y_{d, 2/3}}]`.

-/

@[expose] public section

open scoped BigOperators ENNReal

namespace Papers.arxiv_2609_19728

open SimpleGraph

/-! ### 1. Height Predicates on Simple Graphs -/

section HeightPredicates

variable {V : Type*} (G : SimpleGraph V)

/-- An integer-valued function `f : V → ℤ` is a *Lipschitz height function* on `G` if adjacent
vertices differ in height by at most `1`. -/
def isLipschitzHeight (f : V → ℤ) : Prop :=
  ∀ ⦃u v : V⦄, G.Adj u v → |f u - f v| ≤ 1

/-- Unfolding lemma for `isLipschitzHeight`. -/
@[simp]
theorem isLipschitzHeight_iff (f : V → ℤ) :
    isLipschitzHeight G f ↔ ∀ ⦃u v : V⦄, G.Adj u v → |f u - f v| ≤ 1 :=
  Iff.rfl

/-- An integer-valued function `f : V → ℤ` is a *standard height function* on `G` rooted at `o`
if `f o = 0` and adjacent vertices differ in height by exactly `1`. -/
def isStandardHeight (o : V) (f : V → ℤ) : Prop :=
  f o = 0 ∧ ∀ ⦃u v : V⦄, G.Adj u v → |f u - f v| = 1

/-- Unfolding lemma for `isStandardHeight`. -/
@[simp]
theorem isStandardHeight_iff (o : V) (f : V → ℤ) :
    isStandardHeight G o f ↔ f o = 0 ∧ ∀ ⦃u v : V⦄, G.Adj u v → |f u - f v| = 1 :=
  Iff.rfl

/-- An integer-valued function `f : V → ℤ` is a *lazy height function* on `G` rooted at `o` if
`f o = 0` and adjacent vertices differ in height by at most `1`. -/
def isLazyHeight (o : V) (f : V → ℤ) : Prop :=
  f o = 0 ∧ ∀ ⦃u v : V⦄, G.Adj u v → |f u - f v| ≤ 1

/-- Unfolding lemma for `isLazyHeight`. -/
@[simp]
theorem isLazyHeight_iff (o : V) (f : V → ℤ) :
    isLazyHeight G o f ↔ f o = 0 ∧ ∀ ⦃u v : V⦄, G.Adj u v → |f u - f v| ≤ 1 :=
  Iff.rfl

variable {G}

/-- Every standard height function is a lazy height function. -/
theorem isStandardHeight.isLazyHeight {o : V} {f : V → ℤ} (hf : isStandardHeight G o f) :
    isLazyHeight G o f :=
  ⟨hf.1, fun _ _ huv ↦ le_of_eq (hf.2 huv)⟩

/-- Every lazy height function is a Lipschitz height function. -/
theorem isLazyHeight.isLipschitzHeight {o : V} {f : V → ℤ} (hf : isLazyHeight G o f) :
    isLipschitzHeight G f :=
  hf.2

/-- Every standard height function is a Lipschitz height function. -/
theorem isStandardHeight.isLipschitzHeight {o : V} {f : V → ℤ} (hf : isStandardHeight G o f) :
    isLipschitzHeight G f :=
  hf.isLazyHeight.isLipschitzHeight

/-- Negating a standard height function preserves standardness at the same root. -/
theorem isStandardHeight.neg {o : V} {f : V → ℤ} (hf : isStandardHeight G o f) :
    isStandardHeight G o (-f) := by
  refine ⟨by simp [hf.1], fun u v huv ↦ ?_⟩
  rw [Pi.neg_apply, Pi.neg_apply, neg_sub_neg, abs_sub_comm]
  exact hf.2 huv

/-- Negating a lazy height function preserves laziness at the same root. -/
theorem isLazyHeight.neg {o : V} {f : V → ℤ} (hf : isLazyHeight G o f) :
    isLazyHeight G o (-f) := by
  refine ⟨by simp [hf.1], fun u v huv ↦ ?_⟩
  rw [Pi.neg_apply, Pi.neg_apply, neg_sub_neg, abs_sub_comm]
  exact hf.2 huv

/-- The identically zero function is a lazy height function at every root. -/
theorem isLazyHeight_zero (G : SimpleGraph V) (o : V) :
    isLazyHeight G o 0 :=
  ⟨rfl, fun _ _ _ ↦ by simp⟩

/-- Subtracting a constant preserves the Lipschitz height condition. -/
theorem isLipschitzHeight_sub_const {f : V → ℤ} (hf : isLipschitzHeight G f) (c : ℤ) :
    isLipschitzHeight G (fun v ↦ f v - c) := by
  intro u v huv
  simpa [sub_sub_sub_cancel_right] using hf huv

/-- Rerooting a standard height function at `o'` via `v ↦ f v - f o'` yields a standard height
function rooted at `o'`. -/
theorem isStandardHeight_sub_const {o : V} {f : V → ℤ} (hf : isStandardHeight G o f) (o' : V) :
    isStandardHeight G o' (fun v ↦ f v - f o') := by
  refine ⟨sub_self (f o'), fun u v huv ↦ ?_⟩
  simpa [sub_sub_sub_cancel_right] using hf.2 huv

/-- Rerooting a lazy height function at `o'` via `v ↦ f v - f o'` yields a lazy height
function rooted at `o'`. -/
theorem isLazyHeight_sub_const {o : V} {f : V → ℤ} (hf : isLazyHeight G o f) (o' : V) :
    isLazyHeight G o' (fun v ↦ f v - f o') :=
  ⟨sub_self (f o'), isLipschitzHeight_sub_const hf.isLipschitzHeight (f o')⟩

/-- Along any walk in `G`, a standard height function changes parity at each step, so the walk
length is even if and only if the endpoint height difference is even. -/
theorem isStandardHeight.even_iff_of_walk {o : V} {f : V → ℤ} (hf : isStandardHeight G o f)
    {u v : V} (p : G.Walk u v) :
    Even p.length ↔ Even (f u - f v) := by
  induction p with
  | nil => simp
  | @cons a b c hab q ih =>
    rw [Walk.length_cons, Nat.even_add_one, ih]
    have hodd : Odd (f a - f b) := by
      rcases (abs_eq zero_le_one).mp (hf.2 hab) with h | h <;> rw [h]
      · exact odd_one
      · exact odd_neg_one
    have hsplit : f a - f c = (f a - f b) + (f b - f c) := by ring
    rw [hsplit, Int.even_add]
    simp [Int.not_even_iff_odd.mpr hodd]

/-- A graph admitting a standard height function is bipartite, two-colored by height parity. -/
theorem isStandardHeight.isBipartite {o : V} {f : V → ℤ} (hf : isStandardHeight G o f) :
    G.IsBipartite := by
  classical
  refine ⟨Coloring.mk (fun v ↦ if Even (f v) then (0 : Fin 2) else 1) fun {u v} huv heq ↦ ?_⟩
  have hev : Even (f u - f v) := by
    rw [Int.even_sub]
    by_cases hu : Even (f u) <;> by_cases hv : Even (f v)
    · simp [hu, hv]
    · simp [hu, hv] at heq
    · simp [hu, hv] at heq
    · simp only [hu, hv]
  have h1 := (hf.even_iff_of_walk huv.toWalk).mpr hev
  simp at h1

/-- Every connected bipartite graph admits a standard height function rooted at any vertex `o`,
given by the graph distance `v ↦ (G.dist o v : ℤ)`. -/
theorem exists_isStandardHeight_of_isBipartite (hconn : G.Connected) (hbip : G.IsBipartite)
    (o : V) :
    ∃ f : V → ℤ, isStandardHeight G o f := by
  classical
  obtain ⟨c⟩ := hbip
  let c' : G.Coloring Bool := recolorOfEquiv G finTwoEquiv c
  refine ⟨fun v ↦ (G.dist o v : ℤ), by simp, fun u v huv ↦ ?_⟩
  obtain ⟨p, hp⟩ := hconn.exists_walk_length_eq_dist o u
  obtain ⟨q, hq⟩ := hconn.exists_walk_length_eq_dist o v
  have hne : G.dist o u ≠ G.dist o v := by
    intro hdist
    have heven : Even (p.reverse.append q).length := by
      rw [Walk.length_append, Walk.length_reverse, hp, hq, hdist, ← two_mul]
      exact even_two_mul _
    have hcol : c' u ↔ c' v := (c'.even_length_iff_congr (p.reverse.append q)).mp heven
    exact c'.valid huv (Bool.coe_iff_coe.mp hcol)
  dsimp only
  rcases huv.diff_dist_adj with h | h | h
  · exact absurd h.symm hne
  · rw [h, Nat.cast_add, Nat.cast_one]
    simp
  · have hpos : 0 < G.dist o u := by
      by_contra hzero
      have hz : G.dist o u = 0 := Nat.eq_zero_of_not_pos hzero
      rw [hz] at h
      exact hne (hz.trans h.symm)
    rw [h, Nat.cast_sub hpos, Nat.cast_one]
    simp

end HeightPredicates

/-! ### 2. Height Range -/

section HeightRange

variable {V : Type*} [Fintype V] [Nonempty V]

/-- The signed height range `max_{v} f(v) - min_{v} f(v)` of an integer-valued function on a
finite nonempty vertex set. -/
def intHeightRange (f : V → ℤ) : ℤ :=
  (Finset.univ.image f).max' (Finset.univ_nonempty.image f) -
    (Finset.univ.image f).min' (Finset.univ_nonempty.image f)

/-- Unfolding lemma for `intHeightRange`. -/
theorem intHeightRange_def (f : V → ℤ) :
    intHeightRange f =
      (Finset.univ.image f).max' (Finset.univ_nonempty.image f) -
        (Finset.univ.image f).min' (Finset.univ_nonempty.image f) :=
  rfl

/-- The height range `R(f) = max_{v} f(v) - min_{v} f(v)` as a natural number. -/
def heightRange (f : V → ℤ) : ℕ :=
  (intHeightRange f).toNat

/-- Unfolding lemma for `heightRange`. -/
theorem heightRange_def (f : V → ℤ) :
    heightRange f = (intHeightRange f).toNat :=
  rfl

/-- The signed height range is always nonnegative. -/
theorem intHeightRange_nonneg (f : V → ℤ) :
    0 ≤ intHeightRange f :=
  sub_nonneg.mpr (Finset.min'_le_max' _ (Finset.univ_nonempty.image f))

/-- Coercing `heightRange f` to `ℤ` recovers `intHeightRange f`. -/
@[simp]
theorem natCast_heightRange (f : V → ℤ) :
    (heightRange f : ℤ) = intHeightRange f :=
  Int.toNat_of_nonneg (intHeightRange_nonneg f)

/-- For any two vertices `u` and `v`, `f u - f v ≤ heightRange f`. -/
theorem sub_le_heightRange (f : V → ℤ) (u v : V) :
    f u - f v ≤ (heightRange f : ℤ) := by
  rw [natCast_heightRange, intHeightRange_def]
  exact sub_le_sub
    (Finset.le_max' _ _ (Finset.mem_image_of_mem f (Finset.mem_univ u)))
    (Finset.min'_le _ _ (Finset.mem_image_of_mem f (Finset.mem_univ v)))

/-- There exist vertices `u` and `v` attaining `f u - f v = heightRange f`. -/
theorem exists_sub_eq_heightRange (f : V → ℤ) :
    ∃ u v : V, f u - f v = (heightRange f : ℤ) := by
  obtain ⟨u, -, hu⟩ := Finset.mem_image.mp
    ((Finset.univ.image f).max'_mem (Finset.univ_nonempty.image f))
  obtain ⟨v, -, hv⟩ := Finset.mem_image.mp
    ((Finset.univ.image f).min'_mem (Finset.univ_nonempty.image f))
  refine ⟨u, v, ?_⟩
  rw [natCast_heightRange, intHeightRange_def, hu, hv]

/-- Characterization of `heightRange f ≤ k` in terms of all pairwise differences `f u - f v`. -/
theorem heightRange_le_iff (f : V → ℤ) (k : ℕ) :
    heightRange f ≤ k ↔ ∀ u v : V, f u - f v ≤ (k : ℤ) := by
  refine ⟨fun hk u v ↦ (sub_le_heightRange f u v).trans (Int.ofNat_le.mpr hk), fun h ↦ ?_⟩
  obtain ⟨u, v, huv⟩ := exists_sub_eq_heightRange f
  rw [← Int.ofNat_le, ← huv]
  exact h u v

/-- A function has height range `0` if and only if it is constant. -/
@[simp]
theorem heightRange_eq_zero_iff (f : V → ℤ) :
    heightRange f = 0 ↔ ∀ u v : V, f u = f v := by
  rw [← Nat.le_zero, heightRange_le_iff]
  simp only [Nat.cast_zero, sub_nonpos]
  exact ⟨fun h u v ↦ le_antisymm (h u v) (h v u), fun h u v ↦ le_of_eq (h u v)⟩

/-- Every constant function has height range `0`. -/
@[simp]
theorem heightRange_const (c : ℤ) :
    heightRange (fun _ : V ↦ c) = 0 :=
  (heightRange_eq_zero_iff _).mpr fun _ _ ↦ rfl

/-- The zero function has height range `0`. -/
@[simp]
theorem heightRange_zero :
    heightRange (0 : V → ℤ) = 0 :=
  (heightRange_eq_zero_iff _).mpr fun _ _ ↦ rfl

/-- Subtracting a constant leaves `heightRange` unchanged. -/
@[simp]
theorem heightRange_sub_const (f : V → ℤ) (c : ℤ) :
    heightRange (fun v ↦ f v - c) = heightRange f := by
  refine le_antisymm ((heightRange_le_iff _ _).mpr fun u v ↦ ?_)
    ((heightRange_le_iff _ _).mpr fun u v ↦ ?_)
  · simpa [sub_sub_sub_cancel_right] using sub_le_heightRange f u v
  · simpa [sub_sub_sub_cancel_right] using sub_le_heightRange (fun x ↦ f x - c) u v

/-- Adding a constant leaves `heightRange` unchanged. -/
@[simp]
theorem heightRange_add_const (f : V → ℤ) (c : ℤ) :
    heightRange (fun v ↦ f v + c) = heightRange f := by
  simpa [sub_neg_eq_add] using heightRange_sub_const f (-c)

/-- Negating a function leaves `heightRange` unchanged. -/
@[simp]
theorem heightRange_neg (f : V → ℤ) :
    heightRange (-f) = heightRange f := by
  refine le_antisymm ((heightRange_le_iff _ _).mpr fun u v ↦ ?_)
    ((heightRange_le_iff _ _).mpr fun u v ↦ ?_)
  · rw [Pi.neg_apply, Pi.neg_apply, neg_sub_neg]
    exact sub_le_heightRange f v u
  · have h := sub_le_heightRange (-f) v u
    rwa [Pi.neg_apply, Pi.neg_apply, neg_sub_neg] at h

/-- Precomposing with a vertex equivalence leaves `heightRange` unchanged. -/
@[simp]
theorem heightRange_comp_equiv {W : Type*} [Fintype W] [Nonempty W]
    (f : W → ℤ) (e : V ≃ W) :
    heightRange (f ∘ e) = heightRange f := by
  refine le_antisymm ((heightRange_le_iff _ _).mpr fun u v ↦ ?_)
    ((heightRange_le_iff _ _).mpr fun x y ↦ ?_)
  · exact sub_le_heightRange f (e u) (e v)
  · simpa using sub_le_heightRange (f ∘ e) (e.symm x) (e.symm y)

end HeightRange

/-! ### 3. Finite Enumeration and Symmetries of Rooted Height Functions -/

section Enumeration

/-- Along any walk in `G`, a Lipschitz height function changes by at most the walk length. -/
theorem abs_sub_le_walk_length_of_isLipschitzHeight {V : Type*} {G : SimpleGraph V}
    {f : V → ℤ} (hf : isLipschitzHeight G f) {u v : V} (p : G.Walk u v) :
    |f u - f v| ≤ (p.length : ℤ) := by
  induction p with
  | nil => simp
  | @cons a b c hab q ih =>
    rw [Walk.length_cons, Nat.cast_add, Nat.cast_one]
    calc
      |f a - f c| = |(f a - f b) + (f b - f c)| := by ring_nf
      _ ≤ |f a - f b| + |f b - f c| := abs_add_le _ _
      _ ≤ 1 + (q.length : ℤ) := add_le_add (hf hab) ih
      _ = (q.length : ℤ) + 1 := add_comm _ _

/-- On a connected graph, any lazy height function rooted at `o` satisfies
`|f v| ≤ G.dist o v`. -/
theorem abs_le_dist_of_isLazyHeight {V : Type*} {G : SimpleGraph V} (hconn : G.Connected)
    {o : V} {f : V → ℤ} (hf : isLazyHeight G o f) (v : V) :
    |f v| ≤ (G.dist o v : ℤ) := by
  obtain ⟨p, hp⟩ := hconn.exists_walk_length_eq_dist o v
  simpa [hf.1, hp] using abs_sub_le_walk_length_of_isLipschitzHeight hf.isLipschitzHeight p

/-- On a finite connected graph, any lazy height function rooted at `o` satisfies
`|f v| ≤ Fintype.card V`. -/
theorem abs_le_card_of_isLazyHeight {V : Type*} [Fintype V] {G : SimpleGraph V}
    (hconn : G.Connected) {o : V} {f : V → ℤ} (hf : isLazyHeight G o f) (v : V) :
    |f v| ≤ (Fintype.card V : ℤ) := by
  obtain ⟨p, hp, _⟩ := hconn.exists_path_of_dist o v
  have h1 := abs_sub_le_walk_length_of_isLipschitzHeight hf.isLipschitzHeight p
  have h2 : (p.length : ℤ) ≤ Fintype.card V := Int.ofNat_le.mpr (le_of_lt hp.length_lt)
  simpa [hf.1] using h1.trans h2

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}

/-- The finite set of rooted lazy height functions on `G` at root `o`, carved out from
functions bounded in absolute value by `Fintype.card V`. -/
noncomputable def lazyHeights (G : SimpleGraph V) (o : V) : Finset (V → ℤ) := by
  classical
  exact (Fintype.piFinset (fun _ : V ↦
    Finset.Icc (-(Fintype.card V : ℤ)) (Fintype.card V))).filter (isLazyHeight G o)

/-- Unfolding lemma for `lazyHeights`. -/
theorem lazyHeights_def (G : SimpleGraph V) (o : V) :
    lazyHeights G o = by
      classical
      exact (Fintype.piFinset (fun _ : V ↦
        Finset.Icc (-(Fintype.card V : ℤ)) (Fintype.card V))).filter (isLazyHeight G o) :=
  rfl

/-- The finite set of rooted standard height functions on `G` at root `o`. -/
noncomputable def standardHeights (G : SimpleGraph V) (o : V) : Finset (V → ℤ) := by
  classical
  exact (lazyHeights G o).filter (isStandardHeight G o)

/-- Unfolding lemma for `standardHeights`. -/
theorem standardHeights_def (G : SimpleGraph V) (o : V) :
    standardHeights G o = by
      classical
      exact (lazyHeights G o).filter (isStandardHeight G o) :=
  rfl

/-- On a connected graph, `lazyHeights G o` contains precisely the lazy height functions
rooted at `o`. -/
@[simp]
theorem mem_lazyHeights_iff (hconn : G.Connected) {o : V} {f : V → ℤ} :
    f ∈ lazyHeights G o ↔ isLazyHeight G o f := by
  classical
  rw [lazyHeights_def, Finset.mem_filter, Fintype.mem_piFinset]
  exact ⟨fun h ↦ h.2, fun hf ↦ ⟨fun v ↦ Finset.mem_Icc.mpr
    (abs_le.mp (abs_le_card_of_isLazyHeight hconn hf v)), hf⟩⟩

/-- On a connected graph, `standardHeights G o` contains precisely the standard height functions
rooted at `o`. -/
@[simp]
theorem mem_standardHeights_iff (hconn : G.Connected) {o : V} {f : V → ℤ} :
    f ∈ standardHeights G o ↔ isStandardHeight G o f := by
  classical
  rw [standardHeights_def, Finset.mem_filter, mem_lazyHeights_iff hconn]
  exact and_iff_right_of_imp isStandardHeight.isLazyHeight

/-- Every standard height function belongs to `lazyHeights G o`. -/
theorem standardHeights_subset_lazyHeights (G : SimpleGraph V) (o : V) :
    standardHeights G o ⊆ lazyHeights G o := by
  classical
  exact Finset.filter_subset _ _

/-- On a connected graph, the set of rooted lazy height functions is always nonempty. -/
theorem lazyHeights_nonempty (hconn : G.Connected) (o : V) :
    (lazyHeights G o).Nonempty :=
  ⟨0, (mem_lazyHeights_iff hconn).mpr (isLazyHeight_zero G o)⟩

/-- On a connected graph, the set of rooted standard height functions is nonempty if and only if
`G` is bipartite. -/
theorem standardHeights_nonempty_iff (hconn : G.Connected) (o : V) :
    (standardHeights G o).Nonempty ↔ G.IsBipartite := by
  refine ⟨fun ⟨f, hf⟩ ↦ ((mem_standardHeights_iff hconn).mp hf).isBipartite, fun hbip ↦ ?_⟩
  obtain ⟨f, hf⟩ := exists_isStandardHeight_of_isBipartite hconn hbip o
  exact ⟨f, (mem_standardHeights_iff hconn).mpr hf⟩

/-- Range-preserving bijection between standard height functions rooted at `o` and those rooted
at `o'` given by `f ↦ f - f o'`. -/
noncomputable def rerootStandardEquiv (hconn : G.Connected) (o o' : V) :
    {f : V → ℤ // f ∈ standardHeights G o} ≃ {f : V → ℤ // f ∈ standardHeights G o'} where
  toFun f := ⟨fun v ↦ f.1 v - f.1 o', (mem_standardHeights_iff hconn).mpr
    (isStandardHeight_sub_const ((mem_standardHeights_iff hconn).mp f.2) o')⟩
  invFun g := ⟨fun v ↦ g.1 v - g.1 o, (mem_standardHeights_iff hconn).mpr
    (isStandardHeight_sub_const ((mem_standardHeights_iff hconn).mp g.2) o)⟩
  left_inv f := by ext v; simp [((mem_standardHeights_iff hconn).mp f.2).1]
  right_inv g := by ext v; simp [((mem_standardHeights_iff hconn).mp g.2).1]

/-- Application rule for `rerootStandardEquiv`. -/
@[simp]
theorem rerootStandardEquiv_apply (hconn : G.Connected) (o o' : V)
    (f : {f : V → ℤ // f ∈ standardHeights G o}) (v : V) :
    (rerootStandardEquiv hconn o o' f).1 v = f.1 v - f.1 o' :=
  rfl

/-- Inverse application rule for `rerootStandardEquiv`. -/
@[simp]
theorem rerootStandardEquiv_symm_apply (hconn : G.Connected) (o o' : V)
    (g : {f : V → ℤ // f ∈ standardHeights G o'}) (v : V) :
    ((rerootStandardEquiv hconn o o').symm g).1 v = g.1 v - g.1 o :=
  rfl

/-- Rerooting preserves `heightRange` on standard height functions. -/
theorem heightRange_rerootStandardEquiv [Nonempty V] (hconn : G.Connected) (o o' : V)
    (f : {f : V → ℤ // f ∈ standardHeights G o}) :
    heightRange (rerootStandardEquiv hconn o o' f).1 = heightRange f.1 :=
  heightRange_sub_const f.1 (f.1 o')

/-- Range-preserving bijection between lazy height functions rooted at `o` and those rooted at
`o'` given by `f ↦ f - f o'`. -/
noncomputable def rerootLazyEquiv (hconn : G.Connected) (o o' : V) :
    {f : V → ℤ // f ∈ lazyHeights G o} ≃ {f : V → ℤ // f ∈ lazyHeights G o'} where
  toFun f := ⟨fun v ↦ f.1 v - f.1 o', (mem_lazyHeights_iff hconn).mpr
    (isLazyHeight_sub_const ((mem_lazyHeights_iff hconn).mp f.2) o')⟩
  invFun g := ⟨fun v ↦ g.1 v - g.1 o, (mem_lazyHeights_iff hconn).mpr
    (isLazyHeight_sub_const ((mem_lazyHeights_iff hconn).mp g.2) o)⟩
  left_inv f := by ext v; simp [((mem_lazyHeights_iff hconn).mp f.2).1]
  right_inv g := by ext v; simp [((mem_lazyHeights_iff hconn).mp g.2).1]

/-- Application rule for `rerootLazyEquiv`. -/
@[simp]
theorem rerootLazyEquiv_apply (hconn : G.Connected) (o o' : V)
    (f : {f : V → ℤ // f ∈ lazyHeights G o}) (v : V) :
    (rerootLazyEquiv hconn o o' f).1 v = f.1 v - f.1 o' :=
  rfl

/-- Inverse application rule for `rerootLazyEquiv`. -/
@[simp]
theorem rerootLazyEquiv_symm_apply (hconn : G.Connected) (o o' : V)
    (g : {f : V → ℤ // f ∈ lazyHeights G o'}) (v : V) :
    ((rerootLazyEquiv hconn o o').symm g).1 v = g.1 v - g.1 o :=
  rfl

/-- Rerooting preserves `heightRange` on lazy height functions. -/
theorem heightRange_rerootLazyEquiv [Nonempty V] (hconn : G.Connected) (o o' : V)
    (f : {f : V → ℤ // f ∈ lazyHeights G o}) :
    heightRange (rerootLazyEquiv hconn o o' f).1 = heightRange f.1 :=
  heightRange_sub_const f.1 (f.1 o')

/-- Connectedness is preserved under graph isomorphism. -/
theorem Iso.connected {V₁ V₂ : Type*} {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂}
    (hconn : G₁.Connected) (φ : G₁ ≃g G₂) : G₂.Connected :=
  { preconnected := fun u v ↦
      ⟨((hconn (φ.symm u) (φ.symm v)).some.map φ.toHom).copy
        (φ.apply_symm_apply u) (φ.apply_symm_apply v)⟩
    nonempty := hconn.nonempty.map φ }

/-- A graph isomorphism `φ : G₁ ≃g G₂` induces a bijection between standard height functions
rooted at `o₁` and those rooted at `φ o₁`. -/
noncomputable def isoStandardEquiv {V₁ V₂ : Type*} [Fintype V₁] [DecidableEq V₁]
    [Fintype V₂] [DecidableEq V₂] {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂}
    (hconn : G₁.Connected) (φ : G₁ ≃g G₂) (o₁ : V₁) :
    {f : V₁ → ℤ // f ∈ standardHeights G₁ o₁} ≃
      {g : V₂ → ℤ // g ∈ standardHeights G₂ (φ o₁)} where
  toFun f := ⟨f.1 ∘ φ.symm, (mem_standardHeights_iff (Iso.connected hconn φ)).mpr
    ⟨by simp [((mem_standardHeights_iff hconn).mp f.2).1], fun _ _ huv ↦
      ((mem_standardHeights_iff hconn).mp f.2).2 (φ.symm.map_rel_iff.mpr huv)⟩⟩
  invFun g := ⟨g.1 ∘ φ, (mem_standardHeights_iff hconn).mpr
    ⟨by simp [((mem_standardHeights_iff (Iso.connected hconn φ)).mp g.2).1], fun _ _ huv ↦
      ((mem_standardHeights_iff (Iso.connected hconn φ)).mp g.2).2 (φ.map_rel_iff.mpr huv)⟩⟩
  left_inv f := by ext v; simp
  right_inv g := by ext v; simp

/-- Application rule for `isoStandardEquiv`. -/
@[simp]
theorem isoStandardEquiv_apply {V₁ V₂ : Type*} [Fintype V₁] [DecidableEq V₁]
    [Fintype V₂] [DecidableEq V₂] {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂}
    (hconn : G₁.Connected) (φ : G₁ ≃g G₂) (o₁ : V₁)
    (f : {f : V₁ → ℤ // f ∈ standardHeights G₁ o₁}) (v₂ : V₂) :
    (isoStandardEquiv hconn φ o₁ f).1 v₂ = f.1 (φ.symm v₂) := rfl

/-- Inverse application rule for `isoStandardEquiv`. -/
@[simp]
theorem isoStandardEquiv_symm_apply {V₁ V₂ : Type*} [Fintype V₁] [DecidableEq V₁]
    [Fintype V₂] [DecidableEq V₂] {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂}
    (hconn : G₁.Connected) (φ : G₁ ≃g G₂) (o₁ : V₁)
    (g : {g : V₂ → ℤ // g ∈ standardHeights G₂ (φ o₁)}) (v₁ : V₁) :
    ((isoStandardEquiv hconn φ o₁).symm g).1 v₁ = g.1 (φ v₁) := rfl

/-- Transport along a graph isomorphism preserves `heightRange` on standard height functions. -/
theorem heightRange_isoStandardEquiv {V₁ V₂ : Type*} [Fintype V₁] [Nonempty V₁] [DecidableEq V₁]
    [Fintype V₂] [Nonempty V₂] [DecidableEq V₂] {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂}
    (hconn : G₁.Connected) (φ : G₁ ≃g G₂) (o₁ : V₁)
    (f : {f : V₁ → ℤ // f ∈ standardHeights G₁ o₁}) :
    heightRange (isoStandardEquiv hconn φ o₁ f).1 = heightRange f.1 :=
  heightRange_comp_equiv f.1 φ.symm.toEquiv

/-- A graph isomorphism `φ : G₁ ≃g G₂` induces a bijection between lazy height functions rooted
at `o₁` and those rooted at `φ o₁`. -/
noncomputable def isoLazyEquiv {V₁ V₂ : Type*} [Fintype V₁] [DecidableEq V₁]
    [Fintype V₂] [DecidableEq V₂] {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂}
    (hconn : G₁.Connected) (φ : G₁ ≃g G₂) (o₁ : V₁) :
    {f : V₁ → ℤ // f ∈ lazyHeights G₁ o₁} ≃
      {g : V₂ → ℤ // g ∈ lazyHeights G₂ (φ o₁)} where
  toFun f := ⟨f.1 ∘ φ.symm, (mem_lazyHeights_iff (Iso.connected hconn φ)).mpr
    ⟨by simp [((mem_lazyHeights_iff hconn).mp f.2).1], fun _ _ huv ↦
      ((mem_lazyHeights_iff hconn).mp f.2).2 (φ.symm.map_rel_iff.mpr huv)⟩⟩
  invFun g := ⟨g.1 ∘ φ, (mem_lazyHeights_iff hconn).mpr
    ⟨by simp [((mem_lazyHeights_iff (Iso.connected hconn φ)).mp g.2).1], fun _ _ huv ↦
      ((mem_lazyHeights_iff (Iso.connected hconn φ)).mp g.2).2 (φ.map_rel_iff.mpr huv)⟩⟩
  left_inv f := by ext v; simp
  right_inv g := by ext v; simp

/-- Application rule for `isoLazyEquiv`. -/
@[simp]
theorem isoLazyEquiv_apply {V₁ V₂ : Type*} [Fintype V₁] [DecidableEq V₁]
    [Fintype V₂] [DecidableEq V₂] {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂}
    (hconn : G₁.Connected) (φ : G₁ ≃g G₂) (o₁ : V₁)
    (f : {f : V₁ → ℤ // f ∈ lazyHeights G₁ o₁}) (v₂ : V₂) :
    (isoLazyEquiv hconn φ o₁ f).1 v₂ = f.1 (φ.symm v₂) := rfl

/-- Inverse application rule for `isoLazyEquiv`. -/
@[simp]
theorem isoLazyEquiv_symm_apply {V₁ V₂ : Type*} [Fintype V₁] [DecidableEq V₁]
    [Fintype V₂] [DecidableEq V₂] {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂}
    (hconn : G₁.Connected) (φ : G₁ ≃g G₂) (o₁ : V₁)
    (g : {g : V₂ → ℤ // g ∈ lazyHeights G₂ (φ o₁)}) (v₁ : V₁) :
    ((isoLazyEquiv hconn φ o₁).symm g).1 v₁ = g.1 (φ v₁) := rfl

/-- Transport along a graph isomorphism preserves `heightRange` on lazy height functions. -/
theorem heightRange_isoLazyEquiv {V₁ V₂ : Type*} [Fintype V₁] [Nonempty V₁] [DecidableEq V₁]
    [Fintype V₂] [Nonempty V₂] [DecidableEq V₂] {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂}
    (hconn : G₁.Connected) (φ : G₁ ≃g G₂) (o₁ : V₁)
    (f : {f : V₁ → ℤ // f ∈ lazyHeights G₁ o₁}) :
    heightRange (isoLazyEquiv hconn φ o₁ f).1 = heightRange f.1 :=
  heightRange_comp_equiv f.1 φ.symm.toEquiv

end Enumeration

/-! ### 4. Uniform Expected Ranges and PMF Realizations -/

section ExpectedRanges

/-- The uniform expected range `\widehat{h}(G)` of a standard height function on `G` (taking the
junk value `0` when `G` is empty or non-bipartite). -/
noncomputable def expectedStandardRange {V : Type*} [Fintype V] (G : SimpleGraph V) : ℝ := by
  classical
  exact if h : Nonempty V then
    let o := Classical.arbitrary V
    ((standardHeights G o).card : ℝ)⁻¹ * ∑ f ∈ standardHeights G o, (heightRange f : ℝ)
  else 0

/-- Unfolding lemma for `expectedStandardRange`. -/
theorem expectedStandardRange_def {V : Type*} [Fintype V] (G : SimpleGraph V) :
    expectedStandardRange G = by
      classical
      exact if h : Nonempty V then
        let o := Classical.arbitrary V
        ((standardHeights G o).card : ℝ)⁻¹ * ∑ f ∈ standardHeights G o, (heightRange f : ℝ)
      else 0 :=
  rfl

/-- The uniform expected range `h(G)` of a lazy height function on `G` (taking the junk value `0`
when `G` is empty). -/
noncomputable def expectedLazyRange {V : Type*} [Fintype V] (G : SimpleGraph V) : ℝ := by
  classical
  exact if h : Nonempty V then
    let o := Classical.arbitrary V
    ((lazyHeights G o).card : ℝ)⁻¹ * ∑ f ∈ lazyHeights G o, (heightRange f : ℝ)
  else 0

/-- Unfolding lemma for `expectedLazyRange`. -/
theorem expectedLazyRange_def {V : Type*} [Fintype V] (G : SimpleGraph V) :
    expectedLazyRange G = by
      classical
      exact if h : Nonempty V then
        let o := Classical.arbitrary V
        ((lazyHeights G o).card : ℝ)⁻¹ * ∑ f ∈ lazyHeights G o, (heightRange f : ℝ)
      else 0 :=
  rfl

private lemma standardHeights_decEq_congr {V : Type*} [Fintype V]
    (inst₁ inst₂ : DecidableEq V) {G : SimpleGraph V} (hconn : G.Connected) (o : V) :
    @standardHeights V _ inst₁ G o = @standardHeights V _ inst₂ G o := by
  ext f
  rw [@mem_standardHeights_iff V _ inst₁ G hconn o f,
    @mem_standardHeights_iff V _ inst₂ G hconn o f]

private lemma lazyHeights_decEq_congr {V : Type*} [Fintype V]
    (inst₁ inst₂ : DecidableEq V) {G : SimpleGraph V} (hconn : G.Connected) (o : V) :
    @lazyHeights V _ inst₁ G o = @lazyHeights V _ inst₂ G o := by
  ext f
  rw [@mem_lazyHeights_iff V _ inst₁ G hconn o f,
    @mem_lazyHeights_iff V _ inst₂ G hconn o f]

private lemma finset_bij_average {α β : Type*} {s : Finset α} {t : Finset β}
    (e : {x // x ∈ s} ≃ {y // y ∈ t}) {w₁ : α → ℝ} {w₂ : β → ℝ}
    (hw : ∀ x : {x // x ∈ s}, w₁ x.1 = w₂ (e x).1) :
    (s.card : ℝ)⁻¹ * ∑ x ∈ s, w₁ x = (t.card : ℝ)⁻¹ * ∑ y ∈ t, w₂ y := by
  have hcard : s.card = t.card :=
    Finset.card_bij (fun x hx ↦ (e ⟨x, hx⟩).1) (fun x hx ↦ (e ⟨x, hx⟩).2)
      (fun _ _ _ _ h ↦ Subtype.ext_iff.mp (e.injective (Subtype.ext h)))
      (fun y hy ↦ ⟨(e.symm ⟨y, hy⟩).1, (e.symm ⟨y, hy⟩).2,
        Subtype.ext_iff.mp (e.apply_symm_apply ⟨y, hy⟩)⟩)
  have hsum : ∑ x ∈ s, w₁ x = ∑ y ∈ t, w₂ y :=
    Finset.sum_bij (fun x hx ↦ (e ⟨x, hx⟩).1) (fun x hx ↦ (e ⟨x, hx⟩).2)
      (fun _ _ _ _ h ↦ Subtype.ext_iff.mp (e.injective (Subtype.ext h)))
      (fun y hy ↦ ⟨(e.symm ⟨y, hy⟩).1, (e.symm ⟨y, hy⟩).2,
        Subtype.ext_iff.mp (e.apply_symm_apply ⟨y, hy⟩)⟩)
      (fun x hx ↦ hw ⟨x, hx⟩)
  rw [hcard, hsum]

/-- For any connected graph `G` and any root `o : V`, `expectedStandardRange G` equals the
average of `heightRange f` over `standardHeights G o`. -/
theorem expectedStandardRange_eq {V : Type*} [Fintype V] [Nonempty V] [DecidableEq V]
    {G : SimpleGraph V} (hconn : G.Connected) (o : V) :
    expectedStandardRange G =
      ((standardHeights G o).card : ℝ)⁻¹ * ∑ f ∈ standardHeights G o, (heightRange f : ℝ) := by
  classical
  rw [expectedStandardRange_def, dite_eq_left (inferInstance : Nonempty V)]
  dsimp only
  set o₀ := Classical.arbitrary V
  rw [standardHeights_decEq_congr (Classical.decEq V) inferInstance hconn o₀]
  exact finset_bij_average (rerootStandardEquiv hconn o₀ o)
    (fun f ↦ congrArg Nat.cast (heightRange_rerootStandardEquiv hconn o₀ o f).symm)

/-- For any connected graph `G` and any root `o : V`, `expectedLazyRange G` equals the average
of `heightRange f` over `lazyHeights G o`. -/
theorem expectedLazyRange_eq {V : Type*} [Fintype V] [Nonempty V] [DecidableEq V]
    {G : SimpleGraph V} (hconn : G.Connected) (o : V) :
    expectedLazyRange G =
      ((lazyHeights G o).card : ℝ)⁻¹ * ∑ f ∈ lazyHeights G o, (heightRange f : ℝ) := by
  classical
  rw [expectedLazyRange_def, dite_eq_left (inferInstance : Nonempty V)]
  dsimp only
  set o₀ := Classical.arbitrary V
  rw [lazyHeights_decEq_congr (Classical.decEq V) inferInstance hconn o₀]
  exact finset_bij_average (rerootLazyEquiv hconn o₀ o)
    (fun f ↦ congrArg Nat.cast (heightRange_rerootLazyEquiv hconn o₀ o f).symm)

/-- The uniform expected standard range is nonnegative. -/
theorem expectedStandardRange_nonneg {V : Type*} [Fintype V] (G : SimpleGraph V) :
    0 ≤ expectedStandardRange G := by
  classical
  rw [expectedStandardRange_def]
  split_ifs
  · exact mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))
      (Finset.sum_nonneg fun _ _ ↦ Nat.cast_nonneg _)
  · exact le_rfl

/-- The uniform expected lazy range is nonnegative. -/
theorem expectedLazyRange_nonneg {V : Type*} [Fintype V] (G : SimpleGraph V) :
    0 ≤ expectedLazyRange G := by
  classical
  rw [expectedLazyRange_def]
  split_ifs
  · exact mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))
      (Finset.sum_nonneg fun _ _ ↦ Nat.cast_nonneg _)
  · exact le_rfl

/-- Any graph with at most one vertex has expected standard range `0`. -/
theorem expectedStandardRange_of_card_le_one {V : Type*} [Fintype V] (G : SimpleGraph V)
    (hcard : Fintype.card V ≤ 1) : expectedStandardRange G = 0 := by
  classical
  rw [expectedStandardRange_def]
  split_ifs
  · dsimp only
    have hsub : Subsingleton V := Fintype.card_le_one_iff_subsingleton.mp hcard
    rw [Finset.sum_eq_zero, mul_zero]
    intro f _
    rw [(heightRange_eq_zero_iff f).mpr fun u v ↦ congrArg f (Subsingleton.elim u v), Nat.cast_zero]
  · rfl

/-- Any graph with at most one vertex has expected lazy range `0`. -/
theorem expectedLazyRange_of_card_le_one {V : Type*} [Fintype V] (G : SimpleGraph V)
    (hcard : Fintype.card V ≤ 1) : expectedLazyRange G = 0 := by
  classical
  rw [expectedLazyRange_def]
  split_ifs
  · dsimp only
    have hsub : Subsingleton V := Fintype.card_le_one_iff_subsingleton.mp hcard
    rw [Finset.sum_eq_zero, mul_zero]
    intro f _
    rw [(heightRange_eq_zero_iff f).mpr fun u v ↦ congrArg f (Subsingleton.elim u v), Nat.cast_zero]
  · rfl

/-- The uniform probability mass function on `standardHeights G o` for a connected bipartite
graph `G`. -/
noncomputable def standardHeightPMF {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} (hconn : G.Connected) (hbip : G.IsBipartite) (o : V) : PMF (V → ℤ) :=
  PMF.ofFinset
    (fun f ↦ if f ∈ standardHeights G o then ((standardHeights G o).card : ℝ≥0∞)⁻¹ else 0)
    (standardHeights G o)
    (by
      rw [Finset.sum_congr rfl (fun f hf ↦ ite_eq_left hf), Finset.sum_const, nsmul_eq_mul]
      exact ENNReal.mul_inv_cancel
        (Nat.cast_ne_zero.2 ((standardHeights_nonempty_iff hconn o).2 hbip).card_pos.ne')
        (ENNReal.natCast_ne_top _))
    (fun _ hf ↦ ite_eq_right hf)

/-- Pointwise evaluation of `standardHeightPMF`. -/
@[simp]
theorem standardHeightPMF_apply {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} (hconn : G.Connected) (hbip : G.IsBipartite) (o : V) (f : V → ℤ) :
    standardHeightPMF hconn hbip o f =
      if f ∈ standardHeights G o then ((standardHeights G o).card : ℝ≥0∞)⁻¹ else 0 :=
  rfl

/-- The support of `standardHeightPMF hconn hbip o` is `standardHeights G o`. -/
@[simp]
theorem support_standardHeightPMF {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} (hconn : G.Connected) (hbip : G.IsBipartite) (o : V) :
    (standardHeightPMF hconn hbip o).support = (standardHeights G o : Set (V → ℤ)) := by
  ext f
  simp [PMF.mem_support_iff]

/-- The uniform probability mass function on `lazyHeights G o` for a connected graph `G`. -/
noncomputable def lazyHeightPMF {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} (hconn : G.Connected) (o : V) : PMF (V → ℤ) :=
  PMF.ofFinset
    (fun f ↦ if f ∈ lazyHeights G o then ((lazyHeights G o).card : ℝ≥0∞)⁻¹ else 0)
    (lazyHeights G o)
    (by
      rw [Finset.sum_congr rfl (fun f hf ↦ ite_eq_left hf), Finset.sum_const, nsmul_eq_mul]
      exact ENNReal.mul_inv_cancel
        (Nat.cast_ne_zero.2 (lazyHeights_nonempty hconn o).card_pos.ne')
        (ENNReal.natCast_ne_top _))
    (fun _ hf ↦ ite_eq_right hf)

/-- Pointwise evaluation of `lazyHeightPMF`. -/
@[simp]
theorem lazyHeightPMF_apply {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} (hconn : G.Connected) (o : V) (f : V → ℤ) :
    lazyHeightPMF hconn o f =
      if f ∈ lazyHeights G o then ((lazyHeights G o).card : ℝ≥0∞)⁻¹ else 0 :=
  rfl

/-- The support of `lazyHeightPMF hconn o` is `lazyHeights G o`. -/
@[simp]
theorem support_lazyHeightPMF {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} (hconn : G.Connected) (o : V) :
    (lazyHeightPMF hconn o).support = (lazyHeights G o : Set (V → ℤ)) := by
  ext f
  simp [PMF.mem_support_iff]

private lemma integrable_of_finite_support_pmf {α : Type*} [MeasurableSpace α]
    [MeasurableSingletonClass α] (p : PMF α) (hp : p.support.Finite) (g : α → ℝ) :
    MeasureTheory.Integrable g p.toMeasure := by
  have hon : MeasureTheory.IntegrableOn g p.support p.toMeasure :=
    MeasureTheory.IntegrableOn.of_finite hp
  rwa [MeasureTheory.IntegrableOn, p.restrict_toMeasure_support] at hon

/-- Integration against `(standardHeightPMF hconn hbip o).toMeasure` averages `g` uniformly
over `standardHeights G o`. -/
theorem integral_standardHeightPMF {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} (hconn : G.Connected) (hbip : G.IsBipartite) (o : V)
    (g : (V → ℤ) → ℝ) :
    ∫ f, g f ∂(standardHeightPMF hconn hbip o).toMeasure =
      ((standardHeights G o).card : ℝ)⁻¹ * ∑ f ∈ standardHeights G o, g f := by
  let p := standardHeightPMF hconn hbip o
  have hint := integrable_of_finite_support_pmf p
    (by rw [support_standardHeightPMF]; exact Finset.finite_toSet _) g
  rw [PMF.integral_eq_tsum p _ hint,
    tsum_eq_sum (s := standardHeights G o) (fun f hf ↦ by simp [p, hf]), Finset.mul_sum]
  exact Finset.sum_congr rfl fun f hf ↦ by simp [p, hf, smul_eq_mul]

/-- Integration against `(lazyHeightPMF hconn o).toMeasure` averages `g` uniformly over
`lazyHeights G o`. -/
theorem integral_lazyHeightPMF {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} (hconn : G.Connected) (o : V) (g : (V → ℤ) → ℝ) :
    ∫ f, g f ∂(lazyHeightPMF hconn o).toMeasure =
      ((lazyHeights G o).card : ℝ)⁻¹ * ∑ f ∈ lazyHeights G o, g f := by
  let p := lazyHeightPMF hconn o
  have hint := integrable_of_finite_support_pmf p
    (by rw [support_lazyHeightPMF]; exact Finset.finite_toSet _) g
  rw [PMF.integral_eq_tsum p _ hint,
    tsum_eq_sum (s := lazyHeights G o) (fun f hf ↦ by simp [p, hf]), Finset.mul_sum]
  exact Finset.sum_congr rfl fun f hf ↦ by simp [p, hf, smul_eq_mul]

/-- On a connected bipartite graph, `expectedStandardRange G` equals the expectation of
`heightRange` under `(standardHeightPMF hconn hbip o).toMeasure`. -/
theorem expectedStandardRange_eq_pmf {V : Type*} [Fintype V] [Nonempty V] [DecidableEq V]
    {G : SimpleGraph V} (hconn : G.Connected) (hbip : G.IsBipartite) (o : V) :
    expectedStandardRange G =
      ∫ f, (heightRange f : ℝ) ∂(standardHeightPMF hconn hbip o).toMeasure := by
  rw [integral_standardHeightPMF, expectedStandardRange_eq hconn o]

/-- On a connected graph, `expectedLazyRange G` equals the expectation of `heightRange` under
`(lazyHeightPMF hconn o).toMeasure`. -/
theorem expectedLazyRange_eq_pmf {V : Type*} [Fintype V] [Nonempty V] [DecidableEq V]
    {G : SimpleGraph V} (hconn : G.Connected) (o : V) :
    expectedLazyRange G =
      ∫ f, (heightRange f : ℝ) ∂(lazyHeightPMF hconn o).toMeasure := by
  rw [integral_lazyHeightPMF, expectedLazyRange_eq hconn o]

/-- Graph isomorphisms preserve `expectedStandardRange`. -/
theorem Iso.expectedStandardRange_eq {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂} (hconn : G₁.Connected) (φ : G₁ ≃g G₂) :
    expectedStandardRange G₁ = expectedStandardRange G₂ := by
  classical
  have : Nonempty V₁ := hconn.nonempty
  have hconn₂ : G₂.Connected := Iso.connected hconn φ
  have : Nonempty V₂ := hconn₂.nonempty
  obtain ⟨o₁⟩ := hconn.nonempty
  rw [Papers.arxiv_2609_19728.expectedStandardRange_eq hconn o₁,
    Papers.arxiv_2609_19728.expectedStandardRange_eq hconn₂ (φ o₁)]
  exact finset_bij_average (isoStandardEquiv hconn φ o₁)
    (fun f ↦ congrArg Nat.cast (heightRange_isoStandardEquiv hconn φ o₁ f).symm)

/-- Graph isomorphisms preserve `expectedLazyRange`. -/
theorem Iso.expectedLazyRange_eq {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂} (hconn : G₁.Connected) (φ : G₁ ≃g G₂) :
    expectedLazyRange G₁ = expectedLazyRange G₂ := by
  classical
  have : Nonempty V₁ := hconn.nonempty
  have hconn₂ : G₂.Connected := Iso.connected hconn φ
  have : Nonempty V₂ := hconn₂.nonempty
  obtain ⟨o₁⟩ := hconn.nonempty
  rw [Papers.arxiv_2609_19728.expectedLazyRange_eq hconn o₁,
    Papers.arxiv_2609_19728.expectedLazyRange_eq hconn₂ (φ o₁)]
  exact finset_bij_average (isoLazyEquiv hconn φ o₁)
    (fun f ↦ congrArg Nat.cast (heightRange_isoLazyEquiv hconn φ o₁ f).symm)

end ExpectedRanges

/-! ### 5. Simple Random Walk Expected Range and Path Graph Identities -/

section RandomWalkAndPaths

/-- Position at step `k` of a simple symmetric walk with `±1` increments encoded by
`steps : Fin m → Bool`. -/
def walkPartialSum {m : ℕ} (steps : Fin m → Bool) (k : ℕ) : ℤ :=
  ∑ i : Fin m, if (i : ℕ) < k then (if steps i then (1 : ℤ) else -1) else 0

/-- Unfolding lemma for `walkPartialSum`. -/
theorem walkPartialSum_def {m : ℕ} (steps : Fin m → Bool) (k : ℕ) :
    walkPartialSum steps k =
      ∑ i : Fin m, if (i : ℕ) < k then (if steps i then (1 : ℤ) else -1) else 0 :=
  rfl

/-- At time `0`, the walk partial sum is `0`. -/
@[simp]
theorem walkPartialSum_zero {m : ℕ} (steps : Fin m → Bool) :
    walkPartialSum steps 0 = 0 := by
  simp [walkPartialSum_def]

private lemma partialSum_succ_of_lt {m : ℕ} (w : Fin m → ℤ) {k : ℕ} (hk : k < m) :
    (∑ i : Fin m, if (i : ℕ) < k + 1 then w i else 0) =
      (∑ i : Fin m, if (i : ℕ) < k then w i else 0) + w ⟨k, hk⟩ := by
  have hsplit : ∀ i : Fin m,
      (if (i : ℕ) < k + 1 then w i else 0) =
        (if (i : ℕ) < k then w i else 0) + (if i = ⟨k, hk⟩ then w ⟨k, hk⟩ else 0) := by
    intro i
    by_cases hij : i = ⟨k, hk⟩
    · subst hij; simp
    · have hne : (i : ℕ) ≠ k := fun h ↦ hij (Fin.ext h)
      have hlt : ((i : ℕ) < k + 1) ↔ ((i : ℕ) < k) := by omega
      simp [hij, hlt]
  simp_rw [hsplit, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

/-- Step recurrence for `walkPartialSum`. -/
theorem walkPartialSum_succ {m : ℕ} (steps : Fin m → Bool) (k : ℕ) :
    walkPartialSum steps (k + 1) =
      walkPartialSum steps k +
        if hk : k < m then (if steps ⟨k, hk⟩ then (1 : ℤ) else -1) else 0 := by
  rw [walkPartialSum_def, walkPartialSum_def]
  by_cases hk : k < m
  · rw [dite_eq_left hk]
    exact partialSum_succ_of_lt (fun i ↦ if steps i then (1 : ℤ) else -1) hk
  · rw [dite_eq_right hk, add_zero]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hi : (i : ℕ) < m := i.2
    have hlt : ((i : ℕ) < k + 1) ↔ ((i : ℕ) < k) := by omega
    simp_rw [hlt]

/-- Step recurrence for `walkPartialSum` at a valid step index `k < m`. -/
theorem walkPartialSum_succ_of_lt {m : ℕ} (steps : Fin m → Bool) {k : ℕ} (hk : k < m) :
    walkPartialSum steps (k + 1) =
      walkPartialSum steps k + if steps ⟨k, hk⟩ then (1 : ℤ) else -1 := by
  rw [walkPartialSum_succ, dite_eq_left hk]

/-- Once `m ≤ k`, `walkPartialSum steps k` is constant and equals `walkPartialSum steps m`. -/
theorem walkPartialSum_of_le {m : ℕ} (steps : Fin m → Bool) {k : ℕ} (hk : m ≤ k) :
    walkPartialSum steps k = walkPartialSum steps m := by
  rw [walkPartialSum_def, walkPartialSum_def]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hi : (i : ℕ) < m := i.2
  simp [hi, lt_of_lt_of_le hi hk]

/-- The range `max_{0 ≤ k ≤ m} S_k - min_{0 ≤ k ≤ m} S_k` of an `m`-step walk. -/
def walkRange {m : ℕ} (steps : Fin m → Bool) : ℕ :=
  heightRange (fun v : Fin (m + 1) ↦ walkPartialSum steps v.val)

/-- Unfolding lemma for `walkRange`. -/
theorem walkRange_def {m : ℕ} (steps : Fin m → Bool) :
    walkRange steps = heightRange (fun v : Fin (m + 1) ↦ walkPartialSum steps v.val) :=
  rfl

/-- Every `0`-step walk has range `0`. -/
@[simp]
theorem walkRange_zero (steps : Fin 0 → Bool) :
    walkRange steps = 0 := by
  rw [walkRange_def, heightRange_eq_zero_iff]
  intro u v
  fin_cases u; fin_cases v; rfl

/-- Every `1`-step walk has range `1`. -/
@[simp]
theorem walkRange_one (steps : Fin 1 → Bool) :
    walkRange steps = 1 := by
  rw [walkRange_def]
  have h0 : walkPartialSum steps 0 = 0 := walkPartialSum_zero steps
  have h1 : walkPartialSum steps 1 = if steps 0 then 1 else -1 := by
    rw [walkPartialSum_succ_of_lt steps Nat.zero_lt_one, walkPartialSum_zero, zero_add]
    rfl
  cases h : steps 0
  · refine le_antisymm ((heightRange_le_iff _ _).mpr fun u v ↦ ?_) ?_
    · fin_cases u <;> fin_cases v <;> simp [h0, h1, h]
    · have hsub := sub_le_heightRange (fun v : Fin 2 ↦ walkPartialSum steps v.val) 0 1
      change walkPartialSum steps 0 - walkPartialSum steps 1 ≤ _ at hsub
      rw [h0, h1, h] at hsub
      simp only [Bool.false_eq_true, ↓reduceIte] at hsub
      exact Int.ofNat_le.mp hsub
  · refine le_antisymm ((heightRange_le_iff _ _).mpr fun u v ↦ ?_) ?_
    · fin_cases u <;> fin_cases v <;> simp [h0, h1, h]
    · have hsub := sub_le_heightRange (fun v : Fin 2 ↦ walkPartialSum steps v.val) 1 0
      change walkPartialSum steps 1 - walkPartialSum steps 0 ≤ _ at hsub
      rw [h0, h1, h] at hsub
      simp only [↓reduceIte] at hsub
      exact Int.ofNat_le.mp hsub

/-- The expected range `b_m` of an `m`-step simple symmetric random walk started at `0`. -/
noncomputable def walkExpectedRange (m : ℕ) : ℝ :=
  (2 : ℝ)⁻¹ ^ m * ∑ steps : Fin m → Bool, (walkRange steps : ℝ)

/-- Unfolding lemma for `walkExpectedRange`. -/
theorem walkExpectedRange_def (m : ℕ) :
    walkExpectedRange m = (2 : ℝ)⁻¹ ^ m * ∑ steps : Fin m → Bool, (walkRange steps : ℝ) :=
  rfl

/-- The expected range of a `0`-step walk is `0`. -/
@[simp]
theorem walkExpectedRange_zero :
    walkExpectedRange 0 = 0 := by
  simp [walkExpectedRange_def]

/-- The expected range of a `1`-step walk is `1`. -/
@[simp]
theorem walkExpectedRange_one :
    walkExpectedRange 1 = 1 := by
  rw [walkExpectedRange_def]
  simp only [pow_one, walkRange_one, Nat.cast_one, Finset.sum_const, Finset.card_univ,
    Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, nsmul_eq_mul, mul_one]
  norm_num

/-- The expected range of an `m`-step walk is nonnegative. -/
theorem walkExpectedRange_nonneg (m : ℕ) :
    0 ≤ walkExpectedRange m :=
  mul_nonneg (pow_nonneg (by norm_num) _) (Finset.sum_nonneg fun _ _ ↦ Nat.cast_nonneg _)

private def stepsToStandardEquiv (m : ℕ) :
    (Fin m → Bool) ≃ {f : Fin (m + 1) → ℤ // f ∈ standardHeights (pathGraph (m + 1)) 0} where
  toFun steps := ⟨fun v : Fin (m + 1) ↦ walkPartialSum steps v.val, by
    rw [mem_standardHeights_iff (connected_pathGraph_add_one m), isStandardHeight_iff]
    refine ⟨by simp, fun u v huv ↦ ?_⟩
    rw [pathGraph_adj] at huv
    rcases huv with huv | huv
    · have hu : u.val < m := by omega
      have hv : v = ⟨u.val + 1, by omega⟩ := Fin.ext huv.symm
      rw [hv, walkPartialSum_succ_of_lt steps hu]
      cases steps ⟨u.val, hu⟩ <;> simp
    · have hv : v.val < m := by omega
      have hu : u = ⟨v.val + 1, by omega⟩ := Fin.ext huv.symm
      rw [hu, walkPartialSum_succ_of_lt steps hv]
      cases steps ⟨v.val, hv⟩ <;> simp⟩
  invFun f := fun i : Fin m ↦
    decide (0 < f.1 ⟨i.val + 1, by omega⟩ - f.1 ⟨i.val, by omega⟩)
  left_inv steps := by
    ext i
    dsimp only
    simp_rw [walkPartialSum_succ_of_lt steps i.2]
    cases steps i <;> simp
  right_inv f := by
    ext v
    have hf := (mem_standardHeights_iff (connected_pathGraph_add_one m)).mp f.2
    suffices ∀ (k : ℕ) (hk : k < m + 1),
        walkPartialSum (fun i : Fin m ↦
          decide (0 < f.1 ⟨i.val + 1, by omega⟩ - f.1 ⟨i.val, by omega⟩)) k = f.1 ⟨k, hk⟩ from
      this v.val v.2
    intro k
    induction k with
    | zero => intro hk; rw [walkPartialSum_zero]; exact hf.1.symm
    | succ k ih =>
      intro hk
      have hk' : k < m := by omega
      rw [walkPartialSum_succ_of_lt _ hk', ih (Nat.lt_succ_of_lt hk')]
      have hadj : (pathGraph (m + 1)).Adj ⟨k, Nat.lt_succ_of_lt hk'⟩ ⟨k + 1, hk⟩ :=
        pathGraph_adj.mpr (Or.inl rfl)
      rcases (abs_eq zero_le_one).mp (hf.2 hadj) with h | h
      · have hlt : ¬ (0 < f.1 ⟨k + 1, hk⟩ - f.1 ⟨k, Nat.lt_succ_of_lt hk'⟩) := by omega
        rw [decide_eq_false hlt]
        simp; omega
      · have hlt : 0 < f.1 ⟨k + 1, hk⟩ - f.1 ⟨k, Nat.lt_succ_of_lt hk'⟩ := by omega
        rw [decide_eq_true hlt]
        simp; omega

/-- On the path graph `pathGraph (m + 1)` with `m + 1` vertices, `expectedStandardRange` equals
the expected range `walkExpectedRange m` of an `m`-step simple random walk. -/
theorem expectedStandardRange_pathGraph (m : ℕ) :
    expectedStandardRange (pathGraph (m + 1)) = walkExpectedRange m := by
  rw [expectedStandardRange_eq (connected_pathGraph_add_one m) 0, walkExpectedRange_def]
  let e := stepsToStandardEquiv m
  have hcard : ((standardHeights (pathGraph (m + 1)) 0).card : ℝ) = (2 : ℝ) ^ m := by
    have hb : (standardHeights (pathGraph (m + 1)) 0).card = Fintype.card (Fin m → Bool) :=
      Finset.card_bij (fun f hf ↦ e.symm ⟨f, hf⟩) (fun _ _ ↦ Finset.mem_univ _)
        (fun _ _ _ _ h ↦ Subtype.ext_iff.mp (e.symm.injective h))
        (fun s _ ↦ ⟨(e s).1, (e s).2, e.symm_apply_apply s⟩)
    rw [hb, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
    norm_num
  have hsum : ∑ f ∈ standardHeights (pathGraph (m + 1)) 0, (heightRange f : ℝ) =
      ∑ steps : Fin m → Bool, (walkRange steps : ℝ) := by
    symm
    refine Finset.sum_bij (fun s _ ↦ (e s).1) (fun s _ ↦ (e s).2)
      (fun s₁ _ s₂ _ h ↦ e.injective (Subtype.ext h))
      (fun f hf ↦ ⟨e.symm ⟨f, hf⟩, Finset.mem_univ _,
        Subtype.ext_iff.mp (e.apply_symm_apply ⟨f, hf⟩)⟩)
      (fun _ _ ↦ rfl)
  rw [hcard, hsum, inv_pow]

private def lazyStepVal : Option Bool → ℤ
  | none => 0
  | some true => 1
  | some false => -1

private lemma abs_lazyStepVal_le_one (x : Option Bool) : |lazyStepVal x| ≤ 1 := by
  rcases x with _ | b
  · simp [lazyStepVal]
  · cases b <;> simp [lazyStepVal]

private def lazyPartialSum {d : ℕ} (u : Fin d → Option Bool) (k : ℕ) : ℤ :=
  ∑ i : Fin d, if (i : ℕ) < k then lazyStepVal (u i) else 0

private lemma lazyPartialSum_succ_of_lt {d : ℕ} (u : Fin d → Option Bool) {k : ℕ} (hk : k < d) :
    lazyPartialSum u (k + 1) = lazyPartialSum u k + lazyStepVal (u ⟨k, hk⟩) :=
  partialSum_succ_of_lt (fun i ↦ lazyStepVal (u i)) hk

private def lazyToHeightEquiv (d : ℕ) :
    (Fin d → Option Bool) ≃ {f : Fin (d + 1) → ℤ // f ∈ lazyHeights (pathGraph (d + 1)) 0} where
  toFun u := ⟨fun v : Fin (d + 1) ↦ lazyPartialSum u v.val, by
    rw [mem_lazyHeights_iff (connected_pathGraph_add_one d), isLazyHeight_iff]
    refine ⟨by simp [lazyPartialSum], fun a b hab ↦ ?_⟩
    rw [pathGraph_adj] at hab
    rcases hab with hab | hab
    · have ha : a.val < d := by omega
      have hb : b = ⟨a.val + 1, by omega⟩ := Fin.ext hab.symm
      rw [hb, lazyPartialSum_succ_of_lt u ha]
      simpa [sub_add_cancel_left, abs_neg] using abs_lazyStepVal_le_one (u ⟨a.val, ha⟩)
    · have hb : b.val < d := by omega
      have ha : a = ⟨b.val + 1, by omega⟩ := Fin.ext hab.symm
      rw [ha, lazyPartialSum_succ_of_lt u hb]
      simpa [add_sub_cancel_left] using abs_lazyStepVal_le_one (u ⟨b.val, hb⟩)⟩
  invFun f := fun i : Fin d ↦
    let diff := f.1 ⟨i.val + 1, by omega⟩ - f.1 ⟨i.val, by omega⟩
    if diff = 0 then none else some (decide (0 < diff))
  left_inv u := by
    ext i
    dsimp only
    simp_rw [lazyPartialSum_succ_of_lt u i.2, add_sub_cancel_left]
    rcases u i with _ | b
    · simp [lazyStepVal]
    · cases b <;> simp [lazyStepVal]
  right_inv f := by
    ext v
    have hf := (mem_lazyHeights_iff (connected_pathGraph_add_one d)).mp f.2
    suffices ∀ (k : ℕ) (hk : k < d + 1),
        lazyPartialSum (fun i : Fin d ↦
          let diff := f.1 ⟨i.val + 1, by omega⟩ - f.1 ⟨i.val, by omega⟩
          if diff = 0 then none else some (decide (0 < diff))) k = f.1 ⟨k, hk⟩ from
      this v.val v.2
    intro k
    induction k with
    | zero => intro hk; simp [lazyPartialSum, hf.1]
    | succ k ih =>
      intro hk
      have hk' : k < d := by omega
      rw [lazyPartialSum_succ_of_lt _ hk', ih (Nat.lt_succ_of_lt hk')]
      have hadj : (pathGraph (d + 1)).Adj ⟨k, Nat.lt_succ_of_lt hk'⟩ ⟨k + 1, hk⟩ :=
        pathGraph_adj.mpr (Or.inl rfl)
      obtain ⟨h1, h2⟩ := abs_le.mp (hf.2 hadj)
      set diff := f.1 ⟨k + 1, hk⟩ - f.1 ⟨k, Nat.lt_succ_of_lt hk'⟩
      have hdiff : diff = -1 ∨ diff = 0 ∨ diff = 1 := by omega
      rcases hdiff with h | h | h <;> simp [diff, h, lazyStepVal] <;> omega

private def lazySupport {d : ℕ} (u : Fin d → Option Bool) : Finset (Fin d) :=
  Finset.univ.filter (fun i ↦ (u i).isSome)

private lemma discrete_ivt {g : ℕ → ℕ} (hg0 : g 0 = 0)
    (hgstep : ∀ n, g (n + 1) ≤ g n + 1) :
    ∀ (d r : ℕ), r ≤ g d → ∃ v ≤ d, g v = r := by
  intro d
  induction d with
  | zero =>
    intro r hr
    rw [hg0, Nat.le_zero] at hr
    exact ⟨0, le_rfl, hr ▸ hg0⟩
  | succ d ih =>
    intro r hr
    by_cases hrd : r ≤ g d
    · obtain ⟨v, hvd, hgv⟩ := ih r hrd
      exact ⟨v, Nat.le_succ_of_le hvd, hgv⟩
    · have hle := hgstep d
      exact ⟨d + 1, le_rfl, by omega⟩

private lemma initial_segment_card_iff {k : ℕ} {P : Fin k → Prop} [DecidablePred P]
    (hdown : ∀ {a b : Fin k}, a ≤ b → P b → P a) (j : Fin k) :
    P j ↔ (j : ℕ) < (Finset.univ.filter P).card := by
  let T := Finset.univ.filter P
  refine ⟨fun hj ↦ ?_, fun hlt ↦ ?_⟩
  · have hsub : Finset.Iic j ⊆ T := fun i hi ↦
      Finset.mem_filter.mpr ⟨Finset.mem_univ i, hdown (Finset.mem_Iic.mp hi) hj⟩
    have hcard := Finset.card_le_card hsub
    rw [Fin.card_Iic] at hcard
    exact Nat.lt_of_succ_le hcard
  · by_contra hnj
    have hsub : T ⊆ Finset.Iio j := fun i hi ↦
      Finset.mem_Iio.mpr (by by_contra hji; exact hnj (hdown (not_lt.mp hji)
        (Finset.mem_filter.mp hi).2))
    have hcard := Finset.card_le_card hsub
    rw [Fin.card_Iio] at hcard
    exact Nat.lt_irrefl _ (lt_of_lt_of_le hlt hcard)

private lemma lazyPartialSum_eq_walkPartialSum {d k : ℕ} (S : Finset (Fin d)) (hS : S.card = k)
    (steps : Fin k → Bool) (u : Fin d → Option Bool)
    (hu : ∀ i : Fin d,
      u i = if hi : i ∈ S then some (steps ((S.orderIsoOfFin hS).symm ⟨i, hi⟩)) else none)
    (v : ℕ) :
    lazyPartialSum u v =
      walkPartialSum steps (S.filter (fun i : Fin d ↦ (i : ℕ) < v)).card := by
  classical
  let e := S.orderIsoOfFin hS
  let emb := S.orderEmbOfFin hS
  let r := (S.filter (fun i : Fin d ↦ (i : ℕ) < v)).card
  rw [lazyPartialSum, walkPartialSum_def]
  have hzero : ∀ i ∈ (Finset.univ : Finset (Fin d)), i ∉ S →
      (if (i : ℕ) < v then lazyStepVal (u i) else 0) = 0 := by
    intro i _ hi
    rw [hu i, dite_eq_right hi]
    simp [lazyStepVal]
  rw [← Finset.sum_subset (Finset.subset_univ S) hzero, ← Finset.sum_attach S]
  have hequiv : ∑ x : S, (if (x.1 : ℕ) < v then lazyStepVal (u x.1) else 0) =
      ∑ j : Fin k, (if (emb j : ℕ) < v then (if steps j then (1 : ℤ) else -1) else 0) := by
    refine (Fintype.sum_equiv e _ _ fun j ↦ ?_).symm
    have hmem : (e j).1 ∈ S := (e j).2
    have hcoe : (e j).1 = emb j := rfl
    have hus : u (e j).1 = some (steps j) := by
      rw [hu (e j).1, dite_eq_left hmem]
      congr 1
      have hsub : (⟨(e j).1, hmem⟩ : S) = e j := Subtype.ext rfl
      rw [hsub, e.symm_apply_apply]
    rw [hcoe] at hus
    change (if (emb j : ℕ) < v then (if steps j then (1 : ℤ) else -1) else 0) =
      if ((e j).1 : ℕ) < v then lazyStepVal (u (e j).1) else 0
    rw [hcoe, hus]
    cases steps j <;> simp [lazyStepVal]
  rw [← Finset.univ_eq_attach, hequiv]
  have hiff : ∀ j : Fin k, (emb j : ℕ) < v ↔ (j : ℕ) < r := by
    intro j
    let T := Finset.univ.filter (fun j' : Fin k ↦ (emb j' : ℕ) < v)
    have hmap : T.map emb.toEmbedding = S.filter (fun i : Fin d ↦ (i : ℕ) < v) := by
      ext i
      simp only [T, Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
        RelEmbedding.coe_toEmbedding]
      constructor
      · rintro ⟨j', hj', rfl⟩
        exact ⟨S.orderEmbOfFin_mem hS j', hj'⟩
      · rintro ⟨hiS, hiv⟩
        have hir : i ∈ Set.range emb := by
          rw [S.range_orderEmbOfFin hS]
          exact hiS
        obtain ⟨j', rfl⟩ := hir
        exact ⟨j', hiv, rfl⟩
    have hTcard : T.card = r := by
      dsimp only [r]
      rw [← hmap, Finset.card_map]
    rw [← hTcard]
    exact initial_segment_card_iff (P := fun j' : Fin k ↦ (emb j' : ℕ) < v)
      (fun {a b} hab hb ↦ lt_of_le_of_lt (emb.monotone hab) hb) j
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  dsimp only [r] at hiff
  simp only [hiff j]

private lemma heightRange_lazyPartialSum_eq_walkRange {d k : ℕ} (S : Finset (Fin d))
    (hS : S.card = k) (steps : Fin k → Bool) (u : Fin d → Option Bool)
    (hu : ∀ i : Fin d,
      u i = if hi : i ∈ S then some (steps ((S.orderIsoOfFin hS).symm ⟨i, hi⟩)) else none) :
    heightRange (fun v : Fin (d + 1) ↦ lazyPartialSum u v.val) = walkRange steps := by
  rw [walkRange_def]
  let f₁ : Fin (d + 1) → ℤ := fun v ↦ lazyPartialSum u v.val
  let f₂ : Fin (k + 1) → ℤ := fun r ↦ walkPartialSum steps r.val
  have hsub₁ : ∀ v : Fin (d + 1), ∃ r : Fin (k + 1), f₁ v = f₂ r := fun v ↦
    ⟨⟨_, Nat.lt_succ_of_le ((Finset.card_filter_le S _).trans_eq hS)⟩,
      lazyPartialSum_eq_walkPartialSum S hS steps u hu v.val⟩
  have hsub₂ : ∀ r : Fin (k + 1), ∃ v : Fin (d + 1), f₂ r = f₁ v := by
    intro r
    let g : ℕ → ℕ := fun n ↦ (S.filter (fun i : Fin d ↦ (i : ℕ) < n)).card
    have hg0 : g 0 = 0 := by simp [g]
    have hgd : g d = k := by
      dsimp only [g]
      rw [← hS]
      congr 1
      exact Finset.filter_true_of_mem fun (i : Fin d) _ ↦ i.2
    have hgstep : ∀ n, g (n + 1) ≤ g n + 1 := by
      intro n
      by_cases hn : n < d
      · have hsub : S.filter (fun i : Fin d ↦ (i : ℕ) < n + 1) ⊆
            insert ⟨n, hn⟩ (S.filter (fun i : Fin d ↦ (i : ℕ) < n)) := by
          intro i hi
          rw [Finset.mem_filter] at hi
          rw [Finset.mem_insert, Finset.mem_filter]
          by_cases hix : (i : ℕ) = n
          · exact Or.inl (Fin.ext hix)
          · exact Or.inr ⟨hi.1, by omega⟩
        exact (Finset.card_le_card hsub).trans (Finset.card_insert_le _ _)
      · have hiff : ∀ i : Fin d, ((i : ℕ) < n + 1) ↔ ((i : ℕ) < n) := fun i ↦ by
          have hi : (i : ℕ) < d := i.2
          omega
        dsimp only [g]
        simp_rw [hiff]
        exact Nat.le_succ _
    obtain ⟨v, hvd, hgv⟩ :=
      discrete_ivt hg0 hgstep d r.val (by rw [hgd]; exact Nat.lt_succ_iff.mp r.2)
    refine ⟨⟨v, Nat.lt_succ_of_le hvd⟩, ?_⟩
    dsimp only [f₁, f₂]
    rw [← hgv]
    exact (lazyPartialSum_eq_walkPartialSum S hS steps u hu v).symm
  refine le_antisymm ((heightRange_le_iff _ _).mpr fun v₁ v₂ ↦ ?_)
    ((heightRange_le_iff _ _).mpr fun r₁ r₂ ↦ ?_)
  · obtain ⟨r₁, hr₁⟩ := hsub₁ v₁
    obtain ⟨r₂, hr₂⟩ := hsub₁ v₂
    dsimp only [f₁, f₂] at hr₁ hr₂
    rw [hr₁, hr₂]
    exact sub_le_heightRange f₂ r₁ r₂
  · obtain ⟨v₁, hv₁⟩ := hsub₂ r₁
    obtain ⟨v₂, hv₂⟩ := hsub₂ r₂
    dsimp only [f₁, f₂] at hv₁ hv₂
    rw [hv₁, hv₂]
    exact sub_le_heightRange f₁ v₁ v₂

private def fiberToWalkEquiv {d k : ℕ} (S : Finset (Fin d)) (hS : S.card = k) :
    {u : Fin d → Option Bool // lazySupport u = S} ≃ (Fin k → Bool) where
  toFun u j :=
    have hj : S.orderEmbOfFin hS j ∈ lazySupport u.1 := by rw [u.2]; exact S.orderEmbOfFin_mem hS j
    Option.get (u.1 (S.orderEmbOfFin hS j)) (Finset.mem_filter.mp hj).2
  invFun steps :=
    ⟨fun i ↦ if hi : i ∈ S then some (steps ((S.orderIsoOfFin hS).symm ⟨i, hi⟩)) else none, by
      ext i; by_cases hi : i ∈ S <;> simp [lazySupport, hi]⟩
  left_inv u := by
    ext1; funext i
    by_cases hi : i ∈ S
    · have hi' : i ∈ lazySupport u.1 := by rw [u.2]; exact hi
      have hsome : (u.1 i).isSome = true := (Finset.mem_filter.mp hi').2
      dsimp only; rw [dite_eq_left hi]
      have hcoe : S.orderEmbOfFin hS ((S.orderIsoOfFin hS).symm ⟨i, hi⟩) = i := by
        rw [← Finset.coe_orderIsoOfFin_apply, (S.orderIsoOfFin hS).apply_symm_apply]
      simp_rw [hcoe]; exact Option.some_get hsome
    · have hi' : i ∉ lazySupport u.1 := by rw [u.2]; exact hi
      dsimp only; rw [dite_eq_right hi]
      cases h : u.1 i with
      | none => rfl
      | some b => exact False.elim (hi' (Finset.mem_filter.mpr ⟨Finset.mem_univ i, by simp [h]⟩))
  right_inv steps := by
    ext j
    have hmem : S.orderEmbOfFin hS j ∈ S := S.orderEmbOfFin_mem hS j
    dsimp only; simp_rw [dite_eq_left hmem]
    have hsub : (⟨S.orderEmbOfFin hS j, hmem⟩ : S) = S.orderIsoOfFin hS j := Subtype.ext rfl
    simp_rw [hsub, (S.orderIsoOfFin hS).symm_apply_apply]; rfl

private lemma lazy_path_weight (d k : ℕ) (hk : k ≤ d) :
    (((3 : ℕ) ^ d : ℕ) : ℝ)⁻¹ * (2 : ℝ) ^ k = (2 / 3 : ℝ) ^ k * (1 / 3 : ℝ) ^ (d - k) := by
  have hpow3 : (3 : ℝ) ^ d = (3 : ℝ) ^ k * (3 : ℝ) ^ (d - k) := by
    rw [← pow_add, Nat.add_sub_of_le hk]
  have hthree : ((3 : ℕ) : ℝ) = 3 := Nat.cast_ofNat
  rw [Nat.cast_pow (α := ℝ), hthree, hpow3, mul_inv, div_pow, div_pow, one_pow]
  ring

/-- Binomial mixture formula (`\label{eq:lazy-path}`) expressing `expectedLazyRange` on the
path graph `pathGraph (d + 1)` as a `Bin(d, 2/3)` mixture of `walkExpectedRange k`. -/
theorem expectedLazyRange_pathGraph (d : ℕ) :
    expectedLazyRange (pathGraph (d + 1)) =
      ∑ k ∈ Finset.range (d + 1),
        (Nat.choose d k : ℝ) * (2 / 3 : ℝ) ^ k * (1 / 3 : ℝ) ^ (d - k) * walkExpectedRange k := by
  classical
  rw [expectedLazyRange_eq (connected_pathGraph_add_one d) 0]
  let e := lazyToHeightEquiv d
  have hcard : (lazyHeights (pathGraph (d + 1)) 0).card = (3 : ℕ) ^ d := by
    have hb : (lazyHeights (pathGraph (d + 1)) 0).card = Fintype.card (Fin d → Option Bool) :=
      Finset.card_bij (fun f hf ↦ e.symm ⟨f, hf⟩) (fun _ _ ↦ Finset.mem_univ _)
        (fun _ _ _ _ h ↦ Subtype.ext_iff.mp (e.symm.injective h))
        (fun u _ ↦ ⟨(e u).1, (e u).2, e.symm_apply_apply u⟩)
    rw [hb, Fintype.card_fun, Fintype.card_option, Fintype.card_bool, Fintype.card_fin]
  have hsum₁ : ∑ f ∈ lazyHeights (pathGraph (d + 1)) 0, (heightRange f : ℝ) =
      ∑ u : Fin d → Option Bool,
        (heightRange (fun v : Fin (d + 1) ↦ lazyPartialSum u v.val) : ℝ) := by
    symm
    refine Finset.sum_bij (fun u _ ↦ (e u).1) (fun u _ ↦ (e u).2)
      (fun u₁ _ u₂ _ h ↦ e.injective (Subtype.ext h))
      (fun f hf ↦ ⟨e.symm ⟨f, hf⟩, Finset.mem_univ _,
        Subtype.ext_iff.mp (e.apply_symm_apply ⟨f, hf⟩)⟩) (fun _ _ ↦ rfl)
  have hsum₂ : (∑ u : Fin d → Option Bool,
        (heightRange (fun v : Fin (d + 1) ↦ lazyPartialSum u v.val) : ℝ)) =
      ∑ k ∈ Finset.range (d + 1),
        (Nat.choose d k : ℝ) * (2 : ℝ) ^ k * walkExpectedRange k := by
    have hfib : (∑ u : Fin d → Option Bool,
          (heightRange (fun v : Fin (d + 1) ↦ lazyPartialSum u v.val) : ℝ)) =
        ∑ S : Finset (Fin d), ∑ u ∈ Finset.univ.filter (fun u ↦ lazySupport u = S),
          (heightRange (fun v : Fin (d + 1) ↦ lazyPartialSum u v.val) : ℝ) := by
      simpa using (Finset.sum_fiberwise_eq_sum_filter (Finset.univ : Finset (Fin d → Option Bool))
        (Finset.univ : Finset (Finset (Fin d))) lazySupport
        (fun u ↦ (heightRange (fun v : Fin (d + 1) ↦ lazyPartialSum u v.val) : ℝ))).symm
    have hpow : (∑ S : Finset (Fin d),
          ∑ u ∈ Finset.univ.filter (fun u ↦ lazySupport u = S),
            (heightRange (fun v : Fin (d + 1) ↦ lazyPartialSum u v.val) : ℝ)) =
        ∑ k ∈ Finset.range (d + 1), ∑ S ∈ (Finset.univ : Finset (Fin d)).powersetCard k,
          ∑ u ∈ Finset.univ.filter (fun u ↦ lazySupport u = S),
            (heightRange (fun v : Fin (d + 1) ↦ lazyPartialSum u v.val) : ℝ) := by
      have hcardfib := (Finset.sum_fiberwise_eq_sum_filter (Finset.univ : Finset (Finset (Fin d)))
        (Finset.range (d + 1)) (Finset.card : Finset (Fin d) → ℕ)
        (fun S ↦ ∑ u ∈ Finset.univ.filter (fun u ↦ lazySupport u = S),
          (heightRange (fun v : Fin (d + 1) ↦ lazyPartialSum u v.val) : ℝ))).symm
      have hfilt : (Finset.univ : Finset (Finset (Fin d))).filter
          (fun S ↦ S.card ∈ Finset.range (d + 1)) = Finset.univ :=
        Finset.filter_true_of_mem fun S _ ↦ Finset.mem_range.mpr
          (Nat.lt_succ_of_le (by simpa using Finset.card_le_univ S))
      rw [hfilt] at hcardfib
      refine hcardfib.trans (Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr ?_ fun _ _ ↦ rfl)
      ext S; simp [Finset.mem_powersetCard]
    rw [hfib, hpow]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hinner : ∀ S ∈ (Finset.univ : Finset (Fin d)).powersetCard k,
        (∑ u ∈ Finset.univ.filter (fun u ↦ lazySupport u = S),
          (heightRange (fun v : Fin (d + 1) ↦ lazyPartialSum u v.val) : ℝ)) =
        (2 : ℝ) ^ k * walkExpectedRange k := by
      intro S hS
      have hScard : S.card = k := (Finset.mem_powersetCard.mp hS).2
      let fEquiv := fiberToWalkEquiv S hScard
      have hwalk : (∑ u ∈ Finset.univ.filter (fun u ↦ lazySupport u = S),
            (heightRange (fun v : Fin (d + 1) ↦ lazyPartialSum u v.val) : ℝ)) =
          ∑ steps : Fin k → Bool, (walkRange steps : ℝ) := by
        refine Finset.sum_bij (fun u hu ↦ fEquiv ⟨u, (Finset.mem_filter.mp hu).2⟩)
          (fun _ _ ↦ Finset.mem_univ _)
          (fun _ _ _ _ h ↦ Subtype.ext_iff.mp (fEquiv.injective h))
          (fun steps _ ↦ ⟨(fEquiv.symm steps).1,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, (fEquiv.symm steps).2⟩,
            fEquiv.apply_symm_apply steps⟩) (fun u hu ↦ ?_)
        set steps := fEquiv ⟨u, (Finset.mem_filter.mp hu).2⟩
        have hu_eq : u = (fEquiv.symm steps).1 :=
          Subtype.ext_iff.mp (fEquiv.symm_apply_apply ⟨u, (Finset.mem_filter.mp hu).2⟩).symm
        have hu_spec : ∀ i : Fin d, u i = if hi : i ∈ S then
            some (steps ((S.orderIsoOfFin hScard).symm ⟨i, hi⟩)) else none := by
          intro i; rw [hu_eq]; rfl
        rw [heightRange_lazyPartialSum_eq_walkRange S hScard steps u hu_spec]
      rw [hwalk, walkExpectedRange_def, ← mul_assoc]
      have htwo : (2 : ℝ) ^ k * (2 : ℝ)⁻¹ ^ k = 1 := by rw [← mul_pow]; norm_num
      rw [htwo, one_mul]
    rw [Finset.sum_congr rfl hinner, Finset.sum_const, Finset.card_powersetCard,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_assoc]
  rw [hcard, hsum₁, hsum₂, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hw := lazy_path_weight d k (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))
  calc
    (((3 : ℕ) ^ d : ℕ) : ℝ)⁻¹ * ((Nat.choose d k : ℝ) * (2 : ℝ) ^ k * walkExpectedRange k)
        = (Nat.choose d k : ℝ) * ((((3 : ℕ) ^ d : ℕ) : ℝ)⁻¹ * (2 : ℝ) ^ k) *
          walkExpectedRange k := by ring
    _ = (Nat.choose d k : ℝ) * (2 / 3 : ℝ) ^ k * (1 / 3 : ℝ) ^ (d - k) *
          walkExpectedRange k := by rw [hw]; ring

end RandomWalkAndPaths

end Papers.arxiv_2609_19728

end
