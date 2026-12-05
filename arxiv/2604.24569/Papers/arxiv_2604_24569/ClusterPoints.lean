module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Steven Lapp, Marina Tvalavadze, "Limiter
   Spaces: A Universal Extension for Limits of Real Sequences", arXiv:2604.24569,
   https://arxiv.org/abs/2604.24569. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Topology.ClusterPt
public import Mathlib.Topology.Instances.EReal.Lemmas
public import Mathlib.Topology.MetricSpace.Sequences

import Mathlib.Topology.Homeomorph.Lemmas
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Sequences

/-!
# Cluster Points, Sequence Similarity, and the Limiter Axioms

This module formalizes the foundational definitions and results on cluster points of real sequences
in the extended real line $\overline{\mathbb{R}}$ (`EReal`), the similarity equivalence relation on
real sequences, and the universal characterization of the Limiter space from Lapp and Tvalavadze's
preprint *"Limiter Spaces: A Universal Extension for Limits of Real Sequences"*
(`arXiv:2604.24569`).

## Main declarations

- `Papers.arxiv_2604_24569.clusterPoints`, `Papers.arxiv_2604_24569.mem_clusterPoints_iff`,
  `Papers.arxiv_2604_24569.mem_clusterPoints_iff_mapClusterPt`: the set $\Lambda(x_n)$ of
  cluster points of a real sequence in `EReal` via convergent subsequences and its equivalence
  with `MapClusterPt`.
- `Papers.arxiv_2604_24569.isClosed_clusterPoints`,
  `Papers.arxiv_2604_24569.isCompact_clusterPoints`,
  `Papers.arxiv_2604_24569.clusterPoints_nonempty`: closedness, compactness, and nonemptiness of
  $\Lambda(x_n)$ for every real sequence.
- `Papers.arxiv_2604_24569.clusterPoints_eq_singleton_of_tendsto`,
  `Papers.arxiv_2604_24569.tendsto_of_clusterPoints_eq_singleton`: characterization of convergence
  in `EReal` by singleton cluster-point sets.
- `Papers.arxiv_2604_24569.clusterPoints_const`,
  `Papers.arxiv_2604_24569.clusterPoints_natCast`,
  `Papers.arxiv_2604_24569.clusterPoints_neg_natCast`,
  `Papers.arxiv_2604_24569.clusterPoints_alternating`: concrete cluster-point computations on
  constant, divergent, and oscillating sequences.
- `Papers.arxiv_2604_24569.SimilarSeq`, `Papers.arxiv_2604_24569.equivalence_similarSeq`,
  `Papers.arxiv_2604_24569.seqSetoid`: the similarity relation $(x_n) \sim (y_n)$ defined by
  $\Lambda(x_n) = \Lambda(y_n)$ and its `Setoid` structure.
- `Papers.arxiv_2604_24569.tendsto_eq_iff_similarSeq`: equality of limits in `EReal` for
  convergent sequences is equivalent to sequence similarity.
- `Papers.arxiv_2604_24569.isEmbedding_iff_continuous_injective_homeomorphRange`:
  characterization of topological embeddings via continuity, injectivity, and a homeomorphism onto
  the range subspace.
- `Papers.arxiv_2604_24569.IsPreLimiter`, `Papers.arxiv_2604_24569.IsLimiter`,
  `Papers.arxiv_2604_24569.limiterHomeomorph`,
  `Papers.arxiv_2604_24569.limiterHomeomorph_comp_incl`,
  `Papers.arxiv_2604_24569.limiterHomeomorph_comp_lim`: the axioms of a pre-limiter and a
  universal Limiter, together with categorical uniqueness up to canonical homeomorphism.

## Source correspondence

Formalizes Section 2 (*Cluster Points and Their Sets*) of
`main_2.tex` (lines 81–291), together with categorical uniqueness up
to homeomorphism:

- Cluster points $\Lambda(x_n)$ and nonemptiness via compactness of $\overline{\mathbb{R}}$:
  `clusterPoints`, `mem_clusterPoints_iff_mapClusterPt`, `isClosed_clusterPoints`,
  `isCompact_clusterPoints`, `clusterPoints_nonempty`, `clusterPoints_eq_singleton_of_tendsto`,
  `tendsto_of_clusterPoints_eq_singleton`, and concrete witnesses `clusterPoints_const`,
  `clusterPoints_natCast`, `clusterPoints_neg_natCast`, `clusterPoints_alternating`.
- Sequence similarity $(x_n) \sim (y_n)$ and equivalence classes: `SimilarSeq`, `similarSeq_def`,
  `similarSeq_iff`, `similarSeq_refl`, `similarSeq_symm`, `similarSeq_trans`,
  `equivalence_similarSeq`, `seqSetoid`.
- Equivalence of limits and similarity for sequences convergent in $\overline{\mathbb{R}}$:
  `tendsto_eq_iff_similarSeq`.
- Image subspace and topological embeddings:
  `isEmbedding_iff_continuous_injective_homeomorphRange`.
- The Limiter axioms, universal property, and uniqueness up to homeomorphism:
  `IsPreLimiter`, `IsLimiter`, `limiterHomeomorph`, `limiterHomeomorph_comp_incl`,
  `limiterHomeomorph_comp_lim`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter Set Topology

namespace Papers.arxiv_2604_24569

/-! ### Cluster Points in `EReal` -/

section ClusterPoints

private lemma firstCountableTopology_ereal : FirstCountableTopology EReal := by
  refine ⟨fun L ↦ ?_⟩
  induction L with
  | bot =>
    have hb : (𝓝 (⊥ : EReal)).HasBasis (fun _ : ℕ ↦ True)
        (fun n : ℕ ↦ Iio ((-(n : ℝ) : ℝ) : EReal)) := by
      refine EReal.nhds_bot_basis.to_hasBasis (fun y _ ↦ ?_)
        (fun n _ ↦ ⟨-(n : ℝ), trivial, Subset.rfl⟩)
      obtain ⟨n, hn⟩ := exists_nat_gt (-y)
      refine ⟨n, trivial, Iio_subset_Iio ?_⟩
      rw [EReal.coe_le_coe_iff]
      linarith
    exact hb.isCountablyGenerated
  | coe r =>
    rw [EReal.nhds_coe]
    infer_instance
  | top =>
    have hb : (𝓝 (⊤ : EReal)).HasBasis (fun _ : ℕ ↦ True)
        (fun n : ℕ ↦ Ioi ((n : ℝ) : EReal)) := by
      refine EReal.nhds_top_basis.to_hasBasis (fun y _ ↦ ?_)
        (fun n _ ↦ ⟨(n : ℝ), trivial, Subset.rfl⟩)
      obtain ⟨n, hn⟩ := exists_nat_gt y
      exact ⟨n, trivial, Ioi_subset_Ioi (EReal.coe_le_coe_iff.mpr hn.le)⟩
    exact hb.isCountablyGenerated

/-- The set $\Lambda(x_n)$ of cluster points in `EReal` of a real sequence `x : ℕ → ℝ`, consisting
of all extended real numbers $L \in [-\infty, +\infty]$ that are limits of subsequences of `x`. -/
def clusterPoints (x : ℕ → ℝ) : Set EReal :=
  {L : EReal | ∃ φ : ℕ → ℕ, StrictMono φ ∧ Tendsto (fun k ↦ (x (φ k) : EReal)) atTop (𝓝 L)}

/-- Definitional equality for `clusterPoints`. -/
theorem clusterPoints_def (x : ℕ → ℝ) :
    clusterPoints x =
      {L : EReal | ∃ φ : ℕ → ℕ, StrictMono φ ∧ Tendsto (fun k ↦ (x (φ k) : EReal)) atTop (𝓝 L)} :=
  rfl

/-- Membership characterization for `clusterPoints`. -/
@[simp, grind =]
theorem mem_clusterPoints_iff {x : ℕ → ℝ} {L : EReal} :
    L ∈ clusterPoints x ↔
      ∃ φ : ℕ → ℕ, StrictMono φ ∧ Tendsto (fun k ↦ (x (φ k) : EReal)) atTop (𝓝 L) :=
  Iff.rfl

/-- An extended real number `L` belongs to `clusterPoints x` if and only if `L` is a cluster point
of the coerced sequence `fun n ↦ (x n : EReal)` along `atTop` (`MapClusterPt`). -/
theorem mem_clusterPoints_iff_mapClusterPt {x : ℕ → ℝ} {L : EReal} :
    L ∈ clusterPoints x ↔ MapClusterPt L atTop (fun n ↦ (x n : EReal)) := by
  have := firstCountableTopology_ereal
  constructor
  · rintro ⟨φ, hφ, h⟩
    exact h.mapClusterPt.of_comp hφ.tendsto_atTop
  · intro h
    exact h.tendsto_subseq

/-- A real number `r` coerced to `EReal` belongs to `clusterPoints x` if and only if some
subsequence of `x` converges to `r` in `ℝ`. -/
theorem coe_mem_clusterPoints_iff {x : ℕ → ℝ} {r : ℝ} :
    (r : EReal) ∈ clusterPoints x ↔
      ∃ φ : ℕ → ℕ, StrictMono φ ∧ Tendsto (x ∘ φ) atTop (𝓝 r) := by
  simp only [mem_clusterPoints_iff, EReal.tendsto_coe, Function.comp_def]

/-- For every real sequence `x`, the set `clusterPoints x` is closed in `EReal`. -/
theorem isClosed_clusterPoints (x : ℕ → ℝ) : IsClosed (clusterPoints x) := by
  have h : clusterPoints x = {L : EReal | MapClusterPt L atTop (fun n ↦ (x n : EReal))} := by
    ext L
    exact mem_clusterPoints_iff_mapClusterPt
  rw [h]
  exact isClosed_setOfPred_clusterPt

/-- For every real sequence `x`, the set `clusterPoints x` is compact in `EReal`. -/
theorem isCompact_clusterPoints (x : ℕ → ℝ) : IsCompact (clusterPoints x) :=
  (isClosed_clusterPoints x).isCompact

/-- By compactness of `EReal`, every real sequence `x` has at least one cluster point in `EReal`. -/
theorem clusterPoints_nonempty (x : ℕ → ℝ) : (clusterPoints x).Nonempty := by
  have := firstCountableTopology_ereal
  obtain ⟨L, φ, hφ, h⟩ := CompactSpace.tendsto_subseq (fun n ↦ (x n : EReal))
  exact ⟨L, φ, hφ, h⟩

/-- If `x` converges to `L` in `EReal`, then `L` is its unique cluster point. -/
theorem clusterPoints_eq_singleton_of_tendsto {x : ℕ → ℝ} {L : EReal}
    (hx : Tendsto (fun n ↦ (x n : EReal)) atTop (𝓝 L)) :
    clusterPoints x = {L} := by
  ext M
  simp only [mem_clusterPoints_iff, mem_singleton_iff]
  constructor
  · rintro ⟨φ, hφ, hM⟩
    exact tendsto_nhds_unique hM (hx.comp hφ.tendsto_atTop)
  · rintro rfl
    exact ⟨id, strictMono_id, hx⟩

/-- Conversely, if `L` is the sole cluster point of `x` in `EReal`, then `x` converges to `L` in
`EReal`. -/
theorem tendsto_of_clusterPoints_eq_singleton {x : ℕ → ℝ} {L : EReal}
    (hx : clusterPoints x = {L}) :
    Tendsto (fun n ↦ (x n : EReal)) atTop (𝓝 L) := by
  refine isCompact_univ.tendsto_nhds_of_unique_mapClusterPt (by simp) fun M _ hM ↦ ?_
  have hmem : M ∈ clusterPoints x := mem_clusterPoints_iff_mapClusterPt.mpr hM
  rw [hx, mem_singleton_iff] at hmem
  exact hmem

/-- The constant sequence `fun _ ↦ r` has cluster-point set `{(r : EReal)}`. -/
theorem clusterPoints_const (r : ℝ) : clusterPoints (fun _ ↦ r) = {(r : EReal)} :=
  clusterPoints_eq_singleton_of_tendsto tendsto_const_nhds

/-- The sequence `fun n : ℕ ↦ (n : ℝ)` has `{⊤}` as its set of cluster points in `EReal`. -/
theorem clusterPoints_natCast : clusterPoints (fun n : ℕ ↦ (n : ℝ)) = {⊤} := by
  refine clusterPoints_eq_singleton_of_tendsto ?_
  rw [EReal.tendsto_coe_nhds_top_iff, tendsto_atTop_atTop]
  exact fun b ↦ ⟨Nat.ceil b, fun n hn ↦ (Nat.le_ceil b).trans (Nat.cast_le.mpr hn)⟩

/-- The sequence `fun n : ℕ ↦ -(n : ℝ)` has `{⊥}` as its set of cluster points in `EReal`. -/
theorem clusterPoints_neg_natCast : clusterPoints (fun n : ℕ ↦ -(n : ℝ)) = {⊥} := by
  refine clusterPoints_eq_singleton_of_tendsto ?_
  rw [EReal.tendsto_coe_nhds_bot_iff, tendsto_atTop_atBot]
  exact fun b ↦ ⟨Nat.ceil (-b), fun n hn ↦ by
    have h := (Nat.le_ceil (-b)).trans (Nat.cast_le.mpr hn)
    linarith⟩

/-- The alternating sequence `n ↦ (-1 : ℝ) ^ n` has `{(-1 : EReal), (1 : EReal)}` as its set of
cluster points in `EReal`. -/
theorem clusterPoints_alternating :
    clusterPoints (fun n : ℕ ↦ (-1 : ℝ) ^ n) = {(-1 : EReal), (1 : EReal)} := by
  ext L
  simp only [mem_clusterPoints_iff, mem_insert_iff, mem_singleton_iff]
  constructor
  · rintro ⟨φ, _, hL⟩
    have hclosed : IsClosed ({(-1 : EReal), (1 : EReal)} : Set EReal) :=
      (Set.toFinite _).isClosed
    have hev : ∀ k : ℕ,
        (((-1 : ℝ) ^ φ k : ℝ) : EReal) ∈ ({(-1 : EReal), (1 : EReal)} : Set EReal) := by
      intro k
      rcases neg_one_pow_eq_or ℝ (φ k) with h1 | hm1
      · simp [h1]
      · simp [hm1]
    exact hclosed.mem_of_tendsto hL (Eventually.of_forall hev)
  · rintro (rfl | rfl)
    · refine ⟨fun k ↦ 2 * k + 1,
        fun a b hab ↦ Nat.add_lt_add_right (Nat.mul_lt_mul_of_pos_left hab Nat.zero_lt_two) 1, ?_⟩
      have hconst : (fun k : ℕ ↦ (((-1 : ℝ) ^ (2 * k + 1) : ℝ) : EReal)) =
          fun _ ↦ (-1 : EReal) := by
        ext k
        simp [pow_add, pow_mul]
      rw [hconst]
      exact tendsto_const_nhds
    · refine ⟨fun k ↦ 2 * k, fun a b hab ↦ Nat.mul_lt_mul_of_pos_left hab Nat.zero_lt_two, ?_⟩
      have hconst : (fun k : ℕ ↦ (((-1 : ℝ) ^ (2 * k) : ℝ) : EReal)) =
          fun _ ↦ (1 : EReal) := by
        ext k
        simp [pow_mul]
      rw [hconst]
      exact tendsto_const_nhds

end ClusterPoints

/-! ### Sequence Similarity and Equivalence Classes -/

section Similarity

/-- Two real sequences `x` and `y` are *similar* (`SimilarSeq x y`) when they have the same set
of cluster points in `EReal`, i.e., `clusterPoints x = clusterPoints y`. -/
def SimilarSeq (x y : ℕ → ℝ) : Prop :=
  clusterPoints x = clusterPoints y

/-- Definitional equality for `SimilarSeq`. -/
theorem similarSeq_def (x y : ℕ → ℝ) :
    SimilarSeq x y = (clusterPoints x = clusterPoints y) :=
  rfl

/-- Unfolding equivalence characterizing `SimilarSeq`. -/
@[simp, grind =]
theorem similarSeq_iff (x y : ℕ → ℝ) :
    SimilarSeq x y ↔ clusterPoints x = clusterPoints y :=
  Iff.rfl

/-- Sequence similarity is reflexive. -/
@[refl]
theorem similarSeq_refl (x : ℕ → ℝ) : SimilarSeq x x :=
  rfl

/-- Sequence similarity is symmetric. -/
@[symm]
theorem similarSeq_symm {x y : ℕ → ℝ} (h : SimilarSeq x y) : SimilarSeq y x :=
  h.symm

/-- Sequence similarity is transitive. -/
theorem similarSeq_trans {x y z : ℕ → ℝ} (hxy : SimilarSeq x y) (hyz : SimilarSeq y z) :
    SimilarSeq x z :=
  hxy.trans hyz

/-- Sequence similarity `SimilarSeq` is an equivalence relation on `ℕ → ℝ`. -/
theorem equivalence_similarSeq : Equivalence SimilarSeq :=
  ⟨similarSeq_refl, @similarSeq_symm, @similarSeq_trans⟩

/-- The `Setoid` on `ℕ → ℝ` induced by `SimilarSeq`. -/
def seqSetoid : Setoid (ℕ → ℝ) :=
  ⟨SimilarSeq, equivalence_similarSeq⟩

/-- Two sequences converging in `EReal` have the same limit if and only if they are similar. -/
theorem tendsto_eq_iff_similarSeq {x y : ℕ → ℝ} {Lx Ly : EReal}
    (hx : Tendsto (fun n ↦ (x n : EReal)) atTop (𝓝 Lx))
    (hy : Tendsto (fun n ↦ (y n : EReal)) atTop (𝓝 Ly)) :
    Lx = Ly ↔ SimilarSeq x y := by
  rw [similarSeq_iff, clusterPoints_eq_singleton_of_tendsto hx,
    clusterPoints_eq_singleton_of_tendsto hy, Set.singleton_eq_singleton_iff]

end Similarity

/-! ### Topological Embeddings -/

section Embeddings

/-- A map `σ : X → Y` between topological spaces is a topological embedding (`IsEmbedding σ`) if
and only if `σ` is continuous, injective, and its corestriction `Set.rangeFactorization σ` to
`Set.range σ` is the underlying function of a homeomorphism `X ≃ₜ Set.range σ`. -/
theorem isEmbedding_iff_continuous_injective_homeomorphRange
    {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] (σ : X → Y) :
    IsEmbedding σ ↔
      Continuous σ ∧ Function.Injective σ ∧
        ∃ e : X ≃ₜ Set.range σ, (e : X → Set.range σ) = Set.rangeFactorization σ := by
  constructor
  · intro h
    refine ⟨h.continuous, h.injective, h.toHomeomorph, ?_⟩
    ext x
    rfl
  · rintro ⟨_, _, e, he⟩
    have hcomp : Subtype.val ∘ (e : X → Set.range σ) = σ := by
      ext x
      exact congr_arg Subtype.val (congr_fun he x)
    rw [← hcomp]
    exact IsEmbedding.subtypeVal.comp e.isEmbedding

end Embeddings

/-! ### Pre-Limiters, Limiters, and Categorical Uniqueness -/

section Limiter

/-- A pair `(i, lim)` on a topological space `X`, consisting of `i : EReal → X` and
`lim : (ℕ → ℝ) → X`, is a *pre-limiter* (`IsPreLimiter i lim`) if `i` is a topological embedding
and `(i, lim)` satisfies the five Limiter axioms:
1. `(i (x n))` converges to `lim x` in `X` for every real sequence `x`;
2. if `(x n : EReal)` converges to `L` in `EReal`, then `i L = lim x`;
3. `lim x = lim y` if and only if `SimilarSeq x y`;
4. `lim` is surjective;
5. every open neighborhood `O` of `lim x` contains an open neighborhood `V` of `lim x` such that
   `lim y ∈ V ↔ i '' clusterPoints y ⊆ V` for all `y`. -/
def IsPreLimiter {X : Type*} [TopologicalSpace X] (i : EReal → X) (lim : (ℕ → ℝ) → X) : Prop :=
  IsEmbedding i ∧
    (∀ x : ℕ → ℝ, Tendsto (fun n ↦ i (x n)) atTop (𝓝 (lim x))) ∧
    (∀ (x : ℕ → ℝ) (L : EReal), Tendsto (fun n ↦ (x n : EReal)) atTop (𝓝 L) → i L = lim x) ∧
    (∀ x y : ℕ → ℝ, lim x = lim y ↔ SimilarSeq x y) ∧
    Function.Surjective lim ∧
    (∀ (x : ℕ → ℝ) (O : Set X), IsOpen O → lim x ∈ O →
      ∃ V, IsOpen V ∧ V ⊆ O ∧ lim x ∈ V ∧ ∀ y : ℕ → ℝ, lim y ∈ V ↔ i '' clusterPoints y ⊆ V)

/-- Definitional equality for `IsPreLimiter`. -/
theorem isPreLimiter_def {X : Type*} [TopologicalSpace X]
    (i : EReal → X) (lim : (ℕ → ℝ) → X) :
    IsPreLimiter i lim =
      (IsEmbedding i ∧
        (∀ x : ℕ → ℝ, Tendsto (fun n ↦ i (x n)) atTop (𝓝 (lim x))) ∧
        (∀ (x : ℕ → ℝ) (L : EReal), Tendsto (fun n ↦ (x n : EReal)) atTop (𝓝 L) → i L = lim x) ∧
        (∀ x y : ℕ → ℝ, lim x = lim y ↔ SimilarSeq x y) ∧
        Function.Surjective lim ∧
        (∀ (x : ℕ → ℝ) (O : Set X), IsOpen O → lim x ∈ O →
          ∃ V, IsOpen V ∧ V ⊆ O ∧ lim x ∈ V ∧
            ∀ y : ℕ → ℝ, lim y ∈ V ↔ i '' clusterPoints y ⊆ V)) :=
  rfl

/-- Unfolding equivalence characterizing `IsPreLimiter`. -/
@[simp, grind =]
theorem isPreLimiter_iff {X : Type*} [TopologicalSpace X]
    (i : EReal → X) (lim : (ℕ → ℝ) → X) :
    IsPreLimiter i lim ↔
      IsEmbedding i ∧
        (∀ x : ℕ → ℝ, Tendsto (fun n ↦ i (x n)) atTop (𝓝 (lim x))) ∧
        (∀ (x : ℕ → ℝ) (L : EReal), Tendsto (fun n ↦ (x n : EReal)) atTop (𝓝 L) → i L = lim x) ∧
        (∀ x y : ℕ → ℝ, lim x = lim y ↔ clusterPoints x = clusterPoints y) ∧
        Function.Surjective lim ∧
        (∀ (x : ℕ → ℝ) (O : Set X), IsOpen O → lim x ∈ O →
          ∃ V, IsOpen V ∧ V ⊆ O ∧ lim x ∈ V ∧
            ∀ y : ℕ → ℝ, lim y ∈ V ↔ i '' clusterPoints y ⊆ V) :=
  Iff.rfl

/-- Constructor for `IsPreLimiter`. -/
theorem IsPreLimiter.mk {X : Type*} [TopologicalSpace X]
    {i : EReal → X} {lim : (ℕ → ℝ) → X}
    (h₁ : IsEmbedding i)
    (h₂ : ∀ x : ℕ → ℝ, Tendsto (fun n ↦ i (x n)) atTop (𝓝 (lim x)))
    (h₃ : ∀ (x : ℕ → ℝ) (L : EReal), Tendsto (fun n ↦ (x n : EReal)) atTop (𝓝 L) → i L = lim x)
    (h₄ : ∀ x y : ℕ → ℝ, lim x = lim y ↔ SimilarSeq x y)
    (h₅ : Function.Surjective lim)
    (h₆ : ∀ (x : ℕ → ℝ) (O : Set X), IsOpen O → lim x ∈ O →
      ∃ V, IsOpen V ∧ V ⊆ O ∧ lim x ∈ V ∧ ∀ y : ℕ → ℝ, lim y ∈ V ↔ i '' clusterPoints y ⊆ V) :
    IsPreLimiter i lim :=
  ⟨h₁, h₂, h₃, h₄, h₅, h₆⟩

/-- The inclusion map `i : EReal → X` of a pre-limiter is a topological embedding. -/
theorem IsPreLimiter.isEmbedding {X : Type*} [TopologicalSpace X]
    {i : EReal → X} {lim : (ℕ → ℝ) → X} (h : IsPreLimiter i lim) :
    IsEmbedding i :=
  h.1

/-- Axiom (1) of a pre-limiter: `(i (x n))` converges to `lim x` for every real sequence `x`. -/
theorem IsPreLimiter.tendsto_coe {X : Type*} [TopologicalSpace X]
    {i : EReal → X} {lim : (ℕ → ℝ) → X} (h : IsPreLimiter i lim) (x : ℕ → ℝ) :
    Tendsto (fun n ↦ i (x n)) atTop (𝓝 (lim x)) :=
  h.2.1 x

/-- Axiom (2) of a pre-limiter: if `(x n : EReal)` converges to `L` in `EReal`, then
`i L = lim x`. -/
theorem IsPreLimiter.lim_of_tendsto {X : Type*} [TopologicalSpace X]
    {i : EReal → X} {lim : (ℕ → ℝ) → X} (h : IsPreLimiter i lim)
    {x : ℕ → ℝ} {L : EReal} (hx : Tendsto (fun n ↦ (x n : EReal)) atTop (𝓝 L)) :
    i L = lim x :=
  h.2.2.1 x L hx

/-- Axiom (3) of a pre-limiter: `lim x = lim y` if and only if `SimilarSeq x y`. -/
theorem IsPreLimiter.lim_eq_iff {X : Type*} [TopologicalSpace X]
    {i : EReal → X} {lim : (ℕ → ℝ) → X} (h : IsPreLimiter i lim) (x y : ℕ → ℝ) :
    lim x = lim y ↔ SimilarSeq x y :=
  h.2.2.2.1 x y

/-- Axiom (4) of a pre-limiter: `lim : (ℕ → ℝ) → X` is surjective. -/
theorem IsPreLimiter.surjective {X : Type*} [TopologicalSpace X]
    {i : EReal → X} {lim : (ℕ → ℝ) → X} (h : IsPreLimiter i lim) :
    Function.Surjective lim :=
  h.2.2.2.2.1

/-- Axiom (5) of a pre-limiter: every open neighborhood `O` of `lim x` contains an open
neighborhood `V` of `lim x` such that `lim y ∈ V ↔ i '' clusterPoints y ⊆ V` for all `y`. -/
theorem IsPreLimiter.open_subnhds {X : Type*} [TopologicalSpace X]
    {i : EReal → X} {lim : (ℕ → ℝ) → X} (h : IsPreLimiter i lim)
    (x : ℕ → ℝ) {O : Set X} (hO : IsOpen O) (hx : lim x ∈ O) :
    ∃ V, IsOpen V ∧ V ⊆ O ∧ lim x ∈ V ∧ ∀ y : ℕ → ℝ, lim y ∈ V ↔ i '' clusterPoints y ⊆ V :=
  h.2.2.2.2.2 x O hO hx

/-- A pair `(i, lim)` on a topological space `X : Type u` is a *Limiter* (`IsLimiter i lim`) if it
is a pre-limiter and satisfies the universal property: for every pre-limiter `(j, L)` on a
topological space `Y : Type u`, there exists a unique continuous map `T : X → Y` satisfying
`T ∘ i = j` and `T ∘ lim = L`. -/
def IsLimiter.{u} {X : Type u} [TopologicalSpace X] (i : EReal → X) (lim : (ℕ → ℝ) → X) : Prop :=
  IsPreLimiter i lim ∧
    ∀ {Y : Type u} [TopologicalSpace Y] (j : EReal → Y) (L : (ℕ → ℝ) → Y),
      IsPreLimiter j L → ∃! T : X → Y, Continuous T ∧ T ∘ i = j ∧ T ∘ lim = L

/-- Definitional equality for `IsLimiter`. -/
theorem isLimiter_def.{u} {X : Type u} [TopologicalSpace X]
    (i : EReal → X) (lim : (ℕ → ℝ) → X) :
    IsLimiter i lim =
      (IsPreLimiter i lim ∧
        ∀ {Y : Type u} [TopologicalSpace Y] (j : EReal → Y) (L : (ℕ → ℝ) → Y),
          IsPreLimiter j L → ∃! T : X → Y, Continuous T ∧ T ∘ i = j ∧ T ∘ lim = L) :=
  rfl

/-- Unfolding equivalence characterizing `IsLimiter`. -/
@[simp, grind =]
theorem isLimiter_iff.{u} {X : Type u} [TopologicalSpace X]
    (i : EReal → X) (lim : (ℕ → ℝ) → X) :
    IsLimiter i lim ↔
      IsPreLimiter i lim ∧
        ∀ {Y : Type u} [TopologicalSpace Y] (j : EReal → Y) (L : (ℕ → ℝ) → Y),
          IsPreLimiter j L → ∃! T : X → Y, Continuous T ∧ T ∘ i = j ∧ T ∘ lim = L :=
  Iff.rfl

/-- Constructor for `IsLimiter`. -/
theorem IsLimiter.mk.{u} {X : Type u} [TopologicalSpace X]
    {i : EReal → X} {lim : (ℕ → ℝ) → X}
    (hpre : IsPreLimiter i lim)
    (huniv : ∀ {Y : Type u} [TopologicalSpace Y] (j : EReal → Y) (L : (ℕ → ℝ) → Y),
      IsPreLimiter j L → ∃! T : X → Y, Continuous T ∧ T ∘ i = j ∧ T ∘ lim = L) :
    IsLimiter i lim :=
  ⟨hpre, huniv⟩

/-- Every Limiter is a pre-limiter. -/
theorem IsLimiter.toIsPreLimiter.{u} {X : Type u} [TopologicalSpace X]
    {i : EReal → X} {lim : (ℕ → ℝ) → X} (h : IsLimiter i lim) :
    IsPreLimiter i lim :=
  h.1

/-- Universal property of a Limiter: for any pre-limiter `(j, L)` on `Y : Type u`, there is a
unique continuous map `T : X → Y` with `T ∘ i = j` and `T ∘ lim = L`. -/
theorem IsLimiter.universal.{u} {X : Type u} [TopologicalSpace X]
    {i : EReal → X} {lim : (ℕ → ℝ) → X} (h : IsLimiter i lim)
    {Y : Type u} [TopologicalSpace Y] (j : EReal → Y) (L : (ℕ → ℝ) → Y)
    (hjL : IsPreLimiter j L) :
    ∃! T : X → Y, Continuous T ∧ T ∘ i = j ∧ T ∘ lim = L :=
  h.2 j L hjL

/-- The inclusion map `i : EReal → X` of a Limiter is a topological embedding. -/
theorem IsLimiter.isEmbedding.{u} {X : Type u} [TopologicalSpace X]
    {i : EReal → X} {lim : (ℕ → ℝ) → X} (h : IsLimiter i lim) :
    IsEmbedding i :=
  h.toIsPreLimiter.isEmbedding

/-- Axiom (1) for a Limiter: `(i (x n))` converges to `lim x` for every real sequence `x`. -/
theorem IsLimiter.tendsto_coe.{u} {X : Type u} [TopologicalSpace X]
    {i : EReal → X} {lim : (ℕ → ℝ) → X} (h : IsLimiter i lim) (x : ℕ → ℝ) :
    Tendsto (fun n ↦ i (x n)) atTop (𝓝 (lim x)) :=
  h.toIsPreLimiter.tendsto_coe x

/-- Axiom (2) for a Limiter: if `(x n : EReal)` converges to `L` in `EReal`, then
`i L = lim x`. -/
theorem IsLimiter.lim_of_tendsto.{u} {X : Type u} [TopologicalSpace X]
    {i : EReal → X} {lim : (ℕ → ℝ) → X} (h : IsLimiter i lim)
    {x : ℕ → ℝ} {L : EReal} (hx : Tendsto (fun n ↦ (x n : EReal)) atTop (𝓝 L)) :
    i L = lim x :=
  h.toIsPreLimiter.lim_of_tendsto hx

/-- Axiom (3) for a Limiter: `lim x = lim y` if and only if `SimilarSeq x y`. -/
theorem IsLimiter.lim_eq_iff.{u} {X : Type u} [TopologicalSpace X]
    {i : EReal → X} {lim : (ℕ → ℝ) → X} (h : IsLimiter i lim) (x y : ℕ → ℝ) :
    lim x = lim y ↔ SimilarSeq x y :=
  h.toIsPreLimiter.lim_eq_iff x y

/-- Axiom (4) for a Limiter: `lim : (ℕ → ℝ) → X` is surjective. -/
theorem IsLimiter.surjective.{u} {X : Type u} [TopologicalSpace X]
    {i : EReal → X} {lim : (ℕ → ℝ) → X} (h : IsLimiter i lim) :
    Function.Surjective lim :=
  h.toIsPreLimiter.surjective

/-- Axiom (5) for a Limiter: every open neighborhood `O` of `lim x` contains an open
neighborhood `V` of `lim x` such that `lim y ∈ V ↔ i '' clusterPoints y ⊆ V` for all `y`. -/
theorem IsLimiter.open_subnhds.{u} {X : Type u} [TopologicalSpace X]
    {i : EReal → X} {lim : (ℕ → ℝ) → X} (h : IsLimiter i lim)
    (x : ℕ → ℝ) {O : Set X} (hO : IsOpen O) (hx : lim x ∈ O) :
    ∃ V, IsOpen V ∧ V ⊆ O ∧ lim x ∈ V ∧ ∀ y : ℕ → ℝ, lim y ∈ V ↔ i '' clusterPoints y ⊆ V :=
  h.toIsPreLimiter.open_subnhds x hO hx

/-- Any continuous endomorphism of a Limiter `(X, i, lim)` that commutes with `i` and `lim` is the
identity map. -/
theorem IsLimiter.endomorphism_eq_id.{u} {X : Type u} [TopologicalSpace X]
    {i : EReal → X} {lim : (ℕ → ℝ) → X} (h : IsLimiter i lim)
    {T : X → X} (hTc : Continuous T) (hTi : T ∘ i = i) (hTlim : T ∘ lim = lim) :
    T = id :=
  (h.universal i lim h.toIsPreLimiter).unique
    ⟨hTc, hTi, hTlim⟩ ⟨continuous_id, rfl, rfl⟩

/-- Any two Limiters `(X₁, i₁, lim₁)` and `(X₂, i₂, lim₂)` in the same universe are canonically
homeomorphic via the unique continuous morphism commuting with the inclusions and limit maps. -/
noncomputable def limiterHomeomorph.{u} {X₁ X₂ : Type u}
    [TopologicalSpace X₁] [TopologicalSpace X₂]
    {i₁ : EReal → X₁} {lim₁ : (ℕ → ℝ) → X₁} {i₂ : EReal → X₂} {lim₂ : (ℕ → ℝ) → X₂}
    (h₁ : IsLimiter i₁ lim₁) (h₂ : IsLimiter i₂ lim₂) : X₁ ≃ₜ X₂ := by
  classical
  have h12 := h₁.universal i₂ lim₂ h₂.toIsPreLimiter
  have h21 := h₂.universal i₁ lim₁ h₁.toIsPreLimiter
  let T₁₂ := Classical.choose h12
  have hT₁₂ := Classical.choose_spec h12
  let T₂₁ := Classical.choose h21
  have hT₂₁ := Classical.choose_spec h21
  have h_comp₁ : T₂₁ ∘ T₁₂ = id :=
    h₁.endomorphism_eq_id (hT₂₁.1.1.comp hT₁₂.1.1)
      (by rw [Function.comp_assoc, hT₁₂.1.2.1, hT₂₁.1.2.1])
      (by rw [Function.comp_assoc, hT₁₂.1.2.2, hT₂₁.1.2.2])
  have h_comp₂ : T₁₂ ∘ T₂₁ = id :=
    h₂.endomorphism_eq_id (hT₁₂.1.1.comp hT₂₁.1.1)
      (by rw [Function.comp_assoc, hT₂₁.1.2.1, hT₁₂.1.2.1])
      (by rw [Function.comp_assoc, hT₂₁.1.2.2, hT₁₂.1.2.2])
  exact
    { toFun := T₁₂
      invFun := T₂₁
      left_inv := congr_fun h_comp₁
      right_inv := congr_fun h_comp₂
      continuous_toFun := hT₁₂.1.1
      continuous_invFun := hT₂₁.1.1 }

/-- The canonical homeomorphism `limiterHomeomorph h₁ h₂` intertwines the embeddings of `EReal`. -/
theorem limiterHomeomorph_comp_incl.{u} {X₁ X₂ : Type u}
    [TopologicalSpace X₁] [TopologicalSpace X₂]
    {i₁ : EReal → X₁} {lim₁ : (ℕ → ℝ) → X₁} {i₂ : EReal → X₂} {lim₂ : (ℕ → ℝ) → X₂}
    (h₁ : IsLimiter i₁ lim₁) (h₂ : IsLimiter i₂ lim₂) :
    (limiterHomeomorph h₁ h₂ : X₁ → X₂) ∘ i₁ = i₂ := by
  classical
  exact (Classical.choose_spec (h₁.universal i₂ lim₂ h₂.toIsPreLimiter)).1.2.1

/-- The canonical homeomorphism `limiterHomeomorph h₁ h₂` intertwines the sequence limit maps. -/
theorem limiterHomeomorph_comp_lim.{u} {X₁ X₂ : Type u}
    [TopologicalSpace X₁] [TopologicalSpace X₂]
    {i₁ : EReal → X₁} {lim₁ : (ℕ → ℝ) → X₁} {i₂ : EReal → X₂} {lim₂ : (ℕ → ℝ) → X₂}
    (h₁ : IsLimiter i₁ lim₁) (h₂ : IsLimiter i₂ lim₂) :
    (limiterHomeomorph h₁ h₂ : X₁ → X₂) ∘ lim₁ = lim₂ := by
  classical
  exact (Classical.choose_spec (h₁.universal i₂ lim₂ h₂.toIsPreLimiter)).1.2.2

/-- Pointwise intertwining of `limiterHomeomorph h₁ h₂` on embedded points of `EReal`. -/
@[simp]
theorem limiterHomeomorph_apply_incl.{u} {X₁ X₂ : Type u}
    [TopologicalSpace X₁] [TopologicalSpace X₂]
    {i₁ : EReal → X₁} {lim₁ : (ℕ → ℝ) → X₁} {i₂ : EReal → X₂} {lim₂ : (ℕ → ℝ) → X₂}
    (h₁ : IsLimiter i₁ lim₁) (h₂ : IsLimiter i₂ lim₂) (r : EReal) :
    limiterHomeomorph h₁ h₂ (i₁ r) = i₂ r :=
  congr_fun (limiterHomeomorph_comp_incl h₁ h₂) r

/-- Pointwise intertwining of `limiterHomeomorph h₁ h₂` on sequence limits. -/
@[simp]
theorem limiterHomeomorph_apply_lim.{u} {X₁ X₂ : Type u}
    [TopologicalSpace X₁] [TopologicalSpace X₂]
    {i₁ : EReal → X₁} {lim₁ : (ℕ → ℝ) → X₁} {i₂ : EReal → X₂} {lim₂ : (ℕ → ℝ) → X₂}
    (h₁ : IsLimiter i₁ lim₁) (h₂ : IsLimiter i₂ lim₂) (x : ℕ → ℝ) :
    limiterHomeomorph h₁ h₂ (lim₁ x) = lim₂ x :=
  congr_fun (limiterHomeomorph_comp_lim h₁ h₂) x

/-- Symmetry of the canonical homeomorphism between two Limiters. -/
theorem limiterHomeomorph_symm.{u} {X₁ X₂ : Type u}
    [TopologicalSpace X₁] [TopologicalSpace X₂]
    {i₁ : EReal → X₁} {lim₁ : (ℕ → ℝ) → X₁} {i₂ : EReal → X₂} {lim₂ : (ℕ → ℝ) → X₂}
    (h₁ : IsLimiter i₁ lim₁) (h₂ : IsLimiter i₂ lim₂) :
    (limiterHomeomorph h₁ h₂).symm = limiterHomeomorph h₂ h₁ := by
  ext x
  have huniq := h₂.universal i₁ lim₁ h₁.toIsPreLimiter
  have hsymm : Continuous ((limiterHomeomorph h₁ h₂).symm : X₂ → X₁) ∧
      ((limiterHomeomorph h₁ h₂).symm : X₂ → X₁) ∘ i₂ = i₁ ∧
      ((limiterHomeomorph h₁ h₂).symm : X₂ → X₁) ∘ lim₂ = lim₁ := by
    refine ⟨(limiterHomeomorph h₁ h₂).continuous_invFun, ?_, ?_⟩
    · ext r
      dsimp
      rw [← limiterHomeomorph_apply_incl h₁ h₂ r, (limiterHomeomorph h₁ h₂).symm_apply_apply]
    · ext y
      dsimp
      rw [← limiterHomeomorph_apply_lim h₁ h₂ y, (limiterHomeomorph h₁ h₂).symm_apply_apply]
  have hfwd : Continuous (limiterHomeomorph h₂ h₁ : X₂ → X₁) ∧
      (limiterHomeomorph h₂ h₁ : X₂ → X₁) ∘ i₂ = i₁ ∧
      (limiterHomeomorph h₂ h₁ : X₂ → X₁) ∘ lim₂ = lim₁ :=
    ⟨(limiterHomeomorph h₂ h₁).continuous_toFun,
      limiterHomeomorph_comp_incl h₂ h₁, limiterHomeomorph_comp_lim h₂ h₁⟩
  exact congr_fun (huniq.unique hsymm hfwd) x

end Limiter

end Papers.arxiv_2604_24569
