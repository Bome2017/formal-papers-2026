module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gregory Gutin, Yiming Hao, "Note on
   near-spanning balanced antidirected trees missing from regular tournaments",
   arXiv:2610.02390, https://arxiv.org/abs/2610.02390. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2610_02390.Defs
public import Mathlib.Analysis.SpecialFunctions.Log.Base

import PaperLib.Combinatorics.Digraph.Connectivity
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Existentially Closed Regular Vertex-Transitive Tournaments and Leaf Obstructions

This module formalizes under standard Lean axioms the theory of $s$-existentially closed
tournaments, circulant tournaments on $\mathbb{Z}_{2M+1}$, the unconditional existence of
$s_n$-existentially closed regular vertex-transitive tournaments on $n$ vertices for sufficiently
large odd $n$ via finite counting over circulant connection sets, and the two-sided leaf
obstruction for near-spanning antidirected trees from Gutin and Hao (`arXiv:2610.02390`):

1. **$s$-existentially closed tournaments (`IsExistentiallyClosed`)**: tournaments admitting a
   witness vertex $z \notin A \cup B$ with $za \in E(D)$ ($a \in A$) and $bz \in E(D)$ ($b \in B$)
   for every disjoint pair $A, B \subseteq V(D)$ with $|A| + |B| \le s$; monotonicity, reversal and
   isomorphism invariance, order bound $s < |V|$, reduction from prescribed pairs of exact total
   size $s$, and sharp positive/negative benchmarks on the cyclic $3$-tournament.
2. **Circulant tournaments on `ZMod (2 * M + 1)` (`circulantConnSet`, `circulantTournament`)**:
   tournaments formed by choosing one element of each pair $\{j, -j\}$ ($1 \le j \le M$) in
   $\mathbb{Z}_{2M+1}$, proved to be $M$-regular and vertex-transitive under additive translations
   (`circulantTranslateIso`).
3. **Unconditional Bonato--Gordinowicz--Prałat host existence (`ecConst`, `ecSeq`, `ecNatSeq`,
   `exists_regular_vertexTransitive_ec_tournament`)**: unconditional finite-counting proof over
   `Fin M → Bool` that for $M = (n - 1) / 2$ and
   $s_n = \lfloor \log_2 M - 4 \log_2 \log M - C \rfloor$, every sufficiently large odd $n$ admits
   a regular vertex-transitive $s_n$-existentially closed tournament on `Fin n`, together with the
   asymptotic bound $s_n - \log_2 n = O(\log \log n)$ and divergence $s_n \to \infty$.
4. **Two-sided leaf obstruction (`not_containsCopy_of_twoSided_leaf_obstruction`)**: any
   $(n - 1)$-vertex antidirected tree whose vertices outside a nonempty core $U$ of size
   $|U| + 1 \le s$ are all leaves adjacent to $U$ fails to embed in any $n$-vertex
   $s$-existentially closed tournament.

## Main declarations

- `Papers.arxiv_2610_02390.IsExistentiallyClosed`,
  `Papers.arxiv_2610_02390.isExistentiallyClosed_iff_set`,
  `Papers.arxiv_2610_02390.lt_card_of_isExistentiallyClosed`,
  `Papers.arxiv_2610_02390.isExistentiallyClosed_of_exact_card`,
  `Papers.arxiv_2610_02390.isExistentiallyClosed_cycTournamentFinThree_one`,
  `Papers.arxiv_2610_02390.not_isExistentiallyClosed_cycTournamentFinThree_two`
- `Papers.arxiv_2610_02390.circulantConnSet`,
  `Papers.arxiv_2610_02390.circulantTournament`,
  `Papers.arxiv_2610_02390.isTournament_circulantTournament`,
  `Papers.arxiv_2610_02390.isRegularOfDegree_circulantTournament`,
  `Papers.arxiv_2610_02390.circulantTranslateIso`,
  `Papers.arxiv_2610_02390.isVertexTransitive_circulantTournament`
- `Papers.arxiv_2610_02390.ecConst`, `Papers.arxiv_2610_02390.ecSeq`,
  `Papers.arxiv_2610_02390.ecNatSeq`, `Papers.arxiv_2610_02390.ecSeq_sub_logb_isBigO`,
  `Papers.arxiv_2610_02390.ecNatSeq_sub_logb_isBigO`,
  `Papers.arxiv_2610_02390.tendsto_ecNatSeq_atTop`,
  `Papers.arxiv_2610_02390.exists_regular_vertexTransitive_ec_tournament_ecConst`,
  `Papers.arxiv_2610_02390.exists_regular_vertexTransitive_ec_tournament`,
  `Papers.arxiv_2610_02390.exists_regular_vertexTransitive_ec_tournament_of_ge`
- `Papers.arxiv_2610_02390.not_containsCopy_of_twoSided_leaf_obstruction`

## Source correspondence

- `balanced_antidirected_REV3a.tex`:
  - `\label{sec:introduction}`, `\label{thm:ec}` (lines 127--166): $s$-existentially closed
    tournaments, exact-size prescription reduction, circulant tournaments on $\mathbb{Z}_{2M+1}$,
    and the Bonato--Gordinowicz--Prałat existence theorem (`IsExistentiallyClosed`,
    `isExistentiallyClosed_of_exact_card`, `circulantConnSet`, `circulantTournament`, `ecConst`,
    `ecSeq`, `ecNatSeq`, `ecSeq_sub_logb_isBigO`,
    `exists_regular_vertexTransitive_ec_tournament_ecConst`,
    `exists_regular_vertexTransitive_ec_tournament`,
    `exists_regular_vertexTransitive_ec_tournament_of_ge`).
  - `\label{sec:proof}`, `\label{lem:leaf}` (lines 296--320): two-sided leaf obstruction for
    $(n - 1)$-vertex antidirected trees in $n$-vertex $s$-existentially closed tournaments
    (`not_containsCopy_of_twoSided_leaf_obstruction`).

## Formalization Notes

None.
-/

@[expose] public section

open Asymptotics Filter Finset Function
open scoped Topology

namespace Papers.arxiv_2610_02390

/-! ### 1. $s$-Existentially Closed Tournaments -/

section ExistentialClosure

/-- A tournament `D` on `V` is `s`-existentially closed if for every pair of disjoint finite
subsets `A, B` of `V` with `#A + #B ≤ s`, there exists a vertex `z` outside `A` and `B` sending
arcs to every vertex in `A` and receiving arcs from every vertex in `B`. -/
def IsExistentiallyClosed {V : Type*} (D : Digraph V) (s : ℕ) : Prop :=
  D.IsTournament ∧ ∀ A B : Finset V, Disjoint A B → #A + #B ≤ s →
    ∃ z : V, z ∉ A ∧ z ∉ B ∧ (∀ a ∈ A, D.Adj z a) ∧ (∀ b ∈ B, D.Adj b z)

/-- Definitional unfolding of `IsExistentiallyClosed`. -/
theorem isExistentiallyClosed_def {V : Type*} (D : Digraph V) (s : ℕ) :
    IsExistentiallyClosed D s =
      (D.IsTournament ∧ ∀ A B : Finset V, Disjoint A B → #A + #B ≤ s →
        ∃ z : V, z ∉ A ∧ z ∉ B ∧ (∀ a ∈ A, D.Adj z a) ∧ (∀ b ∈ B, D.Adj b z)) := rfl

/-- Characterization of `IsExistentiallyClosed`. -/
@[grind =] theorem isExistentiallyClosed_iff {V : Type*} {D : Digraph V} {s : ℕ} :
    IsExistentiallyClosed D s ↔
      D.IsTournament ∧ ∀ A B : Finset V, Disjoint A B → #A + #B ≤ s →
        ∃ z : V, z ∉ A ∧ z ∉ B ∧ (∀ a ∈ A, D.Adj z a) ∧ (∀ b ∈ B, D.Adj b z) := .rfl

/-- Set-level formulation of `IsExistentiallyClosed` on a finite vertex type `V` via `Set.ncard`. -/
theorem isExistentiallyClosed_iff_set {V : Type*} [Finite V] {D : Digraph V} {s : ℕ} :
    IsExistentiallyClosed D s ↔
      D.IsTournament ∧ ∀ A B : Set V, Disjoint A B → A.ncard + B.ncard ≤ s →
        ∃ z : V, z ∉ A ∪ B ∧ (∀ a ∈ A, D.Adj z a) ∧ (∀ b ∈ B, D.Adj b z) := by
  classical
  let _ : Fintype V := Fintype.ofFinite V
  rw [isExistentiallyClosed_iff]
  refine and_congr_right fun _ ↦ ⟨fun h A B hdisj hcard ↦ ?_, fun h A B hdisj hcard ↦ ?_⟩
  · have hdisj' : Disjoint A.toFinset B.toFinset := by simpa [Set.disjoint_toFinset] using hdisj
    have hcard' : #A.toFinset + #B.toFinset ≤ s := by
      rwa [← Set.ncard_eq_toFinset_card', ← Set.ncard_eq_toFinset_card']
    obtain ⟨z, hzA, hzB, ha, hb⟩ := h A.toFinset B.toFinset hdisj' hcard'
    exact ⟨z, fun hm ↦ hm.elim (hzA <| Set.mem_toFinset.mpr ·) (hzB <| Set.mem_toFinset.mpr ·),
      fun a haA ↦ ha a (Set.mem_toFinset.mpr haA), fun b hbB ↦ hb b (Set.mem_toFinset.mpr hbB)⟩
  · obtain ⟨z, hzAB, ha, hb⟩ := h (A : Set V) (B : Set V) (Finset.disjoint_coe.mpr hdisj)
      (by rwa [Set.ncard_coe_finset, Set.ncard_coe_finset])
    exact ⟨z, fun hzA ↦ hzAB (.inl hzA), fun hzB ↦ hzAB (.inr hzB), ha, hb⟩

/-- Every `s`-existentially closed digraph is a tournament. -/
theorem IsExistentiallyClosed.isTournament {V : Type*} {D : Digraph V} {s : ℕ}
    (h : IsExistentiallyClosed D s) : D.IsTournament := h.1

/-- Monotonicity of `IsExistentiallyClosed` downward in the parameter `s`. -/
theorem IsExistentiallyClosed.mono {V : Type*} {D : Digraph V} {s₁ s₂ : ℕ} (hs : s₁ ≤ s₂)
    (h : IsExistentiallyClosed D s₂) : IsExistentiallyClosed D s₁ :=
  ⟨h.1, fun A B hdisj hcard ↦ h.2 A B hdisj (hcard.trans hs)⟩

/-- Arc reversal preserves and reflects `IsExistentiallyClosed`. -/
@[simp] theorem isExistentiallyClosed_reverse_iff {V : Type*} {D : Digraph V} {s : ℕ} :
    IsExistentiallyClosed D.reverse s ↔ IsExistentiallyClosed D s := by
  suffices h : ∀ {E : Digraph V}, IsExistentiallyClosed E s →
      IsExistentiallyClosed E.reverse s from ⟨fun hr ↦ by simpa using h hr, h⟩
  exact fun hE ↦ ⟨Digraph.isTournament_reverse_iff.mpr hE.1, fun A B hdisj hcard ↦
    let ⟨z, hzB, hzA, hb, ha⟩ := hE.2 B A hdisj.symm (by omega)
    ⟨z, hzA, hzB, ha, hb⟩⟩

private lemma isExistentiallyClosed_of_iso {V W : Type*} {D₁ : Digraph V} {D₂ : Digraph W}
    {s : ℕ} (φ : D₁.Iso D₂) (h₁ : IsExistentiallyClosed D₁ s) :
    IsExistentiallyClosed D₂ s := by
  refine ⟨φ.isTournament_iff.mp h₁.1, fun A B hdisj hcard ↦ ?_⟩
  let A' : Finset V := A.map φ.symm.toEquiv.toEmbedding
  let B' : Finset V := B.map φ.symm.toEquiv.toEmbedding
  have hdisj' : Disjoint A' B' := Finset.disjoint_left.mpr fun _ hxA hxB ↦ by
    obtain ⟨a, ha, rfl⟩ := Finset.mem_map.mp hxA
    obtain ⟨b, hb, hab⟩ := Finset.mem_map.mp hxB
    exact Finset.disjoint_left.mp hdisj ha (φ.symm.injective hab ▸ hb)
  obtain ⟨z, hzA', hzB', ha', hb'⟩ := h₁.2 A' B' hdisj' (by simpa [A', B'] using hcard)
  refine ⟨φ z,
    fun hzA ↦ hzA' (by simpa [A'] using Finset.mem_map_of_mem φ.symm.toEquiv.toEmbedding hzA),
    fun hzB ↦ hzB' (by simpa [B'] using Finset.mem_map_of_mem φ.symm.toEquiv.toEmbedding hzB),
    fun a haA ↦ ?_, fun b hbB ↦ ?_⟩
  · have hm : φ.symm a ∈ A' := Finset.mem_map_of_mem φ.symm.toEquiv.toEmbedding haA
    simpa using φ.map_rel_iff.mpr (ha' (φ.symm a) hm)
  · have hm : φ.symm b ∈ B' := Finset.mem_map_of_mem φ.symm.toEquiv.toEmbedding hbB
    simpa using φ.map_rel_iff.mpr (hb' (φ.symm b) hm)

/-- Digraph isomorphisms preserve and reflect `IsExistentiallyClosed`. -/
theorem isExistentiallyClosed_iff_of_iso {V W : Type*} {D₁ : Digraph V} {D₂ : Digraph W}
    {s : ℕ} (φ : D₁.Iso D₂) :
    IsExistentiallyClosed D₁ s ↔ IsExistentiallyClosed D₂ s :=
  ⟨isExistentiallyClosed_of_iso φ, isExistentiallyClosed_of_iso φ.symm⟩

/-- Every finite `s`-existentially closed tournament has strictly more than `s` vertices. -/
theorem lt_card_of_isExistentiallyClosed {V : Type*} [Fintype V] {D : Digraph V} {s : ℕ}
    (hD : IsExistentiallyClosed D s) : s < Fintype.card V := by
  by_contra hle
  obtain ⟨z, hz, _, _, _⟩ := hD.2 Finset.univ ∅ (Finset.disjoint_empty_right _) (by simp; omega)
  exact hz (Finset.mem_univ z)

/-- Exact-size prescription reduction: on a finite tournament `D` with `s < Fintype.card V`, if
every disjoint pair `A, B` of total cardinality `#A + #B = s` admits an extension witness, then `D`
is `s`-existentially closed. -/
theorem isExistentiallyClosed_of_exact_card {V : Type*} [Fintype V] {D : Digraph V} {s : ℕ}
    (hT : D.IsTournament) (hs : s < Fintype.card V)
    (hexact : ∀ A B : Finset V, Disjoint A B → #A + #B = s →
      ∃ z : V, z ∉ A ∧ z ∉ B ∧ (∀ a ∈ A, D.Adj z a) ∧ (∀ b ∈ B, D.Adj b z)) :
    IsExistentiallyClosed D s := by
  classical
  refine ⟨hT, fun A B hdisj hle ↦ ?_⟩
  have hcompl : s - (#A + #B) ≤ #(Finset.univ \ (A ∪ B)) := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ,
      Finset.card_union_of_disjoint hdisj]; omega
  obtain ⟨C, hCsub, hCcard⟩ := Finset.exists_subset_card_eq hcompl
  have hCA : Disjoint C A := Finset.disjoint_left.mpr fun _ hxC hxA ↦
    (Finset.mem_sdiff.mp (hCsub hxC)).2 (Finset.mem_union_left B hxA)
  have hCB : Disjoint C B := Finset.disjoint_left.mpr fun _ hxC hxB ↦
    (Finset.mem_sdiff.mp (hCsub hxC)).2 (Finset.mem_union_right A hxB)
  obtain ⟨z, hzAC, hzB, ha, hb⟩ := hexact (A ∪ C) B (Finset.disjoint_union_left.mpr ⟨hdisj, hCB⟩)
    (by rw [Finset.card_union_of_disjoint hCA.symm, hCcard]; omega)
  exact ⟨z, fun hzA ↦ hzAC (Finset.mem_union_left C hzA), hzB,
    fun a haA ↦ ha a (Finset.mem_union_left C haA), hb⟩

/-- Benchmark witness: the cyclic `3`-tournament `Digraph.cycTournamentFinThree` is
`1`-existentially closed. -/
theorem isExistentiallyClosed_cycTournamentFinThree_one :
    IsExistentiallyClosed Digraph.cycTournamentFinThree 1 := by
  refine isExistentiallyClosed_of_exact_card Digraph.isTournament_cycTournamentFinThree (by decide)
    fun A B hdisj hcard ↦ ?_
  rcases Nat.eq_zero_or_pos #A with hA0 | hApos
  · obtain rfl := Finset.card_eq_zero.mp hA0
    obtain ⟨b, rfl⟩ := Finset.card_eq_one.mp (by simpa using hcard)
    fin_cases b
    exacts [⟨1, by decide, by decide, by decide, by decide⟩,
      ⟨2, by decide, by decide, by decide, by decide⟩,
      ⟨0, by decide, by decide, by decide, by decide⟩]
  · obtain rfl := Finset.card_eq_zero.mp (show #B = 0 by omega)
    obtain ⟨a, rfl⟩ := Finset.card_eq_one.mp (show #A = 1 by omega)
    fin_cases a
    exacts [⟨2, by decide, by decide, by decide, by decide⟩,
      ⟨0, by decide, by decide, by decide, by decide⟩,
      ⟨1, by decide, by decide, by decide, by decide⟩]

/-- Sharpness witness: `Digraph.cycTournamentFinThree` is not `2`-existentially closed. -/
theorem not_isExistentiallyClosed_cycTournamentFinThree_two :
    ¬ IsExistentiallyClosed Digraph.cycTournamentFinThree 2 := by
  intro h
  obtain ⟨z, _, _, ha, _⟩ := h.2 {0, 1} ∅ (by decide) (by decide)
  have h0 := ha 0 (by decide); have h1 := ha 1 (by decide)
  fin_cases z <;> simp_all

end ExistentialClosure

/-! ### 2. Circulant Tournaments on `ZMod (2 * M + 1)` -/

section CirculantTournaments

/-- The connection set on `ZMod (2 * M + 1)` associated to a sign pattern `σ : Fin M → Bool`,
choosing `(j + 1 : ZMod (2 * M + 1))` when `σ j = true` and `-(j + 1 : ZMod (2 * M + 1))` when
`σ j = false`. -/
def circulantConnSet (M : ℕ) (σ : Fin M → Bool) : Set (ZMod (2 * M + 1)) :=
  {d | ∃ j : Fin M,
    if σ j then d = ((j.val + 1 : ℕ) : ZMod (2 * M + 1))
    else d = -((j.val + 1 : ℕ) : ZMod (2 * M + 1))}

/-- Definitional unfolding of `circulantConnSet`. -/
theorem circulantConnSet_def (M : ℕ) (σ : Fin M → Bool) :
    circulantConnSet M σ =
      {d | ∃ j : Fin M,
        if σ j then d = ((j.val + 1 : ℕ) : ZMod (2 * M + 1))
        else d = -((j.val + 1 : ℕ) : ZMod (2 * M + 1))} := rfl

/-- Membership characterization for `circulantConnSet`. -/
@[simp, grind =] theorem mem_circulantConnSet_iff {M : ℕ} {σ : Fin M → Bool}
    {d : ZMod (2 * M + 1)} :
    d ∈ circulantConnSet M σ ↔
      ∃ j : Fin M,
        if σ j then d = ((j.val + 1 : ℕ) : ZMod (2 * M + 1))
        else d = -((j.val + 1 : ℕ) : ZMod (2 * M + 1)) := .rfl

/-- The circulant tournament on `ZMod (2 * M + 1)` determined by `σ : Fin M → Bool`, with a
directed arc from `x` to `y` whenever `x - y ∈ circulantConnSet M σ`. -/
def circulantTournament (M : ℕ) (σ : Fin M → Bool) : Digraph (ZMod (2 * M + 1)) where
  Adj x y := x - y ∈ circulantConnSet M σ

/-- Definitional unfolding of `circulantTournament`. -/
theorem circulantTournament_def (M : ℕ) (σ : Fin M → Bool) :
    circulantTournament M σ = ⟨fun x y ↦ x - y ∈ circulantConnSet M σ⟩ := rfl

/-- Adjacency characterization for `circulantTournament`. -/
@[simp, grind =] theorem circulantTournament_adj (M : ℕ) (σ : Fin M → Bool)
    (x y : ZMod (2 * M + 1)) :
    (circulantTournament M σ).Adj x y ↔ x - y ∈ circulantConnSet M σ := .rfl

private def circulantConnMap (M : ℕ) (σ : Fin M → Bool) (j : Fin M) : ZMod (2 * M + 1) :=
  if σ j then ((j.val + 1 : ℕ) : ZMod (2 * M + 1)) else -((j.val + 1 : ℕ) : ZMod (2 * M + 1))

private lemma range_circulantConnMap (M : ℕ) (σ : Fin M → Bool) :
    Set.range (circulantConnMap M σ) = circulantConnSet M σ := by
  ext d; simp only [Set.mem_range, circulantConnMap, mem_circulantConnSet_iff]
  exact exists_congr fun j ↦ by cases σ j <;> simp [eq_comm]

private lemma val_neg_natCast_of_pos_of_lt {N k : ℕ} (hk0 : 0 < k) (hkN : k < N) :
    (-((k : ℕ) : ZMod N)).val = N - k := by
  have hsum : ((k : ℕ) : ZMod N) + ((N - k : ℕ) : ZMod N) = 0 := by
    rw [← Nat.cast_add, Nat.add_sub_of_le hkN.le, ZMod.natCast_self]
  rw [neg_eq_of_add_eq_zero_right hsum, ZMod.val_natCast_of_lt (by omega)]

private lemma val_circulantConnMap (M : ℕ) (σ : Fin M → Bool) (j : Fin M) :
    (circulantConnMap M σ j).val =
      if σ j then j.val + 1 else 2 * M + 1 - (j.val + 1) := by
  have : NeZero (2 * M + 1) := ⟨by omega⟩
  dsimp only [circulantConnMap]
  cases σ j
  · simp only [Bool.false_eq_true, ↓reduceIte]
    exact val_neg_natCast_of_pos_of_lt (by omega) (by omega)
  · simp only [↓reduceIte]; exact ZMod.val_natCast_of_lt (by omega)

private lemma circulantConnMap_ne_zero (M : ℕ) (σ : Fin M → Bool) (j : Fin M) :
    circulantConnMap M σ j ≠ 0 := fun h0 ↦ by
  have hval : (circulantConnMap M σ j).val = 0 := by rw [h0, ZMod.val_zero]
  rw [val_circulantConnMap] at hval; split_ifs at hval; omega

private lemma zero_notMem_circulantConnSet (M : ℕ) (σ : Fin M → Bool) :
    (0 : ZMod (2 * M + 1)) ∉ circulantConnSet M σ := by
  rw [← range_circulantConnMap]; rintro ⟨j, hj⟩; exact circulantConnMap_ne_zero M σ j hj

private lemma circulantConnMap_injective (M : ℕ) (σ : Fin M → Bool) :
    Injective (circulantConnMap M σ) := fun i j hij ↦ by
  have hval := congrArg ZMod.val hij
  rw [val_circulantConnMap, val_circulantConnMap] at hval
  apply Fin.ext; split_ifs at hval <;> omega

private def pairIdx {M : ℕ} (d : ZMod (2 * M + 1)) (hd : d ≠ 0) : Fin M :=
  if h : d.val ≤ M then
    ⟨d.val - 1, by
      have : NeZero (2 * M + 1) := ⟨by omega⟩
      have hd0 := (ZMod.val_eq_zero d).not.mpr hd; omega⟩
  else
    ⟨2 * M - d.val, by
      have : NeZero (2 * M + 1) := ⟨by omega⟩
      have hlt := ZMod.val_lt d; omega⟩

private lemma val_neg_zmod {N : ℕ} [NeZero N] {d : ZMod N} (hd : d ≠ 0) :
    (-d).val = N - d.val := by
  conv_lhs => rw [← ZMod.natCast_zmod_val d]
  exact val_neg_natCast_of_pos_of_lt (Nat.pos_of_ne_zero ((ZMod.val_eq_zero d).not.mpr hd))
    (ZMod.val_lt d)

private lemma pairIdx_eq_iff {M : ℕ} {d₁ d₂ : ZMod (2 * M + 1)} (hd₁ : d₁ ≠ 0)
    (hd₂ : d₂ ≠ 0) :
    pairIdx d₁ hd₁ = pairIdx d₂ hd₂ ↔ d₁ = d₂ ∨ d₁ = -d₂ := by
  have : NeZero (2 * M + 1) := ⟨by omega⟩
  have h1pos := Nat.pos_of_ne_zero ((ZMod.val_eq_zero d₁).not.mpr hd₁)
  have h2pos := Nat.pos_of_ne_zero ((ZMod.val_eq_zero d₂).not.mpr hd₂)
  have h1lt := ZMod.val_lt d₁; have h2lt := ZMod.val_lt d₂
  rw [Fin.ext_iff, ← (ZMod.val_injective (2 * M + 1)).eq_iff,
    ← (ZMod.val_injective (2 * M + 1)).eq_iff, val_neg_zmod hd₂]
  dsimp only [pairIdx]; split_ifs with h1 h2 h2 <;> simp only <;> omega

private lemma mem_circulantConnSet_iff_pairIdx {M : ℕ} {σ : Fin M → Bool}
    {d : ZMod (2 * M + 1)} (hd : d ≠ 0) :
    d ∈ circulantConnSet M σ ↔ σ (pairIdx d hd) = decide (d.val ≤ M) := by
  have : NeZero (2 * M + 1) := ⟨by omega⟩
  have hdpos := Nat.pos_of_ne_zero ((ZMod.val_eq_zero d).not.mpr hd)
  have hdlt := ZMod.val_lt d
  rw [← range_circulantConnMap, Set.mem_range]
  refine ⟨?_, fun hσ ↦ ⟨pairIdx d hd, (ZMod.val_injective (2 * M + 1)) ?_⟩⟩
  · rintro ⟨j, rfl⟩
    have hjval := val_circulantConnMap M σ j
    cases hσ : σ j <;> rw [hσ] at hjval
    · simp only [Bool.false_eq_true, ↓reduceIte] at hjval
      have hnle : ¬ (circulantConnMap M σ j).val ≤ M := by omega
      have hidx : pairIdx (circulantConnMap M σ j) hd = j := by
        apply Fin.ext; simp only [pairIdx, hnle, ↓reduceDIte]; omega
      rw [hidx, hσ, decide_eq_false hnle]
    · simp only [↓reduceIte] at hjval
      have hle : (circulantConnMap M σ j).val ≤ M := by omega
      have hidx : pairIdx (circulantConnMap M σ j) hd = j := by
        apply Fin.ext; simp only [pairIdx, hle, ↓reduceDIte]; omega
      rw [hidx, hσ, decide_eq_true hle]
  · rw [val_circulantConnMap, hσ]
    by_cases hle : d.val ≤ M <;>
      simp only [pairIdx, hle, ↓reduceDIte, decide_true, decide_false, Bool.false_eq_true,
        ↓reduceIte] <;> omega

private lemma neg_mem_circulantConnSet_iff {M : ℕ} {σ : Fin M → Bool}
    {d : ZMod (2 * M + 1)} (hd : d ≠ 0) :
    -d ∈ circulantConnSet M σ ↔ d ∉ circulantConnSet M σ := by
  have : NeZero (2 * M + 1) := ⟨by omega⟩
  have hnd : -d ≠ 0 := neg_ne_zero.mpr hd
  have hdpos := Nat.pos_of_ne_zero ((ZMod.val_eq_zero d).not.mpr hd)
  have hdlt := ZMod.val_lt d
  rw [mem_circulantConnSet_iff_pairIdx hnd, mem_circulantConnSet_iff_pairIdx hd,
    (pairIdx_eq_iff hnd hd).mpr (.inr rfl), val_neg_zmod hd]
  by_cases hle : d.val ≤ M
  · have hnle : ¬ 2 * M + 1 - d.val ≤ M := by omega
    simp [hle, hnle]
  · have hle' : 2 * M + 1 - d.val ≤ M := by omega
    simp [hle, hle']

/-- Every circulant tournament `circulantTournament M σ` on `ZMod (2 * M + 1)` is a tournament. -/
theorem isTournament_circulantTournament (M : ℕ) (σ : Fin M → Bool) :
    (circulantTournament M σ).IsTournament := by
  rw [Digraph.isTournament_iff_isLoopless_and_forall_ne, Digraph.isLoopless_iff]
  refine ⟨fun x hx ↦ zero_notMem_circulantConnSet M σ (by simpa using hx), fun u v hne ↦ ?_⟩
  rw [circulantTournament_adj, circulantTournament_adj,
    show v - u = -(u - v) from (neg_sub u v).symm,
    neg_mem_circulantConnSet_iff (sub_ne_zero.mpr hne), not_not]

private lemma ncard_circulantConnSet (M : ℕ) (σ : Fin M → Bool) :
    (circulantConnSet M σ).ncard = M := by
  rw [← range_circulantConnMap, Set.ncard_range_of_injective (circulantConnMap_injective M σ),
    Nat.card_eq_fintype_card, Fintype.card_fin]

/-- Every circulant tournament `circulantTournament M σ` on `ZMod (2 * M + 1)` is `M`-regular. -/
theorem isRegularOfDegree_circulantTournament (M : ℕ) (σ : Fin M → Bool) :
    (circulantTournament M σ).IsRegularOfDegree M := by
  have : NeZero (2 * M + 1) := ⟨by omega⟩
  rw [Digraph.isRegularOfDegree_iff]
  intro x
  have hout : (circulantTournament M σ).outDegree x = M := by
    have hset : (circulantTournament M σ).outNeighborSet x =
        (fun d ↦ x - d) '' circulantConnSet M σ := by
      ext y; refine ⟨fun hy ↦ ⟨x - y, hy, sub_sub_self x y⟩, ?_⟩
      rintro ⟨d, hd, rfl⟩; change x - (x - d) ∈ circulantConnSet M σ; rwa [sub_sub_cancel]
    have hinj : Injective (fun d : ZMod (2 * M + 1) ↦ x - d) := fun a b h ↦ by
      have h' : x - a = x - b := h; linear_combination -h'
    rw [Digraph.outDegree_def, hset, Set.ncard_image_of_injective _ hinj, ncard_circulantConnSet]
  have hsum := (isTournament_circulantTournament M σ).outDegree_add_inDegree x
  rw [ZMod.card, hout] at hsum; exact ⟨hout, by omega⟩

/-- Additive translation `x ↦ x + a` as an automorphism of `circulantTournament M σ`. -/
def circulantTranslateIso (M : ℕ) (σ : Fin M → Bool) (a : ZMod (2 * M + 1)) :
    (circulantTournament M σ).Iso (circulantTournament M σ) where
  toFun x := x + a
  invFun x := x - a
  left_inv x := add_sub_cancel_right x a
  right_inv x := sub_add_cancel x a
  map_rel_iff' := by
    intro x y; simp only [Equiv.coe_fn_mk, circulantTournament_adj, add_sub_add_right_eq_sub]

/-- Evaluation of `circulantTranslateIso`. -/
@[simp] theorem circulantTranslateIso_apply (M : ℕ) (σ : Fin M → Bool)
    (a x : ZMod (2 * M + 1)) :
    circulantTranslateIso M σ a x = x + a := rfl

/-- Every circulant tournament `circulantTournament M σ` is vertex-transitive. -/
theorem isVertexTransitive_circulantTournament (M : ℕ) (σ : Fin M → Bool) :
    (circulantTournament M σ).IsVertexTransitive := fun u v ↦
  ⟨circulantTranslateIso M σ (v - u), add_sub_cancel u v⟩

end CirculantTournaments

/-! ### 3. Unconditional Existence of $s_n$-e.c. Regular Vertex-Transitive Tournaments -/

section BGPExistence

/-- Concrete absolute constant `C = 10 > 0` in the existential-closure sequence `ecSeq`. -/
def ecConst : ℝ := 10

/-- Definitional unfolding of `ecConst`. -/
theorem ecConst_def : ecConst = 10 := rfl

/-- Positivity of `ecConst`. -/
theorem ecConst_pos : 0 < ecConst := by rw [ecConst_def]; positivity

/-- The signed sequence `s_n = ⌊log₂ M - 4 log₂(log M) - C⌋` where `M = (n - 1) / 2`. -/
noncomputable def ecSeq (C : ℝ) (n : ℕ) : ℤ :=
  ⌊Real.logb 2 (((n - 1) / 2 : ℕ) : ℝ) -
    4 * Real.logb 2 (Real.log (((n - 1) / 2 : ℕ) : ℝ)) - C⌋

/-- Definitional unfolding of `ecSeq`. -/
theorem ecSeq_def (C : ℝ) (n : ℕ) :
    ecSeq C n =
      ⌊Real.logb 2 (((n - 1) / 2 : ℕ) : ℝ) -
        4 * Real.logb 2 (Real.log (((n - 1) / 2 : ℕ) : ℝ)) - C⌋ := rfl

/-- The nonnegative natural-number version `⌊log₂ M - 4 log₂(log M) - C⌋₊` of `ecSeq`. -/
noncomputable def ecNatSeq (C : ℝ) (n : ℕ) : ℕ :=
  ⌊Real.logb 2 (((n - 1) / 2 : ℕ) : ℝ) -
    4 * Real.logb 2 (Real.log (((n - 1) / 2 : ℕ) : ℝ)) - C⌋₊

/-- Definitional unfolding of `ecNatSeq`. -/
theorem ecNatSeq_def (C : ℝ) (n : ℕ) :
    ecNatSeq C n =
      ⌊Real.logb 2 (((n - 1) / 2 : ℕ) : ℝ) -
        4 * Real.logb 2 (Real.log (((n - 1) / 2 : ℕ) : ℝ)) - C⌋₊ := rfl

/-! #### 3a. Finite Counting on `Fin M → Bool` and Circulant Collision Avoidance -/

private lemma card_filter_avoid_single {M s : ℕ} {P : Finset (Fin M)} (hP : #P = s)
    (τ : Fin M → Bool) (Q : (Fin M → Bool) → Prop) [DecidablePred Q]
    (hQ : ∀ σ₁ σ₂ : Fin M → Bool, (∀ j ∉ P, σ₁ j = σ₂ j) → (Q σ₁ ↔ Q σ₂)) :
    #(Finset.univ.filter fun σ : Fin M → Bool ↦ Q σ ∧ ¬ ∀ j ∈ P, σ j = τ j) * 2 ^ s =
      (2 ^ s - 1) * #(Finset.univ.filter Q) := by
  classical
  let e : (Fin M → Bool) ≃ ({j : Fin M // j ∈ P} → Bool) × ({j : Fin M // j ∉ P} → Bool) :=
    Equiv.piEquivPiSubtypeProd (· ∈ P) (fun _ ↦ Bool)
  let τP : {j : Fin M // j ∈ P} → Bool := fun j ↦ τ j.1
  let Qcompl : ({j : Fin M // j ∉ P} → Bool) → Prop := fun β ↦ Q (e.symm (τP, β))
  have hQ_eq : ∀ α β, Q (e.symm (α, β)) ↔ Qcompl β := fun α β ↦
    hQ _ _ fun j hj ↦ by simp [e, Equiv.piEquivPiSubtypeProd, hj]
  have hpat_eq : ∀ α β, (∀ j ∈ P, e.symm (α, β) j = τ j) ↔ α = τP := fun α β ↦
    ⟨fun h ↦ funext fun ⟨j, hj⟩ ↦ by simpa [e, Equiv.piEquivPiSubtypeProd, hj, τP] using h j hj,
      fun h j hj ↦ by simpa [e, Equiv.piEquivPiSubtypeProd, hj, τP] using congrFun h ⟨j, hj⟩⟩
  have hcardP : Fintype.card ({j : Fin M // j ∈ P} → Bool) = 2 ^ s := by simp [Fintype.card_pi, hP]
  have hcardA : #(Finset.univ.filter fun α : {j : Fin M // j ∈ P} → Bool ↦ α ≠ τP) = 2 ^ s - 1 := by
    rw [Finset.filter_ne', Finset.card_erase_of_mem (Finset.mem_univ τP), Finset.card_univ, hcardP]
  have htot : #(Finset.univ.filter Q) = 2 ^ s * #(Finset.univ.filter Qcompl) := by
    rw [← hcardP, ← Finset.card_univ, ← Finset.card_product]
    refine Finset.card_bij (fun σ _ ↦ e σ) (fun σ hσ ↦ ?_) (fun _ _ _ _ h ↦ e.injective h)
      (fun p hp ↦ ⟨e.symm p, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        (hQ_eq p.1 p.2).mpr (Finset.mem_filter.mp (Finset.mem_product.mp hp).2).2⟩,
        e.apply_symm_apply p⟩)
    have h1 : Q (e.symm ((e σ).1, (e σ).2)) := by
      simpa [Prod.mk.eta] using (Finset.mem_filter.mp hσ).2
    exact Finset.mem_product.mpr ⟨Finset.mem_univ _,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hQ_eq (e σ).1 (e σ).2).mp h1⟩⟩
  have hsub : #(Finset.univ.filter fun σ : Fin M → Bool ↦ Q σ ∧ ¬ ∀ j ∈ P, σ j = τ j) =
      (2 ^ s - 1) * #(Finset.univ.filter Qcompl) := by
    rw [← hcardA, ← Finset.card_product]
    refine Finset.card_bij (fun σ _ ↦ e σ) (fun σ hσ ↦ ?_) (fun _ _ _ _ h ↦ e.injective h)
      (fun p hp ↦ ⟨e.symm p, ?_, e.apply_symm_apply p⟩)
    · obtain ⟨hQσ, hnp⟩ := (Finset.mem_filter.mp hσ).2
      have hQσ' : Q (e.symm ((e σ).1, (e σ).2)) := by simpa [Prod.mk.eta] using hQσ
      have hnp' : ¬ ∀ j ∈ P, e.symm ((e σ).1, (e σ).2) j = τ j := by simpa [Prod.mk.eta] using hnp
      exact Finset.mem_product.mpr
        ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hpat_eq (e σ).1 (e σ).2).not.mp hnp'⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hQ_eq (e σ).1 (e σ).2).mp hQσ'⟩⟩
    · obtain ⟨hp1, hp2⟩ := Finset.mem_product.mp hp
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      have hA := (hQ_eq p.1 p.2).mpr (Finset.mem_filter.mp hp2).2
      have hB := (hpat_eq p.1 p.2).not.mpr (Finset.mem_filter.mp hp1).2
      simpa [Prod.mk.eta] using And.intro hA hB
  rw [hsub, htot]; ring

private lemma card_filter_avoid_disjoint_blocks {M s : ℕ} :
    ∀ {t : ℕ} (P : Fin t → Finset (Fin M)),
      (Pairwise fun i₁ i₂ ↦ Disjoint (P i₁) (P i₂)) →
      (∀ i, #(P i) = s) → ∀ (τ : Fin t → Fin M → Bool),
      #(Finset.univ.filter fun σ : Fin M → Bool ↦ ∀ i : Fin t, ¬ ∀ j ∈ P i, σ j = τ i j) *
          2 ^ (t * s) =
        (2 ^ s - 1) ^ t * 2 ^ M
  | 0, _, _, _, _ => by simp [Fintype.card_pi]
  | t + 1, P, hdisj, hcard, τ => by
    classical
    let P' : Fin t → Finset (Fin M) := fun i ↦ P i.castSucc
    let τ' : Fin t → Fin M → Bool := fun i ↦ τ i.castSucc
    let Q : (Fin M → Bool) → Prop := fun σ ↦ ∀ i : Fin t, ¬ ∀ j ∈ P' i, σ j = τ' i j
    have ih := card_filter_avoid_disjoint_blocks P'
      (fun _ _ hne ↦ hdisj (Fin.castSucc_injective t |>.ne hne)) (fun i ↦ hcard i.castSucc) τ'
    have hQ : ∀ σ₁ σ₂ : Fin M → Bool,
        (∀ j ∉ P (Fin.last t), σ₁ j = σ₂ j) → (Q σ₁ ↔ Q σ₂) := fun σ₁ σ₂ hagree ↦
      forall_congr' fun i ↦ not_congr <| forall₂_congr fun j hj ↦ by
        rw [hagree j (Finset.disjoint_left.mp (hdisj (Fin.castSucc_lt_last i).ne) hj)]
    have hstep := card_filter_avoid_single (hcard (Fin.last t)) (τ (Fin.last t)) Q hQ
    have hfilt : (Finset.univ.filter fun σ : Fin M → Bool ↦
        ∀ i : Fin (t + 1), ¬ ∀ j ∈ P i, σ j = τ i j) =
        Finset.univ.filter fun σ : Fin M → Bool ↦
          Q σ ∧ ¬ ∀ j ∈ P (Fin.last t), σ j = τ (Fin.last t) j := by
      ext σ
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.forall_fin_succ', Q, P', τ']
    calc #(Finset.univ.filter fun σ : Fin M → Bool ↦
          ∀ i : Fin (t + 1), ¬ ∀ j ∈ P i, σ j = τ i j) * 2 ^ ((t + 1) * s)
        = (#(Finset.univ.filter fun σ ↦
            Q σ ∧ ¬ ∀ j ∈ P (Fin.last t), σ j = τ (Fin.last t) j) * 2 ^ s) * 2 ^ (t * s) := by
          rw [hfilt, Nat.add_mul, one_mul, pow_add]; ring
      _ = (2 ^ s - 1) * (#(Finset.univ.filter Q) * 2 ^ (t * s)) := by rw [hstep]; ring
      _ = (2 ^ s - 1) ^ (t + 1) * 2 ^ M := by rw [ih, pow_succ]; ring

private lemma two_mul_half_zmod (M : ℕ) :
    (2 : ZMod (2 * M + 1)) * ((M + 1 : ℕ) : ZMod (2 * M + 1)) = 1 := by
  have h : ((2 * (M + 1) : ℕ) : ZMod (2 * M + 1)) = 1 := by
    rw [show 2 * (M + 1) = (2 * M + 1) + 1 by omega, Nat.cast_add, ZMod.natCast_self, zero_add,
      Nat.cast_one]
  simpa [Nat.cast_mul] using h

private def selfCollSet (M : ℕ) (S : Finset (ZMod (2 * M + 1))) : Finset (ZMod (2 * M + 1)) :=
  (S ×ˢ S).image fun p ↦ ((M + 1 : ℕ) : ZMod (2 * M + 1)) * (p.1 + p.2)

private lemma card_selfCollSet_le (M : ℕ) (S : Finset (ZMod (2 * M + 1))) :
    #(selfCollSet M S) ≤ #S ^ 2 :=
  Finset.card_image_le.trans_eq (by rw [Finset.card_product, sq])

private lemma subset_selfCollSet (M : ℕ) (S : Finset (ZMod (2 * M + 1))) :
    S ⊆ selfCollSet M S := fun u hu ↦
  Finset.mem_image.mpr ⟨(u, u), Finset.mem_product.mpr ⟨hu, hu⟩, by
    calc ((M + 1 : ℕ) : ZMod (2 * M + 1)) * (u + u)
        = ((2 : ZMod (2 * M + 1)) * ((M + 1 : ℕ) : ZMod (2 * M + 1))) * u := by ring
      _ = u := by rw [two_mul_half_zmod, one_mul]⟩

private def crossCollSet (M : ℕ) (S : Finset (ZMod (2 * M + 1)))
    (zr : ZMod (2 * M + 1)) : Finset (ZMod (2 * M + 1)) :=
  ((S ×ˢ S).image fun p ↦ zr + p.1 - p.2) ∪ ((S ×ˢ S).image fun p ↦ -zr + p.1 + p.2)

private lemma card_crossCollSet_le (M : ℕ) (S : Finset (ZMod (2 * M + 1)))
    (zr : ZMod (2 * M + 1)) :
    #(crossCollSet M S zr) ≤ 2 * #S ^ 2 :=
  (Finset.card_union_le _ _).trans <|
    (add_le_add Finset.card_image_le Finset.card_image_le).trans_eq
      (by rw [Finset.card_product]; ring)

private def candBlock {M : ℕ} (S : Finset (ZMod (2 * M + 1))) (z : ZMod (2 * M + 1))
    (hz : z ∉ selfCollSet M S) : Finset (Fin M) :=
  S.attach.image fun u ↦ pairIdx (z - u.1)
    (sub_ne_zero.mpr fun hzu ↦ hz (subset_selfCollSet M S (hzu ▸ u.2)))

private lemma injOn_pairIdx_sub_of_notMem_selfCollSet {M : ℕ}
    {S : Finset (ZMod (2 * M + 1))} {z : ZMod (2 * M + 1)} (hz : z ∉ selfCollSet M S)
    {u₁ u₂ : ZMod (2 * M + 1)} (hu₁ : u₁ ∈ S) (hu₂ : u₂ ∈ S)
    (hEq : pairIdx (z - u₁) (sub_ne_zero.mpr fun h ↦ hz (subset_selfCollSet M S (h ▸ hu₁))) =
      pairIdx (z - u₂) (sub_ne_zero.mpr fun h ↦ hz (subset_selfCollSet M S (h ▸ hu₂)))) :
    u₁ = u₂ := by
  rcases (pairIdx_eq_iff _ _).mp hEq with hsame | hopp
  · linear_combination -hsame
  · exfalso
    have h2z : (2 : ZMod (2 * M + 1)) * z = u₁ + u₂ := by linear_combination hopp
    have hz_eq : z = ((M + 1 : ℕ) : ZMod (2 * M + 1)) * (u₁ + u₂) := by
      calc z = ((2 : ZMod (2 * M + 1)) * ((M + 1 : ℕ) : ZMod (2 * M + 1))) * z := by
            rw [two_mul_half_zmod, one_mul]
        _ = ((M + 1 : ℕ) : ZMod (2 * M + 1)) * ((2 : ZMod (2 * M + 1)) * z) := by ring
        _ = ((M + 1 : ℕ) : ZMod (2 * M + 1)) * (u₁ + u₂) := by rw [h2z]
    exact hz (Finset.mem_image.mpr ⟨(u₁, u₂), Finset.mem_product.mpr ⟨hu₁, hu₂⟩, hz_eq.symm⟩)

private lemma card_candBlock {M : ℕ} (S : Finset (ZMod (2 * M + 1))) (z : ZMod (2 * M + 1))
    (hz : z ∉ selfCollSet M S) :
    #(candBlock S z hz) = #S := by
  rw [candBlock, Finset.card_image_of_injOn, Finset.card_attach]
  exact fun u₁ _ u₂ _ hEq ↦ Subtype.ext (injOn_pairIdx_sub_of_notMem_selfCollSet hz u₁.2 u₂.2 hEq)

private lemma disjoint_candBlock_of_notMem_crossCollSet {M : ℕ}
    {S : Finset (ZMod (2 * M + 1))} {z₁ z₂ : ZMod (2 * M + 1)}
    (hz₁ : z₁ ∉ selfCollSet M S) (hz₂ : z₂ ∉ selfCollSet M S)
    (hcross : z₂ ∉ crossCollSet M S z₁) :
    Disjoint (candBlock S z₁ hz₁) (candBlock S z₂ hz₂) :=
  Finset.disjoint_left.mpr fun _ hj₁ hj₂ ↦ by
    obtain ⟨u₁, _, rfl⟩ := Finset.mem_image.mp hj₁
    obtain ⟨u₂, _, hEq⟩ := Finset.mem_image.mp hj₂
    rcases (pairIdx_eq_iff _ _).mp hEq with hsame | hopp
    · exact hcross (Finset.mem_union_left _ (Finset.mem_image.mpr
        ⟨(u₂.1, u₁.1), Finset.mem_product.mpr ⟨u₂.2, u₁.2⟩, by linear_combination -hsame⟩))
    · exact hcross (Finset.mem_union_right _ (Finset.mem_image.mpr
        ⟨(u₁.1, u₂.1), Finset.mem_product.mpr ⟨u₁.2, u₂.2⟩, by linear_combination -hopp⟩))

private noncomputable def candPattern {M : ℕ} (A B : Finset (ZMod (2 * M + 1)))
    (z : ZMod (2 * M + 1)) (hz : z ∉ selfCollSet M (A ∪ B)) (j : Fin M) : Bool := by
  classical
  exact if h : ∃ u : {x // x ∈ A ∪ B}, pairIdx (z - u.1)
      (sub_ne_zero.mpr fun hzu ↦ hz (subset_selfCollSet M (A ∪ B) (hzu ▸ u.2))) = j then
    if (Classical.choose h).1 ∈ A then decide ((z - (Classical.choose h).1).val ≤ M)
    else !decide ((z - (Classical.choose h).1).val ≤ M)
  else true

private lemma candBlock_spec {M : ℕ} {A B : Finset (ZMod (2 * M + 1))}
    (hdisj : Disjoint A B) {z : ZMod (2 * M + 1)} (hz : z ∉ selfCollSet M (A ∪ B))
    {σ : Fin M → Bool}
    (hσ : ∀ j ∈ candBlock (A ∪ B) z hz, σ j = candPattern A B z hz j) :
    z ∉ A ∧ z ∉ B ∧
      (∀ a ∈ A, (circulantTournament M σ).Adj z a) ∧
      (∀ b ∈ B, (circulantTournament M σ).Adj b z) := by
  classical
  have hzAB : z ∉ A ∪ B := fun hmem ↦ hz (subset_selfCollSet M (A ∪ B) hmem)
  refine ⟨fun hzA ↦ hzAB (Finset.mem_union_left B hzA),
    fun hzB ↦ hzAB (Finset.mem_union_right A hzB), fun a ha ↦ ?_, fun b hb ↦ ?_⟩
  · have haU : a ∈ A ∪ B := Finset.mem_union_left B ha
    have hza : z - a ≠ 0 := sub_ne_zero.mpr fun h ↦ hzAB (h ▸ haU)
    have hex : ∃ u : {x // x ∈ A ∪ B}, pairIdx (z - u.1)
        (sub_ne_zero.mpr fun hzu ↦ hz (subset_selfCollSet M (A ∪ B) (hzu ▸ u.2))) =
        pairIdx (z - a) hza := ⟨⟨a, haU⟩, rfl⟩
    have hchoose : (Classical.choose hex).1 = a :=
      injOn_pairIdx_sub_of_notMem_selfCollSet hz (Classical.choose hex).2 haU
        (Classical.choose_spec hex)
    have hσj := hσ _ (Finset.mem_image.mpr ⟨⟨a, haU⟩, Finset.mem_attach _ _, rfl⟩)
    simp only [candPattern, hex, ↓reduceDIte, hchoose, ha, ↓reduceIte] at hσj
    rwa [circulantTournament_adj, mem_circulantConnSet_iff_pairIdx hza]
  · have hbU : b ∈ A ∪ B := Finset.mem_union_right A hb
    have hbnA : b ∉ A := Finset.disjoint_right.mp hdisj hb
    have hzb : z - b ≠ 0 := sub_ne_zero.mpr fun h ↦ hzAB (h ▸ hbU)
    have hex : ∃ u : {x // x ∈ A ∪ B}, pairIdx (z - u.1)
        (sub_ne_zero.mpr fun hzu ↦ hz (subset_selfCollSet M (A ∪ B) (hzu ▸ u.2))) =
        pairIdx (z - b) hzb := ⟨⟨b, hbU⟩, rfl⟩
    have hchoose : (Classical.choose hex).1 = b :=
      injOn_pairIdx_sub_of_notMem_selfCollSet hz (Classical.choose hex).2 hbU
        (Classical.choose_spec hex)
    have hσj := hσ _ (Finset.mem_image.mpr ⟨⟨b, hbU⟩, Finset.mem_attach _ _, rfl⟩)
    simp only [candPattern, hex, ↓reduceDIte, hchoose, hbnA, ↓reduceIte] at hσj
    rw [circulantTournament_adj, show b - z = -(z - b) from (neg_sub z b).symm,
      neg_mem_circulantConnSet_iff hzb, mem_circulantConnSet_iff_pairIdx hzb, hσj]
    cases decide ((z - b).val ≤ M) <;> decide

private lemma exists_disjoint_cand_family {M s : ℕ} (hs : 1 ≤ s)
    {S : Finset (ZMod (2 * M + 1))} (hS : #S = s) :
    ∀ k ≤ M / s ^ 2, ∃ z : Fin k → ZMod (2 * M + 1),
      (∀ i, z i ∉ selfCollSet M S) ∧ Pairwise fun i₁ i₂ ↦ z i₂ ∉ crossCollSet M S (z i₁)
  | 0, _ => ⟨Fin.elim0, fun i ↦ i.elim0, fun i ↦ i.elim0⟩
  | k + 1, hk => by
    have : NeZero (2 * M + 1) := ⟨by omega⟩
    obtain ⟨z₀, hz₀_self, hz₀_cross⟩ := exists_disjoint_cand_family hs hS k (by omega)
    let F : Finset (ZMod (2 * M + 1)) :=
      selfCollSet M S ∪ Finset.univ.biUnion fun i : Fin k ↦ crossCollSet M S (z₀ i)
    have hF_card : #F < Fintype.card (ZMod (2 * M + 1)) := by
      have hbi : #(Finset.univ.biUnion fun i : Fin k ↦ crossCollSet M S (z₀ i)) ≤
          k * (2 * s ^ 2) := Finset.card_biUnion_le.trans <|
        (Finset.sum_le_sum fun i _ ↦ by simpa [hS] using card_crossCollSet_le M S (z₀ i)).trans_eq
          (by simp)
      have hself : #(selfCollSet M S) ≤ s ^ 2 := by simpa [hS] using card_selfCollSet_le M S
      have hks : (k + 1) * s ^ 2 ≤ M :=
        (Nat.mul_le_mul_right (s ^ 2) hk).trans (Nat.div_mul_le_self M (s ^ 2))
      have hs2 : 1 ≤ s ^ 2 := by nlinarith
      calc #F ≤ s ^ 2 + k * (2 * s ^ 2) := (Finset.card_union_le _ _).trans (add_le_add hself hbi)
        _ < 2 * ((k + 1) * s ^ 2) := by nlinarith
        _ ≤ 2 * M := Nat.mul_le_mul_left 2 hks
        _ < Fintype.card (ZMod (2 * M + 1)) := by rw [ZMod.card]; omega
    have hne : (Finset.univ \ F).Nonempty := Finset.nonempty_iff_ne_empty.mpr fun hemp ↦
      hF_card.not_ge (by simpa using Finset.card_le_card (Finset.sdiff_eq_empty_iff_subset.mp hemp))
    obtain ⟨zk, hzk⟩ := hne
    have hzk_nF : zk ∉ F := (Finset.mem_sdiff.mp hzk).2
    have hzk_self : zk ∉ selfCollSet M S := fun hm ↦ hzk_nF (Finset.mem_union_left _ hm)
    have hzk_right : ∀ i : Fin k, zk ∉ crossCollSet M S (z₀ i) := fun i hm ↦
      hzk_nF (Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, hm⟩))
    have hzk_left : ∀ i : Fin k, z₀ i ∉ crossCollSet M S zk := by
      intro i hm
      rcases Finset.mem_union.mp hm with hm1 | hm2
      · obtain ⟨⟨u₁, u₂⟩, hu, heq⟩ := Finset.mem_image.mp hm1
        obtain ⟨hu₁, hu₂⟩ := Finset.mem_product.mp hu
        exact hzk_right i (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨(u₂, u₁),
          Finset.mem_product.mpr ⟨hu₂, hu₁⟩, by dsimp only at heq; linear_combination -heq⟩))
      · obtain ⟨⟨u₁, u₂⟩, hu, heq⟩ := Finset.mem_image.mp hm2
        exact hzk_right i (Finset.mem_union_right _ (Finset.mem_image.mpr
          ⟨(u₁, u₂), hu, by dsimp only at heq; linear_combination heq⟩))
    refine ⟨Fin.snoc z₀ zk, fun i ↦ Fin.lastCases (by simpa using hzk_self)
      (fun j ↦ by simpa using hz₀_self j) i, fun i₁ i₂ hne_i ↦ ?_⟩
    revert hne_i
    refine Fin.lastCases ?_ ?_ i₁
    · exact Fin.lastCases (fun h ↦ (h rfl).elim) (fun j₂ _ ↦ by simpa using hzk_left j₂) i₂
    · exact fun j₁ ↦ Fin.lastCases (fun _ ↦ by simpa using hzk_right j₁)
        (fun j₂ hne_i ↦ by simpa using hz₀_cross (fun h ↦ hne_i (congrArg Fin.castSucc h))) i₂

private noncomputable def badSignFinset {M : ℕ} (A B : Finset (ZMod (2 * M + 1))) :
    Finset (Fin M → Bool) := by
  classical
  exact Finset.univ.filter fun σ : Fin M → Bool ↦
    ¬ ∃ z : ZMod (2 * M + 1), z ∉ A ∧ z ∉ B ∧
      (∀ a ∈ A, (circulantTournament M σ).Adj z a) ∧
      (∀ b ∈ B, (circulantTournament M σ).Adj b z)

private lemma mem_badSignFinset_iff {M : ℕ} {A B : Finset (ZMod (2 * M + 1))}
    {σ : Fin M → Bool} :
    σ ∈ badSignFinset A B ↔
      ¬ ∃ z : ZMod (2 * M + 1), z ∉ A ∧ z ∉ B ∧
        (∀ a ∈ A, (circulantTournament M σ).Adj z a) ∧
        (∀ b ∈ B, (circulantTournament M σ).Adj b z) := by
  classical simp [badSignFinset]

private lemma card_badSignFinset_le {M s : ℕ} (hs : 1 ≤ s)
    {A B : Finset (ZMod (2 * M + 1))} (hdisj : Disjoint A B) (hcard : #A + #B = s) :
    #(badSignFinset A B) * 2 ^ ((M / s ^ 2) * s) ≤ (2 ^ s - 1) ^ (M / s ^ 2) * 2 ^ M := by
  classical
  have hS : #(A ∪ B) = s := by rw [Finset.card_union_of_disjoint hdisj, hcard]
  obtain ⟨z, hz_self, hz_cross⟩ := exists_disjoint_cand_family hs hS (M / s ^ 2) le_rfl
  let P : Fin (M / s ^ 2) → Finset (Fin M) := fun i ↦ candBlock (A ∪ B) (z i) (hz_self i)
  let τ : Fin (M / s ^ 2) → Fin M → Bool := fun i ↦ candPattern A B (z i) (hz_self i)
  have hP_disj : Pairwise fun i₁ i₂ ↦ Disjoint (P i₁) (P i₂) := fun i₁ i₂ hne ↦
    disjoint_candBlock_of_notMem_crossCollSet (hz_self i₁) (hz_self i₂) (hz_cross hne)
  have hsub : badSignFinset A B ⊆
      Finset.univ.filter fun σ : Fin M → Bool ↦ ∀ i, ¬ ∀ j ∈ P i, σ j = τ i j := fun σ hσ ↦
    Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      fun i hm ↦ mem_badSignFinset_iff.mp hσ ⟨z i, candBlock_spec hdisj (hz_self i) hm⟩⟩
  exact (Nat.mul_le_mul_right _ (Finset.card_le_card hsub)).trans_eq
    (card_filter_avoid_disjoint_blocks P hP_disj (fun i ↦ by rw [card_candBlock, hS]) τ)

private lemma card_prescribed_pairs_le (N s : ℕ) [NeZero N] :
    #((Finset.univ : Finset (Finset (ZMod N) × Finset (ZMod N))).filter fun p ↦
        Disjoint p.1 p.2 ∧ #p.1 + #p.2 = s) ≤ (2 * N) ^ s := by
  let f : (Fin s → ZMod N) × (Fin s → Bool) → Finset (ZMod N) × Finset (ZMod N) :=
    fun q ↦ ((Finset.univ.filter fun i ↦ q.2 i).image q.1,
      (Finset.univ.filter fun i ↦ !q.2 i).image q.1)
  have hsub : ((Finset.univ : Finset (Finset (ZMod N) × Finset (ZMod N))).filter fun p ↦
      Disjoint p.1 p.2 ∧ #p.1 + #p.2 = s) ⊆ Finset.univ.image f := by
    rintro ⟨A, B⟩ hp
    obtain ⟨hdisj, hcard⟩ := (Finset.mem_filter.mp hp).2
    have hU : Fintype.card {x : ZMod N // x ∈ A ∪ B} = s := by
      rw [Fintype.card_coe, Finset.card_union_of_disjoint hdisj, hcard]
    let e : Fin s ≃ {x : ZMod N // x ∈ A ∪ B} := (Fintype.equivFinOfCardEq hU).symm
    refine Finset.mem_image.mpr ⟨(fun i ↦ (e i).1, fun i ↦ decide ((e i).1 ∈ A)),
      Finset.mem_univ _, Prod.ext ?_ ?_⟩
    · ext x; simp only [f, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
        decide_eq_true_eq]
      refine ⟨fun ⟨_, hiA, hEq⟩ ↦ hEq ▸ hiA, fun hxA ↦ ?_⟩
      obtain ⟨i, hi⟩ := e.surjective ⟨x, Finset.mem_union_left B hxA⟩
      exact ⟨i, by simpa [hi] using hxA, congrArg Subtype.val hi⟩
    · ext x; simp only [f, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
        Bool.not_eq_true', decide_eq_false_iff_not]
      refine ⟨fun ⟨i, hnA, hEq⟩ ↦ hEq ▸ (Finset.mem_union.mp (e i).2).resolve_left hnA,
        fun hxB ↦ ?_⟩
      obtain ⟨i, hi⟩ := e.surjective ⟨x, Finset.mem_union_right A hxB⟩
      exact ⟨i, by simpa [hi] using Finset.disjoint_right.mp hdisj hxB, congrArg Subtype.val hi⟩
  refine (Finset.card_le_card hsub).trans (Finset.card_image_le.trans_eq ?_)
  rw [Finset.card_univ, Fintype.card_prod, Fintype.card_pi, Fintype.card_pi]
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ZMod.card, Fintype.card_bool]
  ring

private lemma exists_ec_circulantTournament_of_real_bound {M s : ℕ} (hs1 : 1 ≤ s)
    (hsN : s < 2 * M + 1)
    (hprob : ((2 * (2 * M + 1) : ℕ) : ℝ) ^ s *
      (1 - (1 / 2 : ℝ) ^ s) ^ (M / s ^ 2) < 1) :
    ∃ σ : Fin M → Bool, IsExistentiallyClosed (circulantTournament M σ) s := by
  classical
  have : NeZero (2 * M + 1) := ⟨by omega⟩
  let t := M / s ^ 2
  let pairs := ((Finset.univ :
      Finset (Finset (ZMod (2 * M + 1)) × Finset (ZMod (2 * M + 1)))).filter fun p ↦
    Disjoint p.1 p.2 ∧ #p.1 + #p.2 = s)
  let allBad := pairs.biUnion fun p ↦ badSignFinset p.1 p.2
  have hall_bound : #allBad * 2 ^ (t * s) ≤
      (2 * (2 * M + 1)) ^ s * (2 ^ s - 1) ^ t * 2 ^ M := by
    calc #allBad * 2 ^ (t * s)
        ≤ ∑ p ∈ pairs, #(badSignFinset p.1 p.2) * 2 ^ (t * s) :=
          (Nat.mul_le_mul_right _ Finset.card_biUnion_le).trans_eq (Finset.sum_mul _ _ _)
      _ ≤ ∑ _ ∈ pairs, (2 ^ s - 1) ^ t * 2 ^ M := Finset.sum_le_sum fun p hp ↦
          card_badSignFinset_le hs1 (Finset.mem_filter.mp hp).2.1 (Finset.mem_filter.mp hp).2.2
      _ = #pairs * ((2 ^ s - 1) ^ t * 2 ^ M) := by simp
      _ ≤ (2 * (2 * M + 1)) ^ s * (2 ^ s - 1) ^ t * 2 ^ M :=
          (Nat.mul_le_mul_right _ (card_prescribed_pairs_le (2 * M + 1) s)).trans_eq
            (mul_assoc _ _ _).symm
  have hstrict_real : ((#allBad * 2 ^ (t * s) : ℕ) : ℝ) < ((2 ^ M * 2 ^ (t * s) : ℕ) : ℝ) := by
    have h2s_pos : 1 ≤ 2 ^ s := Nat.one_le_pow s 2 (by decide)
    have hratio : (((2 ^ s - 1 : ℕ) : ℝ) / (2 : ℝ) ^ s) ^ t = (1 - (1 / 2 : ℝ) ^ s) ^ t := by
      congr 1; rw [Nat.cast_sub h2s_pos, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one, sub_div,
        div_self (by positivity), one_div_pow]
    have hts : ((2 : ℝ) ^ s) ^ t = (2 : ℝ) ^ (t * s) := by rw [← pow_mul, mul_comm]
    calc ((#allBad * 2 ^ (t * s) : ℕ) : ℝ)
        ≤ (((2 * (2 * M + 1)) ^ s * (2 ^ s - 1) ^ t * 2 ^ M : ℕ) : ℝ) := Nat.cast_le.mpr hall_bound
      _ = (((2 * (2 * M + 1) : ℕ) : ℝ) ^ s * (1 - (1 / 2 : ℝ) ^ s) ^ t) *
            ((2 ^ M * 2 ^ (t * s) : ℕ) : ℝ) := by rw [← hratio, div_pow, hts]; push_cast; field_simp
      _ < ((2 ^ M * 2 ^ (t * s) : ℕ) : ℝ) := by
          simpa using mul_lt_mul_of_pos_right hprob (by positivity)
  have hall_lt : #allBad < Fintype.card (Fin M → Bool) := by
    simpa [Fintype.card_pi] using Nat.lt_of_mul_lt_mul_right (Nat.cast_lt.mp hstrict_real)
  have hgood_ne : (Finset.univ \ allBad).Nonempty := Finset.nonempty_iff_ne_empty.mpr fun hemp ↦
    hall_lt.not_ge (by simpa using Finset.card_le_card (Finset.sdiff_eq_empty_iff_subset.mp hemp))
  obtain ⟨σ, hσ⟩ := hgood_ne
  refine ⟨σ, isExistentiallyClosed_of_exact_card
    (isTournament_circulantTournament M σ) (by simpa [ZMod.card] using hsN)
    fun A B hdisj hcard ↦ ?_⟩
  by_contra hno
  exact (Finset.mem_sdiff.mp hσ).2 (Finset.mem_biUnion.mpr
    ⟨(A, B), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hdisj, hcard⟩,
      mem_badSignFinset_iff.mpr hno⟩)

/-! #### 3b. Asymptotic Bounds and Eventual Numerical Estimates -/

private lemma ecRealExpr_eq (C : ℝ) (M : ℕ) :
    Real.logb 2 (M : ℝ) - 4 * Real.logb 2 (Real.log (M : ℝ)) - C =
      (Real.log (M : ℝ) - 4 * Real.log (Real.log (M : ℝ))) / Real.log 2 - C := by
  rw [Real.logb, Real.logb, sub_div, mul_div_assoc]

private lemma tendsto_half_pred_atTop :
    Tendsto (fun n : ℕ ↦ (((n - 1) / 2 : ℕ) : ℝ)) atTop atTop :=
  tendsto_atTop_atTop.mpr fun b ↦ ⟨2 * ⌈max b 0⌉₊ + 1, fun n hn ↦
    (le_max_left b 0).trans ((Nat.le_ceil _).trans
      (by exact_mod_cast (show ⌈max b 0⌉₊ ≤ (n - 1) / 2 by omega)))⟩

private lemma tendsto_ecReal_atTop (C : ℝ) :
    Tendsto (fun n : ℕ ↦
      Real.logb 2 (((n - 1) / 2 : ℕ) : ℝ) -
        4 * Real.logb 2 (Real.log (((n - 1) / 2 : ℕ) : ℝ)) - C) atTop atTop := by
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hcore : Tendsto (fun y : ℝ ↦ y - 4 * Real.log y) atTop atTop := by
    have hratio : Tendsto (fun y : ℝ ↦ 1 - 4 * (Real.log y / y)) atTop (𝓝 (1 - 4 * 0)) :=
      tendsto_const_nhds.sub ((Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero).const_mul 4
        |>.congr fun y ↦ by simp)
    rw [mul_zero, sub_zero] at hratio
    refine (tendsto_id.atTop_mul_pos zero_lt_one hratio).congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with y hy
    change y * (1 - 4 * (Real.log y / y)) = y - 4 * Real.log y
    field_simp
  have hdiv : Tendsto (fun x : ℝ ↦
      (Real.log x - 4 * Real.log (Real.log x)) / Real.log 2 - C) atTop atTop :=
    ((hcore.comp Real.tendsto_log_atTop).atTop_div_const hlog2_pos).atTop_add tendsto_const_nhds
  exact (hdiv.comp tendsto_half_pred_atTop).congr fun n ↦ (ecRealExpr_eq C ((n - 1) / 2)).symm

/-- For every fixed `C : ℝ`, `ecNatSeq C n` tends to `atTop` as `n → ∞`. -/
theorem tendsto_ecNatSeq_atTop (C : ℝ) : Tendsto (ecNatSeq C) atTop atTop :=
  tendsto_atTop_atTop.mpr fun k ↦
    let ⟨N₀, hN₀⟩ := (tendsto_atTop_atTop.mp (tendsto_ecReal_atTop C)) (k : ℝ)
    ⟨N₀, fun n hn ↦ by rw [ecNatSeq_def]; exact Nat.le_floor (hN₀ n hn)⟩

/-- Asymptotic expansion `ecSeq C n - log₂ n = O(log (log n))` as `n → ∞`. -/
theorem ecSeq_sub_logb_isBigO (C : ℝ) :
    (fun n : ℕ ↦ (ecSeq C n : ℝ) - Real.logb 2 (n : ℝ)) =O[Filter.atTop]
      fun n : ℕ ↦ Real.log (Real.log (n : ℝ)) := by
  have hlog2_gt1 : (1 : ℝ) < 2 := by norm_num
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos hlog2_gt1
  have hexp1 : Real.exp 1 ≤ 3 := by
    linarith [Real.exp_le_two_add_div_two_sub (x := 1) (by norm_num) (by norm_num)]
  have hexp3 : Real.exp 3 < (30 : ℝ) := by
    calc Real.exp 3 = Real.exp (3 * 1) := by ring_nf
      _ = Real.exp 1 ^ 3 := Real.exp_nat_mul 1 3
      _ ≤ 3 ^ 3 := pow_le_pow_left₀ (Real.exp_nonneg 1) hexp1 3
      _ < 30 := by norm_num
  refine IsBigO.of_bound (4 / Real.log 2 + |C| + 3) ?_
  filter_upwards [eventually_ge_atTop (30 : ℕ)] with n hn
  let M : ℕ := (n - 1) / 2
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hM_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (show 0 < M by omega)
  have hM_gt_e : Real.exp 1 < (M : ℝ) := by
    linarith [show (3 : ℝ) < (M : ℝ) by exact_mod_cast (show 3 < M by omega)]
  have hlogM_gt1 : 1 < Real.log (M : ℝ) := (Real.lt_log_iff_exp_lt hM_pos).mpr hM_gt_e
  have hM_le_n : (M : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show M ≤ n by omega)
  have hn_le_4M : (n : ℝ) ≤ 4 * (M : ℝ) := by exact_mod_cast (show n ≤ 4 * M by omega)
  have hlogn_gt3 : 3 < Real.log (n : ℝ) :=
    (Real.lt_log_iff_exp_lt hn_pos).mpr (hexp3.trans_le (by exact_mod_cast hn))
  have hloglogn_gt1 : 1 < Real.log (Real.log (n : ℝ)) := by
    rw [← Real.exp_lt_exp, Real.exp_log (by positivity)]; linarith
  have hloglog_nonneg : 0 ≤ Real.log (Real.log (M : ℝ)) := Real.log_nonneg hlogM_gt1.le
  have hloglog_le : Real.log (Real.log (M : ℝ)) ≤ Real.log (Real.log (n : ℝ)) :=
    Real.log_le_log (zero_lt_one.trans hlogM_gt1) (Real.log_le_log hM_pos hM_le_n)
  have hlogb_diff : |Real.logb 2 (M : ℝ) - Real.logb 2 (n : ℝ)| ≤ 2 := by
    have h4 : Real.logb 2 (4 * (M : ℝ)) = 2 + Real.logb 2 (M : ℝ) := by
      rw [Real.logb_mul (by norm_num) hM_pos.ne', show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num,
        Real.logb_pow, Real.logb_self_eq_one hlog2_gt1]; ring
    rw [abs_le]
    exact ⟨by linarith [Real.logb_le_logb_of_le hlog2_gt1 hn_pos hn_le_4M],
      by linarith [Real.logb_le_logb_of_le hlog2_gt1 hM_pos hM_le_n]⟩
  let x : ℝ := Real.logb 2 (M : ℝ) - 4 * Real.logb 2 (Real.log (M : ℝ)) - C
  have hfloor_diff : |(⌊x⌋ : ℝ) - x| ≤ 1 :=
    abs_le.mpr ⟨by linarith [Int.lt_floor_add_one x], by linarith [Int.floor_le x]⟩
  have hterm4 : |4 * Real.logb 2 (Real.log (M : ℝ))| ≤
      (4 / Real.log 2) * Real.log (Real.log (n : ℝ)) := by
    rw [Real.logb, abs_of_nonneg (by positivity)]
    exact (show 4 * (Real.log (Real.log (M : ℝ)) / Real.log 2) =
      (4 / Real.log 2) * Real.log (Real.log (M : ℝ)) by ring).trans_le
      (mul_le_mul_of_nonneg_left hloglog_le (by positivity))
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (zero_lt_one.trans hloglogn_gt1), ecSeq_def]
  change |(⌊x⌋ : ℝ) - Real.logb 2 (n : ℝ)| ≤
    (4 / Real.log 2 + |C| + 3) * Real.log (Real.log (n : ℝ))
  have hsplit : (⌊x⌋ : ℝ) - Real.logb 2 (n : ℝ) =
      ((⌊x⌋ : ℝ) - x) + (Real.logb 2 (M : ℝ) - Real.logb 2 (n : ℝ)) -
        4 * Real.logb 2 (Real.log (M : ℝ)) - C := by dsimp only [x]; ring
  rw [hsplit]
  have htri1 := abs_sub (((⌊x⌋ : ℝ) - x) + (Real.logb 2 (M : ℝ) - Real.logb 2 (n : ℝ)) -
    4 * Real.logb 2 (Real.log (M : ℝ))) C
  have htri2 := abs_sub (((⌊x⌋ : ℝ) - x) + (Real.logb 2 (M : ℝ) - Real.logb 2 (n : ℝ)))
    (4 * Real.logb 2 (Real.log (M : ℝ)))
  have htri3 := abs_add_le ((⌊x⌋ : ℝ) - x) (Real.logb 2 (M : ℝ) - Real.logb 2 (n : ℝ))
  have hposC : 0 ≤ |C| := abs_nonneg C
  nlinarith

/-- Asymptotic expansion `(ecNatSeq C n : ℝ) - log₂ n = O(log (log n))` as `n → ∞`. -/
theorem ecNatSeq_sub_logb_isBigO (C : ℝ) :
    (fun n : ℕ ↦ (ecNatSeq C n : ℝ) - Real.logb 2 (n : ℝ)) =O[Filter.atTop]
      fun n : ℕ ↦ Real.log (Real.log (n : ℝ)) := by
  refine (ecSeq_sub_logb_isBigO C).congr' ?_ EventuallyEq.rfl
  obtain ⟨N₀, hN₀⟩ := (tendsto_atTop_atTop.mp (tendsto_ecReal_atTop C)) 0
  filter_upwards [eventually_ge_atTop N₀] with n hn
  have hcast : (ecNatSeq C n : ℤ) = ecSeq C n := by
    rw [ecNatSeq_def, ecSeq_def, Int.natCast_floor_eq_floor (hN₀ n hn)]
  have hreal : (ecSeq C n : ℝ) = (ecNatSeq C n : ℝ) := by exact_mod_cast hcast.symm
  rw [hreal]

private lemma real_prob_lt_one_of_ec_bounds {M s : ℕ} (hM16 : 16 ≤ M) (hs1 : 1 ≤ s)
    (hlogM_gt1 : 1 < Real.log (M : ℝ))
    (hs_le_logM : (s : ℝ) ≤ Real.log (M : ℝ) / Real.log 2)
    (hs_sq_lt : (s : ℝ) ^ 2 < (M : ℝ) / 4)
    (h2s_upper : (2 : ℝ) ^ s ≤ (M : ℝ) / ((2 : ℝ) ^ 10 * Real.log (M : ℝ) ^ 4)) :
    ((2 * (2 * M + 1) : ℕ) : ℝ) ^ s * (1 - (1 / 2 : ℝ) ^ s) ^ (M / s ^ 2) < 1 := by
  have hM_pos : (0 : ℝ) < (M : ℝ) := by positivity
  have hlogM_pos : 0 < Real.log (M : ℝ) := zero_lt_one.trans hlogM_gt1
  have hlog2_gt_half : (1 / 2 : ℝ) < Real.log 2 := (Real.lt_log_iff_exp_lt (by norm_num)).mpr
    (by linarith [Real.exp_lt_two_add_div_two_sub (x := 1 / 2) (by norm_num) (by norm_num)])
  have hlog2_pos : 0 < Real.log 2 := by linarith
  let t : ℕ := M / s ^ 2
  have hs2_pos_nat : 0 < s ^ 2 := by positivity
  have ht_lower : (M : ℝ) / (s : ℝ) ^ 2 - 1 < (t : ℝ) := by
    have hdiv_mod : s ^ 2 * t + M % s ^ 2 = M := Nat.div_add_mod M (s ^ 2)
    have hmod_lt : M % s ^ 2 < s ^ 2 := Nat.mod_lt M hs2_pos_nat
    have hlt_real : (M : ℝ) < ((s : ℝ) ^ 2) * ((t : ℝ) + 1) := by
      exact_mod_cast (show M < s ^ 2 * (t + 1) by nlinarith)
    exact sub_lt_iff_lt_add.mpr ((div_lt_iff₀ (by positivity)).mpr (by linarith))
  have ht_div_2s : 100 * Real.log (M : ℝ) ^ 2 < (t : ℝ) / (2 : ℝ) ^ s := by
    have hMs2 : 4 < (M : ℝ) / (s : ℝ) ^ 2 := (lt_div_iff₀ (by positivity)).mpr (by linarith)
    have ht_ge : (3 / 4 : ℝ) * ((M : ℝ) / (s : ℝ) ^ 2) < (t : ℝ) := by linarith
    have hs2_upper : (s : ℝ) ^ 2 ≤ Real.log (M : ℝ) ^ 2 / Real.log 2 ^ 2 := by
      simpa [div_pow] using pow_le_pow_left₀ (Nat.cast_nonneg s) hs_le_logM 2
    have hs2_2s : (s : ℝ) ^ 2 * (2 : ℝ) ^ s ≤
        (M : ℝ) / ((2 : ℝ) ^ 10 * Real.log 2 ^ 2 * Real.log (M : ℝ) ^ 2) :=
      (mul_le_mul hs2_upper h2s_upper (by positivity) (by positivity)).trans_eq (by field_simp)
    have hsq : (1 / 4 : ℝ) < Real.log 2 ^ 2 := by nlinarith
    have hcoef : (100 : ℝ) < (3 / 4 : ℝ) * ((2 : ℝ) ^ 10 * Real.log 2 ^ 2) := by
      have h10 : (2 : ℝ) ^ 10 = 1024 := by norm_num
      linarith
    rw [lt_div_iff₀ (by positivity)]
    have hstep1 : 100 * Real.log (M : ℝ) ^ 2 * ((s : ℝ) ^ 2 * (2 : ℝ) ^ s) ≤
        (100 / ((2 : ℝ) ^ 10 * Real.log 2 ^ 2)) * (M : ℝ) :=
      (mul_le_mul_of_nonneg_left hs2_2s (by positivity)).trans_eq (by field_simp)
    have hstep2 : (100 / ((2 : ℝ) ^ 10 * Real.log 2 ^ 2)) * (M : ℝ) < (3 / 4 : ℝ) * (M : ℝ) :=
      mul_lt_mul_of_pos_right ((div_lt_iff₀ (by positivity)).mpr hcoef) hM_pos
    have hstep3 : (3 / 4 : ℝ) * (M : ℝ) < (t : ℝ) * (s : ℝ) ^ 2 :=
      (div_lt_iff₀ (by positivity : 0 < (s : ℝ) ^ 2)).mp (by simpa [mul_div_assoc] using ht_ge)
    nlinarith
  have hs_log_2N : (s : ℝ) * Real.log ((2 * (2 * M + 1) : ℕ) : ℝ) <
      4 * Real.log (M : ℝ) ^ 2 := by
    have h2N_lt_M2 : ((2 * (2 * M + 1) : ℕ) : ℝ) < (M : ℝ) ^ 2 := by
      exact_mod_cast (show 2 * (2 * M + 1) < M ^ 2 by nlinarith)
    have hlog2N : Real.log ((2 * (2 * M + 1) : ℕ) : ℝ) < 2 * Real.log (M : ℝ) :=
      (Real.log_lt_log (by positivity) h2N_lt_M2).trans_eq (by rw [Real.log_pow]; ring)
    have hs_lt_2logM : (s : ℝ) < 2 * Real.log (M : ℝ) :=
      hs_le_logM.trans_lt ((div_lt_iff₀ hlog2_pos).mpr (by nlinarith))
    nlinarith
  have h1sub_nn : 0 ≤ 1 - (1 / 2 : ℝ) ^ s := by
    linarith [pow_le_one₀ (n := s) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)]
  have hexp_pow : (1 - (1 / 2 : ℝ) ^ s) ^ t ≤ Real.exp (-((t : ℝ) / (2 : ℝ) ^ s)) := by
    refine (pow_le_pow_left₀ h1sub_nn (Real.one_sub_le_exp_neg _) t).trans_eq ?_
    rw [← Real.exp_nat_mul]; congr 1; rw [one_div_pow]; ring
  have h2N_eq_exp : ((2 * (2 * M + 1) : ℕ) : ℝ) ^ s =
      Real.exp ((s : ℝ) * Real.log ((2 * (2 * M + 1) : ℕ) : ℝ)) := by
    rw [← Real.exp_log (by positivity : (0 : ℝ) < ((2 * (2 * M + 1) : ℕ) : ℝ)),
      ← Real.exp_nat_mul, Real.log_exp]
  calc ((2 * (2 * M + 1) : ℕ) : ℝ) ^ s * (1 - (1 / 2 : ℝ) ^ s) ^ t
      ≤ Real.exp ((s : ℝ) * Real.log ((2 * (2 * M + 1) : ℕ) : ℝ)) *
          Real.exp (-((t : ℝ) / (2 : ℝ) ^ s)) := by
        rw [← h2N_eq_exp]; exact mul_le_mul_of_nonneg_left hexp_pow (by positivity)
    _ = Real.exp ((s : ℝ) * Real.log ((2 * (2 * M + 1) : ℕ) : ℝ) - (t : ℝ) / (2 : ℝ) ^ s) := by
        rw [← Real.exp_add, sub_eq_add_neg]
    _ < 1 := Real.exp_lt_one_iff.mpr (by nlinarith)

private lemma eventually_ecConst_prob_bound :
    ∀ᶠ M : ℕ in atTop,
      1 ≤ ecNatSeq ecConst (2 * M + 1) ∧
      ecNatSeq ecConst (2 * M + 1) < 2 * M + 1 ∧
      0 ≤ ecSeq ecConst (2 * M + 1) ∧
      (ecNatSeq ecConst (2 * M + 1) : ℤ) = ecSeq ecConst (2 * M + 1) ∧
      ((2 * (2 * M + 1) : ℕ) : ℝ) ^ (ecNatSeq ecConst (2 * M + 1)) *
        (1 - (1 / 2 : ℝ) ^ (ecNatSeq ecConst (2 * M + 1))) ^
          (M / (ecNatSeq ecConst (2 * M + 1)) ^ 2) < 1 := by
  have hlog2_gt1 : (1 : ℝ) < 2 := by norm_num
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos hlog2_gt1
  have hec_M : Tendsto (fun M : ℕ ↦
      Real.logb 2 (M : ℝ) - 4 * Real.logb 2 (Real.log (M : ℝ)) - ecConst) atTop atTop := by
    refine ((tendsto_ecReal_atTop ecConst).comp
      ((tendsto_add_atTop_nat 1).comp (tendsto_id.nsmul_atTop (by positivity : 0 < 2)))).congr
      fun M ↦ ?_
    simp only [Function.comp_apply, id_eq, smul_eq_mul]
    rw [show (2 * M + 1 - 1) / 2 = M by omega]
  have hlog_sq_div : Tendsto (fun M : ℕ ↦ Real.log (M : ℝ) ^ 2 / (M : ℝ)) atTop (𝓝 0) :=
    ((Real.tendsto_pow_log_div_mul_add_atTop 1 0 2 one_ne_zero).comp
      tendsto_natCast_atTop_atTop).congr fun M ↦ by simp
  filter_upwards [eventually_ge_atTop (16 : ℕ), hec_M.eventually_ge_atTop 2,
    hlog_sq_div.eventually (gt_mem_nhds (by positivity : 0 < Real.log 2 ^ 2 / 4))] with
    M hM16 hge2 hsmall
  set s := ecNatSeq ecConst (2 * M + 1) with hs_def
  have hhalf : (2 * M + 1 - 1) / 2 = M := by omega
  let x : ℝ := Real.logb 2 (M : ℝ) - 4 * Real.logb 2 (Real.log (M : ℝ)) - ecConst
  have hx_ge2 : (2 : ℝ) ≤ x := hge2
  have hs_eq_floor : s = ⌊x⌋₊ := by rw [hs_def, ecNatSeq_def, hhalf]
  have hecSeq_eq : ecSeq ecConst (2 * M + 1) = ⌊x⌋ := by rw [ecSeq_def, hhalf]
  have hs_cast : (s : ℤ) = ecSeq ecConst (2 * M + 1) := by
    rw [hs_eq_floor, hecSeq_eq, Int.natCast_floor_eq_floor (by linarith)]
  have hec_nonneg : 0 ≤ ecSeq ecConst (2 * M + 1) := by
    rw [hecSeq_eq]; exact Int.floor_nonneg.mpr (by linarith)
  have hs1 : 1 ≤ s := by
    rw [hs_eq_floor]; exact Nat.le_floor (show ((1 : ℕ) : ℝ) ≤ x by norm_num; linarith)
  have hM_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (show 0 < M by omega)
  have hlogM_gt1 : 1 < Real.log (M : ℝ) := (Real.lt_log_iff_exp_lt hM_pos).mpr <| by
    have h1 : Real.exp 1 ≤ 3 := by
      linarith [Real.exp_le_two_add_div_two_sub (x := 1) (by norm_num) (by norm_num)]
    linarith [show (3 : ℝ) < (M : ℝ) by exact_mod_cast (show 3 < M by omega)]
  have hlogb_logM_pos : 0 < Real.logb 2 (Real.log (M : ℝ)) := Real.logb_pos hlog2_gt1 hlogM_gt1
  have hs_le_x : (s : ℝ) ≤ x := by rw [hs_eq_floor]; exact Nat.floor_le (by linarith)
  have hs_le_logM_div : (s : ℝ) ≤ Real.log (M : ℝ) / Real.log 2 := by
    rw [Real.log_div_log]
    have hC : ecConst = 10 := ecConst_def
    dsimp only [x] at hs_le_x; linarith
  have hs_sq_lt_M : (s : ℝ) ^ 2 < (M : ℝ) / 4 := by
    refine (pow_le_pow_left₀ (Nat.cast_nonneg s) hs_le_logM_div 2).trans_lt ?_
    rw [div_pow, div_lt_iff₀ (by positivity)]
    linarith [(div_lt_iff₀ hM_pos).mp hsmall]
  have hsN : s < 2 * M + 1 := by
    have hs_ge1 : (1 : ℝ) ≤ (s : ℝ) := by exact_mod_cast hs1
    have hs_lt_M : s < M := Nat.cast_lt.mp (show (s : ℝ) < (M : ℝ) by nlinarith)
    omega
  have h2s_upper : (2 : ℝ) ^ s ≤ (M : ℝ) / ((2 : ℝ) ^ 10 * Real.log (M : ℝ) ^ 4) := by
    refine (Real.rpow_natCast (2 : ℝ) s ▸
      Real.rpow_le_rpow_of_exponent_le hlog2_gt1.le hs_le_x).trans_eq ?_
    dsimp only [x]
    rw [ecConst_def, Real.rpow_sub zero_lt_two, Real.rpow_sub zero_lt_two,
      Real.rpow_logb zero_lt_two (by norm_num) hM_pos,
      show (4 : ℝ) * Real.logb 2 (Real.log (M : ℝ)) =
        Real.logb 2 (Real.log (M : ℝ) ^ (4 : ℕ)) by rw [Real.logb_pow]; ring,
      Real.rpow_logb zero_lt_two (by norm_num) (by positivity),
      show ((10 : ℝ)) = ((10 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    field_simp
  exact ⟨hs1, hsN, hec_nonneg, hs_cast,
    real_prob_lt_one_of_ec_bounds hM16 hs1 hlogM_gt1 hs_le_logM_div hs_sq_lt_M h2s_upper⟩

/-- Unconditional existence of `ecNatSeq ecConst n`-existentially closed regular vertex-transitive
tournaments on `Fin n` for every sufficiently large odd integer `n`. -/
theorem exists_regular_vertexTransitive_ec_tournament_ecConst :
    ∃ N₀ : ℕ, ∀ ⦃n : ℕ⦄, N₀ ≤ n → Odd n →
      0 ≤ ecSeq ecConst n ∧ (ecNatSeq ecConst n : ℤ) = ecSeq ecConst n ∧
        ∃ D : Digraph (Fin n),
          D.IsTournament ∧ D.IsRegularOfDegree ((n - 1) / 2) ∧
            D.IsVertexTransitive ∧ IsExistentiallyClosed D (ecNatSeq ecConst n) := by
  obtain ⟨M₀, hM₀⟩ := eventually_atTop.mp eventually_ecConst_prob_bound
  refine ⟨2 * M₀ + 1, fun n hn hodd ↦ ?_⟩
  obtain ⟨M, rfl⟩ := hodd
  have hM : M₀ ≤ M := by omega
  have hhalf : (2 * M + 1 - 1) / 2 = M := by omega
  obtain ⟨hs1, hsN, hec_nn, hs_cast, hprob⟩ := hM₀ M hM
  obtain ⟨σ, hσ_ec⟩ := exists_ec_circulantTournament_of_real_bound hs1 hsN hprob
  have : NeZero (2 * M + 1) := ⟨by omega⟩
  let e : ZMod (2 * M + 1) ≃ Fin (2 * M + 1) := (ZMod.finEquiv (2 * M + 1)).symm.toEquiv
  let D : Digraph (Fin (2 * M + 1)) := (circulantTournament M σ).mapEquiv e
  let φ : (circulantTournament M σ).Iso D := (circulantTournament M σ).isoMapEquiv e
  refine ⟨hec_nn, hs_cast, D,
    φ.isTournament_iff.mp (isTournament_circulantTournament M σ), ?_,
    φ.isVertexTransitive_iff.mp (isVertexTransitive_circulantTournament M σ),
    (isExistentiallyClosed_iff_of_iso φ).mp hσ_ec⟩
  rw [hhalf]
  exact φ.isRegularOfDegree_iff.mp (isRegularOfDegree_circulantTournament M σ)

/-- Unconditional Bonato--Gordinowicz--Prałat existence theorem: there exists a fixed constant
`C > 0` and threshold `N₀` such that for every odd `n ≥ N₀`, `Fin n` carries a regular
vertex-transitive `ecNatSeq C n`-existentially closed tournament, with
`ecSeq C n - log₂ n = O(log (log n))`. -/
theorem exists_regular_vertexTransitive_ec_tournament :
    ∃ C > (0 : ℝ), ∃ N₀ : ℕ,
      (∀ ⦃n : ℕ⦄, N₀ ≤ n → Odd n →
        0 ≤ ecSeq C n ∧ (ecNatSeq C n : ℤ) = ecSeq C n ∧
          ∃ D : Digraph (Fin n),
            D.IsTournament ∧ D.IsRegularOfDegree ((n - 1) / 2) ∧
              D.IsVertexTransitive ∧ IsExistentiallyClosed D (ecNatSeq C n)) ∧
      ((fun n : ℕ ↦ (ecSeq C n : ℝ) - Real.logb 2 (n : ℝ)) =O[Filter.atTop]
        fun n : ℕ ↦ Real.log (Real.log (n : ℝ))) := by
  obtain ⟨N₀, hN₀⟩ := exists_regular_vertexTransitive_ec_tournament_ecConst
  exact ⟨ecConst, ecConst_pos, N₀, hN₀, ecSeq_sub_logb_isBigO ecConst⟩

/-- Uniform threshold form of the Bonato--Gordinowicz--Prałat existence theorem: there exists
`C₀ > 0` such that for every fixed constant `C ≥ C₀`, all sufficiently large odd `n` admit a
regular vertex-transitive `ecNatSeq C n`-existentially closed tournament on `Fin n`, with
`ecSeq C n - log₂ n = O(log (log n))`. -/
theorem exists_regular_vertexTransitive_ec_tournament_of_ge :
    ∃ C₀ > (0 : ℝ), ∀ ⦃C : ℝ⦄, C₀ ≤ C → ∃ N₀ : ℕ,
      (∀ ⦃n : ℕ⦄, N₀ ≤ n → Odd n →
        0 ≤ ecSeq C n ∧ (ecNatSeq C n : ℤ) = ecSeq C n ∧
          ∃ D : Digraph (Fin n),
            D.IsTournament ∧ D.IsRegularOfDegree ((n - 1) / 2) ∧
              D.IsVertexTransitive ∧ IsExistentiallyClosed D (ecNatSeq C n)) ∧
      ((fun n : ℕ ↦ (ecSeq C n : ℝ) - Real.logb 2 (n : ℝ)) =O[Filter.atTop]
        fun n : ℕ ↦ Real.log (Real.log (n : ℝ))) := by
  obtain ⟨N₁, hN₁⟩ := exists_regular_vertexTransitive_ec_tournament_ecConst
  refine ⟨ecConst, ecConst_pos, fun C hC ↦ ?_⟩
  obtain ⟨N₂, hN₂⟩ := (tendsto_atTop_atTop.mp (tendsto_ecReal_atTop C)) 0
  refine ⟨max N₁ N₂, ⟨fun n hn hodd ↦ ?_, ecSeq_sub_logb_isBigO C⟩⟩
  have hnonneg : (0 : ℝ) ≤
      Real.logb 2 (((n - 1) / 2 : ℕ) : ℝ) -
        4 * Real.logb 2 (Real.log (((n - 1) / 2 : ℕ) : ℝ)) - C :=
    hN₂ n ((le_max_right N₁ N₂).trans hn)
  have hcast : (ecNatSeq C n : ℤ) = ecSeq C n := by
    rw [ecNatSeq_def, ecSeq_def, Int.natCast_floor_eq_floor hnonneg]
  have hmono : ecNatSeq C n ≤ ecNatSeq ecConst n := by
    rw [ecNatSeq_def, ecNatSeq_def]
    exact Nat.floor_mono (by linarith)
  obtain ⟨_, _, D, hDT, hDreg, hDvt, hDec⟩ := hN₁ ((le_max_left N₁ N₂).trans hn) hodd
  exact ⟨by rw [ecSeq_def]; exact Int.floor_nonneg.mpr hnonneg, hcast,
    D, hDT, hDreg, hDvt, hDec.mono hmono⟩

end BGPExistence

/-! ### 4. Two-Sided Leaf Obstruction -/

section LeafObstruction

/-- Two-sided leaf obstruction: if `D` is a finite `s`-existentially closed tournament on `V` and
`T` is a finite antidirected tree on `W` of order `Fintype.card W = Fintype.card V - 1` possessing
a nonempty vertex set `U` with `U.ncard + 1 ≤ s` such that every vertex outside `U` is a leaf of
`T.toSimpleGraphInclusive` whose neighbor lies in `U`, then `D` contains no copy of `T`. -/
theorem not_containsCopy_of_twoSided_leaf_obstruction {V W : Type*} [Fintype V] [Fintype W]
    {D : Digraph V} {T : Digraph W} {s : ℕ} {U : Set W}
    (hD : IsExistentiallyClosed D s) (hT : IsAntidirectedTree T)
    (hcard : Fintype.card W = Fintype.card V - 1) (hU : U.Nonempty)
    (hleaf : ∀ v : W, v ∉ U →
      T.toSimpleGraphInclusive.IsLeaf v ∧
        ∀ u : W, T.toSimpleGraphInclusive.Adj v u → u ∈ U)
    (hs : U.ncard + 1 ≤ s) :
    ¬ T.ContainsCopy D := by
  classical
  rintro ⟨φ⟩
  have hUncard_pos : 1 ≤ U.ncard := (Set.ncard_pos (Set.toFinite U)).mpr hU
  have hs_lt : s < Fintype.card V := lt_card_of_isExistentiallyClosed hD
  have hntW : Nontrivial W := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  let imT : Finset V := Finset.univ.image φ
  have himT_card : #imT = Fintype.card V - 1 := by
    rw [Finset.card_image_of_injective _ φ.injective, Finset.card_univ, hcard]
  have hcompl_card : #(Finset.univ \ imT) = 1 := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, himT_card]
    omega
  obtain ⟨w, hw_singleton⟩ := Finset.card_eq_one.mp hcompl_card
  have hw_mem : ∀ x : V, x ∉ imT ↔ x = w := fun x ↦ by
    have hiff : x ∈ Finset.univ \ imT ↔ x ∈ ({w} : Finset V) := by rw [hw_singleton]
    simpa using hiff
  let Ufin : Finset W := U.toFinset
  let Upos : Finset W := Ufin ∩ sourceFinset T
  let Uneg : Finset W := Ufin ∩ sinkFinset T
  have hU_disj : Disjoint Upos Uneg :=
    Disjoint.mono inf_le_right inf_le_right
      (disjoint_sourceFinset_sinkFinset_of_isAntidirectedTree hT)
  have hU_union : Upos ∪ Uneg = Ufin := by
    ext u
    simp only [Upos, Uneg, Finset.mem_union, Finset.mem_inter, mem_sourceFinset_iff,
      mem_sinkFinset_iff]
    exact ⟨fun h ↦ h.elim And.left And.left, fun hu ↦ (hT.2 u).imp (⟨hu, ·⟩) (⟨hu, ·⟩)⟩
  let X : Finset V := Upos.image φ
  let Y : Finset V := Uneg.image φ
  have hXY_disj : Disjoint X Y := by
    rw [Finset.disjoint_left]
    intro x hxX hxY
    obtain ⟨u₁, hu₁, rfl⟩ := Finset.mem_image.mp hxX
    obtain ⟨u₂, hu₂, hEq⟩ := Finset.mem_image.mp hxY
    exact Finset.disjoint_left.mp hU_disj hu₁ (φ.injective hEq ▸ hu₂)
  have hw_not_imT : w ∉ imT := (hw_mem w).mpr rfl
  have hw_not_X : w ∉ X := fun hwX ↦ by
    obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp hwX
    exact hw_not_imT (Finset.mem_image_of_mem φ (Finset.mem_univ u))
  have hw_not_Y : w ∉ Y := fun hwY ↦ by
    obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp hwY
    exact hw_not_imT (Finset.mem_image_of_mem φ (Finset.mem_univ u))
  have hXwY_disj : Disjoint (insert w X) Y :=
    Finset.disjoint_insert_left.mpr ⟨hw_not_Y, hXY_disj⟩
  have hXwY_card : #(insert w X) + #Y ≤ s := by
    rw [Finset.card_insert_of_notMem hw_not_X, Finset.card_image_of_injective _ φ.injective,
      Finset.card_image_of_injective _ φ.injective]
    have hsumU : #Upos + #Uneg = U.ncard := by
      rw [← Finset.card_union_of_disjoint hU_disj, hU_union, ← Set.ncard_eq_toFinset_card']
    omega
  obtain ⟨z, hzXw, hzY, hza, hyz⟩ := hD.2 (insert w X) Y hXwY_disj hXwY_card
  have hzw : z ≠ w := fun h ↦ hzXw (h ▸ Finset.mem_insert_self w X)
  have hz_not_X : z ∉ X := fun h ↦ hzXw (Finset.mem_insert_of_mem h)
  have hz_imT : z ∈ imT := by
    by_contra hnot
    exact hzw ((hw_mem z).mp hnot)
  obtain ⟨v, _, rfl⟩ := Finset.mem_image.mp hz_imT
  have hv_not_U : v ∉ U := by
    intro hvU
    have hvUfin : v ∈ Ufin := Set.mem_toFinset.mpr hvU
    rw [← hU_union] at hvUfin
    rcases Finset.mem_union.mp hvUfin with hvpos | hvneg
    · exact hz_not_X (Finset.mem_image_of_mem φ hvpos)
    · exact hzY (Finset.mem_image_of_mem φ hvneg)
  obtain ⟨hv_leaf, hv_nb⟩ := hleaf v hv_not_U
  obtain ⟨u, hvu_adj, _⟩ := SimpleGraph.isLeaf_iff.mp hv_leaf
  have huUfin : u ∈ Ufin := Set.mem_toFinset.mpr (hv_nb u hvu_adj)
  rw [Digraph.toSimpleGraphInclusive, SimpleGraph.fromRel_adj] at hvu_adj
  rcases hvu_adj.2 with hvu | huv
  · have hu_sink : u ∈ Uneg :=
      Finset.mem_inter.mpr ⟨huUfin, mem_sinkFinset_iff.mpr (hT.isSink_right_of_adj hvu)⟩
    exact hD.1.isOriented.not_adj_symm (φ.map_adj hvu)
      (hyz (φ u) (Finset.mem_image_of_mem φ hu_sink))
  · have hu_src : u ∈ Upos :=
      Finset.mem_inter.mpr ⟨huUfin, mem_sourceFinset_iff.mpr (hT.isSource_left_of_adj huv)⟩
    exact hD.1.isOriented.not_adj_symm (φ.map_adj huv)
      (hza (φ u) (Finset.mem_insert_of_mem (Finset.mem_image_of_mem φ hu_src)))

end LeafObstruction

end Papers.arxiv_2610_02390
