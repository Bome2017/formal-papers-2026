module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Franklin Ashworth, Oliver Clarke, Jeffrey
   Giansiracusa, Jackson Jones, Julio Quijas-Aceves, Yue Ren, "The phylogenetic rank of a
   graph", arXiv:2609.19372v1, https://arxiv.org/abs/2609.19372. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.MetricGraph.BunemanTree
public import Papers.arxiv_2609_19372.Defs

import Mathlib.Combinatorics.SimpleGraph.Walk.Operations

/-!
# Graph Geodesics, Locally Antipodal Pairs, Compatible Lap Sets, and Exact Covers

Formalization of graph geodesics, locally antipodal pairs (laps), compatible lap sets (claps),
minimal maximal-clap covers, exact cover characterization of phylogenetic rank, and the 3-prism and
house-with-garden examples from Subsection 5.1 of `arXiv:2609.19372v1` under standard Lean axioms.

## Main declarations
- `IsGraphGeodesic`, `LiesOnGeodesic`, `IsContiguousSubgeodesic`, `IsMaximalGraphGeodesic`,
  `dist_eq_sub_of_isGraphGeodesic`, `geodesic_isometry_iff_dist_endpoints_eq`,
  `TreeEmbedding.exists_coord_geodesic_isometry`, `IsLap`, `lapSet`, `lapFinset`, `LiesOnPair`,
  `liesOnPair_mk_iff_dist_add_eq`, `isLap_mk_iff_exists_isMaximalGraphGeodesic`,
  `exists_isLap_liesOnPair`.
- `RealizesLapSet`, `IsClap`, `IsClap.mono`, `isClap_iff_exists_isRealTree`, `IsMaximalClap`,
  `exists_isMaximalClap_superset`, `treeEmbeddingOfClapCover`,
  `isMinimal_treeEmbeddingOfClapCover_iff`, `minimalMaximalClapCovers`,
  `phylogeneticRank_eq_sInf_minimalMaximalClapCovers`, `houseWithGardenGraph`,
  `isLap_prismGraph_iff`, `isLap_houseWithGardenGraph_iff`, `prismClapCover`,
  `houseWithGardenClapCover`, `phylogeneticRank_houseWithGardenGraph`.

## Source correspondence & errata
- `exactAlgorithm.tex` (`arXiv:2609.19372v1`, L1–518): Defs. 5.1,
  5.4, 5.8, Lemmas 5.2, 5.3, 5.5, 5.9,
  Cor. 5.6, Exs. 5.7, 5.10, and Alg. 5.11.
- Source discrepancies (L31, L76–79): on $K_1$ (`Unit`), $r = k = 0$ has no coordinate
  (`not_exists_coord_geodesic_isometry_bot_unit`) and $\mathcal{A} = \emptyset$
  (`lapSet_bot_unit_eq_empty`, `not_exists_isLap_liesOnPair_bot_unit`).
-/

public section
namespace Papers.arxiv_2609_19372

/-! ### 1. Graph Geodesics, Subgeodesics, and 1-Lipschitz Isometries -/

section Geodesics
variable {V : Type*}
/-- `γ : Fin (k + 1) → V` is a graph geodesic in `G` if consecutive vertices are adjacent and
`G.dist (γ 0) (γ (Fin.last k)) = k`. -/
def IsGraphGeodesic (G : SimpleGraph V) {k : ℕ} (γ : Fin (k + 1) → V) : Prop :=
  (∀ i : Fin k, G.Adj (γ i.castSucc) (γ i.succ)) ∧ G.dist (γ 0) (γ (Fin.last k)) = k
theorem isGraphGeodesic_def (G : SimpleGraph V) {k : ℕ} (γ : Fin (k + 1) → V) :
    IsGraphGeodesic G γ = ((∀ i : Fin k, G.Adj (γ i.castSucc) (γ i.succ)) ∧
      G.dist (γ 0) (γ (Fin.last k)) = k) := by rfl
@[simp, grind =] theorem isGraphGeodesic_iff {G : SimpleGraph V} {k : ℕ} {γ : Fin (k + 1) → V} :
    IsGraphGeodesic G γ ↔ (∀ i : Fin k, G.Adj (γ i.castSucc) (γ i.succ)) ∧
      G.dist (γ 0) (γ (Fin.last k)) = k := by rfl
/-- A vertex `v` lies on `γ : Fin (k + 1) → V` if `v` appears among its entries. -/
def LiesOnGeodesic {k : ℕ} (γ : Fin (k + 1) → V) (v : V) : Prop := ∃ i : Fin (k + 1), γ i = v
theorem liesOnGeodesic_def {k : ℕ} (γ : Fin (k + 1) → V) (v : V) :
    LiesOnGeodesic γ v = ∃ i : Fin (k + 1), γ i = v := by rfl
@[simp, grind =] theorem liesOnGeodesic_iff {k : ℕ} {γ : Fin (k + 1) → V} {v : V} :
    LiesOnGeodesic γ v ↔ ∃ i : Fin (k + 1), γ i = v := by rfl
/-- `γ` is a contiguous subsequence of `γ'` if `γ i = γ' (s + i)` for some shift `s + k ≤ k'`. -/
def IsContiguousSubgeodesic {k k' : ℕ} (γ : Fin (k + 1) → V) (γ' : Fin (k' + 1) → V) : Prop :=
  ∃ (s : ℕ) (_ : s + k ≤ k'), ∀ i : Fin (k + 1), γ i = γ' ⟨s + i.1, by omega⟩
theorem isContiguousSubgeodesic_def {k k' : ℕ} (γ : Fin (k + 1) → V) (γ' : Fin (k' + 1) → V) :
    IsContiguousSubgeodesic γ γ' =
      ∃ (s : ℕ) (_ : s + k ≤ k'), ∀ i : Fin (k + 1), γ i = γ' ⟨s + i.1, by omega⟩ := by rfl
@[simp, grind =] theorem isContiguousSubgeodesic_iff {k k' : ℕ} {γ : Fin (k + 1) → V}
    {γ' : Fin (k' + 1) → V} : IsContiguousSubgeodesic γ γ' ↔
      ∃ (s : ℕ) (_ : s + k ≤ k'), ∀ i : Fin (k + 1), γ i = γ' ⟨s + i.1, by omega⟩ := by rfl
/-- A graph geodesic `γ` in `G` is maximal if no strictly longer geodesic contains `γ`. -/
def IsMaximalGraphGeodesic (G : SimpleGraph V) {k : ℕ} (γ : Fin (k + 1) → V) : Prop :=
  IsGraphGeodesic G γ ∧
    ∀ ⦃k'⦄ (γ' : Fin (k' + 1) → V), IsGraphGeodesic G γ' → IsContiguousSubgeodesic γ γ' → k' ≤ k
theorem isMaximalGraphGeodesic_def (G : SimpleGraph V) {k : ℕ} (γ : Fin (k + 1) → V) :
    IsMaximalGraphGeodesic G γ = (IsGraphGeodesic G γ ∧ ∀ ⦃k'⦄ (γ' : Fin (k' + 1) → V),
      IsGraphGeodesic G γ' → IsContiguousSubgeodesic γ γ' → k' ≤ k) := by rfl
@[simp, grind =] theorem isMaximalGraphGeodesic_iff {G : SimpleGraph V} {k : ℕ}
    {γ : Fin (k + 1) → V} : IsMaximalGraphGeodesic G γ ↔ IsGraphGeodesic G γ ∧ ∀ ⦃k'⦄
      (γ' : Fin (k' + 1) → V), IsGraphGeodesic G γ' → IsContiguousSubgeodesic γ γ' → k' ≤ k := by
  rfl
variable {G : SimpleGraph V} {k : ℕ}
/-- Negated-existential characterization of `IsMaximalGraphGeodesic`. -/
theorem isMaximalGraphGeodesic_iff_not_exists_gt {γ : Fin (k + 1) → V} :
    IsMaximalGraphGeodesic G γ ↔ IsGraphGeodesic G γ ∧ ¬ ∃ k' > k,
      ∃ γ' : Fin (k' + 1) → V, IsGraphGeodesic G γ' ∧ IsContiguousSubgeodesic γ γ' := by
  rw [isMaximalGraphGeodesic_iff]; refine and_congr_right' ⟨fun h ⟨k', hgt, γ', hγ', hsub⟩ ↦
    absurd (h γ' hγ' hsub) (not_le_of_gt hgt),
    fun h k' γ' hγ' hsub ↦ not_lt.mp fun hgt ↦ h ⟨k', hgt, γ', hγ', hsub⟩⟩
private lemma exists_walk_sub {γ : Fin (k + 1) → V}
    (hadj : ∀ i : Fin k, G.Adj (γ i.castSucc) (γ i.succ)) {l₁ l₂ : Fin (k + 1)} (hl : l₁ ≤ l₂) :
    ∃ p : G.Walk (γ l₁) (γ l₂), p.length = l₂.1 - l₁.1 := by
  suffices ∀ d (a b : Fin (k + 1)), a.1 + d = b.1 → ∃ p : G.Walk (γ a) (γ b), p.length = d from
    this (l₂.1 - l₁.1) l₁ l₂ (Nat.add_sub_of_le hl)
  intro d; induction d with
  | zero => intro a b _; cases Fin.ext (by omega : a.1 = b.1); exact ⟨.nil, rfl⟩
  | succ d ih =>
    intro a b _; have := b.2; obtain ⟨p, hp⟩ := ih ⟨a.1 + 1, by omega⟩ b (by simp; omega)
    exact ⟨.cons (hadj ⟨a.1, by omega⟩) p, by simp [hp]⟩
/-- Along any graph geodesic `γ`, `G.dist (γ l₁) (γ l₂) = l₂.1 - l₁.1` for all `l₁ ≤ l₂`. -/
theorem dist_eq_sub_of_isGraphGeodesic {γ : Fin (k + 1) → V} (hγ : IsGraphGeodesic G γ)
    {l₁ l₂ : Fin (k + 1)} (hl : l₁ ≤ l₂) : G.dist (γ l₁) (γ l₂) = l₂.1 - l₁.1 := by
  obtain ⟨p₁, h₁⟩ := exists_walk_sub hγ.1 (Fin.zero_le l₁)
  obtain ⟨p₂, h₂⟩ := exists_walk_sub hγ.1 hl; obtain ⟨p₃, h₃⟩ := exists_walk_sub hγ.1 l₂.le_last
  have d₁ := (SimpleGraph.dist_le p₁).trans_eq h₁; have := (SimpleGraph.dist_le p₂).trans_eq h₂
  have d₃ := (SimpleGraph.dist_le p₃).trans_eq h₃; have : l₁.1 ≤ l₂.1 := hl; have := Fin.is_le l₂
  have := SimpleGraph.Reachable.dist_triangle_left ⟨p₁⟩ (γ (Fin.last k))
  have := SimpleGraph.Reachable.dist_triangle_left ⟨p₂⟩ (γ (Fin.last k)); have := hγ.2
  simp only [Fin.val_zero, Fin.val_last, Nat.sub_zero] at d₁ d₃; omega
/-- Strict-order specialization of `dist_eq_sub_of_isGraphGeodesic` (`l₁ < l₂`). -/
theorem dist_eq_sub_of_isGraphGeodesic_lt {γ : Fin (k + 1) → V} (hγ : IsGraphGeodesic G γ)
    {l₁ l₂ : Fin (k + 1)} (hl : l₁ < l₂) : G.dist (γ l₁) (γ l₂) = l₂.1 - l₁.1 :=
  dist_eq_sub_of_isGraphGeodesic hγ hl.le
/-- Every graph geodesic `γ : Fin (k + 1) → V` is injective. -/
theorem IsGraphGeodesic.injective {γ : Fin (k + 1) → V} (hγ : IsGraphGeodesic G γ) :
    Function.Injective γ := fun i j hij ↦ by
  rcases lt_trichotomy i j with h | rfl | h <;> [skip; rfl; skip] <;>
    (have d := dist_eq_sub_of_isGraphGeodesic_lt hγ h; rw [hij, SimpleGraph.dist_self] at d; omega)
/-- Reversing a graph geodesic `γ` yields a graph geodesic with reversed endpoints. -/
theorem IsGraphGeodesic.rev {γ : Fin (k + 1) → V} (hγ : IsGraphGeodesic G γ) :
    IsGraphGeodesic G (fun i ↦ γ i.rev) := ⟨fun i ↦ by
  have hc : i.castSucc.rev = i.rev.succ := Fin.ext (by simp [Fin.val_rev]; omega)
  have hs : i.succ.rev = i.rev.castSucc := Fin.ext (by simp [Fin.val_rev])
  dsimp only; rw [hc, hs]; exact G.adj_symm (hγ.1 i.rev),
  by dsimp; rw [Fin.rev_zero, Fin.rev_last, @SimpleGraph.dist_comm _ G]; exact hγ.2⟩
private lemma isMaximalGraphGeodesic_rev {γ : Fin (k + 1) → V} (hγ : IsMaximalGraphGeodesic G γ) :
    IsMaximalGraphGeodesic G (fun i ↦ γ i.rev) := by
  refine ⟨hγ.1.rev, fun k' γ' hγ' ⟨s, hs, hsub⟩ ↦ hγ.2 (fun j ↦ γ' j.rev) hγ'.rev
    ⟨k' - k - s, by omega, fun i ↦ ?_⟩⟩
  have h1 := hsub i.rev; dsimp only at h1 ⊢; rw [Fin.rev_rev] at h1
  exact h1.trans (congrArg γ' (Fin.ext (by simp [Fin.val_rev]; omega)))
private lemma isGraphGeodesic_getVert {a b : V} (p : G.Walk a b) (hp : p.length = G.dist a b) :
    IsGraphGeodesic G (fun i : Fin (p.length + 1) ↦ p.getVert i.1) :=
  ⟨fun i ↦ p.adj_getVert_succ i.2, by dsimp; rw [p.getVert_zero, p.getVert_length, hp]⟩
/-- A $1$-Lipschitz map `ι : V → T` is an isometry along `γ` iff it preserves endpoint distance. -/
theorem geodesic_isometry_iff_dist_endpoints_eq {T : Type*} [PseudoMetricSpace T]
    {γ : Fin (k + 1) → V} (hγ : IsGraphGeodesic G γ) {ι : V → T}
    (hlip : ∀ u v, dist (ι u) (ι v) ≤ G.dist u v) :
    (∀ i j, dist (ι (γ i)) (ι (γ j)) = G.dist (γ i) (γ j)) ↔
      dist (ι (γ 0)) (ι (γ (Fin.last k))) = G.dist (γ 0) (γ (Fin.last k)) := by
  refine ⟨fun h ↦ h 0 (Fin.last k), fun h0k i j ↦ ?_⟩
  wlog hij : i ≤ j generalizing i j
  · rw [dist_comm, @SimpleGraph.dist_comm _ G (γ i) (γ j)]; exact this j i (le_of_not_ge hij)
  have hsum : (G.dist (γ 0) (γ i) : ℝ) + G.dist (γ i) (γ j) + G.dist (γ j) (γ (Fin.last k)) =
      G.dist (γ 0) (γ (Fin.last k)) := by
    norm_cast; have : i.1 ≤ j.1 := hij; have : j.1 ≤ k := Fin.is_le j
    rw [dist_eq_sub_of_isGraphGeodesic hγ (Fin.zero_le i), dist_eq_sub_of_isGraphGeodesic hγ hij,
      dist_eq_sub_of_isGraphGeodesic hγ j.le_last, hγ.2]
    simp only [Fin.val_zero, Fin.val_last, Nat.sub_zero]; omega
  linarith [dist_triangle (ι (γ 0)) (ι (γ i)) (ι (γ (Fin.last k))),
    dist_triangle (ι (γ i)) (ι (γ j)) (ι (γ (Fin.last k))),
    hlip (γ 0) (γ i), hlip (γ i) (γ j), hlip (γ j) (γ (Fin.last k))]
/-- For `ι : TreeEmbedding G hG r` and `1 ≤ k ∨ 1 ≤ r`, some factor embeds `γ` isometrically. -/
theorem TreeEmbedding.exists_coord_geodesic_isometry {hG : G.Connected} {r : ℕ}
    (ι : TreeEmbedding G hG r) {γ : Fin (k + 1) → V} (hγ : IsGraphGeodesic G γ)
    (hkr : 1 ≤ k ∨ 1 ≤ r) : ∃ i, ∀ a b, dist (ι (γ a) i) (ι (γ b) i) = G.dist (γ a) (γ b) :=
  let ⟨i, hi⟩ := ι.exists_coord_dist_eq (u := γ 0) (v := γ (Fin.last k))
    (hkr.imp_left fun _ h0k ↦ by have hd := hγ.2; rw [h0k, SimpleGraph.dist_self] at hd; omega)
  ⟨i, (geodesic_isometry_iff_dist_endpoints_eq hγ (ι.dist_coord_le i)).mpr hi⟩
/-- On `[Nontrivial V]`, every geodesic `γ` is embedded isometrically by some factor of `ι`. -/
theorem TreeEmbedding.exists_coord_geodesic_isometry_of_nontrivial [Nontrivial V]
    {hG : G.Connected} {r : ℕ} (ι : TreeEmbedding G hG r) {γ : Fin (k + 1) → V}
    (hγ : IsGraphGeodesic G γ) : ∃ i, ∀ a b, dist (ι (γ a) i) (ι (γ b) i) = G.dist (γ a) (γ b) := by
  obtain ⟨u, v, huv⟩ := exists_pair_ne V; obtain ⟨j, -⟩ := ι.exists_coord_dist_eq (Or.inl huv)
  exact ι.exists_coord_geodesic_isometry hγ (Or.inr (Nat.one_le_of_lt j.pos))
/-- Boundary counterexample at $|V| = 1$, $r = 0$, $k = 0$ on `(⊥ : SimpleGraph Unit)`. -/
theorem not_exists_coord_geodesic_isometry_bot_unit :
    ∃ (ι : TreeEmbedding (⊥ : SimpleGraph Unit) isTree_bot_unit.connected 0)
      (γ : Fin (0 + 1) → Unit), IsGraphGeodesic (⊥ : SimpleGraph Unit) γ ∧ ¬ ∃ i : Fin 0,
        ∀ a b, dist (ι (γ a) i) (ι (γ b) i) = ((⊥ : SimpleGraph Unit).dist (γ a) (γ b) : ℝ) :=
  let ⟨ι⟩ := phylogeneticRank_bot_unit ▸ exists_treeEmbedding_rank _ isTree_bot_unit.connected
  ⟨ι, fun _ ↦ (), ⟨fun i ↦ i.elim0, by simp⟩, fun ⟨i, _⟩ ↦ i.elim0⟩
end Geodesics

/-! ### 2. Locally Antipodal Pairs (Laps) and Maximal Geodesics -/

section Laps
variable {V : Type*}
/-- `p : Sym2 V` is a locally antipodal pair (lap) in `G` if `p` is non-diagonal and moving either
endpoint to an adjacent vertex cannot increase `G.dist`. -/
def IsLap (G : SimpleGraph V) (p : Sym2 V) : Prop := ¬ p.IsDiag ∧ ∀ a b, p = s(a, b) →
  (∀ a', G.Adj a a' → G.dist a' b ≤ G.dist a b) ∧ (∀ b', G.Adj b b' → G.dist a b' ≤ G.dist a b)
theorem isLap_def (G : SimpleGraph V) (p : Sym2 V) :
    IsLap G p = (¬ p.IsDiag ∧ ∀ a b, p = s(a, b) → (∀ a', G.Adj a a' → G.dist a' b ≤ G.dist a b) ∧
      (∀ b', G.Adj b b' → G.dist a b' ≤ G.dist a b)) := by rfl
@[simp, grind =] theorem isLap_mk_iff {G : SimpleGraph V} {a b : V} :
    IsLap G s(a, b) ↔ a ≠ b ∧ (∀ a', G.Adj a a' → G.dist a' b ≤ G.dist a b) ∧
      (∀ b', G.Adj b b' → G.dist a b' ≤ G.dist a b) := by
  rw [isLap_def, Sym2.mk_isDiag_iff]
  refine ⟨fun ⟨hne, h⟩ ↦ ⟨hne, h a b rfl⟩, fun ⟨hne, ha, hb⟩ ↦ ⟨hne, fun u w huw ↦ ?_⟩⟩
  rcases Sym2.eq_iff.mp huw with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  exacts [⟨ha, hb⟩, ⟨fun u' hu' ↦ by
    rw [@SimpleGraph.dist_comm _ G u' a, @SimpleGraph.dist_comm _ G b a]; exact hb u' hu',
    fun w' hw' ↦ by
      rw [@SimpleGraph.dist_comm _ G b w', @SimpleGraph.dist_comm _ G b a]; exact ha w' hw'⟩]
/-- Set $\mathcal{A}$ of all locally antipodal pairs of `G`. -/
def lapSet (G : SimpleGraph V) : Set (Sym2 V) := {p | IsLap G p}
theorem lapSet_def (G : SimpleGraph V) : lapSet G = {p | IsLap G p} := by rfl
@[simp, grind =] theorem mem_lapSet_iff {G : SimpleGraph V} {p : Sym2 V} :
    p ∈ lapSet G ↔ IsLap G p := by rfl
/-- Finite set of all locally antipodal pairs of `G` on `[Fintype V]`. -/
noncomputable def lapFinset [Fintype V] (G : SimpleGraph V) : Finset (Sym2 V) := by
  classical exact (lapSet G).toFinset
theorem lapFinset_def [Fintype V] (G : SimpleGraph V) :
    (lapFinset G : Set (Sym2 V)) = lapSet G := by classical exact Set.coe_toFinset (lapSet G)
@[simp, grind =] theorem mem_lapFinset_iff [Fintype V] {G : SimpleGraph V} {p : Sym2 V} :
    p ∈ lapFinset G ↔ IsLap G p := by classical simp [lapFinset]
@[simp, grind =] theorem coe_lapFinset [Fintype V] (G : SimpleGraph V) :
    (lapFinset G : Set (Sym2 V)) = lapSet G := lapFinset_def G
/-- A vertex `v` lies on `p : Sym2 V` in `G` if `v` lies on a geodesic between `p`'s entries. -/
def LiesOnPair (G : SimpleGraph V) (p : Sym2 V) (v : V) : Prop := ∃ a b, p = s(a, b) ∧
  ∃ (k : ℕ) (γ : Fin (k + 1) → V), IsGraphGeodesic G γ ∧ γ 0 = a ∧ γ (Fin.last k) = b ∧
    LiesOnGeodesic γ v
theorem liesOnPair_def (G : SimpleGraph V) (p : Sym2 V) (v : V) : LiesOnPair G p v =
    (∃ a b, p = s(a, b) ∧ ∃ (k : ℕ) (γ : Fin (k + 1) → V),
      IsGraphGeodesic G γ ∧ γ 0 = a ∧ γ (Fin.last k) = b ∧ LiesOnGeodesic γ v) := by rfl
@[simp, grind =] theorem liesOnPair_iff {G : SimpleGraph V} {p : Sym2 V} {v : V} :
    LiesOnPair G p v ↔ ∃ a b, p = s(a, b) ∧ ∃ (k : ℕ) (γ : Fin (k + 1) → V),
      IsGraphGeodesic G γ ∧ γ 0 = a ∧ γ (Fin.last k) = b ∧ LiesOnGeodesic γ v := by rfl
variable {G : SimpleGraph V}
/-- In a connected graph `G`, `v` lies on `s(a, b)` iff `G.dist a v + G.dist v b = G.dist a b`. -/
theorem liesOnPair_mk_iff_dist_add_eq (hG : G.Connected) (a b v : V) :
    LiesOnPair G s(a, b) v ↔ G.dist a v + G.dist v b = G.dist a b := by
  refine ⟨fun ⟨u, w, huw, k, γ, hγ, h0, hk, i, hi⟩ ↦ ?_, fun hsum ↦ ?_⟩
  · subst h0; subst hk; subst hi; have : i.1 ≤ k := Fin.is_le i
    have htot : G.dist (γ 0) (γ i) + G.dist (γ i) (γ (Fin.last k)) =
        G.dist (γ 0) (γ (Fin.last k)) := by
      rw [dist_eq_sub_of_isGraphGeodesic hγ (Fin.zero_le i),
        dist_eq_sub_of_isGraphGeodesic hγ i.le_last, hγ.2]
      simp only [Fin.val_zero, Fin.val_last, Nat.sub_zero]; omega
    rcases Sym2.eq_iff.mp huw with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exacts [htot, by
      rwa [@SimpleGraph.dist_comm _ G (γ (Fin.last k)) (γ i),
        @SimpleGraph.dist_comm _ G (γ i) (γ 0), add_comm,
        @SimpleGraph.dist_comm _ G (γ (Fin.last k)) (γ 0)]]
  · let p := (hG.geodesicWalk a v).append (hG.geodesicWalk v b)
    have hp : p.length = G.dist a b := by
      rw [SimpleGraph.Walk.length_append, hG.geodesicWalk_length, hG.geodesicWalk_length, hsum]
    refine ⟨a, b, rfl, p.length, fun i ↦ p.getVert i.1, isGraphGeodesic_getVert p hp,
      p.getVert_zero, p.getVert_length,
      ⟨(hG.geodesicWalk a v).length, by rw [SimpleGraph.Walk.length_append]; omega⟩, ?_⟩
    dsimp only [p]; rw [SimpleGraph.Walk.getVert_append]; simp [SimpleGraph.Walk.getVert_zero]
private lemma adj_dist_le_of_isMaximalGraphGeodesic (hG : G.Connected) {k : ℕ}
    {γ : Fin (k + 1) → V} (hγ : IsMaximalGraphGeodesic G γ) {u : V} (hu : G.Adj (γ 0) u) :
    G.dist u (γ (Fin.last k)) ≤ G.dist (γ 0) (γ (Fin.last k)) := by
  by_contra! hlt; have htri := hG.dist_triangle (u := u) (v := γ 0) (w := γ (Fin.last k))
  rw [SimpleGraph.dist_eq_one_iff_adj.mpr (G.adj_symm hu), hγ.1.2] at htri
  let δ : Fin (k + 1 + 1) → V := Fin.cases u γ
  have hδ : IsGraphGeodesic G δ := ⟨fun i ↦ Fin.cases (G.adj_symm hu) (fun j ↦ hγ.1.1 j) i,
    by change G.dist u (γ (Fin.last k)) = k + 1; linarith [hγ.1.2]⟩
  refine absurd (hγ.2 δ hδ ⟨1, by omega, fun i ↦ ?_⟩) (by omega)
  rw [show (⟨1 + i.1, by omega⟩ : Fin (k + 1 + 1)) = i.succ from Fin.ext (by simp; omega)]; rfl
/-- In a connected graph `G` on `[Nontrivial V]`, `s(a, b)` is a lap iff `a` and `b` are the
endpoints of a maximal graph geodesic in `G`. -/
theorem isLap_mk_iff_exists_isMaximalGraphGeodesic [Nontrivial V] (hG : G.Connected) (a b : V) :
    IsLap G s(a, b) ↔ ∃ (k : ℕ) (γ : Fin (k + 1) → V),
      IsMaximalGraphGeodesic G γ ∧ γ 0 = a ∧ γ (Fin.last k) = b := by
  refine ⟨fun hlap ↦ ?_, fun ⟨k, γ, hmax, h0, hk⟩ ↦ ?_⟩
  · rcases isLap_mk_iff.mp hlap with ⟨_, ha, hb⟩
    let p := hG.geodesicWalk a b; have hp : p.length = G.dist a b := hG.geodesicWalk_length a b
    refine ⟨p.length, fun i ↦ p.getVert i.1,
      ⟨isGraphGeodesic_getVert p hp, fun k' γ' hγ' ⟨s, hs, hsub⟩ ↦ ?_⟩,
      p.getVert_zero, p.getVert_length⟩
    have ha_sub : a = γ' ⟨s, by omega⟩ := by simpa [SimpleGraph.Walk.getVert_zero] using hsub 0
    have hb_sub : b = γ' ⟨s + p.length, by omega⟩ := p.getVert_length.symm.trans
      ((hsub (Fin.last p.length)).trans (congrArg γ' (Fin.ext (by simp))))
    have hs0 : s = 0 := by
      by_contra hs0; let j₀ : Fin k' := ⟨s - 1, by omega⟩
      have hj : j₀.succ = ⟨s, by omega⟩ := Fin.ext (by simp [j₀]; omega)
      have hadj : G.Adj a (γ' j₀.castSucc) := G.adj_symm (ha_sub.symm ▸ hj ▸ hγ'.1 j₀)
      have hd := dist_eq_sub_of_isGraphGeodesic hγ'
        (show j₀.castSucc ≤ ⟨s + p.length, by omega⟩ by change s - 1 ≤ s + p.length; omega)
      change G.dist (γ' j₀.castSucc) (γ' ⟨s + p.length, _⟩) = s + p.length - (s - 1) at hd
      rw [← hb_sub] at hd; have := (ha _ hadj).trans_eq hp.symm; omega
    by_contra! hlt; let j₁ : Fin k' := ⟨s + p.length, by omega⟩
    have hadj : G.Adj b (γ' j₁.succ) := hb_sub.symm ▸ hγ'.1 j₁
    have hd := dist_eq_sub_of_isGraphGeodesic hγ'
      (show (⟨s, by omega⟩ : Fin (k' + 1)) ≤ j₁.succ by change s ≤ s + p.length + 1; omega)
    change G.dist (γ' ⟨s, _⟩) (γ' j₁.succ) = s + p.length + 1 - s at hd
    rw [← ha_sub] at hd; have := (hb _ hadj).trans_eq hp.symm; omega
  · subst h0; subst hk; rw [isLap_mk_iff]
    refine ⟨fun hab ↦ ?_, fun u hu ↦ adj_dist_le_of_isMaximalGraphGeodesic hG hmax hu,
      fun b' hb' ↦ ?_⟩
    · have hk0 : k = 0 := by have h := hmax.1.2; rw [hab, SimpleGraph.dist_self] at h; exact h.symm
      subst hk0; obtain ⟨u, hu⟩ := hG.preconnected.exists_adj_of_nontrivial (γ 0)
      have hle := adj_dist_le_of_isMaximalGraphGeodesic hG hmax hu
      rw [Fin.last_zero, SimpleGraph.dist_eq_one_iff_adj.mpr (G.adj_symm hu),
        SimpleGraph.dist_self] at hle; omega
    · rw [@SimpleGraph.dist_comm _ G (γ 0) b']
      simpa [@SimpleGraph.dist_comm _ G (γ (Fin.last k)) (γ 0)] using
        adj_dist_le_of_isMaximalGraphGeodesic hG (isMaximalGraphGeodesic_rev hmax)
          (by simpa using hb')
/-- Every graph geodesic in a finite simple graph extends to a maximal graph geodesic. -/
theorem exists_isMaximalGraphGeodesic_containing [Finite V] {k : ℕ} {γ : Fin (k + 1) → V}
    (hγ : IsGraphGeodesic G γ) : ∃ (k' : ℕ) (γ' : Fin (k' + 1) → V),
      IsMaximalGraphGeodesic G γ' ∧ IsContiguousSubgeodesic γ γ' := by
  suffices ∀ n m (δ : Fin (m + 1) → V), IsGraphGeodesic G δ → Nat.card V - m = n →
      ∃ (k' : ℕ) (γ' : Fin (k' + 1) → V),
        IsMaximalGraphGeodesic G γ' ∧ IsContiguousSubgeodesic δ γ' from
    this (Nat.card V - k) k γ hγ rfl
  intro n; refine Nat.strong_induction_on n fun n ih m δ hδ hn ↦ ?_
  by_cases hmax : IsMaximalGraphGeodesic G δ
  · exact ⟨m, δ, hmax, 0, by omega, fun i ↦ congrArg δ (Fin.ext (by simp))⟩
  · rw [isMaximalGraphGeodesic_iff_not_exists_gt, not_and, not_not] at hmax
    obtain ⟨m₁, hgt, δ₁, hδ₁, s₁, hs₁, hsub₁⟩ := hmax hδ
    have : m₁ + 1 ≤ Nat.card V := by simpa using Nat.card_le_card_of_injective δ₁ hδ₁.injective
    obtain ⟨k', γ', hγ', s₂, hs₂, hsub₂⟩ := ih (Nat.card V - m₁) (by omega) m₁ δ₁ hδ₁ rfl
    exact ⟨k', γ', hγ', s₂ + s₁, by omega, fun i ↦ (hsub₁ i).trans
      ((hsub₂ ⟨s₁ + i.1, by omega⟩).trans (congrArg γ' (Fin.ext (by simp [Nat.add_assoc]))))⟩
/-- Any `u, v : V` in a finite connected nontrivial graph lie on a common lap-endpoint geodesic. -/
theorem exists_isLap_common_geodesic [Finite V] [Nontrivial V] (hG : G.Connected) (u v : V) :
    ∃ (k : ℕ) (γ : Fin (k + 1) → V), s(γ 0, γ (Fin.last k)) ∈ lapSet G ∧
      IsGraphGeodesic G γ ∧ LiesOnGeodesic γ u ∧ LiesOnGeodesic γ v := by
  let w := hG.geodesicWalk u v
  obtain ⟨k', γ', hmax, s, hs, hsub⟩ := exists_isMaximalGraphGeodesic_containing
    (isGraphGeodesic_getVert w (hG.geodesicWalk_length u v))
  exact ⟨k', γ', (isLap_mk_iff_exists_isMaximalGraphGeodesic hG _ _).mpr ⟨k', γ', hmax, rfl, rfl⟩,
    hmax.1, ⟨⟨s, by omega⟩, by simpa [SimpleGraph.Walk.getVert_zero] using (hsub 0).symm⟩,
    ⟨⟨s + w.length, by omega⟩,
      by simpa [SimpleGraph.Walk.getVert_length] using (hsub (Fin.last w.length)).symm⟩⟩
/-- In a finite connected graph `G` on `[Nontrivial V]`, any `u, v : V` lie on a common lap. -/
theorem exists_isLap_liesOnPair [Finite V] [Nontrivial V] (hG : G.Connected) (u v : V) :
    ∃ p ∈ lapSet G, LiesOnPair G p u ∧ LiesOnPair G p v :=
  let ⟨k, γ, hp, hγ, hu, hv⟩ := exists_isLap_common_geodesic hG u v
  ⟨_, hp, ⟨_, _, rfl, k, γ, hγ, rfl, rfl, hu⟩, ⟨_, _, rfl, k, γ, hγ, rfl, rfl, hv⟩⟩
/-- On `(⊥ : SimpleGraph Unit)`, `lapSet` is empty. -/
@[simp, grind =] theorem lapSet_bot_unit_eq_empty : lapSet (⊥ : SimpleGraph Unit) = ∅ := by
  ext p; refine Sym2.ind (fun a b ↦ ?_) p; simp [Subsingleton.elim a b]
/-- Boundary counterexample at $|V| = 1$: `(⊥ : SimpleGraph Unit)` has no lap containing `()`. -/
theorem not_exists_isLap_liesOnPair_bot_unit : ¬ ∃ p ∈ lapSet (⊥ : SimpleGraph Unit),
    LiesOnPair (⊥ : SimpleGraph Unit) p () ∧ LiesOnPair (⊥ : SimpleGraph Unit) p () := by simp
end Laps

/-! ### 3. Compatible Lap Sets (Claps), Coverings, and Exact Cover Characterization -/

section Claps
variable {V : Type*}
section Realizes
variable {Y : Type*} [PseudoMetricSpace Y]
/-- `ι : V → Y` realizes `C` on `G` if `ι` is $1$-Lipschitz and isometric on all `s(a, b) ∈ C`. -/
def RealizesLapSet (G : SimpleGraph V) (C : Set (Sym2 V)) (ι : V → Y) : Prop :=
  (∀ u w, dist (ι u) (ι w) ≤ G.dist u w) ∧ ∀ ⦃a b⦄, s(a, b) ∈ C → dist (ι a) (ι b) = G.dist a b
theorem realizesLapSet_def (G : SimpleGraph V) (C : Set (Sym2 V)) (ι : V → Y) :
    RealizesLapSet G C ι = ((∀ u w, dist (ι u) (ι w) ≤ G.dist u w) ∧
      ∀ ⦃a b⦄, s(a, b) ∈ C → dist (ι a) (ι b) = G.dist a b) := by rfl
@[simp, grind =] theorem realizesLapSet_iff {G : SimpleGraph V} {C : Set (Sym2 V)} {ι : V → Y} :
    RealizesLapSet G C ι ↔ (∀ u w, dist (ι u) (ι w) ≤ G.dist u w) ∧
      ∀ ⦃a b⦄, s(a, b) ∈ C → dist (ι a) (ι b) = G.dist a b := by rfl
/-- Monotonicity of `RealizesLapSet` in `C`. -/
theorem RealizesLapSet.mono {G : SimpleGraph V} {C C' : Set (Sym2 V)} {ι : V → Y}
    (h : RealizesLapSet G C' ι) (hsub : C ⊆ C') : RealizesLapSet G C ι :=
  ⟨h.1, fun _ _ hp ↦ h.2 (hsub hp)⟩
end Realizes
/-- `C ⊆ lapSet G` is a compatible lap set (clap) if realized into some `T : FinMetricTree`. -/
def IsClap (G : SimpleGraph V) (C : Set (Sym2 V)) : Prop :=
  C ⊆ lapSet G ∧ ∃ (T : FinMetricTree) (ι : V → T.Point), RealizesLapSet G C ι
theorem isClap_def (G : SimpleGraph V) (C : Set (Sym2 V)) :
    IsClap G C = (C ⊆ lapSet G ∧ ∃ (T : FinMetricTree) (ι : V → T.Point),
      RealizesLapSet G C ι) := by rfl
@[simp, grind =] theorem isClap_iff {G : SimpleGraph V} {C : Set (Sym2 V)} :
    IsClap G C ↔ C ⊆ lapSet G ∧ ∃ (T : FinMetricTree) (ι : V → T.Point),
      RealizesLapSet G C ι := by rfl
/-- Subset-hereditariness of compatible lap sets. -/
theorem IsClap.mono {G : SimpleGraph V} {C C' : Set (Sym2 V)} (hC' : IsClap G C')
    (hsub : C ⊆ C') : IsClap G C :=
  let ⟨hlap, T, ι, hreal⟩ := hC'; ⟨hsub.trans hlap, T, ι, hreal.mono hsub⟩
/-- The empty set `∅` is always a compatible lap set. -/
theorem isClap_empty (G : SimpleGraph V) : IsClap G ∅ :=
  ⟨Set.empty_subset _, FinMetricTree.trivial,
    fun _ ↦ Classical.choice FinMetricTree.trivial.instNonemptyPoint,
    fun _ _ ↦ by rw [dist_self]; exact Nat.cast_nonneg _, fun _ _ h ↦ h.elim⟩
/-- Every singleton lap `{p}` (`p ∈ lapSet G`) in a finite connected graph is a clap. -/
theorem isClap_singleton_of_isLap [Finite V] {G : SimpleGraph V} (hG : G.Connected)
    {p : Sym2 V} (hp : p ∈ lapSet G) : IsClap G {p} := by
  refine Sym2.ind (fun a b hp ↦ ⟨Set.singleton_subset_iff.mpr hp, pathMapTree G hG a,
    pathMap G hG a, dist_pathMap_le G hG a, fun u w huw ↦ ?_⟩) p hp
  rcases Sym2.eq_iff.mp (Set.mem_singleton_iff.mp huw) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  exacts [dist_pathMap_self_left G hG u w, dist_pathMap_self_right G hG w u]
/-- Buneman four-point inequality on any two pairs belonging to a compatible lap set `C`. -/
theorem IsClap.dist_add_dist_le_max {G : SimpleGraph V} {C : Set (Sym2 V)} (hC : IsClap G C)
    {a₁ a₂ b₁ b₂ : V} (ha : s(a₁, a₂) ∈ C) (hb : s(b₁, b₂) ∈ C) :
    G.dist a₁ a₂ + G.dist b₁ b₂ ≤
      max (G.dist a₁ b₁ + G.dist a₂ b₂) (G.dist a₁ b₂ + G.dist a₂ b₁) := by
  obtain ⟨_, T, ι, hlip, hreal⟩ := hC
  have h4 := Metric.IsRealTree.four_point_ineq (ι a₁) (ι a₂) (ι b₁) (ι b₂)
  rw [hreal ha, hreal hb] at h4
  exact_mod_cast h4.trans (max_le_max (add_le_add (hlip a₁ b₁) (hlip a₂ b₂))
    (add_le_add (hlip a₁ b₂) (hlip a₂ b₁)))
/-- On `[Finite V]`, any `C ⊆ lapSet G` realized in an $\mathbb{R}$-tree is a clap. -/
theorem isClap_of_isRealTree {T : Type*} [Finite V] [MetricSpace T] [Metric.IsRealTree T]
    {G : SimpleGraph V} {C : Set (Sym2 V)} (hsub : C ⊆ lapSet G) {ι : V → T}
    (hreal : RealizesLapSet G C ι) : IsClap G C := by
  let instPM : PseudoMetricSpace V := PseudoMetricSpace.induced ι inferInstance
  have h4 : @Metric.SatisfiesFourPointCondition V instPM :=
    @Metric.Isometry.satisfiesFourPointCondition V T instPM _
      (Metric.IsRealTree.satisfiesFourPointCondition T) ι (Isometry.of_dist_eq fun _ _ ↦ rfl)
  obtain ⟨nV, nE, Γ, hΓ, v, hv⟩ := @MetricGraph.exists_isMetricTree_vertex_isometry V instPM _ h4
  let _ : Fact Γ.IsPreconnected := ⟨hΓ.isPreconnected⟩
  let _ : Fact Γ.HasPosInfEdgeLen := ⟨hΓ.hasPosInfEdgeLen⟩
  let T₀ : FinMetricTree := ⟨nV, nE, Γ, hΓ⟩
  exact ⟨hsub, T₀, fun x ↦ .vertex (v x), fun u w ↦ (hv.dist_eq u w).trans_le (hreal.1 u w),
    fun a b hab ↦ (hv.dist_eq a b).trans (hreal.2 hab)⟩
/-- A compatible lap set `C` is maximal if no strictly larger clap contains `C`. -/
def IsMaximalClap (G : SimpleGraph V) (C : Set (Sym2 V)) : Prop :=
  IsClap G C ∧ ∀ C', IsClap G C' → C ⊆ C' → C' = C
theorem isMaximalClap_def (G : SimpleGraph V) (C : Set (Sym2 V)) :
    IsMaximalClap G C = (IsClap G C ∧ ∀ C', IsClap G C' → C ⊆ C' → C' = C) := by rfl
@[simp, grind =] theorem isMaximalClap_iff {G : SimpleGraph V} {C : Set (Sym2 V)} :
    IsMaximalClap G C ↔ IsClap G C ∧ ∀ C', IsClap G C' → C ⊆ C' → C' = C := by rfl
/-- Strict-inclusion characterization of `IsMaximalClap`. -/
theorem isMaximalClap_iff_not_ssubset {G : SimpleGraph V} {C : Set (Sym2 V)} :
    IsMaximalClap G C ↔ IsClap G C ∧ ¬ ∃ C', IsClap G C' ∧ C ⊂ C' := by
  rw [isMaximalClap_iff]; refine and_congr_right' ⟨fun h ⟨C', hC', hss⟩ ↦
    hss.ne (h C' hC' hss.subset).symm,
    fun h C' hC' hsub ↦ by_contra fun hne ↦ h ⟨C', hC', hsub.ssubset_of_ne (Ne.symm hne)⟩⟩
/-- On `[Finite V]`, every compatible lap set `C` is contained in a maximal clap `M`. -/
theorem exists_isMaximalClap_superset [Finite V] {G : SimpleGraph V} {C : Set (Sym2 V)}
    (hC : IsClap G C) : ∃ M, IsMaximalClap G M ∧ C ⊆ M := by
  classical
  cases nonempty_fintype V
  obtain ⟨M, hMS, hmax⟩ := Finset.exists_max_image
    (Finset.univ.filter fun D : Finset (Sym2 V) ↦ IsClap G (D : Set (Sym2 V)) ∧ C ⊆ D) Finset.card
    ⟨C.toFinset, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa using hC, by simp⟩⟩
  rcases (Finset.mem_filter.mp hMS).2 with ⟨hMclap, hCM⟩
  refine ⟨(M : Set (Sym2 V)), ⟨hMclap, fun C' hC' hMC' ↦ ?_⟩, hCM⟩
  have hle := hmax C'.toFinset (Finset.mem_filter.mpr
    ⟨Finset.mem_univ _, by simpa using hC', hCM.trans (by simpa using hMC')⟩)
  simpa using (congrArg (fun D : Finset (Sym2 V) ↦ (D : Set (Sym2 V)))
    (Finset.eq_of_subset_of_card_le (fun p hp ↦ Set.mem_toFinset.mpr (hMC' hp)) hle)).symm
/-- Product `TreeEmbedding G hG r` induced by maps `ι_i` realizing a cover `C` of `lapSet G`. -/
@[expose] noncomputable def treeEmbeddingOfClapCover [Finite V] {G : SimpleGraph V}
    (hG : G.Connected) {r : ℕ} (C : Fin r → Set (Sym2 V)) (hcov : lapSet G ⊆ ⋃ i, C i)
    (T : Fin r → FinMetricTree) (ι : ∀ i, V → (T i).Point)
    (hreal : ∀ i, RealizesLapSet G (C i) (ι i)) : TreeEmbedding G hG r :=
  TreeEmbedding.ofCoordMaps G hG r T ι (fun i u v ↦ (realizesLapSet_iff.mp (hreal i)).1 u v)
    fun u v huv ↦ by
      have : Nontrivial V := ⟨⟨u, v, huv⟩⟩
      obtain ⟨k, γ, hp, hγ, ⟨ia, hia⟩, ⟨ib, hib⟩⟩ := exists_isLap_common_geodesic hG u v
      obtain ⟨i, hi⟩ := Set.mem_iUnion.mp (hcov hp); have hri := realizesLapSet_iff.mp (hreal i)
      have hiso := (geodesic_isometry_iff_dist_endpoints_eq hγ hri.1).mpr (hri.2 hi) ia ib
      rw [hia, hib] at hiso; exact ⟨i, hiso.ge⟩
theorem treeEmbeddingOfClapCover_def [Finite V] {G : SimpleGraph V} (hG : G.Connected) {r : ℕ}
    (C : Fin r → Set (Sym2 V)) (hcov : lapSet G ⊆ ⋃ i, C i) (T : Fin r → FinMetricTree)
    (ι : ∀ i, V → (T i).Point) (hreal : ∀ i, RealizesLapSet G (C i) (ι i)) :
    (treeEmbeddingOfClapCover hG C hcov T ι hreal).tree = T ∧
      ⇑(treeEmbeddingOfClapCover hG C hcov T ι hreal) = fun u i ↦ ι i u := ⟨rfl, rfl⟩
@[simp, grind =] theorem treeEmbeddingOfClapCover_apply [Finite V] {G : SimpleGraph V}
    (hG : G.Connected) {r : ℕ} (C : Fin r → Set (Sym2 V)) (hcov : lapSet G ⊆ ⋃ i, C i)
    (T : Fin r → FinMetricTree) (ι : ∀ i, V → (T i).Point)
    (hreal : ∀ i, RealizesLapSet G (C i) (ι i)) (u : V) (i : Fin r) :
    treeEmbeddingOfClapCover hG C hcov T ι hreal u i = ι i u := by rfl
/-- For maximal claps `C₁, …, C_r` covering `lapSet G`, the cover is minimal iff
`treeEmbeddingOfClapCover hG C hcov T ι hreal` is `IsMinimal`. -/
theorem isMinimal_treeEmbeddingOfClapCover_iff [Finite V] {G : SimpleGraph V} (hG : G.Connected)
    {r : ℕ} (C : Fin r → Set (Sym2 V)) (hmax : ∀ i, IsMaximalClap G (C i))
    (hcov : lapSet G ⊆ ⋃ i, C i) (T : Fin r → FinMetricTree) (ι : ∀ i, V → (T i).Point)
    (hreal : ∀ i, RealizesLapSet G (C i) (ι i)) :
    (∀ i, ¬ (lapSet G ⊆ ⋃ (j : {j : Fin r // j ≠ i}), C j.1)) ↔
      (treeEmbeddingOfClapCover hG C hcov T ι hreal).IsMinimal := by
  rw [TreeEmbedding.isMinimal_iff_exists_lt]
  refine forall_congr' fun i ↦ ⟨fun hnotcov ↦ ?_, fun ⟨u, v, huv, hlt⟩ hsubcov ↦ ?_⟩
  · obtain ⟨p, hp, hnotmem⟩ := Set.not_subset.mp hnotcov
    refine Sym2.ind (fun a b hp hnotmem ↦ ⟨a, b, (isLap_mk_iff.mp hp).1, fun j hjne ↦ ?_⟩)
      p hp hnotmem
    refine lt_of_le_of_ne ((hreal j).1 a b) fun heq ↦ hnotmem (Set.mem_iUnion.mpr ⟨⟨j, hjne⟩, ?_⟩)
    have hclap' : IsClap G (insert s(a, b) (C j)) :=
      ⟨Set.insert_subset hp (hmax j).1.1, T j, ι j, (hreal j).1, fun u w huw ↦ by
        rcases Set.mem_insert_iff.mp huw with heq_p | hmem
        · rcases Sym2.eq_iff.mp heq_p with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          exacts [heq, by rw [dist_comm, @SimpleGraph.dist_comm _ G]; exact heq]
        · exact (hreal j).2 hmem⟩
    exact ((hmax j).2 _ hclap' (Set.subset_insert _ _)) ▸ Set.mem_insert _ _
  · have : Nontrivial V := ⟨⟨u, v, huv⟩⟩
    obtain ⟨k, γ, hp, hγ, ⟨ia, hia⟩, ⟨ib, hib⟩⟩ := exists_isLap_common_geodesic hG u v
    obtain ⟨⟨j, hjne⟩, hjmem⟩ := Set.mem_iUnion.mp (hsubcov hp)
    have hiso := (geodesic_isometry_iff_dist_endpoints_eq hγ (hreal j).1).mpr
      ((hreal j).2 hjmem) ia ib
    rw [hia, hib] at hiso; exact (hlt j hjne).ne hiso
/-- Family $\mathcal{B}$ of all minimal finite covers of `lapSet G` by maximal claps. -/
def minimalMaximalClapCovers (G : SimpleGraph V) : Set (Finset (Set (Sym2 V))) :=
  {B | (∀ C ∈ B, IsMaximalClap G C) ∧ (⋃ C ∈ B, C) = lapSet G ∧ ∀ B' ⊂ B, (⋃ C ∈ B', C) ≠ lapSet G}
theorem minimalMaximalClapCovers_def (G : SimpleGraph V) : minimalMaximalClapCovers G =
    {B | (∀ C ∈ B, IsMaximalClap G C) ∧ (⋃ C ∈ B, C) = lapSet G ∧
      ∀ B' ⊂ B, (⋃ C ∈ B', C) ≠ lapSet G} := by rfl
@[simp, grind =] theorem mem_minimalMaximalClapCovers_iff {G : SimpleGraph V}
    {B : Finset (Set (Sym2 V))} : B ∈ minimalMaximalClapCovers G ↔
      (∀ C ∈ B, IsMaximalClap G C) ∧ (⋃ C ∈ B, C) = lapSet G ∧
        ∀ B' ⊂ B, (⋃ C ∈ B', C) ≠ lapSet G := by rfl
private lemma exists_minimalMaximalClapCovers_subset {G : SimpleGraph V}
    {B₀ : Finset (Set (Sym2 V))} (hmax : ∀ C ∈ B₀, IsMaximalClap G C)
    (hcov : lapSet G ⊆ ⋃ C ∈ B₀, C) : ∃ B ∈ minimalMaximalClapCovers G, B ⊆ B₀ := by
  classical
  obtain ⟨B, hBS, hmin⟩ := Finset.exists_min_image
    (B₀.powerset.filter fun B ↦ lapSet G ⊆ ⋃ C ∈ B, C) Finset.card
    ⟨B₀, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr Finset.Subset.rfl, hcov⟩⟩
  rcases Finset.mem_filter.mp hBS with ⟨hpow, hBcov⟩; have hBsub := Finset.mem_powerset.mp hpow
  refine ⟨B, ⟨fun C hC ↦ hmax C (hBsub hC),
    Set.Subset.antisymm (Set.iUnion₂_subset fun C hC ↦ (hmax C (hBsub hC)).1.1) hBcov,
    fun B' hss heq' ↦ absurd (Finset.card_lt_card hss) (not_lt.mpr (hmin B'
      (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (hss.subset.trans hBsub),
        heq'.symm.subset⟩)))⟩, hBsub⟩
/-- On any finite connected graph `G`, `minimalMaximalClapCovers G` is nonempty. -/
theorem minimalMaximalClapCovers_nonempty [Finite V] {G : SimpleGraph V} (hG : G.Connected) :
    (minimalMaximalClapCovers G).Nonempty := by
  classical
  cases nonempty_fintype V
  have hcov : lapSet G ⊆ ⋃ C ∈ Finset.univ.filter (IsMaximalClap G), C := fun p hp ↦
    let ⟨M, hM, hpM⟩ := exists_isMaximalClap_superset (isClap_singleton_of_isLap hG hp)
    Set.mem_iUnion₂.mpr ⟨M, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hM⟩, hpM rfl⟩
  let ⟨B, hB, _⟩ := exists_minimalMaximalClapCovers_subset
    (fun _ hC ↦ (Finset.mem_filter.mp hC).2) hcov; exact ⟨B, hB⟩
/-- Every `B ∈ minimalMaximalClapCovers G` induces a minimal `TreeEmbedding G hG B.card`. -/
theorem exists_isMinimal_treeEmbedding_of_mem_minimalMaximalClapCovers [Finite V]
    {G : SimpleGraph V} (hG : G.Connected) {B : Finset (Set (Sym2 V))}
    (hB : B ∈ minimalMaximalClapCovers G) : ∃ ι : TreeEmbedding G hG B.card, ι.IsMinimal := by
  classical
  rcases hB with ⟨hmax, hcov_eq, hmin⟩; let e : Fin B.card ≃ B := B.equivFin.symm
  have hcov : lapSet G ⊆ ⋃ i : Fin B.card, (e i).1 := fun p hp ↦ by
    rw [← hcov_eq] at hp; obtain ⟨C, hCB, hpC⟩ := Set.mem_iUnion₂.mp hp
    exact Set.mem_iUnion.mpr ⟨e.symm ⟨C, hCB⟩, by simpa using hpC⟩
  choose T ι hreal using fun i : Fin B.card ↦ (hmax (e i).1 (e i).2).1.2
  refine ⟨treeEmbeddingOfClapCover hG (fun i ↦ (e i).1) hcov T ι hreal,
    (isMinimal_treeEmbeddingOfClapCover_iff hG _ (fun i ↦ hmax (e i).1 (e i).2) hcov T ι hreal).mp
      fun i hsub ↦ hmin (B.erase (e i).1) (Finset.erase_ssubset (e i).2) (Set.Subset.antisymm
        (Set.iUnion₂_subset fun C hC ↦ (hmax C (Finset.mem_of_mem_erase hC)).1.1) fun p hp ↦ ?_)⟩
  obtain ⟨⟨j, hjne⟩, hjp⟩ := Set.mem_iUnion.mp (hsub hp)
  exact Set.mem_iUnion₂.mpr ⟨(e j).1,
    Finset.mem_erase.mpr ⟨fun h ↦ hjne (e.injective (Subtype.ext h)), (e j).2⟩, hjp⟩
/-- Every `ι : TreeEmbedding G hG r` induces `B ∈ minimalMaximalClapCovers G` with `B.card ≤ r`. -/
theorem exists_mem_minimalMaximalClapCovers_card_le [Finite V] {G : SimpleGraph V}
    {hG : G.Connected} {r : ℕ} (ι : TreeEmbedding G hG r) :
    ∃ B ∈ minimalMaximalClapCovers G, B.card ≤ r := by
  classical
  let L (i : Fin r) := {p ∈ lapSet G | ∀ a b, p = s(a, b) → dist (ι a i) (ι b i) = G.dist a b}
  have hL (i : Fin r) : IsClap G (L i) :=
    ⟨fun _ hp ↦ hp.1, ι.tree i, fun v ↦ ι v i, ⟨ι.dist_coord_le i, fun a b hab ↦ hab.2 a b rfl⟩⟩
  choose M hM_max hLM using fun i : Fin r ↦ exists_isMaximalClap_superset (hL i)
  have hcov : lapSet G ⊆ ⋃ C ∈ Finset.univ.image M, C := fun p ↦ Sym2.ind (fun a b hp ↦ by
    obtain ⟨i, hi⟩ := ι.exists_coord_dist_eq (Or.inl (isLap_mk_iff.mp hp).1)
    exact Set.mem_iUnion₂.mpr ⟨M i, Finset.mem_image_of_mem M (Finset.mem_univ i),
      hLM i ⟨hp, fun u w huw ↦ by
        rcases Sym2.eq_iff.mp huw with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        exacts [hi, by rw [dist_comm, @SimpleGraph.dist_comm _ G]; exact hi]⟩⟩) p
  obtain ⟨B, hB, hBsub⟩ := exists_minimalMaximalClapCovers_subset
    (fun C hC ↦ by obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hC; exact hM_max i) hcov
  exact ⟨B, hB, (Finset.card_le_card hBsub).trans (Finset.card_image_le.trans (by simp))⟩
/-- `phylogeneticRank G hG` equals the minimum cover size in `minimalMaximalClapCovers G`. -/
theorem phylogeneticRank_eq_sInf_minimalMaximalClapCovers [Finite V] (G : SimpleGraph V)
    (hG : G.Connected) : phylogeneticRank G hG =
      sInf ((Finset.card : Finset (Set (Sym2 V)) → ℕ) '' minimalMaximalClapCovers G) := by
  refine le_antisymm (le_csInf ((minimalMaximalClapCovers_nonempty hG).image Finset.card) ?_) ?_
  · rintro _ ⟨B, hB, rfl⟩
    obtain ⟨ι, -⟩ := exists_isMinimal_treeEmbedding_of_mem_minimalMaximalClapCovers hG hB
    exact phylogeneticRank_le_of_nonempty ⟨ι⟩
  · obtain ⟨ι⟩ := exists_treeEmbedding_rank G hG
    obtain ⟨B, hB, hle⟩ := exists_mem_minimalMaximalClapCovers_card_le ι
    exact (Nat.sInf_le (Set.mem_image_of_mem Finset.card hB)).trans hle
/-- Every finite connected graph admits `B ∈ minimalMaximalClapCovers G` of size
`phylogeneticRank G hG`. -/
theorem exists_mem_minimalMaximalClapCovers_card_eq_phylogeneticRank [Finite V] (G : SimpleGraph V)
    (hG : G.Connected) : ∃ B ∈ minimalMaximalClapCovers G, B.card = phylogeneticRank G hG :=
  let ⟨B, hB, hc⟩ := Nat.sInf_mem ((minimalMaximalClapCovers_nonempty hG).image Finset.card)
  ⟨B, hB, hc.trans (phylogeneticRank_eq_sInf_minimalMaximalClapCovers G hG).symm⟩
end Claps

/-- Equivalence on `[Finite V]` between `IsClap` and realization in a nonempty $\mathbb{R}$-tree. -/
theorem isClap_iff_exists_isRealTree.{u} {V : Type u} [Finite V] (G : SimpleGraph V)
    (C : Set (Sym2 V)) : IsClap G C ↔ C ⊆ lapSet G ∧ ∃ (T : Type u) (_ : MetricSpace T)
      (_ : Nonempty T) (_ : Metric.IsRealTree T) (ι : V → T), RealizesLapSet G C ι :=
  ⟨fun ⟨hsub, T₀, ι₀, hreal⟩ ↦ ⟨hsub, ULift.{u} T₀.Point, inferInstance,
    ⟨ULift.up (Classical.choice T₀.instNonemptyPoint)⟩, inferInstance, fun x ↦ ULift.up (ι₀ x),
    hreal.1, hreal.2⟩, fun ⟨hsub, T, instM, _, instRT, ι, hreal⟩ ↦
      @isClap_of_isRealTree V T _ instM instRT G C hsub ι hreal⟩

/-! ### 4. Concrete Lap and Clap Examples: 3-Prism and House-with-Garden Graphs -/

section ConcreteExamples
/-- Boolean adjacency predicate of `houseWithGardenGraph` on `Fin 6` (path `0-1-2-3-4-5` plus
`{2, 4}` and `{1, 5}`). -/
def houseWithGardenAdjBool (u v : Fin 6) : Bool :=
  decide ((min u.1 v.1, max u.1 v.1) ∈
    ([(0, 1), (1, 2), (2, 3), (3, 4), (4, 5), (2, 4), (1, 5)] : List (ℕ × ℕ)))
theorem houseWithGardenAdjBool_def (u v : Fin 6) : houseWithGardenAdjBool u v =
    decide ((min u.1 v.1, max u.1 v.1) ∈
      ([(0, 1), (1, 2), (2, 3), (3, 4), (4, 5), (2, 4), (1, 5)] : List (ℕ × ℕ))) := by rfl
/-- The $6$-vertex house-with-garden graph on `Fin 6`. -/
def houseWithGardenGraph : SimpleGraph (Fin 6) where
  Adj u v := houseWithGardenAdjBool u v = true
  symm := ⟨fun u v h ↦ by revert u v h; decide⟩
  loopless := ⟨fun u h ↦ by revert u h; decide⟩
theorem houseWithGardenGraph_def :
    houseWithGardenGraph.Adj = fun u v ↦ houseWithGardenAdjBool u v = true := by rfl
@[simp, grind =] theorem houseWithGardenGraph_adj_iff (u v : Fin 6) :
    houseWithGardenGraph.Adj u v ↔ houseWithGardenAdjBool u v = true := by rfl
/-- Decidability of adjacency in `houseWithGardenGraph`. -/
instance instDecidableRelHouseWithGardenGraphAdj : DecidableRel houseWithGardenGraph.Adj :=
  fun u v ↦ by rw [houseWithGardenGraph_adj_iff]; infer_instance
private def houseWithGardenDistVal (u v : Fin 6) : ℕ :=
  if u = v then 0 else if houseWithGardenAdjBool u v then 1
  else if (u = 0 ∧ (v = 3 ∨ v = 4)) ∨ (v = 0 ∧ (u = 3 ∨ u = 4)) then 3 else 2
private lemma houseWithGardenGraph_exists_walk_eq (u v : Fin 6) :
    ∃ p : houseWithGardenGraph.Walk u v, p.length = houseWithGardenDistVal u v := by
  have hnext : ∀ a b : Fin 6, a ≠ b → ∃ w, houseWithGardenGraph.Adj a w ∧
      houseWithGardenDistVal w b + 1 = houseWithGardenDistVal a b := by
    simp only [houseWithGardenGraph_adj_iff, houseWithGardenDistVal]; decide
  suffices ∀ n (a b : Fin 6), houseWithGardenDistVal a b = n →
      ∃ p : houseWithGardenGraph.Walk a b, p.length = n from this _ u v rfl
  intro n; induction n with
  | zero =>
    intro a b h0; obtain rfl : a = b := by revert a b h0; decide
    exact ⟨.nil, rfl⟩
  | succ n ih =>
    intro a b hn; have hab : a ≠ b := by rintro rfl; simp [houseWithGardenDistVal] at hn
    obtain ⟨w, hadj, _⟩ := hnext a b hab; obtain ⟨p, hp⟩ := ih w b (by omega)
    exact ⟨.cons hadj p, by simp [hp]⟩
/-- The house-with-garden graph `houseWithGardenGraph` is connected. -/
theorem houseWithGardenGraph_connected : houseWithGardenGraph.Connected where
  preconnected u v := let ⟨p, _⟩ := houseWithGardenGraph_exists_walk_eq u v; ⟨p⟩
/-- Exact shortest-walk distance formula on `houseWithGardenGraph`. -/
theorem houseWithGardenGraph_dist_eq (u v : Fin 6) :
    houseWithGardenGraph.dist u v =
      if u = v then 0 else if houseWithGardenGraph.Adj u v then 1
      else if (u = 0 ∧ (v = 3 ∨ v = 4)) ∨ (v = 0 ∧ (u = 3 ∨ u = 4)) then 3 else 2 := by
  change houseWithGardenGraph.dist u v = houseWithGardenDistVal u v
  obtain ⟨p, hp⟩ := houseWithGardenGraph_exists_walk_eq u v
  suffices ∀ {a b : Fin 6} (q : houseWithGardenGraph.Walk a b),
      houseWithGardenDistVal a b ≤ q.length from
    le_antisymm ((SimpleGraph.dist_le p).trans_eq hp)
      ((this (houseWithGardenGraph_connected.geodesicWalk u v)).trans_eq
        (houseWithGardenGraph_connected.geodesicWalk_length u v))
  intro a b q; induction q with
  | nil => simp [houseWithGardenDistVal]
  | @cons x y z hxy _ ih =>
    have hstep : ∀ x y z : Fin 6, houseWithGardenAdjBool x y = true →
        houseWithGardenDistVal x z ≤ houseWithGardenDistVal y z + 1 := by decide
    exact (hstep x y z ((houseWithGardenGraph_adj_iff x y).mp hxy)).trans (by simp; omega)
private lemma prismGraph_dist_val (u v : Fin 6) :
    prismGraph.dist u v = if u = v then 0 else if prismAdjBool u v then 1 else 2 := by
  rw [prismGraph_dist_eq]; simp only [prismGraph_adj_iff]
/-- Exact characterization of `IsLap` on `prismGraph`. -/
theorem isLap_prismGraph_iff (a b : Fin 6) : IsLap prismGraph s(a, b) ↔ s(a, b) ∈
    ({s(0, 4), s(1, 3), s(0, 5), s(1, 5), s(2, 3), s(2, 4)} : Finset (Sym2 (Fin 6))) := by
  rw [isLap_mk_iff]; simp only [prismGraph_adj_iff, prismGraph_dist_val, prismAdjBool_def]
  fin_cases a <;> fin_cases b <;> decide
/-- `lapFinset prismGraph` consists of the $6$ antipodal pairs of `prismGraph`. -/
theorem lapFinset_prismGraph_eq :
    lapFinset prismGraph = {s(0, 4), s(1, 3), s(0, 5), s(1, 5), s(2, 3), s(2, 4)} ∧
      (lapFinset prismGraph).card = 6 := by
  have h : lapFinset prismGraph = {s(0, 4), s(1, 3), s(0, 5), s(1, 5), s(2, 3), s(2, 4)} := by
    ext p; refine Sym2.ind (fun a b ↦ ?_) p; rw [mem_lapFinset_iff, isLap_prismGraph_iff]
  exact ⟨h, h ▸ by decide⟩
/-- Exact characterization of `IsLap` on `houseWithGardenGraph`. -/
theorem isLap_houseWithGardenGraph_iff (a b : Fin 6) : IsLap houseWithGardenGraph s(a, b) ↔
    s(a, b) ∈ ({s(0, 3), s(0, 4), s(2, 5), s(3, 5)} : Finset (Sym2 (Fin 6))) := by
  have hd : ∀ x y : Fin 6, houseWithGardenGraph.dist x y = houseWithGardenDistVal x y :=
    houseWithGardenGraph_dist_eq
  rw [isLap_mk_iff]; simp only [houseWithGardenGraph_adj_iff, hd]
  fin_cases a <;> fin_cases b <;> decide
/-- `lapFinset houseWithGardenGraph` consists of its $4$ locally antipodal pairs. -/
theorem lapFinset_houseWithGardenGraph_eq :
    lapFinset houseWithGardenGraph = {s(0, 3), s(0, 4), s(2, 5), s(3, 5)} ∧
      (lapFinset houseWithGardenGraph).card = 4 := by
  have h : lapFinset houseWithGardenGraph = {s(0, 3), s(0, 4), s(2, 5), s(3, 5)} := by
    ext p; refine Sym2.ind (fun a b ↦ ?_) p; rw [mem_lapFinset_iff, isLap_houseWithGardenGraph_iff]
  exact ⟨h, h ▸ by decide⟩
private lemma isClap_and_covers_of_natCoords {G : SimpleGraph (Fin 6)} (hG : G.Connected)
    (dval : Fin 6 → Fin 6 → ℕ) (hd : ∀ u w, G.dist u w = dval u w)
    (laps : Finset (Sym2 (Fin 6))) (hlaps : lapFinset G = laps) {r : ℕ}
    (L : Fin r → ℕ) (hL : ∀ i, 0 < L i) (coord : Fin r → Fin 6 → ℕ) (hle : ∀ i v, coord i v ≤ L i)
    (CF : Fin r → Finset (Sym2 (Fin 6))) (C : Fin r → Set (Sym2 (Fin 6)))
    (hC : ∀ i, C i = (CF i : Set (Sym2 (Fin 6))))
    (hlip : ∀ i u w, max (coord i u) (coord i w) - min (coord i u) (coord i w) ≤ dval u w)
    (heq : ∀ i (a b : Fin 6), s(a, b) ∈ CF i →
      max (coord i a) (coord i b) - min (coord i a) (coord i b) = dval a b)
    (hsub0 : ∀ i, CF i ⊆ laps) (hcov0 : laps ⊆ Finset.univ.biUnion CF) :
    (∀ i, IsClap G (C i)) ∧ lapSet G ⊆ (⋃ i, C i) ∧ Nonempty (TreeEmbedding G hG r) := by
  let T (i : Fin r) := FinMetricTree.segment (L i : ℝ) (Nat.cast_pos.mpr (hL i))
  let ι (i : Fin r) (v : Fin 6) : (T i).Point :=
    (FinMetricTree.segmentIccIsometryEquiv (L i : ℝ) (Nat.cast_pos.mpr (hL i))).symm
      ⟨(coord i v : ℝ), Nat.cast_nonneg _, by exact_mod_cast hle i v⟩
  have hdist (i : Fin r) (u w : Fin 6) : dist (ι i u) (ι i w) =
      ((max (coord i u) (coord i w) - min (coord i u) (coord i w) : ℕ) : ℝ) := by
    wlog h : coord i u ≤ coord i w generalizing u w
    · rw [dist_comm, max_comm, min_comm]; exact this w u (le_of_not_ge h)
    rw [(FinMetricTree.segmentIccIsometryEquiv _ _).symm.isometry.dist_eq, Subtype.dist_eq,
      Real.dist_eq, max_eq_right h, min_eq_left h, Nat.cast_sub h,
      abs_of_nonpos (sub_nonpos.mpr (Nat.cast_le.mpr h)), neg_sub]
  have hreal (i : Fin r) : RealizesLapSet G (C i) (ι i) :=
    ⟨fun u w ↦ by rw [hdist, hd]; exact_mod_cast hlip i u w, fun a b hab ↦ by
      rw [hdist, hd]; rw [hC i, Finset.mem_coe] at hab; exact_mod_cast heq i a b hab⟩
  have hcov : lapSet G ⊆ ⋃ i : Fin r, C i := fun p hp ↦ by
    rw [← coe_lapFinset, hlaps, Finset.mem_coe] at hp
    obtain ⟨i, -, hi⟩ := Finset.mem_biUnion.mp (hcov0 hp)
    exact Set.mem_iUnion.mpr ⟨i, by rw [hC i]; exact hi⟩
  exact ⟨fun i ↦ ⟨by rw [hC i, ← coe_lapFinset, hlaps]; exact Finset.coe_subset.mpr (hsub0 i),
    T i, ι i, hreal i⟩, hcov, ⟨treeEmbeddingOfClapCover hG C hcov T ι hreal⟩⟩
/-- Explicit $3$-clap cover of `prismGraph` into length-$2$ segments. -/
def prismClapCover : Fin 3 → Set (Sym2 (Fin 6))
  | 0 => {s(0, 4), s(0, 5)} | 1 => {s(1, 3), s(1, 5)} | 2 => {s(2, 3), s(2, 4)}
theorem prismClapCover_def : prismClapCover 0 = {s(0, 4), s(0, 5)} ∧
    prismClapCover 1 = {s(1, 3), s(1, 5)} ∧ prismClapCover 2 = {s(2, 3), s(2, 4)} :=
  ⟨rfl, rfl, rfl⟩
/-- `prismClapCover` consists of $3$ claps covering `lapSet prismGraph`. -/
theorem prismClapCover_isClap_and_covers :
    (∀ i, IsClap prismGraph (prismClapCover i)) ∧ lapSet prismGraph ⊆ (⋃ i, prismClapCover i) ∧
      Nonempty (TreeEmbedding prismGraph prismGraph_connected 3) :=
  isClap_and_covers_of_natCoords prismGraph_connected _ prismGraph_dist_val _
    lapFinset_prismGraph_eq.1 (fun _ ↦ 2) (fun _ ↦ by omega)
    ![![0, 1, 1, 1, 2, 2], ![1, 0, 1, 2, 1, 2], ![1, 1, 0, 2, 2, 1]] (by decide)
    ![{s(0, 4), s(0, 5)}, {s(1, 3), s(1, 5)}, {s(2, 3), s(2, 4)}] prismClapCover
    (fun i ↦ by fin_cases i <;> simp [prismClapCover])
    (by simp only [prismAdjBool_def]; decide) (by simp only [prismAdjBool_def]; decide)
    (by decide) (by decide)
/-- Explicit $2$-clap cover of `houseWithGardenGraph` into segments of lengths $3$ and $2$. -/
def houseWithGardenClapCover : Fin 2 → Set (Sym2 (Fin 6))
  | 0 => {s(0, 3), s(0, 4)} | 1 => {s(2, 5), s(3, 5)}
theorem houseWithGardenClapCover_def : houseWithGardenClapCover 0 = {s(0, 3), s(0, 4)} ∧
    houseWithGardenClapCover 1 = {s(2, 5), s(3, 5)} := ⟨rfl, rfl⟩
/-- `houseWithGardenClapCover` consists of $2$ claps covering `lapSet houseWithGardenGraph`. -/
theorem houseWithGardenClapCover_isClap_and_covers :
    (∀ i, IsClap houseWithGardenGraph (houseWithGardenClapCover i)) ∧
      lapSet houseWithGardenGraph ⊆ (⋃ i, houseWithGardenClapCover i) ∧
      Nonempty (TreeEmbedding houseWithGardenGraph houseWithGardenGraph_connected 2) :=
  isClap_and_covers_of_natCoords houseWithGardenGraph_connected houseWithGardenDistVal
    houseWithGardenGraph_dist_eq _ lapFinset_houseWithGardenGraph_eq.1 ![3, 2] (by decide)
    ![![0, 1, 2, 3, 3, 2], ![1, 1, 2, 2, 1, 0]] (by decide)
    ![{s(0, 3), s(0, 4)}, {s(2, 5), s(3, 5)}] houseWithGardenClapCover
    (fun i ↦ by fin_cases i <;> simp [houseWithGardenClapCover])
    (by decide) (by decide) (by decide) (by decide)
/-- Exact phylogenetic rank of `houseWithGardenGraph`: $\mathrm{prank}(G) = 2$. -/
theorem phylogeneticRank_houseWithGardenGraph :
    phylogeneticRank houseWithGardenGraph houseWithGardenGraph_connected = 2 := by
  have hle := phylogeneticRank_le_of_nonempty houseWithGardenClapCover_isClap_and_covers.2.2
  have hge1 : 1 ≤ phylogeneticRank houseWithGardenGraph houseWithGardenGraph_connected :=
    (one_le_phylogeneticRank_iff _ _).mpr inferInstance
  by_contra hne2
  have heq1 : phylogeneticRank houseWithGardenGraph houseWithGardenGraph_connected = 1 := by omega
  obtain ⟨ι⟩ := heq1 ▸ exists_treeEmbedding_rank houseWithGardenGraph houseWithGardenGraph_connected
  have hclap : IsClap houseWithGardenGraph {s(0, 3), s(2, 5)} := ⟨fun p hp ↦ by
    rcases hp with rfl | rfl <;> rw [mem_lapSet_iff, isLap_houseWithGardenGraph_iff] <;> decide,
    ι.tree 0, fun v ↦ ι v 0, ι.dist_coord_le 0, fun a b _ ↦ by
      obtain ⟨i, hi⟩ := ι.exists_coord_dist_eq (u := a) (v := b) (Or.inr (le_refl 1))
      rwa [Subsingleton.elim i 0] at hi⟩
  have h4 := hclap.dist_add_dist_le_max (Set.mem_insert _ _)
    (Set.mem_insert_of_mem _ (Set.mem_singleton _))
  have hd : ∀ x y : Fin 6, houseWithGardenGraph.dist x y = houseWithGardenDistVal x y :=
    houseWithGardenGraph_dist_eq
  rw [hd 0 3, hd 2 5, hd 0 2, hd 3 5, hd 0 5, hd 3 2] at h4; exact absurd h4 (by decide)
end ConcreteExamples
end Papers.arxiv_2609_19372
