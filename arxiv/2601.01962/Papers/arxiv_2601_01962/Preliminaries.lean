module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Finn A. Steinke, Luis M. B. Varona,
   "Efficient spectral bounds on the chromatic number of Hamming, Johnson, and Kneser graph
   powers", arXiv:2601.01962, https://arxiv.org/abs/2601.01962. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.AssociationScheme.Defs
public import PaperLib.Combinatorics.SimpleGraph.DistancePower
public import PaperLib.Combinatorics.SimpleGraph.HammingGraph
public import PaperLib.Combinatorics.SimpleGraph.JohnsonMetric
public import PaperLib.Combinatorics.SimpleGraph.KneserMetric
public import PaperLib.Combinatorics.SimpleGraph.Spectrum
public import PaperLib.Combinatorics.SpectralGraph.SpectralSDP
public import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex

import Mathlib.LinearAlgebra.Matrix.Charpoly.Minpoly

/-!
# Section 2: Preliminaries, Graph Families, Distances, Association Schemes, and Hoffman Bound

Formalizes Section 2 of Finn A. Steinke and Luis M. B. Varona,
*"Efficient spectral bounds on the chromatic number of Hamming, Johnson, and Kneser graph powers"*
(`arXiv:2601.01962v1`), together with Hoffman's classical chromatic lower bound and shared
eigenvalue-annihilation infrastructure on canonical `Mathlib` and `PaperLib` carriers.

## Main declarations

- **Graph powers**: `graphPower_adj_iff_dist`,
  `graphPower_eq_top_of_diam_le`, `chromaticNumber_graphPower_of_diam_le`.
- **Hamming metric, Hamming graphs, and hypercubes**: `hammingDist_eq_card_filter_ne`,
  `hammingDist_le_length`, `hammingGraphH`,
  `hammingGraphH_adj_iff`, `diam_hammingGraphH`, `hypercubeQ`, `hypercubeQ_adj_iff`,
  `hypercubeQIso`.
- **Johnson and Kneser graphs and distances**: `johnsonGraphJ`,
  `johnsonGraphJ_adj_iff`, `kneserGraphK`, `kneserGraphK_adj_iff`, `kneserGraphK_eq_bot_of_lt`,
  `kneserGraphK_two_mul_graphPower_eq`, `isRegularOfDegree_kneserGraphK_two_mul_graphPower`,
  `chromaticNumber_kneserGraphK_two_mul_graphPower`, `kneserGraphK_adj_iff_dist_johnsonGraphJ`,
  `dist_johnsonGraphJ`, `diam_johnsonGraphJ`, `dist_kneserGraphK`, `diam_kneserGraphK`.
- **Association schemes**: `IsNClassAssociationScheme`,
  `isNClassAssociationScheme_iff`, `IsNClassAssociationScheme.isRelAssociationScheme`.
- **Adjacency spectrum extrema and Hoffman bound**: `maxAdjEigenvalue`, `minAdjEigenvalue`,
  `hoffmanRatio`, `hoffman_chromatic_bound`, `range_adjEigenvalues_eq_of_eigenvectors_and_aeval`.

## Source correspondence

- `main.tex:246-250`: `SimpleGraph.graphPower`, `graphPower_adj_iff_dist`.
- `main.tex:252-254`: `graphPower_eq_top_of_diam_le`,
  `chromaticNumber_graphPower_of_diam_le`.
- `main.tex:260-263`: `hammingDist_eq_card_filter_ne`, `hammingDist_le_length`.
- `main.tex:267-270` and `main.tex:277`: `hammingGraphH`,
  `hammingGraphH_adj_iff`, `diam_hammingGraphH`.
- `main.tex:272-275`: `hypercubeQ`, `hypercubeQ_adj_iff`, `hypercubeQIso`.
- `main.tex:283-286`: `johnsonGraphJ`, `johnsonGraphJ_adj_iff`.
- `main.tex:288-291`: `kneserGraphK`, `kneserGraphK_adj_iff`.
- `main.tex:293-297`: `kneserGraphK_eq_bot_of_lt`,
  `kneserGraphK_two_mul_graphPower_eq`, `isRegularOfDegree_kneserGraphK_two_mul_graphPower`,
  `chromaticNumber_kneserGraphK_two_mul_graphPower`, `kneserGraphK_adj_iff_dist_johnsonGraphJ`.
- `main.tex:301-310`: `dist_johnsonGraphJ`, `diam_johnsonGraphJ`.
- `main.tex:314-323`: `dist_kneserGraphK`, `diam_kneserGraphK`.
- `main.tex:329-336`: `IsNClassAssociationScheme`,
  `isNClassAssociationScheme_iff`, `IsNClassAssociationScheme.isRelAssociationScheme`.

## Formalization Notes

None in Section 2.
-/

public section

namespace Papers.arxiv_2601_01962

open SimpleGraph

/-- Scoped classical decidability of adjacency on distance powers `G.graphPower p` for spectral
matrix constructions inside `Papers.arxiv_2601_01962`. -/
noncomputable scoped instance instDecidableRelGraphPowerAdj {V : Type*} (G : SimpleGraph V)
    (p : ℕ) : DecidableRel (G.graphPower p).Adj :=
  Classical.decRel _

/-! ### 1. Graph Powers and Complete-Power Threshold -/

/-- On any connected simple graph `G`, two vertices `u` and `v` are adjacent in the `p`-th graph
power `G.graphPower p` if and only if `1 ≤ G.dist u v ∧ G.dist u v ≤ p`. -/
theorem graphPower_adj_iff_dist {V : Type*} {G : SimpleGraph V} (hG : G.Connected) {p : ℕ}
    {u v : V} :
    (G.graphPower p).Adj u v ↔ 1 ≤ G.dist u v ∧ G.dist u v ≤ p := by
  have hreach : G.Reachable u v := hG u v
  have hed : G.edist u v = (G.dist u v : ℕ∞) :=
    (ENat.natCast_toNat (edist_ne_top_iff_reachable.mpr hreach)).symm
  rw [graphPower_adj, hed, Nat.cast_le]
  refine ⟨fun ⟨hne, hle⟩ ↦ ⟨?_, hle⟩, fun ⟨hpos, hle⟩ ↦ ⟨?_, hle⟩⟩
  · have hpos : 0 < G.dist u v := hreach.pos_dist_of_ne hne
    omega
  · rintro rfl
    simp at hpos

/-- When `G` is a connected finite simple graph and `G.diam ≤ p`, the `p`-th power `G.graphPower p`
is the complete graph `⊤`. -/
theorem graphPower_eq_top_of_diam_le {V : Type*} [Finite V] {G : SimpleGraph V}
    (hG : G.Connected) {p : ℕ} (hp : G.diam ≤ p) :
    G.graphPower p = ⊤ := by
  have : Nonempty V := hG.nonempty
  ext u v
  simp only [graphPower_adj, top_adj, and_iff_left_iff_imp]
  intro _
  have hne_top : G.ediam ≠ ⊤ := G.connected_iff_ediam_ne_top.mp hG
  have heq : G.ediam = (G.diam : ℕ∞) := (ENat.natCast_toNat hne_top).symm
  exact edist_le_ediam.trans (heq ▸ Nat.cast_le.mpr hp)

/-- When `G` is a connected finite simple graph and `G.diam ≤ p`, the chromatic number of
`G.graphPower p` equals `Fintype.card V` (`\label{remark:2.1}` and `main.tex:344`). -/
theorem chromaticNumber_graphPower_of_diam_le {V : Type*} [Fintype V] {G : SimpleGraph V}
    (hG : G.Connected) {p : ℕ} (hp : G.diam ≤ p) :
    (G.graphPower p).chromaticNumber = (Fintype.card V : ℕ∞) := by
  rw [graphPower_eq_top_of_diam_le hG hp, chromaticNumber_top]

/-! ### 2. Hamming Distance, Hamming Graphs, and Hypercubes (`\label{defn:2}`--`\label{defn:4}`) -/

/-- Exact coordinatewise cardinality expression for the Hamming distance on `Fin n → Fin q`:
$d_H(u, v) = |\{i \in \mathrm{Fin}\,n \mid u_i \ne v_i\}|$. -/
theorem hammingDist_eq_card_filter_ne {n q : ℕ} (u v : Fin n → Fin q) :
    hammingDist u v = (Finset.univ.filter fun i : Fin n ↦ u i ≠ v i).card := by
  rfl

/-- The Hamming distance on `Fin n → Fin q` takes values in `{0, …, n}`. -/
theorem hammingDist_le_length {n q : ℕ} (u v : Fin n → Fin q) :
    hammingDist u v ≤ n := by
  simpa using hammingDist_le_card_fintype (x := u) (y := v)

/-- The **Hamming graph** $H(n, q)$ on $q$-ary length-$n$ strings `Fin n → Fin q`, canonically
realized as `SimpleGraph.uniformHammingGraph n q`. -/
abbrev hammingGraphH (n q : ℕ) : SimpleGraph (Fin n → Fin q) :=
  SimpleGraph.uniformHammingGraph n q

/-- Two $q$-ary length-$n$ strings are adjacent in `hammingGraphH n q` if and only if their Hamming
distance is `1`. -/
theorem hammingGraphH_adj_iff {n q : ℕ} (u v : Fin n → Fin q) :
    (hammingGraphH n q).Adj u v ↔ hammingDist u v = 1 :=
  SimpleGraph.uniformHammingGraph_adj_iff_hammingDist_eq_one

/-- For all `1 ≤ n` and `2 ≤ q`, the diameter of `hammingGraphH n q` equals `n` (`main.tex:277`). -/
theorem diam_hammingGraphH {n q : ℕ} (_hn : 1 ≤ n) (hq : 2 ≤ q) :
    (hammingGraphH n q).diam = n := by
  have hediam : (hammingGraphH n q).ediam = (n : ℕ∞) := by
    refine le_antisymm (ediam_le_of_edist_le fun u v ↦ ?_) ?_
    · rw [edist_uniformHammingGraph, Nat.cast_le]
      exact hammingDist_le_length u v
    · let u₀ : Fin n → Fin q := fun _ ↦ ⟨0, by omega⟩
      let v₀ : Fin n → Fin q := fun _ ↦ ⟨1, by omega⟩
      have hne : ∀ i : Fin n, u₀ i ≠ v₀ i := fun _ h ↦ by
        have := congrArg Fin.val h
        simp [u₀, v₀] at this
      have hd : hammingDist u₀ v₀ = n := by
        rw [hammingDist_eq_card_filter_ne, Finset.filter_true_of_mem fun i _ ↦ hne i,
          Finset.card_fin]
      have hed : (hammingGraphH n q).edist u₀ v₀ = (n : ℕ∞) := by
        rw [edist_uniformHammingGraph, hd]
      exact hed ▸ edist_le_ediam
  rw [diam, hediam, ENat.toNat_natCast]

/-- The **hypercube graph** $Q_n \coloneqq H(n, 2)$ on binary length-$n$ strings `Fin n → Fin 2`. -/
abbrev hypercubeQ (n : ℕ) : SimpleGraph (Fin n → Fin 2) :=
  hammingGraphH n 2

/-- Alternative presentation of `hypercubeQ n` directly via unit Hamming distance on
`Fin n → Fin 2`. -/
theorem hypercubeQ_adj_iff {n : ℕ} (u v : Fin n → Fin 2) :
    (hypercubeQ n).Adj u v ↔ hammingDist u v = 1 :=
  hammingGraphH_adj_iff u v

/-- Canonical graph isomorphism between `hypercubeQ n` (`Fin n → Fin 2`) and
`SimpleGraph.hypercubeGraph n` (`Fin n → Bool`). -/
def hypercubeQIso (n : ℕ) : hypercubeQ n ≃g SimpleGraph.hypercubeGraph n :=
  SimpleGraph.uniformHammingGraphTwoIsoHypercubeGraph n

/-! ### 3. Johnson and Kneser Graphs and Distances -/

/-- The **Johnson graph** $J(n, k)$ on $k$-element subsets of `Fin n`,
canonically realized as `SimpleGraph.johnsonGraph (Fin n) k`. -/
abbrev johnsonGraphJ (n k : ℕ) : SimpleGraph {s : Finset (Fin n) // s.card = k} :=
  SimpleGraph.johnsonGraph (Fin n) k

/-- For `1 ≤ k`, two $k$-subsets `A` and `B` of `Fin n` are adjacent in `johnsonGraphJ n k` if and
only if `(A.1 ∩ B.1).card = k - 1`. -/
theorem johnsonGraphJ_adj_iff {n k : ℕ} (hk : 1 ≤ k)
    (A B : {s : Finset (Fin n) // s.card = k}) :
    (johnsonGraphJ n k).Adj A B ↔ (A.1 ∩ B.1).card = k - 1 := by
  rw [SimpleGraph.johnsonGraph_adj]
  omega

/-- The **Kneser graph** $K(n, k)$ on $k$-element subsets of `Fin n`,
canonically realized as `SimpleGraph.kneserGraph (Fin n) k`. -/
abbrev kneserGraphK (n k : ℕ) : SimpleGraph {s : Finset (Fin n) // s.card = k} :=
  SimpleGraph.kneserGraph (Fin n) k

/-- For `1 ≤ k`, two $k$-subsets `A` and `B` of `Fin n` are adjacent in `kneserGraphK n k` if and
only if `A.1 ∩ B.1 = ∅`. -/
theorem kneserGraphK_adj_iff {n k : ℕ} (hk : 1 ≤ k)
    (A B : {s : Finset (Fin n) // s.card = k}) :
    (kneserGraphK n k).Adj A B ↔ A.1 ∩ B.1 = ∅ := by
  rw [SimpleGraph.kneserGraph_adj_iff_disjoint hk, Finset.disjoint_iff_inter_eq_empty]

/-- Whenever `n < 2 * k`, `kneserGraphK n k` is the edgeless graph `⊥`. -/
theorem kneserGraphK_eq_bot_of_lt {n k : ℕ} (h : n < 2 * k) :
    kneserGraphK n k = ⊥ :=
  SimpleGraph.kneserGraph_eq_bot_of_card_lt_two_mul (by simpa using h)

private lemma kneserGraphK_two_mul_adj_iff_compl {k : ℕ} (hk : 1 ≤ k)
    (A B : {s : Finset (Fin (2 * k)) // s.card = k}) :
    (kneserGraphK (2 * k) k).Adj A B ↔ B.1 = A.1ᶜ := by
  rw [SimpleGraph.kneserGraph_adj_iff_disjoint hk]
  refine ⟨fun hdisj ↦ ?_, fun hB ↦ hB ▸ disjoint_compl_right⟩
  have hsub : B.1 ⊆ A.1ᶜ := Finset.subset_compl_iff_disjoint_left.mpr hdisj
  have hcard : A.1ᶜ.card = k := by
    rw [Finset.card_compl, Fintype.card_fin, A.2]
    omega
  exact Finset.eq_of_subset_of_card_le hsub (by rw [hcard, B.2])

/-- At `n = 2 * k` (`1 ≤ k`), every graph power `(kneserGraphK (2 * k) k).graphPower p` (`1 ≤ p`)
equals `kneserGraphK (2 * k) k` itself. -/
theorem kneserGraphK_two_mul_graphPower_eq {k p : ℕ} (hk : 1 ≤ k) (hp : 1 ≤ p) :
    (kneserGraphK (2 * k) k).graphPower p = kneserGraphK (2 * k) k := by
  refine le_antisymm (fun A B hAB ↦ ?_) ?_
  · rw [graphPower_adj] at hAB
    rcases hAB with ⟨hne, hed⟩
    have hreach : (kneserGraphK (2 * k) k).Reachable A B :=
      reachable_of_edist_ne_top (ne_of_lt (hed.trans_lt (ENat.natCast_lt_top p)))
    obtain ⟨w⟩ := hreach
    suffices ∀ {X Y : {s : Finset (Fin (2 * k)) // s.card = k}}
        (_ : (kneserGraphK (2 * k) k).Walk X Y), Y = X ∨ Y.1 = X.1ᶜ by
      rcases this w with rfl | hcompl
      · exact absurd rfl hne
      · exact (kneserGraphK_two_mul_adj_iff_compl hk A B).mpr hcompl
    intro X Y w'
    induction w' with
    | nil => exact Or.inl rfl
    | @cons u v z huv _ ih =>
      have hv : v.1 = u.1ᶜ := (kneserGraphK_two_mul_adj_iff_compl hk u v).mp huv
      rcases ih with rfl | hzv
      · exact Or.inr hv
      · left
        ext x
        rw [hzv, hv, compl_compl]
  · conv_lhs => rw [← graphPower_one (kneserGraphK (2 * k) k)]
    exact graphPower_mono le_rfl hp

/-- At `n = 2 * k` (`1 ≤ k`), `(kneserGraphK (2 * k) k).graphPower p` (`1 ≤ p`) is `1`-regular, i.e.
a perfect matching pairing each $k$-subset with its complement. -/
theorem isRegularOfDegree_kneserGraphK_two_mul_graphPower {k p : ℕ} (hk : 1 ≤ k) (hp : 1 ≤ p) :
    ((kneserGraphK (2 * k) k).graphPower p).IsRegularOfDegree 1 := by
  classical
  intro A
  have hcompl_card : A.1ᶜ.card = k := by
    rw [Finset.card_compl, Fintype.card_fin, A.2]
    omega
  let Ac : {s : Finset (Fin (2 * k)) // s.card = k} := ⟨A.1ᶜ, hcompl_card⟩
  have hset : ((kneserGraphK (2 * k) k).graphPower p).neighborFinset A = {Ac} := by
    ext B
    rw [mem_neighborFinset, kneserGraphK_two_mul_graphPower_eq hk hp,
      kneserGraphK_two_mul_adj_iff_compl hk, Finset.mem_singleton, Subtype.ext_iff]
  rw [← card_neighborFinset_eq_degree, hset, Finset.card_singleton]

/-- At `n = 2 * k` (`1 ≤ k`), `(kneserGraphK (2 * k) k).graphPower p` (`1 ≤ p`) has chromatic number
`2`. -/
theorem chromaticNumber_kneserGraphK_two_mul_graphPower {k p : ℕ} (hk : 1 ≤ k) (hp : 1 ≤ p) :
    ((kneserGraphK (2 * k) k).graphPower p).chromaticNumber = 2 := by
  rw [kneserGraphK_two_mul_graphPower_eq hk hp]
  let emb : Fin k ↪ Fin (2 * k) :=
    ⟨fun i : Fin k ↦ ⟨i.val, by omega⟩, fun i j h ↦ Fin.ext (by simpa using congrArg Fin.val h)⟩
  let A₀_set : Finset (Fin (2 * k)) := Finset.univ.map emb
  have hA₀_card : A₀_set.card = k := by
    simp [A₀_set]
  let A₀ : {s : Finset (Fin (2 * k)) // s.card = k} := ⟨A₀_set, hA₀_card⟩
  have hAc_card : A₀.1ᶜ.card = k := by
    rw [Finset.card_compl, Fintype.card_fin, A₀.2]
    omega
  let B₀ : {s : Finset (Fin (2 * k)) // s.card = k} := ⟨A₀.1ᶜ, hAc_card⟩
  have hadj₀ : (kneserGraphK (2 * k) k).Adj A₀ B₀ :=
    (kneserGraphK_two_mul_adj_iff_compl hk A₀ B₀).mpr rfl
  refine le_antisymm ?_ (two_le_chromaticNumber_of_adj hadj₀)
  have z0 : Fin (2 * k) := ⟨0, by omega⟩
  have hcol : (kneserGraphK (2 * k) k).Colorable 2 := by
    refine ⟨Coloring.mk (fun A ↦ if z0 ∈ A.1 then (0 : Fin 2) else 1) fun {A B} hAB ↦ ?_⟩
    have hB : B.1 = A.1ᶜ := (kneserGraphK_two_mul_adj_iff_compl hk A B).mp hAB
    by_cases hz : z0 ∈ A.1 <;> simp [hB, hz]
  exact hcol.chromaticNumber_le

/-- For `1 ≤ k` and `2 * k ≤ n`, `kneserGraphK n k` is the distance-`k` graph of
`johnsonGraphJ n k` (`main.tex:297`). -/
theorem kneserGraphK_adj_iff_dist_johnsonGraphJ {n k : ℕ} (hk : 1 ≤ k) (_hn : 2 * k ≤ n)
    (A B : {s : Finset (Fin n) // s.card = k}) :
    (kneserGraphK n k).Adj A B ↔ (johnsonGraphJ n k).dist A B = k := by
  rw [kneserGraphK_adj_iff hk, SimpleGraph.dist_johnsonGraph]
  have hinter_le : (A.1 ∩ B.1).card ≤ k :=
    (Finset.card_le_card Finset.inter_subset_left).trans_eq A.2
  rw [← Finset.card_eq_zero]
  omega

/-- **Proposition 2.3**: For `1 ≤ k`, `k ≤ n`, and $k$-subsets `A, B` of
`Fin n` with `(A.1 ∩ B.1).card = x`, the shortest-path distance in `johnsonGraphJ n k` is `k - x`.
-/
theorem dist_johnsonGraphJ {n k x : ℕ} (_hk : 1 ≤ k) (_hn : k ≤ n)
    (A B : {s : Finset (Fin n) // s.card = k}) (hx : (A.1 ∩ B.1).card = x) :
    (johnsonGraphJ n k).dist A B = k - x := by
  rw [SimpleGraph.dist_johnsonGraph, hx]

/-- For `1 ≤ k` and `k ≤ n`, the diameter of `johnsonGraphJ n k` equals `min k (n - k)`
(`main.tex:310`). -/
theorem diam_johnsonGraphJ {n k : ℕ} (_hk : 1 ≤ k) (hn : k ≤ n) :
    (johnsonGraphJ n k).diam = min k (n - k) := by
  simpa using SimpleGraph.diam_johnsonGraph (V := Fin n) (r := k) (by simpa using hn)

/-- **Proposition 2.4**: For `1 ≤ k`, `2 * k < n`, and $k$-subsets `A, B` of
`Fin n` with `(A.1 ∩ B.1).card = x`, the shortest-path distance in `kneserGraphK n k` equals
$\min\{2\lceil(k - x)/(n - 2k)\rceil, 2\lceil x/(n - 2k)\rceil + 1\}$. -/
theorem dist_kneserGraphK {n k x : ℕ} (hk : 1 ≤ k) (hn : 2 * k < n)
    (A B : {s : Finset (Fin n) // s.card = k}) (hx : (A.1 ∩ B.1).card = x) :
    (kneserGraphK n k).dist A B =
      min (2 * ⌈((k - x : ℝ) / (n - 2 * k : ℝ))⌉₊)
        (2 * ⌈((x : ℝ) / (n - 2 * k : ℝ))⌉₊ + 1) := by
  have hd := SimpleGraph.dist_kneserGraph_eq_natCeil (V := Fin n) hk (by simpa using hn) A B
  simpa [hx] using hd

/-- For `1 ≤ k` and `2 * k < n`, the diameter of `kneserGraphK n k` equals
$\lceil(k - 1)/(n - 2k)\rceil + 1$ (`main.tex:323`). -/
theorem diam_kneserGraphK {n k : ℕ} (hk : 1 ≤ k) (hn : 2 * k < n) :
    (kneserGraphK n k).diam = ⌈((k - 1 : ℝ) / (n - 2 * k : ℝ))⌉₊ + 1 := by
  simpa using SimpleGraph.diam_kneserGraph_eq_natCeil (V := Fin n) hk (by simpa using hn)

/-! ### 4. Association Schemes -/

/-- **Definition 7**: An $n$-class association scheme on a finite vertex type `X`
is a family `R : Fin (n + 1) → Set (X × X)` of nonempty relations partitioning `X × X` such that:
(i) `R 0 = {(x, x) | x ∈ X}`;
(ii) for all `1 ≤ i ≤ n`, the transpose relation `{(x, y) | (y, x) ∈ R i}` belongs to the family;
(iii) for all `0 ≤ i, j, k ≤ n`, there exists an intersection number `p` such that every
`(x, y) ∈ R k` has `p` witnesses `z ∈ X` with `(x, z) ∈ R i` and `(z, y) ∈ R j`. -/
def IsNClassAssociationScheme {X : Type*} [Finite X] (n : ℕ)
    (R : Fin (n + 1) → Set (X × X)) : Prop :=
  (∀ i, (R i).Nonempty) ∧
    (∀ x y : X, ∃! i : Fin (n + 1), (x, y) ∈ R i) ∧
    R 0 = {p : X × X | p.1 = p.2} ∧
    (∀ i : Fin (n + 1), 1 ≤ i.val → ∃ i' : Fin (n + 1), {p : X × X | (p.2, p.1) ∈ R i} = R i') ∧
    (∀ i j k : Fin (n + 1), ∃ p : ℕ, ∀ x y : X, (x, y) ∈ R k →
      (Set.toFinite {z : X | (x, z) ∈ R i ∧ (z, y) ∈ R j}).toFinset.card = p)

/-- Unfolding characterization of `IsNClassAssociationScheme`. -/
@[simp, grind =]
theorem isNClassAssociationScheme_iff {X : Type*} [Finite X] {n : ℕ}
    {R : Fin (n + 1) → Set (X × X)} :
    IsNClassAssociationScheme n R ↔
      (∀ i, (R i).Nonempty) ∧
        (∀ x y : X, ∃! i : Fin (n + 1), (x, y) ∈ R i) ∧
        R 0 = {p : X × X | p.1 = p.2} ∧
        (∀ i : Fin (n + 1), 1 ≤ i.val →
          ∃ i' : Fin (n + 1), {p : X × X | (p.2, p.1) ∈ R i} = R i') ∧
        (∀ i j k : Fin (n + 1), ∃ p : ℕ, ∀ x y : X, (x, y) ∈ R k →
          (Set.toFinite {z : X | (x, z) ∈ R i ∧ (z, y) ∈ R j}).toFinset.card = p) :=
  Iff.rfl

/-- Equivalence between `IsNClassAssociationScheme n R` and the canonical indexed predicate
`IsRelAssociationScheme (0 : Fin (n + 1)) R`. -/
theorem IsNClassAssociationScheme.isRelAssociationScheme {X : Type*} [Finite X] {n : ℕ}
    {R : Fin (n + 1) → Set (X × X)} (hR : IsNClassAssociationScheme n R) :
    IsRelAssociationScheme (0 : Fin (n + 1)) R := by
  rcases hR with ⟨hne, hpart, h0, hinv, hint⟩
  refine ⟨hne, hpart, h0, fun i ↦ ?_, hint⟩
  by_cases hi : i = 0
  · subst hi
    refine ⟨0, ?_⟩
    ext ⟨x, y⟩
    simp [h0, eq_comm]
  · have hpos : 1 ≤ i.val := Nat.one_le_iff_ne_zero.mpr (Fin.val_ne_of_ne hi)
    exact hinv i hpos

/-! ### 5. Adjacency Spectrum Extrema, Hoffman Bound, and Polynomial Annihilation -/

section MatrixAevalHelpers

open scoped Matrix

private lemma matrix_pow_mulVec_of_mulVec_eq_smul {V R : Type*} [Fintype V] [DecidableEq V]
    [CommRing R] (M : Matrix V V R) {θ : R} {v : V → R} (hv : M *ᵥ v = θ • v) :
    ∀ (m : ℕ), (M ^ m) *ᵥ v = (θ ^ m) • v
  | 0 => by simp
  | m + 1 => by
    rw [pow_succ', pow_succ', ← Matrix.mulVec_mulVec,
      matrix_pow_mulVec_of_mulVec_eq_smul M hv m, Matrix.mulVec_smul, hv, smul_smul, mul_comm]

/-- Polynomial evaluation identity on an eigenvector: if `M *ᵥ v = θ • v`, then
`(Polynomial.aeval M P) *ᵥ v = (P.eval θ) • v`. -/
theorem aeval_mulVec_of_mulVec_eq_smul {V R : Type*} [Fintype V] [DecidableEq V]
    [CommRing R] (M : Matrix V V R) {θ : R} {v : V → R} (hv : M *ᵥ v = θ • v) (P : Polynomial R) :
    (Polynomial.aeval M P) *ᵥ v = (P.eval θ) • v := by
  induction P using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [map_add, Polynomial.eval_add, Matrix.add_mulVec, hp, hq, add_smul]
  | monomial m a =>
    rw [Polynomial.aeval_monomial, Polynomial.eval_monomial, Algebra.algebraMap_eq_smul_one,
      smul_mul_assoc, one_mul, Matrix.smul_mulVec, matrix_pow_mulVec_of_mulVec_eq_smul M hv m,
      smul_smul]

end MatrixAevalHelpers

section SpectralAndHoffman

open scoped Matrix

variable {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]

/-- Largest real eigenvalue $\lambda_{\max}(A(G))$ of `G.adjMatrix ℝ`, i.e. index `0` of the
nonincreasing eigenvalue tuple `G.adjEigenvalues`. -/
@[expose] noncomputable def maxAdjEigenvalue (G : SimpleGraph V) [DecidableRel G.Adj] : ℝ :=
  G.adjEigenvalues ⟨0, Fintype.card_pos⟩

/-- Smallest real eigenvalue $\lambda_{\min}(A(G))$ of `G.adjMatrix ℝ`, i.e. the last entry of the
nonincreasing eigenvalue tuple `G.adjEigenvalues`. -/
@[expose] noncomputable def minAdjEigenvalue (G : SimpleGraph V) [DecidableRel G.Adj] : ℝ :=
  G.adjEigenvalues ⟨Fintype.card V - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩

/-- Hoffman spectral ratio $1 + \lambda_{\max}(A(G)) / (-\lambda_{\min}(A(G)))$. -/
@[expose] noncomputable def hoffmanRatio (G : SimpleGraph V) [DecidableRel G.Adj] : ℝ :=
  1 + maxAdjEigenvalue G / (-minAdjEigenvalue G)

/-- Definitional unfolding of `maxAdjEigenvalue`. -/
theorem maxAdjEigenvalue_def (G : SimpleGraph V) [DecidableRel G.Adj] :
    maxAdjEigenvalue G = G.adjEigenvalues ⟨0, Fintype.card_pos⟩ :=
  rfl

/-- Definitional unfolding of `minAdjEigenvalue`. -/
theorem minAdjEigenvalue_def (G : SimpleGraph V) [DecidableRel G.Adj] :
    minAdjEigenvalue G =
      G.adjEigenvalues ⟨Fintype.card V - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩ :=
  rfl

/-- `maxAdjEigenvalue G` belongs to `Set.range G.adjEigenvalues`. -/
theorem maxAdjEigenvalue_mem_range (G : SimpleGraph V) [DecidableRel G.Adj] :
    maxAdjEigenvalue G ∈ Set.range G.adjEigenvalues :=
  ⟨⟨0, Fintype.card_pos⟩, rfl⟩

/-- `minAdjEigenvalue G` belongs to `Set.range G.adjEigenvalues`. -/
theorem minAdjEigenvalue_mem_range (G : SimpleGraph V) [DecidableRel G.Adj] :
    minAdjEigenvalue G ∈ Set.range G.adjEigenvalues :=
  ⟨⟨Fintype.card V - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩, rfl⟩

/-- Every real adjacency eigenvalue of `G` is at most `maxAdjEigenvalue G`. -/
theorem adjEigenvalues_le_maxAdjEigenvalue (G : SimpleGraph V) [DecidableRel G.Adj]
    (idx : Fin (Fintype.card V)) :
    G.adjEigenvalues idx ≤ maxAdjEigenvalue G :=
  G.adjEigenvalues_antitone (Fin.zero_le idx)

/-- Every real adjacency eigenvalue of `G` is at least `minAdjEigenvalue G`. -/
theorem minAdjEigenvalue_le_adjEigenvalues (G : SimpleGraph V) [DecidableRel G.Adj]
    (idx : Fin (Fintype.card V)) :
    minAdjEigenvalue G ≤ G.adjEigenvalues idx :=
  G.adjEigenvalues_antitone (Nat.le_sub_one_of_lt idx.isLt)

/-- For any finite simple graph `G ≠ ⊥` with at least one edge, `minAdjEigenvalue G < 0` and
`0 < maxAdjEigenvalue G`. -/
theorem minAdjEigenvalue_lt_zero_and_pos_maxAdjEigenvalue {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : G ≠ ⊥) :
    minAdjEigenvalue G < 0 ∧ 0 < maxAdjEigenvalue G := by
  have hne : G.adjMatrix ℝ ≠ 0 := by
    intro hA
    apply hG
    ext u v
    simp only [bot_adj, iff_false]
    intro huv
    have h0 := congr_fun (congr_fun hA u) v
    simp [adjMatrix_apply, huv] at h0
  have htr : (G.adjMatrix ℝ).trace = 0 := G.trace_adjMatrix ℝ
  dsimp only [minAdjEigenvalue, maxAdjEigenvalue]
  rw [G.adjEigenvalues_def]
  exact ⟨eigenvalues₀_last_lt_zero_of_trace_eq_zero G.isSymm_adjMatrix htr hne,
    eigenvalues₀_zero_pos_of_trace_eq_zero G.isSymm_adjMatrix htr hne⟩

/-- **Hoffman's Chromatic Lower Bound (`[Hof03]`)**: for any nonempty finite simple graph `G ≠ ⊥`,
$1 + \lambda_{\max}(A(G)) / |\lambda_{\min}(A(G))|
= 1 + \lambda_{\max}(A(G)) / (-\lambda_{\min}(A(G))) \le \chi(G)$. -/
theorem hoffman_chromatic_bound {G : SimpleGraph V} [DecidableRel G.Adj] (hG : G ≠ ⊥) :
    1 + maxAdjEigenvalue G / (-minAdjEigenvalue G) ≤ (G.chromaticNumber.toNat : ℝ) ∧
      1 + maxAdjEigenvalue G / |minAdjEigenvalue G| ≤ (G.chromaticNumber.toNat : ℝ) := by
  have hne : G.adjMatrix ℝ ≠ 0 := by
    intro hA
    apply hG
    ext u v
    simp only [bot_adj, iff_false]
    intro huv
    have h0 := congr_fun (congr_fun hA u) v
    simp [adjMatrix_apply, huv] at h0
  have hW : G.adjMatrix ℝ ∈ G.weightedAdjSet := G.adjMatrix_mem_weightedAdjSet
  have h1 : 1 + maxAdjEigenvalue G / (-minAdjEigenvalue G) ≤ Gᶜ.lovaszTheta := by
    dsimp only [maxAdjEigenvalue, minAdjEigenvalue]
    rw [G.adjEigenvalues_def]
    exact one_add_maxEig_div_neg_minEig_le_lovaszTheta_compl hW hne
  have h2 : Gᶜ.lovaszTheta ≤ (G.chromaticNumber.toNat : ℝ) :=
    G.lovaszTheta_compl_le_chromaticNumber
  have hbound : 1 + maxAdjEigenvalue G / (-minAdjEigenvalue G) ≤ (G.chromaticNumber.toNat : ℝ) :=
    h1.trans h2
  have hneg : minAdjEigenvalue G < 0 := (minAdjEigenvalue_lt_zero_and_pos_maxAdjEigenvalue hG).1
  refine ⟨hbound, ?_⟩
  rwa [abs_of_neg hneg]

end SpectralAndHoffman

section SpectrumAnnihilation

open scoped Matrix

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Universal spectrum identification for a finite simple graph `G`: if `S : Finset ι` indexes a
family of real scalars `μ : ι → ℝ` such that
(1) for every `k ∈ S`, `G.adjMatrix ℝ` admits a nonzero real eigenvector with eigenvalue `μ k`, and
(2) `Polynomial.aeval (G.adjMatrix ℝ) (∏ k ∈ S, (X - C (μ k))) = 0`,
then `Set.range G.adjEigenvalues = μ '' (S : Set ι)`. -/
theorem range_adjEigenvalues_eq_of_eigenvectors_and_aeval {ι : Type*} (G : SimpleGraph V)
    [DecidableRel G.Adj] (S : Finset ι) (μ : ι → ℝ)
    (heig : ∀ k ∈ S, ∃ v : V → ℝ, v ≠ 0 ∧ Matrix.mulVec (G.adjMatrix ℝ) v = μ k • v)
    (hann : Polynomial.aeval (G.adjMatrix ℝ)
      (∏ k ∈ S, (Polynomial.X - Polynomial.C (μ k))) = 0) :
    Set.range G.adjEigenvalues = μ '' (S : Set ι) := by
  ext θ
  simp only [Set.mem_range, Set.mem_image, Finset.mem_coe]
  refine ⟨?_, ?_⟩
  · rintro ⟨idx, rfl⟩
    let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card V))
    let j : V := e idx
    have hj_eig : G.isHermitian_adjMatrix_real.eigenvalues j = G.adjEigenvalues idx := by
      rw [G.adjEigenvalues_def, Matrix.IsHermitian.eigenvalues, e.symm_apply_apply]
    let u : V → ℝ := ⇑(G.isHermitian_adjMatrix_real.eigenvectorBasis j)
    have hu_ne : u ≠ 0 := by
      have hne_lp : G.isHermitian_adjMatrix_real.eigenvectorBasis j ≠ 0 :=
        G.isHermitian_adjMatrix_real.eigenvectorBasis.orthonormal.ne_zero j
      intro h0
      apply hne_lp
      ext x
      exact congr_fun h0 x
    have hu_mul : (G.adjMatrix ℝ) *ᵥ u = (G.adjEigenvalues idx) • u := by
      rw [← hj_eig]
      exact G.isHermitian_adjMatrix_real.mulVec_eigenvectorBasis j
    have hev := aeval_mulVec_of_mulVec_eq_smul (G.adjMatrix ℝ) hu_mul
      (∏ k ∈ S, (Polynomial.X - Polynomial.C (μ k)))
    rw [hann, Matrix.zero_mulVec, eq_comm, smul_eq_zero] at hev
    have hzero : (∏ k ∈ S, (Polynomial.X - Polynomial.C (μ k))).eval (G.adjEigenvalues idx) = 0 :=
      hev.resolve_right hu_ne
    rw [Polynomial.eval_prod] at hzero
    obtain ⟨k, hkS, hk0⟩ := Finset.prod_eq_zero_iff.mp hzero
    simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, sub_eq_zero] at hk0
    exact ⟨k, hkS, hk0.symm⟩
  · rintro ⟨k, hkS, rfl⟩
    obtain ⟨v, hv_ne, hv_eig⟩ := heig k hkS
    have hch : Polynomial.aeval (G.adjMatrix ℝ) (G.adjMatrix ℝ).charpoly = 0 :=
      Matrix.aeval_self_charpoly (G.adjMatrix ℝ)
    have hev := aeval_mulVec_of_mulVec_eq_smul (G.adjMatrix ℝ) hv_eig (G.adjMatrix ℝ).charpoly
    rw [hch, Matrix.zero_mulVec, eq_comm, smul_eq_zero] at hev
    have hzero : ((G.adjMatrix ℝ).charpoly).eval (μ k) = 0 := hev.resolve_right hv_ne
    rw [G.charpoly_adjMatrix_real_eq_prod, Polynomial.eval_prod] at hzero
    obtain ⟨idx, -, hidx0⟩ := Finset.prod_eq_zero_iff.mp hzero
    simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, sub_eq_zero] at hidx0
    exact ⟨idx, hidx0.symm⟩

end SpectrumAnnihilation

end Papers.arxiv_2601_01962

end
