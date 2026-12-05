module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ha Thi Thu Hien, Thanh Vu, "Associated
   primes of powers of closed neighborhood ideals and diameters of graphs", arXiv:2604.23428,
   https://arxiv.org/abs/2604.23428. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Domination.Basic
public import PaperLib.Combinatorics.SimpleGraph.MetricBall
public import PaperLib.Combinatorics.VertexSpan.BridgeMetric

import Mathlib.Data.Finset.Max

/-!
# Shared Graph Constructions and Covering-Diameter Infrastructure (`arXiv:2604.23428`)

This module provides the bridge-chained graph construction and metric covering tools for the
formalization of *Associated primes of powers of closed neighborhood ideals and diameters of
graphs* (`arXiv:2604.23428`, Ha Thi Thu Hien and Thanh Vu); the explicit extremal graphs `G_t` and
`H_m` live in `Papers.arxiv_2604_23428.ExtremalGraphs`:

- `chainGraph`: chaining `t` copies of a finite simple graph `G : SimpleGraph (Fin k)` via bridge
  edges connecting `(i, b)` to `(i + 1, a)`, together with connectivity and exact additive
  bridge-distance decomposition.
- `dist_le_sum_add_of_cover` and `diam_le_sum_add_of_cover`: covering-intersection graph
  diameter bounds used to deduce global diameter bounds from bounded-diameter covering sets.

## Main declarations

- `Papers.arxiv_2604_23428.chainGraph`, `Papers.arxiv_2604_23428.chainGraph_connected`,
  `Papers.arxiv_2604_23428.chainGraph_dist_same`,
  `Papers.arxiv_2604_23428.chainGraph_dist_of_lt`,
  `Papers.arxiv_2604_23428.chainGraph_diam_eq`.
- `Papers.arxiv_2604_23428.dist_le_sum_add_of_cover`,
  `Papers.arxiv_2604_23428.diam_le_sum_add_of_cover`,
  `Papers.arxiv_2604_23428.dist_mem_setClosedNeighborSet_le`,
  `Papers.arxiv_2604_23428.dist_mem_setClosedNeighborSet_two_le`.

## Source correspondence

- `asspowersneighborhoodideals.tex` (`arXiv:2604.23428`), Section 2 (Construction of `G_t` at
  L309--321 and covering argument in the proof of `\ref{thm_diam}` at L510--533).

## Formalization notes

None in this definitions module. See `Papers/arxiv_2604_23428/README.md` for formalization notes.
-/

public section

namespace Papers.arxiv_2604_23428

open SimpleGraph

/-! ### 1. Bridge-Chained Graphs and Exact Distance Decomposition -/

section ChainGraph

/-- Chain `t` disjoint copies of `G : SimpleGraph (Fin k)` by adding bridge edges connecting
`(i, b)` in copy `i` to `(i + 1, a)` in copy `i + 1` for each `i + 1 < t`. -/
@[expose] def chainGraph {k : ℕ} (G : SimpleGraph (Fin k)) (a b : Fin k) (t : ℕ) :
    SimpleGraph (Fin t × Fin k) where
  Adj u v :=
    (u.1 = v.1 ∧ G.Adj u.2 v.2) ∨
    (u.1.val + 1 = v.1.val ∧ u.2 = b ∧ v.2 = a) ∨
    (v.1.val + 1 = u.1.val ∧ v.2 = b ∧ u.2 = a)
  symm := ⟨fun _ _ h ↦ by
    rcases h with ⟨h1, h2⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
    · exact Or.inl ⟨h1.symm, h2.symm⟩
    · exact Or.inr (Or.inr ⟨h1, h2, h3⟩)
    · exact Or.inr (Or.inl ⟨h1, h2, h3⟩)⟩
  loopless := ⟨fun x h ↦ by
    rcases h with ⟨_, h⟩ | ⟨h, _⟩ | ⟨h, _⟩
    · exact G.loopless.irrefl x.2 h
    · omega
    · omega⟩

/-- Definitional characterization of adjacency in `chainGraph`. -/
@[simp, grind =]
theorem chainGraph_adj_iff {k : ℕ} (G : SimpleGraph (Fin k)) (a b : Fin k) (t : ℕ)
    (u v : Fin t × Fin k) :
    (chainGraph G a b t).Adj u v ↔
      (u.1 = v.1 ∧ G.Adj u.2 v.2) ∨
      (u.1.val + 1 = v.1.val ∧ u.2 = b ∧ v.2 = a) ∨
      (v.1.val + 1 = u.1.val ∧ v.2 = b ∧ u.2 = a) := Iff.rfl

instance instDecidableRelChainGraphAdj {k : ℕ} (G : SimpleGraph (Fin k))
    [DecidableRel G.Adj] (a b : Fin k) (t : ℕ) : DecidableRel (chainGraph G a b t).Adj :=
  fun u v ↦ decidable_of_iff _ (chainGraph_adj_iff G a b t u v).symm

private def copyHom {k : ℕ} (G : SimpleGraph (Fin k)) (a b : Fin k) (t : ℕ) (i : Fin t) :
    G →g chainGraph G a b t where
  toFun x := (i, x)
  map_rel' h := Or.inl ⟨rfl, h⟩

private lemma chainGraph_reachable_same {k : ℕ} {G : SimpleGraph (Fin k)} (hG : G.Connected)
    (a b : Fin k) (t : ℕ) (i : Fin t) (x y : Fin k) :
    (chainGraph G a b t).Reachable (i, x) (i, y) :=
  (hG x y).map (copyHom G a b t i)

/-- If `G` is connected and `1 ≤ t`, then `chainGraph G a b t` is connected. -/
theorem chainGraph_connected {k : ℕ} {G : SimpleGraph (Fin k)} (hG : G.Connected)
    (a b : Fin k) {t : ℕ} (ht : 1 ≤ t) : (chainGraph G a b t).Connected := by
  have _ : Nonempty (Fin t) := ⟨⟨0, ht⟩⟩
  have _ : Nonempty (Fin t × Fin k) := ⟨(⟨0, ht⟩, a)⟩
  refine Connected.mk ?_
  have hzero : ∀ (n : ℕ) (hn : n < t) (y : Fin k),
      (chainGraph G a b t).Reachable (⟨0, ht⟩, a) (⟨n, hn⟩, y) := by
    intro n
    induction n with
    | zero =>
      intro hn y
      exact chainGraph_reachable_same hG a b t ⟨0, ht⟩ a y
    | succ n ih =>
      intro hn y
      have hn' : n < t := Nat.lt_of_succ_lt hn
      have h1 := ih hn' b
      have hbridge : (chainGraph G a b t).Adj (⟨n, hn'⟩, b) (⟨n + 1, hn⟩, a) :=
        Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)
      have h2 := chainGraph_reachable_same hG a b t ⟨n + 1, hn⟩ a y
      exact (h1.trans hbridge.reachable).trans h2
  intro u v
  exact (hzero u.1.val u.1.isLt u.2).symm.trans (hzero v.1.val v.1.isLt v.2)

private def clampToCopy {k : ℕ} (a b : Fin k) {t : ℕ} (i : Fin t) : Fin t × Fin k → Fin k :=
  fun z ↦ if z.1 < i then a else if i < z.1 then b else z.2

private lemma adj_or_eq_clampToCopy {k : ℕ} {G : SimpleGraph (Fin k)} (a b : Fin k) {t : ℕ}
    (i : Fin t) {u v : Fin t × Fin k} (h : (chainGraph G a b t).Adj u v) :
    clampToCopy a b i u = clampToCopy a b i v ∨
      G.Adj (clampToCopy a b i u) (clampToCopy a b i v) := by
  rcases h with ⟨huv, hadj⟩ | ⟨huv, hu2, hv2⟩ | ⟨huv, hv2, hu2⟩
  · dsimp only [clampToCopy]
    rw [huv]
    split_ifs
    · exact Or.inl rfl
    · exact Or.inl rfl
    · exact Or.inr hadj
  · dsimp only [clampToCopy]
    by_cases hu : u.1 < i
    · have hv : v.1 ≤ i := Fin.le_iff_val_le_val.mpr (by omega)
      rcases lt_or_eq_of_le hv with hlt | heq
      · simp [hu, hlt]
      · simp [hu, heq, hv2]
    · have hiu : i ≤ u.1 := le_of_not_gt hu
      have hiv : i < v.1 := Fin.lt_def.mpr (by omega)
      have hvi : ¬ v.1 < i := lt_asymm hiv
      rcases eq_or_lt_of_le hiu with heq | hlt
      · simp [heq.symm, hiv, hvi, hu2]
      · simp [hu, hlt, hiv, hvi]
  · dsimp only [clampToCopy]
    by_cases hv : v.1 < i
    · have hu : u.1 ≤ i := Fin.le_iff_val_le_val.mpr (by omega)
      rcases lt_or_eq_of_le hu with hlt | heq
      · simp [hv, hlt]
      · simp [hv, heq, hu2]
    · have hiv : i ≤ v.1 := le_of_not_gt hv
      have hiu : i < u.1 := Fin.lt_def.mpr (by omega)
      have hui : ¬ u.1 < i := lt_asymm hiu
      rcases eq_or_lt_of_le hiv with heq | hlt
      · simp [heq.symm, hiu, hui, hv2]
      · simp [hv, hlt, hiu, hui]

private lemma exists_walk_clampToCopy {k : ℕ} {G : SimpleGraph (Fin k)} (a b : Fin k) {t : ℕ}
    (i : Fin t) {u v : Fin t × Fin k} (p : (chainGraph G a b t).Walk u v) :
    ∃ q : G.Walk (clampToCopy a b i u) (clampToCopy a b i v), q.length ≤ p.length := by
  induction p with
  | nil => exact ⟨Walk.nil, le_rfl⟩
  | cons hadj rest ih =>
    obtain ⟨q, hq⟩ := ih
    rcases adj_or_eq_clampToCopy a b i hadj with heq | hadj'
    · exact ⟨q.copy heq.symm rfl, by simp; omega⟩
    · exact ⟨Walk.cons hadj' q, by simp [hq]⟩

/-- Within a single copy `{i} × Fin k`, distances in `chainGraph G a b t` coincide with `G.dist`. -/
theorem chainGraph_dist_same {k : ℕ} {G : SimpleGraph (Fin k)} (hG : G.Connected)
    (a b : Fin k) (t : ℕ) (i : Fin t) (x y : Fin k) :
    (chainGraph G a b t).dist (i, x) (i, y) = G.dist x y := by
  refine le_antisymm ?_ ?_
  · obtain ⟨p, hp⟩ := (hG x y).exists_walk_length_eq_dist
    have hmap : (p.map (copyHom G a b t i)).length = G.dist x y := by simpa using hp
    exact hmap ▸ SimpleGraph.dist_le (p.map (copyHom G a b t i))
  · obtain ⟨p, hp⟩ := (chainGraph_reachable_same hG a b t i x y).exists_walk_length_eq_dist
    obtain ⟨q, hq⟩ := exists_walk_clampToCopy a b i p
    have hx : clampToCopy a b i (i, x) = x := by simp [clampToCopy]
    have hy : clampToCopy a b i (i, y) = y := by simp [clampToCopy]
    have hle : G.dist x y ≤ (q.copy hx hy).length := SimpleGraph.dist_le (q.copy hx hy)
    have hlen : (q.copy hx hy).length ≤ p.length := by simpa using hq
    exact (hle.trans hlen).trans hp.le

private lemma isBridgeCut_chainGraph {k : ℕ} (G : SimpleGraph (Fin k)) (a b : Fin k) {t : ℕ}
    (i i' : Fin t) (hii' : i.val + 1 = i'.val) :
    (chainGraph G a b t).IsBridgeCut {z : Fin t × Fin k | z.1 ≤ i} (i, b) (i', a) := by
  have hilt : i < i' := Fin.lt_def.mpr (by omega)
  refine ⟨Or.inr (Or.inl ⟨hii', rfl, rfl⟩), ?_, ?_, fun u v huv hu hv ↦ ?_⟩
  · change i ≤ i; exact le_rfl
  · change ¬ (i' ≤ i); exact not_le_of_gt hilt
  · simp only [Set.mem_ofPred] at hu hv
    rcases huv with ⟨h1, _⟩ | ⟨h1, h2, h3⟩ | ⟨h1, _⟩
    · exact False.elim (hv (h1 ▸ hu))
    · have hui : u.1 = i := Fin.ext (by omega)
      have hvi : v.1 = i' := Fin.ext (by omega)
      exact ⟨Prod.ext hui h2, Prod.ext hvi h3⟩
    · exact False.elim (hv (le_trans (Fin.le_iff_val_le_val.mpr (by omega)) hu))

/-- Exact distance between vertices in strictly ordered copies `i < j` of `chainGraph G a b t`. -/
theorem chainGraph_dist_of_lt {k : ℕ} {G : SimpleGraph (Fin k)} (hG : G.Connected)
    (a b : Fin k) {t : ℕ} {i j : Fin t} (hij : i < j) (x y : Fin k) :
    (chainGraph G a b t).dist (i, x) (j, y) =
      G.dist x b + 1 + (j.val - i.val - 1) * (G.dist a b + 1) + G.dist a y := by
  have ht : 1 ≤ t := Nat.lt_of_le_of_lt (Nat.zero_le _) i.isLt
  have hconn := chainGraph_connected hG a b ht
  suffices h : ∀ d (i j : Fin t), i < j → j.val - i.val = d → ∀ x y : Fin k,
      (chainGraph G a b t).dist (i, x) (j, y) =
        G.dist x b + 1 + (d - 1) * (G.dist a b + 1) + G.dist a y from
    h (j.val - i.val) i j hij rfl x y
  intro d
  induction d with
  | zero => intro i j hij _; exact False.elim (by have := Fin.lt_def.mp hij; omega)
  | succ d ih =>
    intro i j hij hd x y
    have hij_val : i.val < j.val := Fin.lt_def.mp hij
    have hi'lt : i.val + 1 < t := Nat.lt_of_le_of_lt hij_val j.isLt
    let i' : Fin t := ⟨i.val + 1, hi'lt⟩
    have hi'val : i'.val = i.val + 1 := rfl
    have hcut := isBridgeCut_chainGraph G a b i i' rfl
    have hbridge := hcut.isBridge
    have hadj : (chainGraph G a b t).Adj (i, b) (i', a) := hcut.1
    have hreach_l : (i, x) ∈ (chainGraph G a b t).bridgeReachSet (i, b) (i', a) := by
      rw [hcut.bridgeReachSet_eq hconn]
      change i ≤ i; exact le_rfl
    have hreach_r : (j, y) ∈ (chainGraph G a b t).bridgeReachSet (i', a) (i, b) := by
      rw [hcut.compl.bridgeReachSet_eq hconn]
      change ¬ (j ≤ i); exact not_le_of_gt hij
    have hdecomp := hbridge.dist_eq_add_one_add_of_adj hadj hreach_l hreach_r
    rw [chainGraph_dist_same hG a b t i x b] at hdecomp
    rcases eq_or_lt_of_le (Fin.le_iff_val_le_val.mpr (by omega : i'.val ≤ j.val)) with heq | hlt
    · have hj_eq : i' = j := heq
      rw [hj_eq, chainGraph_dist_same hG a b t j a y] at hdecomp
      have hd0 : d = 0 := by omega
      subst hd0
      simpa using hdecomp
    · have hsub := ih i' j hlt (by omega) a y
      rw [hdecomp, hsub]
      cases d with
      | zero => exact False.elim (by have := Fin.lt_def.mp hlt; omega)
      | succ m =>
        simp only [Nat.add_sub_cancel]
        ring

private lemma chainGraph_dist_le_of_lt {k : ℕ} {G : SimpleGraph (Fin k)} (hG : G.Connected)
    (a b : Fin k) {t : ℕ} (hab : G.dist a b = G.diam) {u v : Fin t × Fin k} (hlt : u.1 < v.1) :
    (chainGraph G a b t).dist u v ≤ t * (G.diam + 1) - 1 := by
  have _ : Nonempty (Fin k) := hG.nonempty
  have hGediam_ne : G.ediam ≠ ⊤ := connected_iff_ediam_ne_top.mp hG
  have huv_eq : (chainGraph G a b t).dist u v =
      (chainGraph G a b t).dist (u.1, u.2) (v.1, v.2) := rfl
  rw [huv_eq, chainGraph_dist_of_lt hG a b hlt u.2 v.2, hab]
  have h1 : G.dist u.2 b ≤ G.diam := dist_le_diam hGediam_ne
  have h2 : G.dist a v.2 ≤ G.diam := dist_le_diam hGediam_ne
  have ht2 : 2 ≤ t := by
    have hlt_val := Fin.lt_def.mp hlt
    have hv_lt := v.1.isLt
    omega
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' ht2
  have h3 : v.1.val - u.1.val - 1 ≤ n := by
    have hv_lt := v.1.isLt
    omega
  have hmul : (v.1.val - u.1.val - 1) * (G.diam + 1) ≤ n * (G.diam + 1) :=
    Nat.mul_le_mul_right _ h3
  have hring : (n + 2) * (G.diam + 1) = (G.diam + 1 + n * (G.diam + 1) + G.diam) + 1 := by ring
  rw [hring, Nat.add_sub_cancel]
  omega

/-- Diameter of `chainGraph G a b t` when `1 ≤ t`, `G` is connected, and `(a, b)` attains
`G.diam`. -/
theorem chainGraph_diam_eq {k : ℕ} {G : SimpleGraph (Fin k)} (hG : G.Connected)
    (a b : Fin k) {t : ℕ} (ht : 1 ≤ t) (hab : G.dist a b = G.diam) :
    (chainGraph G a b t).diam = t * (G.diam + 1) - 1 := by
  have hconn := chainGraph_connected hG a b ht
  have _ : Nonempty (Fin t × Fin k) := hconn.nonempty
  have _ : Nonempty (Fin k) := hG.nonempty
  have hediam_ne : (chainGraph G a b t).ediam ≠ ⊤ := connected_iff_ediam_ne_top.mp hconn
  have hGediam_ne : G.ediam ≠ ⊤ := connected_iff_ediam_ne_top.mp hG
  have hle : (chainGraph G a b t).diam ≤ t * (G.diam + 1) - 1 := by
    suffices h : ((chainGraph G a b t).diam : ℕ∞) ≤ ((t * (G.diam + 1) - 1 : ℕ) : ℕ∞) by
      exact_mod_cast h
    rw [natCast_diam_eq_ediam_iff.mpr hediam_ne, ediam_le_iff]
    intro u v
    rw [← (hconn u v).coe_dist_eq_edist]
    refine Nat.cast_le.mpr ?_
    rcases lt_trichotomy u.1 v.1 with hlt | heq | hgt
    · exact chainGraph_dist_le_of_lt hG a b hab hlt
    · have heq' : u = (u.1, u.2) := rfl
      have heqv : v = (u.1, v.2) := Prod.ext heq.symm rfl
      rw [heq', heqv, chainGraph_dist_same hG a b t u.1 u.2 v.2]
      have h1 : G.dist u.2 v.2 ≤ G.diam := dist_le_diam hGediam_ne
      obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' ht
      have hring : (m + 1) * (G.diam + 1) = (G.diam + m * (G.diam + 1)) + 1 := by ring
      rw [hring, Nat.add_sub_cancel]
      omega
    · rw [dist_comm]
      exact chainGraph_dist_le_of_lt hG a b hab hgt
  have hge : t * (G.diam + 1) - 1 ≤ (chainGraph G a b t).diam := by
    cases t with
    | zero => omega
    | succ m =>
      cases m with
      | zero =>
        let u₀ : Fin 1 × Fin k := (0, a)
        let v₀ : Fin 1 × Fin k := (0, b)
        have hdist_le : (chainGraph G a b 1).dist u₀ v₀ ≤ (chainGraph G a b 1).diam :=
          dist_le_diam hediam_ne
        have hEq : (chainGraph G a b 1).dist u₀ v₀ = G.diam := by
          simpa [u₀, v₀, hab] using chainGraph_dist_same hG a b 1 0 a b
        simpa [hEq] using hdist_le
      | succ n =>
        let u₀ : Fin (n + 2) × Fin k := (0, a)
        let v₀ : Fin (n + 2) × Fin k := (⟨n + 1, Nat.lt_succ_self _⟩, b)
        have hdist_le : (chainGraph G a b (n + 2)).dist u₀ v₀ ≤ (chainGraph G a b (n + 2)).diam :=
          dist_le_diam hediam_ne
        have hlt : (0 : Fin (n + 2)) < ⟨n + 1, Nat.lt_succ_self _⟩ := Fin.lt_def.mpr (by simp)
        have hEq := chainGraph_dist_of_lt hG a b hlt a b
        simp only [Fin.val_zero, Nat.sub_zero, Nat.add_sub_cancel, hab] at hEq
        have hring : (n + 2) * (G.diam + 1) = (G.diam + 1 + n * (G.diam + 1) + G.diam) + 1 := by
          ring
        rw [hring, Nat.add_sub_cancel]
        have hdist' : G.diam + 1 + n * (G.diam + 1) + G.diam ≤
            (chainGraph G a b (n + 2)).diam := hEq ▸ hdist_le
        exact hdist'
  exact le_antisymm hle hge

end ChainGraph

/-! ### 2. Covering-Intersection Diameter Bounds -/

section CoveringDiameter

variable {V : Type*} {G : SimpleGraph V}

/-- Distance between any two points of `G.setClosedNeighborSet S` is at most `D + 2` whenever
all pairwise distances inside `S` are bounded by `D` and `G` is connected. -/
theorem dist_mem_setClosedNeighborSet_le (hG : G.Connected) {S : Set V} {D : ℕ}
    (hD : ∀ x ∈ S, ∀ y ∈ S, G.dist x y ≤ D) {a b : V}
    (ha : a ∈ G.setClosedNeighborSet S) (hb : b ∈ G.setClosedNeighborSet S) :
    G.dist a b ≤ D + 2 := by
  have hpt : ∀ x ∈ G.setClosedNeighborSet S, ∃ s ∈ S, G.dist x s ≤ 1 := by
    intro x hx
    rcases (G.mem_setClosedNeighborSet S x).mp hx with hxS | ⟨s, hsS, hsx⟩
    · exact ⟨x, hxS, by simp⟩
    · exact ⟨s, hsS, le_of_eq (dist_eq_one_iff_adj.mpr hsx.symm)⟩
  obtain ⟨sa, hsaS, hasa⟩ := hpt a ha
  obtain ⟨sb, hsbS, hbsb⟩ := hpt b hb
  have hmid : G.dist sa sb ≤ D := hD sa hsaS sb hsbS
  have hbsb' : G.dist sb b ≤ 1 := by rwa [SimpleGraph.dist_comm]
  calc G.dist a b ≤ G.dist a sa + G.dist sa b := hG.dist_triangle
    _ ≤ G.dist a sa + (G.dist sa sb + G.dist sb b) :=
        Nat.add_le_add_left hG.dist_triangle _
    _ ≤ 1 + (D + 1) := Nat.add_le_add hasa (Nat.add_le_add hmid hbsb')
    _ = D + 2 := by omega

/-- Iterated closed-neighborhood diameter bound: `dist` on `N_G[N_G[S]]` is at most `D + 4`. -/
theorem dist_mem_setClosedNeighborSet_two_le (hG : G.Connected) {S : Set V} {D : ℕ}
    (hD : ∀ x ∈ S, ∀ y ∈ S, G.dist x y ≤ D) {a b : V}
    (ha : a ∈ G.setClosedNeighborSet (G.setClosedNeighborSet S))
    (hb : b ∈ G.setClosedNeighborSet (G.setClosedNeighborSet S)) :
    G.dist a b ≤ D + 4 :=
  dist_mem_setClosedNeighborSet_le hG
    (fun _ hx _ hy ↦ dist_mem_setClosedNeighborSet_le hG hD hx hy) ha hb

private def coverInterGraph {V ι : Type*} (G : SimpleGraph V) (B : ι → Set V) : SimpleGraph ι where
  Adj i j := i ≠ j ∧ ∃ x ∈ B i, ∃ y ∈ B j, x = y ∨ G.Adj x y
  symm := ⟨fun _ _ h ↦ by
    rcases h with ⟨hne, x, hx, y, hy, rfl | hadj⟩
    · exact ⟨hne.symm, x, hy, x, hx, Or.inl rfl⟩
    · exact ⟨hne.symm, y, hy, x, hx, Or.inr hadj.symm⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

private lemma coverInterGraph_walk {V ι : Type*} {G : SimpleGraph V} {B : ι → Set V}
    (hcov : ∀ v : V, ∃ i : ι, v ∈ B i) {u v : V} (p : G.Walk u v) :
    ∀ iu iv : ι, u ∈ B iu → v ∈ B iv → (coverInterGraph G B).Reachable iu iv := by
  induction p with
  | nil =>
    intro iu iv hu hv
    by_cases h : iu = iv
    · subst h; exact .rfl
    · exact SimpleGraph.Adj.reachable ⟨h, _, hu, _, hv, Or.inl rfl⟩
  | @cons x w z hxw rest ih =>
    intro iu iv hx hz
    obtain ⟨iw, hiw⟩ := hcov w
    have hstep : (coverInterGraph G B).Reachable iu iw := by
      by_cases h : iu = iw
      · subst h; exact .rfl
      · exact SimpleGraph.Adj.reachable ⟨h, x, hx, w, hiw, Or.inr hxw⟩
    exact hstep.trans (ih iw iv hiw hz)

/-- **Component-covering diameter bound**: if a connected graph `G` is covered by nonempty sets
`B i` (`i : ι`) of internal `G`-distances `≤ D i`, then every pair of vertices satisfies
`G.dist u v ≤ (∑ i, D i) + (Fintype.card ι - 1)`. -/
theorem dist_le_sum_add_of_cover {ι : Type*} [Fintype ι]
    (hG : G.Connected) (B : ι → Set V) (hB_cov : ∀ v : V, ∃ i : ι, v ∈ B i)
    (D : ι → ℕ) (hD : ∀ i, ∀ x ∈ B i, ∀ y ∈ B i, G.dist x y ≤ D i) (u v : V) :
    G.dist u v ≤ (∑ i, D i) + (Fintype.card ι - 1) := by
  classical
  obtain ⟨iu, hu⟩ := hB_cov u
  obtain ⟨iv, hv⟩ := hB_cov v
  obtain ⟨q⟩ := hG u v
  have hreach := coverInterGraph_walk hB_cov q iu iv hu hv
  obtain ⟨p, hp_path⟩ := hreach.exists_isPath
  have hbound : ∀ {a b : ι} (r : (coverInterGraph G B).Walk a b), r.IsPath →
      ∀ x ∈ B a, ∀ y ∈ B b,
        G.dist x y ≤ (∑ i ∈ r.support.toFinset, D i) + (r.support.toFinset.card - 1) := by
    intro a b r hr
    induction r with
    | nil =>
      intro x hx y hy
      simp only [Walk.support_nil, List.toFinset_cons, List.toFinset_nil, insert_empty_eq,
        Finset.sum_singleton, Finset.card_singleton, Nat.sub_self, add_zero]
      exact hD _ x hx y hy
    | cons hac₀ r₀ ih =>
      rename_i a₀ c₀ b₀
      intro x hx y hy
      have hr_path : r₀.IsPath := hr.of_cons
      have ha_notin : a₀ ∉ r₀.support := ((Walk.cons_isPath_iff hac₀ r₀).mp hr).2
      have ha_fin : a₀ ∉ r₀.support.toFinset := by simpa using ha_notin
      have ih_bc := ih hr_path
      have hsupp : (Walk.cons hac₀ r₀).support.toFinset = insert a₀ r₀.support.toFinset := by
        simp [Walk.support_cons]
      rcases hac₀ with ⟨_, x', hx', c', hc', hstep⟩
      have hdist_ac : G.dist x c' ≤ D a₀ + 1 := by
        have hxa : G.dist x x' ≤ D a₀ := hD a₀ x hx x' hx'
        have hx'c' : G.dist x' c' ≤ 1 := by
          rcases hstep with rfl | hadj
          · simp
          · exact le_of_eq (dist_eq_one_iff_adj.mpr hadj)
        exact hG.dist_triangle.trans (Nat.add_le_add hxa hx'c')
      have hih := ih_bc c' hc' y hy
      have hcard_pos : 1 ≤ r₀.support.toFinset.card :=
        Finset.card_pos.mpr ⟨c₀, List.mem_toFinset.mpr r₀.start_mem_support⟩
      rw [hsupp, Finset.sum_insert ha_fin, Finset.card_insert_of_notMem ha_fin]
      calc G.dist x y ≤ G.dist x c' + G.dist c' y := hG.dist_triangle
        _ ≤ (D a₀ + 1) + ((∑ i ∈ r₀.support.toFinset, D i) + (r₀.support.toFinset.card - 1)) :=
            Nat.add_le_add hdist_ac hih
        _ = D a₀ + (∑ i ∈ r₀.support.toFinset, D i) + (r₀.support.toFinset.card + 1 - 1) := by
            omega
  have h1 := hbound p hp_path u hu v hv
  have hsum : ∑ i ∈ p.support.toFinset, D i ≤ ∑ i, D i :=
    Finset.sum_le_sum_of_subset (Finset.subset_univ _)
  have hcard : p.support.toFinset.card ≤ Fintype.card ι := Finset.card_le_univ _
  omega

/-- Diameter version of `dist_le_sum_add_of_cover`. -/
theorem diam_le_sum_add_of_cover {ι : Type*} [Fintype ι] [Finite V]
    (hG : G.Connected) (B : ι → Set V) (hB_cov : ∀ v : V, ∃ i : ι, v ∈ B i)
    (D : ι → ℕ) (hD : ∀ i, ∀ x ∈ B i, ∀ y ∈ B i, G.dist x y ≤ D i) :
    G.diam ≤ (∑ i, D i) + (Fintype.card ι - 1) := by
  have _ : Nonempty V := hG.nonempty
  have hediam : G.ediam ≠ ⊤ := connected_iff_ediam_ne_top.mp hG
  suffices h : (G.diam : ℕ∞) ≤ (((∑ i, D i) + (Fintype.card ι - 1) : ℕ) : ℕ∞) by
    exact_mod_cast h
  rw [natCast_diam_eq_ediam_iff.mpr hediam, ediam_le_iff]
  intro u v
  rw [← (hG u v).coe_dist_eq_edist]
  exact Nat.cast_le.mpr (dist_le_sum_add_of_cover hG B hB_cov D hD u v)

end CoveringDiameter

end Papers.arxiv_2604_23428
