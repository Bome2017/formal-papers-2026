module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sujoy Bhore, Hsien-Chih Chang, Jonathan
   Conroy, Arnold Filtser, Eunjin Oh, Nicole Wein, Da Wei Zheng, "DAG Covers for Structured
   Graphs: The Steiner Point Effect", arXiv:2604.04186, https://arxiv.org/abs/2604.04186.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2604_04186.Defs
public import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Combinatorics.SimpleGraph.Clique
import Mathlib.Combinatorics.SimpleGraph.Extremal.Turan
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Set.Card
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import PaperLib.Combinatorics.GraphMinor.Treewidth

/-!
# Non-Steiner DAG Cover Lower Bound (Theorem 1)

Formalizes Section 3, Theorem 1 (`thm:bidirectedLB`) of Bhore–Chang–Conroy–Filtser–Oh–Wein–Zheng,
*"DAG Covers for Structured Graphs: The Steiner Point Effect"* (`arXiv:2604.04186`):
the unweighted `n`-vertex bidirected star `S_n` (`n ≥ 2`) has treewidth `1`, and every
non-Steiner `(t, g, μ)`-DAG cover with `t < 2` requires
`g ≥ log₂((n - 1)² / (2μ + n - 1) + 1)` (and in particular `g ≥ (1 / 4) · log₂(n² / (μ + 1))`).

All results in this module are proved under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).
-/

public section

namespace Papers.arxiv_2604_04186

open scoped ENNReal

/-- The unweighted `n`-vertex bidirected star `S_n` on `Fin n` with root `0` and leaves
`1, ..., n - 1`, where every leaf has bidirected unit-weight edges to and from the root
(Section 3, proof of Theorem 1). -/
def bidirectedStar (n : ℕ) : WeightedDigraph (Fin n) where
  Adj u v := (u.1 = 0 ∧ v.1 ≠ 0) ∨ (u.1 ≠ 0 ∧ v.1 = 0)
  loopless v h := by
    rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact h2 h1
    · exact h1 h2
  weight _ _ := 1
  weight_nonneg _ := by norm_num

lemma bidirectedStar_adj_iff {n : ℕ} {u v : Fin n} :
    (bidirectedStar n).Adj u v ↔ (u.1 = 0 ∧ v.1 ≠ 0) ∨ (u.1 ≠ 0 ∧ v.1 = 0) := by
  unfold bidirectedStar; rfl

lemma bidirectedStar_weight (n : ℕ) (u v : Fin n) : (bidirectedStar n).weight u v = 1 := by
  unfold bidirectedStar; rfl

lemma bidirectedStar_isPosWeighted (n : ℕ) : (bidirectedStar n).IsPosWeighted := by
  rw [WeightedDigraph.isPosWeighted_iff]
  intro u v _
  rw [bidirectedStar_weight]
  norm_num

lemma bidirectedStar_underlying_adj_iff {n : ℕ} {u v : Fin n} :
    (bidirectedStar n).underlyingGraph.Adj u v ↔
      (u.1 = 0 ∧ v.1 ≠ 0) ∨ (u.1 ≠ 0 ∧ v.1 = 0) := by
  simp only [WeightedDigraph.underlyingGraph_adj, bidirectedStar_adj_iff]
  tauto

/-- The underlying undirected graph of the bidirected star `S_n` is acyclic (it is a star). -/
theorem bidirectedStar_underlying_isAcyclic (n : ℕ) :
    (bidirectedStar n).underlyingGraph.IsAcyclic := by
  intro u p hp
  have hlen : 3 ≤ p.length := hp.three_le_length
  cases p with
  | nil => simp at hlen
  | @cons _ v _ huv q =>
    cases q with
    | nil => simp at hlen
    | @cons _ w _ hvw r =>
      have huv' := bidirectedStar_underlying_adj_iff.mp huv
      have hvw' := bidirectedStar_underlying_adj_iff.mp hvw
      have hne_uw : u ≠ w := by
        intro heq
        subst heq
        have hnd := hp.edges_nodup
        simp only [SimpleGraph.Walk.edges_cons, List.nodup_cons] at hnd
        exact hnd.1 (by simp [Sym2.eq_swap])
      rcases huv' with ⟨hu0, hv0⟩ | ⟨hu0, hv0⟩
      · rcases hvw' with ⟨hv0', _⟩ | ⟨_, hw0⟩
        · exact hv0 hv0'
        · exact hne_uw (Fin.ext (hu0.trans hw0.symm))
      · rcases hvw' with ⟨_, hw0⟩ | ⟨hv0', _⟩
        · cases r with
          | nil => simp at hlen
          | @cons _ x _ hwx s =>
            have hwx' := bidirectedStar_underlying_adj_iff.mp hwx
            rcases hwx' with ⟨hw0', _⟩ | ⟨_, hx0⟩
            · exact hw0 hw0'
            · have hvx : v = x := Fin.ext (hv0.trans hx0.symm)
              have htail := hp.support_nodup
              simp only [SimpleGraph.Walk.support_cons, List.tail_cons, List.nodup_cons,
                List.mem_cons] at htail
              exact htail.1 (Or.inr (by rw [hvx]; exact s.start_mem_support))
        · exact hv0' hv0

/-- For every `n ≥ 2`, the bidirected star `S_n` has treewidth `1`. -/
theorem bidirectedStar_treewidth {n : ℕ} (hn : 2 ≤ n) :
    (bidirectedStar n).treewidth = 1 := by
  rw [WeightedDigraph.treewidth_eq, SimpleGraph.treewidth_eq_one_iff]
  refine ⟨bidirectedStar_underlying_isAcyclic n, ?_⟩
  intro hbot
  have hadj : (bidirectedStar n).underlyingGraph.Adj ⟨0, by omega⟩ ⟨1, by omega⟩ := by
    rw [bidirectedStar_underlying_adj_iff]
    exact Or.inl ⟨rfl, Nat.one_ne_zero⟩
  rw [hbot] at hadj
  exact hadj

lemma bidirectedStar_walkWeight_eq_length {n : ℕ} {u v : Fin n}
    (p : (bidirectedStar n).DWalk u v) : p.walkWeight = (p.length : ℝ≥0∞) := by
  induction p with
  | nil => simp
  | cons _ q ih =>
    rw [WeightedDigraph.DWalk.walkWeight_cons, bidirectedStar_weight, ENNReal.ofReal_one, ih,
      WeightedDigraph.DWalk.length_cons, Nat.cast_add, Nat.cast_one, add_comm]

lemma bidirectedStar_dist_root_leaf {n : ℕ} {u v : Fin n} (hu : u.1 = 0) (hv : v.1 ≠ 0) :
    (bidirectedStar n).dist u v = 1 := by
  refine le_antisymm ?_ ?_
  · have h1 := (bidirectedStar n).dist_le_edge
      (bidirectedStar_adj_iff.mpr (Or.inl ⟨hu, hv⟩))
    rwa [bidirectedStar_weight, ENNReal.ofReal_one] at h1
  · refine WeightedDigraph.le_dist_iff.mpr fun p ↦ ?_
    rw [bidirectedStar_walkWeight_eq_length]
    cases p with
    | nil => exact (hv hu).elim
    | cons _ _ =>
      rw [WeightedDigraph.DWalk.length_cons, Nat.cast_add, Nat.cast_one]
      exact le_add_self

lemma bidirectedStar_dist_leaf_root {n : ℕ} {u v : Fin n} (hu : u.1 ≠ 0) (hv : v.1 = 0) :
    (bidirectedStar n).dist u v = 1 := by
  refine le_antisymm ?_ ?_
  · have h1 := (bidirectedStar n).dist_le_edge
      (bidirectedStar_adj_iff.mpr (Or.inr ⟨hu, hv⟩))
    rwa [bidirectedStar_weight, ENNReal.ofReal_one] at h1
  · refine WeightedDigraph.le_dist_iff.mpr fun p ↦ ?_
    rw [bidirectedStar_walkWeight_eq_length]
    cases p with
    | nil => exact (hu hv).elim
    | cons _ _ =>
      rw [WeightedDigraph.DWalk.length_cons, Nat.cast_add, Nat.cast_one]
      exact le_add_self

lemma bidirectedStar_dist_leaf_leaf {n : ℕ} {u v : Fin n}
    (hu : u.1 ≠ 0) (hv : v.1 ≠ 0) (huv : u ≠ v) :
    (bidirectedStar n).dist u v = 2 := by
  have hn : 0 < n := by omega
  let rt : Fin n := ⟨0, hn⟩
  refine le_antisymm ?_ ?_
  · have h1 : (bidirectedStar n).Adj u rt := bidirectedStar_adj_iff.mpr (Or.inr ⟨hu, rfl⟩)
    have h2 : (bidirectedStar n).Adj rt v := bidirectedStar_adj_iff.mpr (Or.inl ⟨rfl, hv⟩)
    have hw := (bidirectedStar n).dist_le_walkWeight (.cons h1 (.cons h2 .nil))
    rw [bidirectedStar_walkWeight_eq_length] at hw
    simpa using hw
  · refine WeightedDigraph.le_dist_iff.mpr fun p ↦ ?_
    rw [bidirectedStar_walkWeight_eq_length]
    cases p with
    | nil => exact (huv rfl).elim
    | @cons _ w _ huw q =>
      cases q with
      | nil =>
        rcases bidirectedStar_adj_iff.mp huw with ⟨h0, _⟩ | ⟨_, h0⟩
        · exact (hu h0).elim
        · exact (hv h0).elim
      | cons _ r =>
        rw [WeightedDigraph.DWalk.length_cons, WeightedDigraph.DWalk.length_cons,
          Nat.cast_add, Nat.cast_add, Nat.cast_one]
        calc (2 : ℝ≥0∞) = (0 + 1) + 1 := by norm_num
          _ ≤ ((r.length : ℝ≥0∞) + 1) + 1 := by gcongr; exact bot_le

lemma bidirectedStar_reachable {n : ℕ} (u v : Fin n) :
    (bidirectedStar n).Reachable u v := by
  by_cases huv : u = v
  · subst huv; exact WeightedDigraph.reachable_refl _ _
  · by_cases hu : u.1 = 0
    · have hv : v.1 ≠ 0 := fun h ↦ huv (Fin.ext (hu.trans h.symm))
      exact WeightedDigraph.reachable_of_adj (bidirectedStar_adj_iff.mpr (Or.inl ⟨hu, hv⟩))
    · by_cases hv : v.1 = 0
      · exact WeightedDigraph.reachable_of_adj (bidirectedStar_adj_iff.mpr (Or.inr ⟨hu, hv⟩))
      · let rt : Fin n := ⟨0, by omega⟩
        exact (WeightedDigraph.reachable_of_adj
            (bidirectedStar_adj_iff.mpr (Or.inr ⟨hu, rfl⟩) : (bidirectedStar n).Adj u rt)).trans
          (WeightedDigraph.reachable_of_adj
            (bidirectedStar_adj_iff.mpr (Or.inl ⟨rfl, hv⟩) : (bidirectedStar n).Adj rt v))

private lemma leaf_has_edge_to_root {n g μ : ℕ} {t : ℝ} (ht : t < 2)
    {D : Fin g → WeightedDigraph (Fin n)}
    (hcov : (bidirectedStar n).IsNonSteinerDAGCover t g μ D)
    {v rt : Fin n} (hv : v.1 ≠ 0) (hrt : rt.1 = 0) :
    ∃ k : Fin g, (D k).Adj v rt := by
  rcases WeightedDigraph.isNonSteinerDAGCover_iff.mp hcov with ⟨_, hdom, hstr, _, _⟩
  obtain ⟨k, hk⟩ := hstr v rt (bidirectedStar_reachable v rt)
  rw [bidirectedStar_dist_leaf_root hv hrt, mul_one] at hk
  have hlt2 : (D k).dist v rt < 2 := by
    refine lt_of_le_of_lt hk ?_
    calc ENNReal.ofReal t < ENNReal.ofReal 2 :=
          (ENNReal.ofReal_lt_ofReal_iff (by norm_num)).mpr ht
      _ = 2 := by norm_num
  have hreach_k : (D k).Reachable v rt :=
    WeightedDigraph.dist_lt_top_iff.mp (lt_trans hlt2 (by norm_num))
  obtain ⟨p, hp_path, hp_wt⟩ := WeightedDigraph.exists_isPath_walkWeight_eq_dist hreach_k
  rw [← hp_wt] at hlt2
  cases p with
  | nil => exact (hv hrt).elim
  | @cons _ w _ hvw q =>
    cases q with
    | nil => exact ⟨k, hvw⟩
    | @cons _ z _ hwz r =>
      exfalso
      have hvw_ne : v ≠ w := fun h ↦ (D k).loopless v (h ▸ hvw)
      have hw_ne_rt : w ≠ rt := by
        intro h
        have hmem2 : w ∈ r.support := by rw [h]; exact r.end_mem_support
        have hnodup := (WeightedDigraph.DWalk.isPath_cons_iff.mp
          (WeightedDigraph.DWalk.isPath_cons_iff.mp hp_path).2).1
        exact hnodup hmem2
      have hw0 : w.1 ≠ 0 := fun h0 ↦ hw_ne_rt (Fin.ext (h0.trans hrt.symm))
      have h1 : (2 : ℝ≥0∞) ≤ ENNReal.ofReal ((D k).weight v w) := by
        calc (2 : ℝ≥0∞) = (bidirectedStar n).dist v w :=
              (bidirectedStar_dist_leaf_leaf hv hw0 hvw_ne).symm
          _ ≤ (D k).dist v w := hdom k v w
          _ ≤ ENNReal.ofReal ((D k).weight v w) := (D k).dist_le_edge hvw
      have h2 : (1 : ℝ≥0∞) ≤ (WeightedDigraph.DWalk.cons hwz r).walkWeight := by
        calc (1 : ℝ≥0∞) = (bidirectedStar n).dist w rt :=
              (bidirectedStar_dist_leaf_root hw0 hrt).symm
          _ ≤ (D k).dist w rt := hdom k w rt
          _ ≤ (WeightedDigraph.DWalk.cons hwz r).walkWeight := (D k).dist_le_walkWeight _
      have h3 : (3 : ℝ≥0∞) ≤ (WeightedDigraph.DWalk.cons hvw (.cons hwz r)).walkWeight := by
        rw [WeightedDigraph.DWalk.walkWeight_cons]
        calc (3 : ℝ≥0∞) = 2 + 1 := by norm_num
          _ ≤ ENNReal.ofReal ((D k).weight v w) +
                (WeightedDigraph.DWalk.cons hwz r).walkWeight := add_le_add h1 h2
      have : (3 : ℝ≥0∞) < 2 := lt_of_le_of_lt h3 hlt2
      norm_num at this

private lemma leaf_has_edge_from_root {n g μ : ℕ} {t : ℝ} (ht : t < 2)
    {D : Fin g → WeightedDigraph (Fin n)}
    (hcov : (bidirectedStar n).IsNonSteinerDAGCover t g μ D)
    {v rt : Fin n} (hv : v.1 ≠ 0) (hrt : rt.1 = 0) :
    ∃ k : Fin g, (D k).Adj rt v := by
  rcases WeightedDigraph.isNonSteinerDAGCover_iff.mp hcov with ⟨_, hdom, hstr, _, _⟩
  obtain ⟨k, hk⟩ := hstr rt v (bidirectedStar_reachable rt v)
  rw [bidirectedStar_dist_root_leaf hrt hv, mul_one] at hk
  have hlt2 : (D k).dist rt v < 2 := by
    refine lt_of_le_of_lt hk ?_
    calc ENNReal.ofReal t < ENNReal.ofReal 2 :=
          (ENNReal.ofReal_lt_ofReal_iff (by norm_num)).mpr ht
      _ = 2 := by norm_num
  have hreach_k : (D k).Reachable rt v :=
    WeightedDigraph.dist_lt_top_iff.mp (lt_trans hlt2 (by norm_num))
  obtain ⟨p, hp_path, hp_wt⟩ := WeightedDigraph.exists_isPath_walkWeight_eq_dist hreach_k
  rw [← hp_wt] at hlt2
  cases p with
  | nil => exact (hv hrt).elim
  | @cons _ w _ hrtw q =>
    cases q with
    | nil => exact ⟨k, hrtw⟩
    | @cons _ z _ hwz r =>
      exfalso
      have hrtw_ne : rt ≠ w := fun h ↦ (D k).loopless rt (h ▸ hrtw)
      have hw_ne_v : w ≠ v := by
        intro h
        have hmem2 : w ∈ r.support := by rw [h]; exact r.end_mem_support
        have hnodup := (WeightedDigraph.DWalk.isPath_cons_iff.mp
          (WeightedDigraph.DWalk.isPath_cons_iff.mp hp_path).2).1
        exact hnodup hmem2
      have hw0 : w.1 ≠ 0 := fun h0 ↦ hrtw_ne (Fin.ext (hrt.trans h0.symm))
      have h1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal ((D k).weight rt w) := by
        calc (1 : ℝ≥0∞) = (bidirectedStar n).dist rt w :=
              (bidirectedStar_dist_root_leaf hrt hw0).symm
          _ ≤ (D k).dist rt w := hdom k rt w
          _ ≤ ENNReal.ofReal ((D k).weight rt w) := (D k).dist_le_edge hrtw
      have h2 : (2 : ℝ≥0∞) ≤ (WeightedDigraph.DWalk.cons hwz r).walkWeight := by
        calc (2 : ℝ≥0∞) = (bidirectedStar n).dist w v :=
              (bidirectedStar_dist_leaf_leaf hw0 hv hw_ne_v).symm
          _ ≤ (D k).dist w v := hdom k w v
          _ ≤ (WeightedDigraph.DWalk.cons hwz r).walkWeight := (D k).dist_le_walkWeight _
      have h3 : (3 : ℝ≥0∞) ≤ (WeightedDigraph.DWalk.cons hrtw (.cons hwz r)).walkWeight := by
        rw [WeightedDigraph.DWalk.walkWeight_cons]
        calc (3 : ℝ≥0∞) = 1 + 2 := by norm_num
          _ ≤ ENNReal.ofReal ((D k).weight rt w) +
                (WeightedDigraph.DWalk.cons hwz r).walkWeight := add_le_add h1 h2
      have : (3 : ℝ≥0∞) < 2 := lt_of_le_of_lt h3 hlt2
      norm_num at this

private lemma leaf_pair_goes_through_root {n g μ : ℕ} {t : ℝ} (ht : t < 2)
    {D : Fin g → WeightedDigraph (Fin n)}
    (hcov : (bidirectedStar n).IsNonSteinerDAGCover t g μ D)
    {u v rt : Fin n} (hu : u.1 ≠ 0) (hv : v.1 ≠ 0) (huv : u ≠ v) (hrt : rt.1 = 0)
    (hno : ∀ k : Fin g, ¬ (D k).Adj u v) :
    ∃ k : Fin g, (D k).Adj u rt ∧ (D k).Adj rt v := by
  rcases WeightedDigraph.isNonSteinerDAGCover_iff.mp hcov with ⟨_, hdom, hstr, _, _⟩
  obtain ⟨k, hk⟩ := hstr u v (bidirectedStar_reachable u v)
  rw [bidirectedStar_dist_leaf_leaf hu hv huv] at hk
  have hlt4 : (D k).dist u v < 4 := by
    refine lt_of_le_of_lt hk ?_
    have hlt2 : ENNReal.ofReal t < 2 := by
      calc ENNReal.ofReal t < ENNReal.ofReal 2 :=
            (ENNReal.ofReal_lt_ofReal_iff (by norm_num)).mpr ht
        _ = 2 := by norm_num
    calc ENNReal.ofReal t * 2 = 2 * ENNReal.ofReal t := mul_comm _ _
      _ < 2 * 2 := ENNReal.mul_lt_mul_right (by norm_num) (by norm_num) hlt2
      _ = 4 := by norm_num
  have hreach_k : (D k).Reachable u v :=
    WeightedDigraph.dist_lt_top_iff.mp (lt_trans hlt4 (by norm_num))
  obtain ⟨p, hp_path, hp_wt⟩ := WeightedDigraph.exists_isPath_walkWeight_eq_dist hreach_k
  rw [← hp_wt] at hlt4
  cases p with
  | nil => exact (huv rfl).elim
  | @cons _ w _ huw q =>
    cases q with
    | nil => exact (hno k huw).elim
    | @cons _ z _ hwz r =>
      have huw_ne : u ≠ w := fun h ↦ (D k).loopless u (h ▸ huw)
      have hw_ne_v : w ≠ v := by
        intro h
        have hmem2 : w ∈ r.support := by rw [h]; exact r.end_mem_support
        have hnodup := (WeightedDigraph.DWalk.isPath_cons_iff.mp
          (WeightedDigraph.DWalk.isPath_cons_iff.mp hp_path).2).1
        exact hnodup hmem2
      by_cases hw0 : w.1 = 0
      · have hw_eq : w = rt := Fin.ext (hw0.trans hrt.symm)
        subst hw_eq
        cases r with
        | nil => exact ⟨k, huw, hwz⟩
        | @cons _ y _ hzy s =>
          exfalso
          have hrz_ne : w ≠ z := fun h ↦ (D k).loopless w (h ▸ hwz)
          have hz0 : z.1 ≠ 0 := fun h0 ↦ hrz_ne (Fin.ext (hw0.trans h0.symm))
          have hz_ne_v : z ≠ v := by
            intro h
            have hmem3 : z ∈ s.support := by rw [h]; exact s.end_mem_support
            have hnodup := (WeightedDigraph.DWalk.isPath_cons_iff.mp
              (WeightedDigraph.DWalk.isPath_cons_iff.mp
                (WeightedDigraph.DWalk.isPath_cons_iff.mp hp_path).2).2).1
            exact hnodup hmem3
          have h1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal ((D k).weight u w) := by
            calc (1 : ℝ≥0∞) = (bidirectedStar n).dist u w :=
                  (bidirectedStar_dist_leaf_root hu hw0).symm
              _ ≤ (D k).dist u w := hdom k u w
              _ ≤ ENNReal.ofReal ((D k).weight u w) := (D k).dist_le_edge huw
          have h2 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal ((D k).weight w z) := by
            calc (1 : ℝ≥0∞) = (bidirectedStar n).dist w z :=
                  (bidirectedStar_dist_root_leaf hw0 hz0).symm
              _ ≤ (D k).dist w z := hdom k w z
              _ ≤ ENNReal.ofReal ((D k).weight w z) := (D k).dist_le_edge hwz
          have h3 : (2 : ℝ≥0∞) ≤ (WeightedDigraph.DWalk.cons hzy s).walkWeight := by
            calc (2 : ℝ≥0∞) = (bidirectedStar n).dist z v :=
                  (bidirectedStar_dist_leaf_leaf hz0 hv hz_ne_v).symm
              _ ≤ (D k).dist z v := hdom k z v
              _ ≤ (WeightedDigraph.DWalk.cons hzy s).walkWeight := (D k).dist_le_walkWeight _
          have h4 : (4 : ℝ≥0∞) ≤
              (WeightedDigraph.DWalk.cons huw (.cons hwz (.cons hzy s))).walkWeight := by
            rw [WeightedDigraph.DWalk.walkWeight_cons, WeightedDigraph.DWalk.walkWeight_cons]
            calc (4 : ℝ≥0∞) = 1 + (1 + 2) := by norm_num
              _ ≤ ENNReal.ofReal ((D k).weight u w) +
                    (ENNReal.ofReal ((D k).weight w z) +
                      (WeightedDigraph.DWalk.cons hzy s).walkWeight) :=
                  add_le_add h1 (add_le_add h2 h3)
          exact lt_irrefl _ (lt_of_le_of_lt h4 hlt4)
      · exfalso
        have h1 : (2 : ℝ≥0∞) ≤ ENNReal.ofReal ((D k).weight u w) := by
          calc (2 : ℝ≥0∞) = (bidirectedStar n).dist u w :=
                (bidirectedStar_dist_leaf_leaf hu hw0 huw_ne).symm
            _ ≤ (D k).dist u w := hdom k u w
            _ ≤ ENNReal.ofReal ((D k).weight u w) := (D k).dist_le_edge huw
        have h2 : (2 : ℝ≥0∞) ≤ (WeightedDigraph.DWalk.cons hwz r).walkWeight := by
          calc (2 : ℝ≥0∞) = (bidirectedStar n).dist w v :=
                (bidirectedStar_dist_leaf_leaf hw0 hv hw_ne_v).symm
            _ ≤ (D k).dist w v := hdom k w v
            _ ≤ (WeightedDigraph.DWalk.cons hwz r).walkWeight := (D k).dist_le_walkWeight _
        have h4 : (4 : ℝ≥0∞) ≤ (WeightedDigraph.DWalk.cons huw (.cons hwz r)).walkWeight := by
          rw [WeightedDigraph.DWalk.walkWeight_cons]
          calc (4 : ℝ≥0∞) = 2 + 2 := by norm_num
            _ ≤ ENNReal.ofReal ((D k).weight u w) +
                  (WeightedDigraph.DWalk.cons hwz r).walkWeight := add_le_add h1 h2
        exact lt_irrefl _ (lt_of_le_of_lt h4 hlt4)

/-- **Theorem 1 (`thm:bidirectedLB`, Non-Steiner LB)**:
For every `n ≥ 2`, the `n`-vertex bidirected star `S_n` has treewidth `1` and satisfies: for
every `t < 2`, `g`, `μ`, and every non-Steiner `(t, g, μ)`-DAG cover of `S_n`,
`g ≥ log₂((n - 1)² / (2μ + n - 1) + 1)` and `g ≥ (1 / 4) · log₂(n² / (μ + 1))`. -/
theorem nonSteiner_lower_bound {n : ℕ} (hn : 2 ≤ n) :
    (bidirectedStar n).IsPosWeighted ∧
    (bidirectedStar n).treewidth = 1 ∧
    ∀ {t : ℝ} {g μ : ℕ} {D : Fin g → WeightedDigraph (Fin n)},
      t < 2 →
      (bidirectedStar n).IsNonSteinerDAGCover t g μ D →
      Real.logb 2 (((n - 1 : ℝ) ^ 2) / (2 * (μ : ℝ) + (n - 1 : ℝ)) + 1) ≤ (g : ℝ) ∧
      (1 / 4 : ℝ) * Real.logb 2 ((n : ℝ) ^ 2 / ((μ : ℝ) + 1)) ≤ (g : ℝ) := by
  refine ⟨bidirectedStar_isPosWeighted n, bidirectedStar_treewidth hn, ?_⟩
  classical
  intro t g μ D ht hcov
  have hcov' := WeightedDigraph.isNonSteinerDAGCover_iff.mp hcov
  let m := n - 1
  have hm : 1 ≤ m := by omega
  let rt : Fin n := ⟨0, by omega⟩
  let leaf : Fin m ↪ Fin n :=
    ⟨fun i ↦ ⟨i.1 + 1, by omega⟩, fun i j h ↦ Fin.ext (by
      have := congrArg Fin.val h; dsimp at this; omega)⟩
  have hleaf_ne : ∀ i : Fin m, (leaf i).1 ≠ 0 := fun i ↦ Nat.succ_ne_zero i.1
  -- Codeword `B_i ∈ Bool^g`: bit `k` is true iff `(D k)` has edge `(leaf i, rt)`.
  let B : Fin m → (Fin g → Bool) := fun i k ↦ decide ((D k).Adj (leaf i) rt)
  have hB_ne_false : ∀ i : Fin m, B i ≠ (fun _ ↦ false) := by
    intro i heq
    obtain ⟨k, hk⟩ := leaf_has_edge_to_root (rt := rt) ht hcov (hleaf_ne i) rfl
    have := congrFun heq k
    simp [B, hk] at this
  have hB_ne_true : ∀ i : Fin m, B i ≠ (fun _ ↦ true) := by
    intro i heq
    obtain ⟨k, hk⟩ := leaf_has_edge_from_root (rt := rt) ht hcov (hleaf_ne i) rfl
    have hnot : ¬ (D k).Adj (leaf i) rt := (hcov'.1 k).not_adj_of_adj hk
    have := congrFun heq k
    simp [B, hnot] at this
  have hg_ge_two : 2 ≤ g := by
    by_contra hlt
    have hg01 : g = 0 ∨ g = 1 := by omega
    let i0 : Fin m := ⟨0, by omega⟩
    rcases hg01 with rfl | rfl
    · exact hB_ne_false i0 (funext fun k ↦ Fin.elim0 k)
    · cases h0 : B i0 0
      · exact hB_ne_false i0 (funext fun k ↦ by fin_cases k; exact h0)
      · exact hB_ne_true i0 (funext fun k ↦ by fin_cases k; exact h0)
  -- Undirected graph `G'` on leaves whose edges `Q` have no direct edge in any `D k`.
  let G' : SimpleGraph (Fin m) :=
    { Adj := fun i j ↦ i ≠ j ∧
        ∀ k : Fin g, ¬ (D k).Adj (leaf i) (leaf j) ∧ ¬ (D k).Adj (leaf j) (leaf i)
      symm := ⟨fun _ _ ⟨hne, h⟩ ↦ ⟨hne.symm, fun k ↦ ⟨(h k).2, (h k).1⟩⟩⟩
      loopless := ⟨fun _ ⟨hne, _⟩ ↦ hne rfl⟩ }
  have hB_ne_of_adj : ∀ {i j : Fin m}, G'.Adj i j → B i ≠ B j := by
    intro i j ⟨hne, hno⟩ heq
    have hne' : leaf i ≠ leaf j := fun h ↦ hne (leaf.injective h)
    obtain ⟨k, h1, h2⟩ := leaf_pair_goes_through_root (rt := rt) ht hcov
      (hleaf_ne i) (hleaf_ne j) hne' rfl (fun k ↦ (hno k).1)
    have hnot2 : ¬ (D k).Adj (leaf j) rt := (hcov'.1 k).not_adj_of_adj h2
    have hbit := congrFun heq k
    simp [B, h1, hnot2] at hbit
  -- Count non-edges of `G'`: each non-edge maps injectively to an extra edge of `D`.
  have hcompl_le : G'ᶜ.edgeFinset.card ≤ μ := by
    have hsub : ∀ e ∈ G'ᶜ.edgeFinset,
        ∃ p : Fin n × Fin n, p ∈ WeightedDigraph.nonSteinerExtraEdgeSet (bidirectedStar n) D ∧
          s(p.1, p.2) = Sym2.map leaf e := by
      intro e he
      rw [SimpleGraph.mem_edgeFinset] at he
      induction e using Sym2.ind with
      | _ i j =>
        rw [SimpleGraph.mem_edgeSet, SimpleGraph.compl_adj] at he
        have hne : i ≠ j := he.1
        have hnot : ¬ (∀ k : Fin g, ¬ (D k).Adj (leaf i) (leaf j) ∧
            ¬ (D k).Adj (leaf j) (leaf i)) := fun h ↦ he.2 ⟨hne, h⟩
        push Not at hnot
        obtain ⟨k, hk⟩ := hnot
        by_cases h1 : (D k).Adj (leaf i) (leaf j)
        · refine ⟨(leaf i, leaf j),
            WeightedDigraph.mem_nonSteinerExtraEdgeSet_iff.mpr ⟨⟨k, h1⟩, ?_⟩, rfl⟩
          rw [bidirectedStar_adj_iff]
          rintro (⟨h0, _⟩ | ⟨_, h0⟩)
          · exact hleaf_ne i h0
          · exact hleaf_ne j h0
        · have h2 : (D k).Adj (leaf j) (leaf i) := hk h1
          refine ⟨(leaf j, leaf i),
            WeightedDigraph.mem_nonSteinerExtraEdgeSet_iff.mpr ⟨⟨k, h2⟩, ?_⟩, ?_⟩
          · rw [bidirectedStar_adj_iff]
            rintro (⟨h0, _⟩ | ⟨_, h0⟩)
            · exact hleaf_ne j h0
            · exact hleaf_ne i h0
          · simp [Sym2.eq_swap]
    choose f hf_mem hf_eq using hsub
    let S_extra := hcov'.2.2.2.1.toFinset
    have hcard_le : G'ᶜ.edgeFinset.card ≤ S_extra.card := by
      refine Finset.card_le_card_of_injOn
        (fun e ↦ if he : e ∈ G'ᶜ.edgeFinset then f e he else (rt, rt)) ?_ ?_
      · intro e he
        have he' : e ∈ G'ᶜ.edgeFinset := Finset.mem_coe.mp he
        rw [Finset.mem_coe]
        dsimp only
        simp only [he', ↓reduceDIte]
        exact hcov'.2.2.2.1.mem_toFinset.mpr (hf_mem e he')
      · intro e₁ he₁ e₂ he₂ heq
        have he₁' : e₁ ∈ G'ᶜ.edgeFinset := Finset.mem_coe.mp he₁
        have he₂' : e₂ ∈ G'ᶜ.edgeFinset := Finset.mem_coe.mp he₂
        dsimp only at heq
        simp only [he₁', he₂', ↓reduceDIte] at heq
        have hsym : Sym2.map leaf e₁ = Sym2.map leaf e₂ := by
          rw [← hf_eq e₁ he₁', ← hf_eq e₂ he₂', heq]
        exact Sym2.map.injective leaf.injective hsym
    have hncard : S_extra.card =
        (WeightedDigraph.nonSteinerExtraEdgeSet (bidirectedStar n) D).ncard := by
      rw [Set.ncard_eq_toFinset_card _ hcov'.2.2.2.1]
    exact hcard_le.trans (hncard ▸ hcov'.2.2.2.2)
  have hedge_sum : G'.edgeFinset.card + G'ᶜ.edgeFinset.card = m.choose 2 := by
    have hdisj : Disjoint G'.edgeFinset G'ᶜ.edgeFinset := by
      rw [Finset.disjoint_left]
      intro e he1 he2
      rw [SimpleGraph.mem_edgeFinset] at he1 he2
      induction e using Sym2.ind with
      | _ i j =>
        rw [SimpleGraph.mem_edgeSet, SimpleGraph.compl_adj] at he2
        exact he2.2 he1
    have hunion : G'.edgeFinset ∪ G'ᶜ.edgeFinset = (⊤ : SimpleGraph (Fin m)).edgeFinset := by
      ext e
      simp only [Finset.mem_union, SimpleGraph.mem_edgeFinset]
      induction e using Sym2.ind with
      | _ i j =>
        simp only [SimpleGraph.mem_edgeSet, SimpleGraph.compl_adj, SimpleGraph.top_adj]
        tauto
    rw [← Finset.card_union_of_disjoint hdisj, hunion,
      SimpleGraph.card_edgeFinset_top_eq_card_choose_two, Fintype.card_fin]
  -- Maximum clique size `ω` of `G'` (computed as the maximum over all cliques).
  let cliques : Finset (Finset (Fin m)) :=
    Finset.univ.filter fun s : Finset (Fin m) ↦ G'.IsClique (s : Set (Fin m))
  have hsing_mem : ({⟨0, by omega⟩} : Finset (Fin m)) ∈ cliques := by
    simp [cliques]
  have hcliques_ne : cliques.Nonempty := ⟨_, hsing_mem⟩
  let ω := cliques.sup Finset.card
  obtain ⟨s_max, hs_mem, hs_eq⟩ := Finset.exists_mem_eq_sup cliques hcliques_ne Finset.card
  have hs_clique : G'.IsClique (s_max : Set (Fin m)) := by
    simpa [cliques] using hs_mem
  have hω_pos : 1 ≤ ω := by
    have h1 : ({⟨0, by omega⟩} : Finset (Fin m)).card ≤ ω := Finset.le_sup hsing_mem
    simpa using h1
  have hcf : G'.CliqueFree (ω + 1) := by
    intro s hs
    have hs' : s ∈ cliques := by simp [cliques, hs.1]
    have hle : s.card ≤ ω := Finset.le_sup hs'
    have hcard := hs.2
    omega
  -- Every vertex in `s_max` maps injectively into `{0, 1}^g \ {0^g, 1^g}`.
  have hω_pow : ω + 2 ≤ 2 ^ g := by
    let T : Finset (Fin g → Bool) :=
      Finset.univ.filter fun f ↦ f ≠ (fun _ ↦ false) ∧ f ≠ (fun _ ↦ true)
    have hcard_s : s_max.card ≤ T.card := by
      refine Finset.card_le_card_of_injOn B ?_ ?_
      · intro i _
        rw [Finset.mem_coe, Finset.mem_filter]
        exact ⟨Finset.mem_univ _, hB_ne_false i, hB_ne_true i⟩
      · intro i hi j hj heq
        by_contra hne
        exact hB_ne_of_adj (hs_clique hi hj hne) heq
    have hcard_T : T.card + 2 = 2 ^ g := by
      have hne_ft : (fun _ : Fin g ↦ false) ≠ (fun _ : Fin g ↦ true) := by
        intro h
        have := congrFun h ⟨0, by omega⟩
        simp at this
      have hpair : ({(fun _ : Fin g ↦ false), (fun _ : Fin g ↦ true)} :
          Finset (Fin g → Bool)).card = 2 := Finset.card_pair hne_ft
      have hT_eq : T = Finset.univ \ {(fun _ : Fin g ↦ false), (fun _ : Fin g ↦ true)} := by
        ext f
        simp [T, Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
      rw [hT_eq, Finset.card_sdiff, Finset.inter_univ, Finset.card_univ,
        Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, hpair]
      have h2pow : 2 ≤ 2 ^ g := by
        calc 2 = 2 ^ 1 := by norm_num
          _ ≤ 2 ^ g := Nat.pow_le_pow_right (by norm_num) (by omega)
      omega
    rw [← hs_eq] at hcard_s
    omega
  -- Apply Turán's theorem to the `(ω + 1)`-clique-free graph `G'`.
  have hturan_nat : 2 * ω * G'.edgeFinset.card ≤ (ω - 1) * m ^ 2 := by
    have h1 := hcf.card_edgeFinset_le
    rw [Fintype.card_fin] at h1
    have h2 := SimpleGraph.mul_turanNumber_le (n := m) (r := ω)
    calc 2 * ω * G'.edgeFinset.card
        ≤ 2 * ω * SimpleGraph.turanNumber m ω := Nat.mul_le_mul_left _ h1
      _ ≤ (ω - 1) * m ^ 2 := h2
  have hQ_bound : m * (m - 1) ≤ 2 * G'.edgeFinset.card + 2 * μ := by
    have hchoose : 2 * m.choose 2 = m * (m - 1) := by
      rw [Nat.choose_two_right]
      exact Nat.mul_div_cancel' (Nat.even_mul_pred_self m).two_dvd
    omega
  have hm_real : (m : ℝ) = (n : ℝ) - 1 := by
    simp only [m]; rw [Nat.cast_sub (by omega : 1 ≤ n)]; simp
  have hden_pos : (0 : ℝ) < 2 * (μ : ℝ) + (m : ℝ) := by positivity
  have hω_lower : (m : ℝ) ^ 2 / (2 * (μ : ℝ) + (m : ℝ)) ≤ (ω : ℝ) := by
    rw [div_le_iff₀ hden_pos]
    have htR : 2 * (ω : ℝ) * (G'.edgeFinset.card : ℝ) ≤ ((ω : ℝ) - 1) * (m : ℝ) ^ 2 := by
      have hcast : ((2 * ω * G'.edgeFinset.card : ℕ) : ℝ) ≤ (((ω - 1) * m ^ 2 : ℕ) : ℝ) :=
        Nat.cast_le.mpr hturan_nat
      push_cast [Nat.cast_sub hω_pos] at hcast
      linarith
    have hQR : (m : ℝ) * ((m : ℝ) - 1) ≤ 2 * (G'.edgeFinset.card : ℝ) + 2 * (μ : ℝ) := by
      have hcast : ((m * (m - 1) : ℕ) : ℝ) ≤ ((2 * G'.edgeFinset.card + 2 * μ : ℕ) : ℝ) :=
        Nat.cast_le.mpr hQ_bound
      push_cast [Nat.cast_sub hm] at hcast
      linarith
    have hω_nonneg : (0 : ℝ) ≤ (ω : ℝ) := by positivity
    nlinarith
  have hpow_R : (m : ℝ) ^ 2 / (2 * (μ : ℝ) + (m : ℝ)) + 1 ≤ (2 : ℝ) ^ (g : ℝ) := by
    have h1 : (ω : ℝ) + 2 ≤ (2 : ℝ) ^ (g : ℝ) := by
      rw [Real.rpow_natCast]
      exact_mod_cast hω_pow
    linarith
  have hbound1 : Real.logb 2 (((n - 1 : ℝ) ^ 2) / (2 * (μ : ℝ) + (n - 1 : ℝ)) + 1) ≤ (g : ℝ) := by
    rw [← hm_real]
    have harg_pos : 0 < (m : ℝ) ^ 2 / (2 * (μ : ℝ) + (m : ℝ)) + 1 := by positivity
    calc Real.logb 2 ((m : ℝ) ^ 2 / (2 * (μ : ℝ) + (m : ℝ)) + 1)
        ≤ Real.logb 2 ((2 : ℝ) ^ (g : ℝ)) :=
          Real.logb_le_logb_of_le (by norm_num) harg_pos hpow_R
      _ = (g : ℝ) := by rw [Real.logb_rpow (by norm_num) (by norm_num)]
  refine ⟨hbound1, ?_⟩
  let y : ℝ := (n : ℝ) ^ 2 / ((μ : ℝ) + 1)
  have hy_pos : 0 < y := by positivity
  by_cases hL : Real.logb 2 y ≤ 8
  · have hgR : (2 : ℝ) ≤ (g : ℝ) := by exact_mod_cast hg_ge_two
    linarith
  · push Not at hL
    have hkey : (1 / 2 : ℝ) * Real.sqrt y ≤ (m : ℝ) ^ 2 / (2 * (μ : ℝ) + (m : ℝ)) + 1 := by
      have hm_ge_half : (n : ℝ) / 2 ≤ (m : ℝ) := by
        rw [hm_real]
        have hnR : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
        linarith
      by_cases hμm : 2 * (μ : ℝ) ≤ (m : ℝ)
      · have h1 : (m : ℝ) / 2 ≤ (m : ℝ) ^ 2 / (2 * (μ : ℝ) + (m : ℝ)) := by
          rw [div_le_div_iff₀ (by norm_num) hden_pos]
          nlinarith
        have h2 : Real.sqrt y ≤ (n : ℝ) := by
          rw [Real.sqrt_le_left (by positivity)]
          exact div_le_self (by positivity) (by linarith [Nat.cast_nonneg (α := ℝ) μ])
        have h3 : (n : ℝ) / 2 ≤ (m : ℝ) / 2 + 1 := by linarith [hm_ge_half]
        linarith
      · push Not at hμm
        have hden_le : 2 * (μ : ℝ) + (m : ℝ) ≤ 4 * ((μ : ℝ) + 1) := by linarith
        have h1 : y / 16 ≤ (m : ℝ) ^ 2 / (2 * (μ : ℝ) + (m : ℝ)) := by
          have hm2 : (n : ℝ) ^ 2 / 4 ≤ (m : ℝ) ^ 2 := by nlinarith
          have hμ1 : (0 : ℝ) < (μ : ℝ) + 1 := by positivity
          calc y / 16 = ((n : ℝ) ^ 2 / 4) / (4 * ((μ : ℝ) + 1)) := by
                dsimp [y]; field_simp; ring
            _ ≤ (m : ℝ) ^ 2 / (4 * ((μ : ℝ) + 1)) :=
                div_le_div_of_nonneg_right hm2 (by positivity)
            _ ≤ (m : ℝ) ^ 2 / (2 * (μ : ℝ) + (m : ℝ)) :=
                div_le_div_of_nonneg_left (by positivity) hden_pos hden_le
        have hsq : (1 / 2 : ℝ) * Real.sqrt y ≤ y / 16 + 1 := by
          have h0 : 0 ≤ (Real.sqrt y / 4 - 1) ^ 2 := sq_nonneg _
          have hsqy : Real.sqrt y ^ 2 = y := Real.sq_sqrt (le_of_lt hy_pos)
          nlinarith
        linarith
    have hlog_ge : (1 / 2 : ℝ) * Real.logb 2 y - 1 ≤ (g : ℝ) := by
      have hpos_lhs : 0 < (1 / 2 : ℝ) * Real.sqrt y := by positivity
      have hstep1 : Real.logb 2 ((1 / 2 : ℝ) * Real.sqrt y) ≤ (g : ℝ) := by
        calc Real.logb 2 ((1 / 2 : ℝ) * Real.sqrt y)
            ≤ Real.logb 2 ((m : ℝ) ^ 2 / (2 * (μ : ℝ) + (m : ℝ)) + 1) :=
              Real.logb_le_logb_of_le (by norm_num) hpos_lhs hkey
          _ ≤ (g : ℝ) := by rw [hm_real]; exact hbound1
      have hsimp : Real.logb 2 ((1 / 2 : ℝ) * Real.sqrt y) = (1 / 2 : ℝ) * Real.logb 2 y - 1 := by
        rw [Real.logb_mul (by norm_num) (ne_of_gt (Real.sqrt_pos.mpr hy_pos)),
          Real.sqrt_eq_rpow, Real.logb_rpow_eq_mul_logb_of_pos hy_pos]
        have hhalf : Real.logb 2 (1 / 2 : ℝ) = -1 := by
          rw [one_div, Real.logb_inv, Real.logb_self_eq_one (by norm_num)]
        rw [hhalf]; ring
      linarith
    linarith

end Papers.arxiv_2604_04186
