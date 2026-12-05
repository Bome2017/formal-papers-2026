module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Laura Bülte, Philip Mayer, Lars Müller,
   Petra Mutzel, "A Separator-based Algorithm for the Graph Edit Distance Problem",
   arXiv:2608.04583, https://arxiv.org/abs/2608.04583. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.GroupTheory.GeometricGroupTheory.GraphMinor
public import Papers.arxiv_2608_04583.Separator

import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Combinatorics.SimpleGraph.Metric
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Set.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Papers.arxiv_2608_04583.PlanarCycle

/-!
# Lipton–Tarjan Planar Separator Theorem (Wagner-Planar Graphs)

This module proves the Lipton–Tarjan Planar Separator Theorem (`thm:planar-separator`,
`main.tex:655-657`) unconditionally under standard Lean axioms for finite Wagner-planar graphs
(`SimpleGraph.IsWagnerPlanar`; the topological planarity bridge is in `PlanarTopology`):

1. **BFS spanning trees**: every finite connected graph rooted at `v₀` admits a spanning tree `T`
   in which every vertex `v` is joined to `v₀` by a path of length `G.dist v₀ v`, so every tree
   path `p_T(x, y)` has at most `G.dist v₀ x + G.dist v₀ y` non-root vertices.
2. **Exact level selection**: using AM–GM pigeonhole over BFS layers and Cauchy–Schwarz, we select
   cut layers `l₀, l₂` and contract `{v | dist ≤ l₀}` to a super-root, combining with
   `exists_balanced_fundamental_cycle` to obtain a `(2/3)`-separator of size at most
   `⌊2 * √2 * √n⌋₊`.

## Main definitions

* `Papers.arxiv_2608_04583.planarSepBound`: the Lipton–Tarjan separator bound
  `n ↦ ⌊2 * Real.sqrt 2 * Real.sqrt n⌋₊`.

## Main results

* `Papers.arxiv_2608_04583.exists_alphaSeparator_of_isWagnerPlanar`: every finite Wagner-planar
  graph has a `(2/3)`-separator of size at most `planarSepBound (Nat.card V)`.
* `Papers.arxiv_2608_04583.isAlphaBalancedSeparable_of_isWagnerPlanar`: every finite
  Wagner-planar graph is `(2/3, planarSepBound)`-balanced-separable.
* `Papers.arxiv_2608_04583.isClassAlphaBalancedSeparable_wagnerPlanar`: the class of finite
  Wagner-planar graphs is `(2/3, planarSepBound)`-balanced-separable.
-/

public section

namespace Papers.arxiv_2608_04583

open scoped BigOperators
open SimpleGraph

/-! ### 1. Lipton–Tarjan Bound Function and Elementary Algebra -/

/-- The Lipton–Tarjan planar separator size bound `⌊2√2 √n⌋`. -/
noncomputable def planarSepBound (n : ℕ) : ℕ :=
  Nat.floor (2 * Real.sqrt 2 * Real.sqrt (n : ℝ))

/-- Upper bound `(planarSepBound n : ℝ) ≤ 2 * √2 * √n`. -/
theorem planarSepBound_le (n : ℕ) :
    (planarSepBound n : ℝ) ≤ 2 * Real.sqrt 2 * Real.sqrt (n : ℝ) := by
  exact Nat.floor_le (by positivity)

/-- `planarSepBound` is monotone non-decreasing. -/
theorem planarSepBound_mono : Monotone planarSepBound := by
  intro a b hab
  simp only [planarSepBound]
  refine Nat.floor_mono ?_
  have hle : (a : ℝ) ≤ (b : ℝ) := Nat.cast_le.mpr hab
  gcongr

/-- For all `n ≤ 8`, `n ≤ planarSepBound n`. -/
private lemma le_planarSepBound_of_le_eight {n : ℕ} (hn : n ≤ 8) : n ≤ planarSepBound n := by
  rw [planarSepBound]
  refine Nat.le_floor ?_
  have hn_r : (n : ℝ) ≤ 8 := by exact_mod_cast hn
  have h0 : 0 ≤ (n : ℝ) := Nat.cast_nonneg n
  have hsq : (n : ℝ) ^ 2 ≤ (2 * Real.sqrt 2 * Real.sqrt (n : ℝ)) ^ 2 := by
    rw [mul_pow, mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), Real.sq_sqrt h0]
    nlinarith
  have hpos : 0 ≤ 2 * Real.sqrt 2 * Real.sqrt (n : ℝ) := by positivity
  nlinarith

/-- `2 * √k + 2 * √(n - k) ≤ 2 * √2 * √n` for all `k ≤ n`. -/
private lemma two_sqrt_add_le_two_sqrt_two {n k : ℕ} (hkn : k ≤ n) :
    2 * Real.sqrt (k : ℝ) + 2 * Real.sqrt ((n - k : ℕ) : ℝ) ≤
      2 * Real.sqrt 2 * Real.sqrt (n : ℝ) := by
  have hk0 : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
  have hnk0 : (0 : ℝ) ≤ ((n - k : ℕ) : ℝ) := Nat.cast_nonneg (n - k)
  have hn0 : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
  have hsum : (k : ℝ) + ((n - k : ℕ) : ℝ) = (n : ℝ) := by
    exact_mod_cast Nat.add_sub_of_le hkn
  have hsq : (Real.sqrt (k : ℝ) + Real.sqrt ((n - k : ℕ) : ℝ)) ^ 2 ≤
      (Real.sqrt 2 * Real.sqrt (n : ℝ)) ^ 2 := by
    have hdiff : 0 ≤ (Real.sqrt (k : ℝ) - Real.sqrt ((n - k : ℕ) : ℝ)) ^ 2 := sq_nonneg _
    rw [mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), Real.sq_sqrt hn0]
    have h1 : (Real.sqrt (k : ℝ)) ^ 2 = (k : ℝ) := Real.sq_sqrt hk0
    have h2 : (Real.sqrt ((n - k : ℕ) : ℝ)) ^ 2 = ((n - k : ℕ) : ℝ) := Real.sq_sqrt hnk0
    nlinarith
  have hpos : 0 ≤ Real.sqrt 2 * Real.sqrt (n : ℝ) := by positivity
  have hposL : 0 ≤ Real.sqrt (k : ℝ) + Real.sqrt ((n - k : ℕ) : ℝ) := by positivity
  have hle : Real.sqrt (k : ℝ) + Real.sqrt ((n - k : ℕ) : ℝ) ≤ Real.sqrt 2 * Real.sqrt (n : ℝ) := by
    nlinarith
  linarith

/-- Sum identity `∑ j : Fin (m + 1), 2 * j.1 = m * (m + 1)`. -/
private lemma sum_two_mul_fin (m : ℕ) :
    ∑ j : Fin (m + 1), 2 * j.1 = m * (m + 1) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last]
    rw [ih]
    ring

/-- AM–GM pigeonhole on BFS layer sizes: if `m = ⌊√k⌋ ≥ 1` and `∑ j : Fin (m + 1), f j ≤ k`,
then some `j : Fin (m + 1)` satisfies `f j + 2 * j < 2 * √k`. -/
private lemma exists_weighted_level_cut {k m : ℕ} (hm1 : 1 ≤ m)
    (hm_le : m * m ≤ k) (hm_lt : k < (m + 1) * (m + 1))
    (f : Fin (m + 1) → ℕ) (hsum : ∑ j : Fin (m + 1), f j ≤ k) :
    ∃ j : Fin (m + 1), (f j : ℝ) + 2 * (j.1 : ℝ) < 2 * Real.sqrt (k : ℝ) := by
  by_contra hall
  push Not at hall
  have hsum_r : ((m + 1 : ℕ) : ℝ) * (2 * Real.sqrt (k : ℝ)) ≤
      ∑ j : Fin (m + 1), ((f j : ℝ) + 2 * (j.1 : ℝ)) := by
    calc
      ((m + 1 : ℕ) : ℝ) * (2 * Real.sqrt (k : ℝ))
        = ∑ _j : Fin (m + 1), (2 * Real.sqrt (k : ℝ)) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      _ ≤ ∑ j : Fin (m + 1), ((f j : ℝ) + 2 * (j.1 : ℝ)) :=
          Finset.sum_le_sum (fun j _ ↦ hall j)
  have hsum_eval : ∑ j : Fin (m + 1), ((f j : ℝ) + 2 * (j.1 : ℝ)) ≤
      (k : ℝ) + (m : ℝ) * ((m : ℝ) + 1) := by
    rw [Finset.sum_add_distrib]
    have hf : (∑ j : Fin (m + 1), (f j : ℝ)) ≤ (k : ℝ) := by
      rw [← Nat.cast_sum]; exact_mod_cast hsum
    have hj : ∑ j : Fin (m + 1), 2 * (j.1 : ℝ) = (m : ℝ) * ((m : ℝ) + 1) := by
      have h1 : (∑ j : Fin (m + 1), (2 * j.1 : ℕ) : ℝ) = ((m * (m + 1) : ℕ) : ℝ) := by
        exact_mod_cast sum_two_mul_fin m
      push_cast at h1
      exact h1
    linarith
  have hm_r_le : (m : ℝ) ≤ Real.sqrt (k : ℝ) := by
    refine Real.le_sqrt_of_sq_le ?_
    rw [sq]
    exact_mod_cast hm_le
  have hm_r_lt : Real.sqrt (k : ℝ) < (m : ℝ) + 1 := by
    rw [Real.sqrt_lt' (by positivity)]
    rw [sq]
    exact_mod_cast hm_lt
  let δ : ℝ := (m : ℝ) + 1 - Real.sqrt (k : ℝ)
  have hδ_pos : 0 < δ := by dsimp only [δ]; linarith
  have hδ_le : δ ≤ 1 := by dsimp only [δ]; linarith
  have hδ_sq : δ ^ 2 ≤ 1 := by nlinarith
  have hm1_r : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm1
  have hid : ((m : ℝ) + 1) * (2 * Real.sqrt (k : ℝ)) - ((k : ℝ) + (m : ℝ) * ((m : ℝ) + 1)) =
      ((m : ℝ) + 1) - δ ^ 2 := by
    dsimp only [δ]
    have hsqk : (Real.sqrt (k : ℝ)) ^ 2 = (k : ℝ) := Real.sq_sqrt (Nat.cast_nonneg k)
    nlinarith
  have hcast : ((m + 1 : ℕ) : ℝ) = (m : ℝ) + 1 := by push_cast; ring
  rw [hcast] at hsum_r
  linarith

/-! ### 2. BFS Spanning Trees and Path Length Bounds -/

section BFSTree

/-- Every finite connected graph `G` rooted at `v₀` admits a BFS spanning tree `T ≤ G` in which
the unique path between any `x, y : V` has at most `G.dist v₀ x + G.dist v₀ y` vertices distinct
from `v₀`. -/
private lemma exists_bfs_spanning_tree {V : Type*} [Finite V] {G : SimpleGraph V}
    (hG : G.Connected) (v₀ : V) :
    ∃ T : SimpleGraph V, T ≤ G ∧ T.IsTree ∧
      ∀ (hT : T.IsTree) (x y : V),
        ({v : V | v ∈ ((hT.existsUnique_path y x).choose).support} \ {v₀}).ncard ≤
          G.dist v₀ x + G.dist v₀ y := by
  classical
  let _ : Fintype V := Fintype.ofFinite V
  have hdist_adj : ∀ {u w : V}, G.Adj u w → G.dist v₀ w ≤ G.dist v₀ u + 1 := by
    intro u w huw
    obtain ⟨p, hp⟩ := hG.exists_walk_length_eq_dist v₀ u
    have hle := G.dist_le (p.concat huw)
    rw [SimpleGraph.Walk.length_concat, hp] at hle
    exact hle
  have hparent_ex :
      ∀ v : {v : V // v ≠ v₀}, ∃ u : V, G.Adj v.1 u ∧ G.dist v₀ u + 1 = G.dist v₀ v.1 := by
    rintro ⟨v, hne⟩
    obtain ⟨p, hp⟩ := hG.exists_walk_length_eq_dist v₀ v
    have hp_pos : 1 ≤ p.length := by
      by_contra h0
      have hlen0 : p.length = 0 := by omega
      cases p with
      | nil => exact hne rfl
      | cons _ _ => simp at hlen0
    cases hrev : p.reverse with
    | nil =>
      have : p.reverse.length = 0 := by rw [hrev]; rfl
      rw [SimpleGraph.Walk.length_reverse] at this; omega
    | @cons _ u _ hvu q =>
      have hq_len : q.length + 1 = G.dist v₀ v := by
        have h1 : (SimpleGraph.Walk.cons hvu q).length = p.length := by
          rw [← hrev, SimpleGraph.Walk.length_reverse]
        rw [SimpleGraph.Walk.length_cons] at h1
        omega
      have hdu_le : G.dist v₀ u ≤ q.length := by
        simpa [SimpleGraph.Walk.length_reverse] using G.dist_le q.reverse
      have hdv_le : G.dist v₀ v ≤ G.dist v₀ u + 1 := hdist_adj hvu.symm
      exact ⟨u, hvu, by dsimp only; omega⟩
  let parent : {v : V // v ≠ v₀} → V := fun v ↦ (hparent_ex v).choose
  have hparent_adj : ∀ v : {v : V // v ≠ v₀}, G.Adj v.1 (parent v) :=
    fun v ↦ (hparent_ex v).choose_spec.1
  have hparent_dist : ∀ v : {v : V // v ≠ v₀}, G.dist v₀ (parent v) + 1 = G.dist v₀ v.1 :=
    fun v ↦ (hparent_ex v).choose_spec.2
  let T : SimpleGraph V :=
    { Adj := fun x y ↦ (∃ hx : x ≠ v₀, parent ⟨x, hx⟩ = y) ∨ (∃ hy : y ≠ v₀, parent ⟨y, hy⟩ = x)
      symm := ⟨fun _ _ h ↦ h.symm⟩
      loopless := ⟨fun x h ↦ by
        rcases h with ⟨hx, hEq⟩ | ⟨hx, hEq⟩
        · exact (hparent_adj ⟨x, hx⟩).ne hEq.symm
        · exact (hparent_adj ⟨x, hx⟩).ne hEq.symm⟩ }
  have hTG : T ≤ G := by
    intro x y hxy
    rcases hxy with ⟨hx, rfl⟩ | ⟨hy, rfl⟩
    · exact hparent_adj ⟨x, hx⟩
    · exact (hparent_adj ⟨y, hy⟩).symm
  have htoRoot : ∀ (d : ℕ) (v : V), G.dist v₀ v = d →
      ∃ p : T.Walk v v₀, p.length = d := by
    intro d
    induction d with
    | zero =>
      intro v hv
      have hEq : v = v₀ := by
        rcases (G.dist_eq_zero_iff_eq_or_not_reachable.mp hv) with h | h
        · exact h.symm
        · exact (h (hG v₀ v)).elim
      subst hEq
      exact ⟨.nil, rfl⟩
    | succ d ih =>
      intro v hv
      have hne : v ≠ v₀ := fun hEq ↦ by subst hEq; simp at hv
      have hdp : G.dist v₀ (parent ⟨v, hne⟩) = d := by
        have h1 := hparent_dist ⟨v, hne⟩
        dsimp only at h1
        omega
      obtain ⟨q, hq⟩ := ih (parent ⟨v, hne⟩) hdp
      exact ⟨SimpleGraph.Walk.cons (Or.inl ⟨hne, rfl⟩) q, by simp [hq]⟩
  have hT_conn : T.Connected := by
    rw [SimpleGraph.connected_iff]
    refine ⟨fun x y ↦ ?_, ⟨v₀⟩⟩
    obtain ⟨px, _⟩ := htoRoot (G.dist v₀ x) x rfl
    obtain ⟨py, _⟩ := htoRoot (G.dist v₀ y) y rfl
    exact ⟨px.append py.reverse⟩
  have hT_acyc : T.IsAcyclic := by
    intro a c hc
    let S : Finset V := c.support.toFinset
    have hSne : S.Nonempty := ⟨a, List.mem_toFinset.mpr c.start_mem_support⟩
    obtain ⟨yMax, hyMax_S, hyMax_max⟩ :=
      Finset.exists_max_image S (fun y ↦ G.dist v₀ y) hSne
    have hyMax_supp : yMax ∈ c.support := List.mem_toFinset.mp hyMax_S
    let c' := c.rotate yMax hyMax_supp
    have hc'_cyc : c'.IsCycle := (SimpleGraph.Walk.isCycle_rotate hyMax_supp).mpr hc
    have h3 : 3 ≤ c'.length := hc'_cyc.three_le_length
    cases hc1 : c' with
    | nil => rw [hc1] at h3; simp at h3
    | @cons _ n₁ _ hyn₁ rest =>
      cases hrev : c'.reverse with
      | nil => exact (hc'_cyc.reverse.ne_nil hrev).elim
      | @cons _ n₂ _ hyn₂ rest' =>
        have hn₁_mem : n₁ ∈ S := List.mem_toFinset.mpr
          ((SimpleGraph.Walk.mem_support_rotate_iff c yMax hyMax_supp).mp
            (by
              change n₁ ∈ c'.support
              rw [hc1]
              exact List.mem_cons_of_mem _ rest.start_mem_support))
        have hn₂_mem : n₂ ∈ S := List.mem_toFinset.mpr
          ((SimpleGraph.Walk.mem_support_rotate_iff c yMax hyMax_supp).mp
            (by
              have h2 : n₂ ∈ c'.reverse.support := by
                rw [hrev]; exact List.mem_cons_of_mem _ rest'.start_mem_support
              rwa [SimpleGraph.Walk.support_reverse, List.mem_reverse] at h2))
        have hn12 : n₁ ≠ n₂ := by
          intro hEq; subst hEq
          have htail_nd : (SimpleGraph.Walk.cons hyn₁ rest).support.tail.Nodup :=
            hc1 ▸ hc'_cyc.support_nodup
          have hrev_eq : c'.reverse = rest.reverse.concat hyn₁.symm := by
            rw [hc1, SimpleGraph.Walk.reverse_cons, ← SimpleGraph.Walk.concat_eq_append]
          have hrest_len : 2 ≤ rest.length := by
            rw [hc1, SimpleGraph.Walk.length_cons] at h3; omega
          cases hrr : rest.reverse with
          | nil => rw [← SimpleGraph.Walk.length_reverse, hrr] at hrest_len; simp at hrest_len
          | @cons _ p₂ _ hp₂ t₂ =>
            have hp₂_eq : p₂ = n₁ := by
              have h1 : (SimpleGraph.Walk.cons hyn₂ rest').snd =
                  ((SimpleGraph.Walk.cons hp₂ t₂).concat hyn₁.symm).snd := by
                rw [← hrev, hrev_eq, hrr]
              simpa [SimpleGraph.Walk.concat_eq_append, SimpleGraph.Walk.cons_append,
                SimpleGraph.Walk.snd] using h1.symm
            subst hp₂_eq
            have hnd_rev : rest.reverse.support.Nodup := by
              rw [SimpleGraph.Walk.support_reverse, List.nodup_reverse]
              exact htail_nd
            rw [hrr, SimpleGraph.Walk.support_cons, List.nodup_cons] at hnd_rev
            have ht₂_ne : t₂ ≠ .nil := by
              intro hnil; subst hnil
              have : rest.reverse.length = 1 := by rw [hrr]; rfl
              rw [SimpleGraph.Walk.length_reverse] at this; omega
            cases ht₂ : t₂ with
            | nil => exact ht₂_ne ht₂
            | @cons _ z _ _ t₃ =>
              have hnd2 := hnd_rev.2
              rw [ht₂, SimpleGraph.Walk.support_cons, List.nodup_cons] at hnd2
              exact hnd2.1 t₃.end_mem_support
        have hpar : ∀ {z : V}, T.Adj yMax z → G.dist v₀ z ≤ G.dist v₀ yMax →
            ∃ hy : yMax ≠ v₀, parent ⟨yMax, hy⟩ = z := by
          intro z hadj hle
          rcases hadj with ⟨hy, hEq⟩ | ⟨hz, hEq⟩
          · exact ⟨hy, hEq⟩
          · have hdp := hparent_dist ⟨z, hz⟩
            dsimp only at hdp
            rw [hEq] at hdp
            omega
        obtain ⟨hy1, h1⟩ := hpar hyn₁ (hyMax_max n₁ hn₁_mem)
        obtain ⟨_, h2⟩ := hpar hyn₂ (hyMax_max n₂ hn₂_mem)
        exact hn12 (h1.symm.trans h2)
  have hT : T.IsTree := ⟨hT_conn, hT_acyc⟩
  refine ⟨T, hTG, hT, fun hT' x y ↦ ?_⟩
  obtain ⟨px, hpx⟩ := htoRoot (G.dist v₀ x) x rfl
  obtain ⟨py, hpy⟩ := htoRoot (G.dist v₀ y) y rfl
  let w : T.Walk y x := py.append px.reverse
  have hp_eq : (hT'.existsUnique_path y x).choose = w.toPath.1 :=
    ((hT'.existsUnique_path y x).choose_spec.2 w.toPath.1 w.toPath.2).symm
  have hsub : {v : V | v ∈ ((hT'.existsUnique_path y x).choose).support} \ {v₀} ⊆
      ({v : V | v ∈ py.support} \ {v₀}) ∪ ({v : V | v ∈ px.support} \ {v₀}) := by
    rintro v ⟨hv, hne⟩
    rw [hp_eq] at hv
    have hvw : v ∈ w.support := SimpleGraph.Walk.support_toPath_subset_support w hv
    rw [SimpleGraph.Walk.support_append, List.mem_append] at hvw
    rcases hvw with h1 | h2
    · exact Or.inl ⟨h1, hne⟩
    · have h2' : v ∈ px.reverse.support := List.mem_of_mem_tail h2
      rw [SimpleGraph.Walk.support_reverse, List.mem_reverse] at h2'
      exact Or.inr ⟨h2', hne⟩
  have hwalk_card : ∀ {u : V} (p : T.Walk u v₀),
      ({v : V | v ∈ p.support} \ {v₀}).ncard ≤ p.length := by
    intro u p
    have hmem : v₀ ∈ p.support.toFinset := List.mem_toFinset.mpr p.end_mem_support
    have heq : ({v : V | v ∈ p.support} \ {v₀}) = (p.support.toFinset.erase v₀ : Set V) := by
      ext v; simp [and_comm]
    rw [heq, Set.ncard_coe_finset, Finset.card_erase_of_mem hmem]
    have hle : p.support.toFinset.card ≤ p.support.length := List.toFinset_card_le _
    rw [SimpleGraph.Walk.length_support] at hle
    omega
  calc
    ({v : V | v ∈ ((hT'.existsUnique_path y x).choose).support} \ {v₀}).ncard
      ≤ (({v : V | v ∈ py.support} \ {v₀}) ∪ ({v : V | v ∈ px.support} \ {v₀})).ncard :=
        Set.ncard_le_ncard hsub (Set.toFinite _)
    _ ≤ ({v : V | v ∈ py.support} \ {v₀}).ncard + ({v : V | v ∈ px.support} \ {v₀}).ncard :=
        Set.ncard_union_le _ _
    _ ≤ py.length + px.length := Nat.add_le_add (hwalk_card py) (hwalk_card px)
    _ = G.dist v₀ x + G.dist v₀ y := by omega

end BFSTree

/-! ### 3. Lipton–Tarjan Theorem for Wagner-Planar Graphs -/

section WagnerPlanarSeparator

/-- Super-root contraction of a connected graph `G` contracting `{u | G.dist v₀ u ≤ l₀}` into
`none : Option M` where `M = {v | l₀ < G.dist v₀ v ∧ G.dist v₀ v < l₂}`. -/
private def contractBelow {V : Type*} (G : SimpleGraph V) (v₀ : V) (l₀ l₂ : ℕ) :
    SimpleGraph (Option {v : V // l₀ < G.dist v₀ v ∧ G.dist v₀ v < l₂}) where
  Adj a b :=
    match a, b with
    | none, none => False
    | none, some x => ∃ u : V, G.dist v₀ u ≤ l₀ ∧ G.Adj u x.1
    | some x, none => ∃ u : V, G.dist v₀ u ≤ l₀ ∧ G.Adj x.1 u
    | some x, some y => G.Adj x.1 y.1
  symm := ⟨fun a b h ↦ by
    cases a <;> cases b
    · exact h
    · rcases h with ⟨u, hu, hadj⟩; exact ⟨u, hu, hadj.symm⟩
    · rcases h with ⟨u, hu, hadj⟩; exact ⟨u, hu, hadj.symm⟩
    · exact h.symm⟩
  loopless := ⟨fun a h ↦ by
    cases a
    · exact h
    · exact G.loopless.irrefl _ h⟩

/-- The super-root contraction `contractBelow G v₀ l₀ l₂` is a minor of `G`. -/
private lemma contractBelow_isMinor {V : Type*} {G : SimpleGraph V}
    (hG : G.Connected) (v₀ : V) (l₀ l₂ : ℕ) :
    IsMinor (contractBelow G v₀ l₀ l₂) G := by
  classical
  let M : Set V := {v : V | l₀ < G.dist v₀ v ∧ G.dist v₀ v < l₂}
  let B₀ : Set V := {u : V | G.dist v₀ u ≤ l₀}
  let B : Option M → Set V
    | none => B₀
    | some x => {x.1}
  have hv₀_B₀ : v₀ ∈ B₀ := by change G.dist v₀ v₀ ≤ l₀; simp
  refine (isMinor_iff _ _).mpr ⟨B, (isMinorModel_iff _ _ _).mpr ⟨?_, ?_, ?_, ?_⟩⟩
  · rintro (_ | x)
    · exact ⟨v₀, hv₀_B₀⟩
    · exact ⟨x.1, rfl⟩
  · rintro (_ | x)
    · rw [SimpleGraph.connected_iff]
      refine ⟨?_, ⟨⟨v₀, hv₀_B₀⟩⟩⟩
      have hreach : ∀ u : B₀, (G.induce B₀).Reachable ⟨v₀, hv₀_B₀⟩ u := by
        rintro ⟨u, hu⟩
        obtain ⟨p, hp⟩ := hG.exists_walk_length_eq_dist v₀ u
        have hsub : ∀ z ∈ p.support, z ∈ B₀ := by
          intro z hz
          have htake := SimpleGraph.Walk.take_spec p hz
          have hlen_le : (p.takeUntil z hz).length ≤ p.length := by
            have := congrArg SimpleGraph.Walk.length htake
            rw [SimpleGraph.Walk.length_append] at this
            omega
          exact (G.dist_le (p.takeUntil z hz)).trans (hlen_le.trans (hp.le.trans hu))
        exact ⟨p.induce B₀ hsub⟩
      exact fun a b ↦ (hreach a).symm.trans (hreach b)
    · rw [SimpleGraph.connected_iff]
      refine ⟨fun a b ↦ ?_, ⟨⟨x.1, rfl⟩⟩⟩
      have : a = b := Subtype.ext ((Set.mem_singleton_iff.mp a.2).trans
        (Set.mem_singleton_iff.mp b.2).symm)
      rw [this]
  · rintro (_ | x) (_ | y) hne
    · exact (hne rfl).elim
    · rw [Set.disjoint_singleton_right]; intro h; exact absurd h (not_le.mpr y.2.1)
    · rw [Set.disjoint_singleton_left]; intro h; exact absurd h (not_le.mpr x.2.1)
    · rw [Set.disjoint_singleton]
      exact fun hEq ↦ hne (congrArg some (Subtype.ext hEq))
  · rintro (_ | x) (_ | y) hadj
    · exact hadj.elim
    · rcases hadj with ⟨u, hu, hux⟩; exact ⟨u, hu, y.1, rfl, hux⟩
    · rcases hadj with ⟨u, hu, hxu⟩; exact ⟨x.1, rfl, u, hu, hxu⟩
    · exact ⟨x.1, rfl, y.1, rfl, hadj⟩

/-- Every vertex `some x` in `contractBelow G v₀ l₀ l₂` is reachable from `none` in at most
`G.dist v₀ x.1 - l₀` steps (hence `contractBelow` is connected of radius `< l₂ - l₀`). -/
private lemma contractBelow_connected_and_dist {V : Type*} {G : SimpleGraph V}
    (hG : G.Connected) (v₀ : V) (l₀ l₂ : ℕ) :
    (contractBelow G v₀ l₀ l₂).Connected ∧
      ∀ x : {v : V // l₀ < G.dist v₀ v ∧ G.dist v₀ v < l₂},
        (contractBelow G v₀ l₀ l₂).dist none (some x) ≤ G.dist v₀ x.1 - l₀ := by
  classical
  have hwalk : ∀ (d : ℕ) (x : {v : V // l₀ < G.dist v₀ v ∧ G.dist v₀ v < l₂}),
      G.dist v₀ x.1 - l₀ = d →
      ∃ p : (contractBelow G v₀ l₀ l₂).Walk none (some x), p.length ≤ d := by
    intro d
    induction d with
    | zero => intro x hx; have := x.2.1; omega
    | succ d ih =>
      rintro ⟨x, hx1, hx2⟩ hx
      obtain ⟨p, hp⟩ := hG.exists_walk_length_eq_dist v₀ x
      have hpos : 1 ≤ p.length := by omega
      cases hrev : p.reverse with
      | nil =>
        have : p.reverse.length = 0 := by rw [hrev]; rfl
        rw [SimpleGraph.Walk.length_reverse] at this; omega
      | @cons _ u _ hxu q =>
        have hdu_le : G.dist v₀ u ≤ G.dist v₀ x - 1 := by
          have h1 : (SimpleGraph.Walk.cons hxu q).length = p.length := by
            rw [← hrev, SimpleGraph.Walk.length_reverse]
          rw [SimpleGraph.Walk.length_cons] at h1
          have h2 : G.dist v₀ u ≤ q.length := by
            simpa [SimpleGraph.Walk.length_reverse] using G.dist_le q.reverse
          omega
        have hdx_le : G.dist v₀ x ≤ G.dist v₀ u + 1 := by
          obtain ⟨pu, hpu⟩ := hG.exists_walk_length_eq_dist v₀ u
          have := G.dist_le (pu.concat hxu.symm)
          rw [SimpleGraph.Walk.length_concat, hpu] at this
          exact this
        have hdu_eq : G.dist v₀ u = G.dist v₀ x - 1 := by omega
        by_cases hu_low : G.dist v₀ u ≤ l₀
        · have hadj : (contractBelow G v₀ l₀ l₂).Adj none (some ⟨x, hx1, hx2⟩) :=
            ⟨u, hu_low, hxu.symm⟩
          exact ⟨SimpleGraph.Walk.cons hadj .nil, by simp⟩
        · have huM : l₀ < G.dist v₀ u ∧ G.dist v₀ u < l₂ := by omega
          obtain ⟨q', hq'⟩ := ih ⟨u, huM⟩ (by dsimp only at hx ⊢; omega)
          have hadj : (contractBelow G v₀ l₀ l₂).Adj (some ⟨u, huM⟩) (some ⟨x, hx1, hx2⟩) :=
            hxu.symm
          exact ⟨q'.concat hadj, by rw [SimpleGraph.Walk.length_concat]; omega⟩
  have hconn : (contractBelow G v₀ l₀ l₂).Connected := by
    rw [SimpleGraph.connected_iff]
    refine ⟨?_, ⟨none⟩⟩
    have hto : ∀ a : Option {v : V // l₀ < G.dist v₀ v ∧ G.dist v₀ v < l₂},
        (contractBelow G v₀ l₀ l₂).Reachable none a := by
      rintro (_ | x)
      · exact SimpleGraph.Reachable.refl none
      · obtain ⟨p, _⟩ := hwalk (G.dist v₀ x.1 - l₀) x rfl
        exact ⟨p⟩
    exact fun a b ↦ (hto a).symm.trans (hto b)
  refine ⟨hconn, fun x ↦ ?_⟩
  obtain ⟨p, hp⟩ := hwalk (G.dist v₀ x.1 - l₀) x rfl
  exact ((contractBelow G v₀ l₀ l₂).dist_le p).trans hp

/-- Connected case of Lipton–Tarjan's Planar Separator Theorem (`n ≥ 9`). -/
private lemma exists_alphaSeparator_of_isWagnerPlanar_connected {V : Type*} [Fintype V]
    {G : SimpleGraph V} (hconn : G.Connected) (hW : G.IsWagnerPlanar) (hn9 : 9 ≤ Fintype.card V) :
    ∃ S : Set V, IsAlphaSeparator G (2 / 3) S ∧ S.ncard ≤ planarSepBound (Nat.card V) := by
  classical
  let n : ℕ := Fintype.card V
  have hn_eq : Nat.card V = n := Nat.card_eq_fintype_card
  obtain ⟨v₀⟩ := hconn.nonempty
  let L : ℕ → Set V := fun d ↦ {v : V | G.dist v₀ v = d}
  have hdist_adj : ∀ {u w : V}, G.Adj u w →
      G.dist v₀ w ≤ G.dist v₀ u + 1 ∧ G.dist v₀ u ≤ G.dist v₀ w + 1 := by
    intro u w huw
    constructor
    · obtain ⟨p, hp⟩ := hconn.exists_walk_length_eq_dist v₀ u
      have := G.dist_le (p.concat huw)
      rw [SimpleGraph.Walk.length_concat, hp] at this; exact this
    · obtain ⟨p, hp⟩ := hconn.exists_walk_length_eq_dist v₀ w
      have := G.dist_le (p.concat huw.symm)
      rw [SimpleGraph.Walk.length_concat, hp] at this; exact this
  -- Choose the smallest BFS level `l₁` where `{v | dist ≤ l₁}` has `> n/2` vertices.
  let P_l : ℕ → Prop := fun d ↦ n < 2 * ({v : V | G.dist v₀ v ≤ d}).ncard
  have hP_ex : ∃ d : ℕ, P_l d := by
    refine ⟨n, ?_⟩
    have hall : {v : V | G.dist v₀ v ≤ n} = Set.univ := by
      ext v; simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]
      obtain ⟨p, hp⟩ := hconn.exists_walk_length_eq_dist v₀ v
      have hpath := p.toPath
      have hlen : hpath.1.length ≤ n := by
        have hle := hpath.2.support_nodup.length_le_card
        rw [SimpleGraph.Walk.length_support] at hle; omega
      exact (G.dist_le hpath.1).trans hlen
    change n < 2 * ({v : V | G.dist v₀ v ≤ n}).ncard
    rw [hall, Set.ncard_univ, hn_eq]; omega
  let l₁ : ℕ := Nat.find hP_ex
  have hl₁_spec : n < 2 * ({v : V | G.dist v₀ v ≤ l₁}).ncard := Nat.find_spec hP_ex
  have hl₁_min : ∀ d < l₁, 2 * ({v : V | G.dist v₀ v ≤ d}).ncard ≤ n := fun d hd ↦
    Nat.le_of_not_lt (Nat.find_min hP_ex hd)
  let Kset : Set V := {v : V | G.dist v₀ v ≤ l₁}
  let k : ℕ := Kset.ncard
  have hk_gt : n < 2 * k := hl₁_spec
  have hk_le_n : k ≤ n := by
    simpa [Set.ncard_univ, hn_eq] using Set.ncard_le_ncard (Set.subset_univ Kset) (Set.toFinite _)
  have hk5 : 5 ≤ k := by omega
  let n' : ℕ := n - k
  have hKcompl_card : Ksetᶜ.ncard = n' := by
    have h := Set.ncard_add_ncard_compl Kset
    rw [hn_eq] at h
    omega
  -- Disjointness and sum helper for BFS levels `L d`.
  have hL_sum_le : ∀ {r : ℕ} (idx : Fin r → ℕ) (S : Set V),
      Function.Injective idx → (∀ j, L (idx j) ⊆ S) →
      ∑ j : Fin r, (L (idx j)).ncard ≤ S.ncard := by
    intro r idx S hinj hsub
    have hdisj : ((Finset.univ : Finset (Fin r)) : Set (Fin r)).PairwiseDisjoint
        (fun j ↦ L (idx j)) := by
      intro i _ j _ hij
      change Disjoint (L (idx i)) (L (idx j))
      rw [Set.disjoint_left]
      intro v h1 h2
      exact hij (hinj (h1.symm.trans h2))
    have hunion : (⋃ j ∈ (Finset.univ : Finset (Fin r)), L (idx j)).ncard =
        ∑ j : Fin r, (L (idx j)).ncard := by
      have hcard : ∀ (s : Finset (Fin r)),
          (s : Set (Fin r)).PairwiseDisjoint (fun j ↦ L (idx j)) →
          (⋃ j ∈ s, L (idx j)).ncard = ∑ j ∈ s, (L (idx j)).ncard := by
        intro s
        induction s using Finset.induction_on with
        | empty => intro _; simp
        | @insert a s ha ih =>
          intro hd
          rw [Finset.set_biUnion_insert, Finset.sum_insert ha]
          have hda : Disjoint (L (idx a)) (⋃ b ∈ s, L (idx b)) := by
            rw [Set.disjoint_iUnion₂_right]
            intro b hb
            exact hd (Finset.mem_coe.mpr (Finset.mem_insert_self a s))
              (Finset.mem_coe.mpr (Finset.mem_insert_of_mem hb)) (fun h ↦ ha (h ▸ hb))
          rw [Set.ncard_union_eq hda (Set.toFinite _) (Set.toFinite _)]
          congr 1
          exact ih (hd.subset (fun x hx ↦ Finset.mem_coe.mpr
            (Finset.mem_insert_of_mem (Finset.mem_coe.mp hx))))
      exact hcard Finset.univ hdisj
    rw [← hunion]
    refine Set.ncard_le_ncard ?_ (Set.toFinite _)
    rintro v hv
    rcases Set.mem_iUnion₂.mp hv with ⟨j, _, hvj⟩
    exact hsub j hvj
  -- Choose upper cut level `l₂ > l₁` with `|L l₂| + 2 * (l₂ - l₁ - 1) ≤ 2 * √n'`.
  have hex_l₂ : ∃ l₂ : ℕ, l₁ < l₂ ∧
      ((L l₂).ncard : ℝ) + 2 * ((l₂ - l₁ - 1 : ℕ) : ℝ) ≤ 2 * Real.sqrt (n' : ℝ) := by
    by_cases hn'0 : n' = 0
    · refine ⟨l₁ + 1, Nat.lt_succ_self l₁, ?_⟩
      have hKce : Ksetᶜ = ∅ := (Set.ncard_eq_zero (Set.toFinite _)).mp (hKcompl_card.trans hn'0)
      have hLe : L (l₁ + 1) = ∅ := by
        ext v; simp only [Set.mem_empty_iff_false, iff_false]
        intro hv
        have hv' : G.dist v₀ v = l₁ + 1 := hv
        have : v ∈ Ksetᶜ := by change ¬ G.dist v₀ v ≤ l₁; omega
        rw [hKce] at this; exact this
      rw [hLe, Set.ncard_empty]
      simp [hn'0]
    · have hn'1 : 1 ≤ n' := by omega
      let m' := Nat.sqrt n'
      have hm'1 : 1 ≤ m' := Nat.le_sqrt.mpr (by omega)
      have hm'_le : m' * m' ≤ n' := Nat.sqrt_le n'
      have hm'_lt : n' < (m' + 1) * (m' + 1) := Nat.lt_succ_sqrt n'
      have hsum : ∑ j : Fin (m' + 1), (L (l₁ + 1 + j.1)).ncard ≤ n' := by
        rw [← hKcompl_card]
        refine hL_sum_le (fun j : Fin (m' + 1) ↦ l₁ + 1 + j.1) Ksetᶜ
          (fun a b h ↦ Fin.ext (by dsimp only at h; omega)) (fun j v hv ↦ ?_)
        change ¬ G.dist v₀ v ≤ l₁; change G.dist v₀ v = l₁ + 1 + j.1 at hv; omega
      obtain ⟨j, hj⟩ := exists_weighted_level_cut hm'1 hm'_le hm'_lt
        (fun j ↦ (L (l₁ + 1 + j.1)).ncard) hsum
      refine ⟨l₁ + 1 + j.1, by omega, ?_⟩
      have hsub : l₁ + 1 + j.1 - l₁ - 1 = j.1 := by omega
      rw [hsub]
      exact hj.le
  obtain ⟨l₂, hl₁_lt_l₂, hl₂_bound⟩ := hex_l₂
  let D : Set V := {v : V | l₂ < G.dist v₀ v}
  have hD_le : (D.ncard : ℝ) ≤ (2 / 3 : ℝ) * (Nat.card V : ℝ) := by
    have hD_sub : D ⊆ Ksetᶜ := fun v hv ↦ by
      change ¬ G.dist v₀ v ≤ l₁; change l₂ < G.dist v₀ v at hv; omega
    have h1 : D.ncard ≤ n' := (Set.ncard_le_ncard hD_sub (Set.toFinite _)).trans hKcompl_card.le
    have h1r : (D.ncard : ℝ) ≤ (n' : ℝ) := by exact_mod_cast h1
    have hnr : (n' : ℝ) + (k : ℝ) = (n : ℝ) := by exact_mod_cast Nat.sub_add_cancel hk_le_n
    have hkr : (n : ℝ) < 2 * (k : ℝ) := by exact_mod_cast hk_gt
    rw [hn_eq]; linarith
  -- Now split into Case A (`l₁ < Nat.sqrt k`) and Case B (`Nat.sqrt k ≤ l₁`).
  let m : ℕ := Nat.sqrt k
  have hm1 : 1 ≤ m := Nat.le_sqrt.mpr (by omega)
  have hm_le : m * m ≤ k := Nat.sqrt_le k
  have hm_lt : k < (m + 1) * (m + 1) := Nat.lt_succ_sqrt k
  by_cases hcaseA : l₁ < m
  · -- CASE A: No lower cut needed; `M = {v | dist < l₂}`, `S ⊆ L l₂ ∪ C_M`.
    let M : Set V := {v : V | G.dist v₀ v < l₂}
    by_cases hM_small : (M.ncard : ℝ) ≤ (2 / 3 : ℝ) * (Nat.card V : ℝ)
    · -- Even `S = L l₂` already works!
      refine ⟨L l₂, ?_, ?_⟩
      · let P : Fin 2 → Set V := fun i ↦ if i = 0 then M else D
        refine isAlphaSeparator_two_thirds_of_parts_le P ?_ ?_ ?_ ?_
        · intro i j hij
          fin_cases i <;> fin_cases j
          · exact (hij rfl).elim
          · rw [Set.disjoint_left]; intro v h1 h2
            change G.dist v₀ v < l₂ at h1; change l₂ < G.dist v₀ v at h2; omega
          · rw [Set.disjoint_left]; intro v h1 h2
            change l₂ < G.dist v₀ v at h1; change G.dist v₀ v < l₂ at h2; omega
          · exact (hij rfl).elim
        · ext v; simp only [Set.mem_iUnion, Set.mem_compl_iff, P, L, M, D, Set.mem_ofPred_eq]
          constructor
          · rintro ⟨i, hi⟩; fin_cases i <;> simp at hi <;> omega
          · intro hne
            rcases lt_or_gt_of_ne hne with hlt | hgt
            · exact ⟨0, by simpa using hlt⟩
            · exact ⟨1, by simpa using hgt⟩
        · intro i j hij u v hu hv hadj
          have hd := hdist_adj hadj
          fin_cases i <;> fin_cases j
          · exact (hij rfl).elim
          · change G.dist v₀ u < l₂ at hu; change l₂ < G.dist v₀ v at hv; omega
          · change l₂ < G.dist v₀ u at hu; change G.dist v₀ v < l₂ at hv; omega
          · exact (hij rfl).elim
        · intro i; fin_cases i
          · simpa [P] using hM_small
          · simpa [P] using hD_le
      · rw [hn_eq, planarSepBound]
        refine Nat.le_floor ?_
        have h0 : 0 ≤ 2 * ((l₂ - l₁ - 1 : ℕ) : ℝ) := by positivity
        have h1 : ((L l₂).ncard : ℝ) ≤ 2 * Real.sqrt (n' : ℝ) := by linarith
        have h2 : 0 ≤ 2 * Real.sqrt (k : ℝ) := by positivity
        have h3 := two_sqrt_add_le_two_sqrt_two hk_le_n
        linarith
    · -- `|M| > 2n/3 ≥ 6 ≥ 3`: apply fundamental cycle to `G.induce M` rooted at `v₀`!
      have hv₀_M : v₀ ∈ M := by change G.dist v₀ v₀ < l₂; simp; omega
      have hM_conn : (G.induce M).Connected := by
        rw [SimpleGraph.connected_iff]
        refine ⟨?_, ⟨⟨v₀, hv₀_M⟩⟩⟩
        have hto : ∀ x : M, (G.induce M).Reachable ⟨v₀, hv₀_M⟩ x := by
          rintro ⟨x, hx⟩
          obtain ⟨p, hp⟩ := hconn.exists_walk_length_eq_dist v₀ x
          have hsub : ∀ z ∈ p.support, z ∈ M := by
            intro z hz
            have htake := SimpleGraph.Walk.take_spec p hz
            have hlen : (p.takeUntil z hz).length ≤ p.length := by
              have := congrArg SimpleGraph.Walk.length htake
              rw [SimpleGraph.Walk.length_append] at this; omega
            exact (G.dist_le (p.takeUntil z hz)).trans_lt (hlen.trans_lt (hp.symm ▸ hx))
          exact ⟨p.induce M hsub⟩
        exact fun a b ↦ (hto a).symm.trans (hto b)
      have hM_dist : ∀ x : M, (G.induce M).dist ⟨v₀, hv₀_M⟩ x ≤ l₂ - 1 := by
        rintro ⟨x, hx⟩
        obtain ⟨p, hp⟩ := hconn.exists_walk_length_eq_dist v₀ x
        have hsub : ∀ z ∈ p.support, z ∈ M := by
          intro z hz
          have htake := SimpleGraph.Walk.take_spec p hz
          have hlen : (p.takeUntil z hz).length ≤ p.length := by
            have := congrArg SimpleGraph.Walk.length htake
            rw [SimpleGraph.Walk.length_append] at this; omega
          exact (G.dist_le (p.takeUntil z hz)).trans_lt (hlen.trans_lt (hp.symm ▸ hx))
        have hle := (G.induce M).dist_le (p.induce M hsub)
        rw [SimpleGraph.Walk.length_induce, hp] at hle
        change G.dist v₀ x < l₂ at hx
        omega
      have hM_minor : IsMinor (G.induce M) G :=
        SimpleGraph.IsMinor.of_injective_of_adj Subtype.val_injective (fun _ _ h ↦ h)
      have hM_W : (G.induce M).IsWagnerPlanar := hW.of_isMinor hM_minor
      have hM_card3 : 3 ≤ Nat.card M := by
        have hgt : (2 / 3 : ℝ) * (n : ℝ) < (M.ncard : ℝ) := by rw [← hn_eq]; linarith
        have h9r : (9 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn9
        have hM_nat : 3 ≤ M.ncard := by
          have : (3 : ℝ) ≤ (M.ncard : ℝ) := by linarith
          exact_mod_cast this
        rwa [Set.ncard_eq_toFinset_card', Set.toFinset_card, ← Nat.card_eq_fintype_card] at hM_nat
      obtain ⟨T, hTM, hT, hT_bound⟩ := exists_bfs_spanning_tree hM_conn ⟨v₀, hv₀_M⟩
      have hwt_sum : ∑ _ : M, (1 : ℕ) = Nat.card M := by
        rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_one, Nat.card_eq_fintype_card]
      obtain ⟨x, y, V₁', V₂', hdisj', hunion', hno', h1', h2'⟩ :=
        exists_balanced_fundamental_cycle hM_card3 hM_W hTM hT (fun _ ↦ 1) (fun _ ↦ le_rfl)
          (by rw [hwt_sum]; exact hM_card3)
      let pT := (hT.existsUnique_path y x).choose
      let C_M : Set V := Subtype.val '' {z : M | z ∈ pT.support}
      let A_M : Set V := Subtype.val '' V₁'
      let B_M : Set V := Subtype.val '' V₂'
      let S : Set V := L l₂ ∪ C_M
      have hCM_card : C_M.ncard ≤ 2 * (l₂ - 1) + 1 := by
        rw [Set.ncard_image_of_injective _ Subtype.val_injective]
        have hsplit : {z : M | z ∈ pT.support} ⊆
            ({z : M | z ∈ pT.support} \ {⟨v₀, hv₀_M⟩}) ∪ {⟨v₀, hv₀_M⟩} := by
          intro z hz; by_cases hEq : z = ⟨v₀, hv₀_M⟩
          · exact Or.inr hEq
          · exact Or.inl ⟨hz, hEq⟩
        have h1 := (Set.ncard_le_ncard hsplit (Set.toFinite _)).trans (Set.ncard_union_le _ _)
        rw [Set.ncard_singleton] at h1
        have h2 := hT_bound hT x y
        change ({z : M | z ∈ pT.support} \ {⟨v₀, hv₀_M⟩}).ncard ≤ _ at h2
        have hx := hM_dist x
        have hy := hM_dist y
        omega
      have hS_bound : S.ncard ≤ planarSepBound (Nat.card V) := by
        rw [hn_eq, planarSepBound]
        refine Nat.le_floor ?_
        have hle1 : S.ncard ≤ (L l₂).ncard + C_M.ncard := Set.ncard_union_le _ _
        have hle2 : (S.ncard : ℝ) ≤ ((L l₂).ncard : ℝ) + (C_M.ncard : ℝ) := by exact_mod_cast hle1
        have hCM_r : (C_M.ncard : ℝ) ≤ (2 * (l₁ : ℝ) + 1) + 2 * ((l₂ - l₁ - 1 : ℕ) : ℝ) := by
          have hnat : C_M.ncard ≤ (2 * l₁ + 1) + 2 * (l₂ - l₁ - 1) := by omega
          exact_mod_cast hnat
        have hl₁_r : 2 * (l₁ : ℝ) + 1 ≤ 2 * Real.sqrt (k : ℝ) := by
          have hm_r : (m : ℝ) ≤ Real.sqrt (k : ℝ) := by
            refine Real.le_sqrt_of_sq_le ?_; rw [sq]; exact_mod_cast hm_le
          have hl₁_m : (l₁ : ℝ) + 1 ≤ (m : ℝ) := by exact_mod_cast hcaseA
          linarith
        have hcs := two_sqrt_add_le_two_sqrt_two hk_le_n
        linarith
      have hM_le_n : Nat.card M ≤ n := by
        rw [← hn_eq, Nat.card_coe_set_eq]
        simpa [Set.ncard_univ] using Set.ncard_le_ncard (Set.subset_univ M) (Set.toFinite _)
      have hA_le : (A_M.ncard : ℝ) ≤ (2 / 3 : ℝ) * (Nat.card V : ℝ) := by
        rw [Set.ncard_image_of_injective _ Subtype.val_injective]
        rw [setWeight_const_one, hwt_sum] at h1'
        have h1r : (3 : ℝ) * (V₁'.ncard : ℝ) ≤ 2 * (Nat.card M : ℝ) := by exact_mod_cast h1'
        have hMn : (Nat.card M : ℝ) ≤ (Nat.card V : ℝ) := by rw [hn_eq]; exact_mod_cast hM_le_n
        linarith
      have hB_le : (B_M.ncard : ℝ) ≤ (2 / 3 : ℝ) * (Nat.card V : ℝ) := by
        rw [Set.ncard_image_of_injective _ Subtype.val_injective]
        rw [setWeight_const_one, hwt_sum] at h2'
        have h2r : (3 : ℝ) * (V₂'.ncard : ℝ) ≤ 2 * (Nat.card M : ℝ) := by exact_mod_cast h2'
        have hMn : (Nat.card M : ℝ) ≤ (Nat.card V : ℝ) := by rw [hn_eq]; exact_mod_cast hM_le_n
        linarith
      let P : Fin 3 → Set V
        | 0 => A_M
        | 1 => B_M
        | 2 => D
      refine ⟨S, isAlphaSeparator_two_thirds_of_parts_le P ?_ ?_ ?_ ?_, hS_bound⟩
      · intro i j hij
        have hAB : Disjoint A_M B_M :=
          Set.disjoint_image_of_injective Subtype.val_injective hdisj'
        have hMD : Disjoint M D := Set.disjoint_left.mpr fun v h1 h2 ↦ by
          change G.dist v₀ v < l₂ at h1; change l₂ < G.dist v₀ v at h2; omega
        have hAD : Disjoint A_M D := hMD.mono_left (fun _ ⟨z, _, h⟩ ↦ h ▸ z.2)
        have hBD : Disjoint B_M D := hMD.mono_left (fun _ ⟨z, _, h⟩ ↦ h ▸ z.2)
        fin_cases i <;> fin_cases j
        all_goals first
          | exact (hij rfl).elim | exact hAB | exact hAB.symm
          | exact hAD | exact hAD.symm | exact hBD | exact hBD.symm
      · ext v
        simp only [Set.mem_iUnion, Set.mem_compl_iff, S, Set.mem_union]
        constructor
        · rintro ⟨i, hi⟩
          fin_cases i
          · rcases hi with ⟨z, hz1, rfl⟩
            rintro (hL | ⟨w, hw, hEq⟩)
            · change G.dist v₀ z.1 = l₂ at hL; have := z.2; change G.dist v₀ z.1 < l₂ at this; omega
            · have hzw : z = w := Subtype.ext hEq.symm
              subst hzw
              have hmem : z ∈ V₁' ∪ V₂' := Or.inl hz1
              rw [hunion'] at hmem; exact hmem hw
          · rcases hi with ⟨z, hz2, rfl⟩
            rintro (hL | ⟨w, hw, hEq⟩)
            · change G.dist v₀ z.1 = l₂ at hL; have := z.2; change G.dist v₀ z.1 < l₂ at this; omega
            · have hzw : z = w := Subtype.ext hEq.symm
              subst hzw
              have hmem : z ∈ V₁' ∪ V₂' := Or.inr hz2
              rw [hunion'] at hmem; exact hmem hw
          · rintro (hL | ⟨w, _, rfl⟩)
            · change G.dist v₀ v = l₂ at hL; change l₂ < G.dist v₀ v at hi; omega
            · have := w.2; change G.dist v₀ w.1 < l₂ at this; change l₂ < G.dist v₀ w.1 at hi; omega
        · intro hvS
          push Not at hvS
          rcases lt_or_gt_of_ne hvS.1 with hlt | hgt
          · have hvM : v ∈ M := hlt
            have hnotp : ⟨v, hvM⟩ ∉ pT.support := fun hmem ↦ hvS.2 ⟨⟨v, hvM⟩, hmem, rfl⟩
            have hmem : ⟨v, hvM⟩ ∈ V₁' ∪ V₂' := by rw [hunion']; exact hnotp
            rcases hmem with h1 | h2
            · exact ⟨0, ⟨⟨v, hvM⟩, h1, rfl⟩⟩
            · exact ⟨1, ⟨⟨v, hvM⟩, h2, rfl⟩⟩
          · exact ⟨2, hgt⟩
      · intro i j hij u v hu hv hadj
        have hd := hdist_adj hadj
        have hMD_no : ∀ ⦃a b : V⦄, a ∈ M → b ∈ D → ¬ G.Adj a b := fun a b ha hb h ↦ by
          have := hdist_adj h
          change G.dist v₀ a < l₂ at ha; change l₂ < G.dist v₀ b at hb; omega
        fin_cases i <;> fin_cases j
        · exact (hij rfl).elim
        · rcases hu with ⟨a, ha, rfl⟩; rcases hv with ⟨b, hb, rfl⟩
          exact hno' ha hb hadj
        · rcases hu with ⟨a, _, rfl⟩; exact hMD_no a.2 hv hadj
        · rcases hu with ⟨a, ha, rfl⟩; rcases hv with ⟨b, hb, rfl⟩
          exact hno' hb ha hadj.symm
        · exact (hij rfl).elim
        · rcases hu with ⟨a, _, rfl⟩; exact hMD_no a.2 hv hadj
        · rcases hv with ⟨b, _, rfl⟩; exact hMD_no b.2 hu hadj.symm
        · rcases hv with ⟨b, _, rfl⟩; exact hMD_no b.2 hu hadj.symm
        · exact (hij rfl).elim
      · intro i; fin_cases i
        · exact hA_le
        · exact hB_le
        · exact hD_le
  · -- CASE B (`m ≤ l₁`): choose lower cut `l₀ ≤ l₁` with `|L l₀| + 2 * (l₁ - l₀) < 2 * √k`!
    push Not at hcaseA
    have hsum_low : ∑ j : Fin (m + 1), (L (l₁ - j.1)).ncard ≤ k := by
      refine hL_sum_le (fun j : Fin (m + 1) ↦ l₁ - j.1) Kset
        (fun a b h ↦ Fin.ext (by dsimp only at h; have := a.2; have := b.2; omega))
        (fun j v hv ↦ ?_)
      change G.dist v₀ v ≤ l₁; change G.dist v₀ v = l₁ - j.1 at hv; omega
    obtain ⟨j₀, hj₀⟩ := exists_weighted_level_cut hm1 hm_le hm_lt
      (fun j ↦ (L (l₁ - j.1)).ncard) hsum_low
    let l₀ : ℕ := l₁ - j₀.1
    have hl₀_le_l₁ : l₀ ≤ l₁ := Nat.sub_le _ _
    have hl₀_bound : ((L l₀).ncard : ℝ) + 2 * ((l₁ - l₀ : ℕ) : ℝ) < 2 * Real.sqrt (k : ℝ) := by
      have hsub : l₁ - l₀ = j₀.1 := by have := j₀.2; omega
      rw [hsub]; exact hj₀
    let U : Set V := {v : V | G.dist v₀ v < l₀}
    let M : Set V := {v : V | l₀ < G.dist v₀ v ∧ G.dist v₀ v < l₂}
    have hU_le : (U.ncard : ℝ) ≤ (2 / 3 : ℝ) * (Nat.card V : ℝ) := by
      have hU2 : 2 * U.ncard ≤ n := by
        by_cases hl₀0 : l₀ = 0
        · have hUe : U = ∅ := by ext v; simp [U, hl₀0]
          rw [hUe, Set.ncard_empty]; omega
        · have hsub : U ⊆ {v : V | G.dist v₀ v ≤ l₀ - 1} := fun v hv ↦ by
            change G.dist v₀ v ≤ l₀ - 1; change G.dist v₀ v < l₀ at hv; omega
          have h1 := Set.ncard_le_ncard hsub (Set.toFinite _)
          have h2 := hl₁_min (l₀ - 1) (by omega)
          omega
      have hU2r : 2 * (U.ncard : ℝ) ≤ (n : ℝ) := by exact_mod_cast hU2
      rw [hn_eq]; linarith
    by_cases hM_small : (M.ncard : ℝ) ≤ (2 / 3 : ℝ) * (Nat.card V : ℝ)
    · -- `S = L l₀ ∪ L l₂` already separates `U`, `M`, `D`!
      let S : Set V := L l₀ ∪ L l₂
      let P : Fin 3 → Set V
        | 0 => U
        | 1 => M
        | 2 => D
      refine ⟨S, isAlphaSeparator_two_thirds_of_parts_le P ?_ ?_ ?_ ?_, ?_⟩
      · intro i j hij
        fin_cases i <;> fin_cases j
        all_goals first
          | exact (hij rfl).elim
          | (rw [Set.disjoint_left]; intro v h1 h2;
             dsimp only [P, U, M, D] at h1 h2; simp only [Set.mem_ofPred_eq] at h1 h2; omega)
      · ext v
        simp only [Set.mem_iUnion, Set.mem_compl_iff, S, Set.mem_union, L, Set.mem_ofPred_eq]
        constructor
        · rintro ⟨i, hi⟩
          fin_cases i <;>
            (dsimp only [P, U, M, D] at hi; simp only [Set.mem_ofPred_eq] at hi; omega)
        · intro hne
          push Not at hne
          rcases lt_or_gt_of_ne hne.1 with hlt0 | hgt0
          · exact ⟨0, hlt0⟩
          · rcases lt_or_gt_of_ne hne.2 with hlt2 | hgt2
            · exact ⟨1, ⟨hgt0, hlt2⟩⟩
            · exact ⟨2, hgt2⟩
      · intro i j hij u v hu hv hadj
        have hd := hdist_adj hadj
        fin_cases i <;> fin_cases j
        all_goals first
          | exact (hij rfl).elim
          | (dsimp only [P, U, M, D] at hu hv; simp only [Set.mem_ofPred_eq] at hu hv; omega)
      · intro i; fin_cases i
        · exact hU_le
        · exact hM_small
        · exact hD_le
      · rw [hn_eq, planarSepBound]
        refine Nat.le_floor ?_
        have h1 : (S.ncard : ℝ) ≤ ((L l₀).ncard : ℝ) + ((L l₂).ncard : ℝ) := by
          exact_mod_cast Set.ncard_union_le (L l₀) (L l₂)
        have h0a : 0 ≤ 2 * ((l₁ - l₀ : ℕ) : ℝ) := by positivity
        have h0b : 0 ≤ 2 * ((l₂ - l₁ - 1 : ℕ) : ℝ) := by positivity
        have hcs := two_sqrt_add_le_two_sqrt_two hk_le_n
        linarith
    · -- `|M| > 2n/3 ≥ 6`: contract `{u | dist ≤ l₀}` into `none : Option M`!
      let G' := contractBelow G v₀ l₀ l₂
      have hG'_minor : IsMinor G' G := contractBelow_isMinor hconn v₀ l₀ l₂
      have hG'_W : G'.IsWagnerPlanar := hW.of_isMinor hG'_minor
      obtain ⟨hG'_conn, hG'_dist⟩ := contractBelow_connected_and_dist hconn v₀ l₀ l₂
      have hM_card6 : 6 ≤ Nat.card M := by
        have hgt : (2 / 3 : ℝ) * (n : ℝ) < (M.ncard : ℝ) := by rw [← hn_eq]; linarith
        have h9r : (9 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn9
        have h6 : 6 ≤ M.ncard := by
          have : (6 : ℝ) ≤ (M.ncard : ℝ) := by linarith
          exact_mod_cast this
        rwa [Set.ncard_eq_toFinset_card', Set.toFinset_card, ← Nat.card_eq_fintype_card] at h6
      have hOpt_card3 : 3 ≤ Nat.card (Option M) := by
        rw [Nat.card_eq_fintype_card, Fintype.card_option, ← Nat.card_eq_fintype_card]; omega
      obtain ⟨T', hT'G', hT', hT'_bound⟩ := exists_bfs_spanning_tree hG'_conn none
      let wt : Option M → ℕ
        | none => 0
        | some _ => 1
      have hwt1 : ∀ z, wt z ≤ 1 := fun z ↦ by cases z <;> simp [wt]
      have hwt_sum : ∑ z : Option M, wt z = Nat.card M := by
        rw [Fintype.sum_option]
        simp [wt, Nat.card_eq_fintype_card]
      obtain ⟨x, y, V₁', V₂', hdisj', hunion', hno', h1', h2'⟩ :=
        exists_balanced_fundamental_cycle hOpt_card3 hG'_W hT'G' hT' wt hwt1
          (by rw [hwt_sum]; omega)
      let pT := (hT'.existsUnique_path y x).choose
      let C_M : Set V := {v : V | ∃ hv : v ∈ M, (some ⟨v, hv⟩ : Option M) ∈ pT.support}
      let A_M : Set V := {v : V | ∃ hv : v ∈ M, (some ⟨v, hv⟩ : Option M) ∈ V₁'}
      let B_M : Set V := {v : V | ∃ hv : v ∈ M, (some ⟨v, hv⟩ : Option M) ∈ V₂'}
      let S : Set V := L l₀ ∪ L l₂ ∪ C_M
      have hdist_le : ∀ z : Option M, G'.dist none z ≤ l₂ - l₀ - 1 := by
        rintro (_ | w)
        · simp
        · exact (hG'_dist w).trans (by have := w.2.1; have := w.2.2; omega)
      have hCM_card : C_M.ncard ≤ 2 * (l₂ - l₀ - 1) := by
        let φ : M → Option M := some
        have hsub : φ '' {w : M | some w ∈ pT.support} ⊆
            {z : Option M | z ∈ pT.support} \ {none} := by
          rintro _ ⟨w, hw, rfl⟩; exact ⟨hw, by simp⟩
        have hCM_eq : C_M = Subtype.val '' {w : M | some w ∈ pT.support} := by
          ext v; simp [C_M]
        rw [hCM_eq, Set.ncard_image_of_injective _ Subtype.val_injective,
          ← Set.ncard_image_of_injective _ (Option.some_injective M)]
        calc
          (Option.some '' {w : M | some w ∈ pT.support}).ncard
            ≤ ({z : Option M | z ∈ pT.support} \ {none}).ncard :=
              Set.ncard_le_ncard hsub (Set.toFinite _)
          _ ≤ G'.dist none x + G'.dist none y := hT'_bound hT' x y
          _ ≤ (l₂ - l₀ - 1) + (l₂ - l₀ - 1) := Nat.add_le_add (hdist_le x) (hdist_le y)
          _ = 2 * (l₂ - l₀ - 1) := by omega
      have hS_bound : S.ncard ≤ planarSepBound (Nat.card V) := by
        rw [hn_eq, planarSepBound]
        refine Nat.le_floor ?_
        have h1 : S.ncard ≤ (L l₀).ncard + (L l₂).ncard + C_M.ncard :=
          (Set.ncard_union_le _ _).trans (Nat.add_le_add_right (Set.ncard_union_le _ _) _)
        have hsplit_len : l₂ - l₀ - 1 = (l₁ - l₀) + (l₂ - l₁ - 1) := by omega
        have h2 : S.ncard ≤ ((L l₀).ncard + 2 * (l₁ - l₀)) +
            ((L l₂).ncard + 2 * (l₂ - l₁ - 1)) := by omega
        have h2r : (S.ncard : ℝ) ≤ (((L l₀).ncard : ℝ) + 2 * ((l₁ - l₀ : ℕ) : ℝ)) +
            (((L l₂).ncard : ℝ) + 2 * ((l₂ - l₁ - 1 : ℕ) : ℝ)) := by exact_mod_cast h2
        have hcs := two_sqrt_add_le_two_sqrt_two hk_le_n
        linarith
      have hM_le_n : Nat.card M ≤ n := by
        rw [← hn_eq, Nat.card_coe_set_eq]
        simpa [Set.ncard_univ] using Set.ncard_le_ncard (Set.subset_univ M) (Set.toFinite _)
      have hwt_eq_card : ∀ (W' : Set (Option M)),
          setWeight wt W' = ({v : V | ∃ hv : v ∈ M, (some ⟨v, hv⟩ : Option M) ∈ W'}).ncard := by
        intro W'
        have hwt_ind :
            wt = fun z ↦ if z ∈ Set.range (Option.some : M → Option M) then 1 else 0 := by
          ext z; cases z <;> simp [wt]
        rw [hwt_ind, setWeight_indicator]
        have hEq : {v : V | ∃ hv : v ∈ M, (some ⟨v, hv⟩ : Option M) ∈ W'} =
            Subtype.val '' {w : M | some w ∈ W'} := by ext v; simp
        rw [hEq, Set.ncard_image_of_injective _ Subtype.val_injective,
          ← Set.ncard_image_of_injective _ (Option.some_injective M)]
        congr 1; ext z; cases z <;> simp
      have hA_le : (A_M.ncard : ℝ) ≤ (2 / 3 : ℝ) * (Nat.card V : ℝ) := by
        rw [hwt_eq_card, hwt_sum] at h1'
        have h1r : (3 : ℝ) * (A_M.ncard : ℝ) ≤ 2 * (Nat.card M : ℝ) := by exact_mod_cast h1'
        have hMn : (Nat.card M : ℝ) ≤ (Nat.card V : ℝ) := by rw [hn_eq]; exact_mod_cast hM_le_n
        linarith
      have hB_le : (B_M.ncard : ℝ) ≤ (2 / 3 : ℝ) * (Nat.card V : ℝ) := by
        rw [hwt_eq_card, hwt_sum] at h2'
        have h2r : (3 : ℝ) * (B_M.ncard : ℝ) ≤ 2 * (Nat.card M : ℝ) := by exact_mod_cast h2'
        have hMn : (Nat.card M : ℝ) ≤ (Nat.card V : ℝ) := by rw [hn_eq]; exact_mod_cast hM_le_n
        linarith
      let P : Fin 4 → Set V
        | 0 => U
        | 1 => A_M
        | 2 => B_M
        | 3 => D
      refine ⟨S, isAlphaSeparator_two_thirds_of_parts_le P ?_ ?_ ?_ ?_, hS_bound⟩
      · intro i j hij
        have hUM : Disjoint U M := Set.disjoint_left.mpr fun v h1 h2 ↦ by
          change G.dist v₀ v < l₀ at h1; change l₀ < G.dist v₀ v ∧ _ at h2; omega
        have hMD : Disjoint M D := Set.disjoint_left.mpr fun v h1 h2 ↦ by
          change _ ∧ G.dist v₀ v < l₂ at h1; change l₂ < G.dist v₀ v at h2; omega
        have hUD : Disjoint U D := Set.disjoint_left.mpr fun v h1 h2 ↦ by
          change G.dist v₀ v < l₀ at h1; change l₂ < G.dist v₀ v at h2; omega
        have hAB : Disjoint A_M B_M := Set.disjoint_left.mpr fun v ⟨hv1, h1⟩ ⟨_, h2⟩ ↦
          Set.disjoint_left.mp hdisj' h1 h2
        have hAM_sub : A_M ⊆ M := fun _ ⟨h, _⟩ ↦ h
        have hBM_sub : B_M ⊆ M := fun _ ⟨h, _⟩ ↦ h
        fin_cases i <;> fin_cases j
        all_goals first
          | exact (hij rfl).elim | exact hUM.mono_right hAM_sub
          | exact (hUM.mono_right hAM_sub).symm
          | exact hUM.mono_right hBM_sub | exact (hUM.mono_right hBM_sub).symm
          | exact hUD | exact hUD.symm | exact hAB | exact hAB.symm
          | exact hMD.mono_left hAM_sub | exact (hMD.mono_left hAM_sub).symm
          | exact hMD.mono_left hBM_sub | exact (hMD.mono_left hBM_sub).symm
      · ext v
        simp only [Set.mem_iUnion, Set.mem_compl_iff, S, Set.mem_union]
        constructor
        · rintro ⟨i, hi⟩
          fin_cases i
          · rintro ((h0 | h2) | ⟨hM, _⟩)
            · change G.dist v₀ v < l₀ at hi; change G.dist v₀ v = l₀ at h0; omega
            · change G.dist v₀ v < l₀ at hi; change G.dist v₀ v = l₂ at h2; omega
            · change G.dist v₀ v < l₀ at hi; change l₀ < G.dist v₀ v ∧ _ at hM; omega
          · rcases hi with ⟨hM, h1⟩
            rintro ((h0 | h2) | ⟨_, hp⟩)
            · change G.dist v₀ v = l₀ at h0; change l₀ < G.dist v₀ v ∧ _ at hM; omega
            · change G.dist v₀ v = l₂ at h2; change _ ∧ G.dist v₀ v < l₂ at hM; omega
            · have hm : (some ⟨v, hM⟩ : Option M) ∈ V₁' ∪ V₂' := Or.inl h1
              rw [hunion'] at hm; exact hm hp
          · rcases hi with ⟨hM, h2⟩
            rintro ((h0 | h2') | ⟨_, hp⟩)
            · change G.dist v₀ v = l₀ at h0; change l₀ < G.dist v₀ v ∧ _ at hM; omega
            · change G.dist v₀ v = l₂ at h2'; change _ ∧ G.dist v₀ v < l₂ at hM; omega
            · have hm : (some ⟨v, hM⟩ : Option M) ∈ V₁' ∪ V₂' := Or.inr h2
              rw [hunion'] at hm; exact hm hp
          · rintro ((h0 | h2) | ⟨hM, _⟩)
            · change l₂ < G.dist v₀ v at hi; change G.dist v₀ v = l₀ at h0; omega
            · change l₂ < G.dist v₀ v at hi; change G.dist v₀ v = l₂ at h2; omega
            · change l₂ < G.dist v₀ v at hi; change _ ∧ G.dist v₀ v < l₂ at hM; omega
        · intro hvS
          push Not at hvS
          rcases lt_or_gt_of_ne hvS.1.1 with hlt0 | hgt0
          · exact ⟨0, hlt0⟩
          · rcases lt_or_gt_of_ne hvS.1.2 with hlt2 | hgt2
            · have hvM : v ∈ M := ⟨hgt0, hlt2⟩
              have hnotp : (some ⟨v, hvM⟩ : Option M) ∉ pT.support := fun hm ↦ hvS.2 ⟨hvM, hm⟩
              have hmem : (some ⟨v, hvM⟩ : Option M) ∈ V₁' ∪ V₂' := by rw [hunion']; exact hnotp
              rcases hmem with h1 | h2
              · exact ⟨1, ⟨hvM, h1⟩⟩
              · exact ⟨2, ⟨hvM, h2⟩⟩
            · exact ⟨3, hgt2⟩
      · intro i j hij u v hu hv hadj
        have hd := hdist_adj hadj
        have hUM_no : ∀ ⦃a b : V⦄, a ∈ U → b ∈ M → ¬ G.Adj a b := fun a b ha hb h ↦ by
          have := hdist_adj h
          change G.dist v₀ a < l₀ at ha; change l₀ < G.dist v₀ b ∧ _ at hb; omega
        have hMD_no : ∀ ⦃a b : V⦄, a ∈ M → b ∈ D → ¬ G.Adj a b := fun a b ha hb h ↦ by
          have := hdist_adj h
          change _ ∧ G.dist v₀ a < l₂ at ha; change l₂ < G.dist v₀ b at hb; omega
        have hUD_no : ∀ ⦃a b : V⦄, a ∈ U → b ∈ D → ¬ G.Adj a b := fun a b ha hb h ↦ by
          have := hdist_adj h
          change G.dist v₀ a < l₀ at ha; change l₂ < G.dist v₀ b at hb; omega
        fin_cases i <;> fin_cases j
        · exact (hij rfl).elim
        · exact hUM_no hu hv.1 hadj
        · exact hUM_no hu hv.1 hadj
        · exact hUD_no hu hv hadj
        · exact hUM_no hv hu.1 hadj.symm
        · exact (hij rfl).elim
        · exact hno' hu.2 hv.2 hadj
        · exact hMD_no hu.1 hv hadj
        · exact hUM_no hv hu.1 hadj.symm
        · exact hno' hv.2 hu.2 hadj.symm
        · exact (hij rfl).elim
        · exact hMD_no hu.1 hv hadj
        · exact hUD_no hv hu hadj.symm
        · exact hMD_no hv.1 hu hadj.symm
        · exact hMD_no hv.1 hu hadj.symm
        · exact (hij rfl).elim
      · intro i; fin_cases i
        · exact hU_le
        · exact hA_le
        · exact hB_le
        · exact hD_le

/-- **Lipton–Tarjan Planar Separator Theorem (Wagner-planar version)**: every finite Wagner-planar
graph on `n` vertices admits a `(2/3)`-separator of size at most `⌊2√2 √n⌋`. -/
theorem exists_alphaSeparator_of_isWagnerPlanar {V : Type*} [Finite V] {G : SimpleGraph V}
    (hW : G.IsWagnerPlanar) :
    ∃ S : Set V, IsAlphaSeparator G (2 / 3) S ∧ S.ncard ≤ planarSepBound (Nat.card V) := by
  classical
  let _ : Fintype V := Fintype.ofFinite V
  let n : ℕ := Nat.card V
  by_cases hn8 : n ≤ 8
  · refine ⟨Set.univ, isAlphaSeparator_of_partition (V₁ := ∅) (V₂ := ∅)
      ⟨Set.disjoint_empty _, by simp, fun _ _ h _ ↦ h.elim⟩
      (by simp) (by simp), ?_⟩
    rw [Set.ncard_univ]
    exact le_planarSepBound_of_le_eight hn8
  · by_cases hall : ∀ C : G.ConnectedComponent,
        (C.supp.ncard : ℝ) ≤ (2 / 3 : ℝ) * (n : ℝ)
    · refine ⟨∅, ?_, by simp⟩
      let P : G.ConnectedComponent → Set V := fun C ↦ C.supp
      refine isAlphaSeparator_two_thirds_of_parts_le P ?_ ?_ ?_ hall
      · intro C₁ C₂ hne
        rw [Set.disjoint_left]
        intro v h1 h2
        rw [SimpleGraph.ConnectedComponent.mem_supp_iff] at h1 h2
        exact hne (h1.symm.trans h2)
      · ext v
        simp only [Set.mem_iUnion, Set.mem_compl_iff, Set.mem_empty_iff_false,
          not_false_eq_true, iff_true, P]
        exact ⟨G.connectedComponentMk v, rfl⟩
      · intro C₁ C₂ hne u v hu hv hadj
        rw [SimpleGraph.ConnectedComponent.mem_supp_iff] at hu hv
        exact hne (hu.symm.trans ((SimpleGraph.ConnectedComponent.eq.mpr hadj.reachable).trans hv))
    · push Not at hall
      obtain ⟨C₀, hC₀_gt⟩ := hall
      have hC₀_conn : (G.induce C₀.supp).Connected :=
        (SimpleGraph.ConnectedComponent.maximal_connected_induce_supp C₀).prop
      have hC₀_W : (G.induce C₀.supp).IsWagnerPlanar :=
        hW.of_isMinor
          (SimpleGraph.IsMinor.of_injective_of_adj Subtype.val_injective (fun _ _ h ↦ h))
      have hC₀_le_n : Nat.card C₀.supp ≤ n := by
        rw [Nat.card_coe_set_eq]
        have h := Set.ncard_le_ncard (Set.subset_univ C₀.supp) (Set.toFinite _)
        rwa [Set.ncard_univ] at h
      obtain ⟨S_C, hS_C, hS_C_card⟩ :
          ∃ S_C : Set C₀.supp, IsAlphaSeparator (G.induce C₀.supp) (2 / 3) S_C ∧
            S_C.ncard ≤ planarSepBound (Nat.card C₀.supp) := by
        by_cases hC8 : Fintype.card C₀.supp ≤ 8
        · refine ⟨Set.univ, isAlphaSeparator_of_partition (V₁ := ∅) (V₂ := ∅)
            ⟨Set.disjoint_empty _, by simp, fun _ _ h _ ↦ h.elim⟩
            (by simp) (by simp), ?_⟩
          rw [Set.ncard_univ, Nat.card_eq_fintype_card]
          exact le_planarSepBound_of_le_eight hC8
        · exact exists_alphaSeparator_of_isWagnerPlanar_connected hC₀_conn hC₀_W (by omega)
      obtain ⟨A_C, B_C, ⟨hAB_disj, hAB_u, hAB_no⟩, hA_le, hB_le⟩ := hS_C.exists_partition
      let S : Set V := Subtype.val '' S_C
      let A : Set V := Subtype.val '' A_C
      let B : Set V := Subtype.val '' B_C
      let R : Set V := C₀.suppᶜ
      have hC₀_r : (Nat.card C₀.supp : ℝ) ≤ (n : ℝ) := by exact_mod_cast hC₀_le_n
      have hR_le : (R.ncard : ℝ) ≤ (2 / 3 : ℝ) * (n : ℝ) := by
        have h := Set.ncard_add_ncard_compl C₀.supp
        have hr : (C₀.supp.ncard : ℝ) + (R.ncard : ℝ) = (n : ℝ) := by exact_mod_cast h
        linarith
      have hA_le' : (A.ncard : ℝ) ≤ (2 / 3 : ℝ) * (n : ℝ) := by
        rw [Set.ncard_image_of_injective _ Subtype.val_injective]; linarith
      have hB_le' : (B.ncard : ℝ) ≤ (2 / 3 : ℝ) * (n : ℝ) := by
        rw [Set.ncard_image_of_injective _ Subtype.val_injective]; linarith
      have hno_C₀_R : ∀ ⦃u v : V⦄, u ∈ C₀.supp → v ∈ R → ¬ G.Adj u v := by
        intro u v hu hv hadj
        rw [SimpleGraph.ConnectedComponent.mem_supp_iff] at hu
        apply hv
        rw [SimpleGraph.ConnectedComponent.mem_supp_iff]
        exact (SimpleGraph.ConnectedComponent.eq.mpr hadj.symm.reachable).trans hu
      let P : Fin 3 → Set V
        | 0 => A
        | 1 => B
        | 2 => R
      refine ⟨S, isAlphaSeparator_two_thirds_of_parts_le P ?_ ?_ ?_ ?_, ?_⟩
      · intro i j hij
        have hAB : Disjoint A B := Set.disjoint_image_of_injective Subtype.val_injective hAB_disj
        have hAR : Disjoint A R := disjoint_compl_right.mono_left (fun _ ⟨x, _, h⟩ ↦ h ▸ x.2)
        have hBR : Disjoint B R := disjoint_compl_right.mono_left (fun _ ⟨x, _, h⟩ ↦ h ▸ x.2)
        fin_cases i <;> fin_cases j
        all_goals first
          | exact (hij rfl).elim | exact hAB | exact hAB.symm
          | exact hAR | exact hAR.symm | exact hBR | exact hBR.symm
      · ext v
        simp only [Set.mem_iUnion, Set.mem_compl_iff]
        constructor
        · rintro ⟨i, hi⟩ hvS
          rcases hvS with ⟨x, hxS, rfl⟩
          fin_cases i
          · rcases hi with ⟨y, hyA, hEq⟩
            have hxy : y = x := Subtype.ext hEq
            subst hxy
            have hm : y ∈ A_C ∪ B_C := Or.inl hyA
            rw [hAB_u] at hm; exact hm hxS
          · rcases hi with ⟨y, hyB, hEq⟩
            have hxy : y = x := Subtype.ext hEq
            subst hxy
            have hm : y ∈ A_C ∪ B_C := Or.inr hyB
            rw [hAB_u] at hm; exact hm hxS
          · exact hi x.2
        · intro hvS
          by_cases hvC : v ∈ C₀.supp
          · have hnotS : ⟨v, hvC⟩ ∉ S_C := fun hm ↦ hvS ⟨⟨v, hvC⟩, hm, rfl⟩
            have hm : ⟨v, hvC⟩ ∈ A_C ∪ B_C := by rw [hAB_u]; exact hnotS
            rcases hm with h1 | h2
            · exact ⟨0, ⟨⟨v, hvC⟩, h1, rfl⟩⟩
            · exact ⟨1, ⟨⟨v, hvC⟩, h2, rfl⟩⟩
          · exact ⟨2, hvC⟩
      · intro i j hij u v hu hv hadj
        fin_cases i <;> fin_cases j
        · exact (hij rfl).elim
        · rcases hu with ⟨a, ha, rfl⟩; rcases hv with ⟨b, hb, rfl⟩; exact hAB_no ha hb hadj
        · rcases hu with ⟨a, _, rfl⟩; exact hno_C₀_R a.2 hv hadj
        · rcases hu with ⟨a, ha, rfl⟩; rcases hv with ⟨b, hb, rfl⟩; exact hAB_no hb ha hadj.symm
        · exact (hij rfl).elim
        · rcases hu with ⟨a, _, rfl⟩; exact hno_C₀_R a.2 hv hadj
        · rcases hv with ⟨b, _, rfl⟩; exact hno_C₀_R b.2 hu hadj.symm
        · rcases hv with ⟨b, _, rfl⟩; exact hno_C₀_R b.2 hu hadj.symm
        · exact (hij rfl).elim
      · intro i; fin_cases i
        · exact hA_le'
        · exact hB_le'
        · exact hR_le
      · rw [Set.ncard_image_of_injective _ Subtype.val_injective]
        exact hS_C_card.trans (planarSepBound_mono hC₀_le_n)

/-- Every finite Wagner-planar graph is `(2/3, planarSepBound)`-balanced-separable. -/
theorem isAlphaBalancedSeparable_of_isWagnerPlanar {V : Type*} [Finite V] {G : SimpleGraph V}
    (hW : G.IsWagnerPlanar) :
    IsAlphaBalancedSeparable G (2 / 3) planarSepBound :=
  isAlphaBalancedSeparable_of_forall fun _ ↦
    exists_alphaSeparator_of_isWagnerPlanar
      (hW.of_isMinor
        (SimpleGraph.IsMinor.of_injective_of_adj Subtype.val_injective (fun _ _ h ↦ h)))

/-- The hereditary class of finite Wagner-planar graphs is
`(2/3, planarSepBound)`-balanced-separable. -/
theorem isClassAlphaBalancedSeparable_wagnerPlanar :
    IsClassAlphaBalancedSeparable
      (fun {X : Type} (G : SimpleGraph X) ↦ Finite X ∧ G.IsWagnerPlanar)
      (2 / 3) planarSepBound :=
  isClassAlphaBalancedSeparable_of_hereditary
    (isHereditaryClass_of_forall fun _ ⟨_, hW⟩ _ ↦
      ⟨inferInstance,
        hW.of_isMinor
          (SimpleGraph.IsMinor.of_injective_of_adj Subtype.val_injective (fun _ _ h ↦ h))⟩)
    (fun _ ⟨_, hW⟩ ↦ exists_alphaSeparator_of_isWagnerPlanar hW)

end WagnerPlanarSeparator

end Papers.arxiv_2608_04583
