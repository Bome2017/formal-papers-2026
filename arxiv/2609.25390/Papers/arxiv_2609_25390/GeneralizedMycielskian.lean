/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Romain Bourneuf, Raphael Steiner, Stéphan
   Thomassé, Yuval Wigderson, "Asymmetric Homomorphism Thresholds for Graphs of Large Odd
   Girth", arXiv:2609.25390v1, https://arxiv.org/abs/2609.25390v1. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2609_25390.Defs
public import PaperLib.Combinatorics.SimpleGraph.OddGirth

import Mathlib.Combinatorics.SimpleGraph.Metric

/-!
# Odd Girth, Universality, Cycles, and Core Property of Generalized Mycielskians

This module formalizes all properties of generalized Mycielskians $M_k(\Gamma)$ and iterated
generalized Mycielskians $\Gamma_k^t$ from Section 2.1 of Bourneuf, Steiner, Thomassé, and
Wigderson (*Asymmetric Homomorphism Thresholds for Graphs of Large Odd Girth*, `arXiv:2609.25390`):

1. **Odd girth invariance (`eoddGirth_genMycielskian`, `oddGirth_genMycielskian`,
   `eoddGirth_iteratedGenMycielski`, `oddGirth_iteratedGenMycielski`)**: $M_k(G)$ preserves odd
   girth $2k + 3$, and $\Gamma_k^t$ has odd girth $2k + 3$ for every $k \ge 0$ and $t \ge 3$.
2. **Universality (`isContained_iteratedGenMycielski`)**: every finite graph of odd girth greater
   than $2k + 1$ embeds as a subgraph into $\Gamma_k^t$ for some $t \ge 2$ (specifically,
   $t = \max(|V(G)|, 2)$).
3. **Prescribed-length walks (`exists_walk_genMycielskian`)**: existence of walks of length $\ell$
   between $(u, i)$ and $(v, j)$ in $M_k(\Gamma)$ under parity or top-layer length bounds.
4. **Closed walks and cycles through pairs of vertices (`exists_closed_walk_genMycielskian`,
   `exists_isCycle_odd_length_le_of_closed_walk`, `exists_cycle_iteratedGenMycielski`)**:
   preservation of the property that every pair of vertices lies on a closed walk of length
   $2k + 3$, and the resulting existence of a simple $(2k + 3)$-cycle through any two vertices of
   $\Gamma_k^t$ for $t \ge 3$.
5. **Core / induced-subgraph rigidity (`isIndContained_of_hom_iteratedGenMycielski`)**: every
   homomorphism from $\Gamma_k^t$ ($t \ge 3$) to a graph $J$ of odd girth at least $2k + 3$
   embeds $\Gamma_k^t$ as an induced subgraph of $J$.
-/

@[expose] public section

namespace Papers.arxiv_2609_25390

open SimpleGraph

/-! ### Private Walk and Cycle Helpers -/

private def rotateClosedWalk {V : Type*} [DecidableEq V] {G : SimpleGraph V} {x y : V}
    (w : G.Walk x x) (hy : y ∈ w.support) : G.Walk y y :=
  (w.dropUntil y hy).append (w.takeUntil y hy)

private lemma rotateClosedWalk_length {V : Type*} [DecidableEq V] {G : SimpleGraph V} {x y : V}
    (w : G.Walk x x) (hy : y ∈ w.support) :
    (rotateClosedWalk w hy).length = w.length := by
  have hspec : (w.takeUntil y hy).append (w.dropUntil y hy) = w := by simp
  calc (rotateClosedWalk w hy).length
    _ = (w.dropUntil y hy).length + (w.takeUntil y hy).length := Walk.length_append _ _
    _ = (w.takeUntil y hy).length + (w.dropUntil y hy).length := Nat.add_comm _ _
    _ = ((w.takeUntil y hy).append (w.dropUntil y hy)).length := (Walk.length_append _ _).symm
    _ = w.length := congrArg Walk.length hspec

private lemma mem_rotateClosedWalk_support {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    {x y z : V} (w : G.Walk x x) (hy : y ∈ w.support) (hz : z ∈ w.support) :
    z ∈ (rotateClosedWalk w hy).support := by
  have hspec : (w.takeUntil y hy).append (w.dropUntil y hy) = w := by simp
  have hz' : z ∈ ((w.takeUntil y hy).append (w.dropUntil y hy)).support := hspec.symm ▸ hz
  rw [Walk.mem_support_append_iff] at hz'
  rw [rotateClosedWalk, Walk.mem_support_append_iff]
  exact hz'.symm

private lemma isCycle_of_odd_length_of_nodup_tail {V : Type*} {G : SimpleGraph V} {u : V}
    {w : G.Walk u u} (hodd : Odd w.length) (hnodup : w.support.tail.Nodup) : w.IsCycle := by
  cases w with
  | nil => simp at hodd
  | @cons _ x _ h₁ q =>
    have hqpath : q.IsPath := Walk.IsPath.mk' (by simpa using hnodup)
    rw [Walk.cons_isCycle_iff]
    refine ⟨hqpath, fun hmem ↦ ?_⟩
    cases q with
    | nil => exact G.irrefl h₁
    | @cons _ y _ h₂ q' =>
      cases q' with
      | nil =>
        simp only [Walk.length_cons, Walk.length_nil] at hodd
        exact Nat.not_odd_iff.mpr rfl hodd
      | @cons _ z _ h₃ q'' =>
        rw [Walk.edges_cons, List.mem_cons] at hmem
        rcases hmem with heq | hmem'
        · rw [Sym2.eq_iff] at heq
          rcases heq with ⟨hux, _⟩ | ⟨huy, _⟩
          · exact G.ne_of_adj h₁ hux
          · have hnodup' : (Walk.cons h₃ q'').support.Nodup := by
              have h := hqpath.support_nodup
              rw [Walk.support_cons, List.nodup_cons] at h
              exact h.2
            rw [Walk.support_cons, List.nodup_cons] at hnodup'
            exact hnodup'.1 (huy ▸ q''.end_mem_support)
        · have hx_in : x ∈ (Walk.cons h₃ q'').support :=
            Walk.snd_mem_support_of_mem_edges (Walk.cons h₃ q'') hmem'
          have h := hqpath.support_nodup
          rw [Walk.support_cons, List.nodup_cons] at h
          exact h.1 hx_in

private lemma exists_closed_subwalk_of_not_nodup_support {V : Type*} {G : SimpleGraph V}
    {a b : V} (q : G.Walk a b) (hnodup : ¬ q.support.Nodup) :
    ∃ (z : V) (q₁ : G.Walk a z) (q₂ : G.Walk z z) (q₃ : G.Walk z b),
      0 < q₂.length ∧ q = q₁.append (q₂.append q₃) := by
  classical
  induction q with
  | nil => simp at hnodup
  | @cons x y c h r ih =>
    rw [Walk.support_cons, List.nodup_cons] at hnodup
    by_cases hxr : x ∈ r.support
    · refine ⟨x, .nil, .cons h (r.takeUntil x hxr), r.dropUntil x hxr, by simp, ?_⟩
      simp
    · have hrnot : ¬ r.support.Nodup := fun hr ↦ hnodup ⟨hxr, hr⟩
      obtain ⟨z, r₁, r₂, r₃, hr₂, rfl⟩ := ih hrnot
      exact ⟨z, .cons h r₁, r₂, r₃, hr₂, by simp⟩

private lemma isCycle_of_length_eq_eoddGirth {V : Type*} {G : SimpleGraph V} {x : V}
    (w : G.Walk x x) (hodd : Odd w.length) (hgirth : G.eoddGirth = (w.length : ℕ∞)) :
    w.IsCycle := by
  by_cases hnodup : w.support.tail.Nodup
  · exact isCycle_of_odd_length_of_nodup_tail hodd hnodup
  · exfalso
    cases w with
    | nil => simp at hodd
    | @cons _ y _ h₁ q =>
      have hqnot : ¬ q.support.Nodup := by simpa using hnodup
      obtain ⟨z, q₁, q₂, q₃, hq₂pos, rfl⟩ := exists_closed_subwalk_of_not_nodup_support q hqnot
      let w' : G.Walk x x := Walk.cons h₁ (q₁.append q₃)
      have hsum : w'.length + q₂.length = (Walk.cons h₁ (q₁.append (q₂.append q₃))).length := by
        simp only [w', Walk.length_cons, Walk.length_append]
        omega
      have hw'pos : 0 < w'.length := by simp [w']
      have hodd_or : Odd w'.length ∨ Odd q₂.length := by
        by_contra! hneven
        exact (Nat.not_even_iff_odd.mpr hodd) (hsum ▸ hneven.1.add hneven.2)
      rcases hodd_or with hoddw' | hoddq₂
      · have hle : G.eoddGirth ≤ (w'.length : ℕ∞) := w'.eoddGirth_le_length_of_odd hoddw'
        rw [hgirth, ENat.natCast_le_natCast] at hle
        omega
      · have hle : G.eoddGirth ≤ (q₂.length : ℕ∞) := q₂.eoddGirth_le_length_of_odd hoddq₂
        rw [hgirth, ENat.natCast_le_natCast] at hle
        omega

/-! ### 1. Odd Girth of Generalized Mycielskians -/

private def mycLevel {V : Type*} {k : ℕ} : GenMycielskianVert V k → ℕ
  | Sum.inl (_, i) => i.val + 1
  | Sum.inr () => 0

private lemma mycLevel_adj_cases {V : Type*} {k : ℕ} {G : SimpleGraph V}
    {a b : GenMycielskianVert V k} (hadj : (genMycielskian k G).Adj a b) :
    (mycLevel a = k + 1 ∧ mycLevel b = k + 1) ∨
      mycLevel a + 1 = mycLevel b ∨ mycLevel b + 1 = mycLevel a := by
  rcases a with ⟨v, i⟩ | ⟨⟩ <;> rcases b with ⟨w, j⟩ | ⟨⟩
  · rcases hadj with ⟨_, ⟨hi, hj⟩ | hij | hji⟩
    · left
      simp [mycLevel, hi, hj]
    · right; left
      simp only [mycLevel]
      omega
    · right; right
      simp only [mycLevel]
      omega
  · right; right
    have hi : i.val = 0 := hadj
    simp [mycLevel, hi]
  · right; left
    have hj : j.val = 0 := hadj
    simp [mycLevel, hj]
  · exact False.elim hadj

private lemma mycLevel_walk_parity {V : Type*} {k : ℕ} {G : SimpleGraph V}
    {a b : GenMycielskianVert V k} (w : (genMycielskian k G).Walk a b)
    (havoid : ∀ z ∈ w.support, mycLevel z ≠ k + 1) :
    (mycLevel a + w.length) % 2 = mycLevel b % 2 := by
  induction w with
  | nil => simp
  | @cons x y c hadj q ih =>
    have hx : mycLevel x ≠ k + 1 := havoid x (Walk.start_mem_support _)
    have hq : ∀ z ∈ q.support, mycLevel z ≠ k + 1 :=
      fun z hz ↦ havoid z (List.mem_cons_of_mem x hz)
    have hstep : mycLevel x + 1 = mycLevel y ∨ mycLevel y + 1 = mycLevel x := by
      rcases mycLevel_adj_cases hadj with ⟨h1, _⟩ | h2 | h3
      · exact absurd h1 hx
      · exact Or.inl h2
      · exact Or.inr h3
    have hih := ih hq
    simp only [Walk.length_cons]
    omega

private lemma mycLevel_walk_diff_le {V : Type*} {k : ℕ} {G : SimpleGraph V}
    {a b : GenMycielskianVert V k} (w : (genMycielskian k G).Walk a b) :
    mycLevel a ≤ mycLevel b + w.length ∧ mycLevel b ≤ mycLevel a + w.length := by
  induction w with
  | nil => simp
  | @cons x y c hadj q ih =>
    have hstep : mycLevel x ≤ mycLevel y + 1 ∧ mycLevel y ≤ mycLevel x + 1 := by
      rcases mycLevel_adj_cases hadj with ⟨h1, h2⟩ | h2 | h3 <;> omega
    simp only [Walk.length_cons]
    omega

private def unInlVert {V : Type*} {k : ℕ} :
    ∀ (z : GenMycielskianVert V k), z ≠ Sum.inr () → V
  | Sum.inl (v, _), _ => v
  | Sum.inr (), h => absurd rfl h

private lemma exists_proj_walk_avoiding_apex {V : Type*} {k : ℕ} {G : SimpleGraph V}
    {a b : GenMycielskianVert V k} (w : (genMycielskian k G).Walk a b)
    (havoid : ∀ z ∈ w.support, z ≠ Sum.inr ()) :
    ∃ wG : G.Walk (unInlVert a (havoid a (Walk.start_mem_support w)))
      (unInlVert b (havoid b (Walk.end_mem_support w))), wG.length = w.length := by
  induction w with
  | nil => exact ⟨.nil, rfl⟩
  | @cons x y c hadj q ih =>
    have hx : x ≠ Sum.inr () := havoid x (Walk.start_mem_support _)
    have hy : y ≠ Sum.inr () := havoid y (List.mem_cons_of_mem x (Walk.start_mem_support q))
    have hq : ∀ z ∈ q.support, z ≠ Sum.inr () := fun z hz ↦ havoid z (List.mem_cons_of_mem x hz)
    have hadjG : G.Adj (unInlVert x hx) (unInlVert y hy) := by
      rcases x with ⟨v, i⟩ | ⟨⟩
      · rcases y with ⟨u, j⟩ | ⟨⟩
        · exact hadj.1
        · exact absurd rfl hy
      · exact absurd rfl hx
    obtain ⟨qG, hqG⟩ := ih hq
    exact ⟨Walk.cons hadjG qG, by simp [hqG]⟩

private lemma exists_layer_odd_walk {V : Type*} (k : ℕ) {G : SimpleGraph V} :
    ∀ (d : ℕ) (m : ℕ) (hm : m + d = k) {u v : V}, G.Adj u v →
      ∃ w : (genMycielskian k G).Walk
        (Sum.inl (u, ⟨m, by omega⟩)) (Sum.inl (v, ⟨m, by omega⟩)),
        w.length = 2 * d + 1
  | 0, m, hm, u, v, hadj => by
    have hlast : (⟨m, by omega⟩ : Fin (k + 1)) = Fin.last k :=
      Fin.ext (by simp only [Fin.val_last]; omega)
    rw [hlast]
    have hadjM : (genMycielskian k G).Adj (Sum.inl (u, Fin.last k)) (Sum.inl (v, Fin.last k)) :=
      ⟨hadj, Or.inl ⟨rfl, rfl⟩⟩
    exact ⟨Walk.cons hadjM .nil, rfl⟩
  | d + 1, m, hm, u, v, hadj => by
    obtain ⟨wmid, hwmid⟩ := exists_layer_odd_walk k d (m + 1) (by omega) hadj.symm
    have h1 : (genMycielskian k G).Adj
        (Sum.inl (u, ⟨m, by omega⟩)) (Sum.inl (v, ⟨m + 1, by omega⟩)) :=
      ⟨hadj, Or.inr (Or.inl rfl)⟩
    have h2 : (genMycielskian k G).Adj
        (Sum.inl (u, ⟨m + 1, by omega⟩)) (Sum.inl (v, ⟨m, by omega⟩)) :=
      ⟨hadj, Or.inr (Or.inr rfl)⟩
    refine ⟨Walk.cons h1 (wmid.append (Walk.cons h2 .nil)), ?_⟩
    simp only [Walk.length_cons, Walk.length_append, Walk.length_nil, hwmid]
    omega

private lemma exists_closed_walk_two_mul_add_three_of_adj {V : Type*} (k : ℕ)
    {G : SimpleGraph V} {u v : V} (hadj : G.Adj u v) :
    ∃ w : (genMycielskian k G).Walk (Sum.inr ()) (Sum.inr ()), w.length = 2 * k + 3 := by
  obtain ⟨wmid, hwmid⟩ := exists_layer_odd_walk k k 0 (Nat.zero_add k) hadj
  have h1 : (genMycielskian k G).Adj (Sum.inr ()) (Sum.inl (u, ⟨0, Nat.zero_lt_succ k⟩)) := rfl
  have h2 : (genMycielskian k G).Adj (Sum.inl (v, ⟨0, Nat.zero_lt_succ k⟩)) (Sum.inr ()) := rfl
  refine ⟨Walk.cons h1 (wmid.append (Walk.cons h2 .nil)), ?_⟩
  simp only [Walk.length_cons, Walk.length_append, Walk.length_nil, hwmid]

private lemma eoddGirth_genMycielskian_of_adj {V : Type*} (k : ℕ) (G : SimpleGraph V)
    {u v : V} (hadj : G.Adj u v) (hle : ((2 * k + 3 : ℕ) : ℕ∞) ≤ G.eoddGirth) :
    (genMycielskian k G).eoddGirth = ((2 * k + 3 : ℕ) : ℕ∞) := by
  classical
  refine le_antisymm ?_ ?_
  · obtain ⟨w, hwlen⟩ := exists_closed_walk_two_mul_add_three_of_adj k hadj
    have hodd : Odd w.length := hwlen ▸ ⟨k + 1, by omega⟩
    simpa [hwlen] using w.eoddGirth_le_length_of_odd hodd
  · rw [le_eoddGirth]
    intro x w _ hodd
    by_cases hapex : Sum.inr () ∈ w.support
    · by_cases htop : ∀ z ∈ w.support, mycLevel z ≠ k + 1
      · exfalso
        have hpar := mycLevel_walk_parity w htop
        rw [Nat.odd_iff] at hodd
        omega
      · push Not at htop
        obtain ⟨z, hzsupp, hztop⟩ := htop
        let w₁ := rotateClosedWalk w hapex
        have hz₁ : z ∈ w₁.support := mem_rotateClosedWalk_support w hapex hzsupp
        let p₁ := w₁.takeUntil z hz₁
        let p₂ := w₁.dropUntil z hz₁
        have hp_sum : p₁.length + p₂.length = w.length := by
          have hspec : p₁.append p₂ = w₁ := by simp [p₁, p₂]
          calc p₁.length + p₂.length
            _ = (p₁.append p₂).length := (Walk.length_append p₁ p₂).symm
            _ = w₁.length := congrArg Walk.length hspec
            _ = w.length := rotateClosedWalk_length w hapex
        have hd₁ : mycLevel z ≤ mycLevel (Sum.inr () : GenMycielskianVert V k) + p₁.length :=
          (mycLevel_walk_diff_le p₁).2
        have hd₂ : mycLevel z ≤ mycLevel (Sum.inr () : GenMycielskianVert V k) + p₂.length :=
          (mycLevel_walk_diff_le p₂).1
        rw [hztop] at hd₁ hd₂
        simp only [mycLevel, zero_add] at hd₁ hd₂
        rw [Nat.odd_iff] at hodd
        exact ENat.natCast_le_natCast.mpr (by omega)
    · have havoid : ∀ z ∈ w.support, z ≠ Sum.inr () := fun z hz heq ↦ hapex (heq ▸ hz)
      obtain ⟨wG, hwGlen⟩ := exists_proj_walk_avoiding_apex w havoid
      have hoddG : Odd wG.length := hwGlen ▸ hodd
      have hleG : G.eoddGirth ≤ (wG.length : ℕ∞) := wG.eoddGirth_le_length_of_odd hoddG
      rw [hwGlen] at hleG
      exact hle.trans hleG

/-- If `G` has extended odd girth `2 * k + 3`, then its `k`-fold Mycielskian `genMycielskian k G`
also has extended odd girth `2 * k + 3`. -/
theorem eoddGirth_genMycielskian {V : Type*} (k : ℕ) (G : SimpleGraph V)
    (hG : G.eoddGirth = ((2 * k + 3 : ℕ) : ℕ∞)) :
    (genMycielskian k G).eoddGirth = ((2 * k + 3 : ℕ) : ℕ∞) := by
  have hnb : ¬ G.IsBipartite := eoddGirth_ne_top.mp (by rw [hG]; exact ENat.natCast_ne_top _)
  obtain ⟨_, w, hw, _, _⟩ := exists_eoddGirth_eq_length hnb
  cases w with
  | nil => simp at hw
  | @cons u v _ hadj _ =>
    exact eoddGirth_genMycielskian_of_adj k G hadj (hG ▸ le_rfl)

/-- If `G` has odd girth `2 * k + 3`, then its `k`-fold Mycielskian `genMycielskian k G` also has
odd girth `2 * k + 3`. -/
theorem oddGirth_genMycielskian {V : Type*} (k : ℕ) (G : SimpleGraph V)
    (hG : G.oddGirth = 2 * k + 3) :
    (genMycielskian k G).oddGirth = 2 * k + 3 := by
  have hpos : 0 < G.oddGirth := by omega
  have hnb : ¬ G.IsBipartite := oddGirth_pos.mp hpos
  have heodd : G.eoddGirth = ((2 * k + 3 : ℕ) : ℕ∞) := by
    rw [← natCast_oddGirth_eq_eoddGirth hnb, hG]
  simp [oddGirth_def, eoddGirth_genMycielskian k G heodd]

/-- For every `k ≥ 0` and `t ≥ 3`, the iterated `k`-fold Mycielskian
`iteratedGenMycielski k t` has extended odd girth `2 * k + 3`. -/
theorem eoddGirth_iteratedGenMycielski (k : ℕ) :
    ∀ (t : ℕ), 3 ≤ t → (iteratedGenMycielski k t).eoddGirth = ((2 * k + 3 : ℕ) : ℕ∞)
  | 0, ht => by omega
  | 1, ht => by omega
  | 2, ht => by omega
  | 3, _ => by
    have hadj : (⊤ : SimpleGraph (Fin 2)).Adj 0 1 := by decide
    have htop : (⊤ : SimpleGraph (Fin 2)).eoddGirth = ⊤ :=
      eoddGirth_eq_top.mpr ⟨⟨id, fun h ↦ h⟩⟩
    exact eoddGirth_genMycielskian_of_adj k (⊤ : SimpleGraph (Fin 2)) hadj (htop ▸ le_top)
  | t + 4, _ =>
    eoddGirth_genMycielskian k (iteratedGenMycielski k (t + 3))
      (eoddGirth_iteratedGenMycielski k (t + 3) (by omega))

/-- For every `k ≥ 0` and `t ≥ 3`, the iterated `k`-fold Mycielskian
`iteratedGenMycielski k t` has odd girth `2 * k + 3`. -/
theorem oddGirth_iteratedGenMycielski (k t : ℕ) (ht : 3 ≤ t) :
    (iteratedGenMycielski k t).oddGirth = 2 * k + 3 := by
  simp [oddGirth_def, eoddGirth_iteratedGenMycielski k t ht]

/-! ### 2. Universality of Iterated Generalized Mycielskians -/

private lemma dist_ne_of_adj_of_lt_eoddGirth {V : Type*} {G : SimpleGraph V} {k : ℕ}
    (hG : ((2 * k + 1 : ℕ) : ℕ∞) < G.eoddGirth) {v u w : V}
    (hru : G.Reachable v u) (hdu : G.dist v u ≤ k) (hadj : G.Adj u w) :
    G.dist v u ≠ G.dist v w := by
  intro heq
  have hrw : G.Reachable v w := hru.trans hadj.reachable
  obtain ⟨p₁, hp₁⟩ := hru.exists_walk_length_eq_dist
  obtain ⟨p₂, hp₂⟩ := hrw.exists_walk_length_eq_dist
  let c : G.Walk v v := p₁.append (Walk.cons hadj p₂.reverse)
  have hclen : c.length = 2 * G.dist v u + 1 := by
    simp only [c, Walk.length_append, Walk.length_cons, Walk.length_reverse, hp₁, hp₂, ← heq]
    omega
  have hcodd : Odd c.length := hclen ▸ ⟨G.dist v u, rfl⟩
  have hcle : G.eoddGirth ≤ (c.length : ℕ∞) := c.eoddGirth_le_length_of_odd hcodd
  have hbound : (c.length : ℕ∞) ≤ ((2 * k + 1 : ℕ) : ℕ∞) :=
    ENat.natCast_le_natCast.mpr (by omega)
  exact not_lt_of_ge (hcle.trans hbound) hG

private lemma isContained_iteratedGenMycielski_of_card (n k : ℕ) :
    ∀ {V : Type*} [Fintype V] (G : SimpleGraph V),
      Fintype.card V = n →
      ((2 * k + 1 : ℕ) : ℕ∞) < G.eoddGirth →
      G ⊑ iteratedGenMycielski k (max n 2) := by
  induction n with
  | zero =>
    intro V _ G hcard _
    have hempty : IsEmpty V := Fintype.card_eq_zero_iff.mp hcard
    exact ⟨⟨⟨isEmptyElim, fun {a} ↦ isEmptyElim a⟩, isEmptyElim⟩⟩
  | succ n ih =>
    intro V _ G hcard hG
    by_cases hn2 : n + 1 ≤ 2
    · have hmax : max (n + 1) 2 = 2 := Nat.max_eq_right hn2
      rw [hmax]
      let f : V → Fin 2 := fun u ↦ Fin.castLE (hcard ▸ hn2) (Fintype.equivFin V u)
      have hfinj : Function.Injective f :=
        (Fin.castLE_injective (hcard ▸ hn2)).comp (Fintype.equivFin V).injective
      exact ⟨⟨⟨f, fun hadj ↦ hfinj.ne (G.ne_of_adj hadj)⟩, hfinj⟩⟩
    · obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
      have hmax_succ : max (m + 3) 2 = m + 3 := Nat.max_eq_left (by omega)
      have hmax_prev : max (m + 2) 2 = m + 2 := Nat.max_eq_left (by omega)
      rw [hmax_succ]
      classical
      have hpos : 0 < Fintype.card V := by omega
      obtain ⟨v⟩ := Fintype.card_pos_iff.mp hpos
      let G' : SimpleGraph {u : V // u ≠ v} := G.induce {u : V | u ≠ v}
      have hcard' : Fintype.card {u : V // u ≠ v} = m + 2 := by
        simp only [ne_eq]
        rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq, hcard]
        omega
      have hsub' : G' ⊑ G := ⟨(Embedding.induce {u : V | u ≠ v}).toCopy⟩
      have hG' : ((2 * k + 1 : ℕ) : ℕ∞) < G'.eoddGirth := lt_of_lt_of_le hG hsub'.eoddGirth_le
      obtain ⟨ψ⟩ := ih G' hcard' hG'
      rw [hmax_prev] at ψ
      let φ : V → GenMycielskianVert (IteratedGenMycielskiVert k (m + 2)) k := fun u ↦
        if hu : u = v then Sum.inr ()
        else if hd : G.Reachable v u ∧ G.dist v u ≤ k then
          Sum.inl (ψ ⟨u, hu⟩, ⟨G.dist v u - 1, by omega⟩)
        else
          Sum.inl (ψ ⟨u, hu⟩, Fin.last k)
      have hinj : Function.Injective φ := by
        intro u₁ u₂ heq
        dsimp only [φ] at heq
        split_ifs at heq with hu₁ hu₂ hd₁ hu₂' hd₂
        · exact hu₁.trans hu₂.symm
        · simp only [Sum.inl.injEq, Prod.mk.injEq] at heq
          exact Subtype.ext_iff.mp (ψ.injective heq.1)
        · simp only [Sum.inl.injEq, Prod.mk.injEq] at heq
          exact Subtype.ext_iff.mp (ψ.injective heq.1)
        · simp only [Sum.inl.injEq, Prod.mk.injEq] at heq
          exact Subtype.ext_iff.mp (ψ.injective heq.1)
        · simp only [Sum.inl.injEq, Prod.mk.injEq] at heq
          exact Subtype.ext_iff.mp (ψ.injective heq.1)
      have hmap : ∀ {u w : V}, G.Adj u w →
          (genMycielskian k (iteratedGenMycielski k (m + 2))).Adj (φ u) (φ w) := by
        intro u w hadj
        have hlast : (Fin.last k).val = k := Fin.val_last k
        by_cases huv : u = v
        · subst huv
          have hwv : w ≠ u := G.ne_of_adj hadj.symm
          have hrw : G.Reachable u w := hadj.reachable
          have hdw : G.dist u w = 1 := dist_eq_one_iff_adj.mpr hadj
          dsimp only [φ]
          simp only [hwv, ↓reduceDIte]
          by_cases hk0 : k = 0
          · subst hk0
            have hnot : ¬ (G.Reachable u w ∧ G.dist u w ≤ 0) := by omega
            simp only [hnot, ↓reduceDIte]
            rfl
          · have hyes : G.Reachable u w ∧ G.dist u w ≤ k := ⟨hrw, by omega⟩
            rw [dite_eq_left hyes]
            change (⟨G.dist u w - 1, by omega⟩ : Fin (k + 1)).val = 0
            dsimp only
            omega
        · by_cases hwv : w = v
          · subst hwv
            have hru : G.Reachable w u := hadj.symm.reachable
            have hdu : G.dist w u = 1 := dist_eq_one_iff_adj.mpr hadj.symm
            dsimp only [φ]
            simp only [huv, ↓reduceDIte]
            by_cases hk0 : k = 0
            · subst hk0
              have hnot : ¬ (G.Reachable w u ∧ G.dist w u ≤ 0) := by omega
              simp only [hnot, ↓reduceDIte]
              rfl
            · have hyes : G.Reachable w u ∧ G.dist w u ≤ k := ⟨hru, by omega⟩
              rw [dite_eq_left hyes]
              change (⟨G.dist w u - 1, by omega⟩ : Fin (k + 1)).val = 0
              dsimp only
              omega
          · have hadj' : (iteratedGenMycielski k (m + 2)).Adj (ψ ⟨u, huv⟩) (ψ ⟨w, hwv⟩) :=
              ψ.toHom.map_rel hadj
            dsimp only [φ]
            simp only [huv, hwv, ↓reduceDIte]
            by_cases hdu : G.Reachable v u ∧ G.dist v u ≤ k <;>
              by_cases hdw : G.Reachable v w ∧ G.dist v w ≤ k
            · simp only [hdu, hdw]
              refine ⟨hadj', Or.inr ?_⟩
              have hpos_u : 0 < G.dist v u := hdu.1.pos_dist_of_ne (Ne.symm huv)
              have hpos_w : 0 < G.dist v w := hdw.1.pos_dist_of_ne (Ne.symm hwv)
              have hne : G.dist v u ≠ G.dist v w :=
                dist_ne_of_adj_of_lt_eoddGirth hG hdu.1 hdu.2 hadj
              have hdiff := hadj.diff_dist_adj (u := v)
              dsimp only
              omega
            · simp only [hdu, hdw, ↓reduceDIte]
              refine ⟨hadj', Or.inr (Or.inl ?_)⟩
              have hrw : G.Reachable v w := hdu.1.trans hadj.reachable
              have hpos_u : 0 < G.dist v u := hdu.1.pos_dist_of_ne (Ne.symm huv)
              have hgt_w : k < G.dist v w := by
                by_contra hle_w
                exact hdw ⟨hrw, Nat.not_lt.mp hle_w⟩
              have hdiff := hadj.diff_dist_adj (u := v)
              dsimp only
              omega
            · simp only [hdu, hdw, ↓reduceDIte]
              refine ⟨hadj', Or.inr (Or.inr ?_)⟩
              have hru : G.Reachable v u := hdw.1.trans hadj.symm.reachable
              have hpos_w : 0 < G.dist v w := hdw.1.pos_dist_of_ne (Ne.symm hwv)
              have hgt_u : k < G.dist v u := by
                by_contra hle_u
                exact hdu ⟨hru, Nat.not_lt.mp hle_u⟩
              have hdiff := hadj.diff_dist_adj (u := v)
              dsimp only
              omega
            · simp only [hdu, hdw, ↓reduceDIte]
              exact ⟨hadj', Or.inl ⟨rfl, rfl⟩⟩
      exact ⟨⟨⟨φ, fun h ↦ hmap h⟩, hinj⟩⟩

/-- Every finite graph `G` with extended odd girth strictly greater than `2 * k + 1` is a
subgraph of `iteratedGenMycielski k (max (Fintype.card V) 2)`. -/
theorem isContained_iteratedGenMycielski_max_card {V : Type*} [Fintype V] (k : ℕ)
    (G : SimpleGraph V) (hG : ((2 * k + 1 : ℕ) : ℕ∞) < G.eoddGirth) :
    G ⊑ iteratedGenMycielski k (max (Fintype.card V) 2) :=
  isContained_iteratedGenMycielski_of_card (Fintype.card V) k G rfl hG

/-- Every finite graph `G` with extended odd girth strictly greater than `2 * k + 1` is a
subgraph of `iteratedGenMycielski k t` for some `t ≥ 2`. -/
theorem isContained_iteratedGenMycielski {V : Type*} [Finite V] (k : ℕ)
    (G : SimpleGraph V) (hG : ((2 * k + 1 : ℕ) : ℕ∞) < G.eoddGirth) :
    ∃ t : ℕ, 2 ≤ t ∧ G ⊑ iteratedGenMycielski k t := by
  have := Fintype.ofFinite V
  exact ⟨max (Fintype.card V) 2, le_max_right _ _, isContained_iteratedGenMycielski_max_card k G hG⟩

/-! ### 3. Walks of Prescribed Length in Generalized Mycielskians -/

private lemma exists_walk_genMycielskian_of_even {V : Type*} {k : ℕ} (hk : 1 ≤ k)
    {Γ : SimpleGraph V} :
    ∀ (ℓ : ℕ) {u v : V} (w : Γ.Walk u v), w.length = ℓ →
      ∀ {i j : Fin (k + 1)}, i ≤ j →
        Even (ℓ + (j.val - i.val)) → j.val - i.val ≤ ℓ →
        ∃ w' : (genMycielskian k Γ).Walk (Sum.inl (u, i)) (Sum.inl (v, j)), w'.length = ℓ := by
  intro ℓ
  induction ℓ using Nat.strongRecOn with
  | ind ℓ ih =>
    intro u v w hwlen i j hij heven hle
    cases w with
    | nil =>
      simp only [Walk.length_nil] at hwlen hle
      subst hwlen
      have hij_eq : i = j := Fin.ext (by omega)
      subst hij_eq
      exact ⟨.nil, rfl⟩
    | @cons _ x _ hadj q =>
      simp only [Walk.length_cons] at hwlen
      by_cases hlt : i < j
      · let i' : Fin (k + 1) := ⟨i.val + 1, by omega⟩
        have hi'j : i' ≤ j := Fin.mk_le_mk.mpr (by omega)
        have heven' : Even (q.length + (j.val - i'.val)) := by
          obtain ⟨m, hm⟩ := heven
          refine ⟨m - 1, ?_⟩
          simp only [i']
          omega
        obtain ⟨q', hq'⟩ := ih q.length (by omega) q rfl hi'j heven' (by simp only [i']; omega)
        have hadjM : (genMycielskian k Γ).Adj (Sum.inl (u, i)) (Sum.inl (x, i')) :=
          ⟨hadj, Or.inr (Or.inl rfl)⟩
        refine ⟨Walk.cons hadjM q', ?_⟩
        simp only [Walk.length_cons, hq', hwlen]
      · have hij_eq : i = j := le_antisymm hij (not_lt.mp hlt)
        subst hij_eq
        have hqpos : 1 ≤ q.length := by
          rw [← hwlen, Nat.sub_self, Nat.add_zero] at heven
          obtain ⟨m, hm⟩ := heven
          omega
        cases q with
        | nil => simp at hqpos
        | @cons _ y _ hadj₂ r =>
          simp only [Walk.length_cons] at hwlen
          let j' : Fin (k + 1) :=
            if h0 : i.val = 0 then ⟨1, by omega⟩ else ⟨i.val - 1, by omega⟩
          have hj'adj : i.val + 1 = j'.val ∨ j'.val + 1 = i.val := by
            by_cases h0 : i.val = 0
            · simp only [j', dite_eq_left h0]
              omega
            · simp only [j', dite_eq_right h0]
              omega
          have hadjM₁ : (genMycielskian k Γ).Adj (Sum.inl (u, i)) (Sum.inl (x, j')) :=
            ⟨hadj, Or.inr hj'adj⟩
          have hadjM₂ : (genMycielskian k Γ).Adj (Sum.inl (x, j')) (Sum.inl (y, i)) :=
            ⟨hadj₂, Or.inr hj'adj.symm⟩
          have heven' : Even (r.length + (i.val - i.val)) := by
            obtain ⟨m, hm⟩ := heven
            exact ⟨m - 1, by omega⟩
          obtain ⟨r', hr'⟩ := ih r.length (by omega) r rfl le_rfl heven' (by omega)
          refine ⟨Walk.cons hadjM₁ (Walk.cons hadjM₂ r'), ?_⟩
          simp only [Walk.length_cons, hr', hwlen]

private lemma exists_walk_genMycielskian_of_two_mul_le {V : Type*} {k : ℕ} {Γ : SimpleGraph V} :
    ∀ (ℓ : ℕ) {u v : V} (w : Γ.Walk u v), w.length = ℓ →
      ∀ {i j : Fin (k + 1)}, 2 * k ≤ i.val + j.val + ℓ →
        ∃ w' : (genMycielskian k Γ).Walk (Sum.inl (u, i)) (Sum.inl (v, j)), w'.length = ℓ
  | 0, u, v, w, hwlen, i, j, hle => by
    cases w with
    | nil =>
      have hlast : (Fin.last k).val = k := Fin.val_last k
      have hi : i = Fin.last k := Fin.ext (by omega)
      have hj : j = Fin.last k := Fin.ext (by omega)
      subst hi hj
      exact ⟨.nil, rfl⟩
    | cons _ _ => simp at hwlen
  | ℓ + 1, u, v, w, hwlen, i, j, hle => by
    by_cases hik : i.val < k
    · cases w with
      | nil => simp at hwlen
      | @cons _ x _ hadj q =>
        simp only [Walk.length_cons, Nat.add_right_cancel_iff] at hwlen
        let i' : Fin (k + 1) := ⟨i.val + 1, by omega⟩
        obtain ⟨q', hq'⟩ := exists_walk_genMycielskian_of_two_mul_le ℓ q hwlen
          (i := i') (j := j) (by simp only [i']; omega)
        have hadjM : (genMycielskian k Γ).Adj (Sum.inl (u, i)) (Sum.inl (x, i')) :=
          ⟨hadj, Or.inr (Or.inl rfl)⟩
        exact ⟨Walk.cons hadjM q', by simp [hq']⟩
    · by_cases hjk : j.val < k
      · obtain ⟨wrev, hwrev⟩ := exists_walk_genMycielskian_of_two_mul_le (ℓ + 1) w.reverse
          (by simp [hwlen]) (i := j) (j := i) (by omega)
        exact ⟨wrev.reverse, by simp [hwrev]⟩
      · cases w with
        | nil => simp at hwlen
        | @cons _ x _ hadj q =>
          simp only [Walk.length_cons, Nat.add_right_cancel_iff] at hwlen
          have hlast : (Fin.last k).val = k := Fin.val_last k
          have hi_last : i = Fin.last k := Fin.ext (by omega)
          subst hi_last
          obtain ⟨q', hq'⟩ := exists_walk_genMycielskian_of_two_mul_le ℓ q hwlen
            (i := Fin.last k) (j := j) (by omega)
          have hadjM : (genMycielskian k Γ).Adj
              (Sum.inl (u, Fin.last k)) (Sum.inl (x, Fin.last k)) :=
            ⟨hadj, Or.inl ⟨rfl, rfl⟩⟩
          exact ⟨Walk.cons hadjM q', by simp [hq']⟩

/-- Given `k ≥ 1`, a walk of length `ℓ` between `u` and `v` in `Γ`, and levels `i ≤ j` in
`Fin (k + 1)` such that either `ℓ` and `j - i` have the same parity with `j - i ≤ ℓ`, or
`2 * k ≤ i + j + ℓ` (i.e., `(k - i) + (k - j) ≤ ℓ`), there exists a walk of length `ℓ` between
`Sum.inl (u, i)` and `Sum.inl (v, j)` in `genMycielskian k Γ`. -/
theorem exists_walk_genMycielskian {V : Type*} {k : ℕ} (hk : 1 ≤ k) {Γ : SimpleGraph V}
    {u v : V} {ℓ : ℕ} (hw : ∃ w : Γ.Walk u v, w.length = ℓ)
    {i j : Fin (k + 1)} (hij : i ≤ j)
    (hcond : (Even (ℓ + (j.val - i.val)) ∧ j.val - i.val ≤ ℓ) ∨ 2 * k ≤ i.val + j.val + ℓ) :
    ∃ w' : (genMycielskian k Γ).Walk (Sum.inl (u, i)) (Sum.inl (v, j)), w'.length = ℓ := by
  obtain ⟨w, hwlen⟩ := hw
  rcases hcond with ⟨heven, hle⟩ | htop
  · exact exists_walk_genMycielskian_of_even hk ℓ w hwlen hij heven hle
  · exact exists_walk_genMycielskian_of_two_mul_le ℓ w hwlen htop

/-! ### 4. Closed Walks and Cycles Through Pairs of Vertices -/

private def walkApexToLayer {V : Type*} {k : ℕ} {Γ : SimpleGraph V}
    {v u : V} (hadj : Γ.Adj v u) :
    ∀ (m : ℕ) (hm : m ≤ k),
      (genMycielskian k Γ).Walk (Sum.inr ())
        (Sum.inl (if Even m then v else u, ⟨m, Nat.lt_succ_of_le hm⟩))
  | 0, _ =>
    have h0 : (genMycielskian k Γ).Adj (Sum.inr ()) (Sum.inl (v, 0)) := Fin.val_zero (k + 1)
    Walk.cons h0 .nil
  | m + 1, hm =>
    have hstep : (genMycielskian k Γ).Adj
        (Sum.inl (if Even m then v else u, ⟨m, Nat.lt_succ_of_le (Nat.le_of_succ_le hm)⟩))
        (Sum.inl (if Even (m + 1) then v else u, ⟨m + 1, Nat.lt_succ_of_le hm⟩)) := by
      by_cases hev : Even m
      · have hodd : ¬ Even (m + 1) := by rwa [Nat.even_add_one, not_not]
        simp only [hev, ↓reduceIte, hodd]
        exact ⟨hadj, Or.inr (Or.inl rfl)⟩
      · have hev' : Even (m + 1) := by rwa [Nat.even_add_one]
        simp only [hev, ↓reduceIte, hev']
        exact ⟨hadj.symm, Or.inr (Or.inl rfl)⟩
    (walkApexToLayer hadj m (Nat.le_of_succ_le hm)).append (Walk.cons hstep .nil)

private lemma walkApexToLayer_length {V : Type*} {k : ℕ} {Γ : SimpleGraph V}
    {v u : V} (hadj : Γ.Adj v u) (m : ℕ) (hm : m ≤ k) :
    (walkApexToLayer hadj m hm).length = m + 1 := by
  induction m with
  | zero => rfl
  | succ m ih =>
    simp [walkApexToLayer, ih (Nat.le_of_succ_le hm)]

private lemma walkApexToLayer_isSubwalk {V : Type*} {k : ℕ} {Γ : SimpleGraph V}
    {v u : V} (hadj : Γ.Adj v u) {a b : ℕ} (hab : a ≤ b) (hb : b ≤ k) :
    (walkApexToLayer hadj a (hab.trans hb)).IsSubwalk (walkApexToLayer hadj b hb) := by
  induction hab with
  | refl => exact Walk.isSubwalk_rfl _
  | @step b' hab' ih =>
    exact (ih (Nat.le_of_succ_le hb)).trans (Walk.isSubwalk_of_append_left rfl)

private lemma mem_walkApexToLayer_support {V : Type*} {k : ℕ} {Γ : SimpleGraph V}
    {v u : V} (hadj : Γ.Adj v u) (m : ℕ) (hm : m ≤ k) (hmv : Even m) :
    Sum.inl (v, ⟨m, Nat.lt_succ_of_le hm⟩) ∈ (walkApexToLayer hadj m hm).support := by
  have hend := Walk.end_mem_support (walkApexToLayer hadj m hm)
  simpa [hmv] using hend

private lemma exists_walk_apex_to_inl {V : Type*} {k : ℕ} {Γ : SimpleGraph V}
    {v u : V} (hadj : Γ.Adj v u) (i : Fin (k + 1)) :
    ∃ w : (genMycielskian k Γ).Walk (Sum.inr ()) (Sum.inl (v, i)), w.length = i.val + 1 := by
  by_cases hev : Even i.val
  · refine ⟨(walkApexToLayer hadj i.val (Nat.le_of_lt_succ i.isLt)).copy rfl ?_, ?_⟩
    · simp [hev]
    · simp [walkApexToLayer_length]
  · have hodd : Even i.val = False := eq_false hev
    refine ⟨(walkApexToLayer hadj.symm i.val (Nat.le_of_lt_succ i.isLt)).copy rfl ?_, ?_⟩
    · simp [hodd]
    · simp [walkApexToLayer_length]

private lemma exists_walk_inl_to_apex_long {V : Type*} {k : ℕ} {Γ : SimpleGraph V}
    {v u : V} (hadj : Γ.Adj v u) :
    ∀ (d : ℕ) (i : Fin (k + 1)), i.val + d = k →
      ∃ w : (genMycielskian k Γ).Walk (Sum.inl (v, i)) (Sum.inr ()),
        w.length = 2 * k + 2 - i.val
  | 0, i, hd => by
    have hlast : (Fin.last k).val = k := Fin.val_last k
    have hi : i = Fin.last k := Fin.ext (by omega)
    subst hi
    obtain ⟨wdown, hwdown⟩ := exists_walk_apex_to_inl hadj.symm (Fin.last k)
    have htop : (genMycielskian k Γ).Adj
        (Sum.inl (v, Fin.last k)) (Sum.inl (u, Fin.last k)) :=
      ⟨hadj, Or.inl ⟨rfl, rfl⟩⟩
    refine ⟨Walk.cons htop wdown.reverse, ?_⟩
    simp only [Walk.length_cons, Walk.length_reverse, hwdown, Fin.val_last]
    omega
  | d + 1, i, hd => by
    let i' : Fin (k + 1) := ⟨i.val + 1, by omega⟩
    obtain ⟨wnext, hwnext⟩ := exists_walk_inl_to_apex_long hadj.symm d i' (by simp only [i']; omega)
    have hstep : (genMycielskian k Γ).Adj (Sum.inl (v, i)) (Sum.inl (u, i')) :=
      ⟨hadj, Or.inr (Or.inl rfl)⟩
    refine ⟨Walk.cons hstep wnext, ?_⟩
    simp only [Walk.length_cons, hwnext, i']
    omega

private lemma exists_spine_closed_walk {V : Type*} (k : ℕ) {Γ : SimpleGraph V}
    {v u : V} (hadj : Γ.Adj v u) :
    ∃ w : (genMycielskian k Γ).Walk (Sum.inr ()) (Sum.inr ()),
      w.length = 2 * k + 3 ∧ ∀ j : Fin (k + 1), Sum.inl (v, j) ∈ w.support := by
  let w₁ := walkApexToLayer hadj k le_rfl
  let w₂ := walkApexToLayer hadj.symm k le_rfl
  have htop : (genMycielskian k Γ).Adj
      (Sum.inl (if Even k then v else u, Fin.last k))
      (Sum.inl (if Even k then u else v, Fin.last k)) := by
    by_cases hev : Even k
    · simp only [hev, ↓reduceIte]
      exact ⟨hadj, Or.inl ⟨rfl, rfl⟩⟩
    · simp only [hev, ↓reduceIte]
      exact ⟨hadj.symm, Or.inl ⟨rfl, rfl⟩⟩
  let w : (genMycielskian k Γ).Walk (Sum.inr ()) (Sum.inr ()) :=
    w₁.append (Walk.cons htop w₂.reverse)
  refine ⟨w, ?_, fun j ↦ ?_⟩
  · simp only [w, w₁, w₂, Walk.length_append, Walk.length_cons, Walk.length_reverse,
      walkApexToLayer_length]
    omega
  · by_cases hj : Even j.val
    · have hsub : (walkApexToLayer hadj j.val (Nat.le_of_lt_succ j.isLt)).IsSubwalk w₁ :=
        walkApexToLayer_isSubwalk hadj (Nat.le_of_lt_succ j.isLt) le_rfl
      have hmemj : Sum.inl (v, j) ∈ w₁.support :=
        (Walk.isSubwalk_iff_support_isInfix.mp hsub).subset
          (mem_walkApexToLayer_support hadj j.val (Nat.le_of_lt_succ j.isLt) hj)
      rw [Walk.mem_support_append_iff]
      exact Or.inl hmemj
    · have hj_odd : Even (j.val + 1) := by rwa [Nat.even_add_one]
      have hsub : (walkApexToLayer hadj.symm j.val (Nat.le_of_lt_succ j.isLt)).IsSubwalk w₂ :=
        walkApexToLayer_isSubwalk hadj.symm (Nat.le_of_lt_succ j.isLt) le_rfl
      have hmem0 : Sum.inl (v, j) ∈
          (walkApexToLayer hadj.symm j.val (Nat.le_of_lt_succ j.isLt)).support := by
        have hend := Walk.end_mem_support
          (walkApexToLayer hadj.symm j.val (Nat.le_of_lt_succ j.isLt))
        have hfalse : Even j.val = False := eq_false hj
        simpa [hfalse] using hend
      have hmemj : Sum.inl (v, j) ∈ w₂.support :=
        (Walk.isSubwalk_iff_support_isInfix.mp hsub).subset hmem0
      rw [Walk.mem_support_append_iff, Walk.support_cons, List.mem_cons, Walk.support_reverse,
        List.mem_reverse]
      exact Or.inr (Or.inr hmemj)

private lemma exists_walk_add_two_mul {V : Type*} {Γ : SimpleGraph V} {u v : V} (huv : u ≠ v)
    (w : Γ.Walk u v) : ∀ r : ℕ, ∃ w' : Γ.Walk u v, w'.length = w.length + 2 * r
  | 0 => ⟨w, by simp⟩
  | r + 1 => by
    obtain ⟨w', hw'⟩ := exists_walk_add_two_mul huv w r
    cases w' with
    | nil => exact absurd rfl huv
    | @cons _ x _ hadj q =>
      refine ⟨Walk.cons hadj (Walk.cons hadj.symm (Walk.cons hadj q)), ?_⟩
      simp only [Walk.length_cons] at hw' ⊢
      omega

private lemma lt_of_not_exists_walk_of_even {V : Type*} {Γ : SimpleGraph V} {u v : V}
    (huv : u ≠ v) (w : Γ.Walk u v) {L : ℕ}
    (hno : ¬ ∃ p : Γ.Walk u v, p.length = L) (heven : Even (w.length + L)) :
    L < w.length := by
  by_contra hle
  rw [Nat.not_lt] at hle
  rw [Nat.even_iff] at heven
  obtain ⟨w', hw'⟩ := exists_walk_add_two_mul huv w ((L - w.length) / 2)
  exact hno ⟨w', by omega⟩

private lemma exists_closed_walk_genMycielskian_ordered {V : Type*} (k : ℕ)
    (Γ : SimpleGraph V)
    (hΓ : ∀ u v : V, ∃ w : Γ.Walk u u, w.length = 2 * k + 3 ∧ v ∈ w.support)
    (u v : V) (i j : Fin (k + 1)) (hij : i ≤ j) :
    ∃ w : (genMycielskian k Γ).Walk (Sum.inl (u, i)) (Sum.inl (u, i)),
      w.length = 2 * k + 3 ∧ Sum.inl (v, j) ∈ w.support := by
  classical
  have hadj_of_vert : ∀ x : V, ∃ x' : V, Γ.Adj x x' := by
    intro x
    obtain ⟨wx, hwx, _⟩ := hΓ x x
    cases wx with
    | nil => simp at hwx
    | @cons _ x' _ hadj _ => exact ⟨x', hadj⟩
  by_cases huv : u = v
  · subst huv
    obtain ⟨u', hu'⟩ := hadj_of_vert u
    obtain ⟨wsp, hwsp_len, hwsp_mem⟩ := exists_spine_closed_walk k hu'
    refine ⟨rotateClosedWalk wsp (hwsp_mem i), ?_, ?_⟩
    · rw [rotateClosedWalk_length, hwsp_len]
    · exact mem_rotateClosedWalk_support wsp (hwsp_mem i) (hwsp_mem j)
  · by_cases hk0 : k = 0
    · subst hk0
      fin_cases i; fin_cases j
      obtain ⟨wuv, hwuv_len, hv_mem⟩ := hΓ u v
      have hadj_uv : Γ.Adj u v := by
        cases wuv with
        | nil => exact absurd (List.mem_singleton.mp hv_mem).symm huv
        | @cons _ x₁ _ h₁ q₁ =>
          cases q₁ with
          | nil => simp at hwuv_len
          | @cons _ x₂ _ h₂ q₂ =>
            cases q₂ with
            | nil => simp at hwuv_len
            | @cons _ x₃ _ h₃ q₃ =>
              cases q₃ with
              | cons _ _ => simp at hwuv_len
              | nil =>
                simp only [Walk.support_cons, Walk.support_nil, List.mem_cons,
                  List.not_mem_nil, or_false] at hv_mem
                rcases hv_mem with rfl | rfl | rfl | rfl
                · exact absurd rfl huv
                · exact h₁
                · exact h₃.symm
                · exact absurd rfl huv
      have e1 : (genMycielskian 0 Γ).Adj (Sum.inl (u, 0)) (Sum.inl (v, 0)) :=
        ⟨hadj_uv, Or.inl ⟨rfl, rfl⟩⟩
      have e2 : (genMycielskian 0 Γ).Adj (Sum.inl (v, 0)) (Sum.inr ()) := rfl
      have e3 : (genMycielskian 0 Γ).Adj (Sum.inr ()) (Sum.inl (u, 0)) := rfl
      refine ⟨Walk.cons e1 (Walk.cons e2 (Walk.cons e3 .nil)), rfl, ?_⟩
      simp
    · have hk1 : 1 ≤ k := by omega
      obtain ⟨u', hu'⟩ := hadj_of_vert u
      obtain ⟨v', hv'⟩ := hadj_of_vert v
      by_cases hcase1 : ∃ p : Γ.Walk u v, p.length = j.val - i.val
      · obtain ⟨p', hp'⟩ := exists_walk_genMycielskian hk1 hcase1 hij
          (Or.inl ⟨⟨j.val - i.val, by omega⟩, le_rfl⟩)
        obtain ⟨wlong, hwlong⟩ := exists_walk_inl_to_apex_long hv' (k - j.val) j (by omega)
        obtain ⟨wapex, hwapex⟩ := exists_walk_apex_to_inl hu' i
        refine ⟨p'.append (wlong.append wapex), ?_, ?_⟩
        · simp only [Walk.length_append, hp', hwlong, hwapex]
          omega
        · simp [Walk.mem_support_append_iff]
      · by_cases hcase2 : ∃ p : Γ.Walk u v, p.length = 2 * k + 1 - (i.val + j.val)
        · obtain ⟨p', hp'⟩ := exists_walk_genMycielskian hk1 hcase2 hij
            (Or.inr (by omega))
          obtain ⟨wapex_v, hwapex_v⟩ := exists_walk_apex_to_inl hv' j
          obtain ⟨wapex_u, hwapex_u⟩ := exists_walk_apex_to_inl hu' i
          refine ⟨p'.append (wapex_v.reverse.append wapex_u), ?_, ?_⟩
          · simp only [Walk.length_append, Walk.length_reverse, hp', hwapex_v, hwapex_u]
            omega
          · simp [Walk.mem_support_append_iff]
        · obtain ⟨W, hWlen, hvW⟩ := hΓ u v
          let W₁ := W.takeUntil v hvW
          let W₂ := (W.dropUntil v hvW).reverse
          have hW_sum : W₁.length + W₂.length = 2 * k + 3 := by
            have hspec : (W.takeUntil v hvW).append (W.dropUntil v hvW) = W := by simp
            calc W₁.length + W₂.length
              _ = (W.takeUntil v hvW).length + (W.dropUntil v hvW).length := by
                simp [W₁, W₂]
              _ = ((W.takeUntil v hvW).append (W.dropUntil v hvW)).length :=
                (Walk.length_append _ _).symm
              _ = W.length := congrArg Walk.length hspec
              _ = 2 * k + 3 := hWlen
          have hi_le_j : i.val ≤ j.val := hij
          have hi_le_k : i.val ≤ k := Nat.le_of_lt_succ i.isLt
          have hj_le_k : j.val ≤ k := Nat.le_of_lt_succ j.isLt
          have hd_add : 2 * k + 1 - (i.val + j.val) + (i.val + j.val) = 2 * k + 1 :=
            Nat.sub_add_cancel (by omega)
          have hdiff_add : j.val - i.val + i.val = j.val := Nat.sub_add_cancel hi_le_j
          by_cases hp1 : Even (W₁.length + (j.val - i.val))
          · have hlt₁ : j.val - i.val < W₁.length :=
              lt_of_not_exists_walk_of_even huv W₁ hcase1 hp1
            have hp2' : Even (W₂.length + (2 * k + 1 - (i.val + j.val))) := by
              rw [Nat.even_iff] at hp1 ⊢
              omega
            have hlt₂ : 2 * k + 1 - (i.val + j.val) < W₂.length :=
              lt_of_not_exists_walk_of_even huv W₂ hcase2 hp2'
            obtain ⟨p₁, hp₁⟩ := exists_walk_genMycielskian hk1 ⟨W₁, rfl⟩ hij
              (Or.inl ⟨hp1, by omega⟩)
            obtain ⟨p₂, hp₂⟩ := exists_walk_genMycielskian hk1 ⟨W₂, rfl⟩ hij
              (Or.inr (by omega))
            refine ⟨p₁.append p₂.reverse, ?_, ?_⟩
            · simp only [Walk.length_append, Walk.length_reverse, hp₁, hp₂, hW_sum]
            · simp [Walk.mem_support_append_iff]
          · have hp2 : Even (W₂.length + (j.val - i.val)) := by
              rw [Nat.not_even_iff_odd, Nat.odd_iff] at hp1
              exact Nat.even_iff.mpr (by omega)
            have hlt₂ : j.val - i.val < W₂.length :=
              lt_of_not_exists_walk_of_even huv W₂ hcase1 hp2
            have hp1' : Even (W₁.length + (2 * k + 1 - (i.val + j.val))) := by
              rw [Nat.not_even_iff_odd, Nat.odd_iff] at hp1
              exact Nat.even_iff.mpr (by omega)
            have hlt₁ : 2 * k + 1 - (i.val + j.val) < W₁.length :=
              lt_of_not_exists_walk_of_even huv W₁ hcase2 hp1'
            obtain ⟨p₂, hp₂⟩ := exists_walk_genMycielskian hk1 ⟨W₂, rfl⟩ hij
              (Or.inl ⟨hp2, by omega⟩)
            obtain ⟨p₁, hp₁⟩ := exists_walk_genMycielskian hk1 ⟨W₁, rfl⟩ hij
              (Or.inr (by omega))
            refine ⟨p₂.append p₁.reverse, ?_, ?_⟩
            · simp only [Walk.length_append, Walk.length_reverse, hp₁, hp₂]
              omega
            · simp [Walk.mem_support_append_iff]

/-- If every pair of vertices in a nonempty graph `Γ` lies on a closed walk of length
`2 * k + 3`, then every pair of vertices in `genMycielskian k Γ` also lies on a closed walk of
length `2 * k + 3`. -/
theorem exists_closed_walk_genMycielskian {V : Type*} [Nonempty V] (k : ℕ)
    (Γ : SimpleGraph V)
    (hΓ : ∀ u v : V, ∃ w : Γ.Walk u u, w.length = 2 * k + 3 ∧ v ∈ w.support) :
    ∀ x y : GenMycielskianVert V k,
      ∃ w : (genMycielskian k Γ).Walk x x, w.length = 2 * k + 3 ∧ y ∈ w.support := by
  classical
  have hadj_of_vert : ∀ x : V, ∃ x' : V, Γ.Adj x x' := by
    intro x
    obtain ⟨wx, hwx, _⟩ := hΓ x x
    cases wx with
    | nil => simp at hwx
    | @cons _ x' _ hadj _ => exact ⟨x', hadj⟩
  intro x y
  rcases x with ⟨u, i⟩ | ⟨⟩ <;> rcases y with ⟨v, j⟩ | ⟨⟩
  · by_cases hij : i ≤ j
    · exact exists_closed_walk_genMycielskian_ordered k Γ hΓ u v i j hij
    · obtain ⟨w, hwlen, hu_mem⟩ :=
        exists_closed_walk_genMycielskian_ordered k Γ hΓ v u j i (le_of_not_ge hij)
      exact ⟨rotateClosedWalk w hu_mem, (rotateClosedWalk_length w hu_mem).trans hwlen,
        mem_rotateClosedWalk_support w hu_mem (Walk.start_mem_support w)⟩
  · obtain ⟨u', hu'⟩ := hadj_of_vert u
    obtain ⟨wsp, hwsp_len, hwsp_mem⟩ := exists_spine_closed_walk k hu'
    refine ⟨rotateClosedWalk wsp (hwsp_mem i), ?_, ?_⟩
    · exact (rotateClosedWalk_length wsp (hwsp_mem i)).trans hwsp_len
    · exact mem_rotateClosedWalk_support wsp (hwsp_mem i) (Walk.start_mem_support wsp)
  · obtain ⟨v', hv'⟩ := hadj_of_vert v
    obtain ⟨wsp, hwsp_len, hwsp_mem⟩ := exists_spine_closed_walk k hv'
    exact ⟨wsp, hwsp_len, hwsp_mem j⟩
  · obtain ⟨v₀⟩ := ‹Nonempty V›
    obtain ⟨v', hv'⟩ := hadj_of_vert v₀
    obtain ⟨wsp, hwsp_len, _⟩ := exists_spine_closed_walk k hv'
    exact ⟨wsp, hwsp_len, Walk.start_mem_support wsp⟩

/-- Every closed walk of odd length at most `ℓ` in a simple graph contains a simple cycle of odd
length at most `ℓ`. -/
theorem exists_isCycle_odd_length_le_of_closed_walk {V : Type*} {G : SimpleGraph V}
    {u : V} {w : G.Walk u u} (hodd : Odd w.length) {ℓ : ℕ} (hle : w.length ≤ ℓ) :
    ∃ (v : V) (c : G.Walk v v), c.IsCycle ∧ Odd c.length ∧ c.length ≤ ℓ := by
  obtain ⟨v, c, hc, hcodd, hcle, _⟩ := w.exists_isCycle_odd_length_le hodd
  exact ⟨v, c, hc, hcodd, hcle.trans hle⟩

/-- For every `k ≥ 0` and `t ≥ 3`, every pair of vertices in `iteratedGenMycielski k t` lies on
a simple cycle of length `2 * k + 3`. -/
theorem exists_cycle_iteratedGenMycielski (k : ℕ) :
    ∀ (t : ℕ), 3 ≤ t → ∀ (x y : IteratedGenMycielskiVert k t),
      ∃ c : (iteratedGenMycielski k t).Walk x x,
        c.IsCycle ∧ c.length = 2 * k + 3 ∧ y ∈ c.support
  | 0, ht, _, _ => by omega
  | 1, ht, _, _ => by omega
  | 2, ht, _, _ => by omega
  | 3, _, x, y => by
    classical
    have hadj01 : (⊤ : SimpleGraph (Fin 2)).Adj 0 1 := by decide
    obtain ⟨wsp, hwsp_len, _⟩ := exists_spine_closed_walk k hadj01
    have hgirth3 : (iteratedGenMycielski k 3).eoddGirth = ((2 * k + 3 : ℕ) : ℕ∞) :=
      eoddGirth_iteratedGenMycielski k 3 le_rfl
    have hc_base : wsp.IsCycle :=
      isCycle_of_length_eq_eoddGirth wsp (hwsp_len ▸ ⟨k + 1, by omega⟩) (hwsp_len ▸ hgirth3)
    have hcard_eq : wsp.support.tail.toFinset.card =
        Fintype.card (GenMycielskianVert (Fin 2) k) := by
      rw [List.toFinset_card_of_nodup hc_base.support_nodup, List.length_tail,
        Walk.length_support, hwsp_len, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin,
        Fintype.card_fin, Fintype.card_unit]
      omega
    have huniv : wsp.support.tail.toFinset = Finset.univ := Finset.eq_univ_of_card _ hcard_eq
    have hall : ∀ z : GenMycielskianVert (Fin 2) k, z ∈ wsp.support := by
      intro z
      have hz_mem : z ∈ wsp.support.tail.toFinset := huniv ▸ Finset.mem_univ z
      exact List.mem_of_mem_tail (List.mem_toFinset.mp hz_mem)
    let c := rotateClosedWalk wsp (hall x)
    have hclen : c.length = 2 * k + 3 := (rotateClosedWalk_length wsp (hall x)).trans hwsp_len
    exact ⟨c, isCycle_of_length_eq_eoddGirth c (hclen ▸ ⟨k + 1, by omega⟩) (hclen ▸ hgirth3),
      hclen, mem_rotateClosedWalk_support wsp (hall x) (hall y)⟩
  | t + 4, _, x, y => by
    have hne : Nonempty (IteratedGenMycielskiVert k (t + 3)) :=
      ⟨(Sum.inr () : GenMycielskianVert (IteratedGenMycielskiVert k (t + 2)) k)⟩
    have hclosed : ∀ u v : IteratedGenMycielskiVert k (t + 3),
        ∃ w : (iteratedGenMycielski k (t + 3)).Walk u u,
          w.length = 2 * k + 3 ∧ v ∈ w.support := by
      intro u v
      obtain ⟨c, _, hclen, hv⟩ := exists_cycle_iteratedGenMycielski k (t + 3) (by omega) u v
      exact ⟨c, hclen, hv⟩
    obtain ⟨w, hwlen, hy⟩ :=
      exists_closed_walk_genMycielskian k (iteratedGenMycielski k (t + 3)) hclosed x y
    have hgirth : (iteratedGenMycielski k (t + 4)).eoddGirth = ((2 * k + 3 : ℕ) : ℕ∞) :=
      eoddGirth_iteratedGenMycielski k (t + 4) (by omega)
    exact ⟨w, isCycle_of_length_eq_eoddGirth w (hwlen ▸ ⟨k + 1, by omega⟩) (hwlen ▸ hgirth),
      hwlen, hy⟩

/-! ### 5. Core / Induced-Subgraph Property of Iterated Generalized Mycielskians -/

/-- Every graph `J` with extended odd girth at least `2 * k + 3` that receives a homomorphism
from `iteratedGenMycielski k t` (`t ≥ 3`) contains `iteratedGenMycielski k t` as an induced
subgraph. -/
theorem isIndContained_of_hom_iteratedGenMycielski {W : Type*} (k t : ℕ) (ht : 3 ≤ t)
    {J : SimpleGraph W} (hJ : ((2 * k + 3 : ℕ) : ℕ∞) ≤ J.eoddGirth)
    (φ : iteratedGenMycielski k t →g J) :
    iteratedGenMycielski k t ⊴ J := by
  classical
  have hex_odd_walk : ∀ {x y : IteratedGenMycielskiVert k t}, x ≠ y →
      ∃ (p₁ : (iteratedGenMycielski k t).Walk x y) (p₂ : (iteratedGenMycielski k t).Walk x y),
        Odd p₁.length ∧ p₁.length + p₂.length = 2 * k + 3 := by
    intro x y hxy
    obtain ⟨c, _, hclen, hymem⟩ := exists_cycle_iteratedGenMycielski k t ht x y
    let q₁ := c.takeUntil y hymem
    let q₂ := (c.dropUntil y hymem).reverse
    have hq_sum : q₁.length + q₂.length = 2 * k + 3 := by
      have hspec : (c.takeUntil y hymem).append (c.dropUntil y hymem) = c := by simp
      calc q₁.length + q₂.length
        _ = (c.takeUntil y hymem).length + (c.dropUntil y hymem).length := by simp [q₁, q₂]
        _ = ((c.takeUntil y hymem).append (c.dropUntil y hymem)).length :=
          (Walk.length_append _ _).symm
        _ = c.length := congrArg Walk.length hspec
        _ = 2 * k + 3 := hclen
    have hpar : Odd q₁.length ∨ Odd q₂.length := by
      by_contra! hneven
      have hev := hneven.1.add hneven.2
      rw [hq_sum] at hev
      obtain ⟨m, hm⟩ := hev
      omega
    rcases hpar with hodd₁ | hodd₂
    · exact ⟨q₁, q₂, hodd₁, hq_sum⟩
    · exact ⟨q₂, q₁, hodd₂, Nat.add_comm _ _ ▸ hq_sum⟩
  have hinj : Function.Injective φ := by
    intro x y hφ
    by_contra hxy
    obtain ⟨p₁, p₂, hodd₁, hsum⟩ := hex_odd_walk hxy
    have hp₂_pos : 0 < p₂.length := by
      cases p₂ with
      | nil => exact absurd rfl hxy
      | cons _ _ => simp
    let wJ : J.Walk (φ x) (φ x) := (p₁.map φ).copy rfl hφ.symm
    have hwJ_len : wJ.length = p₁.length := by simp [wJ]
    have hle : J.eoddGirth ≤ (wJ.length : ℕ∞) :=
      wJ.eoddGirth_le_length_of_odd (hwJ_len ▸ hodd₁)
    rw [hwJ_len] at hle
    have hlt : ((p₁.length : ℕ) : ℕ∞) < ((2 * k + 3 : ℕ) : ℕ∞) :=
      ENat.natCast_lt_natCast.mpr (by omega)
    exact not_lt_of_ge (hJ.trans hle) hlt
  have hrefl : ∀ {x y : IteratedGenMycielskiVert k t},
      J.Adj (φ x) (φ y) → (iteratedGenMycielski k t).Adj x y := by
    intro x y hadjJ
    by_contra hnadj
    have hxy : x ≠ y := fun heq ↦ J.irrefl (heq ▸ hadjJ)
    obtain ⟨p₁, p₂, hodd₁, hsum⟩ := hex_odd_walk hxy
    have hp₁_ne_one : p₁.length ≠ 1 :=
      fun h1 ↦ hnadj (Walk.exists_length_eq_one_iff.mp ⟨p₁, h1⟩)
    rw [Nat.odd_iff] at hodd₁
    have hp₂_even : Even p₂.length := Nat.even_iff.mpr (by omega)
    let wJ : J.Walk (φ y) (φ y) := Walk.cons hadjJ.symm (p₂.map φ)
    have hwJ_len : wJ.length = p₂.length + 1 := by simp [wJ]
    have hwJ_odd : Odd wJ.length := hwJ_len ▸ hp₂_even.add_odd odd_one
    have hle : J.eoddGirth ≤ (wJ.length : ℕ∞) := wJ.eoddGirth_le_length_of_odd hwJ_odd
    rw [hwJ_len] at hle
    have hlt : ((p₂.length + 1 : ℕ) : ℕ∞) < ((2 * k + 3 : ℕ) : ℕ∞) :=
      ENat.natCast_lt_natCast.mpr (by omega)
    exact not_lt_of_ge (hJ.trans hle) hlt
  exact ⟨⟨⟨φ, hinj⟩, fun {x y} ↦ ⟨fun h ↦ hrefl h, fun h ↦ φ.map_rel h⟩⟩⟩

end Papers.arxiv_2609_25390
