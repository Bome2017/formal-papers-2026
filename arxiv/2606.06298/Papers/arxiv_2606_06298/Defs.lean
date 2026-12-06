module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuanqiu Huang, Licheng Zhang, "On the
   maximum number of edges of k-cacti", arXiv:2606.06298, https://arxiv.org/abs/2606.06298.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SimpleGraph.BiconnectedCycles
public import PaperLib.Combinatorics.CactusGraph.Basic
public import PaperLib.Combinatorics.GraphMinor.Contraction
public import Mathlib.Analysis.Complex.Exponential

import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Basic Definitions and Minor-Model Characterization for $k$-Cacti

This module formalizes the foundational definitions and preliminary equivalences for finite
$k$-cactus graphs from Yuanqiu Huang and Licheng Zhang, *On the maximum number of edges of
$k$-cacti* (`arXiv:2606.06298v2`).

## Main declarations

- `Papers.arxiv_2606_06298.IsKCactus`: the $k$-cactus property asserting
  `SimpleGraph.edgeCycleCount G e ≤ k` for every edge $e \in E(G)$, together with
  characterizations of $0$-cacti as forests (`IsAcyclic`) and connected $1$-cacti as cactus graphs
  (`SimpleGraph.IsCactus`).
- `Papers.arxiv_2606_06298.minorThreshold`: the excluded-clique threshold
  $R(k) = \min\{r \ge 3 : \lfloor e(r - 2)!\rfloor - 1 > k\}$ and its defining specification.
- `Papers.arxiv_2606_06298.isStepMinor_iff_isMinor`: equivalence between the step-minor
  formulation (vertex/edge deletions and edge contractions) and branch-set minor models on finite
  simple graphs.

## Source correspondence

Corresponds to Section 1 and Section 1.1 of `The_density_of_k-cacti_hz.tex` (`arXiv:2606.06298v2`):
- Section 1 (`The_density_of_k-cacti_hz.tex:81-87, 144-149`: `k`-cactus definition, $k = 0$ forest
  equivalence, $k = 1$ cactus equivalence, and threshold $R(k)$): `IsKCactus`,
  `isKCactus_zero_iff_isAcyclic`, `isKCactus_one_iff_isCactus`, `minorThreshold`,
  `three_le_minorThreshold`, `lt_floor_exp_mul_factorial_sub_one`, `minorThreshold_le_of_lt`.
- Section 1.1, Lemma 1.3 (`The_density_of_k-cacti_hz.tex:312-314`): `isStepMinor_iff_isMinor`.

## Formalization Notes

None in this module (see `README.md#formalization-notes` for `3 ≤ r` in Lemma 3.3 at
`The_density_of_k-cacti_hz.tex:875-881` and Lemma 3.4 at `The_density_of_k-cacti_hz.tex:895-901`,
and `[Nonempty V]` in Proposition 2.2 at `The_density_of_k-cacti_hz.tex:561-568`).

All results hold under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

universe u

namespace Papers.arxiv_2606_06298

open SimpleGraph

/-- A finite simple graph $G$ is a $k$-cactus if every edge of $G$ lies on at most $k$ simple
cycles of $G$. -/
def IsKCactus {V : Type*} [Fintype V] (G : SimpleGraph V) (k : ℕ) : Prop :=
  ∀ e ∈ G.edgeSet, G.edgeCycleCount e ≤ k

/-- Propositional equality unfolding `IsKCactus`. -/
theorem isKCactus_def {V : Type*} [Fintype V] (G : SimpleGraph V) (k : ℕ) :
    IsKCactus G k = (∀ e ∈ G.edgeSet, G.edgeCycleCount e ≤ k) := by
  rfl

/-- Defining characterization of a $k$-cactus via edge cycle multiplicities. -/
@[simp]
theorem isKCactus_iff {V : Type*} [Fintype V] (G : SimpleGraph V) (k : ℕ) :
    IsKCactus G k ↔ ∀ e ∈ G.edgeSet, G.edgeCycleCount e ≤ k := by
  rfl

/-- Monotonicity of the $k$-cactus property in the cycle-multiplicity bound $k$. -/
theorem IsKCactus.mono {V : Type*} [Fintype V] {G : SimpleGraph V} {k₁ k₂ : ℕ}
    (hk : k₁ ≤ k₂) (h : IsKCactus G k₁) : IsKCactus G k₂ :=
  fun e he ↦ (h e he).trans hk

/-- A finite simple graph is a $0$-cactus if and only if it is acyclic (a forest). -/
theorem isKCactus_zero_iff_isAcyclic {V : Type*} [Fintype V] (G : SimpleGraph V) :
    IsKCactus G 0 ↔ G.IsAcyclic := by
  classical
  constructor
  · intro h0 u c hc
    have hne : c.edges ≠ [] := by
      intro hempty
      have hlen : c.length = 0 := by rw [← Walk.length_edges, hempty]; rfl
      have h3 := hc.three_le_length
      omega
    obtain ⟨e, he⟩ := List.exists_mem_of_ne_nil c.edges hne
    let γ : SimpleCycle G := SimpleCycle.ofWalk c hc
    have heγ : e ∈ γ.edges := (SimpleCycle.mem_edges_ofWalk_iff c hc e).mpr he
    have heG : e ∈ G.edgeSet := γ.edges_subset_edgeSet heγ
    have hpos : 1 ≤ G.edgeCycleCount e := by
      rw [SimpleGraph.edgeCycleCount_def]
      exact Finset.card_pos.mpr ⟨γ, Finset.mem_filter.mpr ⟨G.mem_allSimpleCycles γ, heγ⟩⟩
    have hle := h0 e heG
    omega
  · intro hG e _
    rw [SimpleGraph.edgeCycleCount_def, hG.allSimpleCycles_eq_empty]
    simp

private lemma mem_edges_walk_iff_exists_getVert {W : Type*} {H : SimpleGraph W} {a b : W}
    (p : H.Walk a b) (e : Sym2 W) :
    e ∈ p.edges ↔ ∃ k, ∃ _ : k < p.length, e = s(p.getVert k, p.getVert (k + 1)) := by
  induction p with
  | nil => simp
  | @cons u v w hadj q ih =>
    simp only [Walk.edges_cons, List.mem_cons, Walk.length_cons, ih]
    constructor
    · rintro (rfl | ⟨k, hk, rfl⟩)
      · exact ⟨0, Nat.succ_pos _, by simp⟩
      · exact ⟨k + 1, Nat.succ_lt_succ hk, by simp⟩
    · rintro ⟨k, hk, rfl⟩
      cases k with
      | zero => exact Or.inl (by simp)
      | succ k => exact Or.inr ⟨k, Nat.lt_of_succ_lt_succ hk, by simp⟩

private lemma getElem_support_eq_getVert {W : Type*} {H : SimpleGraph W} {a b : W}
    (p : H.Walk a b) (i : ℕ) (hi : i < p.support.length) :
    p.support[i]'hi = p.getVert i := by
  induction p generalizing i with
  | nil =>
    simp only [Walk.support_nil, List.length_cons, List.length_nil] at hi
    obtain rfl : i = 0 := by omega
    rfl
  | @cons u v w hadj q ih =>
    cases i with
    | zero => rfl
    | succ j =>
      simp only [Walk.support_cons, List.length_cons] at hi
      exact ih j (by omega)

private lemma mem_edges_cycle_iff_tail {W : Type*} {H : SimpleGraph W} {x₀ : W}
    (c : H.Walk x₀ x₀) (hc : c.IsCycle) {n : ℕ} (hn : c.length = n + 2) (e : Sym2 W) :
    e ∈ c.edges ↔ ∃ k : Fin (n + 2),
      e = s((c.support.tail)[k.1]'(by simp [hn]),
            (c.support.tail)[((k + 1 : Fin (n + 2)) : ℕ)]'(by simp [hn])) := by
  have hm : 3 ≤ n + 2 := hn ▸ hc.three_le_length
  have htail_eq : ∀ i (hi : i < n + 2),
      (c.support.tail)[i]'(by simp [hn, hi]) = c.getVert (i + 1) := by
    intro i hi
    rw [List.getElem_tail, getElem_support_eq_getVert]
  have hlast : (c.support.tail)[n + 1]'(by simp [hn]) = x₀ := by
    rw [htail_eq (n + 1) (by omega), show n + 1 + 1 = c.length by omega, Walk.getVert_length]
  rw [mem_edges_walk_iff_exists_getVert]
  constructor
  · rintro ⟨k, hk, rfl⟩
    by_cases hk0 : k = 0
    · subst hk0
      refine ⟨⟨n + 1, by omega⟩, ?_⟩
      have hnext : ((⟨n + 1, by omega⟩ + 1 : Fin (n + 2)) : ℕ) = 0 := by
        change (n + 1 + 1) % (n + 2) = 0
        exact Nat.mod_self (n + 2)
      simp only [Walk.getVert_zero, hlast, hnext, htail_eq 0 (by omega)]
    · refine ⟨⟨k - 1, by omega⟩, ?_⟩
      have hnext : ((⟨k - 1, by omega⟩ + 1 : Fin (n + 2)) : ℕ) = k := by
        change (k - 1 + 1) % (n + 2) = k
        rw [show k - 1 + 1 = k by omega, Nat.mod_eq_of_lt (by omega)]
      rw [htail_eq (k - 1) (by omega), show k - 1 + 1 = k by omega]
      simp only [hnext, htail_eq k (by omega)]
  · rintro ⟨k, rfl⟩
    by_cases hklast : k.1 = n + 1
    · refine ⟨0, by omega, ?_⟩
      have hnext : ((k + 1 : Fin (n + 2)) : ℕ) = 0 := by
        change (k.1 + 1) % (n + 2) = 0
        rw [hklast, show n + 1 + 1 = n + 2 by omega, Nat.mod_self]
      simp only [hklast, hlast, Walk.getVert_zero, hnext, htail_eq 0 (by omega)]
    · refine ⟨k.1 + 1, by omega, ?_⟩
      have hnext : ((k + 1 : Fin (n + 2)) : ℕ) = k.1 + 1 := by
        change (k.1 + 1) % (n + 2) = k.1 + 1
        exact Nat.mod_eq_of_lt (by omega)
      rw [htail_eq k.1 k.2]
      simp only [hnext, htail_eq (k.1 + 1) (by omega)]

private lemma nonempty_cycleGraph_iso_of_spanning_cycle {W : Type*} {H : SimpleGraph W}
    {x₀ : W} (c : H.Walk x₀ x₀) (hc : c.IsCycle)
    (hedge : ∀ f ∈ H.edgeSet, f ∈ c.edges) (hsupp : ∀ z : W, z ∈ c.support) :
    Nonempty (H ≃g cycleGraph c.length) := by
  have hm : 3 ≤ c.length := hc.three_le_length
  obtain ⟨n, hn⟩ : ∃ n, c.length = n + 2 := ⟨c.length - 2, by omega⟩
  rw [hn]
  let g : Fin (n + 2) → W := fun i ↦ (c.support.tail)[i.1]'(by simp [hn])
  have hg_inj : Function.Injective g := by
    intro i j hij
    ext
    exact hc.support_nodup.getElem_inj_iff.mp hij
  have hg_surj : Function.Surjective g := by
    intro z
    have hz : z ∈ c.support := hsupp z
    have hmem_tail : z ∈ c.support.tail := by
      have hsup_eq : c.support = x₀ :: c.support.tail := by
        cases hsup : c.support with
        | nil => exact absurd hsup (List.ne_nil_of_length_pos (by simp))
        | cons a tl =>
          have ha : a = x₀ := by
            have h0 := getElem_support_eq_getVert c 0 (by simp)
            simpa only [hsup, List.getElem_cons_zero, Walk.getVert_zero] using h0
          simp [ha]
      rw [hsup_eq, List.mem_cons] at hz
      rcases hz with hzx₀ | htl
      · have hlast : c.support.tail[n + 1]'(by simp [hn]) = x₀ := by
          rw [List.getElem_tail, getElem_support_eq_getVert,
              show n + 1 + 1 = c.length by omega, Walk.getVert_length]
        exact List.mem_iff_getElem.mpr ⟨n + 1, by simp [hn], hlast.trans hzx₀.symm⟩
      · exact htl
    obtain ⟨idx, hidx, rfl⟩ := List.mem_iff_getElem.mp hmem_tail
    exact ⟨⟨idx, by simpa [hn] using hidx⟩, rfl⟩
  let eEquiv : Fin (n + 2) ≃ W := Equiv.ofBijective g ⟨hg_inj, hg_surj⟩
  have he_apply : ∀ i : Fin (n + 2), eEquiv i = g i := fun i ↦ Equiv.ofBijective_apply _ _ i
  let φ : cycleGraph (n + 2) ≃g H :=
    { toEquiv := eEquiv
      map_rel_iff' := by
        intro i j
        change H.Adj (eEquiv i) (eEquiv j) ↔ (cycleGraph (n + 2)).Adj i j
        rw [he_apply, he_apply, cycleGraph_adj]
        have hmem_iff : H.Adj (g i) (g j) ↔ s(g i, g j) ∈ c.edges :=
          ⟨fun hadj ↦ hedge _ (H.mem_edgeSet.mpr hadj),
           fun hmem ↦ H.mem_edgeSet.mp (c.edges_subset_edgeSet hmem)⟩
        rw [hmem_iff, mem_edges_cycle_iff_tail c hc hn]
        constructor
        · rintro ⟨k, heq⟩
          rcases Sym2.eq_iff.mp heq with ⟨hi, hj⟩ | ⟨hi, hj⟩
          · obtain rfl := hg_inj hi
            obtain rfl := hg_inj hj
            exact Or.inr (add_sub_cancel_left i 1)
          · obtain rfl := hg_inj hi
            obtain rfl := hg_inj hj
            exact Or.inl (add_sub_cancel_left j 1)
        · rintro (hsub | hsub)
          · have hij : i = j + 1 := by rw [← hsub]; abel
            subst hij
            exact ⟨j, Sym2.eq_swap⟩
          · have hji : j = i + 1 := by rw [← hsub]; abel
            subst hji
            exact ⟨i, rfl⟩ }
  exact ⟨φ.symm⟩

private lemma isCycle_induce_of_isCycle {W : Type*} {H : SimpleGraph W} (B : Set W) {w : W}
    (c : H.Walk w w) (hc : c.IsCycle) (hw : ∀ x ∈ c.support, x ∈ B) :
    (c.induce B hw).IsCycle := by
  let emb : H.induce B ↪g H := Embedding.induce B
  let cB : (H.induce B).Walk ⟨w, hw w c.start_mem_support⟩ ⟨w, hw w c.start_mem_support⟩ :=
    c.induce B hw
  have hmap : cB.map emb.toHom = c := Walk.map_induce c hw
  rw [Walk.isCycle_def]
  refine ⟨⟨?_⟩, ?_, ?_⟩
  · have hed : (cB.map emb.toHom).edges = cB.edges.map (Sym2.map emb) := Walk.edges_map _ _
    have hnd : (cB.edges.map (Sym2.map emb)).Nodup := by
      rw [← hed, hmap]
      exact hc.edges_nodup
    exact List.Nodup.of_map _ hnd
  · intro hnil
    have hmap' : (c.induce B hw).map emb.toHom = c := hmap
    rw [hnil, Walk.map_nil] at hmap'
    exact hc.ne_nil hmap'.symm
  · have hsup : (cB.map emb.toHom).support.tail = cB.support.tail.map emb := by
      rw [Walk.support_map]
      cases cB.support <;> rfl
    have hnd : (cB.support.tail.map emb).Nodup := by
      rw [← hsup, hmap]
      exact hc.support_nodup
    exact List.Nodup.of_map _ hnd

private lemma edges_simpleCycle_cycleGraph {i : ℕ} (hi : 3 ≤ i)
    (γ : SimpleCycle (cycleGraph i)) :
    γ.edges = (cycleGraph i).edgeFinset := by
  classical
  obtain ⟨n, rfl⟩ : ∃ n, i = n + 2 := ⟨i - 2, by omega⟩
  have hdeg_le : ∀ x : Fin (n + 2),
      ((cycleGraph (n + 2)).edgeFinset.filter fun e ↦ x ∈ e).card ≤ 2 := by
    intro x
    have hsub : ((cycleGraph (n + 2)).edgeFinset.filter fun e ↦ x ∈ e) ⊆
        {s(x, x + 1), s(x, x - 1)} := by
      intro e he
      simp only [Finset.mem_filter, mem_edgeFinset] at he
      rcases he with ⟨heG, hxe⟩
      obtain ⟨y, rfl⟩ := Sym2.mem_iff_exists.mp hxe
      have hadj : (cycleGraph (n + 2)).Adj x y := (cycleGraph (n + 2)).mem_edgeSet.mp heG
      rw [cycleGraph_adj] at hadj
      simp only [Finset.mem_insert, Finset.mem_singleton]
      rcases hadj with hxy | hyx
      · right
        exact congrArg (s(x, ·)) (by rw [← hxy]; abel)
      · left
        exact congrArg (s(x, ·)) (by rw [← hyx]; abel)
    exact (Finset.card_le_card hsub).trans (Finset.card_insert_le _ _)
  have hinc_eq : ∀ x : Fin (n + 2), (∃ e ∈ γ.edges, x ∈ e) →
      (γ.edges.filter fun e ↦ x ∈ e) =
        ((cycleGraph (n + 2)).edgeFinset.filter fun e ↦ x ∈ e) := by
    intro x hx
    apply Finset.eq_of_subset_of_card_le
    · intro e he
      simp only [Finset.mem_filter, mem_edgeFinset] at he ⊢
      exact ⟨γ.edges_subset_edgeSet he.1, he.2⟩
    · rw [γ.card_edges_incident_of_mem hx]
      exact hdeg_le x
  have hne : γ.edges.Nonempty := by
    rw [← Finset.card_pos, ← γ.length_def]
    have := γ.three_le_length
    omega
  obtain ⟨e₀, he₀⟩ := hne
  have hex₀ : ∃ x₀ : Fin (n + 2), x₀ ∈ e₀ := by
    induction e₀ using Sym2.ind with
    | _ a b => exact ⟨a, Sym2.mem_mk_left a b⟩
  obtain ⟨x₀, hx₀⟩ := hex₀
  have hconn : (cycleGraph (n + 2)).Connected := (isCactus_cycleGraph hi).1
  have hall_inc : ∀ x : Fin (n + 2), ∃ e ∈ γ.edges, x ∈ e := by
    intro x
    obtain ⟨p⟩ := hconn.preconnected x x₀
    induction p with
    | nil => exact ⟨e₀, he₀, hx₀⟩
    | @cons a b _ hadj _ ih =>
      have hmem_filt : s(a, b) ∈ (cycleGraph (n + 2)).edgeFinset.filter (fun e ↦ b ∈ e) := by
        simp only [Finset.mem_filter, mem_edgeFinset]
        exact ⟨(cycleGraph (n + 2)).mem_edgeSet.mpr hadj, Sym2.mem_mk_right a b⟩
      rw [← hinc_eq b (ih hx₀), Finset.mem_filter] at hmem_filt
      exact ⟨s(a, b), hmem_filt.1, Sym2.mem_mk_left a b⟩
  ext e
  constructor
  · intro he
    exact mem_edgeFinset.mpr (γ.edges_subset_edgeSet he)
  · intro he
    have hex : ∃ x : Fin (n + 2), x ∈ e := by
      induction e using Sym2.ind with
      | _ a b => exact ⟨a, Sym2.mem_mk_left a b⟩
    obtain ⟨x, hx⟩ := hex
    have hmem_filt : e ∈ (cycleGraph (n + 2)).edgeFinset.filter (fun f ↦ x ∈ f) :=
      Finset.mem_filter.mpr ⟨he, hx⟩
    rw [← hinc_eq x (hall_inc x), Finset.mem_filter] at hmem_filt
    exact hmem_filt.1

private lemma support_cycle_subset_block_of_mem_edges {W : Type*} {H : SimpleGraph W}
    {B : Set W} (hB : H.IsBlock B) {u v : W} (hadj : H.Adj u v) (huB : u ∈ B) (hvB : v ∈ B)
    {w : W} (c : H.Walk w w) (hc : c.IsCycle) (huv_c : s(u, v) ∈ c.edges) :
    ∀ x ∈ c.support, x ∈ B := by
  let S : Set W := {x | x ∈ c.support}
  have hS_conn : (H.induce S).Connected := c.connected_induce_support
  have hsub2 : c.toSubgraph.coe.IsVertexConnected 2 := hc.isVertexConnected_two_toSubgraph
  have hsub_nocut : ∀ z : c.toSubgraph.verts, ¬c.toSubgraph.coe.IsCutVertex z :=
    (isVertexConnected_two_iff.mp hsub2).2.2
  have hS_nocut : ∀ z : S, ¬(H.induce S).IsCutVertex z := by
    intro z hz_cut
    rw [isCutVertex_iff_exists_forall_walk_mem_support] at hz_cut
    obtain ⟨a, b, haz, hbz, -, hall⟩ := hz_cut
    let z' : c.toSubgraph.verts := ⟨z.1, by simp [S, z.2]⟩
    let a' : c.toSubgraph.verts := ⟨a.1, by simp [S, a.2]⟩
    let b' : c.toSubgraph.verts := ⟨b.1, by simp [S, b.2]⟩
    apply hsub_nocut z'
    rw [isCutVertex_iff_exists_forall_walk_mem_support]
    have hsub_conn : c.toSubgraph.coe.Connected := (isVertexConnected_two_iff.mp hsub2).2.1
    have haz' : a' ≠ z' := fun h ↦ haz (Subtype.ext (congrArg (·.1) h))
    have hbz' : b' ≠ z' := fun h ↦ hbz (Subtype.ext (congrArg (·.1) h))
    refine ⟨a', b', haz', hbz', hsub_conn.preconnected a' b', ?_⟩
    intro p
    let f : c.toSubgraph.coe →g H.induce S :=
      { toFun := fun ⟨xval, hx⟩ ↦ ⟨xval, by rwa [Walk.verts_toSubgraph] at hx⟩
        map_rel' := fun {x y} hxy ↦ c.toSubgraph.adj_sub hxy }
    have hz_mem := hall (p.map f)
    rw [Walk.support_map, List.mem_map] at hz_mem
    obtain ⟨y, hy, hyz⟩ := hz_mem
    have hyz' : y = z' := Subtype.ext (congrArg (·.1) hyz)
    exact hyz' ▸ hy
  obtain ⟨B', hB', hSB'⟩ := exists_isBlock_superset hS_conn hS_nocut
  have huS : u ∈ S := c.fst_mem_support_of_mem_edges huv_c
  have hvS : v ∈ S := c.snd_mem_support_of_mem_edges huv_c
  have hBB' : B = B' := hB.eq_of_adj_mem hB' hadj huB hvB (hSB' huS) (hSB' hvS)
  subst hBB'
  exact fun x hx ↦ hSB' hx

/-- On connected finite simple graphs, $1$-cacti coincide with cactus graphs. -/
theorem isKCactus_one_iff_isCactus {V : Type*} [Fintype V] {G : SimpleGraph V}
    (hG : G.Connected) : IsKCactus G 1 ↔ G.IsCactus := by
  classical
  constructor
  · intro h1
    rw [SimpleGraph.isCactus_iff]
    refine ⟨hG, fun B hB ↦ ?_⟩
    by_cases hle1 : B.ncard ≤ 1
    · left
      rcases (Set.ncard_le_one_iff_eq B.toFinite).mp hle1 with rfl | ⟨x, rfl⟩
      · exact Set.subsingleton_empty
      · exact Set.subsingleton_singleton
    by_cases heq2 : B.ncard = 2
    · exact Or.inr (Or.inl ⟨hB, heq2⟩)
    · right; right
      have hB3 : 3 ≤ B.ncard := by omega
      have hB_encard : (3 : ℕ∞) ≤ B.encard := by
        rw [← B.toFinite.cast_ncard_eq]
        exact_mod_cast hB3
      let H := G.induce B
      have hH2 : H.IsVertexConnected 2 := hB.isVertexConnected_two hB_encard
      have hcardB : Fintype.card B = B.ncard := by
        rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq]
      have h1lt : 1 < Fintype.card B := by omega
      obtain ⟨x₀, y₀, hxy⟩ := Fintype.exists_pair_of_one_lt_card h1lt
      obtain ⟨c, hc, -⟩ := hH2.exists_isCycle_mem_support hxy
      have hlen_pos : 0 < c.length := by
        have := hc.three_le_length
        omega
      let e₀ : Sym2 B := s(c.getVert 0, c.getVert 1)
      have he₀_c : e₀ ∈ c.edges :=
        (mem_edges_walk_iff_exists_getVert c e₀).mpr ⟨0, hlen_pos, rfl⟩
      have he₀_H : e₀ ∈ H.edgeSet := c.edges_subset_edgeSet he₀_c
      have hx₀_e₀ : x₀ ∈ e₀ := by
        change x₀ ∈ s(c.getVert 0, c.getVert 1)
        rw [Walk.getVert_zero]
        exact Sym2.mem_mk_left _ _
      let emb : H ↪g G := Embedding.induce B
      have hedge : ∀ f ∈ H.edgeSet, f ∈ c.edges := by
        intro f hf_H
        by_contra hf_not
        obtain ⟨c', hc', he₀_c', hf_c'⟩ :=
          hH2.exists_isCycle_mem_edges_mem_edges he₀_H hf_H hx₀_e₀
        let γ : SimpleCycle G := SimpleCycle.ofWalk (c.map emb.toHom) (hc.map emb.injective)
        let γ' : SimpleCycle G := SimpleCycle.ofWalk (c'.map emb.toHom) (hc'.map emb.injective)
        let eG : Sym2 V := e₀.map emb
        have heG_γ : eG ∈ γ.edges := by
          rw [SimpleCycle.mem_edges_ofWalk_iff, Walk.edges_map]
          exact List.mem_map_of_mem he₀_c
        have heG_γ' : eG ∈ γ'.edges := by
          rw [SimpleCycle.mem_edges_ofWalk_iff, Walk.edges_map]
          exact List.mem_map_of_mem he₀_c'
        have heG_G : eG ∈ G.edgeSet := γ.edges_subset_edgeSet heG_γ
        have hγ_ne : γ ≠ γ' := by
          intro heq
          have hfG_γ' : f.map emb ∈ γ'.edges := by
            rw [SimpleCycle.mem_edges_ofWalk_iff, Walk.edges_map]
            exact List.mem_map_of_mem hf_c'
          rw [← heq, SimpleCycle.mem_edges_ofWalk_iff, Walk.edges_map] at hfG_γ'
          obtain ⟨f', hf'_c, hf'_eq⟩ := List.mem_map.mp hfG_γ'
          have hff' : f' = f := Sym2.map.injective emb.injective hf'_eq
          exact hf_not (hff' ▸ hf'_c)
        have hsub : ({γ, γ'} : Finset (SimpleCycle G)) ⊆
            G.allSimpleCycles.filter (fun δ ↦ eG ∈ δ.edges) := by
          intro δ hδ
          simp only [Finset.mem_insert, Finset.mem_singleton] at hδ
          rcases hδ with rfl | rfl
          · exact Finset.mem_filter.mpr ⟨G.mem_allSimpleCycles γ, heG_γ⟩
          · exact Finset.mem_filter.mpr ⟨G.mem_allSimpleCycles γ', heG_γ'⟩
        have h2le : 2 ≤ G.edgeCycleCount eG := by
          rw [SimpleGraph.edgeCycleCount_def]
          have hpair : ({γ, γ'} : Finset (SimpleCycle G)).card = 2 := Finset.card_pair hγ_ne
          exact hpair ▸ Finset.card_le_card hsub
        have hle := h1 eG heG_G
        omega
      have hsupp : ∀ z : B, z ∈ c.support := by
        intro z
        have hex_ne : ∃ w : B, z ≠ w := by
          by_cases hzx : z = x₀
          · exact ⟨y₀, hzx ▸ hxy⟩
          · exact ⟨x₀, hzx⟩
        obtain ⟨w, hzw⟩ := hex_ne
        obtain ⟨u, hzu⟩ := (hB.connected.preconnected z w).nonempty_neighborSet_left hzw
        have hmem_c : s(z, u) ∈ c.edges := hedge _ (H.mem_edgeSet.mpr hzu)
        exact c.fst_mem_support_of_mem_edges hmem_c
      exact ⟨hB, c.length, hc.three_le_length,
        nonempty_cycleGraph_iso_of_spanning_cycle c hc hedge hsupp⟩
  · intro hCac e heG
    induction e using Sym2.ind with
    | _ u v =>
      have hadj : G.Adj u v := G.mem_edgeSet.mp heG
      obtain ⟨B, hB, huvB⟩ := hadj.exists_isBlock_superset_pair
      have huB : u ∈ B := huvB (by simp)
      have hvB : v ∈ B := huvB (by simp)
      rw [SimpleGraph.edgeCycleCount_def]
      apply Finset.card_le_one.mpr
      intro γ₁ hγ₁ γ₂ hγ₂
      have he₁ : s(u, v) ∈ γ₁.edges := (Finset.mem_filter.mp hγ₁).2
      have he₂ : s(u, v) ∈ γ₂.edges := (Finset.mem_filter.mp hγ₂).2
      have hchar : ∀ γ : SimpleCycle G, s(u, v) ∈ γ.edges →
          ∀ f : Sym2 V, f ∈ γ.edges ↔
            ∃ eB ∈ (G.induce B).edgeSet, f = eB.map Subtype.val := by
        intro γ heγ
        obtain ⟨w, c, hc, rfl⟩ := γ.exists_ofWalk_eq
        have he_c : s(u, v) ∈ c.edges := (SimpleCycle.mem_edges_ofWalk_iff c hc _).mp heγ
        have hsupp_B : ∀ x ∈ c.support, x ∈ B :=
          support_cycle_subset_block_of_mem_edges hB hadj huB hvB c hc he_c
        have hB3 : 3 ≤ B.ncard := by
          have hsub_fin : c.support.tail.toFinset.card = c.length := by
            rw [List.toFinset_card_of_nodup hc.support_nodup]
            simp
          have hsub_B : (↑c.support.tail.toFinset : Set V) ⊆ B := by
            intro x hx
            simp only [Finset.mem_coe, List.mem_toFinset] at hx
            exact hsupp_B x (List.mem_of_mem_tail hx)
          have hle_ncard : c.length ≤ B.ncard := by
            have h1 : (↑c.support.tail.toFinset : Set V).ncard ≤ B.ncard :=
              Set.ncard_le_ncard hsub_B B.toFinite
            rwa [Set.ncard_coe_finset, hsub_fin] at h1
          have := hc.three_le_length
          omega
        have hCycB : G.IsCycleBlock B := by
          rcases hCac.2 B hB with hsub | hedgeB | hcycB
          · exfalso
            obtain ⟨a, ha⟩ := hB.nonempty
            have hBeq : B = {a} := hsub.eq_singleton_of_mem ha
            rw [hBeq, Set.ncard_singleton] at hB3
            omega
          · exfalso
            have := hedgeB.2
            omega
          · exact hcycB
        obtain ⟨_, i, hi, ⟨ψ⟩⟩ := hCycB
        let emb : G.induce B ↪g G := Embedding.induce B
        let cB := c.induce B hsupp_B
        have hcB : cB.IsCycle := isCycle_induce_of_isCycle B c hc hsupp_B
        let c_cyc := cB.map ψ.toHom
        have hc_cyc : c_cyc.IsCycle := hcB.map ψ.injective
        have hedges_cyc : (SimpleCycle.ofWalk c_cyc hc_cyc).edges = (cycleGraph i).edgeFinset :=
          edges_simpleCycle_cycleGraph hi (SimpleCycle.ofWalk c_cyc hc_cyc)
        have hB_edges : ∀ eB : Sym2 B, eB ∈ cB.edges ↔ eB ∈ (G.induce B).edgeSet := by
          intro eB
          constructor
          · exact fun h ↦ cB.edges_subset_edgeSet h
          · intro heB
            have hψ : eB.map ψ ∈ (cycleGraph i).edgeFinset := by
              rw [mem_edgeFinset]
              induction eB using Sym2.ind with
              | _ a b =>
                exact (cycleGraph i).mem_edgeSet.mpr
                  (ψ.map_adj_iff.mpr ((G.induce B).mem_edgeSet.mp heB))
            rw [← hedges_cyc, SimpleCycle.mem_edges_ofWalk_iff, Walk.edges_map] at hψ
            obtain ⟨eB', heB'_cB, heB'_eq⟩ := List.mem_map.mp hψ
            have heq' : eB' = eB := Sym2.map.injective ψ.injective heB'_eq
            exact heq' ▸ heB'_cB
        intro f
        rw [SimpleCycle.mem_edges_ofWalk_iff]
        have hedges_eq : (cB.map emb.toHom).edges = c.edges :=
          congrArg Walk.edges (Walk.map_induce c hsupp_B)
        rw [← hedges_eq, Walk.edges_map, List.mem_map]
        refine ⟨fun ⟨eB, heB, heq⟩ ↦ ⟨eB, (hB_edges eB).mp heB, heq.symm⟩,
                fun ⟨eB, heB, heq⟩ ↦ ⟨eB, (hB_edges eB).mpr heB, heq.symm⟩⟩
      ext f
      rw [hchar γ₁ he₁ f, hchar γ₂ he₂ f]

private lemma exists_minorThreshold_admissible (k : ℕ) :
    ∃ r : ℕ, 3 ≤ r ∧ (k : ℤ) < ⌊Real.exp 1 * ((r - 2).factorial : ℝ)⌋ - 1 := by
  refine ⟨k + 4, by omega, ?_⟩
  have hexp : (2 : ℝ) < Real.exp 1 := by
    have h := Real.exp_one_gt_d9
    linarith
  have hfac_nat : k + 2 ≤ (k + 2).factorial := Nat.self_le_factorial (k + 2)
  have hfac : ((k + 2 : ℕ) : ℝ) ≤ ((k + 2).factorial : ℝ) := by exact_mod_cast hfac_nat
  have hpos : (0 : ℝ) < ((k + 2).factorial : ℝ) := by positivity
  have hprod : ((k + 2 : ℤ) : ℝ) ≤ Real.exp 1 * ((k + 2).factorial : ℝ) := by
    have h1 : (2 : ℝ) * ((k + 2 : ℕ) : ℝ) ≤ Real.exp 1 * ((k + 2).factorial : ℝ) := by
      nlinarith
    push_cast at h1 ⊢
    linarith
  have hfl : (k + 2 : ℤ) ≤ ⌊Real.exp 1 * (((k + 4 - 2).factorial : ℕ) : ℝ)⌋ := by
    simpa using Int.le_floor.mpr hprod
  omega

/-- Excluded-complete-minor threshold
$R(k) = \min\{r \ge 3 : \lfloor e(r - 2)!\rfloor - 1 > k\}$. -/
noncomputable def minorThreshold (k : ℕ) : ℕ :=
  @Nat.find _ (Classical.decPred _) (exists_minorThreshold_admissible k)

/-- Every excluded-minor threshold $R(k)$ is at least $3$. -/
theorem three_le_minorThreshold (k : ℕ) : 3 ≤ minorThreshold k := by
  exact (@Nat.find_spec _ (Classical.decPred _) (exists_minorThreshold_admissible k)).1

/-- The threshold $R(k)$ satisfies $\lfloor e(R(k) - 2)!\rfloor - 1 > k$. -/
theorem lt_floor_exp_mul_factorial_sub_one (k : ℕ) :
    (k : ℤ) < ⌊Real.exp 1 * ((minorThreshold k - 2).factorial : ℝ)⌋ - 1 := by
  exact (@Nat.find_spec _ (Classical.decPred _) (exists_minorThreshold_admissible k)).2

/-- Minimality of $R(k)$: any $r \ge 3$ with $\lfloor e(r - 2)!\rfloor - 1 > k$ satisfies
$R(k) \le r$. -/
theorem minorThreshold_le_of_lt {k r : ℕ} (hr : 3 ≤ r)
    (hk : (k : ℤ) < ⌊Real.exp 1 * ((r - 2).factorial : ℝ)⌋ - 1) :
    minorThreshold k ≤ r := by
  exact @Nat.find_min' _ (Classical.decPred _) (exists_minorThreshold_admissible k) _ ⟨hr, hk⟩

/-- Any integer $r$ with $3 \le r < R(k)$ satisfies $\lfloor e(r - 2)!\rfloor - 1 \le k$. -/
theorem floor_exp_mul_factorial_sub_one_le_of_lt_minorThreshold {k r : ℕ} (hr : 3 ≤ r)
    (hlt : r < minorThreshold k) :
    ⌊Real.exp 1 * ((r - 2).factorial : ℝ)⌋ - 1 ≤ (k : ℤ) := by
  by_contra h
  push Not at h
  exact absurd (minorThreshold_le_of_lt hr h) (by omega)

/-- Exact evaluation $R(0) = 3$: forests exclude $K_3$ minors. -/
@[simp]
theorem minorThreshold_zero : minorThreshold 0 = 3 := by
  apply le_antisymm _ (three_le_minorThreshold 0)
  apply minorThreshold_le_of_lt (le_refl 3)
  have hfl : (2 : ℤ) ≤ ⌊Real.exp 1 * (((3 - 2).factorial : ℕ) : ℝ)⌋ := by
    apply Int.le_floor.mpr
    have := Real.exp_one_gt_d9
    norm_num
    linarith
  omega

/-- Exact evaluation $R(1) = 4$: $1$-cacti exclude $K_4$ minors. -/
@[simp]
theorem minorThreshold_one : minorThreshold 1 = 4 := by
  have hle : minorThreshold 1 ≤ 4 := by
    apply minorThreshold_le_of_lt (by omega)
    have hfl : (5 : ℤ) ≤ ⌊Real.exp 1 * (((4 - 2).factorial : ℕ) : ℝ)⌋ := by
      apply Int.le_floor.mpr
      have := Real.exp_one_gt_d9
      norm_num
      linarith
    omega
  have hge3 := three_le_minorThreshold 1
  have hne3 : minorThreshold 1 ≠ 3 := by
    intro h3
    have hspec := lt_floor_exp_mul_factorial_sub_one 1
    rw [h3] at hspec
    have hfl_lt : ⌊Real.exp 1 * (((3 - 2).factorial : ℕ) : ℝ)⌋ < 3 := by
      apply Int.floor_lt.mpr
      have := Real.exp_one_lt_d9
      norm_num
      linarith
    omega
  omega

/-- Equivalence between finite step-minors (deletions and edge contractions) and branch-set minor
models. -/
theorem isStepMinor_iff_isMinor {W V : Type u} [Finite W] [Finite V]
    {H : SimpleGraph W} {G : SimpleGraph V} :
    SimpleGraph.IsStepMinor H G ↔ SimpleGraph.IsMinor H G :=
  SimpleGraph.isMinor_iff_isStepMinor.symm

end Papers.arxiv_2606_06298
