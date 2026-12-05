module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lorenzo Battini, Marko Milenković, "ETH
   Flippers Approach to Parallel Reconfiguration of Triangulations: SAT formulation and
   Heuristics", arXiv:2603.22456, https://arxiv.org/abs/2603.22456. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import TauCeti.Combinatorics.SimpleGraph.Coloring.Edge
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Data.Finset.Card

/-!
# Vizing's Theorem (Misra–Gries 1992 Edge Coloring Algorithm)

Proves Vizing's theorem (`G.EdgeColorable (G.maxDegree + 1)`) via the constructive fan-and-Kempe-
chain argument of Misra and Gries (1992), invoked in Section 6 (`main.tex:399`) to guarantee that
at least one quarter of the target-introducing flippable edges in the dual conflict graph (`Δ ≤ 3`)
can be flipped simultaneously in a single parallel flip round.

## Main results

* `Papers.arxiv_2603_22456.vizing_edgeColorable`: every finite simple graph `G` is
  `(G.maxDegree + 1)`-edge-colorable (`G.EdgeColorable (G.maxDegree + 1)`).
* `Papers.arxiv_2603_22456.vizing_chromaticIndex_le`: `G.chromaticIndex ≤ G.maxDegree + 1`.
-/

public section

namespace Papers.arxiv_2603_22456

open Finset SimpleGraph

section MisraGries

variable {V : Type*} {k : ℕ}

/-- A partial proper `k`-edge-coloring of `G`, represented as a total function
`Sym2 V → Option (Fin k)`. -/
private def IsPartialColoring (G : SimpleGraph V) (col : Sym2 V → Option (Fin k)) : Prop :=
  (∀ e a, col e = some a → e ∈ G.edgeSet) ∧
    ∀ x y z a, col s(x, y) = some a → col s(x, z) = some a → y = z

/-- Color `a` is free (unused) at vertex `x` under partial coloring `col`. -/
private def IsFree (col : Sym2 V → Option (Fin k)) (x : V) (a : Fin k) : Prop :=
  ∀ y : V, col s(x, y) ≠ some a

private theorem nodup_getElem_inj {α : Type*} {L : List α} (hn : L.Nodup)
    {i j : ℕ} (hi : i < L.length) (hj : j < L.length) (h : L[i] = L[j]) : i = j :=
  congrArg Fin.val ((List.nodup_iff_injective_getElem.mp hn) (a₁ := ⟨i, hi⟩) (a₂ := ⟨j, hj⟩) h)

/-- Every vertex of `G` has at least one free color whenever `G.maxDegree + 1 ≤ k`. -/
private theorem exists_free_color [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (hk : G.maxDegree + 1 ≤ k)
    {col : Sym2 V → Option (Fin k)} (hcol : IsPartialColoring G col) (x : V) :
    ∃ a : Fin k, IsFree col x a := by
  classical
  let used : Finset (Fin k) :=
    (G.neighborFinset x).biUnion fun y ↦
      match col s(x, y) with
      | some a => {a}
      | none => ∅
  have hcard_used : used.card < (Finset.univ : Finset (Fin k)).card := by
    have h1 : used.card ≤ (G.neighborFinset x).card := by
      calc used.card
          ≤ ∑ y ∈ G.neighborFinset x,
              (match col s(x, y) with | some a => ({a} : Finset (Fin k)) | none => ∅).card :=
            Finset.card_biUnion_le
        _ ≤ ∑ _y ∈ G.neighborFinset x, 1 := by
            refine Finset.sum_le_sum fun y _ ↦ ?_
            cases col s(x, y) <;> simp
        _ = (G.neighborFinset x).card := by simp
    have h2 : (G.neighborFinset x).card = G.degree x := rfl
    have h3 : G.degree x ≤ G.maxDegree := G.degree_le_maxDegree x
    rw [Finset.card_univ, Fintype.card_fin]
    omega
  obtain ⟨a, -, ha_not⟩ := Finset.exists_mem_notMem_of_card_lt_card hcard_used
  refine ⟨a, fun y hy ↦ ha_not ?_⟩
  have hadj : G.Adj x y := hcol.1 s(x, y) a hy
  refine Finset.mem_biUnion.mpr ⟨y, (G.mem_neighborFinset x y).mpr hadj, ?_⟩
  simp [hy]

/-- A Misra–Gries **fan** around vertex `u`: a nonempty duplicate-free list `L = [v₀, ..., vₘ]` of
neighbors of `u` such that `s(u, v₀)` is uncolored and for each `i < m`, the edge `s(u, v_{i+1})`
has a color `a` that is free at `v_i`. -/
private structure IsFan (G : SimpleGraph V) (col : Sym2 V → Option (Fin k))
    (u : V) (L : List V) : Prop where
  nonempty : L ≠ []
  nodup : L.Nodup
  adj : ∀ v ∈ L, G.Adj u v
  head_none : col s(u, L.head nonempty) = none
  step : ∀ (i : ℕ) (hi : i + 1 < L.length),
    ∃ a : Fin k, col s(u, L[i + 1]) = some a ∧ IsFree col L[i] a

/-- Any nonempty prefix `L.take (r + 1)` of a fan is again a fan. -/
private theorem IsFan.take {G : SimpleGraph V} {col : Sym2 V → Option (Fin k)} {u : V} {L : List V}
    (hfan : IsFan G col u L) {r : ℕ} (hr : r < L.length) :
    IsFan G col u (L.take (r + 1)) where
  nonempty := by
    intro h
    simp only [List.take_eq_nil_iff, Nat.add_eq_zero_iff, one_ne_zero, and_false, false_or] at h
    exact hfan.nonempty h
  nodup := hfan.nodup.take
  adj := fun v hv ↦ hfan.adj v (List.mem_of_mem_take hv)
  head_none := by
    have hne : L.take (r + 1) ≠ [] := by
      intro h
      simp only [List.take_eq_nil_iff, Nat.add_eq_zero_iff, one_ne_zero, and_false, false_or] at h
      exact hfan.nonempty h
    have heq : (L.take (r + 1)).head hne = L.head hfan.nonempty := by
      cases L with
      | nil => exact absurd rfl hfan.nonempty
      | cons a l => rfl
    rw [heq]; exact hfan.head_none
  step := fun i hi ↦ by
    have hiL : i + 1 < L.length := by
      rw [List.length_take] at hi; omega
    obtain ⟨a, hcol_a, hfree_a⟩ := hfan.step i hiL
    refine ⟨a, ?_, ?_⟩
    · simpa [List.getElem_take] using hcol_a
    · simpa [List.getElem_take] using hfree_a

/-- **Fan rotation**: if `L` is a fan around `u` and color `d` is free at both `u` and the last
vertex of `L`, then we can recolor only edges of the fan so that `s(u, L.head)` becomes colored
while preserving all previously colored edges. -/
private theorem exists_extend_of_fan {G : SimpleGraph V} :
    ∀ (n : ℕ) (col : Sym2 V → Option (Fin k)) (u : V) (L : List V) (d : Fin k),
      L.length = n + 1 →
      IsPartialColoring G col →
      (hfan : IsFan G col u L) →
      IsFree col u d →
      IsFree col (L.getLast hfan.nonempty) d →
      ∃ col' : Sym2 V → Option (Fin k),
        IsPartialColoring G col' ∧
          ∀ e, (col' e).isSome ↔ (col e).isSome ∨ e = s(u, L.head hfan.nonempty) := by
  classical
  intro n
  induction n with
  | zero =>
    intro col u L d hlen hcol hfan hu hlast
    cases L with
    | nil => simp at hlen
    | cons v₀ rest =>
      cases rest with
      | cons _ _ => simp at hlen
      | nil =>
        let col' : Sym2 V → Option (Fin k) := fun e ↦ if e = s(u, v₀) then some d else col e
        have huv₀ : G.Adj u v₀ := hfan.adj v₀ (by simp)
        have hne_uv : u ≠ v₀ := G.ne_of_adj huv₀
        refine ⟨col', ⟨?_, ?_⟩, ?_⟩
        · intro e a he
          dsimp only [col'] at he
          split_ifs at he with h
          · rw [h]; exact huv₀
          · exact hcol.1 e a he
        · intro x y z a hxy hxz
          dsimp only [col'] at hxy hxz
          split_ifs at hxy hxz with h1 h2 h2
          · rcases Sym2.eq_iff.mp h1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
            rcases Sym2.eq_iff.mp h2 with ⟨h3, h4⟩ | ⟨h3, h4⟩
            · exact h4.symm
            · exact absurd h3 hne_uv
            · exact absurd h3.symm hne_uv
            · exact h4.symm
          · injection hxy with hda; subst hda
            rcases Sym2.eq_iff.mp h1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact absurd hxz (hu z)
            · exact absurd hxz (by simpa using hlast z)
          · injection hxz with hda; subst hda
            rcases Sym2.eq_iff.mp h2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact absurd hxy (hu y)
            · exact absurd hxy (by simpa using hlast y)
          · exact hcol.2 x y z a hxy hxz
        · intro e
          dsimp only [col']
          split_ifs with h
          · simp [h]
          · simp [h]
  | succ n ih =>
    intro col u L d hlen hcol hfan hu hlast
    set v_last := L.getLast hfan.nonempty
    let L' := L.take (n + 1)
    have hL'_len : L'.length = n + 1 := by simp [L', hlen]
    have hfan' : IsFan G col u L' := hfan.take (by omega)
    have hv_last_eq : L[n + 1]'(by omega) = v_last := by
      simp [v_last, List.getLast_eq_getElem, hlen]
    have hv_prev_eq : L'[n]'(by omega) = L'.getLast hfan'.nonempty := by
      simp [List.getLast_eq_getElem, hL'_len]
    obtain ⟨a, hcol_a, hfree_prev⟩ := hfan.step n (by omega)
    rw [hv_last_eq] at hcol_a
    have had_ne : a ≠ d := fun h ↦ hu v_last (h ▸ hcol_a)
    -- Recolor `s(u, v_last)` from `a` to `d`.
    let col₁ : Sym2 V → Option (Fin k) := fun e ↦ if e = s(u, v_last) then some d else col e
    have huv_last : G.Adj u v_last := hfan.adj v_last (List.getLast_mem hfan.nonempty)
    have hne_ul : u ≠ v_last := G.ne_of_adj huv_last
    have hcol₁ : IsPartialColoring G col₁ := by
      refine ⟨?_, ?_⟩
      · intro e b he
        dsimp only [col₁] at he
        split_ifs at he with h
        · rw [h]; exact huv_last
        · exact hcol.1 e b he
      · intro x y z b hxy hxz
        dsimp only [col₁] at hxy hxz
        split_ifs at hxy hxz with h1 h2 h2
        · rcases Sym2.eq_iff.mp h1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
          rcases Sym2.eq_iff.mp h2 with ⟨h3, h4⟩ | ⟨h3, h4⟩
          · exact h4.symm
          · exact absurd h3 hne_ul
          · exact absurd h3.symm hne_ul
          · exact h4.symm
        · injection hxy with hdb; subst hdb
          rcases Sym2.eq_iff.mp h1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact absurd hxz (hu z)
          · exact absurd hxz (hlast z)
        · injection hxz with hdb; subst hdb
          rcases Sym2.eq_iff.mp h2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact absurd hxy (hu y)
          · exact absurd hxy (hlast y)
        · exact hcol.2 x y z b hxy hxz
    have hdom₁ : ∀ e, (col₁ e).isSome ↔ (col e).isSome := by
      intro e; dsimp only [col₁]
      split_ifs with h
      · rw [h, hcol_a]; rfl
      · rfl
    have hu_a : IsFree col₁ u a := by
      intro y hy
      dsimp only [col₁] at hy
      split_ifs at hy with h
      · injection hy with hda; exact had_ne hda.symm
      · have hyl : y = v_last := hcol.2 u y v_last a hy hcol_a
        exact h (by rw [hyl])
    have hprev_a : IsFree col₁ (L'.getLast hfan'.nonempty) a := by
      rw [← hv_prev_eq]
      have hprev_eq : L'[n]'(by omega) = L[n]'(by omega) := by simp [L']
      rw [hprev_eq]
      intro y hy
      dsimp only [col₁] at hy
      split_ifs at hy with h
      · injection hy with hda; exact had_ne hda.symm
      · exact hfree_prev y hy
    have hnot_last : ∀ (i : ℕ) (hi : i < n + 1), L[i]'(by omega) ≠ v_last := by
      intro i hi heq
      rw [← hv_last_eq] at heq
      have := nodup_getElem_inj hfan.nodup (by omega) (by omega) heq
      omega
    have hfan₁ : IsFan G col₁ u L' := by
      refine ⟨hfan'.nonempty, hfan'.nodup, hfan'.adj, ?_, ?_⟩
      · dsimp only [col₁]
        have hhead_ne : L'.head hfan'.nonempty ≠ v_last := by
          have : L'.head hfan'.nonempty = L[0]'(by omega) := by
            rw [List.head_eq_getElem]; simp [L']
          rw [this]; exact hnot_last 0 (by omega)
        have hne_e : s(u, L'.head hfan'.nonempty) ≠ s(u, v_last) := fun h ↦ by
          rcases Sym2.eq_iff.mp h with ⟨_, h2⟩ | ⟨h1, _⟩
          · exact hhead_ne h2
          · exact hne_ul h1
        split_ifs with h
        · exact absurd h hne_e
        · exact hfan'.head_none
      · intro i hi
        obtain ⟨b, hcol_b, hfree_b⟩ := hfan'.step i hi
        have hne_i : L'[i + 1] ≠ v_last := by
          have : L'[i + 1] = L[i + 1]'(by omega) := by simp [L']
          rw [this]; exact hnot_last (i + 1) (by omega)
        have hne_e : s(u, L'[i + 1]) ≠ s(u, v_last) := fun h ↦ by
          rcases Sym2.eq_iff.mp h with ⟨_, h2⟩ | ⟨h1, _⟩
          · exact hne_i h2
          · exact hne_ul h1
        have hbd : b ≠ d := fun h ↦ hu L'[i + 1] (h ▸ hcol_b)
        refine ⟨b, ?_, fun y hy ↦ ?_⟩
        · dsimp only [col₁]
          split_ifs with h
          · exact absurd h hne_e
          · exact hcol_b
        · dsimp only [col₁] at hy
          split_ifs at hy with h
          · injection hy with hdb; exact hbd hdb.symm
          · exact hfree_b y hy
    obtain ⟨col', hcol', hdom'⟩ := ih col₁ u L' a hL'_len hcol₁ hfan₁ hu_a hprev_a
    have hhead_eq : L'.head hfan'.nonempty = L.head hfan.nonempty := by
      cases L with
      | nil => exact absurd rfl hfan.nonempty
      | cons x xs => rfl
    refine ⟨col', hcol', fun e ↦ ?_⟩
    rw [hdom' e, hdom₁ e, hhead_eq]

/-- The `(c, d)`-Kempe subgraph of a partial edge coloring `col`. -/
private def kempeGraph (col : Sym2 V → Option (Fin k)) (c d : Fin k) : SimpleGraph V where
  Adj x y := x ≠ y ∧ (col s(x, y) = some c ∨ col s(x, y) = some d)
  symm := ⟨fun _ _ ⟨hne, h⟩ ↦ ⟨hne.symm, by rwa [Sym2.eq_swap]⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

/-- **Uniqueness of Kempe-path walks**: in `kempeGraph col c d`, any two simple paths starting at a
vertex `u` where `c` is free agree on their common prefix. -/
private theorem kempe_paths_agree_strong {G : SimpleGraph V} {col : Sym2 V → Option (Fin k)}
    (hcol : IsPartialColoring G col) {c d : Fin k} {u x₁ x₂ : V} (huc : IsFree col u c)
    (p₁ : (kempeGraph col c d).Walk u x₁) (hp₁ : p₁.IsPath)
    (p₂ : (kempeGraph col c d).Walk u x₂) (hp₂ : p₂.IsPath) :
    ∀ t : ℕ, t ≤ p₁.length → t ≤ p₂.length → p₁.getVert t = p₂.getVert t := by
  intro t
  induction t using Nat.strongRecOn with
  | ind t ih =>
    intro h1 h2
    match t with
    | 0 => simp
    | 1 =>
      have hadj1 : (kempeGraph col c d).Adj (p₁.getVert 0) (p₁.getVert 1) :=
        p₁.adj_getVert_succ (by omega)
      have hadj2 : (kempeGraph col c d).Adj (p₂.getVert 0) (p₂.getVert 1) :=
        p₂.adj_getVert_succ (by omega)
      simp only [Walk.getVert_zero] at hadj1 hadj2
      exact hcol.2 u _ _ d (hadj1.2.resolve_left (huc _)) (hadj2.2.resolve_left (huc _))
    | t + 2 =>
      have hv : p₁.getVert (t + 1) = p₂.getVert (t + 1) :=
        ih (t + 1) (by omega) (by omega) (by omega)
      have hprev : p₁.getVert t = p₂.getVert t := ih t (by omega) (by omega) (by omega)
      have hp1_prev : (kempeGraph col c d).Adj (p₁.getVert t) (p₁.getVert (t + 1)) :=
        p₁.adj_getVert_succ (by omega)
      have hp1_next : (kempeGraph col c d).Adj (p₁.getVert (t + 1)) (p₁.getVert (t + 2)) :=
        p₁.adj_getVert_succ (by omega)
      have hp2_next : (kempeGraph col c d).Adj (p₂.getVert (t + 1)) (p₂.getVert (t + 2)) :=
        p₂.adj_getVert_succ (by omega)
      have hne1 : p₁.getVert (t + 2) ≠ p₁.getVert t := fun heq ↦ by
        have hlen_s : p₁.support.length = p₁.length + 1 := p₁.length_support
        have hg1 : p₁.support[t + 2]'(by omega) = p₁.getVert (t + 2) :=
          (p₁.getVert_eq_support_getElem (by omega)).symm
        have hg2 : p₁.support[t]'(by omega) = p₁.getVert t :=
          (p₁.getVert_eq_support_getElem (by omega)).symm
        have hinj := nodup_getElem_inj hp₁.support_nodup (by omega) (by omega)
          (hg1.trans (heq.trans hg2.symm))
        omega
      have hne2 : p₂.getVert (t + 2) ≠ p₂.getVert t := fun heq ↦ by
        have hlen_s : p₂.support.length = p₂.length + 1 := p₂.length_support
        have hg1 : p₂.support[t + 2]'(by omega) = p₂.getVert (t + 2) :=
          (p₂.getVert_eq_support_getElem (by omega)).symm
        have hg2 : p₂.support[t]'(by omega) = p₂.getVert t :=
          (p₂.getVert_eq_support_getElem (by omega)).symm
        have hinj := nodup_getElem_inj hp₂.support_nodup (by omega) (by omega)
          (hg1.trans (heq.trans hg2.symm))
        omega
      rw [← hv] at hp2_next
      rw [← hprev] at hne2
      rcases hp1_prev.2 with hc | hd
      · rw [Sym2.eq_swap] at hc
        have h1d : col s(p₁.getVert (t + 1), p₁.getVert (t + 2)) = some d :=
          hp1_next.2.resolve_left fun hc1 ↦ hne1 (hcol.2 _ _ _ c hc1 hc)
        have h2d : col s(p₁.getVert (t + 1), p₂.getVert (t + 2)) = some d :=
          hp2_next.2.resolve_left fun hc2 ↦ hne2 (hcol.2 _ _ _ c hc2 hc)
        exact hcol.2 _ _ _ d h1d h2d
      · rw [Sym2.eq_swap] at hd
        have h1c : col s(p₁.getVert (t + 1), p₁.getVert (t + 2)) = some c :=
          hp1_next.2.resolve_right fun hd1 ↦ hne1 (hcol.2 _ _ _ d hd1 hd)
        have h2c : col s(p₁.getVert (t + 1), p₂.getVert (t + 2)) = some c :=
          hp2_next.2.resolve_right fun hd2 ↦ hne2 (hcol.2 _ _ _ d hd2 hd)
        exact hcol.2 _ _ _ c h1c h2c

/-- In `kempeGraph col c d`, at most ONE vertex `x ≠ u` in the component of `u` (where `c` is free)
can have `d` free! -/
private theorem kempe_endpoint_unique {G : SimpleGraph V} {col : Sym2 V → Option (Fin k)}
    (hcol : IsPartialColoring G col) {c d : Fin k} {u x₁ x₂ : V} (huc : IsFree col u c)
    (hr₁ : (kempeGraph col c d).Reachable u x₁) (hr₂ : (kempeGraph col c d).Reachable u x₂)
    (hx₁u : x₁ ≠ u) (hx₂u : x₂ ≠ u) (hd₁ : IsFree col x₁ d) (hd₂ : IsFree col x₂ d) :
    x₁ = x₂ := by
  obtain ⟨p₁, hp₁⟩ := hr₁.exists_isPath
  obtain ⟨p₂, hp₂⟩ := hr₂.exists_isPath
  have hlen1 : 0 < p₁.length := by
    by_contra h; have h0 : p₁.length = 0 := by omega
    exact hx₁u (Walk.eq_of_length_eq_zero h0).symm
  have hlen2 : 0 < p₂.length := by
    by_contra h; have h0 : p₂.length = 0 := by omega
    exact hx₂u (Walk.eq_of_length_eq_zero h0).symm
  have hkill : ∀ {y₁ y₂ : V} (q₁ : (kempeGraph col c d).Walk u y₁) (hq₁ : q₁.IsPath)
      (q₂ : (kempeGraph col c d).Walk u y₂) (hq₂ : q₂.IsPath),
      0 < q₁.length → q₁.length < q₂.length → IsFree col y₁ d → False := by
    intro y₁ y₂ q₁ hq₁ q₂ hq₂ hpos hlt hdy₁
    have hmid : q₂.getVert q₁.length = y₁ := by
      rw [← kempe_paths_agree_strong hcol huc q₁ hq₁ q₂ hq₂ q₁.length le_rfl hlt.le,
        Walk.getVert_length]
    have hadj_prev :
        (kempeGraph col c d).Adj (q₂.getVert (q₁.length - 1)) (q₂.getVert q₁.length) := by
      have := q₂.adj_getVert_succ (i := q₁.length - 1) (by omega)
      simpa [Nat.sub_add_cancel hpos] using this
    have hadj_next : (kempeGraph col c d).Adj (q₂.getVert q₁.length) (q₂.getVert (q₁.length + 1)) :=
      q₂.adj_getVert_succ hlt
    have hne : q₂.getVert (q₁.length - 1) ≠ q₂.getVert (q₁.length + 1) := fun heq ↦ by
      have hlen_s : q₂.support.length = q₂.length + 1 := q₂.length_support
      have hg1 : q₂.support[q₁.length - 1]'(by omega) = q₂.getVert (q₁.length - 1) :=
        (q₂.getVert_eq_support_getElem (by omega)).symm
      have hg2 : q₂.support[q₁.length + 1]'(by omega) = q₂.getVert (q₁.length + 1) :=
        (q₂.getVert_eq_support_getElem (by omega)).symm
      have hinj := nodup_getElem_inj hq₂.support_nodup (by omega) (by omega)
        (hg1.trans (heq.trans hg2.symm))
      omega
    rw [hmid] at hadj_prev hadj_next
    have hc1 : col s(y₁, q₂.getVert (q₁.length - 1)) = some c :=
      hadj_prev.symm.2.resolve_right (hdy₁ _)
    have hc2 : col s(y₁, q₂.getVert (q₁.length + 1)) = some c :=
      hadj_next.2.resolve_right (hdy₁ _)
    exact hne (hcol.2 y₁ _ _ c hc1 hc2)
  rcases lt_trichotomy p₁.length p₂.length with hlt | heq | hgt
  · exact absurd (hkill p₁ hp₁ p₂ hp₂ hlen1 hlt hd₁) id
  · have h := kempe_paths_agree_strong hcol huc p₁ hp₁ p₂ hp₂ p₁.length le_rfl heq.le
    rw [Walk.getVert_length, heq, Walk.getVert_length] at h
    exact h
  · exact absurd (hkill p₂ hp₂ p₁ hp₁ hlen2 hgt hd₂) id

/-- **Single-edge extension step of Misra–Gries (1992)**: given a partial `k`-edge-coloring of `G`
(`G.maxDegree + 1 ≤ k`) and an uncolored edge `s(u, v₀) ∈ G.edgeSet`, there exists a partial
`k`-edge-coloring whose colored domain adds `s(u, v₀)` to the existing colored edges. -/
private theorem exists_extend_one_edge [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (hk : G.maxDegree + 1 ≤ k)
    (col : Sym2 V → Option (Fin k)) (hcol : IsPartialColoring G col)
    {u v₀ : V} (hadj : G.Adj u v₀) (hnone : col s(u, v₀) = none) :
    ∃ col' : Sym2 V → Option (Fin k),
      IsPartialColoring G col' ∧ ∀ e, (col' e).isSome ↔ (col e).isSome ∨ e = s(u, v₀) := by
  classical
  -- Construct a maximal fan starting at `[v₀]` by strong induction on `Fintype.card V - L.length`.
  have hex_max_fan : ∃ L : List V, ∃ hfan : IsFan G col u L,
      L.head hfan.nonempty = v₀ ∧
      ∀ w : V, G.Adj u w →
        (∃ a : Fin k, col s(u, w) = some a ∧ IsFree col (L.getLast hfan.nonempty) a) → w ∈ L := by
    have hgo : ∀ (m : ℕ) (L : List V) (hfan : IsFan G col u L),
        Fintype.card V - L.length ≤ m → L.head hfan.nonempty = v₀ →
        ∃ L' : List V, ∃ hfan' : IsFan G col u L',
          L'.head hfan'.nonempty = v₀ ∧
          ∀ w : V, G.Adj u w →
            (∃ a : Fin k, col s(u, w) = some a ∧ IsFree col (L'.getLast hfan'.nonempty) a) →
            w ∈ L' := by
      intro m
      induction m with
      | zero =>
        intro L hfan hm hhead
        refine ⟨L, hfan, hhead, fun w _ _ ↦ ?_⟩
        have hlen_ge : Fintype.card V ≤ L.length := by omega
        have hcard : L.toFinset.card = Fintype.card V :=
          le_antisymm (Finset.card_le_univ _)
            (by rw [List.toFinset_card_of_nodup hfan.nodup]; exact hlen_ge)
        have huniv : L.toFinset = Finset.univ := Finset.eq_univ_of_card _ hcard
        exact List.mem_toFinset.mp (huniv ▸ Finset.mem_univ w)
      | succ m ih =>
        intro L hfan hm hhead
        by_cases hext : ∃ w : V, w ∉ L ∧ G.Adj u w ∧
            ∃ a : Fin k, col s(u, w) = some a ∧ IsFree col (L.getLast hfan.nonempty) a
        · obtain ⟨w, hw_not, hw_adj, a, hw_col, hw_free⟩ := hext
          let L₁ := L ++ [w]
          have hfan₁ : IsFan G col u L₁ := by
            refine ⟨by simp [L₁], ?_, ?_, ?_, ?_⟩
            · rw [List.nodup_append]; exact ⟨hfan.nodup, List.nodup_singleton w, fun x hx y hy hxy ↦
                hw_not (by rw [List.mem_singleton.mp hy] at hxy; rwa [← hxy])⟩
            · intro v hv; simp only [L₁, List.mem_append, List.mem_singleton] at hv
              rcases hv with hv | rfl
              · exact hfan.adj v hv
              · exact hw_adj
            · have : L₁.head (by simp [L₁]) = L.head hfan.nonempty := by
                cases L with
                | nil => exact absurd rfl hfan.nonempty
                | cons _ _ => rfl
              rw [this]; exact hfan.head_none
            · intro i hi
              simp only [L₁, List.length_append, List.length_singleton] at hi
              by_cases hilt : i + 1 < L.length
              · obtain ⟨b, hcb, hfb⟩ := hfan.step i hilt
                refine ⟨b, ?_, ?_⟩
                · simpa [L₁, List.getElem_append_left hilt] using hcb
                · simpa [L₁, List.getElem_append_left (by omega : i < L.length)] using hfb
              · have hieq : i + 1 = L.length := by omega
                have hi_last : L₁[i]'(by simp [L₁]; omega) = L.getLast hfan.nonempty := by
                  rw [List.getElem_append_left (by omega : i < L.length), List.getLast_eq_getElem]
                  congr 1; omega
                have hi_w : L₁[i + 1]'(by simp [L₁]; omega) = w := by
                  rw [List.getElem_append_right (by omega : L.length ≤ i + 1)]
                  simp [hieq]
                rw [hi_last, hi_w]; exact ⟨a, hw_col, hw_free⟩
          have hhead₁ : L₁.head hfan₁.nonempty = v₀ := by
            have : L₁.head hfan₁.nonempty = L.head hfan.nonempty := by
              cases L with
              | nil => exact absurd rfl hfan.nonempty
              | cons _ _ => rfl
            rw [this, hhead]
          have hcard_le : L.length < Fintype.card V := by
            have hsub : L.toFinset ⊂ Finset.univ := by
              rw [Finset.ssubset_univ_iff]
              intro h; exact hw_not (List.mem_toFinset.mp (h ▸ Finset.mem_univ w))
            rw [← List.toFinset_card_of_nodup hfan.nodup]
            exact Finset.card_lt_card hsub
          exact ih L₁ hfan₁ (by simp [L₁]; omega) hhead₁
        · push Not at hext
          exact ⟨L, hfan, hhead, fun w hw ⟨a, ha1, ha2⟩ ↦
            by_contra fun hnot ↦ hext w hnot hw a ha1 ha2⟩
    have hfan0 : IsFan G col u [v₀] :=
      ⟨by simp, List.nodup_singleton v₀,
        fun v hv ↦ by simp only [List.mem_singleton] at hv; exact hv ▸ hadj, hnone,
        fun i hi ↦ by simp at hi⟩
    exact hgo (Fintype.card V) [v₀] hfan0 (by omega) rfl
  obtain ⟨L, hfan, hhead, hmax⟩ := hex_max_fan
  obtain ⟨c, huc⟩ := exists_free_color G hk hcol u
  obtain ⟨d, hvmd⟩ := exists_free_color G hk hcol (L.getLast hfan.nonempty)
  by_cases hud : IsFree col u d
  · obtain ⟨col', hcol', hdom'⟩ :=
      exists_extend_of_fan (L.length - 1) col u L d
        (Nat.sub_add_cancel (List.length_pos_of_ne_nil hfan.nonempty)).symm hcol hfan hud hvmd
    exact ⟨col', hcol', fun e ↦ by simpa [hhead] using hdom' e⟩
  · -- `d` is used on some edge `s(u, w)` with `w ∈ L`, say `w = L[r + 1]`.
    have hcd : c ≠ d := fun h ↦ hud (h ▸ huc)
    unfold IsFree at hud; push Not at hud
    obtain ⟨w, hw_col⟩ := hud
    have hw_adj : G.Adj u w := hcol.1 s(u, w) d hw_col
    have hw_mem : w ∈ L := hmax w hw_adj ⟨d, hw_col, hvmd⟩
    obtain ⟨idx, hidx_lt, hidx_eq⟩ := List.getElem_of_mem hw_mem
    have hidx_pos : 0 < idx := by
      by_contra h; have h0 : idx = 0 := by omega
      have : w = L.head hfan.nonempty := by
        rw [← hidx_eq, List.head_eq_getElem]; congr 1
      rw [this, hfan.head_none] at hw_col; cases hw_col
    have hidx_lt_last : idx < L.length - 1 := by
      by_contra h
      have heq : idx = L.length - 1 := by omega
      have hwl : w = L.getLast hfan.nonempty := by
        rw [← hidx_eq, List.getLast_eq_getElem]; congr 1
      exact hvmd u (by rw [Sym2.eq_swap, ← hwl]; exact hw_col)
    let r := idx - 1
    have hr_lt : r + 1 < L.length := by omega
    have hr_eq : L[r + 1]'hr_lt = w := by simpa [r, Nat.sub_add_cancel hidx_pos] using hidx_eq
    have hvr_free_d : IsFree col (L[r]'(by omega)) d := by
      obtain ⟨a, ha_col, ha_free⟩ := hfan.step r hr_lt
      rw [hr_eq, hw_col] at ha_col
      injection ha_col with ha_eq
      exact ha_eq ▸ ha_free
    -- Invert the `(c, d)`-Kempe component `K` of `u`.
    let K : Set V := {x | (kempeGraph col c d).Reachable u x}
    let swapCD : Fin k → Fin k := fun a ↦ if a = c then d else if a = d then c else a
    let col₁ : Sym2 V → Option (Fin k) := fun e ↦
      if (∃ x ∈ e, x ∈ K) then (col e).map swapCD else col e
    have hswap_inj : Function.Injective swapCD := by
      intro a b h
      dsimp only [swapCD] at h
      split_ifs at h <;> simp_all
    have hswap_cd : swapCD c = d := by simp [swapCD]
    have hswap_dc : swapCD d = c := by simp [swapCD, hcd.symm]
    have hswap_other : ∀ a, a ≠ c → a ≠ d → swapCD a = a := fun a hc hd ↦ by
      simp [swapCD, hc, hd]
    have hcol₁_inK : ∀ {x : V}, x ∈ K → ∀ y : V, col₁ s(x, y) = (col s(x, y)).map swapCD := by
      intro x hx y; dsimp only [col₁]
      split_ifs with h
      · rfl
      · exact absurd ⟨x, by simp, hx⟩ h
    have hcol₁_notK : ∀ {x : V}, x ∉ K → ∀ y : V, col₁ s(x, y) = col s(x, y) := by
      intro x hx y; dsimp only [col₁]
      split_ifs with h
      · cases hcxy : col s(x, y) with
        | none => rfl
        | some a =>
          by_cases hac : a = c
          · exfalso
            obtain ⟨z, hz, hzK⟩ := h
            rcases Sym2.mem_iff.mp hz with hzx | hzy
            · exact hx (hzx ▸ hzK)
            · have hadj_cd : (kempeGraph col c d).Adj y x :=
                ⟨(G.ne_of_adj (hcol.1 s(x, y) a hcxy)).symm,
                  Or.inl (by rw [Sym2.eq_swap, hcxy, hac])⟩
              exact hx ((hzy ▸ hzK).trans hadj_cd.reachable)
          · by_cases had : a = d
            · exfalso
              obtain ⟨z, hz, hzK⟩ := h
              rcases Sym2.mem_iff.mp hz with hzx | hzy
              · exact hx (hzx ▸ hzK)
              · have hadj_cd : (kempeGraph col c d).Adj y x :=
                  ⟨(G.ne_of_adj (hcol.1 s(x, y) a hcxy)).symm,
                    Or.inr (by rw [Sym2.eq_swap, hcxy, had])⟩
                exact hx ((hzy ▸ hzK).trans hadj_cd.reachable)
            · simp [hswap_other a hac had]
      · rfl
    have hcol₁ : IsPartialColoring G col₁ := by
      refine ⟨?_, ?_⟩
      · intro e a he
        dsimp only [col₁] at he
        split_ifs at he
        · cases hce : col e with
          | none => simp [hce] at he
          | some b => exact hcol.1 e b hce
        · exact hcol.1 e a he
      · intro x y z a hxy hxz
        by_cases hxK : x ∈ K
        · rw [hcol₁_inK hxK] at hxy hxz
          cases h1 : col s(x, y) with
          | none => simp [h1] at hxy
          | some b₁ =>
            cases h2 : col s(x, z) with
            | none => simp [h2] at hxz
            | some b₂ =>
              rw [h1] at hxy; rw [h2] at hxz
              simp only [Option.map_some, Option.some.injEq] at hxy hxz
              have hbeq : b₁ = b₂ := hswap_inj (hxy.trans hxz.symm)
              exact hcol.2 x y z b₁ h1 (hbeq ▸ h2)
        · rw [hcol₁_notK hxK] at hxy hxz
          exact hcol.2 x y z a hxy hxz
    have hdom₁ : ∀ e, (col₁ e).isSome ↔ (col e).isSome := by
      intro e; dsimp only [col₁]; split_ifs <;> cases col e <;> simp
    have huK : u ∈ K := SimpleGraph.Reachable.refl u
    have hu_free_d : IsFree col₁ u d := by
      intro y hy
      rw [hcol₁_inK huK] at hy
      cases h1 : col s(u, y) with
      | none => simp [h1] at hy
      | some a =>
        rw [h1] at hy; simp only [Option.map_some, Option.some.injEq] at hy
        have hac : a = c := hswap_inj (hy.trans hswap_cd.symm)
        exact huc y (hac ▸ h1)
    have hvr_ne_u : L[r]'(by omega) ≠ u := (G.ne_of_adj (hfan.adj _ (List.getElem_mem _))).symm
    have hvm_ne_u : L.getLast hfan.nonempty ≠ u :=
      (G.ne_of_adj (hfan.adj _ (List.getLast_mem hfan.nonempty))).symm
    have hvr_ne_vm : L[r]'(by omega) ≠ L.getLast hfan.nonempty := by
      rw [List.getLast_eq_getElem]
      intro heq
      have := nodup_getElem_inj hfan.nodup (by omega) (by omega) heq
      omega
    have hnot_both_K : L[r]'(by omega) ∉ K ∨ L.getLast hfan.nonempty ∉ K := by
      by_contra h; push Not at h
      exact hvr_ne_vm (kempe_endpoint_unique hcol huc h.1 h.2 hvr_ne_u hvm_ne_u hvr_free_d hvmd)
    have hfree_other : ∀ (x : V) (a : Fin k), a ≠ c → a ≠ d → IsFree col x a → IsFree col₁ x a := by
      intro x a hac had hfx y hy
      by_cases hxK : x ∈ K
      · rw [hcol₁_inK hxK] at hy
        cases h1 : col s(x, y) with
        | none => simp [h1] at hy
        | some b =>
          rw [h1] at hy; simp only [Option.map_some, Option.some.injEq] at hy
          have hba : b = a := hswap_inj (hy.trans (hswap_other a hac had).symm)
          exact hfx y (hba ▸ h1)
      · rw [hcol₁_notK hxK] at hy
        exact hfx y hy
    rcases hnot_both_K with hvr_notK | hvm_notK
    · -- Case A: `L[r] ∉ K`. Rotate prefix `L.take (r + 1)` with free color `d`!
      let Lp := L.take (r + 1)
      have hLp_len : Lp.length = r + 1 := by simp [Lp]; omega
      have hfan_p0 : IsFan G col u Lp := hfan.take (by omega)
      have hfan_p1 : IsFan G col₁ u Lp := by
        refine ⟨hfan_p0.nonempty, hfan_p0.nodup, hfan_p0.adj, ?_, ?_⟩
        · rw [hcol₁_inK huK, hfan_p0.head_none]; rfl
        · intro i hi
          obtain ⟨a, ha_col, ha_free⟩ := hfan_p0.step i hi
          have hac : a ≠ c := fun h ↦ huc _ (h ▸ ha_col)
          have had : a ≠ d := by
            intro h
            have hli : Lp[i + 1] = L[i + 1]'(by omega) := by simp [Lp]
            rw [hli, h] at ha_col
            have heq_w : L[i + 1]'(by omega) = L[r + 1]'hr_lt := by
              rw [hr_eq]; exact hcol.2 u _ w d ha_col hw_col
            have := nodup_getElem_inj hfan.nodup (by omega) hr_lt heq_w
            omega
          refine ⟨a, ?_, hfree_other _ a hac had ha_free⟩
          rw [hcol₁_inK huK, ha_col]; simp [hswap_other a hac had]
      have hlast_p : Lp.getLast hfan_p1.nonempty = L[r]'(by omega) := by
        rw [List.getLast_eq_getElem]; simp [Lp, hLp_len]
      have hlast_free : IsFree col₁ (Lp.getLast hfan_p1.nonempty) d := by
        rw [hlast_p]; intro y hy; rw [hcol₁_notK hvr_notK] at hy; exact hvr_free_d y hy
      obtain ⟨col', hcol', hdom'⟩ :=
        exists_extend_of_fan r col₁ u Lp d hLp_len hcol₁ hfan_p1 hu_free_d hlast_free
      have hhead_p : Lp.head hfan_p1.nonempty = v₀ := by
        have : Lp.head hfan_p1.nonempty = L.head hfan.nonempty := by
          cases L with | nil => exact absurd rfl hfan.nonempty | cons _ _ => rfl
        rw [this, hhead]
      exact ⟨col', hcol', fun e ↦ by rw [hdom' e, hdom₁ e, hhead_p]⟩
    · -- Case B: `L.getLast ∉ K`. Check whether `L[r] ∈ K` or not; if `L[r] ∈ K`, full `L` is
      -- still a fan in `col₁` with `c` free at `L[r]` and `col₁ s(u, L[r+1]) = some c`!
      by_cases hvrK : L[r]'(by omega) ∈ K
      · have hfan₁ : IsFan G col₁ u L := by
          refine ⟨hfan.nonempty, hfan.nodup, hfan.adj, ?_, ?_⟩
          · rw [hcol₁_inK huK, hfan.head_none]; rfl
          · intro i hi
            by_cases hir : i = r
            · subst hir
              refine ⟨c, ?_, ?_⟩
              · rw [hcol₁_inK huK, hr_eq, hw_col]; simp [hswap_dc]
              · intro y hy
                rw [hcol₁_inK hvrK] at hy
                cases h1 : col s(L[r], y) with
                | none => simp [h1] at hy
                | some b =>
                  rw [h1] at hy; simp only [Option.map_some, Option.some.injEq] at hy
                  have hbd : b = d := hswap_inj (hy.trans hswap_dc.symm)
                  exact hvr_free_d y (hbd ▸ h1)
            · obtain ⟨a, ha_col, ha_free⟩ := hfan.step i hi
              have hac : a ≠ c := fun h ↦ huc _ (h ▸ ha_col)
              have had : a ≠ d := fun h ↦ by
                have heq_w : L[i + 1] = L[r + 1]'hr_lt := by
                  rw [hr_eq]; exact hcol.2 u _ w d (h ▸ ha_col) hw_col
                have := nodup_getElem_inj hfan.nodup hi hr_lt heq_w
                omega
              refine ⟨a, ?_, hfree_other _ a hac had ha_free⟩
              rw [hcol₁_inK huK, ha_col]; simp [hswap_other a hac had]
        have hlast_free : IsFree col₁ (L.getLast hfan₁.nonempty) d := fun y hy ↦ by
          rw [hcol₁_notK hvm_notK] at hy; exact hvmd y hy
        obtain ⟨col', hcol', hdom'⟩ :=
          exists_extend_of_fan (L.length - 1) col₁ u L d
            (Nat.sub_add_cancel (List.length_pos_of_ne_nil hfan.nonempty)).symm
            hcol₁ hfan₁ hu_free_d hlast_free
        exact ⟨col', hcol', fun e ↦ by rw [hdom' e, hdom₁ e, hhead]⟩
      · -- `L[r] ∉ K` as well: reuse Case A directly!
        let Lp := L.take (r + 1)
        have hLp_len : Lp.length = r + 1 := by simp [Lp]; omega
        have hfan_p0 : IsFan G col u Lp := hfan.take (by omega)
        have hfan_p1 : IsFan G col₁ u Lp := by
          refine ⟨hfan_p0.nonempty, hfan_p0.nodup, hfan_p0.adj, ?_, ?_⟩
          · rw [hcol₁_inK huK, hfan_p0.head_none]; rfl
          · intro i hi
            obtain ⟨a, ha_col, ha_free⟩ := hfan_p0.step i hi
            have hac : a ≠ c := fun h ↦ huc _ (h ▸ ha_col)
            have had : a ≠ d := by
              intro h
              have hli : Lp[i + 1] = L[i + 1]'(by omega) := by simp [Lp]
              rw [hli, h] at ha_col
              have heq_w : L[i + 1]'(by omega) = L[r + 1]'hr_lt := by
                rw [hr_eq]; exact hcol.2 u _ w d ha_col hw_col
              have := nodup_getElem_inj hfan.nodup (by omega) hr_lt heq_w
              omega
            refine ⟨a, ?_, hfree_other _ a hac had ha_free⟩
            rw [hcol₁_inK huK, ha_col]; simp [hswap_other a hac had]
        have hlast_p : Lp.getLast hfan_p1.nonempty = L[r]'(by omega) := by
          rw [List.getLast_eq_getElem]; simp [Lp, hLp_len]
        have hlast_free : IsFree col₁ (Lp.getLast hfan_p1.nonempty) d := by
          rw [hlast_p]; intro y hy; rw [hcol₁_notK hvrK] at hy; exact hvr_free_d y hy
        obtain ⟨col', hcol', hdom'⟩ :=
          exists_extend_of_fan r col₁ u Lp d hLp_len hcol₁ hfan_p1 hu_free_d hlast_free
        have hhead_p : Lp.head hfan_p1.nonempty = v₀ := by
          have : Lp.head hfan_p1.nonempty = L.head hfan.nonempty := by
            cases L with | nil => exact absurd rfl hfan.nonempty | cons _ _ => rfl
          rw [this, hhead]
        exact ⟨col', hcol', fun e ↦ by rw [hdom' e, hdom₁ e, hhead_p]⟩

end MisraGries

/-- **Vizing's Theorem (Misra–Gries 1992, `main.tex:399`)**: every finite simple graph `G` admits
a proper edge coloring with `G.maxDegree + 1` colors (`G.EdgeColorable (G.maxDegree + 1)`). -/
theorem vizing_edgeColorable {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    G.EdgeColorable (G.maxDegree + 1) := by
  classical
  -- Induct on `S ⊆ G.edgeFinset` to build a partial coloring of `S` with `Δ + 1` colors.
  let k := G.maxDegree + 1
  have hbuild : ∀ S : Finset (Sym2 V), S ⊆ G.edgeFinset →
      ∃ col : Sym2 V → Option (Fin k),
        IsPartialColoring G col ∧ ∀ e, (col e).isSome ↔ e ∈ S := by
    intro S
    induction S using Finset.induction_on with
    | empty =>
      intro _
      exact ⟨fun _ ↦ none, ⟨fun _ _ h ↦ (by cases h), fun _ _ _ _ h _ ↦ (by cases h)⟩,
        fun _ ↦ by simp⟩
    | @insert e S heS ih =>
      intro hsub
      obtain ⟨col, hcol, hdom⟩ := ih (Finset.Subset.trans (Finset.subset_insert e S) hsub)
      have heG : e ∈ G.edgeSet := G.mem_edgeFinset.mp (hsub (Finset.mem_insert_self e S))
      have hnone : col e = none := by
        cases hc : col e with
        | none => rfl
        | some a => exact absurd ((hdom e).mp (by simp [hc])) heS
      induction e using Sym2.ind with | _ u v =>
      obtain ⟨col', hcol', hdom'⟩ :=
        exists_extend_one_edge G le_rfl col hcol heG hnone
      refine ⟨col', hcol', fun e' ↦ ?_⟩
      rw [hdom' e', hdom e', Finset.mem_insert, or_comm]
  obtain ⟨col, hcol, hdom⟩ := hbuild G.edgeFinset Subset.rfl
  rw [SimpleGraph.edgeColorable_iff_edgeColorableWith]
  have hval : ∀ e : G.edgeSet, ∃ a : Fin k, col e.1 = some a := by
    intro e
    have hsome : (col e.1).isSome := (hdom e.1).mpr (G.mem_edgeFinset.mpr e.2)
    exact Option.isSome_iff_exists.mp hsome
  refine ⟨SimpleGraph.EdgeColoring.mk (fun e ↦ (hval e).choose) ?_⟩
  intro e f x hef hxe hxf heq
  have hce : col e.1 = some (hval e).choose := (hval e).choose_spec
  have hcf : col f.1 = some (hval f).choose := (hval f).choose_spec
  rw [heq] at hce
  set a := (hval f).choose
  obtain ⟨y, hy⟩ := Sym2.mem_iff_exists.mp hxe
  obtain ⟨z, hz⟩ := Sym2.mem_iff_exists.mp hxf
  rw [hy] at hce; rw [hz] at hcf
  have hyz : y = z := hcol.2 x y z a hce hcf
  exact hef (Subtype.ext (hy.trans (by rw [hyz, ← hz])))

/-- Corollary: the chromatic index of any finite simple graph `G` is at most `G.maxDegree + 1`. -/
theorem vizing_chromaticIndex_le {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    G.chromaticIndex ≤ G.maxDegree + 1 := by
  exact_mod_cast (SimpleGraph.chromaticIndex_le_iff_edgeColorable G).mpr (vizing_edgeColorable G)

end Papers.arxiv_2603_22456
