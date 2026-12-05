module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jorik Jooken, Carol T. Zamfirescu,
   "Counting Hamiltonian paths between prescribed vertices in traceable graphs with a forbidden
   induced subgraph", arXiv:2606.02279, https://arxiv.org/abs/2606.02279. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SimpleGraph.UniquelyHamiltonian.Basic
public import PaperLib.Combinatorics.ErdosHajnal.Basic

import PaperLib.Combinatorics.SimpleGraph.VertexCritical
import TauCeti.Combinatorics.SimpleGraph.CycleGraph

/-!
# Infinite Families with Unique Hamiltonian Cycles or Prescribed-Endpoint Paths (Section 2)

This module formalizes Section 2 of Jooken and Zamfirescu (*Counting Hamiltonian paths between
prescribed vertices in traceable graphs with a forbidden induced subgraph*), constructing three
infinite families of $F$-free graphs that admit either a unique Hamiltonian cycle (hence linearly
many vertex pairs with a unique Hamiltonian path) or two unordered pairs of vertices between which
there is a unique Hamiltonian path.

## Main declarations

* `Papers.arxiv_2606_02279.exists_unique_hamPath_of_isUniquelyHamiltonian`: every uniquely
  Hamiltonian finite graph has two distinct vertices connected by a unique Hamiltonian path.
* `Papers.arxiv_2606_02279.obs_infFam1`: if `F` contains a cycle or a vertex of degree at least
  `3`, arbitrarily large cycle graphs are uniquely Hamiltonian and `F`-free.
* `Papers.arxiv_2606_02279.sunGraph`, `Papers.arxiv_2606_02279.obs_infFam2`: the sun graph on
  `2k` vertices (`k ≥ 3`) is `2P₂`-free (`pathGraph 2 ⊕g pathGraph 2`-free) and uniquely
  Hamiltonian, yielding arbitrarily large `2P₂`-free uniquely Hamiltonian graphs on `Fin n`.
* `Papers.arxiv_2606_02279.splitUniquePathGraph`, `Papers.arxiv_2606_02279.obs_infFam3`: the
  `2k`-vertex split graph (`k ≥ 2`) with independent set `X = {x₀, ..., x_{k-1}}`, clique
  `Y = {y₀, ..., y_{k-1}}`, and cross-edges `xᵢ ~ yⱼ ↔ j ≤ i` is `P₄`-free (a cograph) and
  satisfies `hamPathCount x₀ y_{k-1} = 1` and `hamPathCount x₀ x_{k-1} = 1`.

## Source correspondence

Corresponds to `main__3_.tex`, Section 2:
* `\label{obs:infFam1}`: `Papers.arxiv_2606_02279.obs_infFam1`
* `\label{obs:infFam2}`: `Papers.arxiv_2606_02279.sunGraph`,
  `Papers.arxiv_2606_02279.sunGraph_isInducedSubgraphFree_twoP2`,
  `Papers.arxiv_2606_02279.sunGraph_isUniquelyHamiltonian`,
  `Papers.arxiv_2606_02279.obs_infFam2`
* `\label{obs:infFam3}`: `Papers.arxiv_2606_02279.splitUniquePathGraph`,
  `Papers.arxiv_2606_02279.splitUniquePathGraph_isCograph`,
  `Papers.arxiv_2606_02279.splitUniquePathGraph_hamPathCount_inl_inr`,
  `Papers.arxiv_2606_02279.splitUniquePathGraph_hamPathCount_inl_inl`,
  `Papers.arxiv_2606_02279.obs_infFam3`

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2606_02279

open SimpleGraph Finset

section UniqueHamiltonianToUniquePath

/-- Every uniquely Hamiltonian finite graph has two distinct vertices joined by a unique
Hamiltonian path. -/
theorem exists_unique_hamPath_of_isUniquelyHamiltonian {V : Type*} [Fintype V]
    {G : SimpleGraph V} (hG : G.IsUniquelyHamiltonian) :
    ∃ a b : V, a ≠ b ∧ G.hamPathCount a b = 1 := by
  classical
  obtain ⟨r, c, hc⟩ := (hasHamiltonianCycle_iff G).mp hG.hasHamiltonianCycle
  have hne_nil := hc.isCycle.not_nil
  have hadj : G.Adj r c.snd := c.adj_snd hne_nil
  have he : s(r, c.snd) ∈ c.edges := Walk.mk_start_snd_mem_edges hne_nil
  have h1 : 1 ≤ G.hamPathCount r c.snd :=
    one_le_hamPathCount_of_mem_edges_isHamiltonianCycle hc he
  have h2 : G.hamPathCount r c.snd ≤ G.hamCycleCount :=
    hamPathCount_le_hamCycleCount hG.three_le_card hadj
  have hcnt : G.hamCycleCount = 1 := by
    rw [hamCycleCount_def, ← isUniquelyHamiltonian_def]
    exact hG
  exact ⟨r, c.snd, hadj.ne, by omega⟩

end UniqueHamiltonianToUniquePath

section ObsInfFam1

private lemma cycleGraph_isCycle_length_eq {n : ℕ} (hn : 3 ≤ n) {x : Fin n}
    {c : (cycleGraph n).Walk x x} (hc : c.IsCycle) : c.length = n := by
  have : NeZero n := ⟨by omega⟩
  have h3 : 3 ≤ c.length := hc.three_le_length
  have h01 : (cycleGraph n).Adj (c.getVert 0) (c.getVert 1) := c.adj_getVert_succ (by omega)
  rcases TauCeti.eq_add_one_or_eq_add_one_of_cycleGraph_adj h01 with hstep0 | hstep0
  · have hstep : ∀ k, k + 1 ≤ c.length → c.getVert (k + 1) = c.getVert k + 1 := by
      intro k
      induction k with
      | zero => intro _; exact hstep0
      | succ k ih =>
        intro hk
        have hih := ih (by omega)
        have hadj := c.adj_getVert_succ (by omega : k + 1 < c.length)
        rcases TauCeti.eq_add_one_or_eq_add_one_of_cycleGraph_adj hadj with h | h
        · exact h
        · exfalso
          have hne := hc.getVert_sub_one_ne_getVert_add_one (i := k + 1) (by omega)
          simp only [Nat.add_sub_cancel] at hne
          exact hne (add_right_cancel (hih.symm.trans h))
    have hvert : ∀ k ≤ c.length, (c.getVert k).val = (x.val + k) % n := by
      intro k
      induction k with
      | zero => intro _; simpa [Walk.getVert_zero] using (Nat.mod_eq_of_lt x.isLt).symm
      | succ k ih =>
        intro hk
        rw [hstep k hk, Fin.val_add, Fin.val_one', ih (by omega)]
        have hmod : 1 % n = 1 := Nat.mod_eq_of_lt (by omega)
        rw [hmod, Nat.mod_add_mod, add_assoc]
    have hmod_end : (x.val + c.length) % n = x.val := by
      have h := hvert c.length le_rfl
      rw [Walk.getVert_length] at h
      exact h.symm
    have hle : n ≤ c.length := by
      by_contra hlt
      have hxlt : x.val < n := x.isLt
      by_cases hsum : x.val + c.length < n
      · rw [Nat.mod_eq_of_lt hsum] at hmod_end
        omega
      · have hsub : x.val + c.length - n < n := by omega
        rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt hsub] at hmod_end
        omega
    by_contra hne
    have hlt : n < c.length := lt_of_le_of_ne hle (Ne.symm hne)
    have hvn : c.getVert n = x := by
      ext
      rw [hvert n (by omega), Nat.add_mod_right, Nat.mod_eq_of_lt x.isLt]
    have hinj := hc.getVert_injOn' (by rw [Set.mem_ofPred_eq]; omega)
      (by rw [Set.mem_ofPred_eq]; omega) (hvn.trans c.getVert_zero.symm)
    omega
  · have hstep : ∀ k, k + 1 ≤ c.length → c.getVert k = c.getVert (k + 1) + 1 := by
      intro k
      induction k with
      | zero => intro _; exact hstep0
      | succ k ih =>
        intro hk
        have hih := ih (by omega)
        have hadj := c.adj_getVert_succ (by omega : k + 1 < c.length)
        rcases TauCeti.eq_add_one_or_eq_add_one_of_cycleGraph_adj hadj with h | h
        · exfalso
          have hne := hc.getVert_sub_one_ne_getVert_add_one (i := k + 1) (by omega)
          simp only [Nat.add_sub_cancel] at hne
          exact hne (hih.trans h.symm)
        · exact h
    have hvert : ∀ k ≤ c.length, ((c.getVert k).val + k) % n = x.val := by
      intro k
      induction k with
      | zero => intro _; simpa [Walk.getVert_zero] using Nat.mod_eq_of_lt x.isLt
      | succ k ih =>
        intro hk
        have h1 := congrArg Fin.val (hstep k hk)
        rw [Fin.val_add, Fin.val_one'] at h1
        have hmod : 1 % n = 1 := Nat.mod_eq_of_lt (by omega)
        rw [hmod] at h1
        have hind := ih (by omega)
        rw [h1, Nat.mod_add_mod] at hind
        rwa [add_assoc, add_comm 1 k, ← add_assoc] at hind
    have hmod_end : (x.val + c.length) % n = x.val := by
      have h := hvert c.length le_rfl
      rwa [Walk.getVert_length] at h
    have hle : n ≤ c.length := by
      by_contra hlt
      have hxlt : x.val < n := x.isLt
      by_cases hsum : x.val + c.length < n
      · rw [Nat.mod_eq_of_lt hsum] at hmod_end
        omega
      · have hsub : x.val + c.length - n < n := by omega
        rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt hsub] at hmod_end
        omega
    by_contra hne
    have hlt : n < c.length := lt_of_le_of_ne hle (Ne.symm hne)
    have hvn : c.getVert n = x := by
      ext
      have h := hvert n (by omega)
      rw [Nat.add_mod_right, Nat.mod_eq_of_lt (c.getVert n).isLt] at h
      exact h
    have hinj := hc.getVert_injOn' (by rw [Set.mem_ofPred_eq]; omega)
      (by rw [Set.mem_ofPred_eq]; omega) (hvn.trans c.getVert_zero.symm)
    omega

private lemma cycleGraph_ncard_neighborSet {n : ℕ} (hn : 3 ≤ n) (v : Fin n) :
    ((cycleGraph n).neighborSet v).ncard = 2 := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 3 := ⟨n - 3, by omega⟩
  rw [ncard_neighborSet, cycleGraph_degree_three_le]

/-- If a finite graph `F` contains a cycle or a vertex of degree at least `3`, then for every
`N : ℕ` there exists a uniquely Hamiltonian `F`-free graph on `n ≥ N` vertices. -/
theorem obs_infFam1 {W : Type*} [Finite W] {F : SimpleGraph W}
    (hF : (∃ (u : W) (c : F.Walk u u), c.IsCycle) ∨
      ∃ u : W, 3 ≤ (F.neighborSet u).ncard) :
    ∀ N : ℕ, ∃ (n : ℕ) (G : SimpleGraph (Fin n)),
      N ≤ n ∧ G.IsInducedSubgraphFree F ∧ G.IsUniquelyHamiltonian := by
  intro N
  let _ : Fintype W := Fintype.ofFinite W
  let n : ℕ := max N (max 3 (Fintype.card W + 1))
  have hN : N ≤ n := le_max_left _ _
  have hn3 : 3 ≤ n := le_trans (le_max_left _ _) (le_max_right _ _)
  have hnW : Fintype.card W + 1 ≤ n := le_trans (le_max_right _ _) (le_max_right _ _)
  refine ⟨n, cycleGraph n, hN, ?_, isUniquelyHamiltonian_cycleGraph hn3⟩
  rw [isInducedSubgraphFree_iff, isEmpty_iff]
  intro f
  rcases hF with ⟨u, c, hc⟩ | ⟨u, hu⟩
  · have hc' : (c.map f.toHom).IsCycle := hc.map f.injective
    have hlen : (c.map f.toHom).length = n := cycleGraph_isCycle_length_eq hn3 hc'
    rw [Walk.length_map] at hlen
    have htail_len : c.support.tail.length = c.length := by
      have := c.length_support
      rw [List.length_tail]
      omega
    have hcard : c.support.tail.length ≤ Fintype.card W := hc.support_nodup.length_le_card
    omega
  · have hsub : f '' F.neighborSet u ⊆ (cycleGraph n).neighborSet (f u) := by
      rintro _ ⟨w, hw, rfl⟩
      exact f.map_adj_iff.mpr hw
    have hle : (F.neighborSet u).ncard ≤ ((cycleGraph n).neighborSet (f u)).ncard := by
      rw [← Set.ncard_image_of_injective (F.neighborSet u) f.injective]
      exact Set.ncard_le_ncard hsub
    rw [cycleGraph_ncard_neighborSet hn3 (f u)] at hle
    omega

end ObsInfFam1

section ObsInfFam2

/-- The sun graph on `2k` vertices (`Fin k ⊕ Fin k`): the left copy `.inl` induces a clique `Kₖ`,
the right copy `.inr` induces an independent set, and each `.inr j` is adjacent precisely to
`.inl j` and `.inl (j + 1)` (modulo `k`). -/
def sunGraph (k : ℕ) : SimpleGraph (Fin k ⊕ Fin k) where
  Adj
    | .inl i, .inl j => i ≠ j
    | .inl i, .inr j => i.val = j.val ∨ i.val = (j.val + 1) % k
    | .inr j, .inl i => i.val = j.val ∨ i.val = (j.val + 1) % k
    | .inr _, .inr _ => False
  symm.symm
    | .inl _, .inl _ => Ne.symm
    | .inl _, .inr _ | .inr _, .inl _ => id
    | .inr _, .inr _ => id
  loopless.irrefl
    | .inl _ => (· rfl)
    | .inr _ => id

/-- Definitional expansion of `sunGraph`. -/
lemma sunGraph_def (k : ℕ) :
    sunGraph k =
      { Adj := fun x y : Fin k ⊕ Fin k ↦ match x, y with
          | .inl i, .inl j => i ≠ j
          | .inl i, .inr j => i.val = j.val ∨ i.val = (j.val + 1) % k
          | .inr j, .inl i => i.val = j.val ∨ i.val = (j.val + 1) % k
          | .inr _, .inr _ => False
        symm := ⟨by
          rintro (i | i) (j | j) h
          · exact h.symm
          · exact h
          · exact h
          · exact h⟩
        loopless := ⟨by
          rintro (i | i) h
          · exact h rfl
          · exact h⟩ } := rfl

/-- Decidable adjacency instance for `sunGraph`. -/
instance instDecidableRelSunGraph (k : ℕ) : DecidableRel (sunGraph k).Adj
  | .inl i, .inl j => inferInstanceAs (Decidable (i ≠ j))
  | .inl i, .inr j => inferInstanceAs (Decidable (i.val = j.val ∨ i.val = (j.val + 1) % k))
  | .inr j, .inl i => inferInstanceAs (Decidable (i.val = j.val ∨ i.val = (j.val + 1) % k))
  | .inr _, .inr _ => isFalse id

@[simp, grind =]
theorem sunGraph_adj_inl {k : ℕ} {i j : Fin k} :
    (sunGraph k).Adj (.inl i) (.inl j) ↔ i ≠ j := Iff.rfl

@[simp, grind =]
theorem sunGraph_adj_inl_inr {k : ℕ} {i j : Fin k} :
    (sunGraph k).Adj (.inl i) (.inr j) ↔ i.val = j.val ∨ i.val = (j.val + 1) % k := Iff.rfl

@[simp, grind =]
theorem sunGraph_adj_inr_inl {k : ℕ} {j i : Fin k} :
    (sunGraph k).Adj (.inr j) (.inl i) ↔ i.val = j.val ∨ i.val = (j.val + 1) % k := Iff.rfl

@[simp]
theorem not_sunGraph_adj_inr {k : ℕ} {i j : Fin k} :
    ¬ (sunGraph k).Adj (.inr i) (.inr j) := id

theorem sunGraph_adj_inl_inr_of_neZero {k : ℕ} [NeZero k] {i j : Fin k} :
    (sunGraph k).Adj (.inl i) (.inr j) ↔ i = j ∨ i = j + 1 := by
  rw [sunGraph_adj_inl_inr, Fin.ext_iff, Fin.ext_iff, Fin.val_add, Fin.val_one',
    Nat.add_mod_mod]

theorem sunGraph_adj_inr_inl_of_neZero {k : ℕ} [NeZero k] {j i : Fin k} :
    (sunGraph k).Adj (.inr j) (.inl i) ↔ i = j ∨ i = j + 1 := by
  rw [sunGraph_adj_inr_inl, Fin.ext_iff, Fin.ext_iff, Fin.val_add, Fin.val_one',
    Nat.add_mod_mod]

/-- Every sun graph is induced-`2P₂`-free (`pathGraph 2 ⊕g pathGraph 2`-free). -/
theorem sunGraph_isInducedSubgraphFree_twoP2 (k : ℕ) :
    (sunGraph k).IsInducedSubgraphFree (pathGraph 2 ⊕g pathGraph 2) := by
  rw [isInducedSubgraphFree_iff, isEmpty_iff]
  intro f
  have h01 : (sunGraph k).Adj (f (.inl 0)) (f (.inl 1)) :=
    f.map_adj_iff.mpr (sum_adj_inl.mpr (by decide))
  have h23 : (sunGraph k).Adj (f (.inr 0)) (f (.inr 1)) :=
    f.map_adj_iff.mpr (sum_adj_inr.mpr (by decide))
  have h02 : ¬ (sunGraph k).Adj (f (.inl 0)) (f (.inr 0)) :=
    mt f.map_adj_iff.mp (not_adj_sum_inl_inr _ _)
  have h03 : ¬ (sunGraph k).Adj (f (.inl 0)) (f (.inr 1)) :=
    mt f.map_adj_iff.mp (not_adj_sum_inl_inr _ _)
  have h12 : ¬ (sunGraph k).Adj (f (.inl 1)) (f (.inr 0)) :=
    mt f.map_adj_iff.mp (not_adj_sum_inl_inr _ _)
  have h13 : ¬ (sunGraph k).Adj (f (.inl 1)) (f (.inr 1)) :=
    mt f.map_adj_iff.mp (not_adj_sum_inl_inr _ _)
  have hexL : ∃ a : Fin k, f (.inl 0) = .inl a ∨ f (.inl 1) = .inl a := by
    cases h0 : f (.inl 0) with
    | inl a => exact ⟨a, Or.inl rfl⟩
    | inr a =>
      cases h1 : f (.inl 1) with
      | inl b => exact ⟨b, Or.inr rfl⟩
      | inr b => exact False.elim (not_sunGraph_adj_inr (h0 ▸ h1 ▸ h01))
  have hexR : ∃ c : Fin k, f (.inr 0) = .inl c ∨ f (.inr 1) = .inl c := by
    cases h2 : f (.inr 0) with
    | inl c => exact ⟨c, Or.inl rfl⟩
    | inr c =>
      cases h3 : f (.inr 1) with
      | inl d => exact ⟨d, Or.inr rfl⟩
      | inr d => exact False.elim (not_sunGraph_adj_inr (h2 ▸ h3 ▸ h23))
  obtain ⟨a, ha | ha⟩ := hexL <;> obtain ⟨c, hc | hc⟩ := hexR
  · have hne : a ≠ c := fun hac ↦ absurd (f.injective (ha.trans (hac ▸ hc.symm))) (by decide)
    exact h02 (ha ▸ hc ▸ sunGraph_adj_inl.mpr hne)
  · have hne : a ≠ c := fun hac ↦ absurd (f.injective (ha.trans (hac ▸ hc.symm))) (by decide)
    exact h03 (ha ▸ hc ▸ sunGraph_adj_inl.mpr hne)
  · have hne : a ≠ c := fun hac ↦ absurd (f.injective (ha.trans (hac ▸ hc.symm))) (by decide)
    exact h12 (ha ▸ hc ▸ sunGraph_adj_inl.mpr hne)
  · have hne : a ≠ c := fun hac ↦ absurd (f.injective (ha.trans (hac ▸ hc.symm))) (by decide)
    exact h13 (ha ▸ hc ▸ sunGraph_adj_inl.mpr hne)

private def sunGraphEquiv (k : ℕ) : Fin (2 * k) ≃ Fin k ⊕ Fin k where
  toFun x :=
    if x.val % 2 = 0 then .inl ⟨x.val / 2, by omega⟩ else .inr ⟨x.val / 2, by omega⟩
  invFun
    | .inl i => ⟨2 * i.val, by omega⟩
    | .inr i => ⟨2 * i.val + 1, by omega⟩
  left_inv x := by
    dsimp only
    split_ifs <;> ext <;> dsimp <;> omega
  right_inv y := by
    rcases y with i | i
    · dsimp
      split_ifs with h
      · exact congrArg Sum.inl (Fin.ext (by dsimp; omega))
      · exfalso; omega
    · dsimp
      split_ifs with h
      · exfalso; omega
      · exact congrArg Sum.inr (Fin.ext (by dsimp; omega))

private lemma sunGraphEquiv_apply {k : ℕ} (x : Fin (2 * k)) :
    sunGraphEquiv k x =
      if x.val % 2 = 0 then .inl ⟨x.val / 2, Nat.div_lt_of_lt_mul x.isLt⟩
      else .inr ⟨x.val / 2, Nat.div_lt_of_lt_mul x.isLt⟩ := rfl

private def sunGraphCycleHom {k : ℕ} (hk : 2 ≤ k) :
    cycleGraph (2 * k) →g sunGraph k where
  toFun := sunGraphEquiv k
  map_rel' {u v} huv := by
    have : NeZero (2 * k) := ⟨by omega⟩
    have : NeZero k := ⟨by omega⟩
    have hadj_succ : ∀ w : Fin (2 * k),
        (sunGraph k).Adj (sunGraphEquiv k w) (sunGraphEquiv k (w + 1)) := by
      intro w
      rw [sunGraphEquiv_apply w, sunGraphEquiv_apply (w + 1)]
      have hw1_val : (w + 1).val = (w.val + 1) % (2 * k) := by
        rw [Fin.val_add, Fin.val_one', Nat.add_mod_mod]
      by_cases hw : w.val % 2 = 0 <;> by_cases hw1 : (w + 1).val % 2 = 0
      · exfalso
        by_cases hlt : w.val + 1 < 2 * k
        · rw [hw1_val, Nat.mod_eq_of_lt hlt] at hw1; omega
        · have hlast : w.val + 1 = 2 * k := by omega
          rw [hw1_val, hlast, Nat.mod_self] at hw1; omega
      · simp only [hw, hw1, ↓reduceIte, sunGraph_adj_inl_inr]
        left
        have hlt : w.val + 1 < 2 * k := by omega
        rw [hw1_val, Nat.mod_eq_of_lt hlt]
        omega
      · simp only [hw, hw1, ↓reduceIte, sunGraph_adj_inr_inl]
        right
        by_cases hlt : w.val + 1 < 2 * k
        · rw [hw1_val, Nat.mod_eq_of_lt hlt]
          have hklt : w.val / 2 + 1 < k := by omega
          rw [Nat.mod_eq_of_lt hklt]; omega
        · have hlast : w.val + 1 = 2 * k := by omega
          rw [hw1_val, hlast, Nat.mod_self]
          have hwk : w.val / 2 + 1 = k := by omega
          rw [hwk, Nat.mod_self]
      · exfalso
        by_cases hlt : w.val + 1 < 2 * k
        · rw [hw1_val, Nat.mod_eq_of_lt hlt] at hw1; omega
        · have hlast : w.val + 1 = 2 * k := by omega
          rw [hw1_val, hlast, Nat.mod_self] at hw1
          exact hw1 rfl
    rcases TauCeti.eq_add_one_or_eq_add_one_of_cycleGraph_adj huv with rfl | rfl
    · exact hadj_succ u
    · exact (hadj_succ v).symm

/-- For every `k ≥ 3`, the sun graph `sunGraph k` is uniquely Hamiltonian. -/
theorem sunGraph_isUniquelyHamiltonian {k : ℕ} (hk : 3 ≤ k) :
    (sunGraph k).IsUniquelyHamiltonian := by
  classical
  have : NeZero k := ⟨by omega⟩
  have hhamC : (cycleGraph (2 * k)).IsHamiltonian := isHamiltonian_cycleGraph (by omega)
  obtain ⟨a₀, c₀C, hc₀C⟩ := hhamC (by simp)
  let c₀ : (sunGraph k).Walk (sunGraphEquiv k a₀) (sunGraphEquiv k a₀) :=
    c₀C.map (sunGraphCycleHom (by omega))
  have hc₀ : c₀.IsHamiltonianCycle := hc₀C.map (sunGraphEquiv k).bijective
  let A : Finset (Sym2 (Fin k ⊕ Fin k)) :=
    Finset.univ.image (fun j : Fin k ↦ s(Sum.inr j, Sum.inl j))
  let B : Finset (Sym2 (Fin k ⊕ Fin k)) :=
    Finset.univ.image (fun j : Fin k ↦ s(Sum.inr j, Sum.inl (j + 1)))
  let S₀ : Finset (Sym2 (Fin k ⊕ Fin k)) := A ∪ B
  have hne_add_one : ∀ j : Fin k, j ≠ j + 1 := fun j h ↦ by
    have hval := congrArg Fin.val h
    rw [Fin.val_add, Fin.val_one', Nat.add_mod_mod] at hval
    by_cases hj : j.val + 1 < k
    · rw [Nat.mod_eq_of_lt hj] at hval; omega
    · have : j.val + 1 = k := by omega
      rw [this, Nat.mod_self] at hval; omega
  have hdisj : Disjoint A B := by
    rw [Finset.disjoint_left]
    intro e heA heB
    simp only [A, Finset.mem_image, Finset.mem_univ, true_and] at heA
    simp only [B, Finset.mem_image, Finset.mem_univ, true_and] at heB
    obtain ⟨j, rfl⟩ := heA
    obtain ⟨j', hj'⟩ := heB
    rcases Sym2.eq_iff.mp hj' with ⟨hj1, hj2⟩ | ⟨hj1, _⟩
    · have hj_eq : j = j' := Sum.inr.inj hj1.symm
      have hj_eq' : j = j' + 1 := Sum.inl.inj hj2.symm
      exact hne_add_one j (hj_eq'.trans (congrArg (· + 1) hj_eq.symm))
    · exact Sum.inr_ne_inl hj1
  have hcardA : A.card = k := by
    rw [Finset.card_image_of_injective _ fun j j' h ↦ by
      rcases Sym2.eq_iff.mp h with ⟨h1, _⟩ | ⟨h1, _⟩
      · exact Sum.inr.inj h1
      · exact False.elim (Sum.inr_ne_inl h1), Finset.card_fin]
  have hcardB : B.card = k := by
    rw [Finset.card_image_of_injective _ fun j j' h ↦ by
      rcases Sym2.eq_iff.mp h with ⟨h1, _⟩ | ⟨h1, _⟩
      · exact Sum.inr.inj h1
      · exact False.elim (Sum.inr_ne_inl h1), Finset.card_fin]
  have hcardS₀ : S₀.card = 2 * k := by
    rw [Finset.card_union_of_disjoint hdisj, hcardA, hcardB]; omega
  have hsub : ∀ (r : Fin k ⊕ Fin k) (c : (sunGraph k).Walk r r),
      c.IsHamiltonianCycle → S₀ ⊆ c.edges.toFinset := by
    intro r c hc e heS
    rw [List.mem_toFinset]
    have hpair : ∀ j : Fin k,
        s(Sum.inr j, Sum.inl j) ∈ c.edges ∧ s(Sum.inr j, Sum.inl (j + 1)) ∈ c.edges := by
      intro j
      let cj := c.rotate (.inr j) (hc.mem_support (.inr j))
      have hcj : cj.IsHamiltonianCycle := hc.rotate (hc.mem_support (.inr j))
      have hne_nil := hcj.isCycle.not_nil
      have hsnd_adj : (sunGraph k).Adj (.inr j) cj.snd := cj.adj_snd hne_nil
      have hpen_adj : (sunGraph k).Adj cj.penultimate (.inr j) := cj.adj_penultimate hne_nil
      have hne_sp : cj.snd ≠ cj.penultimate := hcj.isCycle.snd_ne_penultimate
      have hsnd_edge : s(Sum.inr j, cj.snd) ∈ cj.edges := Walk.mk_start_snd_mem_edges hne_nil
      have hpen_edge : s(Sum.inr j, cj.penultimate) ∈ cj.edges := by
        have hmem : s(cj.penultimate, Sum.inr j) ∈ (cj.dropLast.concat hpen_adj).edges := by
          rw [Walk.edges_concat]; simp
        rw [cj.concat_dropLast hpen_adj] at hmem
        rwa [Sym2.eq_swap] at hmem
      have hsnd_cases : cj.snd = .inl j ∨ cj.snd = .inl (j + 1) := by
        cases h : cj.snd with
        | inl i =>
          rw [h, sunGraph_adj_inr_inl_of_neZero] at hsnd_adj
          rcases hsnd_adj with rfl | rfl <;> simp
        | inr i => exact False.elim (not_sunGraph_adj_inr (h ▸ hsnd_adj))
      have hpen_cases : cj.penultimate = .inl j ∨ cj.penultimate = .inl (j + 1) := by
        cases h : cj.penultimate with
        | inl i =>
          rw [h, sunGraph_adj_inl_inr_of_neZero] at hpen_adj
          rcases hpen_adj with rfl | rfl <;> simp
        | inr i => exact False.elim (not_sunGraph_adj_inr (h ▸ hpen_adj))
      have hmem_cj :
          s(Sum.inr j, Sum.inl j) ∈ cj.edges ∧ s(Sum.inr j, Sum.inl (j + 1)) ∈ cj.edges := by
        rcases hsnd_cases with hs1 | hs2 <;> rcases hpen_cases with hp1 | hp2
        · exact False.elim (hne_sp (hs1.trans hp1.symm))
        · exact ⟨hs1 ▸ hsnd_edge, hp2 ▸ hpen_edge⟩
        · exact ⟨hp1 ▸ hpen_edge, hs2 ▸ hsnd_edge⟩
        · exact False.elim (hne_sp (hs2.trans hp2.symm))
      exact ⟨(c.rotate_edges (.inr j) (hc.mem_support (.inr j))).mem_iff.mp hmem_cj.1,
        (c.rotate_edges (.inr j) (hc.mem_support (.inr j))).mem_iff.mp hmem_cj.2⟩
    rcases Finset.mem_union.mp heS with heA | heB
    · obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp heA
      exact (hpair j).1
    · obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp heB
      exact (hpair j).2
  have hcedges : ∀ (r : Fin k ⊕ Fin k) (c : (sunGraph k).Walk r r),
      c.IsHamiltonianCycle → c.edges.toFinset = S₀ := by
    intro r c hc
    have hcard_c : c.edges.toFinset.card = 2 * k := by
      rw [List.toFinset_card_of_nodup hc.isCycle.edges_nodup, Walk.length_edges, hc.length_eq,
        Fintype.card_sum, Fintype.card_fin]
      omega
    exact (Finset.eq_of_subset_of_card_le (hsub r c hc) (by omega)).symm
  refine isUniquelyHamiltonian_iff.mpr ⟨sunGraphEquiv k a₀, c₀, hc₀, fun b c' hc' e ↦ ?_⟩
  rw [← List.mem_toFinset (a := e), ← List.mem_toFinset (a := e), hcedges b c' hc',
    hcedges (sunGraphEquiv k a₀) c₀ hc₀]

/-- There exist arbitrarily large `2P₂`-free (`pathGraph 2 ⊕g pathGraph 2`-free) uniquely
Hamiltonian graphs on `Fin n`. -/
theorem obs_infFam2 :
    ∀ N : ℕ, ∃ (n : ℕ) (G : SimpleGraph (Fin n)),
      N ≤ n ∧ G.IsInducedSubgraphFree (pathGraph 2 ⊕g pathGraph 2) ∧
        G.IsUniquelyHamiltonian := by
  intro N
  let k : ℕ := max 3 N
  let n : ℕ := 2 * k
  let e : Fin k ⊕ Fin k ≃ Fin n := finSumFinEquiv.trans (finCongr (by omega))
  let G : SimpleGraph (Fin n) := (sunGraph k).comap e.symm
  let iso : G ≃g sunGraph k := Iso.comap e.symm (sunGraph k)
  refine ⟨n, G, by omega,
    (iso.isInducedSubgraphFree_iff_left _).mpr (sunGraph_isInducedSubgraphFree_twoP2 k),
    iso.isUniquelyHamiltonian_iff.mpr (sunGraph_isUniquelyHamiltonian (by omega))⟩

end ObsInfFam2

section ObsInfFam3

/-- The `2k`-vertex split graph on `Fin k ⊕ Fin k` where `.inl` (`X`) is an independent set,
`.inr` (`Y`) is a clique, and `.inl i` is adjacent to `.inr j` if and only if `j.val ≤ i.val`. -/
def splitUniquePathGraph (k : ℕ) : SimpleGraph (Fin k ⊕ Fin k) where
  Adj
    | .inl _, .inl _ => False
    | .inr i, .inr j => i ≠ j
    | .inl i, .inr j => j.val ≤ i.val
    | .inr j, .inl i => j.val ≤ i.val
  symm.symm
    | .inl _, .inl _ => id
    | .inl _, .inr _ | .inr _, .inl _ => id
    | .inr _, .inr _ => Ne.symm
  loopless.irrefl
    | .inl _ => id
    | .inr _ => (· rfl)

/-- Definitional expansion of `splitUniquePathGraph`. -/
lemma splitUniquePathGraph_def (k : ℕ) :
    splitUniquePathGraph k =
      { Adj := fun x y : Fin k ⊕ Fin k ↦ match x, y with
          | .inl _, .inl _ => False
          | .inr i, .inr j => i ≠ j
          | .inl i, .inr j => j.val ≤ i.val
          | .inr j, .inl i => j.val ≤ i.val
        symm := ⟨by
          rintro (i | i) (j | j) h
          · exact h
          · exact h
          · exact h
          · exact h.symm⟩
        loopless := ⟨by
          rintro (i | i) h
          · exact h
          · exact h rfl⟩ } := rfl

/-- Decidable adjacency instance for `splitUniquePathGraph`. -/
instance instDecidableRelSplitUniquePathGraph (k : ℕ) :
    DecidableRel (splitUniquePathGraph k).Adj
  | .inl _, .inl _ => isFalse id
  | .inr i, .inr j => inferInstanceAs (Decidable (i ≠ j))
  | .inl i, .inr j => inferInstanceAs (Decidable (j.val ≤ i.val))
  | .inr j, .inl i => inferInstanceAs (Decidable (j.val ≤ i.val))

@[simp]
theorem not_splitUniquePathGraph_adj_inl {k : ℕ} {i j : Fin k} :
    ¬ (splitUniquePathGraph k).Adj (.inl i) (.inl j) := id

@[simp, grind =]
theorem splitUniquePathGraph_adj_inr {k : ℕ} {i j : Fin k} :
    (splitUniquePathGraph k).Adj (.inr i) (.inr j) ↔ i ≠ j := Iff.rfl

@[simp, grind =]
theorem splitUniquePathGraph_adj_inl_inr {k : ℕ} {i j : Fin k} :
    (splitUniquePathGraph k).Adj (.inl i) (.inr j) ↔ j.val ≤ i.val := Iff.rfl

@[simp, grind =]
theorem splitUniquePathGraph_adj_inr_inl {k : ℕ} {j i : Fin k} :
    (splitUniquePathGraph k).Adj (.inr j) (.inl i) ↔ j.val ≤ i.val := Iff.rfl

/-- Every `splitUniquePathGraph k` is `P₄`-free (a cograph). -/
theorem splitUniquePathGraph_isCograph (k : ℕ) :
    (splitUniquePathGraph k).IsInducedSubgraphFree (pathGraph 4) := by
  rw [isInducedSubgraphFree_iff, isEmpty_iff]
  intro e
  have h01 : (splitUniquePathGraph k).Adj (e 0) (e 1) := e.map_adj_iff.mpr (by decide)
  have h12 : (splitUniquePathGraph k).Adj (e 1) (e 2) := e.map_adj_iff.mpr (by decide)
  have h23 : (splitUniquePathGraph k).Adj (e 2) (e 3) := e.map_adj_iff.mpr (by decide)
  have h02 : ¬ (splitUniquePathGraph k).Adj (e 0) (e 2) := mt e.map_adj_iff.mp (by decide)
  have h03 : ¬ (splitUniquePathGraph k).Adj (e 0) (e 3) := mt e.map_adj_iff.mp (by decide)
  have h13 : ¬ (splitUniquePathGraph k).Adj (e 1) (e 3) := mt e.map_adj_iff.mp (by decide)
  have hne02 : e 0 ≠ e 2 := e.injective.ne (by decide)
  have hne03 : e 0 ≠ e 3 := e.injective.ne (by decide)
  have hne13 : e 1 ≠ e 3 := e.injective.ne (by decide)
  rcases h0 : e 0 with i₀ | j₀ <;> rcases h1 : e 1 with i₁ | j₁ <;>
    rcases h2 : e 2 with i₂ | j₂ <;> rcases h3 : e 3 with i₃ | j₃
  all_goals
    simp only [h0, h1, h2, h3, not_splitUniquePathGraph_adj_inl,
      splitUniquePathGraph_adj_inr, splitUniquePathGraph_adj_inl_inr,
      splitUniquePathGraph_adj_inr_inl, ne_eq, Sum.inr.injEq, not_not, not_le]
      at h01 h12 h23 h02 h03 h13 hne02 hne03 hne13
  all_goals first
    | contradiction
    | omega

private def splitZigZagWalk (k : ℕ) :
    ∀ (i : ℕ) (hi : i < k),
      (splitUniquePathGraph k).Walk (.inl ⟨0, by omega⟩) (.inr ⟨i, hi⟩)
  | 0, hi =>
    Walk.cons ((splitUniquePathGraph_adj_inl_inr (i := ⟨0, by omega⟩) (j := ⟨0, hi⟩)).mpr
      (by dsimp; omega)) Walk.nil
  | i + 1, hi =>
    ((splitZigZagWalk k i (by omega)).concat
      ((splitUniquePathGraph_adj_inr_inl (i := ⟨i + 1, hi⟩) (j := ⟨i, by omega⟩)).mpr
        (by dsimp; omega))).concat
      ((splitUniquePathGraph_adj_inl_inr (i := ⟨i + 1, hi⟩) (j := ⟨i + 1, hi⟩)).mpr
        (by dsimp; omega))

private lemma splitZigZagWalk_support_iff (k : ℕ) :
    ∀ (i : ℕ) (hi : i < k) (v : Fin k ⊕ Fin k),
      v ∈ (splitZigZagWalk k i hi).support ↔
        ∃ j : ℕ, j ≤ i ∧ ∃ hj : j < k, v = .inl ⟨j, hj⟩ ∨ v = .inr ⟨j, hj⟩
  | 0, hi, v => by
    simp only [splitZigZagWalk, Walk.support_cons, Walk.support_nil, List.mem_cons,
      List.not_mem_nil, or_false, Nat.le_zero, exists_eq_left]
    constructor
    · rintro (rfl | rfl)
      · exact ⟨hi, Or.inl rfl⟩
      · exact ⟨hi, Or.inr rfl⟩
    · rintro ⟨_, h | h⟩
      · exact Or.inl h
      · exact Or.inr h
  | i + 1, hi, v => by
    have ih := splitZigZagWalk_support_iff k i (by omega) v
    simp only [splitZigZagWalk, Walk.support_concat, List.mem_append, List.mem_singleton]
    constructor
    · rintro ((hv | hv) | hv)
      · obtain ⟨j, hj, hjk, h⟩ := ih.mp hv
        exact ⟨j, by omega, hjk, h⟩
      · exact ⟨i + 1, le_rfl, hi, Or.inl hv⟩
      · exact ⟨i + 1, le_rfl, hi, Or.inr hv⟩
    · rintro ⟨j, hj, hjk, h⟩
      rcases Nat.lt_or_eq_of_le hj with hlt | rfl
      · exact Or.inl (Or.inl (ih.mpr ⟨j, by omega, hjk, h⟩))
      · rcases h with h | h
        · exact Or.inl (Or.inr (by simpa using h))
        · exact Or.inr (by simpa using h)

private lemma splitZigZagWalk_isPath (k : ℕ) :
    ∀ (i : ℕ) (hi : i < k), (splitZigZagWalk k i hi).IsPath
  | 0, hi => by
    simp [splitZigZagWalk]
  | i + 1, hi => by
    have ih := splitZigZagWalk_isPath k i (by omega)
    have hnot1 : .inl ⟨i + 1, hi⟩ ∉ (splitZigZagWalk k i (by omega)).support := by
      rw [splitZigZagWalk_support_iff]
      rintro ⟨j, hj, _, h | h⟩
      · rw [Sum.inl.injEq, Fin.ext_iff] at h
        dsimp at h; omega
      · exact Sum.inl_ne_inr h
    have h1 : ((splitZigZagWalk k i (by omega)).concat
        ((splitUniquePathGraph_adj_inr_inl (i := ⟨i + 1, hi⟩) (j := ⟨i, by omega⟩)).mpr
          (by dsimp; omega))).IsPath :=
      ih.concat hnot1 _
    have hnot2 : .inr ⟨i + 1, hi⟩ ∉ ((splitZigZagWalk k i (by omega)).concat
        ((splitUniquePathGraph_adj_inr_inl (i := ⟨i + 1, hi⟩) (j := ⟨i, by omega⟩)).mpr
          (by dsimp; omega))).support := by
      rw [Walk.support_concat, List.mem_append, List.mem_singleton, splitZigZagWalk_support_iff]
      rintro (⟨j, hj, _, h | h⟩ | h)
      · exact Sum.inr_ne_inl h
      · rw [Sum.inr.injEq, Fin.ext_iff] at h
        dsimp at h; omega
      · exact Sum.inr_ne_inl h
    exact h1.concat hnot2 _

private lemma splitZigZagWalk_isHamiltonian (k : ℕ) (hk : 1 ≤ k) :
    (splitZigZagWalk k (k - 1) (by omega)).IsHamiltonian := by
  refine (splitZigZagWalk_isPath k (k - 1) (by omega)).isHamiltonian_of_mem fun v ↦ ?_
  rw [splitZigZagWalk_support_iff]
  rcases v with i | i
  · exact ⟨i.val, by omega, i.isLt, Or.inl rfl⟩
  · exact ⟨i.val, by omega, i.isLt, Or.inr rfl⟩

private lemma splitAltWalk_isHamiltonian (k : ℕ) (hk : 2 ≤ k) :
    ∃ p : (splitUniquePathGraph k).Walk (.inl ⟨0, by omega⟩) (.inl ⟨k - 1, by omega⟩),
      p.IsHamiltonian := by
  have hk2 : k - 2 < k := by omega
  have hne : (⟨k - 2, hk2⟩ : Fin k) ≠ ⟨k - 1, by omega⟩ := by
    simp [Fin.ext_iff]; omega
  let p₁ := (splitZigZagWalk k (k - 2) hk2).concat
    (splitUniquePathGraph_adj_inr.mpr hne)
  let p₂ := p₁.concat
    ((splitUniquePathGraph_adj_inr_inl (i := ⟨k - 1, by omega⟩) (j := ⟨k - 1, by omega⟩)).mpr
      (by dsimp; omega))
  have hnot1 : .inr ⟨k - 1, by omega⟩ ∉ (splitZigZagWalk k (k - 2) hk2).support := by
    rw [splitZigZagWalk_support_iff]
    rintro ⟨j, hj, _, h | h⟩
    · exact Sum.inr_ne_inl h
    · rw [Sum.inr.injEq, Fin.ext_iff] at h
      dsimp at h; omega
  have hp₁ : p₁.IsPath := (splitZigZagWalk_isPath k (k - 2) hk2).concat hnot1 _
  have hnot2 : .inl ⟨k - 1, by omega⟩ ∉ p₁.support := by
    dsimp only [p₁]
    rw [Walk.support_concat, List.mem_append, List.mem_singleton, splitZigZagWalk_support_iff]
    rintro (⟨j, hj, _, h | h⟩ | h)
    · rw [Sum.inl.injEq, Fin.ext_iff] at h
      dsimp at h; omega
    · exact Sum.inl_ne_inr h
    · exact Sum.inl_ne_inr h
  have hp₂ : p₂.IsPath := hp₁.concat hnot2 _
  refine ⟨p₂, hp₂.isHamiltonian_of_mem fun v ↦ ?_⟩
  dsimp only [p₂, p₁]
  rw [Walk.support_concat, List.mem_append, List.mem_singleton, Walk.support_concat,
    List.mem_append, List.mem_singleton, splitZigZagWalk_support_iff]
  rcases v with i | i
  · by_cases hi : i.val = k - 1
    · right; exact congrArg Sum.inl (Fin.ext hi)
    · left; left; exact ⟨i.val, by omega, i.isLt, Or.inl rfl⟩
  · by_cases hi : i.val = k - 1
    · left; right; exact congrArg Sum.inr (Fin.ext hi)
    · left; left; exact ⟨i.val, by omega, i.isLt, Or.inr rfl⟩

private lemma splitUniquePathGraph_getVert_eq {k : ℕ} (hk : 2 ≤ k) {t : Fin k ⊕ Fin k}
    {p : (splitUniquePathGraph k).Walk (.inl ⟨0, by omega⟩) t} (hp : p.IsHamiltonian)
    {m : ℕ} (hm : m ≤ k) (ht : ∀ i : ℕ, i < m → ∀ hi : i < k, t ≠ .inl ⟨i, hi⟩) :
    ∀ i : ℕ, (hi : i < m) →
      p.getVert (2 * i) = .inl ⟨i, by omega⟩ ∧
        p.getVert (2 * i + 1) = .inr ⟨i, by omega⟩ := by
  have hlen : p.length = 2 * k - 1 := by
    rw [hp.length_eq, Fintype.card_sum, Fintype.card_fin]; omega
  intro i
  induction i using Nat.strong_induction_on with
  | ind i ih =>
    intro hi
    have hik : i < k := by omega
    have h2i : p.getVert (2 * i) = .inl ⟨i, hik⟩ := by
      rcases Nat.eq_zero_or_pos i with rfl | hi_pos
      · simp
      · obtain ⟨s, hs, hs_le⟩ := Walk.mem_support_iff_exists_getVert.mp
          (hp.mem_support (.inl ⟨i, hik⟩))
        have h2i_le_s : 2 * i ≤ s := by
          by_contra! hlt
          have hdiv : s / 2 < i := by omega
          rcases Nat.mod_two_eq_zero_or_one s with hmod | hmod
          · have hs_eq : s = 2 * (s / 2) := by omega
            have hvert := (ih (s / 2) hdiv (by omega)).1
            rw [← hs_eq, hs] at hvert
            have := congrArg Fin.val (Sum.inl.inj hvert)
            dsimp at this; omega
          · have hs_eq : s = 2 * (s / 2) + 1 := by omega
            have hvert := (ih (s / 2) hdiv (by omega)).2
            rw [← hs_eq, hs] at hvert
            exact Sum.inl_ne_inr hvert
        have hs_lt : s < p.length := by
          rcases hs_le.eq_or_lt with rfl | hlt
          · rw [Walk.getVert_length] at hs
            exact False.elim (ht i hi hik hs)
          · exact hlt
        by_contra hne
        have h2i_lt_s : 2 * i < s := by
          refine lt_of_le_of_ne h2i_le_s fun h ↦ hne (h ▸ hs)
        have hadj_prev : (splitUniquePathGraph k).Adj (p.getVert (s - 1)) (.inl ⟨i, hik⟩) := by
          have h1 := p.adj_getVert_succ (by omega : s - 1 < p.length)
          rw [show s - 1 + 1 = s by omega, hs] at h1
          exact h1
        have hadj_next : (splitUniquePathGraph k).Adj (.inl ⟨i, hik⟩) (p.getVert (s + 1)) := by
          have h1 := p.adj_getVert_succ hs_lt
          rwa [hs] at h1
        have hprev_inr : ∃ j₁ : Fin k, p.getVert (s - 1) = .inr j₁ ∧ j₁.val ≤ i := by
          cases hpv : p.getVert (s - 1) with
          | inl a => exact False.elim (not_splitUniquePathGraph_adj_inl (hpv ▸ hadj_prev))
          | inr j₁ =>
            rw [hpv, splitUniquePathGraph_adj_inr_inl] at hadj_prev
            exact ⟨j₁, rfl, hadj_prev⟩
        have hnext_inr : ∃ j₂ : Fin k, p.getVert (s + 1) = .inr j₂ ∧ j₂.val ≤ i := by
          cases hnx : p.getVert (s + 1) with
          | inl a => exact False.elim (not_splitUniquePathGraph_adj_inl (hnx ▸ hadj_next))
          | inr j₂ =>
            rw [hnx, splitUniquePathGraph_adj_inl_inr] at hadj_next
            exact ⟨j₂, rfl, hadj_next⟩
        obtain ⟨j₁, hpv_eq, hj₁⟩ := hprev_inr
        obtain ⟨j₂, hnx_eq, hj₂⟩ := hnext_inr
        have hj_ne : j₁.val ≠ j₂.val := fun heq ↦ by
          have hinj := hp.isPath.getVert_injOn (by simp; omega) (by simp; omega)
            (hpv_eq.trans ((congrArg Sum.inr (Fin.ext heq)).trans hnx_eq.symm))
          omega
        rcases (by omega : j₁.val < i ∨ j₂.val < i) with hj₁_lt | hj₂_lt
        · have hvert := (ih j₁.val hj₁_lt (by omega)).2
          have heq : p.getVert (2 * j₁.val + 1) = p.getVert (s - 1) := by
            rw [hvert, hpv_eq]
          have hinj := hp.isPath.getVert_injOn (by simp; omega) (by simp; omega) heq
          omega
        · have hvert := (ih j₂.val hj₂_lt (by omega)).2
          have heq : p.getVert (2 * j₂.val + 1) = p.getVert (s + 1) := by
            rw [hvert, hnx_eq]
          have hinj := hp.isPath.getVert_injOn (by simp; omega) (by simp; omega) heq
          omega
    have hadj : (splitUniquePathGraph k).Adj (.inl ⟨i, hik⟩) (p.getVert (2 * i + 1)) := by
      have h1 := p.adj_getVert_succ (by omega : 2 * i < p.length)
      rwa [h2i] at h1
    cases hnx : p.getVert (2 * i + 1) with
    | inl a => exact False.elim (not_splitUniquePathGraph_adj_inl (hnx ▸ hadj))
    | inr j =>
      rw [hnx, splitUniquePathGraph_adj_inl_inr] at hadj
      dsimp at hadj
      have hj_eq : j.val = i := by
        by_contra hne_j
        have hj_lt : j.val < i := by omega
        have hvert := (ih j.val hj_lt (by omega)).2
        have heq : p.getVert (2 * j.val + 1) = p.getVert (2 * i + 1) := by
          rw [hvert, hnx]
        have hinj := hp.isPath.getVert_injOn (by simp; omega) (by simp; omega) heq
        omega
      exact ⟨h2i, congrArg Sum.inr (Fin.ext hj_eq)⟩

private lemma walk_eq_of_isHamiltonian_getVert_eq {k : ℕ} {a b : Fin k ⊕ Fin k}
    {p₁ p₂ : (splitUniquePathGraph k).Walk a b}
    (hp₁ : p₁.IsHamiltonian) (hp₂ : p₂.IsHamiltonian)
    (hget : ∀ s < 2 * k, p₁.getVert s = p₂.getVert s) : p₁ = p₂ := by
  refine Walk.ext_support (List.ext_getElem ?_ fun s hs₁ hs₂ ↦ ?_)
  · rw [hp₁.length_support, hp₂.length_support]
  · have hs_lt : s < 2 * k := by
      rw [hp₁.length_support, Fintype.card_sum, Fintype.card_fin] at hs₁
      omega
    rw [Walk.support_getElem_eq_getVert, Walk.support_getElem_eq_getVert]
    exact hget s hs_lt

/-- For `k ≥ 2`, `splitUniquePathGraph k` has a unique Hamiltonian path from `.inl 0` to
`.inr (k - 1)`. -/
theorem splitUniquePathGraph_hamPathCount_inl_inr {k : ℕ} (hk : 2 ≤ k) :
    (splitUniquePathGraph k).hamPathCount (.inl ⟨0, by omega⟩) (.inr ⟨k - 1, by omega⟩) = 1 := by
  classical
  rw [hamPathCount_eq_natCard]
  let p₀ : (splitUniquePathGraph k).Walk (.inl ⟨0, by omega⟩) (.inr ⟨k - 1, by omega⟩) :=
    splitZigZagWalk k (k - 1) (by omega)
  have hp₀ : p₀.IsHamiltonian := splitZigZagWalk_isHamiltonian k (by omega)
  have huniq :
      ∀ p : { p : (splitUniquePathGraph k).Walk (.inl ⟨0, by omega⟩) (.inr ⟨k - 1, by omega⟩) //
        p.IsHamiltonian }, p = ⟨p₀, hp₀⟩ := by
    rintro ⟨p, hp⟩
    refine Subtype.ext (walk_eq_of_isHamiltonian_getVert_eq hp hp₀ fun s hs ↦ ?_)
    have hv1 := splitUniquePathGraph_getVert_eq hk hp le_rfl (fun _ _ _ h ↦ Sum.inr_ne_inl h)
    have hv2 := splitUniquePathGraph_getVert_eq hk hp₀ le_rfl (fun _ _ _ h ↦ Sum.inr_ne_inl h)
    rcases Nat.mod_two_eq_zero_or_one s with hmod | hmod
    · have hs_eq : s = 2 * (s / 2) := by omega
      rw [hs_eq, (hv1 (s / 2) (by omega)).1, (hv2 (s / 2) (by omega)).1]
    · have hs_eq : s = 2 * (s / 2) + 1 := by omega
      rw [hs_eq, (hv1 (s / 2) (by omega)).2, (hv2 (s / 2) (by omega)).2]
  let _ : Unique
      { p : (splitUniquePathGraph k).Walk (.inl ⟨0, by omega⟩) (.inr ⟨k - 1, by omega⟩) //
        p.IsHamiltonian } :=
    ⟨⟨⟨p₀, hp₀⟩⟩, huniq⟩
  exact Nat.card_unique

/-- For `k ≥ 2`, `splitUniquePathGraph k` has a unique Hamiltonian path from `.inl 0` to
`.inl (k - 1)`. -/
theorem splitUniquePathGraph_hamPathCount_inl_inl {k : ℕ} (hk : 2 ≤ k) :
    (splitUniquePathGraph k).hamPathCount (.inl ⟨0, by omega⟩) (.inl ⟨k - 1, by omega⟩) = 1 := by
  classical
  rw [hamPathCount_eq_natCard]
  obtain ⟨p₀, hp₀⟩ := splitAltWalk_isHamiltonian k hk
  have huniq :
      ∀ p : { p : (splitUniquePathGraph k).Walk (.inl ⟨0, by omega⟩) (.inl ⟨k - 1, by omega⟩) //
        p.IsHamiltonian }, p = ⟨p₀, hp₀⟩ := by
    rintro ⟨p, hp⟩
    have hget_pen :
        ∀ q : (splitUniquePathGraph k).Walk (.inl ⟨0, by omega⟩) (.inl ⟨k - 1, by omega⟩),
          ∀ hq : q.IsHamiltonian, q.getVert (2 * k - 2) = .inr ⟨k - 1, by omega⟩ := by
      intro q hq
      have hqlen : q.length = 2 * k - 1 := by
        rw [hq.length_eq, Fintype.card_sum, Fintype.card_fin]; omega
      have hprefix := splitUniquePathGraph_getVert_eq hk hq (by omega : k - 1 ≤ k)
        (fun i hi hik h ↦ by
          have := congrArg Fin.val (Sum.inl.inj h)
          dsimp at this; omega)
      have hadj : (splitUniquePathGraph k).Adj (q.getVert (2 * k - 2))
          (q.getVert (2 * k - 1)) := by
        simpa [show 2 * k - 2 + 1 = 2 * k - 1 by omega] using
          q.adj_getVert_succ (by omega : 2 * k - 2 < q.length)
      have hlast : q.getVert (2 * k - 1) = .inl ⟨k - 1, by omega⟩ := by
        rw [← hqlen, q.getVert_length]
      rw [hlast] at hadj
      cases hv : q.getVert (2 * k - 2) with
      | inl a => exact False.elim (not_splitUniquePathGraph_adj_inl (hv ▸ hadj))
      | inr j =>
        have hj_eq : j.val = k - 1 := by
          by_contra hne_j
          have hj_lt : j.val < k - 1 := by omega
          have hvert := (hprefix j.val hj_lt).2
          have heq : q.getVert (2 * j.val + 1) = q.getVert (2 * k - 2) := by
            rw [hvert, hv]
          have hinj := hq.isPath.getVert_injOn (by simp; omega) (by simp; omega) heq
          omega
        exact congrArg Sum.inr (Fin.ext hj_eq)
    have hplen : p.length = 2 * k - 1 := by
      rw [hp.length_eq, Fintype.card_sum, Fintype.card_fin]; omega
    have hp₀len : p₀.length = 2 * k - 1 := by
      rw [hp₀.length_eq, Fintype.card_sum, Fintype.card_fin]; omega
    have hpre₁ := splitUniquePathGraph_getVert_eq hk hp (by omega : k - 1 ≤ k)
      (fun i hi hik h ↦ by
        have := congrArg Fin.val (Sum.inl.inj h)
        dsimp at this; omega)
    have hpre₂ := splitUniquePathGraph_getVert_eq hk hp₀ (by omega : k - 1 ≤ k)
      (fun i hi hik h ↦ by
        have := congrArg Fin.val (Sum.inl.inj h)
        dsimp at this; omega)
    refine Subtype.ext (walk_eq_of_isHamiltonian_getVert_eq hp hp₀ fun s hs ↦ ?_)
    by_cases hpre : s < 2 * (k - 1)
    · rcases Nat.mod_two_eq_zero_or_one s with hmod | hmod
      · have hs_eq : s = 2 * (s / 2) := by omega
        rw [hs_eq, (hpre₁ (s / 2) (by omega)).1, (hpre₂ (s / 2) (by omega)).1]
      · have hs_eq : s = 2 * (s / 2) + 1 := by omega
        rw [hs_eq, (hpre₁ (s / 2) (by omega)).2, (hpre₂ (s / 2) (by omega)).2]
    · by_cases hpen : s = 2 * k - 2
      · rw [hpen, hget_pen p hp, hget_pen p₀ hp₀]
      · have h1 : p.getVert s = p.getVert p.length := congrArg p.getVert (by omega)
        have h2 : p₀.getVert s = p₀.getVert p₀.length := congrArg p₀.getVert (by omega)
        rw [h1, p.getVert_length, h2, p₀.getVert_length]
  let _ : Unique
      { p : (splitUniquePathGraph k).Walk (.inl ⟨0, by omega⟩) (.inl ⟨k - 1, by omega⟩) //
        p.IsHamiltonian } :=
    ⟨⟨⟨p₀, hp₀⟩⟩, huniq⟩
  exact Nat.card_unique

/-- There exist arbitrarily large `P₄`-free graphs (cographs) on `Fin n` having at least two
unordered vertex pairs joined by a unique Hamiltonian path. -/
theorem obs_infFam3 :
    ∀ N : ℕ, ∃ (n : ℕ) (G : SimpleGraph (Fin n)),
      N ≤ n ∧ G.IsInducedSubgraphFree (pathGraph 4) ∧
        ∃ a₁ b₁ a₂ b₂ : Fin n, a₁ ≠ b₁ ∧ a₂ ≠ b₂ ∧ s(a₁, b₁) ≠ s(a₂, b₂) ∧
          G.hamPathCount a₁ b₁ = 1 ∧ G.hamPathCount a₂ b₂ = 1 := by
  intro N
  let k : ℕ := max 2 N
  let n : ℕ := 2 * k
  let e : Fin k ⊕ Fin k ≃ Fin n := finSumFinEquiv.trans (finCongr (by omega))
  let G : SimpleGraph (Fin n) := (splitUniquePathGraph k).comap e.symm
  let iso : G ≃g splitUniquePathGraph k := Iso.comap e.symm (splitUniquePathGraph k)
  let a₁ : Fin n := iso.symm (.inl ⟨0, by omega⟩)
  let b₁ : Fin n := iso.symm (.inr ⟨k - 1, by omega⟩)
  let a₂ : Fin n := iso.symm (.inl ⟨0, by omega⟩)
  let b₂ : Fin n := iso.symm (.inl ⟨k - 1, by omega⟩)
  have h1 : G.hamPathCount a₁ b₁ = 1 := by
    rw [← iso.symm.hamPathCount_eq]
    exact splitUniquePathGraph_hamPathCount_inl_inr (by omega)
  have h2 : G.hamPathCount a₂ b₂ = 1 := by
    rw [← iso.symm.hamPathCount_eq]
    exact splitUniquePathGraph_hamPathCount_inl_inl (by omega)
  have hne_pair : s(a₁, b₁) ≠ s(a₂, b₂) := by
    intro heq
    rcases Sym2.eq_iff.mp heq with ⟨_, hrb⟩ | ⟨_, hlb⟩
    · exact Sum.inr_ne_inl (iso.symm.injective hrb)
    · exact Sum.inr_ne_inl (iso.symm.injective hlb)
  refine ⟨n, G, by omega,
    (iso.isInducedSubgraphFree_iff_left _).mpr (splitUniquePathGraph_isCograph k),
    a₁, b₁, a₂, b₂,
    iso.symm.injective.ne (by simp),
    iso.symm.injective.ne (by simp [Fin.ext_iff]; omega),
    hne_pair, h1, h2⟩

end ObsInfFam3

end Papers.arxiv_2606_02279
