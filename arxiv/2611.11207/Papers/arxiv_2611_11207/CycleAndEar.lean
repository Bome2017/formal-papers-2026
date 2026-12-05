module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pingshan Li, "On the K\H{o}nig-Egerv\'{a}ry
   theorem for $k$-trees", arXiv:2611.11207 (v1), https://arxiv.org/abs/2611.11207. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.SimpleGraph.CycleGraph
public import Mathlib.Combinatorics.SimpleGraph.Metric
public import Papers.arxiv_2611_11207.Defs
public import TauCeti.Combinatorics.SimpleGraph.Connectivity.Ear.Open

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Cycle Lemma and Whitney's Ear Decomposition

This file formalizes the cycle-graph parameters $\nu_k(C_n)$ and $\tau_k(C_n)$, the three-part
cycle lemma for $\mathcal{J}_k$, Whitney's open ear decomposition theorem for $2$-connected
graphs, and the step-size helpers needed for the necessity direction, using only standard Lean
axioms.

## Main declarations

- `Papers.«arxiv-2611.11207».isCycle_nonempty_iso_cycleGraph`: every cycle subgraph is isomorphic
  to `cycleGraph c.length`.
- `Papers.«arxiv-2611.11207».genKMatchingNum_cycleGraph`,
  `Papers.«arxiv-2611.11207».genKVertexCoverNum_cycleGraph`: exact formulas for $\nu_k(C_n)$ and
  $\tau_k(C_n)$.
- `Papers.«arxiv-2611.11207».cycle_length_dvd_of_inClassJ`,
  `Papers.«arxiv-2611.11207».isMinimumGenKVertexCover_cycleGraph_mul_iff`,
  `Papers.«arxiv-2611.11207».cycle_dist_dvd_of_inClassJ`,
  `Papers.«arxiv-2611.11207».cycle_iso_mod_eq_of_inClassJ`: Lemma 2.2 (parts (i)–(iii)).
- `Papers.«arxiv-2611.11207».whitney_earDecomposition_iff`,
  `Papers.«arxiv-2611.11207».whitney_earDecomposition_initial_cycle`: Whitney's ear
  decomposition theorem (Theorem 2.3).
- `Papers.«arxiv-2611.11207».isVertexConnected_two_induce_verts`,
  `Papers.«arxiv-2611.11207».EarDecomposition.IsOpen.exists_first_gt_ncard`,
  `Papers.«arxiv-2611.11207».EarDecomposition.IsOpen.ear_length_ge_of_step`: ear-step helpers.

## Source correspondence

- `K-E-theorem_for_trees.tex`, Section 2, Lemma 2.2
  (lines 195–229) and Theorem 2.3 (lines 237–239), `arXiv:2611.11207v1`.
-/

namespace Papers.arxiv_2611_11207

open SimpleGraph

public section

/-! ### Cycle-graph isomorphism and parameters -/

private theorem fin_sub_val_eq_one_iff {n : ℕ} (hn : 2 ≤ n) (a b : Fin n) :
    (b - a).val = 1 ↔ (a.val + 1 = b.val ∨ (a.val = n - 1 ∧ b.val = 0)) := by
  by_cases hle : a ≤ b
  · rw [Fin.coe_sub_iff_le.mpr hle]
    have ha : a.val < n := a.isLt
    have hb : b.val < n := b.isLt
    have hab : a.val ≤ b.val := hle
    omega
  · have hlt : b < a := lt_of_not_ge hle
    rw [Fin.coe_sub_iff_lt.mpr hlt]
    have ha : a.val < n := a.isLt
    have hb : b.val < n := b.isLt
    have hba : b.val < a.val := hlt
    omega

/-- Every cycle subgraph `c.toSubgraph.coe` is isomorphic to `cycleGraph c.length`. -/
theorem isCycle_nonempty_iso_cycleGraph {V : Type*} {G : SimpleGraph V} {u : V}
    {c : G.Walk u u} (hc : c.IsCycle) :
    Nonempty (c.toSubgraph.coe ≃g cycleGraph c.length) := by
  have hlen3 : 3 ≤ c.length := hc.three_le_length
  have hinj : Function.Injective (fun i : Fin c.length ↦
      (⟨c.getVert i.1, (Walk.mem_verts_toSubgraph c).mpr (c.getVert_mem_support i.1)⟩ :
        c.toSubgraph.verts)) := by
    intro i j hij
    apply Fin.ext
    exact hc.getVert_injOn' (by simp only [Set.mem_ofPred_eq]; omega)
      (by simp only [Set.mem_ofPred_eq]; omega) (congrArg Subtype.val hij)
  have hsurj : Function.Surjective (fun i : Fin c.length ↦
      (⟨c.getVert i.1, (Walk.mem_verts_toSubgraph c).mpr (c.getVert_mem_support i.1)⟩ :
        c.toSubgraph.verts)) := by
    rintro ⟨v, hv⟩
    rw [Walk.mem_verts_toSubgraph, Walk.mem_support_iff_exists_getVert] at hv
    obtain ⟨i, hiv, hi⟩ := hv
    rcases lt_or_eq_of_le hi with hlt | rfl
    · exact ⟨⟨i, hlt⟩, Subtype.ext hiv⟩
    · refine ⟨⟨0, by omega⟩, Subtype.ext ?_⟩
      simpa [Walk.getVert_zero, Walk.getVert_length] using hiv
  let e : Fin c.length ≃ c.toSubgraph.verts := Equiv.ofBijective _ ⟨hinj, hsurj⟩
  have hadj : ∀ a b : Fin c.length,
      c.toSubgraph.coe.Adj (e a) (e b) ↔ (cycleGraph c.length).Adj a b := by
    intro a b
    change c.toSubgraph.Adj (c.getVert a.1) (c.getVert b.1) ↔ (cycleGraph c.length).Adj a b
    rw [c.toSubgraph_adj_iff, cycleGraph_adj']
    constructor
    · rintro ⟨m, hm, hm'⟩
      have hsub : (b - a).val = 1 ∨ (a - b).val = 1 := by
        rw [fin_sub_val_eq_one_iff (by omega) a b, fin_sub_val_eq_one_iff (by omega) b a]
        simp only [Sym2.eq, Sym2.rel_iff', Prod.mk.injEq, Prod.swap_prod_mk] at hm
        have hm_le : m ≤ c.length - 1 := by omega
        rcases eq_or_lt_of_le hm_le with rfl | hm_lt
        · have hget : c.getVert (c.length - 1 + 1) = c.getVert 0 := by
            rw [show c.length - 1 + 1 = c.length by omega, Walk.getVert_length, Walk.getVert_zero]
          rw [hget] at hm
          rcases hm with ⟨ha, hb⟩ | ⟨hb, ha⟩
          · have h1 : a.1 = c.length - 1 :=
              hc.getVert_injOn' (by simp; omega) (by simp) ha.symm
            have h2 : b.1 = 0 :=
              hc.getVert_injOn' (by simp; omega) (by simp) hb.symm
            left; right; exact ⟨h1, h2⟩
          · have h1 : a.1 = 0 :=
              hc.getVert_injOn' (by simp; omega) (by simp) ha.symm
            have h2 : b.1 = c.length - 1 :=
              hc.getVert_injOn' (by simp; omega) (by simp) hb.symm
            right; right; exact ⟨h2, h1⟩
        · rcases hm with ⟨ha, hb⟩ | ⟨hb, ha⟩
          · have h1 : a.1 = m :=
              hc.getVert_injOn' (by simp; omega) (by simp; omega) ha.symm
            have h2 : b.1 = m + 1 :=
              hc.getVert_injOn' (by simp; omega) (by simp; omega) hb.symm
            left; left; omega
          · have h1 : a.1 = m + 1 :=
              hc.getVert_injOn' (by simp; omega) (by simp; omega) ha.symm
            have h2 : b.1 = m :=
              hc.getVert_injOn' (by simp; omega) (by simp; omega) hb.symm
            right; left; omega
      exact hsub.symm
    · intro h
      have h1 : (b - a).val = 1 ∨ (a - b).val = 1 := h.symm
      rw [fin_sub_val_eq_one_iff (by omega) a b, fin_sub_val_eq_one_iff (by omega) b a] at h1
      rcases h1 with (hab | ⟨ha, hb⟩) | (hba | ⟨hb, ha⟩)
      · refine ⟨a.1, ?_, a.isLt⟩
        rw [hab]
      · refine ⟨c.length - 1, ?_, by omega⟩
        rw [ha, show c.length - 1 + 1 = c.length by omega, Walk.getVert_length, hb,
          Walk.getVert_zero]
      · refine ⟨b.1, ?_, b.isLt⟩
        rw [hba, Sym2.eq_swap]
      · refine ⟨c.length - 1, ?_, by omega⟩
        rw [hb, show c.length - 1 + 1 = c.length by omega, Walk.getVert_length, ha,
          Walk.getVert_zero, Sym2.eq_swap]
  exact ⟨(⟨e, hadj _ _⟩ : cycleGraph c.length ≃g c.toSubgraph.coe).symm⟩

private def pathEmbedCycleSegment {n k : ℕ} (_hk : 1 ≤ k) (hn : k ≤ n) (a : Fin n) :
    pathGraph k →g cycleGraph n where
  toFun t := ⟨(a.1 + t.1) % n, Nat.mod_lt _ (by omega)⟩
  map_rel' {x y} h := by
    rw [pathGraph_adj] at h
    rw [cycleGraph_adj']
    have hx : x.1 < k := x.isLt
    have hy : y.1 < k := y.isLt
    have ha : a.1 < n := a.isLt
    have hstep : ∀ u v : Fin k, u.1 + 1 = v.1 →
        ((⟨(a.1 + v.1) % n, Nat.mod_lt _ (by omega)⟩ : Fin n) -
         ⟨(a.1 + u.1) % n, Nat.mod_lt _ (by omega)⟩).val = 1 := by
      intro u v huv
      have hu : u.1 < k := u.isLt
      have hv : v.1 < k := v.isLt
      by_cases hlt : a.1 + v.1 < n
      · have h1 : (a.1 + u.1) % n = a.1 + u.1 := Nat.mod_eq_of_lt (by omega)
        have h2 : (a.1 + v.1) % n = a.1 + v.1 := Nat.mod_eq_of_lt hlt
        have hle : (⟨(a.1 + u.1) % n, Nat.mod_lt _ (by omega)⟩ : Fin n) ≤
            ⟨(a.1 + v.1) % n, Nat.mod_lt _ (by omega)⟩ := by
          rw [Fin.le_def]; dsimp; omega
        rw [Fin.coe_sub_iff_le.mpr hle]
        dsimp; omega
      · by_cases hlt_u : a.1 + u.1 < n
        · have h1 : (a.1 + u.1) % n = a.1 + u.1 := Nat.mod_eq_of_lt hlt_u
          have h2 : (a.1 + v.1) % n = 0 := by
            have heq : a.1 + v.1 = n := by omega
            simp [heq]
          have hle : (⟨(a.1 + v.1) % n, Nat.mod_lt _ (by omega)⟩ : Fin n) <
              ⟨(a.1 + u.1) % n, Nat.mod_lt _ (by omega)⟩ := by
            rw [Fin.lt_def]; dsimp; omega
          rw [Fin.coe_sub_iff_lt.mpr hle]
          dsimp; omega
        · have h1 : (a.1 + u.1) % n = a.1 + u.1 - n := by
            rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
          have h2 : (a.1 + v.1) % n = a.1 + v.1 - n := by
            rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
          have hle : (⟨(a.1 + u.1) % n, Nat.mod_lt _ (by omega)⟩ : Fin n) ≤
              ⟨(a.1 + v.1) % n, Nat.mod_lt _ (by omega)⟩ := by
            rw [Fin.le_def]; dsimp; omega
          rw [Fin.coe_sub_iff_le.mpr hle]
          dsimp; omega
    rcases h with hxy | hyx
    · exact Or.inr (hstep x y hxy)
    · exact Or.inl (hstep y x hyx)

private theorem pathEmbedCycleSegment_injective {n k : ℕ} (hk : 1 ≤ k) (hn : k ≤ n) (a : Fin n) :
    Function.Injective (pathEmbedCycleSegment hk hn a) := by
  intro x y hxy
  have hv := congrArg Fin.val hxy
  dsimp [pathEmbedCycleSegment] at hv
  have hx : x.1 < k := x.isLt
  have hy : y.1 < k := y.isLt
  have ha : a.1 < n := a.isLt
  apply Fin.ext
  by_cases hax : a.1 + x.1 < n <;> by_cases hay : a.1 + y.1 < n
  · rw [Nat.mod_eq_of_lt hax, Nat.mod_eq_of_lt hay] at hv; omega
  · rw [Nat.mod_eq_of_lt hax, Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at hv
    omega
  · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt hay] at hv
    omega
  · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega),
      Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at hv
    omega

private lemma isKTreeSubgraph_cycleSegment {n k : ℕ} (hk : 1 ≤ k) (hn : k ≤ n) (a : Fin n) :
    ∃ S : (cycleGraph n).Subgraph,
      IsKTreeSubgraph (cycleGraph n) k S ∧
      S.verts = Set.range
        (fun t : Fin k ↦ (⟨(a.1 + t.1) % n, Nat.mod_lt _ (by omega)⟩ : Fin n)) := by
  let f := pathEmbedCycleSegment hk hn a
  have hf : Function.Injective f := pathEmbedCycleSegment_injective hk hn a
  have htop : IsKTreeSubgraph (pathGraph k) k (⊤ : (pathGraph k).Subgraph) := by
    rw [isKTreeSubgraph_def]
    refine ⟨Set.toFinite _, ?_, ?_⟩
    · rw [Subgraph.verts_top, Set.ncard_univ, Nat.card_fin]
    · exact (Subgraph.topIso (G := pathGraph k)).isTree_iff.mpr
        (isTree_pathGraph.mpr (by omega))
  refine ⟨(⊤ : (pathGraph k).Subgraph).map f, htop.map f hf, ?_⟩
  ext v
  simp [Subgraph.map_verts, f, pathEmbedCycleSegment]

/-- The generalized $k$-matching number of `cycleGraph n` is `n / k` for `1 ≤ k` and `3 ≤ n`. -/
theorem genKMatchingNum_cycleGraph {n k : ℕ} (hk : 1 ≤ k) (hn : 3 ≤ n) :
    genKMatchingNum (cycleGraph n) k = n / k := by
  apply le_antisymm
  · have hmul := genKMatchingNum_mul_le_card (cycleGraph n) hk
    rw [Nat.card_fin] at hmul
    exact (Nat.le_div_iff_mul_le (by omega)).mpr hmul
  · by_cases hkn : n < k
    · rw [Nat.div_eq_of_lt hkn]
      exact Nat.zero_le _
    · push Not at hkn
      let q := n / k
      let S : Fin q → (cycleGraph n).Subgraph := fun j ↦
        (isKTreeSubgraph_cycleSegment hk hkn ⟨j.1 * k, by
          calc j.1 * k < q * k := Nat.mul_lt_mul_of_pos_right j.isLt hk
            _ ≤ n := Nat.div_mul_le_self n k⟩).choose
      have hS : ∀ j : Fin q, IsKTreeSubgraph (cycleGraph n) k (S j) ∧
          (S j).verts = Set.range (fun t : Fin k ↦
            (⟨(j.1 * k + t.1) % n, Nat.mod_lt _ (by omega)⟩ : Fin n)) := fun j ↦
        (isKTreeSubgraph_cycleSegment hk hkn _).choose_spec
      have hdisj : Pairwise fun j₁ j₂ : Fin q ↦ Disjoint (S j₁).verts (S j₂).verts := by
        intro j₁ j₂ hne
        rw [Set.disjoint_left]
        intro v hv₁ hv₂
        rw [(hS j₁).2] at hv₁
        rw [(hS j₂).2] at hv₂
        obtain ⟨t₁, rfl⟩ := hv₁
        obtain ⟨t₂, ht₂⟩ := hv₂
        have hlt1 : j₁.1 * k + t₁.1 < n := by
          have hj1 : j₁.1 + 1 ≤ q := j₁.isLt
          calc j₁.1 * k + t₁.1 < j₁.1 * k + k := Nat.add_lt_add_left t₁.isLt _
            _ = (j₁.1 + 1) * k := by ring
            _ ≤ q * k := Nat.mul_le_mul_right k hj1
            _ ≤ n := Nat.div_mul_le_self n k
        have hlt2 : j₂.1 * k + t₂.1 < n := by
          have hj2 : j₂.1 + 1 ≤ q := j₂.isLt
          calc j₂.1 * k + t₂.1 < j₂.1 * k + k := Nat.add_lt_add_left t₂.isLt _
            _ = (j₂.1 + 1) * k := by ring
            _ ≤ q * k := Nat.mul_le_mul_right k hj2
            _ ≤ n := Nat.div_mul_le_self n k
        have hval := congrArg Fin.val ht₂
        dsimp only at hval
        rw [Nat.mod_eq_of_lt hlt1, Nat.mod_eq_of_lt hlt2] at hval
        have hj_eq : j₁ = j₂ := Fin.ext (by
          by_contra hne_val
          rcases lt_or_gt_of_ne hne_val with h | h
          · have : (j₁.1 + 1) * k ≤ j₂.1 * k := Nat.mul_le_mul_right k h
            nlinarith [t₁.isLt, t₂.isLt]
          · have : (j₂.1 + 1) * k ≤ j₁.1 * k := Nat.mul_le_mul_right k h
            nlinarith [t₁.isLt, t₂.isLt])
        exact hne hj_eq
      have hinjS : Function.Injective S := by
        intro j₁ j₂ heq
        by_contra hne
        obtain ⟨v, hv⟩ := (hS j₁).1.nonempty
        exact (hdisj hne).le_bot ⟨hv, heq ▸ hv⟩
      have hM : IsGenKMatching (cycleGraph n) k (Set.range S) := by
        rw [isGenKMatching_def]
        refine ⟨?_, ?_⟩
        · rintro _ ⟨j, rfl⟩
          exact (hS j).1
        · rintro _ ⟨j₁, rfl⟩ _ ⟨j₂, rfl⟩ hne
          exact hdisj (fun h ↦ hne (congrArg S h))
      have hcardM : (Set.range S).ncard = q := by
        rw [Set.ncard_range_of_injective hinjS, Nat.card_fin]
      calc q = (Set.range S).ncard := hcardM.symm
        _ ≤ genKMatchingNum (cycleGraph n) k := hM.ncard_le_genKMatchingNum hk (Set.toFinite _)

/-- When `n < k`, `cycleGraph n` has no $k$-tree subgraphs, so `genKVertexCoverNum` is `0`. -/
theorem genKVertexCoverNum_cycleGraph_of_lt {n k : ℕ} (hkn : n < k) :
    genKVertexCoverNum (cycleGraph n) k = 0 := by
  have hcov : IsGenKVertexCover (cycleGraph n) k ∅ := by
    rw [isGenKVertexCover_def]
    intro S hS
    exfalso
    have hle : S.verts.ncard ≤ n := by
      calc S.verts.ncard ≤ (Set.univ : Set (Fin n)).ncard :=
            Set.ncard_le_ncard (Set.subset_univ _) (Set.toFinite _)
        _ = n := by rw [Set.ncard_univ, Nat.card_fin]
    have hcard := hS.ncard_eq
    omega
  exact Nat.eq_zero_of_le_zero (by simpa using genKVertexCoverNum_le_ncard Set.finite_empty hcov)

private lemma cycleGraph_compl_multiples_div_eq {n k : ℕ} (hk : 1 ≤ k) (hn : 3 ≤ n)
    {x y : ↥{v : Fin n | k ∣ v.1}ᶜ}
    (p : ((cycleGraph n).induce {v : Fin n | k ∣ v.1}ᶜ).Walk x y) :
    x.1.1 / k = y.1.1 / k := by
  induction p with
  | nil => rfl
  | @cons a b c hab _ ih =>
    have ha0 : a.1.1 ≠ 0 := fun h0 ↦ a.2 (by simp [h0])
    have hb0 : b.1.1 ≠ 0 := fun h0 ↦ b.2 (by simp [h0])
    have hand : ¬ k ∣ a.1.1 := a.2
    have hbnd : ¬ k ∣ b.1.1 := b.2
    have hadj : (cycleGraph n).Adj a.1 b.1 := hab
    rw [cycleGraph_adj'] at hadj
    have hdiv_ab : a.1.1 / k = b.1.1 / k := by
      have h1 : (b.1 - a.1).val = 1 ∨ (a.1 - b.1).val = 1 := hadj.symm
      rw [fin_sub_val_eq_one_iff (by omega) a.1 b.1,
        fin_sub_val_eq_one_iff (by omega) b.1 a.1] at h1
      rcases h1 with (hab' | ⟨_, hb⟩) | (hba' | ⟨_, ha⟩)
      · have hb_mod_ne : b.1.1 % k ≠ 0 := Nat.dvd_iff_mod_eq_zero.not.mp hbnd
        have ha_mod_lt : a.1.1 % k < k := Nat.mod_lt _ hk
        have ha_lt : a.1.1 % k < k - 1 := by
          by_contra hge
          have hmod : a.1.1 % k = k - 1 := by omega
          have hadd : (a.1.1 + 1) % k = 0 := by
            rw [← Nat.mod_add_mod, hmod, show k - 1 + 1 = k by omega, Nat.mod_self]
          exact hb_mod_ne (by rw [← hab', hadd])
        rw [← hab']
        have hdiv := Nat.div_add_mod a.1.1 k
        have h1' : a.1.1 + 1 = k * (a.1.1 / k) + (a.1.1 % k + 1) := by omega
        rw [h1', Nat.mul_add_div hk, Nat.div_eq_of_lt (by omega : a.1.1 % k + 1 < k), add_zero]
      · exact absurd hb hb0
      · have ha_mod_ne : a.1.1 % k ≠ 0 := Nat.dvd_iff_mod_eq_zero.not.mp hand
        have hb_mod_lt : b.1.1 % k < k := Nat.mod_lt _ hk
        have hb_lt : b.1.1 % k < k - 1 := by
          by_contra hge
          have hmod : b.1.1 % k = k - 1 := by omega
          have hadd : (b.1.1 + 1) % k = 0 := by
            rw [← Nat.mod_add_mod, hmod, show k - 1 + 1 = k by omega, Nat.mod_self]
          exact ha_mod_ne (by rw [← hba', hadd])
        rw [← hba']
        have hdiv := Nat.div_add_mod b.1.1 k
        have h1' : b.1.1 + 1 = k * (b.1.1 / k) + (b.1.1 % k + 1) := by omega
        rw [h1', Nat.mul_add_div hk, Nat.div_eq_of_lt (by omega : b.1.1 % k + 1 < k), add_zero]
      · exact absurd ha ha0
    exact hdiv_ab.trans ih

private lemma isGenKVertexCover_cycleGraph_multiples {n k : ℕ} (hk : 1 ≤ k) (hn : 3 ≤ n) :
    IsGenKVertexCover (cycleGraph n) k {v : Fin n | k ∣ v.1} := by
  rw [isGenKVertexCover_iff_forall_component_ncard_lt (cycleGraph n) hk]
  intro C
  obtain ⟨v₀, hv₀⟩ := C.nonempty_supp
  have hconst : ∀ w ∈ C.supp, w.1.1 / k = v₀.1.1 / k ∧ w.1.1 % k ≠ 0 := by
    intro w hw
    have hnotdvd : w.1.1 % k ≠ 0 := fun hmod ↦ w.2 (Nat.dvd_of_mod_eq_zero hmod)
    refine ⟨?_, hnotdvd⟩
    have hreach : ((cycleGraph n).induce {v : Fin n | k ∣ v.1}ᶜ).Reachable v₀ w := by
      rw [← ConnectedComponent.eq]
      exact ((C.mem_supp_iff v₀).mp hv₀).trans ((C.mem_supp_iff w).mp hw).symm
    obtain ⟨p⟩ := hreach
    exact (cycleGraph_compl_multiples_div_eq hk hn p).symm
  let f : ↑C.supp → Fin (k - 1) := fun w ↦
    ⟨w.1.1.1 % k - 1, by
      have hm := (hconst w.1 w.2).2
      have hlt := Nat.mod_lt w.1.1.1 hk
      omega⟩
  have hinj : Function.Injective f := by
    intro w₁ w₂ heq
    have hv := congrArg Fin.val heq
    dsimp [f] at hv
    have hm₁ := (hconst w₁.1 w₁.2).2
    have hm₂ := (hconst w₂.1 w₂.2).2
    have hd₁ := (hconst w₁.1 w₁.2).1
    have hd₂ := (hconst w₂.1 w₂.2).1
    have hmod_eq : w₁.1.1.1 % k = w₂.1.1.1 % k := by omega
    have hdiv_eq : w₁.1.1.1 / k = w₂.1.1.1 / k := hd₁.trans hd₂.symm
    apply Subtype.ext; apply Subtype.ext; apply Fin.ext
    calc w₁.1.1.1 = k * (w₁.1.1.1 / k) + w₁.1.1.1 % k := (Nat.div_add_mod _ _).symm
      _ = k * (w₂.1.1.1 / k) + w₂.1.1.1 % k := by rw [hdiv_eq, hmod_eq]
      _ = w₂.1.1.1 := Nat.div_add_mod _ _
  have hcard : Nat.card ↥C.supp ≤ k - 1 := by
    calc Nat.card ↥C.supp ≤ Nat.card (Fin (k - 1)) := Nat.card_le_card_of_injective f hinj
      _ = k - 1 := Nat.card_fin _
  rw [Nat.card_coe_set_eq] at hcard
  omega

private lemma ncard_multiples_fin (n k : ℕ) (hk : 1 ≤ k) (_hn : 1 ≤ n) :
    ({v : Fin n | k ∣ v.1} : Set (Fin n)).ncard = (n + k - 1) / k := by
  let m := (n + k - 1) / k
  let g : Fin m → Fin n := fun j ↦ ⟨j.1 * k, by
    have hj : j.1 + 1 ≤ m := j.isLt
    have hm : m * k ≤ n + k - 1 := Nat.div_mul_le_self (n + k - 1) k
    have hmul : (j.1 + 1) * k ≤ m * k := Nat.mul_le_mul_right k hj
    have hadd : j.1 * k + k = (j.1 + 1) * k := by ring
    omega⟩
  have hinj : Function.Injective g := by
    intro a b hab
    have hv := congrArg Fin.val hab
    dsimp [g] at hv
    exact Fin.ext (Nat.eq_of_mul_eq_mul_right hk hv)
  have hrange : Set.range g = {v : Fin n | k ∣ v.1} := by
    ext v
    constructor
    · rintro ⟨j, rfl⟩
      exact dvd_mul_left k j.1
    · rintro ⟨j, hj⟩
      have hjn : j * k < n := by rw [mul_comm, ← hj]; exact v.isLt
      have hjm : j < m := by
        rw [← Nat.add_one_le_iff, Nat.le_div_iff_mul_le hk]
        have hadd : (j + 1) * k = j * k + k := by ring
        omega
      refine ⟨⟨j, hjm⟩, Fin.ext ?_⟩
      dsimp [g]
      rw [hj, mul_comm]
  rw [← hrange, Set.ncard_range_of_injective hinj, Nat.card_fin]

private lemma card_le_ncard_mul_of_isGenKVertexCover_cycleGraph {n k : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n)
    {X : Set (Fin n)} (hX : IsGenKVertexCover (cycleGraph n) k X) :
    n ≤ X.ncard * k := by
  classical
  have : NeZero n := ⟨by omega⟩
  rw [isGenKVertexCover_def] at hX
  have hcov_univ : (Set.univ : Set (Fin n)) ⊆
      ⋃ x ∈ X, Set.range (fun t : Fin k ↦ x + ⟨t.1, by omega⟩) := by
    intro v _
    let a : Fin n := v - ⟨k - 1, by omega⟩
    obtain ⟨S, hSk, hSverts⟩ := isKTreeSubgraph_cycleSegment hk hkn a
    obtain ⟨x, hxX, hxS⟩ := hX S hSk
    rw [hSverts, Set.mem_range] at hxS
    obtain ⟨s, rfl⟩ := hxS
    refine Set.mem_iUnion₂.mpr ⟨_, hxX, ⟨k - 1 - s.1, by omega⟩, ?_⟩
    apply Fin.ext
    have hmod : (a.1 + s.1) % n + (k - 1 - s.1) ≡ a.1 + s.1 + (k - 1 - s.1) [MOD n] := by
      exact Nat.ModEq.add_right _ (Nat.mod_modEq _ _)
    have hsum : a.1 + s.1 + (k - 1 - s.1) = a.1 + (k - 1) := by omega
    have hv_eq : (a + ⟨k - 1, by omega⟩).1 = v.1 := by
      have ha_sub : a + ⟨k - 1, by omega⟩ = v := sub_add_cancel v _
      exact congrArg Fin.val ha_sub
    calc ((⟨(a.1 + s.1) % n, Nat.mod_lt _ (by omega)⟩ : Fin n) + ⟨k - 1 - s.1, by omega⟩).1
        = ((a.1 + s.1) % n + (k - 1 - s.1)) % n := rfl
      _ = (a.1 + s.1 + (k - 1 - s.1)) % n := hmod
      _ = (a.1 + (k - 1)) % n := by rw [hsum]
      _ = (a + ⟨k - 1, by omega⟩).1 := rfl
      _ = v.1 := hv_eq
  let fX := X.toFinite.toFinset
  have hsub_fin : (Finset.univ : Finset (Fin n)) ⊆
      fX.biUnion (fun x ↦ Finset.univ.image (fun t : Fin k ↦ x + ⟨t.1, by omega⟩)) := by
    intro v _
    have hv := hcov_univ (Set.mem_univ v)
    simp only [Set.mem_iUnion, Set.mem_range, exists_prop] at hv
    obtain ⟨x, hxX, t, rfl⟩ := hv
    exact Finset.mem_biUnion.mpr ⟨x, (Set.Finite.mem_toFinset _).mpr hxX,
      Finset.mem_image_of_mem _ (Finset.mem_univ t)⟩
  have hcard := Finset.card_le_card hsub_fin
  rw [Finset.card_univ, Fintype.card_fin] at hcard
  have hbi : (fX.biUnion (fun x ↦
      Finset.univ.image (fun t : Fin k ↦ x + ⟨t.1, by omega⟩))).card ≤
      ∑ _x ∈ fX, k := by
    refine Finset.card_biUnion_le.trans (Finset.sum_le_sum fun x _ ↦ ?_)
    exact (Finset.card_image_le).trans (by simp)
  rw [Finset.sum_const, smul_eq_mul, ← Set.ncard_eq_toFinset_card X (Set.toFinite X)] at hbi
  exact hcard.trans hbi

/-- The generalized $k$-vertex cover number of `cycleGraph n` is `(n + k - 1) / k` for
`1 ≤ k`, `3 ≤ n`, and `k ≤ n`. -/
theorem genKVertexCoverNum_cycleGraph {n k : ℕ} (hk : 1 ≤ k) (hn : 3 ≤ n) (hkn : k ≤ n) :
    genKVertexCoverNum (cycleGraph n) k = (n + k - 1) / k := by
  apply le_antisymm
  · have hcov := isGenKVertexCover_cycleGraph_multiples hk hn
    have hcard := ncard_multiples_fin n k hk (by omega)
    rw [← hcard]
    exact genKVertexCoverNum_le_ncard (Set.toFinite _) hcov
  · obtain ⟨X, _, hX, hXcard⟩ := exists_isGenKVertexCover_ncard_eq (cycleGraph n) k
    rw [← hXcard]
    have hmul := card_le_ncard_mul_of_isGenKVertexCover_cycleGraph hk hkn hX
    calc (n + k - 1) / k ≤ (X.ncard * k + (k - 1)) / k := Nat.div_le_div_right (by omega)
      _ = (k * X.ncard + (k - 1)) / k := by rw [mul_comm]
      _ = X.ncard + (k - 1) / k := Nat.mul_add_div hk _ _
      _ = X.ncard := by rw [Nat.div_eq_of_lt (by omega), add_zero]

/-! ### Lemma 2.2 -/

private lemma dvd_of_ceil_div_le_floor_div {n k : ℕ} (hk : 1 ≤ k)
    (hle : (n + k - 1) / k ≤ n / k) : k ∣ n := by
  rw [Nat.dvd_iff_mod_eq_zero]
  by_contra hmod
  have h1 : 1 ≤ n % k := Nat.pos_of_ne_zero hmod
  have h2 : n = k * (n / k) + n % k := (Nat.div_add_mod n k).symm
  have h3 : (n / k + 1) * k ≤ n + k - 1 := by
    have : (n / k + 1) * k = k * (n / k) + k := by ring
    omega
  have h4 : n / k + 1 ≤ (n + k - 1) / k := (Nat.le_div_iff_mul_le hk).mpr h3
  omega

/-- Part (i) of Lemma 2.2: every cycle of length at least `k` in a graph in
$\mathcal{J}_k$ has length divisible by `k`. -/
theorem cycle_length_dvd_of_inClassJ {V : Type*} [Finite V] {G : SimpleGraph V} {k : ℕ}
    (hk : 3 ≤ k) (hG : InClassJ G k) {u : V} {c : G.Walk u u} (hc : c.IsCycle)
    (hlen : k ≤ c.length) : k ∣ c.length := by
  have hk1 : 1 ≤ k := by omega
  have hn3 : 3 ≤ c.length := hc.three_le_length
  obtain ⟨φ⟩ := isCycle_nonempty_iso_cycleGraph hc
  let F := G.induce c.toSubgraph.verts
  have hleF : c.toSubgraph.coe ≤ F := fun _ _ h ↦ c.toSubgraph.adj_sub h
  have hcardF : Nat.card c.toSubgraph.verts = c.length := by
    rw [Nat.card_congr φ.toEquiv, Nat.card_fin]
  have htau : (c.length + k - 1) / k ≤ genKVertexCoverNum F k := by
    rw [← genKVertexCoverNum_cycleGraph hk1 hn3 hlen, ← Iso.genKVertexCoverNum_eq φ k]
    exact genKVertexCoverNum_mono hleF k
  have hnu : genKMatchingNum F k ≤ c.length / k := by
    have hmul := genKMatchingNum_mul_le_card F hk1
    rw [hcardF] at hmul
    exact (Nat.le_div_iff_mul_le hk1).mpr hmul
  have heq : genKMatchingNum F k = genKVertexCoverNum F k := (inClassJ_def G k).mp hG _
  exact dvd_of_ceil_div_le_floor_div hk1 (by omega)

private def cycleGraphShiftIso {n : ℕ} [NeZero n] (i : Fin n) : cycleGraph n ≃g cycleGraph n where
  toEquiv := Equiv.addRight i
  map_rel_iff' {a b} := by
    simp only [Equiv.coe_addRight, cycleGraph_adj', add_sub_add_right_eq_sub]

/-- Part (ii) of Lemma 2.2: characterization of minimum generalized $k$-vertex
covers of `cycleGraph (p * k)`. -/
theorem isMinimumGenKVertexCover_cycleGraph_mul_iff {p k : ℕ} (hp : 1 ≤ p) (hk : 3 ≤ k)
    (X : Set (Fin (p * k))) :
    (IsGenKVertexCover (cycleGraph (p * k)) k X ∧ X.ncard = p) ↔
      ∃ i : Fin k, X = {v : Fin (p * k) | ∃ j : Fin p, v.1 = i.1 + j.1 * k} := by
  have hk1 : 1 ≤ k := by omega
  have hpk3 : 3 ≤ p * k := by nlinarith
  have hk_le_pk : k ≤ p * k := Nat.le_mul_of_pos_left k hp
  have : NeZero (p * k) := ⟨by omega⟩
  constructor
  · rintro ⟨hXcov, hXcard⟩
    rw [isGenKVertexCover_def] at hXcov
    let B : Fin p → Set (Fin (p * k)) := fun j ↦
      Set.range (fun t : Fin k ↦ (⟨(j.1 * k + t.1) % (p * k),
        Nat.mod_lt _ (by omega)⟩ : Fin (p * k)))
    have hBk : ∀ j : Fin p, ∃ S : (cycleGraph (p * k)).Subgraph,
        IsKTreeSubgraph (cycleGraph (p * k)) k S ∧ S.verts = B j := fun j ↦
      isKTreeSubgraph_cycleSegment hk1 hk_le_pk ⟨j.1 * k, by nlinarith [j.isLt]⟩
    have hdisjB : Pairwise fun j₁ j₂ : Fin p ↦ Disjoint (B j₁) (B j₂) := by
      intro j₁ j₂ hne
      rw [Set.disjoint_left]
      rintro v ⟨t₁, rfl⟩ ⟨t₂, ht₂⟩
      have h1 : j₁.1 * k + t₁.1 < p * k := by nlinarith [j₁.isLt, t₁.isLt]
      have h2 : j₂.1 * k + t₂.1 < p * k := by nlinarith [j₂.isLt, t₂.isLt]
      have hval := congrArg Fin.val ht₂
      dsimp only at hval
      rw [Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2] at hval
      apply hne; apply Fin.ext
      by_contra hne_val
      rcases lt_or_gt_of_ne hne_val with h | h <;> nlinarith [t₁.isLt, t₂.isLt]
    have hhit : ∀ j : Fin p, (X ∩ B j).Nonempty := fun j ↦ by
      obtain ⟨S, hSk, hSv⟩ := hBk j
      rw [← hSv]
      exact hXcov S hSk
    choose x hxX hxB using hhit
    have hinj_x : Function.Injective x := by
      intro j₁ j₂ heq
      by_contra hne
      exact (hdisjB hne).le_bot ⟨hxB j₁, heq ▸ hxB j₂⟩
    have hX_eq_range : X = Set.range x := by
      refine (Set.eq_of_subset_of_ncard_le ?_ ?_ (Set.toFinite X)).symm
      · rintro _ ⟨j, rfl⟩
        exact hxX j
      · rw [Set.ncard_range_of_injective hinj_x, Nat.card_fin, hXcard]
    let r : Fin p → ℕ := fun j ↦ (hxB j).choose.1
    have hr_lt : ∀ j : Fin p, r j < k := fun j ↦ (hxB j).choose.isLt
    have hx_val : ∀ j : Fin p, (x j).1 = j.1 * k + r j := fun j ↦ by
      have heq := congrArg Fin.val (hxB j).choose_spec
      dsimp only at heq
      have hlt : j.1 * k + r j < p * k := by nlinarith [j.isLt, hr_lt j]
      rw [Nat.mod_eq_of_lt hlt] at heq
      exact heq.symm
    have hstep_le : ∀ j : Fin p,
        r ⟨(j.1 + 1) % p, Nat.mod_lt _ hp⟩ ≤ r j := by
      intro j
      by_contra hgt
      push Not at hgt
      let j' : Fin p := ⟨(j.1 + 1) % p, Nat.mod_lt _ hp⟩
      let a : Fin (p * k) := ⟨((x j).1 + 1) % (p * k), Nat.mod_lt _ (by omega)⟩
      obtain ⟨S, hSk, hSverts⟩ := isKTreeSubgraph_cycleSegment hk1 hk_le_pk a
      obtain ⟨y, hyX, hyS⟩ := hXcov S hSk
      rw [hX_eq_range, Set.mem_range] at hyX
      obtain ⟨m, rfl⟩ := hyX
      rw [hSverts, Set.mem_range] at hyS
      obtain ⟨t, ht⟩ := hyS
      have hval := congrArg Fin.val ht
      dsimp only at hval
      have ha_mod : a.1 ≡ (x j).1 + 1 [MOD p * k] := Nat.mod_modEq _ _
      have hm_eq : (x m).1 = ((x j).1 + 1 + t.1) % (p * k) := by
        have h1 : (a.1 + t.1) % (p * k) = ((x j).1 + 1 + t.1) % (p * k) :=
          Nat.ModEq.add_right t.1 ha_mod
        rw [← h1, hval]
      have hx_lt : (x j).1 + 1 + t.1 = j.1 * k + r j + 1 + t.1 := by rw [hx_val j]
      rw [hx_lt] at hm_eq
      have hmx := hx_val m
      have hrj_lt : r j < k := hr_lt j
      have hrm_lt : r m < k := hr_lt m
      have ht_lt : t.1 < k := t.isLt
      by_cases hwrap : j.1 + 1 < p
      · have hj' : j'.1 = j.1 + 1 := Nat.mod_eq_of_lt hwrap
        have hr_j' : r j' = r ⟨j.1 + 1, hwrap⟩ := by congr 1; exact Fin.ext hj'
        have hlt_sum : j.1 * k + r j + 1 + t.1 < p * k := by
          have hmul : (j.1 + 2) * k ≤ p * k := Nat.mul_le_mul_right k (by omega)
          have hadd : (j.1 + 2) * k = j.1 * k + 2 * k := by ring
          omega
        rw [Nat.mod_eq_of_lt hlt_sum, hmx] at hm_eq
        have hm_range : m.1 = j.1 ∨ m.1 = j.1 + 1 := by
          by_contra hm_not
          rcases lt_or_gt_of_ne (by omega : m.1 ≠ j.1) with h1 | h1
          · have hmul : (m.1 + 1) * k ≤ j.1 * k := Nat.mul_le_mul_right k h1
            have hadd : (m.1 + 1) * k = m.1 * k + k := by ring
            omega
          · have hmul : (j.1 + 2) * k ≤ m.1 * k := Nat.mul_le_mul_right k (by omega)
            have hadd : (j.1 + 2) * k = j.1 * k + 2 * k := by ring
            omega
        rcases hm_range with hm_j | hm_succ
        · have : m = j := Fin.ext hm_j
          rw [this] at hm_eq
          omega
        · have hm_fin : m = j' := Fin.ext (hm_succ.trans hj'.symm)
          have hj'_eq : (j.1 + 1) * k = j.1 * k + k := by ring
          rw [hm_fin, hj', hj'_eq] at hm_eq
          have hgt' : r j < r j' := hgt
          omega
      · have hj_last : j.1 + 1 = p := by have := j.isLt; omega
        have hj' : j'.1 = 0 := by simp [j', hj_last]
        have hmul_pk : j.1 * k + k = p * k := by
          calc j.1 * k + k = (j.1 + 1) * k := (Nat.succ_mul j.1 k).symm
            _ = p * k := by rw [hj_last]
        by_cases hlt_pk : j.1 * k + r j + 1 + t.1 < p * k
        · rw [Nat.mod_eq_of_lt hlt_pk, hmx] at hm_eq
          have hm_ge : j.1 ≤ m.1 := by
            by_contra hlt_m
            have hmul : (m.1 + 1) * k ≤ j.1 * k := Nat.mul_le_mul_right k (by omega)
            have hadd : (m.1 + 1) * k = m.1 * k + k := by ring
            omega
          have hm_eq_j : m.1 = j.1 := by have := m.isLt; omega
          have hm_fin : m = j := Fin.ext hm_eq_j
          rw [hm_fin] at hm_eq
          omega
        · have hge_pk : p * k ≤ j.1 * k + r j + 1 + t.1 := by omega
          have hsub : j.1 * k + r j + 1 + t.1 = p * k + (r j + 1 + t.1 - k) := by omega
          have hrem_lt : r j + 1 + t.1 - k < k := by omega
          have hrem_lt_pk : r j + 1 + t.1 - k < p * k := lt_of_lt_of_le hrem_lt hk_le_pk
          have hmod_val : (j.1 * k + r j + 1 + t.1) % (p * k) = r j + 1 + t.1 - k := by
            rw [hsub, Nat.add_mod_left, Nat.mod_eq_of_lt hrem_lt_pk]
          rw [hmod_val, hmx] at hm_eq
          have hm0 : m.1 = 0 := by
            by_contra hm_pos
            have hmul : 1 * k ≤ m.1 * k := Nat.mul_le_mul_right k (Nat.pos_of_ne_zero hm_pos)
            omega
          have hm_fin : m = j' := Fin.ext (hm0.trans hj'.symm)
          rw [hm_fin, hj', zero_mul, zero_add] at hm_eq
          have hgt' : r j < r j' := hgt
          omega
    have hr_const : ∀ j : Fin p, r j = r ⟨0, hp⟩ := by
      have hcycle : ∀ d a : ℕ, r ⟨(a + d) % p, Nat.mod_lt _ hp⟩ ≤ r ⟨a % p, Nat.mod_lt _ hp⟩ := by
        intro d
        induction d with
        | zero => intro a; simp
        | succ d ih =>
          intro a
          have hs := hstep_le ⟨(a + d) % p, Nat.mod_lt _ hp⟩
          have hmod : ((a + d) % p + 1) % p = (a + (d + 1)) % p := by
            rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, add_assoc]
          have hfin : (⟨((a + d) % p + 1) % p, Nat.mod_lt _ hp⟩ : Fin p) =
              ⟨(a + (d + 1)) % p, Nat.mod_lt _ hp⟩ := Fin.ext hmod
          rw [hfin] at hs
          exact hs.trans (ih a)
      intro j
      apply le_antisymm
      · have h1 := hcycle j.1 0
        have hj : (⟨(0 + j.1) % p, Nat.mod_lt _ hp⟩ : Fin p) = j :=
          Fin.ext (by simp [Nat.mod_eq_of_lt j.isLt])
        have h0 : (⟨0 % p, Nat.mod_lt _ hp⟩ : Fin p) = ⟨0, hp⟩ := Fin.ext (by simp)
        rw [hj, h0] at h1
        exact h1
      · have h2 := hcycle (p - j.1) j.1
        have hsum : j.1 + (p - j.1) = p := by have := j.isLt; omega
        have hj : (⟨j.1 % p, Nat.mod_lt _ hp⟩ : Fin p) = j :=
          Fin.ext (Nat.mod_eq_of_lt j.isLt)
        have h0 : (⟨(j.1 + (p - j.1)) % p, Nat.mod_lt _ hp⟩ : Fin p) = ⟨0, hp⟩ :=
          Fin.ext (by dsimp; rw [hsum, Nat.mod_self])
        rw [hj, h0] at h2
        exact h2
    refine ⟨⟨r ⟨0, hp⟩, hr_lt ⟨0, hp⟩⟩, ?_⟩
    rw [hX_eq_range]
    ext v
    simp only [Set.mem_range, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨j, rfl⟩
      exact ⟨j, by rw [hx_val j, hr_const j]; ring⟩
    · rintro ⟨j, hv⟩
      refine ⟨j, Fin.ext ?_⟩
      rw [hx_val j, hr_const j, hv]
      ring
  · rintro ⟨i, rfl⟩
    let g : Fin p → Fin (p * k) := fun j ↦ ⟨i.1 + j.1 * k, by nlinarith [i.isLt, j.isLt]⟩
    have hinj : Function.Injective g := by
      intro j₁ j₂ heq
      have hv := congrArg Fin.val heq
      dsimp [g] at hv
      exact Fin.ext (Nat.eq_of_mul_eq_mul_right hk1 (by omega))
    have hrange : Set.range g = {v : Fin (p * k) | ∃ j : Fin p, v.1 = i.1 + j.1 * k} := by
      ext v
      simp [g, Fin.ext_iff, eq_comm]
    refine ⟨?_, ?_⟩
    · let shift : Fin (p * k) := ⟨i.1, lt_of_lt_of_le i.isLt hk_le_pk⟩
      let φ := cycleGraphShiftIso shift
      have hsymm_eq : ∀ y : Fin (p * k), (Equiv.addRight shift).symm y = y - shift :=
        fun y ↦ eq_sub_of_add_eq (Equiv.apply_symm_apply (Equiv.addRight shift) y)
      have hpre : φ.symm '' {v : Fin (p * k) | ∃ j : Fin p, v.1 = i.1 + j.1 * k} =
          {v : Fin (p * k) | k ∣ v.1} := by
        ext w
        simp only [Set.mem_image, Set.mem_ofPred_eq, φ, cycleGraphShiftIso, RelIso.coe_fn_symm_mk]
        constructor
        · rintro ⟨v, ⟨j, hv⟩, rfl⟩
          have hj_lt : j.1 * k < p * k := by nlinarith [j.isLt]
          have hsub : ((Equiv.addRight shift).symm v).1 = j.1 * k := by
            rw [hsymm_eq]
            have hle : shift ≤ v := by rw [Fin.le_def]; dsimp [shift]; omega
            rw [Fin.coe_sub_iff_le.mpr hle]
            dsimp [shift]; omega
          rw [hsub]
          exact dvd_mul_left k j.1
        · rintro ⟨j, hj⟩
          have hj_lt : j * k < p * k := by rw [mul_comm, ← hj]; exact w.isLt
          have hj_p : j < p := (Nat.mul_lt_mul_right hk1).mp hj_lt
          refine ⟨⟨i.1 + j * k, by nlinarith [i.isLt]⟩, ⟨⟨j, hj_p⟩, rfl⟩, ?_⟩
          apply Fin.ext
          rw [hsymm_eq, Fin.coe_sub_iff_le.mpr (by rw [Fin.le_def]; dsimp [shift]; omega)]
          dsimp [shift]; rw [hj, mul_comm]; omega
      have hcov0 := isGenKVertexCover_cycleGraph_multiples hk1 hpk3
      rw [isGenKVertexCover_def] at hcov0 ⊢
      intro S hS
      have hS' : IsKTreeSubgraph (cycleGraph (p * k)) k (S.map φ.symm.toHom) :=
        hS.map φ.symm.toHom φ.symm.injective
      obtain ⟨w, hw0, hwS'⟩ := hcov0 (S.map φ.symm.toHom) hS'
      rw [← hpre] at hw0
      obtain ⟨v, hvX, rfl⟩ := hw0
      rw [Subgraph.map_verts] at hwS'
      obtain ⟨u, huS, hu_eq⟩ := hwS'
      exact ⟨u, (φ.symm.injective hu_eq) ▸ hvX, huS⟩
    · rw [← hrange, Set.ncard_range_of_injective hinj, Nat.card_fin]

/-- Part (iii) of Lemma 2.2 in residue-class form under an arbitrary cycle
isomorphism `φ : c.toSubgraph.coe ≃g cycleGraph (p * k)`. -/
theorem cycle_iso_mod_eq_of_inClassJ {V : Type*} [Finite V] {G : SimpleGraph V} {k p : ℕ}
    (hk : 3 ≤ k) (hp : 1 ≤ p) (hG : InClassJ G k) {u₀ : V} {c : G.Walk u₀ u₀} (_hc : c.IsCycle)
    (_hlen : c.length = p * k) (φ : c.toSubgraph.coe ≃g cycleGraph (p * k)) {u v : V}
    (hu : u ∈ c.support) (hv : v ∈ c.support) (_huv : u ≠ v)
    (hu_ext : ∃ u' ∉ c.support, G.Adj u u') (hv_ext : ∃ v' ∉ c.support, G.Adj v v') :
    (φ ⟨u, (Walk.mem_verts_toSubgraph c).mpr hu⟩).1 % k =
      (φ ⟨v, (Walk.mem_verts_toSubgraph c).mpr hv⟩).1 % k := by
  have hk1 : 1 ≤ k := by omega
  have hpk3 : 3 ≤ p * k := by nlinarith
  have hk_le_pk : k ≤ p * k := Nat.le_mul_of_pos_left k hp
  have : NeZero (p * k) := ⟨by omega⟩
  obtain ⟨u', hu'_not, huu'⟩ := hu_ext
  obtain ⟨v', hv'_not, hvv'⟩ := hv_ext
  let S : Set V := c.toSubgraph.verts ∪ {u', v'}
  let G' := G.induce S
  let f : c.toSubgraph.coe →g G' :=
    { toFun := fun x ↦ ⟨x.1, Set.mem_union_left _ x.2⟩
      map_rel' := fun h ↦ c.toSubgraph.adj_sub h }
  have hf_inj : Function.Injective f :=
    fun _ _ h ↦ Subtype.ext (congrArg (Subtype.val : ↥S → V) h)
  have hcard_C : c.toSubgraph.verts.ncard = p * k := by
    rw [← Nat.card_coe_set_eq, Nat.card_congr φ.toEquiv, Nat.card_fin]
  have hcard_S : Nat.card ↥S < (p + 1) * k := by
    rw [Nat.card_coe_set_eq]
    have hpair : ({u', v'} : Set V).ncard ≤ 2 := by
      calc ({u', v'} : Set V).ncard ≤ ({v'} : Set V).ncard + 1 := Set.ncard_insert_le _ _
        _ = 2 := by simp
    have hunion : S.ncard ≤ c.toSubgraph.verts.ncard + ({u', v'} : Set V).ncard :=
      Set.ncard_union_le _ _
    nlinarith
  have hnu_le : genKMatchingNum G' k ≤ p := by
    have hmul := genKMatchingNum_mul_le_card G' hk1
    have hlt : genKMatchingNum G' k * k < (p + 1) * k := lt_of_le_of_lt hmul hcard_S
    exact Nat.lt_succ_iff.mp (Nat.lt_of_mul_lt_mul_right hlt)
  have hnu_ge : p ≤ genKMatchingNum G' k := by
    have hnu_C : genKMatchingNum c.toSubgraph.coe k = p := by
      rw [Iso.genKMatchingNum_eq φ hk1, genKMatchingNum_cycleGraph hk1 hpk3,
        Nat.mul_div_cancel p hk1]
    obtain ⟨M, hMfin, hM, hMcard⟩ := exists_isGenKMatching_ncard_eq c.toSubgraph.coe hk1
    rw [isGenKMatching_def] at hM
    let M' : Set G'.Subgraph := Subgraph.map f '' M
    have hM'fin : M'.Finite := hMfin.image _
    have hM' : IsGenKMatching G' k M' := by
      rw [isGenKMatching_def]
      refine ⟨?_, ?_⟩
      · rintro _ ⟨T, hT, rfl⟩
        exact (hM.1 T hT).map f hf_inj
      · rintro _ ⟨T₁, hT₁, rfl⟩ _ ⟨T₂, hT₂, rfl⟩ hne
        have hne' : T₁ ≠ T₂ := fun h ↦ hne (congrArg _ h)
        simpa [Subgraph.map_verts, Set.disjoint_image_iff hf_inj] using hM.2 hT₁ hT₂ hne'
    have hinjM : Set.InjOn (Subgraph.map f) M := by
      intro T₁ hT₁ T₂ hT₂ heq
      by_contra hne
      have hv_eq : f '' T₁.verts = f '' T₂.verts := by
        simpa [Subgraph.map_verts] using congrArg Subgraph.verts heq
      obtain ⟨w, hw1⟩ := (hM.1 T₁ hT₁).nonempty
      obtain ⟨w₂, hw2, hfw⟩ := hv_eq ▸ Set.mem_image_of_mem f hw1
      exact (hM.2 hT₁ hT₂ hne).le_bot ⟨hw1, hf_inj hfw ▸ hw2⟩
    calc p = M.ncard := (hnu_C ▸ hMcard).symm
      _ = M'.ncard := (hinjM.ncard_image).symm
      _ ≤ genKMatchingNum G' k := hM'.ncard_le_genKMatchingNum hk1 hM'fin
  have htau_eq : genKVertexCoverNum G' k = p := by
    rw [← (inClassJ_def G k).mp hG S]
    exact le_antisymm hnu_le hnu_ge
  obtain ⟨X', _, hX'cov, hX'card⟩ := exists_isGenKVertexCover_ncard_eq G' k
  rw [htau_eq] at hX'card
  rw [isGenKVertexCover_def] at hX'cov
  let X : Set c.toSubgraph.verts := f ⁻¹' X'
  have hXcov : IsGenKVertexCover c.toSubgraph.coe k X := by
    rw [isGenKVertexCover_def]
    intro T hT
    obtain ⟨y, hyX', hyT⟩ := hX'cov (T.map f) (hT.map f hf_inj)
    rw [Subgraph.map_verts] at hyT
    obtain ⟨w, hwT, rfl⟩ := hyT
    exact ⟨w, hyX', hwT⟩
  have hX_le : X.ncard ≤ p := by
    calc X.ncard = (f '' X).ncard := (Set.ncard_image_of_injective X hf_inj).symm
      _ ≤ X'.ncard := Set.ncard_le_ncard (Set.image_preimage_subset f X') (Set.toFinite _)
      _ = p := hX'card
  let Y : Set (Fin (p * k)) := φ '' X
  have hYcov : IsGenKVertexCover (cycleGraph (p * k)) k Y := by
    rw [isGenKVertexCover_def]
    intro T hT
    rw [isGenKVertexCover_def] at hXcov
    obtain ⟨w, hwX, hwT⟩ := hXcov (T.map φ.symm.toHom) (hT.map φ.symm.toHom φ.symm.injective)
    rw [Subgraph.map_verts] at hwT
    obtain ⟨z, hzT, hzw⟩ := hwT
    exact ⟨z, ⟨w, hwX, (φ.symm_apply_eq.mp hzw).symm⟩, hzT⟩
  have hY_ge : p ≤ Y.ncard := by
    have htau_C : genKVertexCoverNum (cycleGraph (p * k)) k = p := by
      rw [genKVertexCoverNum_cycleGraph hk1 hpk3 hk_le_pk]
      have : p * k + k - 1 = k * p + (k - 1) := by rw [mul_comm p k]; omega
      rw [this, Nat.mul_add_div hk1, Nat.div_eq_of_lt (by omega : k - 1 < k), add_zero]
    calc p = genKVertexCoverNum (cycleGraph (p * k)) k := htau_C.symm
      _ ≤ Y.ncard := genKVertexCoverNum_le_ncard (Set.toFinite _) hYcov
  have hYcard : Y.ncard = p := by
    have hXY : Y.ncard = X.ncard := Set.ncard_image_of_injective X φ.injective
    omega
  have himg_eq : f '' X = X' := by
    refine Set.eq_of_subset_of_ncard_le (Set.image_preimage_subset f X') ?_ (Set.toFinite _)
    rw [Set.ncard_image_of_injective X hf_inj, hX'card]
    have hXY : Y.ncard = X.ncard := Set.ncard_image_of_injective X φ.injective
    omega
  obtain ⟨i, hi⟩ := (isMinimumGenKVertexCover_cycleGraph_mul_iff hp hk Y).mp ⟨hYcov, hYcard⟩
  have h_mem_X : ∀ {w w' : V} (hw : w ∈ c.support) (hw' : w' ∉ c.support)
      (hww' : G.Adj w w') (hw'S : w' ∈ S),
      ⟨w, (Walk.mem_verts_toSubgraph c).mpr hw⟩ ∈ X := by
    intro w w' hw hw' hww' hw'S
    by_contra hw_notX
    let wS : ↥S := ⟨w, Set.mem_union_left _ ((Walk.mem_verts_toSubgraph c).mpr hw)⟩
    let w'S : ↥S := ⟨w', hw'S⟩
    have hwS_notX' : wS ∉ X' := hw_notX
    have hw'S_notX' : w'S ∉ X' := by
      intro hmem
      rw [← himg_eq] at hmem
      obtain ⟨x, _, hx⟩ := hmem
      have hxval : x.1 = w' := congrArg Subtype.val hx
      exact hw' ((Walk.mem_verts_toSubgraph c).mp (hxval ▸ x.2))
    let z : Fin (p * k) := φ ⟨w, (Walk.mem_verts_toSubgraph c).mpr hw⟩
    have hz_notY : z ∉ Y := fun hzY ↦ by
      obtain ⟨x, hxX, hxz⟩ := hzY
      exact hw_notX ((φ.injective hxz) ▸ hxX)
    let shift : Fin (p * k) := ⟨i.1, lt_of_lt_of_le i.isLt hk_le_pk⟩
    let ψ := cycleGraphShiftIso shift
    let z' : Fin (p * k) := ψ.symm z
    have hz'_not_dvd : ¬ k ∣ z'.1 := by
      rintro ⟨j, hj⟩
      have hj_lt : j * k < p * k := by rw [mul_comm, ← hj]; exact z'.isLt
      have hj_p : j < p := (Nat.mul_lt_mul_right hk1).mp hj_lt
      have hz_val : z = ψ z' := (ψ.apply_symm_apply z).symm
      have hz_in_Y : z ∈ Y := by
        rw [hi]
        refine ⟨⟨j, hj_p⟩, ?_⟩
        rw [hz_val]
        dsimp [ψ, cycleGraphShiftIso]
        have hlt : z'.1 + shift.1 < p * k := by
          rw [hj, mul_comm]; nlinarith [i.isLt]
        have hval : (z' + shift).1 = z'.1 + shift.1 := by
          change (z'.1 + shift.1) % (p * k) = z'.1 + shift.1
          exact Nat.mod_eq_of_lt hlt
        rw [hval, hj, mul_comm]
        dsimp [shift]; omega
      exact hz_notY hz_in_Y
    have hz'_mod : 1 ≤ z'.1 % k :=
      Nat.pos_of_ne_zero (fun h ↦ hz'_not_dvd (Nat.dvd_of_mod_eq_zero h))
    let q := z'.1 / k
    have hq_lt : q < p := by
      rw [Nat.div_lt_iff_lt_mul hk1]
      exact z'.isLt
    have hqp : (q + 1) * k ≤ p * k := Nat.mul_le_mul_right k hq_lt
    have hqk : q * k + k = (q + 1) * k := (Nat.succ_mul q k).symm
    let a₀ : Fin (p * k) := ⟨q * k + 1, by omega⟩
    have hk1_le_pk : k - 1 ≤ p * k := le_trans (Nat.sub_le k 1) hk_le_pk
    let segHom := pathEmbedCycleSegment (by omega : 1 ≤ k - 1) hk1_le_pk a₀
    let g : pathGraph (k - 1) →g G' :=
      (f.comp φ.symm.toHom).comp (ψ.toHom.comp segHom)
    have hg_inj : Function.Injective g :=
      hf_inj.comp (φ.symm.injective.comp (ψ.injective.comp
        (pathEmbedCycleSegment_injective (by omega : 1 ≤ k - 1) hk1_le_pk a₀)))
    have hg_notX' : ∀ t : Fin (k - 1), g t ∉ X' := by
      intro t ht
      have hmem : ψ (segHom t) ∈ Y := by
        have hsub : f (φ.symm (ψ (segHom t))) ∈ X' := ht
        exact ⟨φ.symm (ψ (segHom t)), hsub, φ.apply_symm_apply _⟩
      rw [hi] at hmem
      obtain ⟨j, hj⟩ := hmem
      have hseg_lt : q * k + 1 + t.1 < p * k := by
        have ht_lt : t.1 < k - 1 := t.isLt
        omega
      have hseg_val : (segHom t).1 = q * k + 1 + t.1 := by
        dsimp [segHom, pathEmbedCycleSegment, a₀]
        exact Nat.mod_eq_of_lt hseg_lt
      have hseg_eq : segHom t = ψ (segHom t) - shift := by
        dsimp [ψ, cycleGraphShiftIso]
        exact (add_sub_cancel_right (segHom t) shift).symm
      have hle_shift : shift ≤ ψ (segHom t) := by
        rw [Fin.le_def, hj]
        dsimp [shift]
        omega
      have hsub_val : (segHom t).1 = j.1 * k := by
        rw [hseg_eq, Fin.coe_sub_iff_le.mpr hle_shift, hj]
        dsimp [shift]
        omega
      have hmod_k : (q * k + 1 + t.1) % k = 0 := by
        rw [← hseg_val, hsub_val]
        exact Nat.mul_mod_left _ _
      have h2 : (q * k + (1 + t.1)) % k = 1 + t.1 := by
        have ht_lt : t.1 < k - 1 := t.isLt
        rw [add_comm (q * k) _, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]
      rw [add_assoc, h2] at hmod_k
      omega
    let t_w : Fin (k - 1) := ⟨z'.1 % k - 1, by have := Nat.mod_lt z'.1 hk1; omega⟩
    have hgt_w : g t_w = wS := by
      apply Subtype.ext
      have hseg : segHom t_w = z' := by
        apply Fin.ext
        dsimp [segHom, pathEmbedCycleSegment, a₀, t_w]
        have hdiv := Nat.div_add_mod z'.1 k
        have heq : q * k + 1 + (z'.1 % k - 1) = z'.1 := by
          dsimp [q]; rw [mul_comm]; omega
        rw [heq]
        exact Nat.mod_eq_of_lt z'.isLt
      have hcomp : φ.symm (ψ (segHom t_w)) = ⟨w, (Walk.mem_verts_toSubgraph c).mpr hw⟩ := by
        rw [hseg, show ψ z' = z from ψ.apply_symm_apply z]
        exact φ.symm_apply_apply _
      dsimp [g, f]
      rw [hcomp]
      rfl
    let K_set : Set ↥S := Set.range g ∪ {w'S}
    have hK_sub : K_set ⊆ X'ᶜ := by
      rintro y (⟨t, rfl⟩ | rfl)
      · exact hg_notX' t
      · exact hw'S_notX'
    have hw'_not_range : w'S ∉ Set.range g := by
      rintro ⟨t, ht⟩
      have hval : (g t).1 = w' := congrArg Subtype.val ht
      exact hw' ((Walk.mem_verts_toSubgraph c).mp (hval ▸ (φ.symm (ψ (segHom t))).2))
    have hK_card : K_set.ncard = k := by
      rw [Set.ncard_union_eq (Set.disjoint_singleton_right.mpr hw'_not_range),
        Set.ncard_range_of_injective hg_inj, Nat.card_fin, Set.ncard_singleton]
      omega
    have hK_conn : (G'.induce K_set).Connected := by
      have hrange_conn : (G'.induce (Set.range g)).Connected := by
        let g' : pathGraph (k - 1) →g G'.induce (Set.range g) :=
          { toFun := fun t ↦ ⟨g t, ⟨t, rfl⟩⟩
            map_rel' := fun h ↦ g.map_rel' h }
        have hpath_conn : (pathGraph (k - 1)).Connected :=
          connected_pathGraph.mpr (by omega)
        rw [connected_iff_exists_forall_reachable]
        obtain ⟨t₀⟩ := hpath_conn.nonempty
        refine ⟨g' t₀, ?_⟩
        rintro ⟨_, t, rfl⟩
        exact (hpath_conn.preconnected t₀ t).map g'
      have hsing_conn : (G'.induce ({w'S} : Set ↥S)).Connected := by
        rw [connected_iff_exists_forall_reachable]
        refine ⟨⟨w'S, rfl⟩, ?_⟩
        rintro ⟨y, rfl⟩
        exact Reachable.refl _
      exact connected_induce_union hrange_conn.preconnected hsing_conn.preconnected
        ⟨t_w, hgt_w⟩ (Set.mem_singleton w'S) hww'
    have hK_natCard : k ≤ Nat.card ↥K_set := by
      rw [Nat.card_coe_set_eq, hK_card]
    obtain ⟨T₀, hT₀⟩ := exists_isKTreeSubgraph_of_connected (G'.induce K_set) hK_conn hk1 hK_natCard
    let T := T₀.map (Embedding.induce K_set).toHom
    have hT : IsKTreeSubgraph G' k T := hT₀.map _ Subtype.coe_injective
    obtain ⟨y, hyX', hyT⟩ := hX'cov T hT
    rw [Subgraph.map_verts] at hyT
    obtain ⟨z₀, _, rfl⟩ := hyT
    exact hK_sub z₀.2 hyX'
  have hu_in_X := h_mem_X hu hu'_not huu' (Set.mem_union_right _ (Or.inl rfl))
  have hv_in_X := h_mem_X hv hv'_not hvv' (Set.mem_union_right _ (Or.inr rfl))
  have hu_in_Y : φ ⟨u, (Walk.mem_verts_toSubgraph c).mpr hu⟩ ∈ Y := ⟨_, hu_in_X, rfl⟩
  have hv_in_Y : φ ⟨v, (Walk.mem_verts_toSubgraph c).mpr hv⟩ ∈ Y := ⟨_, hv_in_X, rfl⟩
  rw [hi] at hu_in_Y hv_in_Y
  obtain ⟨ju, hju⟩ := hu_in_Y
  obtain ⟨jv, hjv⟩ := hv_in_Y
  rw [hju, hjv, Nat.add_mul_mod_self_right, Nat.add_mul_mod_self_right]

private noncomputable def cycleWalkAdd {n : ℕ} (hn : 2 ≤ n) (a : Fin n) :
    ∀ m : ℕ, {w : (cycleGraph n).Walk a (a + ⟨m % n, Nat.mod_lt _ (by omega)⟩) //
      w.length = m}
  | 0 => ⟨Walk.copy Walk.nil rfl (by
      have : NeZero n := ⟨by omega⟩
      apply Fin.ext
      change a.1 = (a.1 + 0 % n) % n
      simp [Nat.mod_eq_of_lt a.isLt]), (Walk.length_copy _ _ _).trans Walk.length_nil⟩
  | m + 1 =>
    let prev := cycleWalkAdd hn a m
    have hadj : (cycleGraph n).Adj
        (a + ⟨m % n, Nat.mod_lt _ (by omega)⟩)
        (a + ⟨(m + 1) % n, Nat.mod_lt _ (by omega)⟩) := by
      have : NeZero n := ⟨by omega⟩
      rw [cycleGraph_adj']
      right
      have hsub : (a + ⟨(m + 1) % n, Nat.mod_lt _ (by omega)⟩) -
          (a + ⟨m % n, Nat.mod_lt _ (by omega)⟩) = ⟨1, by omega⟩ := by
        rw [add_sub_add_left_eq_sub]
        have h1 : (⟨(m + 1) % n, Nat.mod_lt _ (by omega)⟩ : Fin n) =
            ⟨m % n, Nat.mod_lt _ (by omega)⟩ + ⟨1, by omega⟩ := by
          apply Fin.ext
          rw [Fin.val_add]
          dsimp
          simp [Nat.add_mod]
        rw [h1, add_sub_cancel_left]
      rw [hsub]
    ⟨prev.1.concat hadj, by simp [prev.2]⟩

private lemma fin_cycleDist_adj_le {n : ℕ} (hn : 2 ≤ n) (a x y : Fin n)
    (hxy : (cycleGraph n).Adj x y) :
    min (a - x).val (x - a).val ≤ min (a - y).val (y - a).val + 1 := by
  have : NeZero n := ⟨by omega⟩
  rw [cycleGraph_adj'] at hxy
  have hx : x.val < n := x.isLt
  have hy : y.val < n := y.isLt
  have ha : a.val < n := a.isLt
  let one : Fin n := ⟨1, Nat.lt_of_lt_of_le (by decide) hn⟩
  have hone : one.val = 1 := rfl
  have hstep_one : ∀ u v : Fin n, (v - u).val = 1 →
      min (a - u).val (u - a).val ≤ min (a - v).val (v - a).val + 1 ∧
      min (a - v).val (v - a).val ≤ min (a - u).val (u - a).val + 1 := by
    intro u v huv
    have hvu : v = u + one := by
      have h1 : v - u = one := Fin.ext huv
      rw [← h1, add_sub_cancel]
    rw [hvu]
    by_cases hau : a = u
    · have h0 : min (a - u).val (u - a).val = 0 := by
        rw [hau, sub_self, Fin.val_zero, min_self]
      have h1 : ((u + one) - a).val = 1 := by
        rw [hau, add_sub_cancel_left]
      omega
    · by_cases hua : u + one = a
      · have h0 : min (a - (u + one)).val ((u + one) - a).val = 0 := by
          rw [hua, sub_self, Fin.val_zero, min_self]
        have h1 : (a - u).val = 1 := by
          rw [← hua, add_sub_cancel_left]
        omega
      · have hau_pos : 1 ≤ (a - u).val := by
          by_contra h0
          exact hau (sub_eq_zero.mp (Fin.ext (by rw [Fin.val_zero]; omega)))
        have hsub : (a - (u + one)).val = (a - u).val - 1 := by
          have hle : one ≤ a - u := by rw [Fin.le_def]; exact hau_pos
          rw [sub_add_eq_sub_sub, Fin.coe_sub_iff_le.mpr hle, hone]
        have hadd : ((u + one) - a).val = (u - a).val + 1 := by
          have hne : (u - a).val ≠ n - 1 := by
            intro heq
            apply hua; apply Fin.ext
            have hfin : u - a = ⟨n - 1, by omega⟩ := Fin.ext heq
            have : u + one - a = 0 := by
              rw [add_sub_right_comm, hfin]
              apply Fin.ext
              rw [Fin.val_add, Fin.val_zero]
              dsimp [one]
              rw [Nat.sub_add_cancel (by omega), Nat.mod_self]
            exact congrArg Fin.val (sub_eq_zero.mp this)
          have hlt : (u - a).val + 1 < n := by have := (u - a).isLt; omega
          rw [add_sub_right_comm, Fin.val_add, hone]
          exact Nat.mod_eq_of_lt hlt
        omega
  rcases hxy with h | h
  · exact (hstep_one y x h).2
  · exact (hstep_one x y h).1

private lemma fin_cycleDist_le_walk_length {n : ℕ} (hn : 2 ≤ n) {a b : Fin n}
    (w : (cycleGraph n).Walk a b) : min (a - b).val (b - a).val ≤ w.length := by
  have : NeZero n := ⟨by omega⟩
  induction w with
  | nil => simp [sub_self]
  | @cons x y z hxy w ih =>
    have hs := fin_cycleDist_adj_le hn z x y hxy
    rw [min_comm (z - x).val (x - z).val, min_comm (z - y).val (y - z).val] at hs
    simp only [Walk.length_cons]
    exact le_trans hs (Nat.add_le_add_right ih 1)

private lemma dist_cycleGraph {n : ℕ} (hn : 2 ≤ n) (a b : Fin n) :
    (cycleGraph n).dist a b = min (a - b).val (b - a).val := by
  have : NeZero n := ⟨by omega⟩
  apply le_antisymm
  · apply le_min
    · rw [dist_comm]
      let w := cycleWalkAdd hn b (a - b).val
      have hlen : w.1.length = (a - b).val := w.2
      have hend : b + ⟨(a - b).val % n, Nat.mod_lt _ (by omega)⟩ = a := by
        have hlt : (a - b).val < n := (a - b).isLt
        have hfin : (⟨(a - b).val % n, Nat.mod_lt _ (by omega)⟩ : Fin n) = a - b :=
          Fin.ext (Nat.mod_eq_of_lt hlt)
        rw [hfin, add_sub_cancel]
      let w' : (cycleGraph n).Walk b a := w.1.copy rfl hend
      have hdist := SimpleGraph.dist_le w'
      simpa [w', hlen] using hdist
    · let w := cycleWalkAdd hn a (b - a).val
      have hlen : w.1.length = (b - a).val := w.2
      have hend : a + ⟨(b - a).val % n, Nat.mod_lt _ (by omega)⟩ = b := by
        have hlt : (b - a).val < n := (b - a).isLt
        have hfin : (⟨(b - a).val % n, Nat.mod_lt _ (by omega)⟩ : Fin n) = b - a :=
          Fin.ext (Nat.mod_eq_of_lt hlt)
        rw [hfin, add_sub_cancel]
      let w' : (cycleGraph n).Walk a b := w.1.copy rfl hend
      have hdist := SimpleGraph.dist_le w'
      simpa [w', hlen] using hdist
  · have hconn : (cycleGraph n).Connected := by
      obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
      exact connected_cycleGraph_add_one
    obtain ⟨p, hp⟩ := hconn.exists_walk_length_eq_dist a b
    rw [← hp]
    exact fin_cycleDist_le_walk_length hn p

/-- Part (iii) of Lemma 2.2: any two vertices on a cycle of length at least `k`
in a graph in $\mathcal{J}_k$ that each have a neighbor outside the cycle lie at distance
divisible by `k` along the cycle. -/
theorem cycle_dist_dvd_of_inClassJ {V : Type*} [Finite V] {G : SimpleGraph V} {k : ℕ}
    (hk : 3 ≤ k) (hG : InClassJ G k) {u₀ : V} {c : G.Walk u₀ u₀} (hc : c.IsCycle)
    (hlen : k ≤ c.length) {u v : V} (hu : u ∈ c.support) (hv : v ∈ c.support) (huv : u ≠ v)
    (hu_ext : ∃ u' ∉ c.support, G.Adj u u') (hv_ext : ∃ v' ∉ c.support, G.Adj v v') :
    k ∣ c.toSubgraph.coe.dist ⟨u, (Walk.mem_verts_toSubgraph c).mpr hu⟩
      ⟨v, (Walk.mem_verts_toSubgraph c).mpr hv⟩ := by
  have hdvd : k ∣ c.length := cycle_length_dvd_of_inClassJ hk hG hc hlen
  obtain ⟨p, hp_eq⟩ := hdvd
  rw [mul_comm] at hp_eq
  have hp : 1 ≤ p := by
    by_contra hp0
    have : p = 0 := by omega
    rw [this, zero_mul] at hp_eq
    have := hc.three_le_length
    omega
  have : NeZero (p * k) := ⟨by nlinarith⟩
  obtain ⟨φ₀⟩ := isCycle_nonempty_iso_cycleGraph hc
  let φ : c.toSubgraph.coe ≃g cycleGraph (p * k) := hp_eq ▸ φ₀
  have hmod := cycle_iso_mod_eq_of_inClassJ hk hp hG hc hp_eq φ hu hv huv hu_ext hv_ext
  have hdist : c.toSubgraph.coe.dist ⟨u, (Walk.mem_verts_toSubgraph c).mpr hu⟩
      ⟨v, (Walk.mem_verts_toSubgraph c).mpr hv⟩ =
      (cycleGraph (p * k)).dist (φ ⟨u, (Walk.mem_verts_toSubgraph c).mpr hu⟩)
        (φ ⟨v, (Walk.mem_verts_toSubgraph c).mpr hv⟩) :=
    (Iso.dist_eq φ _ _).symm
  rw [hdist, dist_cycleGraph (by nlinarith)]
  set a := φ ⟨u, (Walk.mem_verts_toSubgraph c).mpr hu⟩
  set b := φ ⟨v, (Walk.mem_verts_toSubgraph c).mpr hv⟩
  have hdvd_sub : ∀ x y : Fin (p * k), x.1 % k = y.1 % k → k ∣ (x - y).val := by
    intro x y hxy
    by_cases hle : y ≤ x
    · rw [Fin.coe_sub_iff_le.mpr hle]
      have h1 : (x.1 - y.1) % k = 0 := by
        rw [Nat.sub_mod_eq_zero_of_mod_eq hxy]
      exact Nat.dvd_of_mod_eq_zero h1
    · have hlt : x < y := lt_of_not_ge hle
      rw [Fin.coe_sub_iff_lt.mpr hlt]
      have h1 : (y.1 - x.1) % k = 0 := by
        rw [Nat.sub_mod_eq_zero_of_mod_eq hxy.symm]
      have h2 : k ∣ y.1 - x.1 := Nat.dvd_of_mod_eq_zero h1
      have h3 : k ∣ p * k := dvd_mul_left k p
      have hle_pk : y.1 - x.1 ≤ p * k := by have := y.isLt; omega
      rw [show p * k + x.1 - y.1 = p * k - (y.1 - x.1) by have := y.isLt; have := hlt; omega]
      exact Nat.dvd_sub h3 h2
  rcases le_total (a - b).val (b - a).val with h | h
  · rw [min_eq_left h]
    exact hdvd_sub a b hmod
  · rw [min_eq_right h]
    exact hdvd_sub b a hmod.symm

/-! ### Theorem 2.3 (Whitney) and ear-step helpers -/

/-- Whitney's ear decomposition theorem (Theorem 2.3): a finite graph on at least three vertices is
`2`-vertex-connected if and only if it admits an open ear decomposition of `⊤`. -/
theorem whitney_earDecomposition_iff {V : Type*} [Finite V] (G : SimpleGraph V)
    (_hcard : 3 ≤ Nat.card V) :
    G.IsVertexConnected 2 ↔ ∃ d : G.EarDecomposition (⊤ : G.Subgraph), d.IsOpen :=
  isVertexConnected_two_iff_exists_isOpen_earDecomposition

/-- Whitney's theorem with prescribed initial cycle (Theorem 2.3): every cycle in a finite
`2`-vertex-connected graph is the initial cycle of some open ear decomposition of `⊤`. -/
theorem whitney_earDecomposition_initial_cycle {V : Type*} [Finite V] {G : SimpleGraph V}
    (hG : G.IsVertexConnected 2) {u : V} (c : G.Walk u u) (hc : c.IsCycle) :
    ∃ d : G.EarDecomposition (⊤ : G.Subgraph), d.IsOpen ∧ d.initial = c.toSubgraph :=
  hG.exists_isOpen_earDecomposition_initial_eq c hc

/-- If a subgraph `H` has `H.coe.IsVertexConnected 2`, then `G.induce H.verts` is
`2`-vertex-connected and every vertex of `H` has degree at least `2` in `G.induce H.verts`. -/
theorem isVertexConnected_two_induce_verts {V : Type*} [Finite V] {G : SimpleGraph V}
    {H : G.Subgraph} (hH : H.coe.IsVertexConnected 2) :
    (G.induce H.verts).IsVertexConnected 2 ∧
      ∀ (w : H.verts) [Fintype ((G.induce H.verts).neighborSet w)],
        2 ≤ (G.induce H.verts).degree w := by
  have hle : H.coe ≤ G.induce H.verts := fun _ _ h ↦ H.adj_sub h
  have hconn2 : (G.induce H.verts).IsVertexConnected 2 := hH.mono hle
  refine ⟨hconn2, fun w _ ↦ ?_⟩
  rw [← SimpleGraph.ncard_neighborSet]
  by_contra hlt
  push Not at hlt
  let s : Set H.verts := (G.induce H.verts).neighborSet w
  have hs_le : s.ncard ≤ 1 := Nat.lt_succ_iff.mp hlt
  have hs_encard : s.encard < 2 := by
    rw [← (Set.toFinite s).cast_ncard_eq]
    exact_mod_cast (by omega : s.ncard < 2)
  have hcard3 : 3 ≤ Nat.card H.verts := hconn2.add_one_le_natCard
  have hnot_sub : ¬ (Set.univ : Set H.verts) ⊆ insert w s := by
    intro hsub
    have hle_card : (Set.univ : Set H.verts).ncard ≤ (insert w s).ncard :=
      Set.ncard_le_ncard hsub (Set.toFinite _)
    have hins : (insert w s).ncard ≤ s.ncard + 1 := Set.ncard_insert_le _ _
    rw [Set.ncard_univ] at hle_card
    omega
  rw [Set.not_subset] at hnot_sub
  obtain ⟨u, _, hu_not⟩ := hnot_sub
  have huw : u ≠ w := fun h ↦ hu_not (h ▸ Set.mem_insert w s)
  have hu_not_s : u ∉ s := fun h ↦ hu_not (Set.mem_insert_of_mem w h)
  have hw_not_s : w ∉ s := fun h ↦ (G.induce H.verts).loopless.irrefl w h
  have hpre : ((G.induce H.verts).induce sᶜ).Preconnected :=
    (isVertexConnected_iff.mp hconn2).2 hs_encard
  obtain ⟨p⟩ := hpre ⟨w, hw_not_s⟩ ⟨u, hu_not_s⟩
  cases p with
  | nil => exact huw rfl
  | @cons _ y _ hwy _ =>
    have hy_adj : (G.induce H.verts).Adj w y.1 := hwy
    exact y.2 hy_adj

/-- Given an open ear decomposition of `⊤` whose initial cycle has at most `k` vertices and
`k < Nat.card V`, there is a first step crossing from `≤ k` to `> k` vertices. -/
theorem EarDecomposition.IsOpen.exists_first_gt_ncard {V : Type*} {G : SimpleGraph V}
    {d : G.EarDecomposition (⊤ : G.Subgraph)} (_hd : d.IsOpen) {k : ℕ}
    (hinit : d.initial.verts.ncard ≤ k) (hkV : k < Nat.card V) :
    ∃ j : Fin d.length,
      (d.subgraphAfter j.castSucc).verts.ncard ≤ k ∧ k < (d.subgraphAfter j.succ).verts.ncard := by
  let P : ℕ → Prop := fun i ↦ ∃ hi : i ≤ d.length,
    k < (d.subgraphAfter ⟨i, Nat.lt_succ_of_le hi⟩).verts.ncard
  have hlast : ∃ i, P i := by
    refine ⟨d.length, le_rfl, ?_⟩
    have hfin : (⟨d.length, Nat.lt_succ_self d.length⟩ : Fin (d.length + 1)) =
        Fin.last d.length := rfl
    rw [hfin, d.subgraphAfter_last, Subgraph.verts_top, Set.ncard_univ]
    exact hkV
  classical
  let m := Nat.find hlast
  have hspec_m : P m := Nat.find_spec hlast
  obtain ⟨hm_le, hm_gt⟩ := hspec_m
  have hm_pos : 0 < m := by
    by_contra hm0
    have hm_zero : m = 0 := by omega
    have h0 : (⟨m, Nat.lt_succ_of_le hm_le⟩ : Fin (d.length + 1)) = 0 := Fin.ext hm_zero
    rw [h0, d.subgraphAfter_zero] at hm_gt
    omega
  let j : Fin d.length := ⟨m - 1, by omega⟩
  have hj_lt : m - 1 < m := by omega
  have hj_not : ¬ k < (d.subgraphAfter j.castSucc).verts.ncard := by
    intro hgt
    have hspec : P (m - 1) := ⟨by omega, hgt⟩
    exact Nat.find_min hlast hj_lt hspec
  refine ⟨j, le_of_not_gt hj_not, ?_⟩
  have hj_succ : j.succ = ⟨m, Nat.lt_succ_of_le hm_le⟩ := Fin.ext (by dsimp [j]; omega)
  rwa [hj_succ]

/-- If adjoining the `j`-th open ear increases the vertex count from `≤ k` to `≥ 2 * k`, then
the `j`-th ear walk has length at least `k + 1`. -/
theorem EarDecomposition.IsOpen.ear_length_ge_of_step {V : Type*} [Finite V] {G : SimpleGraph V}
    {d : G.EarDecomposition (⊤ : G.Subgraph)} (hd : d.IsOpen) {k : ℕ} (j : Fin d.length)
    (hprev : (d.subgraphAfter j.castSucc).verts.ncard ≤ k)
    (hnext : 2 * k ≤ (d.subgraphAfter j.succ).verts.ncard) :
    k + 1 ≤ (d.walkAt j).2.2.length := by
  have hkind := hd.earAt_kind_eq_open j
  rw [d.subgraphAfter_succ j, Ear.verts_adjoin, Ear.toSubgraph_eq_toWalk,
    Walk.verts_toSubgraph, ← d.walkAt_def j] at hnext
  have hu : (d.walkAt j).1 ∈ (d.subgraphAfter j.castSucc).verts := by
    rw [d.walkAt_def j]; exact (d.earAt j).fst_mem_verts
  have hv : (d.walkAt j).2.1 ∈ (d.subgraphAfter j.castSucc).verts := by
    rw [d.walkAt_def j]; exact (d.earAt j).snd_mem_verts
  have huv : (d.walkAt j).1 ≠ (d.walkAt j).2.1 := by
    rw [d.walkAt_def j]; exact (d.earAt j).fst_ne_snd_of_kind_eq_open hkind
  set p := (d.walkAt j).2.2
  have hsub : {w | w ∈ p.support} \ (d.subgraphAfter j.castSucc).verts ⊆
      {w | w ∈ p.support} \ {(d.walkAt j).1, (d.walkAt j).2.1} := by
    intro w ⟨hw_supp, hw_not⟩
    refine ⟨hw_supp, ?_⟩
    rintro (rfl | rfl)
    · exact hw_not hu
    · exact hw_not hv
  have hcard_supp : ({w | w ∈ p.support} : Set V).ncard ≤ p.length + 1 := by
    classical
    have himg : (p.support.toFinset : Set V) = {w | w ∈ p.support} := by ext; simp
    rw [← himg, Set.ncard_coe_finset]
    exact (List.toFinset_card_le p.support).trans (by rw [Walk.length_support])
  have hpair_sub : {(d.walkAt j).1, (d.walkAt j).2.1} ⊆ {w | w ∈ p.support} := by
    intro w hw
    rcases hw with rfl | rfl
    · exact p.start_mem_support
    · exact p.end_mem_support
  have hcard_pair : ({(d.walkAt j).1, (d.walkAt j).2.1} : Set V).ncard = 2 :=
    Set.ncard_pair huv
  have hcard_diff : ({w | w ∈ p.support} \ {(d.walkAt j).1, (d.walkAt j).2.1}).ncard ≤
      p.length - 1 := by
    have h := Set.ncard_sdiff hpair_sub (Set.toFinite _)
    rw [hcard_pair] at h
    omega
  have hcard_new : ({w | w ∈ p.support} \ (d.subgraphAfter j.castSucc).verts).ncard ≤
      p.length - 1 :=
    (Set.ncard_le_ncard hsub (Set.toFinite _)).trans hcard_diff
  have hunion_eq : (d.subgraphAfter j.castSucc).verts ∪ {w | w ∈ p.support} =
      (d.subgraphAfter j.castSucc).verts ∪
        ({w | w ∈ p.support} \ (d.subgraphAfter j.castSucc).verts) := by
    ext w
    by_cases hw : w ∈ (d.subgraphAfter j.castSucc).verts <;> simp [hw]
  have hle_sum : ((d.subgraphAfter j.castSucc).verts ∪ {w | w ∈ p.support}).ncard ≤
      (d.subgraphAfter j.castSucc).verts.ncard +
        ({w | w ∈ p.support} \ (d.subgraphAfter j.castSucc).verts).ncard := by
    rw [hunion_eq]
    exact Set.ncard_union_le _ _
  have hpos_len : 1 ≤ p.length := Walk.not_nil_iff_lt_length.mp (Walk.not_nil_of_ne huv)
  omega

end

end Papers.arxiv_2611_11207
