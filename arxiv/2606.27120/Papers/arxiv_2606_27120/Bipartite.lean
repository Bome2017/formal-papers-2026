module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marko Jakovac, Sandi Klavžar, Mirjana
   Mikalački, Andrej Taranenko, "Maker-Breaker Sabotage Game", arXiv:2606.27120,
   https://arxiv.org/abs/2606.27120. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Order.Floor.Div
public import Mathlib.Combinatorics.SimpleGraph.Bipartite
public import Papers.arxiv_2606_27120.TriangleFree

/-!
# Complete Bipartite Graphs

This module formalizes Subsection 5.1 of Jakovac, Klavžar,
Mikalački, and Taranenko, *Maker-Breaker Sabotage Game* (`arXiv:2606.27120`), establishing upper
bounds and exact values for the sabotage number $\mathrm{sab}(K_{m,n})$ of complete bipartite
graphs under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2606_27120.sabotageNumber_completeBipartiteGraph_le_one`: for $m \ge n \ge 2$,
  $\mathrm{sab}(K_{m,n}) \le m + n - \lceil (m - 1) / n \rceil - 1$ by reserving one vertex of the
  smaller part and sequentially isolating $\lceil (m - 1) / n \rceil$ vertices of the larger part.
* `Papers.arxiv_2606_27120.sabotageNumber_completeBipartiteGraph_two`: exact value
  $\mathrm{sab}(K_{m,2}) = 2$ for $m = 2$ and $\mathrm{sab}(K_{m,2}) = 3$ for $m \ge 3$.
* `Papers.arxiv_2606_27120.sabotageNumber_completeBipartiteGraph_le_two`: for $m \ge n \ge 3$,
  $\mathrm{sab}(K_{m,n}) \le m + n - \lfloor (2m + 1) / (n + 2) \rfloor$ by sequentially isolating
  vertices of the larger part.
* `Papers.arxiv_2606_27120.sabotageNumber_completeBipartiteGraph_le`: combined upper bound
  $\mathrm{sab}(K_{m,n}) \le m + n - \max\{\lceil (m - 1) / n \rceil + 1,\,
  \lfloor (2m + 1) / (n + 2) \rfloor\}$ for $m \ge n \ge 2$.

## Source correspondence

* `\label{thm:complete_bipartite}`: `sabotageNumber_completeBipartiteGraph_le_one`.
* `\label{thm:complete_bipartite_new}`: `sabotageNumber_completeBipartiteGraph_two`,
  `sabotageNumber_completeBipartiteGraph_le_two`.
* `\label{cor:complete_bipartite_both}`: `sabotageNumber_completeBipartiteGraph_le`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2606_27120

open SimpleGraph CeilDiv

/-! ### Complete Bipartite Graph Structure and Arithmetic Helpers -/

section Helpers

private lemma completeBipartiteGraph_adj_iff {m n : ℕ} (x y : Fin m ⊕ Fin n) :
    (completeBipartiteGraph (Fin m) (Fin n)).Adj x y ↔
      (∃ u v, x = Sum.inl u ∧ y = Sum.inr v) ∨ (∃ v u, x = Sum.inr v ∧ y = Sum.inl u) := by
  cases x <;> cases y <;> simp [completeBipartiteGraph]

private lemma not_completeBipartiteGraph_adj_inl_inl {m n : ℕ} (u₁ u₂ : Fin m) :
    ¬(completeBipartiteGraph (Fin m) (Fin n)).Adj (Sum.inl u₁) (Sum.inl u₂) := by
  simp [completeBipartiteGraph]

private lemma not_completeBipartiteGraph_adj_inr_inr {m n : ℕ} (v₁ v₂ : Fin n) :
    ¬(completeBipartiteGraph (Fin m) (Fin n)).Adj (Sum.inr v₁) (Sum.inr v₂) := by
  simp [completeBipartiteGraph]

private lemma completeBipartiteGraph_edgeSet_nonempty {m n : ℕ} (hm : 0 < m) (hn : 0 < n) :
    (completeBipartiteGraph (Fin m) (Fin n)).edgeSet.Nonempty := by
  refine ⟨s(Sum.inl ⟨0, hm⟩, Sum.inr ⟨0, hn⟩), ?_⟩
  simp [completeBipartiteGraph]

private lemma connected_completeBipartiteGraph_fin {m n : ℕ} (hm : 0 < m) (hn : 0 < n) :
    (completeBipartiteGraph (Fin m) (Fin n)).Connected := by
  let u₀ : Fin m := ⟨0, hm⟩
  let v₀ : Fin n := ⟨0, hn⟩
  have hadj0 : (completeBipartiteGraph (Fin m) (Fin n)).Adj (Sum.inl u₀) (Sum.inr v₀) := by
    simp [completeBipartiteGraph]
  have hreach : ∀ x : Fin m ⊕ Fin n,
      (completeBipartiteGraph (Fin m) (Fin n)).Reachable (Sum.inl u₀) x := by
    rintro (u | v)
    · exact hadj0.reachable.trans
        (by simp [completeBipartiteGraph] :
          (completeBipartiteGraph (Fin m) (Fin n)).Adj (Sum.inr v₀) (Sum.inl u)).reachable
    · exact (by simp [completeBipartiteGraph] :
        (completeBipartiteGraph (Fin m) (Fin n)).Adj (Sum.inl u₀) (Sum.inr v)).reachable
  exact { preconnected := fun x y ↦ (hreach x).symm.trans (hreach y), nonempty := ⟨Sum.inl u₀⟩ }

private lemma cliqueFree_three_completeBipartiteGraph (m n : ℕ) :
    (completeBipartiteGraph (Fin m) (Fin n)).CliqueFree 3 := by
  intro s hs
  rw [is3Clique_iff] at hs
  obtain ⟨x, y, z, hxy, hxz, hyz, _⟩ := hs
  rcases x with u₁ | v₁ <;> rcases y with u₂ | v₂ <;> rcases z with u₃ | v₃
  · exact not_completeBipartiteGraph_adj_inl_inl u₁ u₂ hxy
  · exact not_completeBipartiteGraph_adj_inl_inl u₁ u₂ hxy
  · exact not_completeBipartiteGraph_adj_inl_inl u₁ u₃ hxz
  · exact not_completeBipartiteGraph_adj_inr_inr v₂ v₃ hyz
  · exact not_completeBipartiteGraph_adj_inl_inl u₂ u₃ hyz
  · exact not_completeBipartiteGraph_adj_inr_inr v₁ v₃ hxz
  · exact not_completeBipartiteGraph_adj_inr_inr v₁ v₂ hxy
  · exact not_completeBipartiteGraph_adj_inr_inr v₁ v₂ hxy

private lemma completeBipartiteGraph_isContained_left {m₁ m₂ n : ℕ} (h : m₁ ≤ m₂) :
    completeBipartiteGraph (Fin m₁) (Fin n) ⊑ completeBipartiteGraph (Fin m₂) (Fin n) := by
  refine ⟨⟨⟨Sum.map (Fin.castLE h) id, ?_⟩, ?_⟩⟩
  · rintro (u₁ | v₁) (u₂ | v₂) hadj <;> simp [completeBipartiteGraph] at hadj ⊢
  · rintro (u₁ | v₁) (u₂ | v₂) hmap
    · injection hmap with hu; exact congrArg Sum.inl (Fin.castLE_injective h hu)
    · cases hmap
    · cases hmap
    · injection hmap with hv; exact congrArg Sum.inr hv

private lemma ceilDiv_mono_left {a b n : ℕ} (hab : a ≤ b) :
    ceilDiv a n ≤ ceilDiv b n := by
  rcases eq_or_lt_of_le (Nat.zero_le n) with rfl | hn
  · simp
  · simp only [Nat.ceilDiv_eq_add_pred_div]
    exact Nat.div_le_div_right (by omega)

private lemma ceilDiv_eq_ceilDiv_sub_add_one {k n : ℕ} (hk : 1 ≤ k) (hn : 1 ≤ n) :
    ceilDiv k n = ceilDiv (k - n) n + 1 := by
  by_cases hkn : n ≤ k
  · obtain ⟨d, rfl⟩ : ∃ d, k = d + n := ⟨k - n, by omega⟩
    simp only [Nat.ceilDiv_eq_add_pred_div, Nat.add_sub_cancel]
    have h1 : d + n + n - 1 = (d + n - 1) + n := by omega
    rw [h1, Nat.add_div_right _ (by omega)]
  · have hsub : k - n = 0 := by omega
    rw [hsub]
    simp only [Nat.ceilDiv_eq_add_pred_div, zero_add]
    have h0 : (n - 1) / n = 0 := Nat.div_eq_of_lt (by omega)
    have hlt : (k + n - 1) / n < 2 := (Nat.div_lt_iff_lt_mul (by omega)).mpr (by omega)
    have hge : 1 ≤ (k + n - 1) / n := by
      have h1 : 1 * n ≤ k + n - 1 := by omega
      exact (Nat.le_div_iff_mul_le (by omega)).mpr h1
    omega

private lemma ceilDiv_le_self {k n : ℕ} (hn : 1 ≤ n) : ceilDiv k n ≤ k := by
  simp only [Nat.ceilDiv_eq_add_pred_div]
  rcases eq_or_lt_of_le (Nat.zero_le k) with rfl | hk
  · have h0 : (0 + n - 1) / n = 0 := Nat.div_eq_of_lt (by omega)
    omega
  · have hlt : (k + n - 1) / n < k + 1 := by
      rw [Nat.div_lt_iff_lt_mul (by omega)]
      have h1 : k ≤ k * n := Nat.le_mul_of_pos_right k (by omega)
      have h2 : (k + 1) * n = k * n + n := by rw [Nat.add_mul, Nat.one_mul]
      omega
    omega

private lemma bound_step_of_one_add_two_mul_le {m n r r' P_eff : ℕ} (hn : 3 ≤ n)
    (hm : 1 + r' + P_eff ≤ m) (hr' : r' ≤ r + 1) (hD : 1 + 2 * r ≤ n * P_eff) :
    1 + r' + n ≤ m + n - (2 * m + 1) / (n + 2) := by
  have hP : P_eff ≤ m - r' - 1 := by omega
  have h1 : 1 + 2 * r ≤ n * (m - r' - 1) := hD.trans (Nat.mul_le_mul_left n hP)
  have hmul : n * (m - r' - 1) + n * r' + n = n * m := by
    have hmr : r' + 1 ≤ m := by omega
    calc n * (m - r' - 1) + n * r' + n
      _ = n * ((m - r' - 1) + r' + 1) := by
          rw [Nat.mul_add, Nat.mul_add, Nat.mul_one]
      _ = n * m := by congr 1; omega
  have h3 : (n + 2) * r' + 2 ≤ n * m := by
    rw [Nat.add_mul]
    omega
  set k := (2 * m + 1) / (n + 2)
  have hk : k * (n + 2) ≤ 2 * m + 1 := Nat.div_mul_le_self (2 * m + 1) (n + 2)
  have h4 : (n + 2) * (r' + k) < (n + 2) * m := by
    calc (n + 2) * (r' + k)
      _ = (n + 2) * r' + k * (n + 2) := by
          rw [Nat.mul_add, Nat.mul_comm (n + 2) k]
      _ ≤ (n * m - 2) + (2 * m + 1) := by omega
      _ < (n + 2) * m := by
          rw [Nat.add_mul, Nat.mul_comm 2 m]
          omega
  have h5 : r' + k < m := Nat.lt_of_mul_lt_mul_left h4
  omega

end Helpers

/-! ### First Upper Bound -/

section BoundOne

private def ProtectedSet₁ {m n : ℕ} (v_n : Fin n) (P : Finset (Fin m))
    (vis : Finset (Fin m ⊕ Fin n)) (rem : Finset (Sym2 (Fin m ⊕ Fin n))) : Prop :=
  ∀ p ∈ P, Sum.inl p ∉ vis ∧ ∀ w : Fin n, w ≠ v_n → s(Sum.inl p, Sum.inr w) ∉ rem

private noncomputable def availSet₁ {m n : ℕ} (P : Finset (Fin m))
    (vis : Finset (Fin m ⊕ Fin n)) : Finset (Fin m) := by
  classical
  exact Finset.univ.filter fun u : Fin m ↦ u ∉ P ∧ Sum.inl u ∉ vis

private noncomputable def remBCount₁ {m n : ℕ} (v_n : Fin n) (u : Fin m)
    (rem : Finset (Sym2 (Fin m ⊕ Fin n))) : ℕ := by
  classical
  exact (Finset.univ.filter fun w : Fin n ↦ w ≠ v_n ∧ s(Sum.inl u, Sum.inr w) ∈ rem).card

private noncomputable def pot₁ {m n : ℕ} (v_n : Fin n) (P : Finset (Fin m))
    (cur : Option (Fin m)) (vis : Finset (Fin m ⊕ Fin n))
    (rem : Finset (Sym2 (Fin m ⊕ Fin n))) : ℕ :=
  match cur with
  | none => P.card + ceilDiv (availSet₁ P vis).card n
  | some u =>
      P.card + ceilDiv (((availSet₁ P vis).erase u).card + n - remBCount₁ v_n u rem) n

private def ValidState₁ {m n : ℕ} (v_n : Fin n) (P : Finset (Fin m)) (cur : Option (Fin m))
    (vis : Finset (Fin m ⊕ Fin n)) (rem : Finset (Sym2 (Fin m ⊕ Fin n))) : Prop :=
  (∀ e ∈ rem, e ∈ (completeBipartiteGraph (Fin m) (Fin n)).edgeSet) ∧
  Sum.inr v_n ∉ vis ∧
  ProtectedSet₁ v_n P vis rem ∧
  ∀ u : Fin m, cur = some u → u ∉ P ∧ Sum.inl u ∉ vis

private lemma remBCount₁_le_sub_one {m n : ℕ} (v_n : Fin n) (u : Fin m)
    (rem : Finset (Sym2 (Fin m ⊕ Fin n))) :
    remBCount₁ v_n u rem ≤ n - 1 := by
  classical
  have hsub : (Finset.univ.filter fun w : Fin n ↦ w ≠ v_n ∧ s(Sum.inl u, Sum.inr w) ∈ rem) ⊆
      Finset.univ.erase v_n := fun w hw ↦
    Finset.mem_erase.mpr ⟨(Finset.mem_filter.mp hw).2.1, Finset.mem_univ w⟩
  have hle := Finset.card_le_card hsub
  rw [Finset.card_erase_of_mem (Finset.mem_univ v_n), Finset.card_univ, Fintype.card_fin] at hle
  simpa [remBCount₁] using hle

private lemma vis_card_le_of_validState₁ {m n : ℕ} (hn : 1 ≤ n) (v_n : Fin n)
    (P : Finset (Fin m)) (cur : Option (Fin m)) (vis : Finset (Fin m ⊕ Fin n))
    (rem : Finset (Sym2 (Fin m ⊕ Fin n))) (hval : ValidState₁ v_n P cur vis rem) :
    vis.card ≤ m + n - 1 - pot₁ v_n P cur vis rem := by
  classical
  rcases hval with ⟨_, hvn, hprot, hcur⟩
  cases cur with
  | none =>
      let forbid : Finset (Fin m ⊕ Fin n) :=
        insert (Sum.inr v_n) ((P ∪ availSet₁ P vis).image Sum.inl)
      have hsub : vis ⊆ Finset.univ \ forbid := by
        intro x hx
        refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, fun hmem ↦ ?_⟩
        rcases Finset.mem_insert.mp hmem with rfl | himg
        · exact hvn hx
        · rcases Finset.mem_image.mp himg with ⟨a, ha, rfl⟩
          rcases Finset.mem_union.mp ha with haP | haX
          · exact (hprot a haP).1 hx
          · simp only [availSet₁, Finset.mem_filter, Finset.mem_univ, true_and] at haX
            exact haX.2 hx
      have hdisj : Disjoint P (availSet₁ P vis) := Finset.disjoint_left.mpr fun a haP haX ↦ by
        simp only [availSet₁, Finset.mem_filter, Finset.mem_univ, true_and] at haX
        exact haX.1 haP
      have hnot_vn : Sum.inr v_n ∉ (P ∪ availSet₁ P vis).image Sum.inl := by simp
      have hforbid_card : forbid.card = 1 + (P.card + (availSet₁ P vis).card) := by
        simp only [forbid, Finset.card_insert_of_notMem hnot_vn,
          Finset.card_image_of_injective _ Sum.inl_injective, Finset.card_union_of_disjoint hdisj]
        omega
      have hforbid_le : forbid.card ≤ m + n := by
        simpa [Fintype.card_sum] using Finset.card_le_univ forbid
      have hvis_le : vis.card ≤ m + n - forbid.card := by
        simpa [Finset.card_sdiff_of_subset (Finset.subset_univ forbid), Fintype.card_sum] using
          Finset.card_le_card hsub
      have hceil : ceilDiv (availSet₁ P vis).card n ≤ (availSet₁ P vis).card :=
        ceilDiv_le_self hn
      dsimp [pot₁]
      omega
  | some u =>
      rcases hcur u rfl with ⟨huP, huvis⟩
      let U := (availSet₁ P vis).erase u
      let forbid : Finset (Fin m ⊕ Fin n) :=
        insert (Sum.inr v_n) ((insert u (P ∪ U)).image Sum.inl)
      have hsub : vis ⊆ Finset.univ \ forbid := by
        intro x hx
        refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, fun hmem ↦ ?_⟩
        rcases Finset.mem_insert.mp hmem with rfl | himg
        · exact hvn hx
        · rcases Finset.mem_image.mp himg with ⟨a, ha, rfl⟩
          rcases Finset.mem_insert.mp ha with rfl | haPU
          · exact huvis hx
          · rcases Finset.mem_union.mp haPU with haP | haU
            · exact (hprot a haP).1 hx
            · have haX := Finset.mem_of_mem_erase haU
              simp only [availSet₁, Finset.mem_filter, Finset.mem_univ, true_and] at haX
              exact haX.2 hx
      have hdisj : Disjoint P U := Finset.disjoint_left.mpr fun a haP haU ↦ by
        have haX := Finset.mem_of_mem_erase haU
        simp only [availSet₁, Finset.mem_filter, Finset.mem_univ, true_and] at haX
        exact haX.1 haP
      have hu_not : u ∉ P ∪ U := by simp [huP, U]
      have hnot_vn : Sum.inr v_n ∉ (insert u (P ∪ U)).image Sum.inl := by simp
      have hforbid_card : forbid.card = 1 + (1 + P.card + U.card) := by
        simp only [forbid, Finset.card_insert_of_notMem hnot_vn,
          Finset.card_image_of_injective _ Sum.inl_injective, Finset.card_insert_of_notMem hu_not,
          Finset.card_union_of_disjoint hdisj]
        omega
      have hforbid_le : forbid.card ≤ m + n := by
        simpa [Fintype.card_sum] using Finset.card_le_univ forbid
      have hvis_le : vis.card ≤ m + n - forbid.card := by
        simpa [Finset.card_sdiff_of_subset (Finset.subset_univ forbid), Fintype.card_sum] using
          Finset.card_le_card hsub
      have hd_le : remBCount₁ v_n u rem ≤ n - 1 := remBCount₁_le_sub_one v_n u rem
      have hceil_le : ceilDiv (U.card + n - remBCount₁ v_n u rem) n ≤ U.card + 1 := by
        have h1 : U.card + n - remBCount₁ v_n u rem ≤ U.card + n := by omega
        have h2 : ceilDiv (U.card + n) n = ceilDiv U.card n + 1 := by
          have hstep := ceilDiv_eq_ceilDiv_sub_add_one (k := U.card + n) (n := n) (by omega) hn
          rwa [Nat.add_sub_cancel] at hstep
        have h3 : ceilDiv U.card n ≤ U.card := ceilDiv_le_self hn
        exact (ceilDiv_mono_left h1).trans (by omega)
      dsimp [pot₁]
      change vis.card ≤ m + n - 1 - (P.card + ceilDiv (U.card + n - remBCount₁ v_n u rem) n)
      omega

private lemma normalize₁_aux {m n : ℕ} (hn : 2 ≤ n) (v_n : Fin n)
    (vis : Finset (Fin m ⊕ Fin n)) (rem : Finset (Sym2 (Fin m ⊕ Fin n))) :
    ∀ k : ℕ, ∀ (P : Finset (Fin m)) (cur : Option (Fin m)),
      m - P.card ≤ k → ValidState₁ v_n P cur vis rem →
      ∃ P' cur', ValidState₁ v_n P' cur' vis rem ∧
        pot₁ v_n P cur vis rem ≤ pot₁ v_n P' cur' vis rem ∧
        ((cur' = none ∧ availSet₁ P' vis = ∅) ∨
          ∃ u, cur' = some u ∧ 1 ≤ remBCount₁ v_n u rem)
  | 0, P, cur, hk, hval => by
      rcases hval with ⟨hrem, hvn, hprot, hcur⟩
      have hP_le : P.card ≤ m := by simpa using Finset.card_le_univ P
      have hP_univ : P = Finset.univ :=
        Finset.eq_univ_of_card P (by simp only [Fintype.card_fin]; omega)
      cases cur with
      | none =>
          refine ⟨P, none, ⟨hrem, hvn, hprot, fun _ h ↦ by cases h⟩, le_rfl, Or.inl ⟨rfl, ?_⟩⟩
          ext u; simp [availSet₁, hP_univ]
      | some u =>
          exact absurd (hP_univ ▸ Finset.mem_univ u) (hcur u rfl).1
  | k + 1, P, cur, hk, hval => by
      classical
      rcases hval with ⟨hrem, hvn, hprot, hcur⟩
      cases cur with
      | none =>
          rcases (availSet₁ P vis).eq_empty_or_nonempty with hemp | ⟨u, huX⟩
          · exact ⟨P, none, ⟨hrem, hvn, hprot, fun _ h ↦ by cases h⟩, le_rfl, Or.inl ⟨rfl, hemp⟩⟩
          · have hu_props : u ∉ P ∧ Sum.inl u ∉ vis := by simpa [availSet₁] using huX
            by_cases hd0 : remBCount₁ v_n u rem = 0
            · have hprot' : ProtectedSet₁ v_n (insert u P) vis rem := by
                intro p hp
                rcases Finset.mem_insert.mp hp with hp_eq | hpP
                · rw [hp_eq]
                  refine ⟨hu_props.2, fun w hw hmem ↦ ?_⟩
                  have hpos : 0 < remBCount₁ v_n u rem :=
                    Finset.card_pos.mpr ⟨w, Finset.mem_filter.mpr ⟨Finset.mem_univ w, hw, hmem⟩⟩
                  omega
                · exact hprot p hpP
              have havail' : availSet₁ (insert u P) vis = (availSet₁ P vis).erase u := by
                ext x; simp only [availSet₁, Finset.mem_filter, Finset.mem_univ, true_and,
                  Finset.mem_erase, Finset.mem_insert, not_or]; tauto
              have hcard_X : (availSet₁ P vis).card = (availSet₁ (insert u P) vis).card + 1 := by
                rw [havail', Finset.card_erase_add_one huX]
              have hpot_le : pot₁ v_n P none vis rem ≤ pot₁ v_n (insert u P) none vis rem := by
                dsimp [pot₁]
                rw [Finset.card_insert_of_notMem (a := u) hu_props.1, hcard_X]
                have h1 : ceilDiv ((availSet₁ (insert u P) vis).card + 1) n ≤
                    ceilDiv (availSet₁ (insert u P) vis).card n + 1 := by
                  rw [ceilDiv_eq_ceilDiv_sub_add_one (by omega) (by omega)]
                  exact Nat.add_le_add_right (ceilDiv_mono_left (by omega)) 1
                omega
              have hP_lt : m - (insert u P).card ≤ k := by
                have hle : (insert u P).card ≤ m := by simpa using Finset.card_le_univ (insert u P)
                rw [Finset.card_insert_of_notMem (a := u) hu_props.1] at hle ⊢
                omega
              obtain ⟨P', cur', hval', hpot', hnorm'⟩ :=
                normalize₁_aux hn v_n vis rem k (insert u P) none hP_lt
                  ⟨hrem, hvn, hprot', fun _ h ↦ by cases h⟩
              exact ⟨P', cur', hval', hpot_le.trans hpot', hnorm'⟩
            · refine ⟨P, some u,
                ⟨hrem, hvn, hprot, fun x hx ↦ Option.some.inj hx ▸ hu_props⟩,
                ?_, Or.inr ⟨u, rfl, by omega⟩⟩
              dsimp [pot₁]
              have hd_le : remBCount₁ v_n u rem ≤ n - 1 := remBCount₁_le_sub_one v_n u rem
              have hcard_X : (availSet₁ P vis).card = ((availSet₁ P vis).erase u).card + 1 :=
                (Finset.card_erase_add_one huX).symm
              exact Nat.add_le_add_left (ceilDiv_mono_left (by omega)) P.card
      | some u =>
          have hu_props := hcur u rfl
          by_cases hd0 : remBCount₁ v_n u rem = 0
          · have hprot' : ProtectedSet₁ v_n (insert u P) vis rem := by
              intro p hp
              rcases Finset.mem_insert.mp hp with hp_eq | hpP
              · rw [hp_eq]
                refine ⟨hu_props.2, fun w hw hmem ↦ ?_⟩
                have hpos : 0 < remBCount₁ v_n u rem :=
                  Finset.card_pos.mpr ⟨w, Finset.mem_filter.mpr ⟨Finset.mem_univ w, hw, hmem⟩⟩
                omega
              · exact hprot p hpP
            have havail' : availSet₁ (insert u P) vis = (availSet₁ P vis).erase u := by
              ext x; simp only [availSet₁, Finset.mem_filter, Finset.mem_univ, true_and,
                Finset.mem_erase, Finset.mem_insert, not_or]; tauto
            have hpot_eq : pot₁ v_n P (some u) vis rem = pot₁ v_n (insert u P) none vis rem := by
              dsimp [pot₁]
              rw [hd0, Nat.sub_zero, Finset.card_insert_of_notMem (a := u) hu_props.1, havail',
                ceilDiv_eq_ceilDiv_sub_add_one (by omega) (by omega), Nat.add_sub_cancel]
              omega
            have hP_lt : m - (insert u P).card ≤ k := by
              have hle : (insert u P).card ≤ m := by simpa using Finset.card_le_univ (insert u P)
              rw [Finset.card_insert_of_notMem (a := u) hu_props.1] at hle ⊢
              omega
            obtain ⟨P', cur', hval', hpot', hnorm'⟩ :=
              normalize₁_aux hn v_n vis rem k (insert u P) none hP_lt
                ⟨hrem, hvn, hprot', fun _ h ↦ by cases h⟩
            exact ⟨P', cur', hval', hpot_eq ▸ hpot', hnorm'⟩
          · exact ⟨P, some u, ⟨hrem, hvn, hprot, hcur⟩, le_rfl, Or.inr ⟨u, rfl, by omega⟩⟩

private lemma protectedSet₁_mono_rem {m n : ℕ} {v_n : Fin n} {P : Finset (Fin m)}
    {vis : Finset (Fin m ⊕ Fin n)} {rem₁ rem₂ : Finset (Sym2 (Fin m ⊕ Fin n))}
    (hsub : rem₁ ⊆ rem₂) (hprot : ProtectedSet₁ v_n P vis rem₂) :
    ProtectedSet₁ v_n P vis rem₁ :=
  fun p hp ↦ ⟨(hprot p hp).1, fun w hw hmem ↦ (hprot p hp).2 w hw (hsub hmem)⟩

private lemma remBCount₁_mono_rem {m n : ℕ} (v_n : Fin n) (u : Fin m)
    {rem₁ rem₂ : Finset (Sym2 (Fin m ⊕ Fin n))} (hsub : rem₁ ⊆ rem₂) :
    remBCount₁ v_n u rem₁ ≤ remBCount₁ v_n u rem₂ := by
  classical
  exact Finset.card_le_card fun w hw ↦ by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw ⊢
    exact ⟨hw.1, hsub hw.2⟩

private lemma sabotageBlockerVal_boundOne_aux {m n : ℕ} (hn : 2 ≤ n) (v_n : Fin n) :
    ∀ k : ℕ, ∀ (v : Fin m ⊕ Fin n) (vis : Finset (Fin m ⊕ Fin n))
      (rem : Finset (Sym2 (Fin m ⊕ Fin n))) (P : Finset (Fin m)) (cur : Option (Fin m)),
      rem.card ≤ k → v ∈ vis → ValidState₁ v_n P cur vis rem →
      sabotageBlockerVal v vis rem ≤ m + n - 1 - pot₁ v_n P cur vis rem
  | 0, v, vis, rem, P, cur, hcard, _, hval => by
      have hemp : rem = ∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hcard)
      subst hemp
      rw [sabotageBlockerVal_empty]
      exact vis_card_le_of_validState₁ (by omega) v_n P cur vis ∅ hval
  | k + 1, v, vis, rem, P, cur, hcard, hv_vis, hval => by
      classical
      let G := completeBipartiteGraph (Fin m) (Fin n)
      rcases rem.eq_empty_or_nonempty with rfl | hne
      · rw [sabotageBlockerVal_empty]
        exact vis_card_le_of_validState₁ (by omega) v_n P cur vis ∅ hval
      · obtain ⟨P', cur', hval', hpot', hnorm⟩ :=
          normalize₁_aux hn v_n vis rem m P cur (Nat.sub_le m P.card) hval
        refine le_trans ?_ (Nat.sub_le_sub_left hpot' _)
        rcases hval' with ⟨hrem', hvn', hprot', hcur'⟩
        rw [sabotageBlockerVal_le_iff hne]
        cases v with
        | inl a =>
            let e := if s(Sum.inl a, Sum.inr v_n) ∈ rem then
              s(Sum.inl a, Sum.inr v_n) else hne.choose
            have he : e ∈ rem := by
              dsimp [e]; split_ifs with hm
              · exact hm
              · exact hne.choose_spec
            have hval_er : ValidState₁ v_n P' cur' vis (rem.erase e) :=
              ⟨fun x hx ↦ hrem' x (Finset.mem_of_mem_erase hx), hvn',
                protectedSet₁_mono_rem (Finset.erase_subset e rem) hprot', hcur'⟩
            have hpot_er : pot₁ v_n P' cur' vis rem ≤ pot₁ v_n P' cur' vis (rem.erase e) := by
              cases cur' with
              | none => exact le_rfl
              | some u =>
                  dsimp [pot₁]
                  exact Nat.add_le_add_left (ceilDiv_mono_left
                    (Nat.sub_le_sub_left (remBCount₁_mono_rem v_n u (Finset.erase_subset e rem)) _))
                    P'.card
            refine ⟨e, he, sabotageRunnerVal_le_iff.mpr
              ⟨(vis_card_le_of_validState₁ (by omega) v_n P' cur' vis (rem.erase e) hval_er).trans
                (Nat.sub_le_sub_left hpot_er _), fun y _ hmem_er ↦ ?_⟩⟩
            have hadj : G.Adj (Sum.inl a) y :=
              G.mem_edgeSet.mp (hrem' _ (Finset.mem_of_mem_erase hmem_er))
            rcases (completeBipartiteGraph_adj_iff _ _).mp hadj with
              ⟨_, w, _, rfl⟩ | ⟨_, _, hcon, _⟩
            · have hw_vn : w ≠ v_n := by
                rintro rfl
                dsimp [e] at hmem_er
                split_ifs at hmem_er with hm
                · exact (Finset.mem_erase.mp hmem_er).1 rfl
                · exact hm (Finset.mem_of_mem_erase hmem_er)
              set rem₂ := (rem.erase e).erase s(Sum.inl a, Sum.inr w)
              have hrem₂_sub : rem₂ ⊆ rem :=
                (Finset.erase_subset _ _).trans (Finset.erase_subset _ _)
              have hlt : rem₂.card ≤ k := by
                have h1 := Finset.card_erase_lt_of_mem he
                have h2 : rem₂.card ≤ (rem.erase e).card := Finset.card_erase_le
                omega
              have hvn_ins : Sum.inr v_n ∉ insert (Sum.inr w) vis := by simp [hw_vn.symm, hvn']
              have havail_ins : availSet₁ P' (insert (Sum.inr w) vis) = availSet₁ P' vis := by
                ext x; simp [availSet₁]
              have hval_ins : ValidState₁ v_n P' cur' (insert (Sum.inr w) vis) rem₂ :=
                ⟨fun x hx ↦ hrem' x (hrem₂_sub hx), hvn_ins,
                  fun p hp ↦ ⟨by simp [(hprot' p hp).1], fun w' hw' hm' ↦
                    (hprot' p hp).2 w' hw' (hrem₂_sub hm')⟩,
                  fun u hu ↦ ⟨(hcur' u hu).1, by simp [(hcur' u hu).2]⟩⟩
              have hpot_ins : pot₁ v_n P' cur' vis rem ≤
                  pot₁ v_n P' cur' (insert (Sum.inr w) vis) rem₂ := by
                cases cur' with
                | none =>
                    dsimp [pot₁]; rw [havail_ins]
                | some u =>
                    dsimp [pot₁]
                    rw [havail_ins]
                    exact Nat.add_le_add_left (ceilDiv_mono_left
                      (Nat.sub_le_sub_left (remBCount₁_mono_rem v_n u hrem₂_sub) _)) P'.card
              exact (sabotageBlockerVal_boundOne_aux hn v_n k (Sum.inr w) (insert (Sum.inr w) vis)
                rem₂ P' cur' hlt (Finset.mem_insert_self _ _) hval_ins).trans
                (Nat.sub_le_sub_left hpot_ins _)
            · cases hcon
        | inr w =>
            have hw_vn : w ≠ v_n := fun h ↦ hvn' (h ▸ hv_vis)
            rcases hnorm with ⟨rfl, hemp⟩ | ⟨u, rfl, hd_pos⟩
            · obtain ⟨e, he⟩ := hne
              have hval_er : ValidState₁ v_n P' none vis (rem.erase e) :=
                ⟨fun x hx ↦ hrem' x (Finset.mem_of_mem_erase hx), hvn',
                  protectedSet₁_mono_rem (Finset.erase_subset e rem) hprot',
                  fun _ h ↦ by cases h⟩
              refine ⟨e, he, sabotageRunnerVal_le_iff.mpr
                ⟨vis_card_le_of_validState₁ (by omega) v_n P' none vis (rem.erase e) hval_er,
                  fun y _ hmem_er ↦ ?_⟩⟩
              have hadj : G.Adj (Sum.inr w) y :=
                G.mem_edgeSet.mp (hrem' _ (Finset.mem_of_mem_erase hmem_er))
              rcases (completeBipartiteGraph_adj_iff _ _).mp hadj with
                ⟨_, _, hcon, _⟩ | ⟨_, a, _, rfl⟩
              · cases hcon
              · set rem₂ := (rem.erase e).erase s(Sum.inr w, Sum.inl a)
                have hrem₂_sub : rem₂ ⊆ rem :=
                  (Finset.erase_subset _ _).trans (Finset.erase_subset _ _)
                have hlt : rem₂.card ≤ k := by
                  have h1 := Finset.card_erase_lt_of_mem he
                  have h2 : rem₂.card ≤ (rem.erase e).card := Finset.card_erase_le
                  omega
                have ha_not_P : a ∉ P' := fun haP ↦
                  (hprot' a haP).2 w hw_vn (Sym2.eq_swap ▸ Finset.mem_of_mem_erase hmem_er)
                have ha_vis : Sum.inl a ∈ vis := by
                  by_contra ha_nvis
                  have : a ∈ availSet₁ P' vis := by simp [availSet₁, ha_not_P, ha_nvis]
                  rw [hemp] at this
                  exact Finset.notMem_empty a this
                rw [Finset.insert_eq_of_mem ha_vis]
                have hval_ins : ValidState₁ v_n P' none vis rem₂ :=
                  ⟨fun x hx ↦ hrem' x (hrem₂_sub hx), hvn',
                    protectedSet₁_mono_rem hrem₂_sub hprot', fun _ h ↦ by cases h⟩
                exact sabotageBlockerVal_boundOne_aux hn v_n k (Sum.inl a) vis rem₂
                  P' none hlt ha_vis hval_ins
            · have hu_props := hcur' u rfl
              let filt := Finset.univ.filter fun w' : Fin n ↦
                w' ≠ v_n ∧ s(Sum.inl u, Sum.inr w') ∈ rem
              have hfilt_ne : filt.Nonempty := Finset.card_pos.mp hd_pos
              let w₀ := if s(Sum.inl u, Sum.inr w) ∈ rem then w else hfilt_ne.choose
              have hw₀_mem : w₀ ∈ filt := by
                dsimp [w₀]; split_ifs with hm
                · exact Finset.mem_filter.mpr ⟨Finset.mem_univ w, hw_vn, hm⟩
                · exact hfilt_ne.choose_spec
              let e := s(Sum.inl u, Sum.inr w₀)
              have he : e ∈ rem := (Finset.mem_filter.mp hw₀_mem).2.2
              have huw_not_er : s(Sum.inl u, Sum.inr w) ∉ rem.erase e := by
                dsimp [e, w₀]; split_ifs with hm
                · exact Finset.notMem_erase _ _
                · intro hmem; exact hm (Finset.mem_of_mem_erase hmem)
              have hfilt_er :
                  (Finset.univ.filter fun w' : Fin n ↦
                    w' ≠ v_n ∧ s(Sum.inl u, Sum.inr w') ∈ rem.erase e) = filt.erase w₀ := by
                ext w'; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase,
                  filt, e]
                constructor
                · rintro ⟨hw'v, hne_e, hm'⟩
                  exact ⟨fun h ↦ hne_e (h ▸ rfl), hw'v, hm'⟩
                · rintro ⟨hw'0, hw'v, hm'⟩
                  refine ⟨hw'v, fun heq ↦ ?_, hm'⟩
                  rcases Sym2.eq_iff.mp heq with ⟨_, h2⟩ | ⟨h1, _⟩
                  · exact hw'0 (Sum.inr.inj h2)
                  · cases h1
              have hd_er : remBCount₁ v_n u (rem.erase e) + 1 = remBCount₁ v_n u rem := by
                dsimp [remBCount₁]; rw [hfilt_er, Finset.card_erase_add_one hw₀_mem]
              have hd_le : remBCount₁ v_n u rem ≤ n - 1 := remBCount₁_le_sub_one v_n u rem
              have hval_er : ValidState₁ v_n P' (some u) vis (rem.erase e) :=
                ⟨fun x hx ↦ hrem' x (Finset.mem_of_mem_erase hx), hvn',
                  protectedSet₁_mono_rem (Finset.erase_subset e rem) hprot', hcur'⟩
              have hpot_er :
                  pot₁ v_n P' (some u) vis rem ≤ pot₁ v_n P' (some u) vis (rem.erase e) := by
                dsimp [pot₁]
                exact Nat.add_le_add_left (ceilDiv_mono_left (by omega)) P'.card
              refine ⟨e, he, sabotageRunnerVal_le_iff.mpr
                ⟨(vis_card_le_of_validState₁
                    (by omega) v_n P' (some u) vis (rem.erase e) hval_er).trans
                  (Nat.sub_le_sub_left hpot_er _), fun y _ hmem_er ↦ ?_⟩⟩
              have hadj : G.Adj (Sum.inr w) y :=
                G.mem_edgeSet.mp (hrem' _ (Finset.mem_of_mem_erase hmem_er))
              rcases (completeBipartiteGraph_adj_iff _ _).mp hadj with
                ⟨_, _, hcon, _⟩ | ⟨_, a, _, rfl⟩
              · cases hcon
              · set rem₂ := (rem.erase e).erase s(Sum.inr w, Sum.inl a)
                have hrem₂_sub : rem₂ ⊆ rem.erase e := Finset.erase_subset _ _
                have hlt : rem₂.card ≤ k := by
                  have h1 := Finset.card_erase_lt_of_mem he
                  have h2 : rem₂.card ≤ (rem.erase e).card := Finset.card_erase_le
                  omega
                have ha_not_P : a ∉ P' := fun haP ↦
                  (hprot' a haP).2 w hw_vn (Sym2.eq_swap ▸ Finset.mem_of_mem_erase hmem_er)
                have ha_ne_u : a ≠ u := fun hau ↦
                  huw_not_er (hau ▸ Sym2.eq_swap ▸ hmem_er)
                have hvn_ins : Sum.inr v_n ∉ insert (Sum.inl a) vis := by simp [hvn']
                have hval_ins : ValidState₁ v_n P' (some u) (insert (Sum.inl a) vis) rem₂ :=
                  ⟨fun x hx ↦ hrem' x (Finset.mem_of_mem_erase (hrem₂_sub hx)), hvn_ins,
                    fun p hp ↦ by
                      have hpa : p ≠ a := fun h ↦ ha_not_P (h ▸ hp)
                      exact ⟨by simp [(hprot' p hp).1, hpa], fun w' hw' hm' ↦
                        (hprot' p hp).2 w' hw' (Finset.mem_of_mem_erase (hrem₂_sub hm'))⟩,
                    fun x hx ↦ Option.some.inj hx ▸
                      ⟨hu_props.1, by simp [ha_ne_u.symm, hu_props.2]⟩⟩
                have havail_ins :
                    (availSet₁ P' (insert (Sum.inl a) vis)).erase u =
                      ((availSet₁ P' vis).erase u).erase a := by
                  ext x; simp only [availSet₁, Finset.mem_erase, Finset.mem_filter, Finset.mem_univ,
                    true_and, Finset.mem_insert, Sum.inl.injEq, not_or]; tauto
                have hcard_ins :
                    ((availSet₁ P' vis).erase u).card ≤
                      ((availSet₁ P' (insert (Sum.inl a) vis)).erase u).card + 1 := by
                  rw [havail_ins]
                  by_cases ha_mem : a ∈ (availSet₁ P' vis).erase u
                  · rw [← Finset.card_erase_add_one ha_mem]
                  · rw [Finset.erase_eq_of_notMem ha_mem]; omega
                have hd_rem₂ : remBCount₁ v_n u rem₂ ≤ remBCount₁ v_n u (rem.erase e) :=
                  remBCount₁_mono_rem v_n u hrem₂_sub
                have hpot_ins :
                    pot₁ v_n P' (some u) vis rem ≤
                      pot₁ v_n P' (some u) (insert (Sum.inl a) vis) rem₂ := by
                  dsimp [pot₁]
                  exact Nat.add_le_add_left (ceilDiv_mono_left (by omega)) P'.card
                exact (sabotageBlockerVal_boundOne_aux hn v_n k (Sum.inl a) (insert (Sum.inl a) vis)
                  rem₂ P' (some u) hlt (Finset.mem_insert_self _ _) hval_ins).trans
                  (Nat.sub_le_sub_left hpot_ins _)

/-- **Theorem `\label{thm:complete_bipartite}`**: for $m \ge n \ge 2$,
$\mathrm{sab}(K_{m,n}) \le m + n - \lceil (m - 1) / n \rceil - 1$. -/
theorem sabotageNumber_completeBipartiteGraph_le_one {m n : ℕ} (hmn : n ≤ m) (hn : 2 ≤ n) :
    sabotageNumber (completeBipartiteGraph (Fin m) (Fin n)) ≤
      m + n - ceilDiv (m - 1) n - 1 := by
  classical
  have hm : 2 ≤ m := hn.trans hmn
  rw [sabotageNumber_le_iff_of_edgeSet_nonempty
    (completeBipartiteGraph_edgeSet_nonempty (by omega) (by omega))]
  intro x y hadj
  have hstart : ∀ (u₁ : Fin m) (v₁ : Fin n) (v : Fin m ⊕ Fin n),
      v ∈ ({Sum.inl u₁, Sum.inr v₁} : Finset (Fin m ⊕ Fin n)) →
      sabotageBlockerVal v {Sum.inl u₁, Sum.inr v₁}
        ((completeBipartiteGraph (Fin m) (Fin n)).edgeFinset.erase s(Sum.inl u₁, Sum.inr v₁)) ≤
        m + n - ceilDiv (m - 1) n - 1 := by
    intro u₁ v₁ v hv
    obtain ⟨v_n, hv_n⟩ : ∃ v_n : Fin n, v_n ≠ v₁ := by
      let alt : Fin n := ⟨(v₁.val + 1) % n, Nat.mod_lt _ (by omega)⟩
      refine ⟨alt, fun h ↦ ?_⟩
      have hv1_lt : v₁.val < n := v₁.isLt
      have hval : (v₁.val + 1) % n = v₁.val := congrArg Fin.val h
      by_cases htop : v₁.val + 1 = n
      · rw [htop, Nat.mod_self] at hval; omega
      · rw [Nat.mod_eq_of_lt (by omega)] at hval; omega
    have hval0 : ValidState₁ v_n ∅ none {Sum.inl u₁, Sum.inr v₁}
        ((completeBipartiteGraph (Fin m) (Fin n)).edgeFinset.erase s(Sum.inl u₁, Sum.inr v₁)) :=
      ⟨fun e he ↦ mem_edgeFinset.mp (Finset.mem_of_mem_erase he), by simp [hv_n],
        fun p hp ↦ (Finset.notMem_empty p hp).elim, fun _ h ↦ by cases h⟩
    have havail0 : availSet₁ (∅ : Finset (Fin m)) {Sum.inl u₁, Sum.inr v₁} =
        Finset.univ.erase u₁ := by
      ext u; simp [availSet₁]
    have hpot0 : pot₁ v_n ∅ none {Sum.inl u₁, Sum.inr v₁}
        ((completeBipartiteGraph (Fin m) (Fin n)).edgeFinset.erase s(Sum.inl u₁, Sum.inr v₁)) =
        ceilDiv (m - 1) n := by
      dsimp [pot₁]
      rw [havail0, Finset.card_erase_of_mem (Finset.mem_univ u₁),
        Finset.card_univ, Fintype.card_fin]
      simp
    have hbound := sabotageBlockerVal_boundOne_aux hn v_n _ v {Sum.inl u₁, Sum.inr v₁}
      ((completeBipartiteGraph (Fin m) (Fin n)).edgeFinset.erase s(Sum.inl u₁, Sum.inr v₁))
      ∅ none le_rfl hv hval0
    rw [hpot0] at hbound
    omega
  rcases (completeBipartiteGraph_adj_iff x y).mp hadj with ⟨u₁, v₁, rfl, rfl⟩ | ⟨v₁, u₁, rfl, rfl⟩
  · exact hstart u₁ v₁ (Sum.inr v₁) (by simp)
  · have hpair : ({Sum.inr v₁, Sum.inl u₁} : Finset (Fin m ⊕ Fin n)) = {Sum.inl u₁, Sum.inr v₁} :=
      Finset.pair_comm _ _
    have hedge : s(Sum.inr v₁, Sum.inl u₁) = s(Sum.inl u₁, Sum.inr v₁) := Sym2.eq_swap
    rw [hpair, hedge]
    exact hstart u₁ v₁ (Sum.inl u₁) (by simp)

end BoundOne

/-! ### Exact Value for `n = 2` and Second Upper Bound -/

section ExactTwoAndBoundTwo

private lemma sabotageNumber_completeBipartiteGraph_three_two :
    sabotageNumber (completeBipartiteGraph (Fin 3) (Fin 2)) = 3 := by
  classical
  let H := completeBipartiteGraph (Fin 3) (Fin 2)
  rw [sabotageNumber_eq_three_iff_of_cliqueFree_three
    (connected_completeBipartiteGraph_fin (by omega) (by omega))
    (cliqueFree_three_completeBipartiteGraph 3 2)
    (by simp [Fintype.card_sum])]
  refine ⟨?_, ?_, ?_, ?_⟩
  · have hge3 : 3 ≤ H.degree (Sum.inr 0) := by
      rw [← card_neighborFinset_eq_degree]
      have hsub : ({Sum.inl 0, Sum.inl 1, Sum.inl 2} : Finset (Fin 3 ⊕ Fin 2)) ⊆
          H.neighborFinset (Sum.inr 0) := by
        intro x hx
        rw [mem_neighborFinset]
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl | rfl <;> simp [H, completeBipartiteGraph]
      have hcard3 : ({Sum.inl 0, Sum.inl 1, Sum.inl 2} : Finset (Fin 3 ⊕ Fin 2)).card = 3 := by
        rw [Finset.card_insert_of_notMem (by simp), Finset.card_pair (by simp)]
      exact hcard3.symm.trans_le (Finset.card_le_card hsub)
    exact hge3.trans (H.degree_le_maxDegree (Sum.inr 0))
  · rintro ⟨f⟩
    have := Fintype.card_le_of_injective f f.injective
    simp [Fintype.card_sum] at this
  · rintro ⟨f⟩
    have := Fintype.card_le_of_injective f f.injective
    simp [Fintype.card_sum] at this
  · rintro ⟨f⟩
    have := Fintype.card_le_of_injective f f.injective
    simp [Fintype.card_sum] at this

private lemma sabotageNumber_completeBipartiteGraph_two_le_three {m : ℕ} (hm : 2 ≤ m) :
    sabotageNumber (completeBipartiteGraph (Fin m) (Fin 2)) ≤ 3 := by
  classical
  let G := completeBipartiteGraph (Fin m) (Fin 2)
  rw [sabotageNumber_le_iff_of_edgeSet_nonempty
    (completeBipartiteGraph_edgeSet_nonempty (by omega) (by omega))]
  intro x y hadj
  have hfin2 : ∀ (v₁ : Fin 2), ∃ v₂ : Fin 2, v₂ ≠ v₁ ∧ ∀ w : Fin 2, w = v₁ ∨ w = v₂ := by
    intro v₁; fin_cases v₁
    · exact ⟨1, by decide, fun w ↦ by fin_cases w <;> simp⟩
    · exact ⟨0, by decide, fun w ↦ by fin_cases w <;> simp⟩
  rcases (completeBipartiteGraph_adj_iff x y).mp hadj with ⟨u₁, v₁, rfl, rfl⟩ | ⟨v₁, u₁, rfl, rfl⟩
  · obtain ⟨v₂, hv₂₁, hall2⟩ := hfin2 v₁
    set rem₀ := G.edgeFinset.erase s(Sum.inl u₁, Sum.inr v₁)
    have hmem₁ : s(Sum.inl u₁, Sum.inr v₂) ∈ rem₀ := by
      refine Finset.mem_erase.mpr ⟨fun heq ↦ ?_,
        mem_edgeFinset.mpr (G.mem_edgeSet.mpr (by simp [G, completeBipartiteGraph]))⟩
      rcases Sym2.eq_iff.mp heq with ⟨_, h2⟩ | ⟨h1, _⟩
      · exact hv₂₁ (Sum.inr.inj h2)
      · cases h1
    refine (sabotageBlockerVal_le_of_mem hmem₁).trans (sabotageRunnerVal_le_iff.mpr
      ⟨by simp, fun z _ hmem_z ↦ ?_⟩)
    have hadj_z : G.Adj (Sum.inr v₁) z :=
      G.mem_edgeSet.mp (mem_edgeFinset.mp
        (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hmem_z)))
    rcases (completeBipartiteGraph_adj_iff _ _).mp hadj_z with ⟨_, _, hcon, _⟩ | ⟨_, u₂, _, rfl⟩
    · cases hcon
    · have hu₂₁ : u₂ ≠ u₁ := by
        rintro rfl
        have := Finset.mem_of_mem_erase hmem_z
        exact (Finset.mem_erase.mp this).1 Sym2.eq_swap
      set rem₂ := (rem₀.erase s(Sum.inl u₁, Sum.inr v₂)).erase s(Sum.inr v₁, Sum.inl u₂)
      have hcard3 :
          (insert (Sum.inl u₂) ({Sum.inl u₁, Sum.inr v₁} : Finset (Fin m ⊕ Fin 2))).card ≤ 3 := by
        have h1 :
            (insert (Sum.inl u₂) ({Sum.inl u₁, Sum.inr v₁} : Finset (Fin m ⊕ Fin 2))).card ≤
              ({Sum.inl u₁, Sum.inr v₁} : Finset (Fin m ⊕ Fin 2)).card + 1 :=
          Finset.card_insert_le _ _
        have h2 : ({Sum.inl u₁, Sum.inr v₁} : Finset (Fin m ⊕ Fin 2)).card ≤ 2 :=
          Finset.card_le_two
        omega
      rcases rem₂.eq_empty_or_nonempty with hemp₂ | ⟨e₀, he₀⟩
      · rw [hemp₂, sabotageBlockerVal_empty]; exact hcard3
      · let e₂ := if s(Sum.inl u₂, Sum.inr v₂) ∈ rem₂ then s(Sum.inl u₂, Sum.inr v₂) else e₀
        have he₂ : e₂ ∈ rem₂ := by
          dsimp [e₂]; split_ifs with hm₂
          · exact hm₂
          · exact he₀
        refine (sabotageBlockerVal_le_of_mem he₂).trans ?_
        rw [sabotageRunnerVal_eq_card_of_forall]
        · exact hcard3
        · intro z' _ hmem'
          have hadj' : G.Adj (Sum.inl u₂) z' :=
            G.mem_edgeSet.mp (mem_edgeFinset.mp (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase
              (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hmem')))))
          rcases (completeBipartiteGraph_adj_iff _ _).mp hadj' with ⟨_, w, _, rfl⟩ | ⟨_, _, hcon, _⟩
          · rcases hall2 w with rfl | rfl
            · exact (Finset.mem_erase.mp (Finset.mem_of_mem_erase hmem')).1 Sym2.eq_swap
            · dsimp [e₂] at hmem'
              split_ifs at hmem' with hm₂
              · exact (Finset.mem_erase.mp hmem').1 rfl
              · exact hm₂ (Finset.mem_of_mem_erase hmem')
          · cases hcon
  · obtain ⟨v₂, hv₂₁, hall2⟩ := hfin2 v₁
    set rem₀ := G.edgeFinset.erase s(Sum.inr v₁, Sum.inl u₁)
    have hmem₁ : s(Sum.inl u₁, Sum.inr v₂) ∈ rem₀ := by
      refine Finset.mem_erase.mpr ⟨fun heq ↦ ?_,
        mem_edgeFinset.mpr (G.mem_edgeSet.mpr (by simp [G, completeBipartiteGraph]))⟩
      rcases Sym2.eq_iff.mp heq with ⟨h1, _⟩ | ⟨_, h2⟩
      · cases h1
      · exact hv₂₁ (Sum.inr.inj h2)
    refine (sabotageBlockerVal_le_of_mem hmem₁).trans ?_
    rw [sabotageRunnerVal_eq_card_of_forall]
    · exact Finset.card_le_two.trans (by omega)
    · intro z' _ hmem'
      have hadj' : G.Adj (Sum.inl u₁) z' :=
        G.mem_edgeSet.mp (mem_edgeFinset.mp
          (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hmem')))
      rcases (completeBipartiteGraph_adj_iff _ _).mp hadj' with ⟨_, w, _, rfl⟩ | ⟨_, _, hcon, _⟩
      · rcases hall2 w with rfl | rfl
        · exact (Finset.mem_erase.mp (Finset.mem_of_mem_erase hmem')).1 Sym2.eq_swap
        · exact (Finset.mem_erase.mp hmem').1 rfl
      · cases hcon

/-- **Theorem `\label{thm:complete_bipartite_new}` (case $n = 2$)**: for $m \ge 2$,
$\mathrm{sab}(K_{m,2}) = 2$ if $m = 2$, and $\mathrm{sab}(K_{m,2}) = 3$ if $m \ge 3$. -/
theorem sabotageNumber_completeBipartiteGraph_two {m : ℕ} (hm : 2 ≤ m) :
    sabotageNumber (completeBipartiteGraph (Fin m) (Fin 2)) = if m = 2 then 2 else 3 := by
  split_ifs with hm2
  · subst hm2
    refine le_antisymm ?_ (two_le_sabotageNumber_of_adj (u := Sum.inl 0) (v := Sum.inr 0)
      (by simp [completeBipartiteGraph]))
    have hle := sabotageNumber_completeBipartiteGraph_le_one (m := 2) (n := 2) le_rfl le_rfl
    have hval : 2 + 2 - ceilDiv (2 - 1) 2 - 1 = 2 := by decide
    omega
  · have hm3 : 3 ≤ m := by omega
    exact le_antisymm (sabotageNumber_completeBipartiteGraph_two_le_three hm)
      (sabotageNumber_completeBipartiteGraph_three_two ▸
        sabotageNumber_le_of_isContained
          (connected_completeBipartiteGraph_fin (by omega) (by omega))
          (completeBipartiteGraph_isContained_left hm3))

private def ProtectedSet₂ {m n : ℕ} (P : Finset (Fin m))
    (vis : Finset (Fin m ⊕ Fin n)) (rem : Finset (Sym2 (Fin m ⊕ Fin n))) : Prop :=
  ∀ p ∈ P, Sum.inl p ∉ vis ∧ ∀ w : Fin n, s(Sum.inl p, Sum.inr w) ∉ rem

private noncomputable def availSet₂ {m n : ℕ} (P : Finset (Fin m))
    (vis : Finset (Fin m ⊕ Fin n)) : Finset (Fin m) := by
  classical
  exact Finset.univ.filter fun u : Fin m ↦ u ∉ P ∧ Sum.inl u ∉ vis

private noncomputable def visitedExtraA {m n : ℕ} (u₁ : Fin m)
    (vis : Finset (Fin m ⊕ Fin n)) : Finset (Fin m) := by
  classical
  exact Finset.univ.filter fun u : Fin m ↦ u ≠ u₁ ∧ Sum.inl u ∈ vis

private noncomputable def remAllBCount {m n : ℕ} (u : Fin m)
    (rem : Finset (Sym2 (Fin m ⊕ Fin n))) : ℕ := by
  classical
  exact (Finset.univ.filter fun w : Fin n ↦ s(Sum.inl u, Sum.inr w) ∈ rem).card

private def effProtectedCard {m : ℕ} (P : Finset (Fin m)) (cur : Option (Fin m)) : ℕ :=
  P.card + match cur with
    | none => 0
    | some _ => 1

private noncomputable def delCount₂ {m n : ℕ} (P : Finset (Fin m)) (cur : Option (Fin m))
    (rem : Finset (Sym2 (Fin m ⊕ Fin n))) : ℕ :=
  n * P.card + match cur with
    | none => 0
    | some u => n - remAllBCount u rem

private def ValidState₂ {m n : ℕ} (u₁ : Fin m) (P : Finset (Fin m)) (cur : Option (Fin m))
    (vis : Finset (Fin m ⊕ Fin n)) (rem : Finset (Sym2 (Fin m ⊕ Fin n))) : Prop :=
  (∀ e ∈ rem, e ∈ (completeBipartiteGraph (Fin m) (Fin n)).edgeSet) ∧
  Sum.inl u₁ ∈ vis ∧
  ProtectedSet₂ P vis rem ∧
  1 + (visitedExtraA u₁ vis).card + n ≤ m + n - (2 * m + 1) / (n + 2) ∧
  ∀ u : Fin m, cur = some u → u ∉ P ∧ Sum.inl u ∉ vis

private lemma remAllBCount_le {m n : ℕ} (u : Fin m) (rem : Finset (Sym2 (Fin m ⊕ Fin n))) :
    remAllBCount u rem ≤ n := by
  classical
  simpa [remAllBCount] using Finset.card_le_univ
    (Finset.univ.filter fun w : Fin n ↦ s(Sum.inl u, Sum.inr w) ∈ rem)

private lemma delCount₂_le_mul_effProtectedCard {m n : ℕ} (P : Finset (Fin m))
    (cur : Option (Fin m)) (rem : Finset (Sym2 (Fin m ⊕ Fin n))) :
    delCount₂ P cur rem ≤ n * effProtectedCard P cur := by
  cases cur with
  | none => exact le_rfl
  | some u =>
      dsimp [delCount₂, effProtectedCard]
      rw [Nat.mul_add, Nat.mul_one]
      omega

private lemma delCount₂_mono_rem {m n : ℕ} (P : Finset (Fin m)) (cur : Option (Fin m))
    {rem₁ rem₂ : Finset (Sym2 (Fin m ⊕ Fin n))} (hsub : rem₁ ⊆ rem₂) :
    delCount₂ P cur rem₂ ≤ delCount₂ P cur rem₁ := by
  classical
  cases cur with
  | none => exact le_rfl
  | some u =>
      dsimp [delCount₂]
      have hle : remAllBCount u rem₁ ≤ remAllBCount u rem₂ :=
        Finset.card_le_card fun w hw ↦ by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw ⊢
          exact hsub hw
      omega

private lemma card_partition_eff₂ {m n : ℕ} {u₁ : Fin m} {P : Finset (Fin m)}
    {cur : Option (Fin m)} {vis : Finset (Fin m ⊕ Fin n)}
    {rem : Finset (Sym2 (Fin m ⊕ Fin n))}
    (hu₁ : Sum.inl u₁ ∈ vis) (hprot : ProtectedSet₂ P vis rem)
    (hcur : ∀ u : Fin m, cur = some u → u ∉ P ∧ Sum.inl u ∉ vis) :
    1 + (visitedExtraA u₁ vis).card + effProtectedCard P cur ≤ m := by
  classical
  have hcov : Finset.univ = P ∪ insert u₁ (visitedExtraA u₁ vis ∪ availSet₂ P vis) := by
    ext u
    simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_insert, visitedExtraA, availSet₂,
      Finset.mem_filter, true_and]
    by_cases huP : u ∈ P
    · exact ⟨fun _ ↦ Or.inl huP, fun _ ↦ trivial⟩
    · by_cases hu1 : u = u₁
      · exact ⟨fun _ ↦ Or.inr (Or.inl hu1), fun _ ↦ trivial⟩
      · by_cases hvis : Sum.inl u ∈ vis
        · exact ⟨fun _ ↦ Or.inr (Or.inr (Or.inl ⟨hu1, hvis⟩)), fun _ ↦ trivial⟩
        · exact ⟨fun _ ↦ Or.inr (Or.inr (Or.inr ⟨huP, hvis⟩)), fun _ ↦ trivial⟩
  have hd1 : Disjoint (visitedExtraA u₁ vis) (availSet₂ P vis) :=
    Finset.disjoint_left.mpr fun u h1 h2 ↦ by
      simp only [visitedExtraA, availSet₂, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
      exact h2.2 h1.2
  have hd2 : u₁ ∉ visitedExtraA u₁ vis ∪ availSet₂ P vis := by
    simp [visitedExtraA, availSet₂, hu₁]
  have hd3 : Disjoint P (insert u₁ (visitedExtraA u₁ vis ∪ availSet₂ P vis)) :=
    Finset.disjoint_left.mpr fun u huP h2 ↦ by
      rcases Finset.mem_insert.mp h2 with rfl | h2
      · exact (hprot u huP).1 hu₁
      · rcases Finset.mem_union.mp h2 with h2 | h2
        · simp only [visitedExtraA, Finset.mem_filter, Finset.mem_univ, true_and] at h2
          exact (hprot u huP).1 h2.2
        · simp only [availSet₂, Finset.mem_filter, Finset.mem_univ, true_and] at h2
          exact h2.1 huP
  have hcard := congrArg Finset.card hcov
  rw [Finset.card_univ, Fintype.card_fin, Finset.card_union_of_disjoint hd3,
    Finset.card_insert_of_notMem hd2, Finset.card_union_of_disjoint hd1] at hcard
  cases cur with
  | none =>
      dsimp [effProtectedCard]; omega
  | some u =>
      rcases hcur u rfl with ⟨huP, huvis⟩
      have hu_avail : u ∈ availSet₂ P vis := by simp [availSet₂, huP, huvis]
      have hpos : 1 ≤ (availSet₂ P vis).card := Finset.card_pos.mpr ⟨u, hu_avail⟩
      dsimp [effProtectedCard]; omega

private lemma vis_card_le_of_validState₂ {m n : ℕ} {u₁ : Fin m} {P : Finset (Fin m)}
    {cur : Option (Fin m)} {vis : Finset (Fin m ⊕ Fin n)}
    {rem : Finset (Sym2 (Fin m ⊕ Fin n))} (hval : ValidState₂ u₁ P cur vis rem) :
    vis.card ≤ m + n - (2 * m + 1) / (n + 2) := by
  classical
  let cover : Finset (Fin m ⊕ Fin n) :=
    (insert u₁ (visitedExtraA u₁ vis)).image Sum.inl ∪ Finset.univ.image Sum.inr
  have hsub : vis ⊆ cover := by
    intro x hx
    cases x with
    | inl u =>
        refine Finset.mem_union_left _ (Finset.mem_image.mpr ⟨u, ?_, rfl⟩)
        by_cases hu1 : u = u₁
        · exact Finset.mem_insert.mpr (Or.inl hu1)
        · exact Finset.mem_insert.mpr
            (Or.inr (Finset.mem_filter.mpr ⟨Finset.mem_univ u, hu1, hx⟩))
    | inr w =>
        exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨w, Finset.mem_univ w, rfl⟩)
  have hu1_not : u₁ ∉ visitedExtraA u₁ vis := by simp [visitedExtraA]
  have hcov_card : cover.card ≤ 1 + (visitedExtraA u₁ vis).card + n := by
    refine (Finset.card_union_le _ _).trans ?_
    rw [Finset.card_image_of_injective _ Sum.inl_injective,
      Finset.card_image_of_injective _ Sum.inr_injective,
      Finset.card_insert_of_notMem hu1_not, Finset.card_univ, Fintype.card_fin]
    omega
  exact ((Finset.card_le_card hsub).trans hcov_card).trans hval.2.2.2.1

private lemma sabotageVal_le_of_availSet₂_empty {m n : ℕ} (u₁ : Fin m) :
    ∀ k : ℕ,
      (∀ (v : Fin m ⊕ Fin n) (vis : Finset (Fin m ⊕ Fin n))
        (rem : Finset (Sym2 (Fin m ⊕ Fin n))) (P : Finset (Fin m)),
        rem.card ≤ k → ValidState₂ u₁ P none vis rem → availSet₂ P vis = ∅ →
        sabotageRunnerVal v vis rem ≤ m + n - (2 * m + 1) / (n + 2)) ∧
      (∀ (v : Fin m ⊕ Fin n) (vis : Finset (Fin m ⊕ Fin n))
        (rem : Finset (Sym2 (Fin m ⊕ Fin n))) (P : Finset (Fin m)),
        rem.card ≤ k → ValidState₂ u₁ P none vis rem → availSet₂ P vis = ∅ →
        sabotageBlockerVal v vis rem ≤ m + n - (2 * m + 1) / (n + 2))
  | 0 => by
      refine ⟨fun v vis rem P hcard hval _ ↦ ?_, fun v vis rem P hcard hval _ ↦ ?_⟩
      · rw [Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hcard), sabotageRunnerVal_empty]
        exact vis_card_le_of_validState₂ hval
      · rw [Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hcard), sabotageBlockerVal_empty]
        exact vis_card_le_of_validState₂ hval
  | k + 1 => by
      classical
      let G := completeBipartiteGraph (Fin m) (Fin n)
      have hrunner : ∀ (v : Fin m ⊕ Fin n) (vis : Finset (Fin m ⊕ Fin n))
          (rem : Finset (Sym2 (Fin m ⊕ Fin n))) (P : Finset (Fin m)),
          rem.card ≤ k + 1 → ValidState₂ u₁ P none vis rem → availSet₂ P vis = ∅ →
          sabotageRunnerVal v vis rem ≤ m + n - (2 * m + 1) / (n + 2) := by
        intro v vis rem P hcard hval hemp
        rw [sabotageRunnerVal_le_iff]
        refine ⟨vis_card_le_of_validState₂ hval, fun y _ hmem ↦ ?_⟩
        have hlt : (rem.erase s(v, y)).card ≤ k := by
          have := Finset.card_erase_lt_of_mem hmem; omega
        have hadj : G.Adj v y := G.mem_edgeSet.mp (hval.1 _ hmem)
        cases y with
        | inl a =>
            have ha_not_P : a ∉ P := by
              intro haP
              rcases (completeBipartiteGraph_adj_iff _ _).mp hadj with
                ⟨_, _, _, hcon⟩ | ⟨w, _, hv_eq, _⟩
              · cases hcon
              · rw [hv_eq] at hmem
                exact (hval.2.2.1 a haP).2 w (Sym2.eq_swap ▸ hmem)
            have ha_vis : Sum.inl a ∈ vis := by
              by_contra ha_nvis
              have ha_mem : a ∈ availSet₂ P vis := by simp [availSet₂, ha_not_P, ha_nvis]
              rw [hemp] at ha_mem
              exact Finset.notMem_empty a ha_mem
            rw [Finset.insert_eq_of_mem ha_vis]
            have hval_er : ValidState₂ u₁ P none vis (rem.erase s(v, Sum.inl a)) :=
              ⟨fun x hx ↦ hval.1 x (Finset.mem_of_mem_erase hx), hval.2.1,
                fun p hp ↦ ⟨(hval.2.2.1 p hp).1, fun w hm' ↦
                  (hval.2.2.1 p hp).2 w (Finset.mem_of_mem_erase hm')⟩,
                hval.2.2.2.1, fun _ h ↦ by cases h⟩
            exact (sabotageVal_le_of_availSet₂_empty u₁ k).2 (Sum.inl a) vis
              (rem.erase s(v, Sum.inl a)) P hlt hval_er hemp
        | inr w =>
            have hvisA : visitedExtraA u₁ (insert (Sum.inr w) vis) = visitedExtraA u₁ vis := by
              ext u; simp [visitedExtraA]
            have havail_ins : availSet₂ P (insert (Sum.inr w) vis) = ∅ := by
              ext u; simp only [availSet₂, Finset.mem_filter, Finset.mem_univ, true_and,
                Finset.mem_insert, reduceCtorEq, false_or, Finset.notMem_empty, iff_false]
              have hu_emp : u ∉ availSet₂ P vis := by rw [hemp]; exact Finset.notMem_empty u
              simpa [availSet₂] using hu_emp
            have hval_er :
                ValidState₂ u₁ P none (insert (Sum.inr w) vis) (rem.erase s(v, Sum.inr w)) :=
              ⟨fun x hx ↦ hval.1 x (Finset.mem_of_mem_erase hx), Finset.mem_insert_of_mem hval.2.1,
                fun p hp ↦ ⟨by simp [(hval.2.2.1 p hp).1], fun w' hm' ↦
                  (hval.2.2.1 p hp).2 w' (Finset.mem_of_mem_erase hm')⟩,
                by rw [hvisA]; exact hval.2.2.2.1, fun _ h ↦ by cases h⟩
            exact (sabotageVal_le_of_availSet₂_empty u₁ k).2 (Sum.inr w) (insert (Sum.inr w) vis)
              (rem.erase s(v, Sum.inr w)) P hlt hval_er havail_ins
      refine ⟨hrunner, fun v vis rem P hcard hval hemp ↦ ?_⟩
      rcases rem.eq_empty_or_nonempty with rfl | ⟨e, he⟩
      · rw [sabotageBlockerVal_empty]; exact vis_card_le_of_validState₂ hval
      · have hlt : (rem.erase e).card ≤ k := by
          have := Finset.card_erase_lt_of_mem he; omega
        have hval_er : ValidState₂ u₁ P none vis (rem.erase e) :=
          ⟨fun x hx ↦ hval.1 x (Finset.mem_of_mem_erase hx), hval.2.1,
            fun p hp ↦ ⟨(hval.2.2.1 p hp).1, fun w hm' ↦
              (hval.2.2.1 p hp).2 w (Finset.mem_of_mem_erase hm')⟩,
            hval.2.2.2.1, fun _ h ↦ by cases h⟩
        exact (sabotageBlockerVal_le_of_mem he).trans
          (hrunner v vis (rem.erase e) P (hlt.trans (Nat.le_succ k)) hval_er hemp)

private lemma normalize₂_aux {m n : ℕ} (u₁ : Fin m)
    (vis : Finset (Fin m ⊕ Fin n)) (rem : Finset (Sym2 (Fin m ⊕ Fin n))) :
    ∀ k : ℕ, ∀ (P : Finset (Fin m)) (cur : Option (Fin m)),
      m - P.card ≤ k → ValidState₂ u₁ P cur vis rem →
      ∃ P' cur', ValidState₂ u₁ P' cur' vis rem ∧
        delCount₂ P cur rem ≤ delCount₂ P' cur' rem ∧
        ((cur' = none ∧ availSet₂ P' vis = ∅) ∨
          ∃ u, cur' = some u ∧ 1 ≤ remAllBCount u rem)
  | 0, P, cur, hk, hval => by
      rcases hval with ⟨hrem, hu₁, hprot, hbd, hcur⟩
      have hP_le : P.card ≤ m := by simpa using Finset.card_le_univ P
      have hP_univ : P = Finset.univ :=
        Finset.eq_univ_of_card P (by simp only [Fintype.card_fin]; omega)
      cases cur with
      | none =>
          refine ⟨P, none, ⟨hrem, hu₁, hprot, hbd, fun _ h ↦ by cases h⟩, le_rfl,
            Or.inl ⟨rfl, ?_⟩⟩
          ext u; simp [availSet₂, hP_univ]
      | some u => exact absurd (hP_univ ▸ Finset.mem_univ u) (hcur u rfl).1
  | k + 1, P, cur, hk, hval => by
      classical
      rcases hval with ⟨hrem, hu₁, hprot, hbd, hcur⟩
      cases cur with
      | none =>
          rcases (availSet₂ P vis).eq_empty_or_nonempty with hemp | ⟨u, huX⟩
          · exact ⟨P, none, ⟨hrem, hu₁, hprot, hbd, fun _ h ↦ by cases h⟩, le_rfl,
              Or.inl ⟨rfl, hemp⟩⟩
          · have hu_props : u ∉ P ∧ Sum.inl u ∉ vis := by simpa [availSet₂] using huX
            by_cases hd0 : remAllBCount u rem = 0
            · have hprot' : ProtectedSet₂ (insert u P) vis rem := by
                intro p hp
                rcases Finset.mem_insert.mp hp with hp_eq | hpP
                · rw [hp_eq]
                  refine ⟨hu_props.2, fun w hmem ↦ ?_⟩
                  have hpos : 0 < remAllBCount u rem :=
                    Finset.card_pos.mpr ⟨w, Finset.mem_filter.mpr ⟨Finset.mem_univ w, hmem⟩⟩
                  omega
                · exact hprot p hpP
              have hdel_le : delCount₂ P none rem ≤ delCount₂ (insert u P) none rem := by
                dsimp [delCount₂]
                rw [Finset.card_insert_of_notMem (a := u) hu_props.1]
                exact Nat.add_le_add_right (Nat.mul_le_mul_left n (Nat.le_succ P.card)) 0
              have hP_lt : m - (insert u P).card ≤ k := by
                have hle : (insert u P).card ≤ m := by simpa using Finset.card_le_univ (insert u P)
                rw [Finset.card_insert_of_notMem (a := u) hu_props.1] at hle ⊢
                omega
              obtain ⟨P', cur', hval', hdel', hnorm'⟩ :=
                normalize₂_aux u₁ vis rem k (insert u P) none hP_lt
                  ⟨hrem, hu₁, hprot', hbd, fun _ h ↦ by cases h⟩
              exact ⟨P', cur', hval', hdel_le.trans hdel', hnorm'⟩
            · refine ⟨P, some u,
                ⟨hrem, hu₁, hprot, hbd, fun x hx ↦ Option.some.inj hx ▸ hu_props⟩,
                ?_, Or.inr ⟨u, rfl, by omega⟩⟩
              dsimp [delCount₂]; omega
      | some u =>
          have hu_props := hcur u rfl
          by_cases hd0 : remAllBCount u rem = 0
          · have hprot' : ProtectedSet₂ (insert u P) vis rem := by
              intro p hp
              rcases Finset.mem_insert.mp hp with hp_eq | hpP
              · rw [hp_eq]
                refine ⟨hu_props.2, fun w hmem ↦ ?_⟩
                have hpos : 0 < remAllBCount u rem :=
                  Finset.card_pos.mpr ⟨w, Finset.mem_filter.mpr ⟨Finset.mem_univ w, hmem⟩⟩
                omega
              · exact hprot p hpP
            have hdel_eq : delCount₂ P (some u) rem = delCount₂ (insert u P) none rem := by
              dsimp [delCount₂]
              rw [hd0, Finset.card_insert_of_notMem (a := u) hu_props.1, Nat.sub_zero, Nat.mul_add,
                Nat.mul_one, Nat.add_comm]
            have hP_lt : m - (insert u P).card ≤ k := by
              have hle : (insert u P).card ≤ m := by simpa using Finset.card_le_univ (insert u P)
              rw [Finset.card_insert_of_notMem (a := u) hu_props.1] at hle ⊢
              omega
            obtain ⟨P', cur', hval', hdel', hnorm'⟩ :=
              normalize₂_aux u₁ vis rem k (insert u P) none hP_lt
                ⟨hrem, hu₁, hprot', hbd, fun _ h ↦ by cases h⟩
            exact ⟨P', cur', hval', hdel_eq ▸ hdel', hnorm'⟩
          · exact ⟨P, some u, ⟨hrem, hu₁, hprot, hbd, hcur⟩, le_rfl, Or.inr ⟨u, rfl, by omega⟩⟩

private lemma sabotageBlockerVal_le_of_deg_le_one {V : Type*} [Fintype V] [DecidableEq V]
    {v : V} {vis : Finset V} {rem : Finset (Sym2 V)} (hne : rem.Nonempty)
    (hdeg : (Finset.univ.filter fun z : V ↦ z ≠ v ∧ s(v, z) ∈ rem).card ≤ 1) :
    sabotageBlockerVal v vis rem ≤ vis.card := by
  classical
  rw [sabotageBlockerVal_le_iff hne]
  let inc := Finset.univ.filter fun z : V ↦ z ≠ v ∧ s(v, z) ∈ rem
  rcases inc.eq_empty_or_nonempty with hemp | ⟨z₀, hz₀⟩
  · obtain ⟨e, he⟩ := hne
    refine ⟨e, he, ?_⟩
    rw [sabotageRunnerVal_eq_card_of_forall]
    intro z hzv hmem
    have : z ∈ inc := Finset.mem_filter.mpr ⟨Finset.mem_univ z, hzv, Finset.mem_of_mem_erase hmem⟩
    rw [hemp] at this
    exact Finset.notMem_empty z this
  · have hz₀_props : z₀ ≠ v ∧ s(v, z₀) ∈ rem := by simpa [inc] using hz₀
    refine ⟨s(v, z₀), hz₀_props.2, ?_⟩
    rw [sabotageRunnerVal_eq_card_of_forall]
    intro z hzv hmem
    have hz_inc : z ∈ inc :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ z, hzv, Finset.mem_of_mem_erase hmem⟩
    have hzeq : z = z₀ := Finset.card_le_one_iff.mp hdeg hz_inc hz₀
    exact (Finset.mem_erase.mp hmem).1 (hzeq ▸ rfl)

private lemma sabotageVal_boundTwo_aux {m n : ℕ} (hn : 3 ≤ n) (u₁ : Fin m) :
    ∀ k : ℕ,
      (∀ (v : Fin m ⊕ Fin n) (vis : Finset (Fin m ⊕ Fin n))
        (rem : Finset (Sym2 (Fin m ⊕ Fin n))) (P : Finset (Fin m)) (cur : Option (Fin m)),
        rem.card ≤ k → ValidState₂ u₁ P cur vis rem →
        (v.isRight → 1 + 2 * (visitedExtraA u₁ vis).card ≤ delCount₂ P cur rem) →
        (v.isLeft → 2 * (visitedExtraA u₁ vis).card ≤ delCount₂ P cur rem) →
        (∀ u : Fin m, cur = some u → ∀ w : Fin n, v = Sum.inr w → s(Sum.inl u, Sum.inr w) ∉ rem) →
        sabotageRunnerVal v vis rem ≤ m + n - (2 * m + 1) / (n + 2)) ∧
      (∀ (v : Fin m ⊕ Fin n) (vis : Finset (Fin m ⊕ Fin n))
        (rem : Finset (Sym2 (Fin m ⊕ Fin n))) (P : Finset (Fin m)) (cur : Option (Fin m)),
        rem.card ≤ k → ValidState₂ u₁ P cur vis rem →
        (v.isRight → 2 * (visitedExtraA u₁ vis).card ≤ delCount₂ P cur rem) →
        (v.isLeft → 2 * (visitedExtraA u₁ vis).card ≤ delCount₂ P cur rem + 1) →
        sabotageBlockerVal v vis rem ≤ m + n - (2 * m + 1) / (n + 2))
  | 0 => by
      refine ⟨fun v vis rem P cur hcard hval _ _ _ ↦ ?_, fun v vis rem P cur hcard hval _ _ ↦ ?_⟩
      · rw [Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hcard), sabotageRunnerVal_empty]
        exact vis_card_le_of_validState₂ hval
      · rw [Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hcard), sabotageBlockerVal_empty]
        exact vis_card_le_of_validState₂ hval
  | k + 1 => by
      classical
      let G := completeBipartiteGraph (Fin m) (Fin n)
      have hrunner : ∀ (v : Fin m ⊕ Fin n) (vis : Finset (Fin m ⊕ Fin n))
          (rem : Finset (Sym2 (Fin m ⊕ Fin n))) (P : Finset (Fin m)) (cur : Option (Fin m)),
          rem.card ≤ k + 1 → ValidState₂ u₁ P cur vis rem →
          (v.isRight → 1 + 2 * (visitedExtraA u₁ vis).card ≤ delCount₂ P cur rem) →
          (v.isLeft → 2 * (visitedExtraA u₁ vis).card ≤ delCount₂ P cur rem) →
          (∀ u : Fin m, cur = some u → ∀ w : Fin n, v = Sum.inr w →
            s(Sum.inl u, Sum.inr w) ∉ rem) →
          sabotageRunnerVal v vis rem ≤ m + n - (2 * m + 1) / (n + 2) := by
        intro v vis rem P cur hcard hval hR hL hno_cur
        rw [sabotageRunnerVal_le_iff]
        refine ⟨vis_card_le_of_validState₂ hval, fun y _ hmem ↦ ?_⟩
        have hlt : (rem.erase s(v, y)).card ≤ k := by
          have := Finset.card_erase_lt_of_mem hmem; omega
        have hadj : G.Adj v y := G.mem_edgeSet.mp (hval.1 _ hmem)
        have hprot_er : ProtectedSet₂ P (insert y vis) (rem.erase s(v, y)) := by
          intro p hp
          refine ⟨fun hmem_ins ↦ ?_,
            fun w hm' ↦ (hval.2.2.1 p hp).2 w (Finset.mem_of_mem_erase hm')⟩
          rcases Finset.mem_insert.mp hmem_ins with rfl | hpvis
          · rcases (completeBipartiteGraph_adj_iff _ _).mp hadj with
              ⟨_, _, _, hcon⟩ | ⟨w, _, hv_eq, _⟩
            · cases hcon
            · rw [hv_eq] at hmem
              exact (hval.2.2.1 p hp).2 w (Sym2.eq_swap ▸ hmem)
          · exact (hval.2.2.1 p hp).1 hpvis
        cases v with
        | inl a =>
            rcases (completeBipartiteGraph_adj_iff _ _).mp hadj with
              ⟨_, w, _, rfl⟩ | ⟨_, _, hcon, _⟩
            · have hvisA :
                  visitedExtraA u₁ (insert (Sum.inr w) vis) = visitedExtraA u₁ vis := by
                ext u; simp [visitedExtraA]
              have hval_er : ValidState₂ u₁ P cur (insert (Sum.inr w) vis)
                  (rem.erase s(Sum.inl a, Sum.inr w)) :=
                ⟨fun x hx ↦ hval.1 x (Finset.mem_of_mem_erase hx),
                  Finset.mem_insert_of_mem hval.2.1,
                  hprot_er, by rw [hvisA]; exact hval.2.2.2.1,
                  fun u hu ↦ ⟨(hval.2.2.2.2 u hu).1, by simp [(hval.2.2.2.2 u hu).2]⟩⟩
              have hdel_le := delCount₂_mono_rem P cur
                (Finset.erase_subset s(Sum.inl a, Sum.inr w) rem)
              exact (sabotageVal_boundTwo_aux hn u₁ k).2 (Sum.inr w) (insert (Sum.inr w) vis)
                (rem.erase s(Sum.inl a, Sum.inr w)) P cur hlt hval_er
                (fun _ ↦ by rw [hvisA]; exact (hL rfl).trans hdel_le)
                (fun h ↦ by cases h)
            · cases hcon
        | inr w =>
            rcases (completeBipartiteGraph_adj_iff _ _).mp hadj with
              ⟨_, _, hcon, _⟩ | ⟨_, a, _, rfl⟩
            · cases hcon
            · have hcur_er : ∀ u : Fin m, cur = some u →
                  u ∉ P ∧ Sum.inl u ∉ insert (Sum.inl a) vis := by
                intro u hu
                refine ⟨(hval.2.2.2.2 u hu).1, fun hmem_ins ↦ ?_⟩
                rcases Finset.mem_insert.mp hmem_ins with heq | huvis
                · have hau : u = a := Sum.inl.inj heq
                  exact hno_cur u hu w rfl (hau ▸ Sym2.eq_swap ▸ hmem)
                · exact (hval.2.2.2.2 u hu).2 huvis
              have hr_bound :
                  1 + (visitedExtraA u₁ (insert (Sum.inl a) vis)).card +
                    effProtectedCard P cur ≤ m :=
                card_partition_eff₂ (Finset.mem_insert_of_mem hval.2.1) hprot_er hcur_er
              have hvisA_le : (visitedExtraA u₁ (insert (Sum.inl a) vis)).card ≤
                  (visitedExtraA u₁ vis).card + 1 := by
                have hsub : visitedExtraA u₁ (insert (Sum.inl a) vis) ⊆
                    insert a (visitedExtraA u₁ vis) := fun u hu ↦ by
                  simp only [visitedExtraA, Finset.mem_filter, Finset.mem_univ, true_and,
                    Finset.mem_insert] at hu ⊢
                  rcases hu.2 with heq | hvis
                  · exact Or.inl (Sum.inl.inj heq)
                  · exact Or.inr ⟨hu.1, hvis⟩
                exact (Finset.card_le_card hsub).trans (Finset.card_insert_le _ _)
              have hrmax : 1 + (visitedExtraA u₁ (insert (Sum.inl a) vis)).card + n ≤
                  m + n - (2 * m + 1) / (n + 2) :=
                bound_step_of_one_add_two_mul_le hn hr_bound hvisA_le
                  ((hR rfl).trans (delCount₂_le_mul_effProtectedCard P cur rem))
              have hval_er : ValidState₂ u₁ P cur (insert (Sum.inl a) vis)
                  (rem.erase s(Sum.inr w, Sum.inl a)) :=
                ⟨fun x hx ↦ hval.1 x (Finset.mem_of_mem_erase hx),
                  Finset.mem_insert_of_mem hval.2.1,
                  hprot_er, hrmax, hcur_er⟩
              have hdel_er := delCount₂_mono_rem P cur
                (Finset.erase_subset s(Sum.inr w, Sum.inl a) rem)
              exact (sabotageVal_boundTwo_aux hn u₁ k).2 (Sum.inl a) (insert (Sum.inl a) vis)
                (rem.erase s(Sum.inr w, Sum.inl a)) P cur hlt hval_er
                (fun h ↦ by cases h)
                (fun _ ↦ by have := hR rfl; omega)
      refine ⟨hrunner, fun v vis rem P cur hcard hval hR hL ↦ ?_⟩
      rcases rem.eq_empty_or_nonempty with rfl | hne
      · rw [sabotageBlockerVal_empty]; exact vis_card_le_of_validState₂ hval
      · by_cases hdeg :
            (Finset.univ.filter fun z : Fin m ⊕ Fin n ↦ z ≠ v ∧ s(v, z) ∈ rem).card ≤ 1
        · exact (sabotageBlockerVal_le_of_deg_le_one hne hdeg).trans
            (vis_card_le_of_validState₂ hval)
        · obtain ⟨P', cur', hval', hdel', hnorm⟩ :=
            normalize₂_aux u₁ vis rem m P cur (Nat.sub_le m P.card) hval
          rcases hnorm with ⟨rfl, hemp⟩ | ⟨u, rfl, hd_pos⟩
          · exact (sabotageVal_le_of_availSet₂_empty u₁ (k + 1)).2 v vis rem P' hcard hval' hemp
          · rcases hval' with ⟨hrem', hu₁', hprot', hbd', hcur'⟩
            let filt := Finset.univ.filter fun w' : Fin n ↦ s(Sum.inl u, Sum.inr w') ∈ rem
            have hfilt_ne : filt.Nonempty := Finset.card_pos.mp hd_pos
            let w₀ := match v with
              | Sum.inr w => if s(Sum.inl u, Sum.inr w) ∈ rem then w else hfilt_ne.choose
              | Sum.inl _ => hfilt_ne.choose
            have hw₀_mem : w₀ ∈ filt := by
              cases v with
              | inl _ => exact hfilt_ne.choose_spec
              | inr w =>
                  dsimp [w₀]; split_ifs with hm
                  · exact Finset.mem_filter.mpr ⟨Finset.mem_univ w, hm⟩
                  · exact hfilt_ne.choose_spec
            let e := s(Sum.inl u, Sum.inr w₀)
            have he : e ∈ rem := (Finset.mem_filter.mp hw₀_mem).2
            have hlt : (rem.erase e).card ≤ k := by
              have := Finset.card_erase_lt_of_mem he; omega
            have hfilt_er :
                (Finset.univ.filter fun w' : Fin n ↦
                  s(Sum.inl u, Sum.inr w') ∈ rem.erase e) = filt.erase w₀ := by
              ext w'; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase,
                filt, e]
              constructor
              · rintro ⟨hne_e, hm'⟩; exact ⟨fun h ↦ hne_e (h ▸ rfl), hm'⟩
              · rintro ⟨hw'0, hm'⟩
                refine ⟨fun heq ↦ ?_, hm'⟩
                rcases Sym2.eq_iff.mp heq with ⟨_, h2⟩ | ⟨h1, _⟩
                · exact hw'0 (Sum.inr.inj h2)
                · cases h1
            have hd_er : remAllBCount u (rem.erase e) + 1 = remAllBCount u rem := by
              dsimp [remAllBCount]; rw [hfilt_er, Finset.card_erase_add_one hw₀_mem]
            have hd_le : remAllBCount u rem ≤ n := remAllBCount_le u rem
            have hdel_inc : delCount₂ P cur rem + 1 ≤ delCount₂ P' (some u) (rem.erase e) := by
              have h1 : delCount₂ P' (some u) (rem.erase e) = delCount₂ P' (some u) rem + 1 := by
                dsimp [delCount₂]; omega
              omega
            have hval_er : ValidState₂ u₁ P' (some u) vis (rem.erase e) :=
              ⟨fun x hx ↦ hrem' x (Finset.mem_of_mem_erase hx), hu₁',
                fun p hp ↦ ⟨(hprot' p hp).1,
                  fun w hm' ↦ (hprot' p hp).2 w (Finset.mem_of_mem_erase hm')⟩,
                hbd', hcur'⟩
            have hno_er : ∀ u' : Fin m, some u = some u' → ∀ w : Fin n, v = Sum.inr w →
                s(Sum.inl u', Sum.inr w) ∉ rem.erase e := by
              rintro u' hu' w rfl hmem'
              obtain rfl := Option.some.inj hu'
              dsimp [e, w₀] at hmem'
              split_ifs at hmem' with hm
              · exact (Finset.mem_erase.mp hmem').1 rfl
              · exact hm (Finset.mem_of_mem_erase hmem')
            exact (sabotageBlockerVal_le_of_mem he).trans
              (hrunner v vis (rem.erase e) P' (some u) (hlt.trans (Nat.le_succ k)) hval_er
                (fun hvR ↦ by have := hR hvR; omega)
                (fun hvL ↦ by have := hL hvL; omega)
                hno_er)

/-- **Theorem `\label{thm:complete_bipartite_new}` (case $m \ge n \ge 3$)**:
$\mathrm{sab}(K_{m,n}) \le m + n - \lfloor (2m + 1) / (n + 2) \rfloor$. -/
theorem sabotageNumber_completeBipartiteGraph_le_two {m n : ℕ} (hmn : n ≤ m) (hn : 3 ≤ n) :
    sabotageNumber (completeBipartiteGraph (Fin m) (Fin n)) ≤
      m + n - (2 * m + 1) / (n + 2) := by
  classical
  have hm : 3 ≤ m := hn.trans hmn
  rw [sabotageNumber_le_iff_of_edgeSet_nonempty
    (completeBipartiteGraph_edgeSet_nonempty (by omega) (by omega))]
  intro x y hadj
  have hk_lt : (2 * m + 1) / (n + 2) ≤ m - 1 := by
    have hlt : (2 * m + 1) / (n + 2) < m := by
      rw [Nat.div_lt_iff_lt_mul (by omega), Nat.mul_comm m (n + 2), Nat.add_mul,
        Nat.mul_comm 2 m]
      have hnm : 3 * 3 ≤ n * m := Nat.mul_le_mul hn hm
      omega
    omega
  have hstart : ∀ (u₁ : Fin m) (v₁ : Fin n) (v : Fin m ⊕ Fin n),
      v ∈ ({Sum.inl u₁, Sum.inr v₁} : Finset (Fin m ⊕ Fin n)) →
      sabotageBlockerVal v {Sum.inl u₁, Sum.inr v₁}
        ((completeBipartiteGraph (Fin m) (Fin n)).edgeFinset.erase s(Sum.inl u₁, Sum.inr v₁)) ≤
        m + n - (2 * m + 1) / (n + 2) := by
    intro u₁ v₁ v hv
    have hvisA0 : visitedExtraA u₁ {Sum.inl u₁, Sum.inr v₁} = ∅ := by
      ext u; simp [visitedExtraA]
    have hval0 : ValidState₂ u₁ ∅ none {Sum.inl u₁, Sum.inr v₁}
        ((completeBipartiteGraph (Fin m) (Fin n)).edgeFinset.erase s(Sum.inl u₁, Sum.inr v₁)) := by
      refine ⟨fun e he ↦ mem_edgeFinset.mp (Finset.mem_of_mem_erase he), by simp,
        fun p hp ↦ (Finset.notMem_empty p hp).elim, ?_, fun _ h ↦ by cases h⟩
      rw [hvisA0, Finset.card_empty]
      omega
    exact (sabotageVal_boundTwo_aux hn u₁ _).2 v {Sum.inl u₁, Sum.inr v₁}
      ((completeBipartiteGraph (Fin m) (Fin n)).edgeFinset.erase s(Sum.inl u₁, Sum.inr v₁))
      ∅ none le_rfl hval0
      (fun _ ↦ by simp [hvisA0, delCount₂])
      (fun _ ↦ by simp [hvisA0, delCount₂])
  rcases (completeBipartiteGraph_adj_iff x y).mp hadj with ⟨u₁, v₁, rfl, rfl⟩ | ⟨v₁, u₁, rfl, rfl⟩
  · exact hstart u₁ v₁ (Sum.inr v₁) (by simp)
  · have hpair : ({Sum.inr v₁, Sum.inl u₁} : Finset (Fin m ⊕ Fin n)) = {Sum.inl u₁, Sum.inr v₁} :=
      Finset.pair_comm _ _
    have hedge : s(Sum.inr v₁, Sum.inl u₁) = s(Sum.inl u₁, Sum.inr v₁) := Sym2.eq_swap
    rw [hpair, hedge]
    exact hstart u₁ v₁ (Sum.inl u₁) (by simp)

end ExactTwoAndBoundTwo

/-! ### Combined Upper Bound -/

section CombinedBound

/-- **Corollary `\label{cor:complete_bipartite_both}`**: for $m \ge n \ge 2$,
$\mathrm{sab}(K_{m,n}) \le m + n - \max\{\lceil (m - 1) / n \rceil + 1,\,
\lfloor (2m + 1) / (n + 2) \rfloor\}$. -/
theorem sabotageNumber_completeBipartiteGraph_le {m n : ℕ} (hmn : n ≤ m) (hn : 2 ≤ n) :
    sabotageNumber (completeBipartiteGraph (Fin m) (Fin n)) ≤
      m + n - max (ceilDiv (m - 1) n + 1) ((2 * m + 1) / (n + 2)) := by
  by_cases hn2 : n = 2
  · subst hn2
    rw [sabotageNumber_completeBipartiteGraph_two hmn]
    split_ifs with hm2
    · subst hm2
      have hc : ceilDiv (2 - 1) 2 + 1 = 2 := by decide
      have hf : (2 * 2 + 1) / (2 + 2) = 1 := by decide
      omega
    · have hm3 : 3 ≤ m := by omega
      have h1 : ceilDiv (m - 1) 2 + 1 ≤ m - 1 := by
        simp only [Nat.ceilDiv_eq_add_pred_div]
        omega
      have h2 : (2 * m + 1) / (2 + 2) ≤ m - 1 := by
        have hlt : (2 * m + 1) / (2 + 2) < m := by
          rw [Nat.div_lt_iff_lt_mul (by omega)]
          omega
        omega
      omega
  · have hn3 : 3 ≤ n := by omega
    have hb1 := sabotageNumber_completeBipartiteGraph_le_one hmn hn
    have hb2 := sabotageNumber_completeBipartiteGraph_le_two hmn hn3
    omega

end CombinedBound

end Papers.arxiv_2606_27120
