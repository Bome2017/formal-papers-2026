module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Weichan Liu, Bjarne Schülke, Xin Zhang,
   "Bootstrap percolation of extension hypergraphs", arXiv:2604.04607 (v1),
   https://arxiv.org/abs/2604.04607v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2604_04607.GoodVertices

import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Bootstrap Percolation of Extension Hypergraphs: Completing Good Clique Pairs

Completes the proof of `Lemma 3.5` (`lem_good_add_six`): given cross-pair edges `{w_i, w_j} ∪ u`
between good vertex sets `W_1, ..., W_t`, every `k`-set `{a, b} ∪ u` enters `H_{m + 4}`, whence
`H_{m + 6}` (via `H_{m + 4}` already containing all `k`-edges) stabilizes by step `m + 6`.

## Main declarations

* `Papers.arxiv_2604_04607.lem_good_add_six`: if `s ≤ #goodVertices` under the hierarchy
  hypotheses, then `runningTime (kExtension G k hk) H ≤ m + 6`.

## Source correspondence

- `main.tex` (`arXiv:2604.04607v1`):
  - Section 3, Lemma 3.5 (`lem:good+6`), second half (`K_t^{(2)-}` completion to `H_{m+6}`):
    `lem_good_add_six`.

## Formalization Notes

None.
-/

public section

open TauCeti Finset

namespace Papers.arxiv_2604_04607

section CliqueCompletion

private lemma not_both_endpoints_of_ne {U : Type*} [DecidableEq U] {G : SimpleGraph U}
    [Fintype G.edgeSet] {e₀ e : ↥G.edgeFinset} {u₀ v₀ : U} (huv₀ : u₀ ≠ v₀)
    (he₀ : e₀.1.toFinset = {u₀, v₀}) (hne : e ≠ e₀) : ¬ (u₀ ∈ e.1 ∧ v₀ ∈ e.1) := by
  rintro ⟨hu, hv⟩
  apply hne
  apply edge_inj_of_toFinset_eq
  obtain ⟨a', b', ha'b', he'⟩ := edge_toFinset_eq_two e
  have hu' : u₀ ∈ ({a', b'} : Finset U) := he' ▸ Sym2.mem_toFinset.mpr hu
  have hv' : v₀ ∈ ({a', b'} : Finset U) := he' ▸ Sym2.mem_toFinset.mpr hv
  rw [he₀, he']
  exact (Finset.eq_of_subset_of_card_le
    (Finset.insert_subset_iff.mpr ⟨hu', Finset.singleton_subset_iff.mpr hv'⟩)
    (by rw [Finset.card_pair ha'b', Finset.card_pair huv₀])).symm

private noncomputable def otherEndpoint {U : Type*} [DecidableEq U] {G : SimpleGraph U}
    [Fintype G.edgeSet] (e : ↥G.edgeFinset) (p : U) : U := by
  classical
  exact if hp : p ∈ e.1 then (exists_other_endpoint e hp).choose else p

private lemma otherEndpoint_spec {U : Type*} [DecidableEq U] {G : SimpleGraph U}
    [Fintype G.edgeSet] {e : ↥G.edgeFinset} {p : U} (hp : p ∈ e.1) :
    otherEndpoint e p ≠ p ∧ e.1.toFinset = {p, otherEndpoint e p} := by
  classical
  simp only [otherEndpoint, hp, ↓reduceDIte]
  exact (exists_other_endpoint e hp).choose_spec

private lemma otherEndpoint_ne_base {U : Type*} [DecidableEq U] {G : SimpleGraph U}
    [Fintype G.edgeSet] {e₀ e : ↥G.edgeFinset} {u₀ v₀ p : U} (huv₀ : u₀ ≠ v₀)
    (he₀ : e₀.1.toFinset = {u₀, v₀}) (hne : e ≠ e₀) (hp : p = u₀ ∨ p = v₀)
    (hpe : p ∈ e.1) : otherEndpoint e p ≠ u₀ ∧ otherEndpoint e p ≠ v₀ := by
  obtain ⟨hqp, hqe⟩ := otherEndpoint_spec hpe
  rcases hp with rfl | rfl
  · refine ⟨hqp, fun h ↦ not_both_endpoints_of_ne huv₀ he₀ hne ⟨hpe, ?_⟩⟩
    rw [← Sym2.mem_toFinset, hqe, h]
    simp
  · refine ⟨fun h ↦ not_both_endpoints_of_ne huv₀ he₀ hne ⟨?_, hpe⟩, hqp⟩
    rw [← Sym2.mem_toFinset, hqe, h]
    simp

private lemma pair_union_insert_comm {V : Type*} [DecidableEq V] (a w₀ w₁ : V) (s : Finset V) :
    {a, w₀} ∪ insert w₁ s = {w₀, w₁} ∪ insert a s := by
  ext v; simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]; tauto

private def finSubTwoVal {U : Type*} {t : ℕ} (σ : U ≃ Fin t) (ht2 : 2 ≤ t) {u₀ v₀ x : U}
    (hσu : σ u₀ = ⟨t - 2, by omega⟩) (hσv : σ v₀ = ⟨t - 1, by omega⟩)
    (hxu : x ≠ u₀) (hxv : x ≠ v₀) : Fin (t - 2) :=
  ⟨(σ x).1, by
    have ha' : (σ x).1 ≠ t - 2 := fun h ↦
      hxu (σ.injective (Fin.ext (h.trans (congrArg Fin.val hσu).symm)))
    have hb' : (σ x).1 ≠ t - 1 := fun h ↦
      hxv (σ.injective (Fin.ext (h.trans (congrArg Fin.val hσv).symm)))
    have hlt : (σ x).1 < t := (σ x).2
    omega⟩

private lemma finSubTwoVal_val {U : Type*} {t : ℕ} (σ : U ≃ Fin t) (ht2 : 2 ≤ t) {u₀ v₀ x : U}
    (hσu : σ u₀ = ⟨t - 2, by omega⟩) (hσv : σ v₀ = ⟨t - 1, by omega⟩)
    (hxu : x ≠ u₀) (hxv : x ≠ v₀) :
    (finSubTwoVal σ ht2 hσu hσv hxu hxv).1 = (σ x).1 := rfl

private lemma finSubTwoVal_inj {U : Type*} {t : ℕ} (σ : U ≃ Fin t) {ht2 : 2 ≤ t} {u₀ v₀ x y : U}
    {hσu : σ u₀ = ⟨t - 2, by omega⟩} {hσv : σ v₀ = ⟨t - 1, by omega⟩}
    {hxu : x ≠ u₀} {hxv : x ≠ v₀} {hyu : y ≠ u₀} {hyv : y ≠ v₀}
    (h : finSubTwoVal σ ht2 hσu hσv hxu hxv = finSubTwoVal σ ht2 hσu hσv hyu hyv) :
    x = y :=
  σ.injective (Fin.ext (by simpa [finSubTwoVal] using congrArg Fin.val h))

private lemma complete_pair_core {U V : Type*} [DecidableEq U] [Fintype U] [DecidableEq V]
    [Fintype V] {G : SimpleGraph U} [Fintype G.edgeSet] {k : ℕ} (hk : 3 ≤ k)
    (H₃ : UniformHypergraph k V)
    (hn : 3 * Fintype.card U + (Fintype.card U).choose 2 * (k - 2) + k ≤ Fintype.card V)
    (W : Fin (Fintype.card U) → Finset V)
    (hW_disj : (Set.univ : Set (Fin (Fintype.card U))).PairwiseDisjoint W)
    (hpair : ∀ {i j : Fin (Fintype.card U)}, i ≠ j → ∀ {w_i w_j : V},
      w_i ∈ W i → w_j ∈ W j → ∀ {u : Finset V}, #u = k - 2 → Disjoint u {w_i, w_j} →
      {w_i, w_j} ∪ u ∈ H₃.edges)
    {a b : V} (hab_ne : a ≠ b) {u : Finset V} (hu_card : #u = k - 2)
    (hu_disj : Disjoint u {a, b})
    (e₀ : ↥G.edgeFinset) {u₀ v₀ : U} (huv₀ : u₀ ≠ v₀) (he₀_eq : e₀.1.toFinset = {u₀, v₀})
    (ht2 : 2 ≤ Fintype.card U)
    (σ : U ≃ Fin (Fintype.card U))
    (hσu : σ u₀ = ⟨Fintype.card U - 2, by omega⟩)
    (hσv : σ v₀ = ⟨Fintype.card U - 1, by omega⟩)
    (w : Fin (Fintype.card U - 2) → V)
    (hw_spec : ∀ r : Fin (Fintype.card U - 2),
      w r ∈ W ⟨r.1, by omega⟩ ∧ w r ∉ ({a, b} ∪ u))
    (hw_inj : Function.Injective w)
    (w1 : Fin (Fintype.card U - 2) → V)
    (hw1_spec : ∀ r : Fin (Fintype.card U - 2),
      w1 r ∈ W ⟨Fintype.card U - 2, by omega⟩ ∧ w1 r ∉ ({a, b} ∪ u))
    (hw1_inj : Function.Injective w1)
    (w2 : Fin (Fintype.card U - 2) → V)
    (hw2_spec : ∀ r : Fin (Fintype.card U - 2),
      w2 r ∈ W ⟨Fintype.card U - 1, by omega⟩ ∧ w2 r ∉ ({a, b} ∪ u))
    (hw2_inj : Function.Injective w2) :
    {a, b} ∪ u ∈ (bootstrapStep (kExtension G k (Nat.le_of_succ_le hk)) H₃).edges := by
  classical
  let t := Fintype.card U
  let hk2 : 2 ≤ k := Nat.le_of_succ_le hk
  let i_a : Fin t := ⟨t - 2, by omega⟩
  let i_b : Fin t := ⟨t - 1, by omega⟩
  have hiab : i_a ≠ i_b := Fin.ne_of_val_ne (by dsimp [i_a, i_b]; omega)
  by_cases h_already : {a, b} ∪ u ∈ H₃.edges
  · exact edges_subset_bootstrapStep (kExtension G k hk2) H₃ h_already
  · let π : U → V := fun x ↦
      if h1 : σ x = i_a then a else if h2 : σ x = i_b then b
      else w ⟨(σ x).1, by
        have ha' : (σ x).1 ≠ t - 2 := fun h ↦ h1 (Fin.ext h)
        have hb' : (σ x).1 ≠ t - 1 := fun h ↦ h2 (Fin.ext h)
        have hlt : (σ x).1 < t := (σ x).2
        omega⟩
    have hπ_val_a : ∀ {x : U}, σ x = i_a → π x = a := fun hx ↦ by
      dsimp only [π]; exact dite_eq_left hx
    have hπ_val_b : ∀ {x : U}, σ x = i_b → π x = b := fun {x} hx ↦ by
      have hne : σ x ≠ i_a := hx ▸ hiab.symm
      dsimp only [π]; rw [dite_eq_right hne, dite_eq_left hx]
    have hπ_val_w : ∀ {x : U} (hxu : x ≠ u₀) (hxv : x ≠ v₀),
        π x = w (finSubTwoVal σ ht2 hσu hσv hxu hxv) := fun {x} hxu hxv ↦ by
      have h1 : σ x ≠ i_a := fun h ↦ hxu (σ.injective (h.trans hσu.symm))
      have h2 : σ x ≠ i_b := fun h ↦ hxv (σ.injective (h.trans hσv.symm))
      dsimp only [π, finSubTwoVal]; rw [dite_eq_right h1, dite_eq_right h2]
    have hπ_u₀ : π u₀ = a := hπ_val_a hσu
    have hπ_v₀ : π v₀ = b := hπ_val_b hσv
    have hπ_other : ∀ {x : U}, x ≠ u₀ → x ≠ v₀ →
        ∃ r : Fin (t - 2), π x = w r ∧ r.1 = (σ x).1 := fun {x} hxu hxv ↦
      ⟨finSubTwoVal σ ht2 hσu hσv hxu hxv, hπ_val_w hxu hxv, rfl⟩
    have hπ_mem_W : ∀ {x : U}, x ≠ u₀ → x ≠ v₀ →
        ∃ i : Fin t, i ≠ i_a ∧ i ≠ i_b ∧ π x ∈ W i := fun hxu hxv ↦ by
      obtain ⟨r, hr, _⟩ := hπ_other hxu hxv
      exact ⟨⟨r.1, by omega⟩, Fin.ne_of_val_ne (by dsimp [i_a]; omega),
        Fin.ne_of_val_ne (by dsimp [i_b]; omega), hr ▸ (hw_spec r).1⟩
    have hπ_inj : Function.Injective π := fun x₁ x₂ h ↦ by
      by_cases hx1u : x₁ = u₀ <;> by_cases hx2u : x₂ = u₀
      · exact hx1u.trans hx2u.symm
      · rw [hx1u, hπ_u₀] at h
        by_cases hx2v : x₂ = v₀
        · rw [hx2v, hπ_v₀] at h
          exact (hab_ne h).elim
        · rw [hπ_val_w hx2u hx2v] at h
          have hbad := (hw_spec (finSubTwoVal σ ht2 hσu hσv hx2u hx2v)).2
          rw [← h] at hbad
          exact (hbad (Finset.mem_union_left u (Finset.mem_insert_self a _))).elim
      · rw [hx2u, hπ_u₀] at h
        by_cases hx1v : x₁ = v₀
        · rw [hx1v, hπ_v₀] at h
          exact (hab_ne h.symm).elim
        · rw [hπ_val_w hx1u hx1v] at h
          have hbad := (hw_spec (finSubTwoVal σ ht2 hσu hσv hx1u hx1v)).2
          rw [h] at hbad
          exact (hbad (Finset.mem_union_left u (Finset.mem_insert_self a _))).elim
      · by_cases hx1v : x₁ = v₀ <;> by_cases hx2v : x₂ = v₀
        · exact hx1v.trans hx2v.symm
        · rw [hx1v, hπ_v₀, hπ_val_w hx2u hx2v] at h
          have hbad := (hw_spec (finSubTwoVal σ ht2 hσu hσv hx2u hx2v)).2
          rw [← h] at hbad
          exact (hbad (Finset.mem_union_left u
            (Finset.mem_insert_of_mem (Finset.mem_singleton_self b)))).elim
        · rw [hx2v, hπ_v₀, hπ_val_w hx1u hx1v] at h
          have hbad := (hw_spec (finSubTwoVal σ ht2 hσu hσv hx1u hx1v)).2
          rw [h] at hbad
          exact (hbad (Finset.mem_union_left u
            (Finset.mem_insert_of_mem (Finset.mem_singleton_self b)))).elim
        · rw [hπ_val_w hx1u hx1v, hπ_val_w hx2u hx2v] at h
          exact finSubTwoVal_inj σ (hw_inj h)
    let B₀ : Finset V := ({a, b} ∪ u) ∪ Finset.univ.image w ∪ Finset.univ.image w1 ∪
      Finset.univ.image w2
    have hB₀_card : #B₀ ≤ 3 * t + k := by
      have hc_abu : #({a, b} ∪ u) ≤ k := by
        have hcu := Finset.card_union_le ({a, b} : Finset V) u
        have hcp : #({a, b} : Finset V) ≤ 2 := Finset.card_le_two
        omega
      have hc_w : #(Finset.univ.image w) ≤ t - 2 := (Finset.card_image_le).trans (by simp [t])
      have hc_w1 : #(Finset.univ.image w1) ≤ t - 2 := (Finset.card_image_le).trans (by simp [t])
      have hc_w2 : #(Finset.univ.image w2) ≤ t - 2 := (Finset.card_image_le).trans (by simp [t])
      have hu1 := Finset.card_union_le ({a, b} ∪ u) (Finset.univ.image w)
      have hu2 := Finset.card_union_le (({a, b} ∪ u) ∪ Finset.univ.image w) (Finset.univ.image w1)
      have hu3 := Finset.card_union_le
        ((({a, b} ∪ u) ∪ Finset.univ.image w) ∪ Finset.univ.image w1) (Finset.univ.image w2)
      dsimp only [B₀]
      omega
    let I_rem : Finset ↥G.edgeFinset := Finset.univ.erase e₀
    let sz : ↥G.edgeFinset → ℕ := fun e ↦ if u₀ ∈ e.1 ∨ v₀ ∈ e.1 then k - 3 else k - 2
    have hsum_rem : ∑ e ∈ I_rem, sz e ≤ #(Finset.univ \ B₀) := by
      have hle_sum : ∑ e ∈ I_rem, sz e ≤ #G.edgeFinset * (k - 2) := by
        have hI_le : #I_rem ≤ #G.edgeFinset := by
          calc #I_rem ≤ #(Finset.univ : Finset ↥G.edgeFinset) :=
                Finset.card_le_card (Finset.erase_subset _ _)
            _ = #G.edgeFinset := by simp
        calc ∑ e ∈ I_rem, sz e ≤ ∑ _e ∈ I_rem, (k - 2) :=
              Finset.sum_le_sum fun e _ ↦ by dsimp [sz]; split_ifs <;> omega
          _ = #I_rem * (k - 2) := by rw [Finset.sum_const, smul_eq_mul]
          _ ≤ #G.edgeFinset * (k - 2) := Nat.mul_le_mul_right _ hI_le
      have hG_choose := Nat.mul_le_mul_right (k - 2) (card_edgeFinset_le_choose_two G)
      have h_diff : #(Finset.univ \ B₀) = Fintype.card V - #B₀ := by
        rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ]
      omega
    obtain ⟨z, hz_mem, hz_disj⟩ := exists_pairwiseDisjoint_finsets (Finset.univ \ B₀) I_rem sz
      hsum_rem
    let rOf : ∀ (e : ↥G.edgeFinset) (p : U),
        e ≠ e₀ → (p = u₀ ∨ p = v₀) → p ∈ e.1 → Fin (t - 2) := fun e p hne hp hpe ↦
      have hne' := otherEndpoint_ne_base huv₀ he₀_eq hne hp hpe
      finSubTwoVal σ ht2 hσu hσv hne'.1 hne'.2
    let extVert : ↥G.edgeFinset → Finset V := fun e ↦
      if he0 : e = e₀ then ∅
      else if hu : u₀ ∈ e.1 then {w1 (rOf e u₀ he0 (Or.inl rfl) hu)}
      else if hv : v₀ ∈ e.1 then {w2 (rOf e v₀ he0 (Or.inr rfl) hv)}
      else ∅
    have hext_B₀ : ∀ e, extVert e ⊆ B₀ := fun e v hv ↦ by
      by_cases he0 : e = e₀
      · simp [extVert, he0] at hv
      · by_cases hu : u₀ ∈ e.1
        · simp only [extVert, he0, ↓reduceDIte, hu, Finset.mem_singleton] at hv
          rw [hv]; exact Finset.mem_union_left _
            (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ _)))
        · by_cases hv' : v₀ ∈ e.1
          · simp only [extVert, he0, ↓reduceDIte, hu, hv', Finset.mem_singleton] at hv
            rw [hv]; exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ _))
          · simp [extVert, he0, hu, hv'] at hv
    have hext_not_abu : ∀ e, Disjoint (extVert e) ({a, b} ∪ u) := fun e ↦ by
      rw [Finset.disjoint_left]
      intro v hv h_abu
      by_cases he0 : e = e₀
      · simp [extVert, he0] at hv
      · by_cases hu : u₀ ∈ e.1
        · simp only [extVert, he0, ↓reduceDIte, hu, Finset.mem_singleton] at hv
          exact (hw1_spec _).2 (hv ▸ h_abu)
        · by_cases hv' : v₀ ∈ e.1
          · simp only [extVert, he0, ↓reduceDIte, hu, hv', Finset.mem_singleton] at hv
            exact (hw2_spec _).2 (hv ▸ h_abu)
          · simp [extVert, he0, hu, hv'] at hv
    have hext_disj_center : ∀ e, Disjoint (extVert e) (Finset.univ.image π) := fun e ↦ by
      rw [Finset.disjoint_left]
      intro x hx hxπ
      rcases Finset.mem_image.mp hxπ with ⟨p, _, rfl⟩
      by_cases hpu : p = u₀
      · have hpa : π p = a := by rw [hpu, hπ_u₀]
        refine Finset.disjoint_left.mp (hext_not_abu e) hx (Finset.mem_union_left _ ?_)
        rw [hpa]; exact Finset.mem_insert_self a _
      · by_cases hpv : p = v₀
        · have hpb : π p = b := by rw [hpv, hπ_v₀]
          refine Finset.disjoint_left.mp (hext_not_abu e) hx (Finset.mem_union_left _ ?_)
          rw [hpb]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self b)
        · obtain ⟨ip, hip_a, hip_b, hip_W⟩ := hπ_mem_W hpu hpv
          by_cases he0 : e = e₀
          · simp [extVert, he0] at hx
          · by_cases hu : u₀ ∈ e.1
            · simp only [extVert, he0, ↓reduceDIte, hu, Finset.mem_singleton] at hx
              exact Finset.disjoint_left.mp (hW_disj (Set.mem_univ _) (Set.mem_univ _) hip_a.symm)
                (hx ▸ (hw1_spec _).1) hip_W
            · by_cases hv : v₀ ∈ e.1
              · simp only [extVert, he0, ↓reduceDIte, hu, hv, Finset.mem_singleton] at hx
                exact Finset.disjoint_left.mp
                  (hW_disj (Set.mem_univ _) (Set.mem_univ _) hip_b.symm)
                  (hx ▸ (hw2_spec _).1) hip_W
              · simp [extVert, he0, hu, hv] at hx
    have hext_pair_disj : (I_rem : Set ↥G.edgeFinset).PairwiseDisjoint extVert := by
      intro e₁ he1 e₂ he2 hne
      have he1' : e₁ ≠ e₀ := (Finset.mem_erase.mp he1).1
      have he2' : e₂ ≠ e₀ := (Finset.mem_erase.mp he2).1
      rw [Function.onFun, Finset.disjoint_left]
      intro x hx₁ hx₂
      by_cases hu1 : u₀ ∈ e₁.1 <;> by_cases hu2 : u₀ ∈ e₂.1
      · simp only [extVert, he1', he2', ↓reduceDIte, hu1, hu2, Finset.mem_singleton] at hx₁ hx₂
        have hq : otherEndpoint e₁ u₀ = otherEndpoint e₂ u₀ :=
          finSubTwoVal_inj σ (hw1_inj (hx₁.symm.trans hx₂))
        exact hne (edge_inj_of_toFinset_eq (by
          rw [(otherEndpoint_spec hu1).2, (otherEndpoint_spec hu2).2, hq]))
      · by_cases hv2 : v₀ ∈ e₂.1
        · simp only [extVert, he1', he2', ↓reduceDIte, hu1, hu2, hv2,
            Finset.mem_singleton] at hx₁ hx₂
          exact Finset.disjoint_left.mp (hW_disj (Set.mem_univ _) (Set.mem_univ _) hiab)
            (hx₁ ▸ (hw1_spec _).1) (hx₂ ▸ (hw2_spec _).1)
        · simp [extVert, he2', hu2, hv2] at hx₂
      · by_cases hv1 : v₀ ∈ e₁.1
        · simp only [extVert, he1', he2', ↓reduceDIte, hu1, hu2, hv1,
            Finset.mem_singleton] at hx₁ hx₂
          exact Finset.disjoint_left.mp (hW_disj (Set.mem_univ _) (Set.mem_univ _) hiab)
            (hx₂ ▸ (hw1_spec _).1) (hx₁ ▸ (hw2_spec _).1)
        · simp [extVert, he1', hu1, hv1] at hx₁
      · by_cases hv1 : v₀ ∈ e₁.1 <;> by_cases hv2 : v₀ ∈ e₂.1
        · simp only [extVert, he1', he2', ↓reduceDIte, hu1, hu2, hv1, hv2,
            Finset.mem_singleton] at hx₁ hx₂
          have hq : otherEndpoint e₁ v₀ = otherEndpoint e₂ v₀ :=
            finSubTwoVal_inj σ (hw2_inj (hx₁.symm.trans hx₂))
          exact hne (edge_inj_of_toFinset_eq (by
            rw [(otherEndpoint_spec hv1).2, (otherEndpoint_spec hv2).2, hq]))
        · simp [extVert, he2', hu2, hv2] at hx₂
        · simp [extVert, he1', hu1, hv1] at hx₁
        · simp [extVert, he1', hu1, hv1] at hx₁
    let y : ↥G.edgeFinset → Finset V := fun e ↦ if e = e₀ then u else extVert e ∪ z e
    have hy_card : ∀ e : ↥G.edgeFinset, #(y e) = k - 2 := fun e ↦ by
      by_cases he0 : e = e₀
      · simp [y, he0, hu_card]
      · have heI : e ∈ I_rem := Finset.mem_erase.mpr ⟨he0, Finset.mem_univ e⟩
        have hdisj_ez : Disjoint (extVert e) (z e) := Finset.disjoint_left.mpr fun v hv hzv ↦
          (Finset.mem_sdiff.mp ((hz_mem e heI).1 hzv)).2 (hext_B₀ e hv)
        rw [show y e = extVert e ∪ z e by simp [y, he0],
          Finset.card_union_of_disjoint hdisj_ez, (hz_mem e heI).2]
        by_cases hu : u₀ ∈ e.1
        · simp only [extVert, he0, ↓reduceDIte, hu, Finset.card_singleton, sz, true_or, ↓reduceIte]
          omega
        · by_cases hv : v₀ ∈ e.1
          · simp only [extVert, he0, ↓reduceDIte, hu, hv, Finset.card_singleton, sz, or_true,
              ↓reduceIte]
            omega
          · simp [extVert, he0, hu, hv, sz]
    have hy_disj_center : ∀ e : ↥G.edgeFinset, Disjoint (y e) (Finset.univ.image π) := fun e ↦ by
      by_cases he0 : e = e₀
      · simp only [y, he0, ↓reduceIte, Finset.disjoint_left]
        intro x hxu hxπ
        rcases Finset.mem_image.mp hxπ with ⟨p, _, rfl⟩
        by_cases hpu : p = u₀
        · have hpa : π p = a := by rw [hpu, hπ_u₀]
          exact Finset.disjoint_left.mp hu_disj (hpa ▸ hxu) (Finset.mem_insert_self a _)
        · by_cases hpv : p = v₀
          · have hpb : π p = b := by rw [hpv, hπ_v₀]
            exact Finset.disjoint_left.mp hu_disj (hpb ▸ hxu)
              (Finset.mem_insert_of_mem (Finset.mem_singleton_self b))
          · obtain ⟨rp, hrp, _⟩ := hπ_other hpu hpv
            exact (hw_spec rp).2 (hrp ▸ Finset.mem_union_right _ hxu)
      · have heI : e ∈ I_rem := Finset.mem_erase.mpr ⟨he0, Finset.mem_univ e⟩
        have hz_center : Disjoint (z e) (Finset.univ.image π) := by
          rw [Finset.disjoint_left]
          intro x hxz hxπ
          rcases Finset.mem_image.mp hxπ with ⟨p, _, rfl⟩
          have hπB : π p ∈ B₀ := by
            by_cases hpu : p = u₀
            · rw [hpu, hπ_u₀]
              exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
                (Finset.mem_union_left _ (Finset.mem_insert_self a _))))
            · by_cases hpv : p = v₀
              · rw [hpv, hπ_v₀]
                exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
                  (Finset.mem_union_left _
                    (Finset.mem_insert_of_mem (Finset.mem_singleton_self b)))))
              · obtain ⟨rp, hrp, _⟩ := hπ_other hpu hpv
                rw [hrp]
                exact Finset.mem_union_left _ (Finset.mem_union_left _
                  (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ rp))))
          exact (Finset.mem_sdiff.mp ((hz_mem e heI).1 hxz)).2 hπB
        rw [show y e = extVert e ∪ z e by simp [y, he0]]
        exact Finset.disjoint_union_left.mpr ⟨hext_disj_center e, hz_center⟩
    have hy_disj : (Set.univ : Set ↥G.edgeFinset).PairwiseDisjoint y := fun e₁ _ e₂ _ hne ↦ by
      have hu_B : ∀ v ∈ u, v ∈ B₀ := fun v hv ↦ Finset.mem_union_left _
        (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ hv)))
      have hz_disj_u : ∀ e ≠ e₀, Disjoint (z e) u := fun e he ↦
        Finset.disjoint_left.mpr fun v hzv hvu ↦
          (Finset.mem_sdiff.mp ((hz_mem e (Finset.mem_erase.mpr ⟨he, Finset.mem_univ _⟩)).1
            hzv)).2 (hu_B v hvu)
      have hz_disj_ext : ∀ e₁ e₂, e₁ ≠ e₀ → Disjoint (extVert e₂) (z e₁) :=
        fun e₁ e₂ he1 ↦ Finset.disjoint_left.mpr fun v hv hzv ↦
          (Finset.mem_sdiff.mp ((hz_mem e₁ (Finset.mem_erase.mpr ⟨he1, Finset.mem_univ _⟩)).1
            hzv)).2 (hext_B₀ e₂ hv)
      by_cases he1 : e₁ = e₀
      · have he2 : e₂ ≠ e₀ := he1 ▸ hne.symm
        rw [Function.onFun, show y e₁ = u by simp [y, he1],
          show y e₂ = extVert e₂ ∪ z e₂ by simp [y, he2]]
        exact Finset.disjoint_union_right.mpr
          ⟨(hext_not_abu e₂).symm.mono_left Finset.subset_union_right, (hz_disj_u e₂ he2).symm⟩
      · by_cases he2 : e₂ = e₀
        · rw [Function.onFun, show y e₁ = extVert e₁ ∪ z e₁ by simp [y, he1],
            show y e₂ = u by simp [y, he2]]
          exact Finset.disjoint_union_left.mpr
            ⟨(hext_not_abu e₁).mono_right Finset.subset_union_right, hz_disj_u e₁ he1⟩
        · have he1I : e₁ ∈ I_rem := Finset.mem_erase.mpr ⟨he1, Finset.mem_univ e₁⟩
          have he2I : e₂ ∈ I_rem := Finset.mem_erase.mpr ⟨he2, Finset.mem_univ e₂⟩
          rw [Function.onFun, show y e₁ = extVert e₁ ∪ z e₁ by simp [y, he1],
            show y e₂ = extVert e₂ ∪ z e₂ by simp [y, he2]]
          refine Finset.disjoint_union_left.mpr ⟨Finset.disjoint_union_right.mpr ?_,
            Finset.disjoint_union_right.mpr ?_⟩
          · exact ⟨hext_pair_disj he1I he2I hne, hz_disj_ext e₂ e₁ he2⟩
          · exact ⟨(hz_disj_ext e₁ e₂ he1).symm, hz_disj he1I he2I hne⟩
    have hf_card_ab : #({a, b} ∪ u) = k := by
      rw [Finset.card_union_of_disjoint hu_disj.symm, Finset.card_pair hab_ne, hu_card]; omega
    let H_ins := insertEdge H₃ hf_card_ab
    have hy_edges : ∀ e : ↥G.edgeFinset, e.1.toFinset.image π ∪ y e ∈ H_ins.edges := fun e ↦ by
      by_cases he0 : e = e₀
      · rw [he0]
        have he_img : e₀.1.toFinset.image π ∪ y e₀ = {a, b} ∪ u := by
          rw [he₀_eq]; dsimp only [y]; rw [ite_eq_left rfl]
          ext x; simp [hπ_u₀, hπ_v₀]
        rw [he_img]; exact (mem_insertEdge_edges_iff H₃ hf_card_ab).mpr (Or.inl rfl)
      · have heI : e ∈ I_rem := Finset.mem_erase.mpr ⟨he0, Finset.mem_univ e⟩
        have hz_sub := (hz_mem e heI).1
        have hz_c := (hz_mem e heI).2
        refine edges_subset_insertEdge H₃ hf_card_ab ?_
        by_cases hu : u₀ ∈ e.1
        · let q := otherEndpoint e u₀
          have hqe : e.1.toFinset = {u₀, q} := (otherEndpoint_spec hu).2
          have hq_ne := otherEndpoint_ne_base huv₀ he₀_eq he0 (Or.inl rfl) hu
          obtain ⟨rq, hπq, hrq_val⟩ := hπ_other hq_ne.1 hq_ne.2
          have hr_eq : rOf e u₀ he0 (Or.inl rfl) hu = rq :=
            Fin.ext (hrq_val.symm : (rOf e u₀ he0 (Or.inl rfl) hu).1 = rq.1)
          have ha_not_z : a ∉ z e := fun h ↦ (Finset.mem_sdiff.mp (hz_sub h)).2
            (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
              (Finset.mem_union_left _ (Finset.mem_insert_self a _)))))
          have haz_card : #(insert a (z e)) = k - 2 := by
            rw [Finset.card_insert_of_notMem ha_not_z, hz_c]
            dsimp only [sz]; rw [ite_eq_left (Or.inl hu)]; omega
          have haz_disj : Disjoint (insert a (z e)) {w rq, w1 rq} := by
            rw [Finset.disjoint_left]
            intro v hv hvw
            have hv_B : v ∈ B₀ := by
              rcases Finset.mem_insert.mp hvw with h1 | h1
              · rw [h1]; exact Finset.mem_union_left _ (Finset.mem_union_left _
                  (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ _))))
              · rw [Finset.mem_singleton.mp h1]; exact Finset.mem_union_left _
                  (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ _)))
            rcases Finset.mem_insert.mp hv with hva | hvz
            · rw [hva] at hvw
              rcases Finset.mem_insert.mp hvw with h1 | h1
              · exact (hw_spec rq).2 (h1 ▸ Finset.mem_union_left u (Finset.mem_insert_self a _))
              · exact (hw1_spec rq).2 (Finset.mem_singleton.mp h1 ▸
                  Finset.mem_union_left u (Finset.mem_insert_self a _))
            · exact (Finset.mem_sdiff.mp (hz_sub hvz)).2 hv_B
          have hne_i : (⟨rq.1, by omega⟩ : Fin t) ≠ i_a :=
            Fin.ne_of_val_ne (by dsimp [i_a]; omega)
          have hstep := hpair hne_i (hw_spec rq).1 (hw1_spec rq).1 haz_card haz_disj
          have himg_e : e.1.toFinset.image π = {a, w rq} := by
            rw [hqe, Finset.image_insert, Finset.image_singleton, hπ_u₀, show π q = w rq from hπq]
          have hy_e : y e = insert (w1 rq) (z e) := by
            dsimp only [y, extVert]
            rw [ite_eq_right he0, dite_eq_right he0, dite_eq_left hu,
              Finset.singleton_union, hr_eq]
          rwa [himg_e, hy_e, pair_union_insert_comm]
        · by_cases hv : v₀ ∈ e.1
          · let q := otherEndpoint e v₀
            have hqe : e.1.toFinset = {v₀, q} := (otherEndpoint_spec hv).2
            have hq_ne := otherEndpoint_ne_base huv₀ he₀_eq he0 (Or.inr rfl) hv
            obtain ⟨rq, hπq, hrq_val⟩ := hπ_other hq_ne.1 hq_ne.2
            have hr_eq : rOf e v₀ he0 (Or.inr rfl) hv = rq :=
              Fin.ext (hrq_val.symm : (rOf e v₀ he0 (Or.inr rfl) hv).1 = rq.1)
            have hb_not_z : b ∉ z e := fun h ↦ (Finset.mem_sdiff.mp (hz_sub h)).2
              (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
                (Finset.mem_union_left _
                  (Finset.mem_insert_of_mem (Finset.mem_singleton_self b))))))
            have hbz_card : #(insert b (z e)) = k - 2 := by
              rw [Finset.card_insert_of_notMem hb_not_z, hz_c]
              dsimp only [sz]; rw [ite_eq_left (Or.inr hv)]; omega
            have hbz_disj : Disjoint (insert b (z e)) {w rq, w2 rq} := by
              rw [Finset.disjoint_left]
              intro v hv' hvw
              have hv_B : v ∈ B₀ := by
                rcases Finset.mem_insert.mp hvw with h1 | h1
                · rw [h1]; exact Finset.mem_union_left _ (Finset.mem_union_left _
                    (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ _))))
                · rw [Finset.mem_singleton.mp h1]
                  exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ _))
              rcases Finset.mem_insert.mp hv' with hvb | hvz
              · rw [hvb] at hvw
                rcases Finset.mem_insert.mp hvw with h1 | h1
                · exact (hw_spec rq).2 (h1 ▸ Finset.mem_union_left u
                    (Finset.mem_insert_of_mem (Finset.mem_singleton_self b)))
                · exact (hw2_spec rq).2 (Finset.mem_singleton.mp h1 ▸ Finset.mem_union_left u
                    (Finset.mem_insert_of_mem (Finset.mem_singleton_self b)))
              · exact (Finset.mem_sdiff.mp (hz_sub hvz)).2 hv_B
            have hne_i : (⟨rq.1, by omega⟩ : Fin t) ≠ i_b :=
              Fin.ne_of_val_ne (by dsimp [i_b]; omega)
            have hstep := hpair hne_i (hw_spec rq).1 (hw2_spec rq).1 hbz_card hbz_disj
            have himg_e : e.1.toFinset.image π = {b, w rq} := by
              rw [hqe, Finset.image_insert, Finset.image_singleton, hπ_v₀, show π q = w rq from hπq]
            have hy_e : y e = insert (w2 rq) (z e) := by
              dsimp only [y, extVert]
              rw [ite_eq_right he0, dite_eq_right he0, dite_eq_right hu, dite_eq_left hv,
                Finset.singleton_union, hr_eq]
            rwa [himg_e, hy_e, pair_union_insert_comm]
          · obtain ⟨p, q, hpq, he_pq⟩ := edge_toFinset_eq_two e
            have hpu : p ≠ u₀ := fun h ↦ hu (by rw [← Sym2.mem_toFinset, he_pq, h]; simp)
            have hpv : p ≠ v₀ := fun h ↦ hv (by rw [← Sym2.mem_toFinset, he_pq, h]; simp)
            have hqu : q ≠ u₀ := fun h ↦ hu (by rw [← Sym2.mem_toFinset, he_pq, h]; simp)
            have hqv : q ≠ v₀ := fun h ↦ hv (by rw [← Sym2.mem_toFinset, he_pq, h]; simp)
            obtain ⟨rp, hrp_pi, hrp_val⟩ := hπ_other hpu hpv
            obtain ⟨rq, hrq_pi, hrq_val⟩ := hπ_other hqu hqv
            have hne_i : (⟨rp.1, by omega⟩ : Fin t) ≠ ⟨rq.1, by omega⟩ := Fin.ne_of_val_ne
              fun h ↦ hpq (σ.injective (Fin.ext (hrp_val.symm.trans (h.trans hrq_val))))
            have hz_card' : #(z e) = k - 2 := by
              rw [hz_c]; dsimp only [sz]; rw [ite_eq_right (not_or.mpr ⟨hu, hv⟩)]
            have hz_disj' : Disjoint (z e) {w rp, w rq} := Finset.disjoint_left.mpr fun v hvz hvw ↦
              (Finset.mem_sdiff.mp (hz_sub hvz)).2 (by
                rcases Finset.mem_insert.mp hvw with h1 | h1
                · rw [h1]; exact Finset.mem_union_left _ (Finset.mem_union_left _
                    (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ _))))
                · rw [Finset.mem_singleton.mp h1]
                  exact Finset.mem_union_left _ (Finset.mem_union_left _
                    (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ _)))))
            have hstep := hpair hne_i (hw_spec rp).1 (hw_spec rq).1 hz_card' hz_disj'
            have himg_e : e.1.toFinset.image π = {w rp, w rq} := by
              rw [he_pq, Finset.image_insert, Finset.image_singleton, hrp_pi, hrq_pi]
            have hy_e : y e = z e := by
              dsimp only [y, extVert]
              rw [ite_eq_right he0, dite_eq_right he0, dite_eq_right hu, dite_eq_right hv,
                Finset.empty_union]
            rwa [himg_e, hy_e]
    let F' := markedCopyOfCenter hk2 π hπ_inj y hy_card hy_disj_center hy_disj hy_edges
    have hf'_eq : F'.edgeImage e₀ = {a, b} ∪ u := by
      rw [markedCopyOfCenter_edgeImage_eq, he₀_eq]; simp only [y, ↓reduceIte]
      ext x; simp [hπ_u₀, hπ_v₀]
    have hf'_sub : {a, b} ∪ u ∈ F'.sub.edges :=
      Eq.mp (congrArg (· ∈ F'.sub.edges) hf'_eq) (F'.edgeImage_mem_sub_edges e₀)
    rw [mem_bootstrapStep_edges_iff_subhypergraph]
    exact Or.inr ⟨h_already, hf_card_ab, F'.sub, hf'_sub, UniformHypergraph.isIso_iff.mpr ⟨F'.iso⟩⟩

private lemma complete_pair_of_good_sets {U V : Type*} [DecidableEq U] [Fintype U]
    [DecidableEq V] [Fintype V] {G : SimpleGraph U} [Fintype G.edgeSet] {k ℓ : ℕ} (hk : 3 ≤ k)
    (hG_ne : G.edgeFinset.Nonempty) (H₃ : UniformHypergraph k V)
    (hℓ : Fintype.card U + k ≤ ℓ)
    (hn : 3 * Fintype.card U + (Fintype.card U).choose 2 * (k - 2) + k ≤ Fintype.card V)
    (W : Fin (Fintype.card U) → Finset V) (hW_card : ∀ i, #(W i) = ℓ)
    (hW_disj : (Set.univ : Set (Fin (Fintype.card U))).PairwiseDisjoint W)
    (hpair : ∀ {i j : Fin (Fintype.card U)}, i ≠ j → ∀ {w_i w_j : V},
      w_i ∈ W i → w_j ∈ W j → ∀ {u : Finset V}, #u = k - 2 → Disjoint u {w_i, w_j} →
      {w_i, w_j} ∪ u ∈ H₃.edges)
    {a b : V} (hab_ne : a ≠ b) {u : Finset V} (hu_card : #u = k - 2)
    (hu_disj : Disjoint u {a, b}) :
    {a, b} ∪ u ∈ (bootstrapStep (kExtension G k (Nat.le_of_succ_le hk)) H₃).edges := by
  classical
  obtain ⟨e₀_val, he₀_mem⟩ := hG_ne
  let e₀ : ↥G.edgeFinset := ⟨e₀_val, he₀_mem⟩
  obtain ⟨u₀, v₀, huv₀, he₀_eq⟩ := edge_toFinset_eq_two e₀
  let t := Fintype.card U
  have ht2 : 2 ≤ t := by
    have hsub : ({u₀, v₀} : Finset U) ⊆ Finset.univ := Finset.subset_univ _
    have hc := Finset.card_le_card hsub
    rwa [Finset.card_pair huv₀, Finset.card_univ] at hc
  let i_a : Fin t := ⟨t - 2, by omega⟩
  let i_b : Fin t := ⟨t - 1, by omega⟩
  have hiab : i_a ≠ i_b := Fin.ne_of_val_ne (by dsimp [i_a, i_b]; omega)
  obtain ⟨σ, hσu, hσv⟩ := exists_equiv_map_two huv₀ (rfl : Fintype.card U = t) hiab
  have hW_rem : ∀ i : Fin t, t ≤ #(W i \ ({a, b} ∪ u)) := fun i ↦ by
    have h1 := Finset.card_sdiff_add_card_inter (W i) ({a, b} ∪ u)
    have h2 : #(W i ∩ ({a, b} ∪ u)) ≤ #({a, b} ∪ u) :=
      Finset.card_le_card Finset.inter_subset_right
    have h3 : #({a, b} ∪ u) ≤ 2 + #u :=
      (Finset.card_union_le _ _).trans (Nat.add_le_add_right Finset.card_le_two _)
    rw [hW_card i, hu_card] at *
    omega
  have hw_pick : ∀ r : Fin (t - 2), ∃ x, x ∈ W ⟨r.1, by omega⟩ ∧ x ∉ ({a, b} ∪ u) := fun r ↦ by
    have hpos : 0 < #(W ⟨r.1, by omega⟩ \ ({a, b} ∪ u)) :=
      Nat.lt_of_lt_of_le (by omega : 0 < t) (hW_rem ⟨r.1, by omega⟩)
    obtain ⟨x, hx⟩ := Finset.card_pos.mp hpos
    exact ⟨x, Finset.mem_sdiff.mp hx⟩
  let w : Fin (t - 2) → V := fun r ↦ (hw_pick r).choose
  have hw_spec : ∀ r : Fin (t - 2), w r ∈ W ⟨r.1, by omega⟩ ∧ w r ∉ ({a, b} ∪ u) := fun r ↦
    (hw_pick r).choose_spec
  have hw_inj : Function.Injective w := fun r₁ r₂ h ↦ by
    by_contra hne
    have hne' : (⟨r₁.1, by omega⟩ : Fin t) ≠ ⟨r₂.1, by omega⟩ := fun heq ↦
      hne (Fin.ext (by simpa using congrArg Fin.val heq))
    exact Finset.disjoint_left.mp (hW_disj (Set.mem_univ _) (Set.mem_univ _) hne')
      (hw_spec r₁).1 (h ▸ (hw_spec r₂).1)
  obtain ⟨S1, hS1_sub, hS1_card⟩ :=
    Finset.exists_subset_card_eq (le_trans (by omega : t - 2 ≤ t) (hW_rem i_a))
  obtain ⟨S2', hS2'_sub, hS2'_card⟩ :=
    Finset.exists_subset_card_eq (le_trans (by omega : t - 2 ≤ t) (hW_rem i_b))
  let e1 : Fin (t - 2) ≃ ↥S1 := (Fintype.equivFinOfCardEq (by simp [hS1_card])).symm
  let e2 : Fin (t - 2) ≃ ↥S2' := (Fintype.equivFinOfCardEq (by simp [hS2'_card])).symm
  let w1 : Fin (t - 2) → V := fun r ↦ (e1 r).1
  let w2 : Fin (t - 2) → V := fun r ↦ (e2 r).1
  exact complete_pair_core hk H₃ hn W hW_disj hpair hab_ne hu_card hu_disj e₀ huv₀ he₀_eq
    ht2 σ hσu hσv w hw_spec hw_inj
    w1 (fun r ↦ Finset.mem_sdiff.mp (hS1_sub (e1 r).2)) (fun _ _ h ↦ e1.injective (Subtype.ext h))
    w2 (fun r ↦ Finset.mem_sdiff.mp (hS2'_sub (e2 r).2)) (fun _ _ h ↦ e2.injective (Subtype.ext h))

/-- **Lemma 3.5**: If there are at least `s` `(c, H_m)`-good vertices (under the parameter
hierarchy), then the `F^{(k)}(G)`-bootstrap percolation process stabilizes within `m + 6` steps. -/
theorem lem_good_add_six {U V : Type*} [DecidableEq U] [Fintype U] [Fintype V]
    {G : SimpleGraph U} [Fintype G.edgeSet] {k : ℕ} (hk : 3 ≤ k)
    (H : UniformHypergraph k V) {ℓ c s m : ℕ}
    (hc1 : Fintype.card U * ℓ + (Fintype.card U).choose 2 * (k - 2) < c)
    (hc2 : Fintype.card U + (Fintype.card U).choose 2 * (k - 2) + (k - 3) < c)
    (hℓ : Fintype.card U + k ≤ ℓ)
    (hs : Fintype.card U * ℓ * (c ^ 2 + 1) ≤ s)
    (hn : 3 * (Fintype.card U + (Fintype.card U).choose 2 * (k - 2)) +
      3 * Fintype.card U * Fintype.card U * k + c * k ≤ Fintype.card V)
    (hm_good : s ≤ #(goodVertices G k (Nat.le_of_succ_le hk) c
      (bootstrapProcess (kExtension G k (Nat.le_of_succ_le hk)) H m))) :
    runningTime (kExtension G k (Nat.le_of_succ_le hk)) H ≤ m + 6 := by
  classical
  let hk2 : 2 ≤ k := Nat.le_of_succ_le hk
  by_cases hG_ne : G.edgeFinset.Nonempty
  swap
  · rw [Finset.not_nonempty_iff_eq_empty] at hG_ne
    exact (runningTime_eq_zero_of_edgeFinset_empty hk2 hG_ne H).le.trans (Nat.zero_le _)
  let H_m := bootstrapProcess (kExtension G k hk2) H m
  let H_m1 := bootstrapProcess (kExtension G k hk2) H (m + 1)
  let H_m3 := bootstrapProcess (kExtension G k hk2) H (m + 3)
  let H_m4 := bootstrapProcess (kExtension G k hk2) H (m + 4)
  let Vgood := goodVertices G k hk2 c H_m
  obtain ⟨e₀_val, he₀_mem⟩ := id hG_ne
  obtain ⟨u₀, v₀, huv₀, _⟩ := edge_toFinset_eq_two (⟨e₀_val, he₀_mem⟩ : ↥G.edgeFinset)
  have ht2 : 2 ≤ Fintype.card U := by
    have hc := Finset.card_le_card (Finset.subset_univ ({u₀, v₀} : Finset U))
    rwa [Finset.card_pair huv₀, Finset.card_univ] at hc
  have hn_obs : Fintype.card U + (Fintype.card U).choose 2 * (k - 2) + c + c * (k - 3) ≤
      Fintype.card V := by
    have hck : c + c * (k - 3) ≤ c * k := by
      calc c + c * (k - 3) = c * (1 + (k - 3)) := by rw [Nat.mul_add, Nat.mul_one]
        _ ≤ c * k := Nat.mul_le_mul_left c (by omega)
    omega
  have hk_prod : k ≤ 3 * Fintype.card U * Fintype.card U * k := by
    have h1 : 1 ≤ Fintype.card U := by omega
    calc k = 1 * 1 * 1 * k := by omega
      _ ≤ 3 * Fintype.card U * Fintype.card U * k := Nat.mul_le_mul_right k
          (Nat.mul_le_mul (Nat.mul_le_mul (by omega) h1) h1)
  have hn_two : Fintype.card U + 2 * (Fintype.card U).choose 2 * (k - 2) + (k - 2) ≤
      Fintype.card V := by
    have h2 : 2 * (Fintype.card U).choose 2 * (k - 2) =
        2 * ((Fintype.card U).choose 2 * (k - 2)) := Nat.mul_assoc _ _ _
    omega
  have hn_three : 3 * Fintype.card U + (Fintype.card U).choose 2 * (k - 2) + k ≤
      Fintype.card V := by omega
  have hT_ex : ∀ v ∈ Vgood, ∃ T_v : Finset (Finset V),
      #T_v = c ∧ (T_v : Set (Finset V)).PairwiseDisjoint id ∧
      (∀ u ∈ T_v, #u = k - 2 ∧ v ∉ u ∧ Fintype.card V - c ≤ #(hyperLink H_m1 (insert v u))) :=
    fun v hv ↦ obs_manyCenterEdges_good hk H hc2 hn_obs (mem_goodVertices_iff.mp hv)
  let T : V → Finset (Finset V) := fun v ↦ if hv : v ∈ Vgood then (hT_ex v hv).choose else ∅
  have hT_spec : ∀ v ∈ Vgood, #(T v) = c ∧ (T v : Set (Finset V)).PairwiseDisjoint id ∧
      (∀ u ∈ T v, #u = k - 2 ∧ v ∉ u ∧
        Fintype.card V - c ≤ #(hyperLink H_m1 (insert v u))) := fun v hv ↦ by
    simp only [T, hv, ↓reduceDIte]
    exact (hT_ex v hv).choose_spec
  obtain ⟨W, hW_sub, hW_disj, hW_link⟩ := exists_good_sets H_m1 Vgood T
    (fun v hv ↦ ⟨(hT_spec v hv).1, fun u hu ↦ ((hT_spec v hv).2.2 u hu).2.2⟩)
    (Fintype.card U) (hs.trans hm_good)
  have hW_card : ∀ i, #(W i) = ℓ := fun i ↦ (hW_sub i).2
  have hT_W : ∀ i v, v ∈ W i → #(T v) = c ∧ (T v : Set (Finset V)).PairwiseDisjoint id ∧
      ∀ u ∈ T v, #u = k - 2 := fun i v hv ↦
    let h := hT_spec v ((hW_sub i).1 hv)
    ⟨h.1, h.2.1, fun u hu ↦ (h.2.2 u hu).1⟩
  have hpair_m3 : ∀ {i j : Fin (Fintype.card U)}, i ≠ j → ∀ {w_i w_j : V},
      w_i ∈ W i → w_j ∈ W j → ∀ {u : Finset V}, #u = k - 2 → Disjoint u {w_i, w_j} →
      {w_i, w_j} ∪ u ∈ H_m3.edges := fun {_ _} hij {_ _} hwi hwj {_} hu_card hu_disj ↦
    pair_mem_edges_of_good_sets hk hG_ne H hc1 hℓ hn_two W hW_card hW_disj T hT_W hW_link
      hij hwi hwj hu_card hu_disj
  have hcomplete : ∀ f : Finset V, #f = k → f ∈ H_m4.edges := fun f hf_card ↦ by
    obtain ⟨S2, hS2_sub, hS2_card⟩ := Finset.exists_subset_card_eq (by omega : 2 ≤ #f)
    obtain ⟨a, b, hab_ne, hab_eq⟩ := Finset.card_eq_two.mp hS2_card
    have hab_sub_f : {a, b} ⊆ f := hab_eq ▸ hS2_sub
    have hu_card : #(f \ {a, b}) = k - 2 := by
      rw [Finset.card_sdiff_of_subset hab_sub_f, hf_card, Finset.card_pair hab_ne]
    have hf_eq : {a, b} ∪ (f \ {a, b}) = f := Finset.union_sdiff_of_subset hab_sub_f
    rw [← hf_eq]
    exact complete_pair_of_good_sets hk hG_ne H_m3 hℓ hn_three W hW_card hW_disj hpair_m3
      hab_ne hu_card Finset.sdiff_disjoint
  have hH_m4_complete : H_m4 = UniformHypergraph.complete k V := by
    ext f; rw [UniformHypergraph.mem_edges_complete]
    exact ⟨fun hf ↦ H_m4.edge_card f hf, fun hf ↦ hcomplete f hf⟩
  have hstep_eq : bootstrapProcess (kExtension G k hk2) H (m + 4) =
      bootstrapProcess (kExtension G k hk2) H (m + 4 + 1) := by
    change H_m4 = bootstrapStep (kExtension G k hk2) H_m4
    refine UniformHypergraph.ext (Finset.ext fun f ↦ ⟨fun hf ↦
      edges_subset_bootstrapStep (kExtension G k hk2) H_m4 hf, fun hf ↦ ?_⟩)
    rw [hH_m4_complete, UniformHypergraph.mem_edges_complete]
    exact (bootstrapStep (kExtension G k hk2) H_m4).edge_card f hf
  have hrun4 : runningTime (kExtension G k hk2) H ≤ m + 4 :=
    runningTime_le_of_eq (kExtension G k hk2) H hstep_eq
  exact hrun4.trans (by omega)

end CliqueCompletion

end Papers.arxiv_2604_04607
