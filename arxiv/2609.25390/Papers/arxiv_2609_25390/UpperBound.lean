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

public import Papers.arxiv_2609_25390.UpperBoundRefinement

/-!
# Regularity Upper Bound for Asymmetric Homomorphism Thresholds

This module formalizes Proposition `prop:proof-upper-bound` and all ten claims in its proof from
Section 3 of Bourneuf, Steiner, Thomassé, and Wigderson (*Asymmetric Homomorphism Thresholds for
Graphs of Large Odd Girth*, `arXiv:2609.25390`):

1. **Almost-dominating set and degree-form regularity partition (`exists_dom_regular_partition`)**:
   combines `exists_almost_dominating_set` and `exists_degree_regular_partition` to partition `V(G)`
   into $V_0, V_1, \dots, V_p$ ($p \le M(k, t, \varepsilon)$) and a spanning subgraph $G' \le G$
   where any two vertices in $V_i$ share a common neighbor in $G$.
2. **Quantized degree profiles and Claims `cl:sum-mu`, `cl:Q-stable` (`sum_muVal_ge`,
   `not_adj_of_degProfile_eq`)**: groups vertices by their quantized $G'$-neighborhood densities
   $\mu_i(v) \in \{0, \eta, 2\eta, \dots\}$ across $V_1, \dots, V_p$ and proves each profile class
   is an independent set in $G$.
3. **Support disjointness, expansion, and counting contradiction (`supp_pairwise_disjoint`,
   `card_supp_ge`, `supp_edgeless`, `supp2_pairwise_disjoint`, `card_supp2_ge`,
   `supp_disjoint_supp2`)**: formalizes Claims `cl:disjoint-supports` through `cl:all-disjoint` on
   the quotient $G / \mathcal{R}^k$ to conclude that $G / \mathcal{R}^k$ is
   $\{C_3, \dots, C_{2k-3}, \Gamma_{k-2}^t\}$-free.
4. **Main upper bound (`isAsymHomAdmissible_iteratedGenMycielski`,
   `asymHomThreshold_iteratedGenMycielski_le`)**: establishes
   $\delta_{\hom}(\{C_3, \dots, C_{2k+1}\}, \{C_3, \dots, C_{2k-3}, \Gamma_{k-2}^t\}) \le
   1 / (3 |V(\Gamma_{k-2}^t)|)$ for all $k \ge 2$ and $t \ge 3$.
-/

@[expose] public section

namespace Papers.arxiv_2609_25390

open SimpleGraph Finset Function

/-! ### 1. Cardinality Lower Bound on $\Gamma_{k-2}^t$ -/

private lemma three_le_card_iteratedGenMycielskiVert (k t : ℕ) (ht : 3 ≤ t) :
    3 ≤ Fintype.card (IteratedGenMycielskiVert k t) := by
  induction t with
  | zero => omega
  | succ t ih =>
    rcases eq_or_lt_of_le ht with h3 | hgt
    · have ht2 : t = 2 := by omega
      subst ht2
      have hcard : Fintype.card (IteratedGenMycielskiVert k 3) =
          Fintype.card ((Fin 2 × Fin (k + 1)) ⊕ Unit) := rfl
      rw [hcard, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin,
        Fintype.card_unit]
      omega
    · have ht2 : 2 ≤ t := by omega
      rw [card_iteratedGenMycielskiVert_succ_of_two_le k t ht2]
      have hih := ih (by omega)
      have hmul : 3 * 1 ≤ Fintype.card (IteratedGenMycielskiVert k t) * (k + 1) :=
        Nat.mul_le_mul hih (Nat.succ_pos k)
      omega

/-! ### 2. Almost-Dominating Set and Degree-Form Regularity Partition on `G` -/

private structure DomRegularData {n : ℕ} (G : SimpleGraph (Fin n)) (s : ℕ) (ε η : ℝ) where
  p : ℕ
  V₀ : Finset (Fin n)
  part : Fin p → Finset (Fin n)
  m : ℕ
  G' : SimpleGraph (Fin n)
  decG' : DecidableRel G'.Adj
  hp_pos : 0 < p
  hm_pos : 0 < m
  hG'_le : G' ≤ G
  hV₀_disj : ∀ i : Fin p, Disjoint V₀ (part i)
  hpart_disj : Pairwise (Disjoint on part)
  hunion : V₀ ∪ univ.biUnion part = univ
  hV₀_card : (V₀.card : ℝ) ≤ 2 * η * (n : ℝ)
  hcommon : ∀ i : Fin p, ∀ u ∈ part i, ∀ v ∈ part i, ∃ w : Fin n, G.Adj u w ∧ G.Adj v w
  hpart_card : ∀ i : Fin p, (part i).card = m
  hdegG' : ∀ v : Fin n, (1 / (3 * (s : ℝ)) + ε - 3 * η) * (n : ℝ) ≤ (G'.degree v : ℝ)
  hindep : ∀ i : Fin p, G'.IsIndepSet (part i : Set (Fin n))
  hunif : ∀ {i j : Fin p}, i ≠ j →
    G'.IsUniform η (part i) (part j) ∧
      ((G'.edgeDensity (part i) (part j) : ℝ) = 0 ∨
        2 * η < (G'.edgeDensity (part i) (part j) : ℝ))

private lemma exists_dom_regular_partition {s : ℕ} (hs : 3 ≤ s) {ε : ℝ}
    (hε : 0 < ε) (hε_ub : 1 / (3 * (s : ℝ)) + ε ≤ 1) :
    ∃ M : ℕ, ∀ {n : ℕ}, 1 ≤ n → ∀ (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
      (1 / (3 * (s : ℝ)) + ε) * (n : ℝ) ≤ (G.minDegree : ℝ) →
      ∃ data : DomRegularData G s ε (ε / 7), data.p ≤ M := by
  classical
  set η : ℝ := ε / 7
  have hsR : (3 : ℝ) ≤ (s : ℝ) := Nat.cast_le.mpr hs
  have hη : 0 < η := by positivity
  have hη_lt : η < 1 / 7 := by
    have : ε < 1 := by
      have : 0 < 1 / (3 * (s : ℝ)) := by positivity
      linarith
    dsimp only [η]
    linarith
  set δ : ℝ := 1 / (3 * (s : ℝ)) + ε
  have hδ : 0 < δ := by positivity
  set γ : ℕ := Nat.ceil (Real.log (1 / η) / δ)
  set M₀ : ℕ := 2 * γ + 1
  obtain ⟨M, hM⟩ := exists_degree_regular_partition hη M₀
  refine ⟨M, fun {n} hn G _ hminDeg ↦ ?_⟩
  have hnR : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hdegG : ∀ v : Fin n, δ * (n : ℝ) ≤ (G.degree v : ℝ) := by
    intro v
    have hle : (G.minDegree : ℝ) ≤ (G.degree v : ℝ) :=
      Nat.cast_le.mpr (G.minDegree_le_degree v)
    exact hminDeg.trans hle
  obtain ⟨D, hDcard, hU_undom_card⟩ :=
    exists_almost_dominating_set G hδ hη (fun v ↦ by simpa [Fintype.card_fin] using hdegG v)
  set U_dom : Finset (Fin n) := D ∪ D.biUnion (fun d ↦ G.neighborFinset d)
  set U_undom : Finset (Fin n) := univ \ U_dom
  let eD : D ≃ Fin D.card := D.equivFin
  have hex_dom : ∀ u : Fin n, u ∈ U_dom → u ∉ D → ∃ d ∈ D, u ∈ G.neighborFinset d := by
    intro u hu huD
    simp only [U_dom, mem_union, mem_biUnion] at hu
    rcases hu with h1 | h2
    · exact absurd h1 huD
    · exact h2
  let P : U_dom → Fin M₀ := fun u ↦
    if huD : u.1 ∈ D then
      ⟨(eD ⟨u.1, huD⟩).val, by have := (eD ⟨u.1, huD⟩).isLt; omega⟩
    else
      let hd := hex_dom u.1 u.2 huD
      ⟨D.card + (eD ⟨hd.choose, hd.choose_spec.1⟩).val,
        by have := (eD ⟨hd.choose, hd.choose_spec.1⟩).isLt; omega⟩
  have hP_common : ∀ u v : U_dom, P u = P v → ∃ w : Fin n, G.Adj u.1 w ∧ G.Adj v.1 w := by
    intro u v hPeq
    dsimp only [P] at hPeq
    split_ifs at hPeq with huD hvD hvD'
    · have hval : (eD ⟨u.1, huD⟩).val = (eD ⟨v.1, hvD⟩).val := Fin.mk.inj hPeq
      have huv_sub : (⟨u.1, huD⟩ : D) = ⟨v.1, hvD⟩ := eD.injective (Fin.ext hval)
      have huv : u.1 = v.1 := congrArg (Subtype.val : D → Fin n) huv_sub
      have hcard_pos : 0 < (G.neighborFinset u.1).card := by
        rw [card_neighborFinset_eq_degree]
        exact Nat.cast_pos.mp (lt_of_lt_of_le (mul_pos hδ hnR) (hdegG u.1))
      obtain ⟨w, hw⟩ := Finset.card_pos.mp hcard_pos
      rw [mem_neighborFinset] at hw
      exact ⟨w, hw, huv ▸ hw⟩
    · exfalso
      have hval := Fin.mk.inj hPeq
      have hlt := (eD ⟨u.1, huD⟩).isLt
      omega
    · exfalso
      have hval := Fin.mk.inj hPeq
      have hlt := (eD ⟨v.1, hvD'⟩).isLt
      omega
    · have hval : (eD ⟨(hex_dom u.1 u.2 huD).choose,
          (hex_dom u.1 u.2 huD).choose_spec.1⟩).val =
          (eD ⟨(hex_dom v.1 v.2 hvD').choose,
          (hex_dom v.1 v.2 hvD').choose_spec.1⟩).val := by
        have h := Fin.mk.inj hPeq
        omega
      have hd_eq : (hex_dom u.1 u.2 huD).choose = (hex_dom v.1 v.2 hvD').choose :=
        congrArg (Subtype.val : D → Fin n) (eD.injective (Fin.ext hval))
      refine ⟨(hex_dom u.1 u.2 huD).choose, ?_, ?_⟩
      · exact ((mem_neighborFinset G _ _).mp (hex_dom u.1 u.2 huD).choose_spec.2).symm
      · rw [hd_eq]
        exact ((mem_neighborFinset G _ _).mp (hex_dom v.1 v.2 hvD').choose_spec.2).symm
  let H : SimpleGraph U_dom := G.induce (U_dom : Set (Fin n))
  have hζ : 2 * η ∈ Set.Icc (0 : ℝ) 1 := ⟨by positivity, by linarith⟩
  obtain ⟨p, V₀_H, part_H, m, H', decH', hp_le, hH'_le, hV₀_H_disj, hpart_H_disj, hH_union,
    hV₀_H_card, _, hpart_H_card, hH'_deg, hpart_H_indep, hpart_H_unif⟩ := hM H P hζ
  let emb : U_dom ↪ Fin n := Function.Embedding.subtype _
  let part : Fin p → Finset (Fin n) := fun i ↦ (part_H i).map emb
  let V₀ : Finset (Fin n) := U_undom ∪ V₀_H.map emb
  let G' : SimpleGraph (Fin n) :=
    { Adj := fun u v ↦ G.Adj u v ∧
        (u ∈ U_undom ∨ v ∈ U_undom ∨
          ∃ (hu : u ∈ U_dom) (hv : v ∈ U_dom), H'.Adj ⟨u, hu⟩ ⟨v, hv⟩)
      symm := ⟨fun _ _ ⟨hadj, h⟩ ↦ ⟨hadj.symm, by
        rcases h with hu | hv | ⟨hu, hv, hadj'⟩
        · exact Or.inr (Or.inl hu)
        · exact Or.inl hv
        · exact Or.inr (Or.inr ⟨hv, hu, hadj'.symm⟩)⟩⟩
      loopless := ⟨fun u ⟨hadj, _⟩ ↦ G.loopless.irrefl u hadj⟩ }
  have hG'_le : G' ≤ G := fun _ _ h ↦ h.1
  have hV₀_disj : ∀ i : Fin p, Disjoint V₀ (part i) := by
    intro i
    rw [Finset.disjoint_left]
    intro x hx₀ hxi
    rcases mem_map.mp hxi with ⟨u, hu_part, rfl⟩
    rcases mem_union.mp hx₀ with hx_undom | hx_v0
    · exact (mem_sdiff.mp hx_undom).2 u.2
    · rcases mem_map.mp hx_v0 with ⟨u', hu'_v0, hu'_eq⟩
      have hu_eq : u' = u := Subtype.ext hu'_eq
      subst hu_eq
      exact Finset.disjoint_left.mp (hV₀_H_disj i) hu'_v0 hu_part
  have hpart_disj : Pairwise (Disjoint on part) := by
    intro i j hij
    dsimp only [Function.onFun, part]
    rw [Finset.disjoint_left]
    intro x hx hy
    rcases mem_map.mp hx with ⟨u, hu, rfl⟩
    rcases mem_map.mp hy with ⟨v, hv, huv⟩
    cases Subtype.ext huv
    exact Finset.disjoint_left.mp (hpart_H_disj hij) hu hv
  have hunion : V₀ ∪ univ.biUnion part = univ := by
    ext x
    simp only [mem_union, mem_univ, iff_true, V₀, part, mem_map, mem_biUnion, true_and]
    by_cases hx : x ∈ U_dom
    · have hmem : (⟨x, hx⟩ : U_dom) ∈ V₀_H ∪ univ.biUnion part_H := by
        rw [hH_union]
        exact mem_univ _
      rcases mem_union.mp hmem with h0 | hi
      · exact Or.inl (Or.inr ⟨⟨x, hx⟩, h0, rfl⟩)
      · obtain ⟨i, _, hi⟩ := mem_biUnion.mp hi
        exact Or.inr ⟨i, ⟨x, hx⟩, hi, rfl⟩
    · exact Or.inl (Or.inl (mem_sdiff.mpr ⟨mem_univ x, hx⟩))
  have hV₀_card : (V₀.card : ℝ) ≤ 2 * η * (n : ℝ) := by
    have hsub : V₀.card ≤ U_undom.card + (V₀_H.map emb).card := card_union_le _ _
    rw [card_map] at hsub
    have hsubR : (V₀.card : ℝ) ≤ (U_undom.card : ℝ) + (V₀_H.card : ℝ) := by exact_mod_cast hsub
    have hUdom_le : (Fintype.card U_dom : ℝ) ≤ (n : ℝ) := by
      have : Fintype.card U_dom = U_dom.card := Fintype.card_coe U_dom
      rw [this]
      have hle : U_dom.card ≤ n := by simpa using card_le_univ U_dom
      exact Nat.cast_le.mpr hle
    have h1 : (V₀_H.card : ℝ) ≤ η * (n : ℝ) :=
      hV₀_H_card.trans (mul_le_mul_of_nonneg_left hUdom_le hη.le)
    rw [Fintype.card_fin] at hU_undom_card
    nlinarith
  have hp_pos : 0 < p := by
    by_contra hp0
    have hp_eq : p = 0 := by omega
    subst hp_eq
    have huniv_eq : V₀ = univ := by simpa using hunion
    have hcard_eq : V₀.card = n := by rw [huniv_eq, card_univ, Fintype.card_fin]
    have hcardR : (n : ℝ) ≤ 2 * η * (n : ℝ) := by
      have : (V₀.card : ℝ) = (n : ℝ) := by exact_mod_cast hcard_eq
      linarith
    nlinarith
  have hm_pos : 0 < m := by
    by_contra hm0
    have hm_eq : m = 0 := by omega
    have hbi_empty : univ.biUnion part = ∅ := by
      rw [eq_empty_iff_forall_notMem]
      intro x hx
      obtain ⟨i, _, hxi⟩ := mem_biUnion.mp hx
      have hcard0 : (part i).card = 0 := by simp [part, hpart_H_card i, hm_eq]
      rw [card_eq_zero] at hcard0
      simp [hcard0] at hxi
    have huniv_eq : V₀ = univ := by simpa [hbi_empty] using hunion
    have hcard_eq : V₀.card = n := by rw [huniv_eq, card_univ, Fintype.card_fin]
    have hcardR : (n : ℝ) ≤ 2 * η * (n : ℝ) := by
      have : (V₀.card : ℝ) = (n : ℝ) := by exact_mod_cast hcard_eq
      linarith
    nlinarith
  have hcommon : ∀ i : Fin p, ∀ u ∈ part i, ∀ v ∈ part i, ∃ w : Fin n, G.Adj u w ∧ G.Adj v w := by
    intro i u hu v hv
    rcases mem_map.mp hu with ⟨u', _, rfl⟩
    rcases mem_map.mp hv with ⟨v', _, rfl⟩
    exact hP_common u' v' (by
      obtain ⟨c, hc⟩ := ‹∀ i : Fin p, ∃ c : Fin M₀, ∀ v ∈ part_H i, P v = c› i
      exact (hc u' ‹_›).trans (hc v' ‹_›).symm)
  have hdegG' : ∀ v : Fin n, (1 / (3 * (s : ℝ)) + ε - 3 * η) * (n : ℝ) ≤ (G'.degree v : ℝ) := by
    intro v
    by_cases hv : v ∈ U_dom
    · let vH : U_dom := ⟨v, hv⟩
      let N_undom := G.neighborFinset v ∩ U_undom
      have hG_split : G.degree v ≤ N_undom.card + H.degree vH := by
        rw [← card_neighborFinset_eq_degree, ← card_neighborFinset_eq_degree]
        have hsub : G.neighborFinset v ⊆ N_undom ∪ (H.neighborFinset vH).map emb := by
          intro w hw
          rw [mem_neighborFinset] at hw
          by_cases hw_dom : w ∈ U_dom
          · exact mem_union.mpr (Or.inr (mem_map.mpr
              ⟨⟨w, hw_dom⟩, (mem_neighborFinset H vH ⟨w, hw_dom⟩).mpr hw, rfl⟩))
          · exact mem_union.mpr (Or.inl (mem_inter.mpr
              ⟨(mem_neighborFinset G v w).mpr hw, mem_sdiff.mpr ⟨mem_univ w, hw_dom⟩⟩))
        exact (card_le_card hsub).trans ((card_union_le _ _).trans (by rw [card_map]))
      have hG'_split : N_undom.card + H'.degree vH ≤ G'.degree v := by
        rw [← card_neighborFinset_eq_degree, ← card_neighborFinset_eq_degree]
        have hsub : N_undom ∪ (H'.neighborFinset vH).map emb ⊆ G'.neighborFinset v := by
          intro w hw
          rw [mem_neighborFinset]
          rcases mem_union.mp hw with hw1 | hw2
          · obtain ⟨hadj, hw_und⟩ := mem_inter.mp hw1
            exact ⟨(mem_neighborFinset G v w).mp hadj, Or.inr (Or.inl hw_und)⟩
          · rcases mem_map.mp hw2 with ⟨wH, hwH, rfl⟩
            have hadjH' : H'.Adj vH wH := (mem_neighborFinset H' vH wH).mp hwH
            exact ⟨hH'_le hadjH', Or.inr (Or.inr ⟨hv, wH.2, hadjH'⟩)⟩
        have hdisjN : Disjoint N_undom ((H'.neighborFinset vH).map emb) := by
          rw [Finset.disjoint_left]
          intro w hw1 hw2
          rcases mem_map.mp hw2 with ⟨wH, _, rfl⟩
          exact (mem_sdiff.mp (mem_inter.mp hw1).2).2 wH.2
        have hcard_eq := card_union_of_disjoint hdisjN
        rw [card_map] at hcard_eq
        exact hcard_eq ▸ card_le_card hsub
      have hUdom_le : (Fintype.card U_dom : ℝ) ≤ (n : ℝ) := by
        have : Fintype.card U_dom = U_dom.card := Fintype.card_coe U_dom
        rw [this]
        have hle : U_dom.card ≤ n := by simpa using card_le_univ U_dom
        exact Nat.cast_le.mpr hle
      have h1 : (G.degree v : ℝ) ≤ (N_undom.card : ℝ) + (H.degree vH : ℝ) := by
        exact_mod_cast hG_split
      have h2 : (N_undom.card : ℝ) + (H'.degree vH : ℝ) ≤ (G'.degree v : ℝ) := by
        exact_mod_cast hG'_split
      have h3 := hH'_deg vH
      have h4 := hdegG v
      nlinarith
    · have hv_undom : v ∈ U_undom := mem_sdiff.mpr ⟨mem_univ v, hv⟩
      have hsub : G.neighborFinset v ⊆ G'.neighborFinset v := by
        intro w hw
        rw [mem_neighborFinset] at hw ⊢
        exact ⟨hw, Or.inl hv_undom⟩
      have hdeg_le : (G.degree v : ℝ) ≤ (G'.degree v : ℝ) := by
        rw [← card_neighborFinset_eq_degree, ← card_neighborFinset_eq_degree]
        exact Nat.cast_le.mpr (card_le_card hsub)
      have h4 := hdegG v
      nlinarith
  have hindep : ∀ i : Fin p, G'.IsIndepSet (part i : Set (Fin n)) := by
    intro i u hu v hv huv hadj
    rcases mem_map.mp (mem_coe.mp hu) with ⟨u', hu', rfl⟩
    rcases mem_map.mp (mem_coe.mp hv) with ⟨v', hv', rfl⟩
    have huv' : u' ≠ v' := fun h ↦ huv (congrArg Subtype.val h)
    rcases hadj.2 with hu0 | hv0 | ⟨hu_dom, hv_dom, hadj'⟩
    · exact (mem_sdiff.mp hu0).2 u'.2
    · exact (mem_sdiff.mp hv0).2 v'.2
    · exact hpart_H_indep i hu' hv' huv' hadj'
  have hunif : ∀ {i j : Fin p}, i ≠ j →
      G'.IsUniform η (part i) (part j) ∧
        ((G'.edgeDensity (part i) (part j) : ℝ) = 0 ∨
          2 * η < (G'.edgeDensity (part i) (part j) : ℝ)) := by
    intro i j hij
    obtain ⟨hunif_H, hdens_H⟩ := hpart_H_unif hij
    have hdens_sub : ∀ {A B : Finset (Fin n)}, A ⊆ part i → B ⊆ part j →
        G'.edgeDensity A B = H'.edgeDensity
          (A.preimage emb emb.injective.injOn) (B.preimage emb emb.injective.injOn) ∧
        (A.preimage emb emb.injective.injOn).card = A.card ∧
        (B.preimage emb emb.injective.injOn).card = B.card ∧
        A.preimage emb emb.injective.injOn ⊆ part_H i ∧
        B.preimage emb emb.injective.injOn ⊆ part_H j := by
      intro A B hA hB
      let AH := A.preimage emb emb.injective.injOn
      let BH := B.preimage emb emb.injective.injOn
      have hAH_sub : AH ⊆ part_H i := by
        intro u hu
        have hmem := hA (mem_preimage.mp hu)
        rcases mem_map.mp hmem with ⟨u', hu', hu_eq⟩
        exact (Subtype.ext hu_eq) ▸ hu'
      have hBH_sub : BH ⊆ part_H j := by
        intro v hv
        have hmem := hB (mem_preimage.mp hv)
        rcases mem_map.mp hmem with ⟨v', hv', hv_eq⟩
        exact (Subtype.ext hv_eq) ▸ hv'
      have hAH_map : AH.map emb = A := by
        ext x
        simp only [AH, mem_map, mem_preimage]
        constructor
        · rintro ⟨u, hu, rfl⟩; exact hu
        · intro hx
          rcases mem_map.mp (hA hx) with ⟨u, _, rfl⟩
          exact ⟨u, hx, rfl⟩
      have hBH_map : BH.map emb = B := by
        ext y
        simp only [BH, mem_map, mem_preimage]
        constructor
        · rintro ⟨v, hv, rfl⟩; exact hv
        · intro hy
          rcases mem_map.mp (hB hy) with ⟨v, _, rfl⟩
          exact ⟨v, hy, rfl⟩
      have hAH_card : AH.card = A.card := by rw [← hAH_map, card_map]
      have hBH_card : BH.card = B.card := by rw [← hBH_map, card_map]
      have hinter_map :
          (H'.interedges AH BH).map (Function.Embedding.prodMap emb emb) = G'.interedges A B := by
        ext ⟨x, y⟩
        simp only [mem_map, Function.Embedding.coe_prodMap,
          SimpleGraph.mem_interedges_iff, AH, BH, mem_preimage]
        constructor
        · rintro ⟨⟨u, v⟩, ⟨huA, hvB, hadjH'⟩, hxy⟩
          cases hxy
          exact ⟨huA, hvB, hH'_le hadjH', Or.inr (Or.inr ⟨u.2, v.2, hadjH'⟩)⟩
        · rintro ⟨hxA, hyB, hadjG, hx_und | hy_und | ⟨hx_dom, hy_dom, hadjH'⟩⟩
          · exact False.elim (Finset.disjoint_left.mp (hV₀_disj i)
              (mem_union.mpr (Or.inl hx_und)) (hA hxA))
          · exact False.elim (Finset.disjoint_left.mp (hV₀_disj j)
              (mem_union.mpr (Or.inl hy_und)) (hB hyB))
          · exact ⟨(⟨x, hx_dom⟩, ⟨y, hy_dom⟩), ⟨hxA, hyB, hadjH'⟩, rfl⟩
      have hinter_card : (G'.interedges A B).card = (H'.interedges AH BH).card := by
        rw [← hinter_map, card_map]
      have hdens_eq : G'.edgeDensity A B = H'.edgeDensity AH BH := by
        simp only [SimpleGraph.edgeDensity, Rel.edgeDensity]
        rw [← SimpleGraph.interedges, ← SimpleGraph.interedges, hinter_card, hAH_card, hBH_card]
      exact ⟨hdens_eq, hAH_card, hBH_card, hAH_sub, hBH_sub⟩
    have hpart_pre : ∀ r : Fin p, (part r).preimage emb emb.injective.injOn = part_H r := by
      intro r
      ext u
      simp [part]
    have htop := hdens_sub Subset.rfl Subset.rfl
    rw [hpart_pre i, hpart_pre j] at htop
    refine ⟨?_, ?_⟩
    · intro A hA B hB hAc hBc
      obtain ⟨hdens_AB, hAc', hBc', hA', hB'⟩ := hdens_sub hA hB
      rw [hdens_AB, htop.1]
      exact hunif_H hA' hB'
        (by rw [hAc', htop.2.1]; exact hAc)
        (by rw [hBc', htop.2.2.1]; exact hBc)
    · rw [htop.1]
      exact hdens_H
  exact ⟨⟨p, V₀, part, m, G', inferInstance, hp_pos, hm_pos, hG'_le, hV₀_disj, hpart_disj,
    hunion, hV₀_card, hcommon, fun i ↦ by simp [part, hpart_H_card i], hdegG', hindep, hunif⟩,
    hp_le⟩

/-! ### 3. Quantized Degree Profiles and Claims `cl:sum-mu`, `cl:Q-stable` -/

private def dataNeighborFinset {n : ℕ} {G : SimpleGraph (Fin n)} {s : ℕ} {ε η : ℝ}
    (data : DomRegularData G s ε η) (v : Fin n) : Finset (Fin n) :=
  let _ := data.decG'
  data.G'.neighborFinset v

private lemma mem_dataNeighborFinset {n : ℕ} {G : SimpleGraph (Fin n)} {s : ℕ} {ε η : ℝ}
    (data : DomRegularData G s ε η) (v w : Fin n) :
    w ∈ dataNeighborFinset data v ↔ data.G'.Adj v w := by
  let _ := data.decG'
  exact SimpleGraph.mem_neighborFinset data.G' v w

private lemma card_dataNeighborFinset_eq_degree {n : ℕ} {G : SimpleGraph (Fin n)} {s : ℕ} {ε η : ℝ}
    (data : DomRegularData G s ε η) (v : Fin n) :
    (dataNeighborFinset data v).card =
      @SimpleGraph.degree _ data.G' v (by
        classical
        exact inferInstance) := by
  have h1 : (dataNeighborFinset data v).card =
      @SimpleGraph.degree _ data.G' v (let _ := data.decG'; inferInstance) := by
    let _ := data.decG'
    exact SimpleGraph.card_neighborFinset_eq_degree data.G' v
  rw [h1]
  congr 1
  exact Subsingleton.elim _ _

private noncomputable def muCoeff {n : ℕ} {G : SimpleGraph (Fin n)} {s : ℕ} {ε η : ℝ}
    (data : DomRegularData G s ε η) (v : Fin n) (i : Fin data.p) : ℕ :=
  Nat.floor (((dataNeighborFinset data v ∩ data.part i).card : ℝ) / (η * (data.m : ℝ)))

private noncomputable def muVal {n : ℕ} {G : SimpleGraph (Fin n)} {s : ℕ} {ε η : ℝ}
    (data : DomRegularData G s ε η) (v : Fin n) (i : Fin data.p) : ℝ :=
  (muCoeff data v i : ℝ) * η

private noncomputable def degProfile {n : ℕ} {G : SimpleGraph (Fin n)} {s : ℕ} {ε η : ℝ}
    (hη : 0 < η) (data : DomRegularData G s ε η) (v : Fin n) :
    Fin data.p → Fin (Nat.floor (1 / η) + 1) :=
  fun i ↦
    ⟨muCoeff data v i, by
      have hmR : (0 : ℝ) < (data.m : ℝ) := Nat.cast_pos.mpr data.hm_pos
      have hcard_le : ((dataNeighborFinset data v ∩ data.part i).card : ℝ) ≤ (data.m : ℝ) := by
        have h1 : (dataNeighborFinset data v ∩ data.part i).card ≤ data.m :=
          (card_le_card inter_subset_right).trans (data.hpart_card i).le
        exact_mod_cast h1
      have hdiv_le :
          ((dataNeighborFinset data v ∩ data.part i).card : ℝ) / (η * (data.m : ℝ)) ≤ 1 / η := by
        rw [div_le_div_iff₀ (mul_pos hη hmR) hη]
        nlinarith
      have hfl : muCoeff data v i ≤ Nat.floor (1 / η) := Nat.floor_mono hdiv_le
      omega⟩

private lemma muVal_nonneg {n : ℕ} {G : SimpleGraph (Fin n)} {s : ℕ} {ε η : ℝ} (hη : 0 < η)
    (data : DomRegularData G s ε η) (v : Fin n) (i : Fin data.p) :
    0 ≤ muVal data v i :=
  mul_nonneg (Nat.cast_nonneg _) hη.le

private lemma muVal_le_one {n : ℕ} {G : SimpleGraph (Fin n)} {s : ℕ} {ε η : ℝ} (hη : 0 < η)
    (data : DomRegularData G s ε η) (v : Fin n) (i : Fin data.p) :
    muVal data v i ≤ 1 := by
  have hmR : (0 : ℝ) < (data.m : ℝ) := Nat.cast_pos.mpr data.hm_pos
  have hfl : (muCoeff data v i : ℝ) ≤
      ((dataNeighborFinset data v ∩ data.part i).card : ℝ) / (η * (data.m : ℝ)) :=
    Nat.floor_le (by positivity)
  have hcard_le : ((dataNeighborFinset data v ∩ data.part i).card : ℝ) ≤ (data.m : ℝ) := by
    have h1 : (dataNeighborFinset data v ∩ data.part i).card ≤ data.m :=
      (card_le_card inter_subset_right).trans (data.hpart_card i).le
    exact_mod_cast h1
  calc muVal data v i
    _ ≤ (((dataNeighborFinset data v ∩ data.part i).card : ℝ) / (η * (data.m : ℝ))) * η :=
      mul_le_mul_of_nonneg_right hfl hη.le
    _ = ((dataNeighborFinset data v ∩ data.part i).card : ℝ) / (data.m : ℝ) := by field_simp
    _ ≤ (data.m : ℝ) / (data.m : ℝ) := div_le_div_of_nonneg_right hcard_le hmR.le
    _ = 1 := div_self hmR.ne'

private lemma muVal_mul_m_le {n : ℕ} {G : SimpleGraph (Fin n)} {s : ℕ} {ε η : ℝ} (hη : 0 < η)
    (data : DomRegularData G s ε η) (v : Fin n) (i : Fin data.p) :
    muVal data v i * (data.m : ℝ) ≤ ((dataNeighborFinset data v ∩ data.part i).card : ℝ) := by
  have hmR : (0 : ℝ) < (data.m : ℝ) := Nat.cast_pos.mpr data.hm_pos
  have hfl : (muCoeff data v i : ℝ) ≤
      ((dataNeighborFinset data v ∩ data.part i).card : ℝ) / (η * (data.m : ℝ)) :=
    Nat.floor_le (by positivity)
  have h1 := (le_div_iff₀ (mul_pos hη hmR)).mp hfl
  dsimp only [muVal]
  linarith [show (muCoeff data v i : ℝ) * (η * (data.m : ℝ)) =
    (muCoeff data v i : ℝ) * η * (data.m : ℝ) by ring]

private lemma sub_eta_mul_m_le_muVal_mul_m {n : ℕ} {G : SimpleGraph (Fin n)} {s : ℕ} {ε η : ℝ}
    (hη : 0 < η) (data : DomRegularData G s ε η) (v : Fin n) (i : Fin data.p) :
    ((dataNeighborFinset data v ∩ data.part i).card : ℝ) - η * (data.m : ℝ) ≤
      muVal data v i * (data.m : ℝ) := by
  have hmR : (0 : ℝ) < (data.m : ℝ) := Nat.cast_pos.mpr data.hm_pos
  have hlt : ((dataNeighborFinset data v ∩ data.part i).card : ℝ) / (η * (data.m : ℝ)) <
      (muCoeff data v i : ℝ) + 1 := Nat.lt_floor_add_one _
  have h1 := (div_lt_iff₀ (mul_pos hη hmR)).mp hlt
  dsimp only [muVal]
  nlinarith

private lemma pos_muVal_iff {n : ℕ} {G : SimpleGraph (Fin n)} {s : ℕ} {ε η : ℝ} (hη : 0 < η)
    (data : DomRegularData G s ε η) (v : Fin n) (i : Fin data.p) :
    0 < muVal data v i ↔
      η * (data.m : ℝ) ≤ ((dataNeighborFinset data v ∩ data.part i).card : ℝ) := by
  have hmR : (0 : ℝ) < (data.m : ℝ) := Nat.cast_pos.mpr data.hm_pos
  constructor
  · intro hpos
    have hcoeff : 1 ≤ muCoeff data v i := by
      have hpos' : (0 : ℝ) < (muCoeff data v i : ℝ) :=
        pos_of_mul_pos_left hpos hη.le
      exact Nat.cast_pos.mp hpos'
    have h1 : (1 : ℝ) ≤ (muCoeff data v i : ℝ) := Nat.one_le_cast.mpr hcoeff
    have h2 := muVal_mul_m_le hη data v i
    dsimp only [muVal] at h2
    nlinarith
  · intro hge
    have hdiv : 1 ≤ ((dataNeighborFinset data v ∩ data.part i).card : ℝ) / (η * (data.m : ℝ)) :=
      (one_le_div (mul_pos hη hmR)).mpr hge
    have hcoeff : 1 ≤ muCoeff data v i := Nat.le_floor (by simpa using hdiv)
    have hcoeffR : (1 : ℝ) ≤ (muCoeff data v i : ℝ) := Nat.one_le_cast.mpr hcoeff
    dsimp only [muVal]
    nlinarith

private lemma muVal_eq_of_degProfile_eq {n : ℕ} {G : SimpleGraph (Fin n)} {s : ℕ} {ε η : ℝ}
    (hη : 0 < η) (data : DomRegularData G s ε η) {u v : Fin n}
    (h : degProfile hη data u = degProfile hη data v) (i : Fin data.p) :
    muVal data u i = muVal data v i := by
  have hi := congrFun h i
  have hc : muCoeff data u i = muCoeff data v i := Fin.mk.inj hi
  simp [muVal, hc]

/-- Claim `cl:sum-mu`: every vertex's quantized degree profile sums to at least
`(1 / (3 * s) + ε - 6 * η) * p`. -/
private lemma sum_muVal_ge {n : ℕ} {G : SimpleGraph (Fin n)} {s : ℕ} (hs : 3 ≤ s)
    {ε : ℝ} (hε : 0 < ε) (data : DomRegularData G s ε (ε / 7)) (v : Fin n) :
    (1 / (3 * (s : ℝ)) + ε - 6 * (ε / 7)) * (data.p : ℝ) ≤
      ∑ i : Fin data.p, muVal data v i := by
  classical
  have hη : 0 < ε / 7 := by positivity
  have hmR : (0 : ℝ) < (data.m : ℝ) := Nat.cast_pos.mpr data.hm_pos
  have hpm_le : (data.p : ℝ) * (data.m : ℝ) ≤ (n : ℝ) := by
    have hbi : (univ.biUnion data.part).card = data.p * data.m := by
      rw [card_biUnion (fun i _ j _ hij ↦ data.hpart_disj hij),
        Finset.sum_congr rfl (fun i _ ↦ data.hpart_card i), sum_const, card_univ,
        Fintype.card_fin, smul_eq_mul]
    have h1 : data.p * data.m ≤ n := by
      simpa [← hbi] using card_le_univ (univ.biUnion data.part)
    exact_mod_cast h1
  have hdeg_split : (data.G'.degree v : ℝ) ≤
      (data.V₀.card : ℝ) +
        ∑ i : Fin data.p, ((dataNeighborFinset data v ∩ data.part i).card : ℝ) := by
    have hsub : dataNeighborFinset data v ⊆
        data.V₀ ∪ univ.biUnion (fun i ↦ dataNeighborFinset data v ∩ data.part i) := by
      intro w hw
      have hw_univ : w ∈ data.V₀ ∪ univ.biUnion data.part := by
        rw [data.hunion]
        exact mem_univ w
      rcases mem_union.mp hw_univ with hw0 | hwi
      · exact mem_union.mpr (Or.inl hw0)
      · obtain ⟨i, _, hwi⟩ := mem_biUnion.mp hwi
        exact mem_union.mpr (Or.inr (mem_biUnion.mpr ⟨i, mem_univ i, mem_inter.mpr ⟨hw, hwi⟩⟩))
    have hbi_eq :
        (univ.biUnion (fun i ↦ dataNeighborFinset data v ∩ data.part i)).card =
          ∑ i : Fin data.p, (dataNeighborFinset data v ∩ data.part i).card :=
      card_biUnion fun i _ j _ hij ↦
        Disjoint.mono inter_subset_right inter_subset_right (data.hpart_disj hij)
    have hcard : (dataNeighborFinset data v).card ≤
        data.V₀.card + ∑ i : Fin data.p, (dataNeighborFinset data v ∩ data.part i).card := by
      rw [← hbi_eq]
      exact (card_le_card hsub).trans (card_union_le _ _)
    have hcardR : ((dataNeighborFinset data v).card : ℝ) ≤
        (data.V₀.card : ℝ) +
          ∑ i : Fin data.p, ((dataNeighborFinset data v ∩ data.part i).card : ℝ) := by
      exact_mod_cast hcard
    have hdeg_eq : (data.G'.degree v : ℝ) = ((dataNeighborFinset data v).card : ℝ) := by
      exact_mod_cast (card_dataNeighborFinset_eq_degree data v).symm
    linarith
  have hsum_mu_m :
      (∑ i : Fin data.p, ((dataNeighborFinset data v ∩ data.part i).card : ℝ)) -
        (ε / 7) * (data.p : ℝ) * (data.m : ℝ) ≤
      (∑ i : Fin data.p, muVal data v i) * (data.m : ℝ) := by
    calc (∑ i : Fin data.p, ((dataNeighborFinset data v ∩ data.part i).card : ℝ)) -
          (ε / 7) * (data.p : ℝ) * (data.m : ℝ)
      _ = ∑ i : Fin data.p,
            (((dataNeighborFinset data v ∩ data.part i).card : ℝ) - (ε / 7) * (data.m : ℝ)) := by
          rw [Finset.sum_sub_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
          ring
      _ ≤ ∑ i : Fin data.p, muVal data v i * (data.m : ℝ) :=
          Finset.sum_le_sum fun i _ ↦ sub_eta_mul_m_le_muVal_mul_m hη data v i
      _ = (∑ i : Fin data.p, muVal data v i) * (data.m : ℝ) := (Finset.sum_mul _ _ _).symm
  have hdeg_v : (1 / (3 * (s : ℝ)) + ε - 3 * (ε / 7)) * (n : ℝ) ≤ (data.G'.degree v : ℝ) := by
    convert data.hdegG' v
  have hV₀_v := data.hV₀_card
  have hcoeff_pos : 0 ≤ 1 / (3 * (s : ℝ)) + ε - 5 * (ε / 7) := by
    have : (0 : ℝ) ≤ 1 / (3 * (s : ℝ)) := by positivity
    linarith
  have hn_pm : (1 / (3 * (s : ℝ)) + ε - 5 * (ε / 7)) * ((data.p : ℝ) * (data.m : ℝ)) ≤
      (1 / (3 * (s : ℝ)) + ε - 5 * (ε / 7)) * (n : ℝ) :=
    mul_le_mul_of_nonneg_left hpm_le hcoeff_pos
  have hprod : ((1 / (3 * (s : ℝ)) + ε - 6 * (ε / 7)) * (data.p : ℝ)) * (data.m : ℝ) ≤
      (∑ i : Fin data.p, muVal data v i) * (data.m : ℝ) := by
    have h1 : (1 / (3 * (s : ℝ)) + ε - 5 * (ε / 7)) * (n : ℝ) =
        (1 / (3 * (s : ℝ)) + ε - 3 * (ε / 7)) * (n : ℝ) - 2 * (ε / 7) * (n : ℝ) := by ring
    have h2 : ((1 / (3 * (s : ℝ)) + ε - 6 * (ε / 7)) * (data.p : ℝ)) * (data.m : ℝ) =
        (1 / (3 * (s : ℝ)) + ε - 5 * (ε / 7)) * ((data.p : ℝ) * (data.m : ℝ)) -
          (ε / 7) * (data.p : ℝ) * (data.m : ℝ) := by ring
    linarith
  exact le_of_mul_le_mul_right hprod hmR

/-- Claim `cl:Q-stable`: any two vertices with the same quantized degree profile are nonadjacent in
`G` (otherwise their shared positive-density cluster provides a common neighbor and a `5`-cycle). -/
private lemma not_adj_of_degProfile_eq {n k s : ℕ} (hk : 2 ≤ k) (hs : 3 ≤ s)
    {G : SimpleGraph (Fin n)} (hfree : FamilyFree (oddCycleFamily (2 * k + 1)) G)
    {ε : ℝ} (hε : 0 < ε) (data : DomRegularData G s ε (ε / 7))
    {x y : Fin n} (hprof : degProfile (by positivity : 0 < ε / 7) data x =
      degProfile (by positivity : 0 < ε / 7) data y) :
    ¬ G.Adj x y := by
  intro hadj
  have hη : 0 < ε / 7 := by positivity
  have hpR : (0 : ℝ) < (data.p : ℝ) := Nat.cast_pos.mpr data.hp_pos
  have hcoeff_pos : 0 < 1 / (3 * (s : ℝ)) + ε - 6 * (ε / 7) := by
    have : (0 : ℝ) ≤ 1 / (3 * (s : ℝ)) := by positivity
    linarith
  have hsum_pos : 0 < ∑ i : Fin data.p, muVal data x i :=
    lt_of_lt_of_le (mul_pos hcoeff_pos hpR) (sum_muVal_ge hs hε data x)
  have hex_pos : ∃ i : Fin data.p, 0 < muVal data x i := by
    by_contra hall
    push Not at hall
    have hle0 : ∑ i : Fin data.p, muVal data x i ≤ 0 := Finset.sum_nonpos fun i _ ↦ hall i
    linarith
  obtain ⟨i, hi_pos⟩ := hex_pos
  have hi_pos_y : 0 < muVal data y i := by
    rwa [← muVal_eq_of_degProfile_eq hη data hprof i]
  have hcard_x : 0 < (dataNeighborFinset data x ∩ data.part i).card := by
    have h1 := (pos_muVal_iff hη data x i).mp hi_pos
    have hmR : (0 : ℝ) < (data.m : ℝ) := Nat.cast_pos.mpr data.hm_pos
    exact Nat.cast_pos.mp (lt_of_lt_of_le (mul_pos hη hmR) h1)
  have hcard_y : 0 < (dataNeighborFinset data y ∩ data.part i).card := by
    have h1 := (pos_muVal_iff hη data y i).mp hi_pos_y
    have hmR : (0 : ℝ) < (data.m : ℝ) := Nat.cast_pos.mpr data.hm_pos
    exact Nat.cast_pos.mp (lt_of_lt_of_le (mul_pos hη hmR) h1)
  obtain ⟨u, hu⟩ := Finset.card_pos.mp hcard_x
  obtain ⟨w, hw⟩ := Finset.card_pos.mp hcard_y
  obtain ⟨hu_adj, hu_part⟩ := mem_inter.mp hu
  obtain ⟨hw_adj, hw_part⟩ := mem_inter.mp hw
  obtain ⟨z, huz, hwz⟩ := data.hcommon i u hu_part w hw_part
  let w₁ : G.Walk x y := Walk.cons hadj .nil
  let w₂ : G.Walk x y :=
    Walk.cons (data.hG'_le ((mem_dataNeighborFinset data x u).mp hu_adj))
      (Walk.cons huz (Walk.cons hwz.symm
        (Walk.cons (data.hG'_le ((mem_dataNeighborFinset data y w).mp hw_adj)).symm .nil)))
  exact false_of_odd_walk_pair hfree w₁ w₂ ⟨2, rfl⟩ (by simp [w₁, w₂]; omega)

/-! ### 4. Support Disjointness, Expansion, and Counting Contradiction -/

private noncomputable def vertSupp {n s : ℕ} {G : SimpleGraph (Fin n)} {ε η : ℝ}
    (data : DomRegularData G s ε η) (v : Fin n) : Finset (Fin data.p) :=
  let _ := Classical.decPred (fun i : Fin data.p ↦ 0 < muVal data v i)
  univ.filter (fun i : Fin data.p ↦ 0 < muVal data v i)

private lemma mem_vertSupp_iff {n s : ℕ} {G : SimpleGraph (Fin n)} {ε η : ℝ}
    (data : DomRegularData G s ε η) (v : Fin n) (i : Fin data.p) :
    i ∈ vertSupp data v ↔ 0 < muVal data v i := by
  simp [vertSupp]

private lemma card_vertSupp_ge {n s : ℕ} (hs : 3 ≤ s) {G : SimpleGraph (Fin n)}
    {ε : ℝ} (hε : 0 < ε) (data : DomRegularData G s ε (ε / 7)) (v : Fin n) :
    (1 / (3 * (s : ℝ)) + ε - 6 * (ε / 7)) * (data.p : ℝ) ≤ ((vertSupp data v).card : ℝ) := by
  have hη : 0 < ε / 7 := by positivity
  have hsum_eq : ∑ i : Fin data.p, muVal data v i = ∑ i ∈ vertSupp data v, muVal data v i := by
    symm
    refine Finset.sum_subset (subset_univ _) fun i _ hi ↦ ?_
    rw [mem_vertSupp_iff] at hi
    exact le_antisymm (not_lt.mp hi) (muVal_nonneg hη data v i)
  have hle_card : ∑ i ∈ vertSupp data v, muVal data v i ≤ ((vertSupp data v).card : ℝ) := by
    calc ∑ i ∈ vertSupp data v, muVal data v i
      _ ≤ ∑ _i ∈ vertSupp data v, (1 : ℝ) :=
          Finset.sum_le_sum fun i _ ↦ muVal_le_one hη data v i
      _ = ((vertSupp data v).card : ℝ) := by simp
  exact (sum_muVal_ge hs hε data v).trans (hsum_eq ▸ hle_card)

private noncomputable def secondSupp {n s : ℕ} {G : SimpleGraph (Fin n)} {ε η : ℝ}
    (data : DomRegularData G s ε η) (S : Finset (Fin data.p)) : Finset (Fin data.p) :=
  let _ := data.decG'
  univ.filter (fun ℓ : Fin data.p ↦ ∃ i ∈ S, ∃ u ∈ data.part ℓ, ∃ w ∈ data.part i, data.G'.Adj u w)

private lemma mem_secondSupp_iff {n s : ℕ} {G : SimpleGraph (Fin n)} {ε η : ℝ}
    (data : DomRegularData G s ε η) (S : Finset (Fin data.p)) (ℓ : Fin data.p) :
    ℓ ∈ secondSupp data S ↔
      ∃ i ∈ S, ∃ u ∈ data.part ℓ, ∃ w ∈ data.part i, data.G'.Adj u w := by
  simp [secondSupp]

private lemma exists_edge_between_of_isUniform_of_large {n : ℕ}
    (G' : SimpleGraph (Fin n)) [DecidableRel G'.Adj] {η : ℝ} (hη : 0 < η)
    {U W A B : Finset (Fin n)} (hAU : A ⊆ U) (hBW : B ⊆ W)
    (hunif : G'.IsUniform η U W) (hdens : 2 * η < (G'.edgeDensity U W : ℝ))
    (hA : (U.card : ℝ) * η ≤ (A.card : ℝ)) (hB : (W.card : ℝ) * η ≤ (B.card : ℝ)) :
    ∃ a ∈ A, ∃ b ∈ B, G'.Adj a b := by
  have habs := hunif hAU hBW hA hB
  have hdens_AB : η < (G'.edgeDensity A B : ℝ) := by
    have h1 := (abs_lt.mp habs).1
    linarith
  have hpos : 0 < (G'.interedges A B).card := by
    by_contra h0
    have h0' : (G'.interedges A B).card = 0 := by omega
    have hd0 : (G'.edgeDensity A B : ℝ) = 0 := by
      simp only [SimpleGraph.edgeDensity, Rel.edgeDensity]
      rw [← SimpleGraph.interedges, h0']
      simp
    linarith
  obtain ⟨⟨a, b⟩, hab⟩ := Finset.card_pos.mp hpos
  rw [SimpleGraph.mem_interedges_iff] at hab
  exact ⟨a, hab.1, b, hab.2.1, hab.2.2⟩

private lemma hdens_of_part_edge {n s : ℕ} {G : SimpleGraph (Fin n)} {ε η : ℝ}
    (data : DomRegularData G s ε η) {i i' : Fin data.p} {u w : Fin n}
    (hu : u ∈ data.part i) (hw : w ∈ data.part i') (hadj : data.G'.Adj u w) :
    i ≠ i' ∧
      2 * η <
        (@SimpleGraph.edgeDensity (Fin n) data.G' data.decG' (data.part i) (data.part i') : ℝ) := by
  let _ := data.decG'
  have hne : i ≠ i' := by
    rintro rfl
    exact data.hindep i hu hw (data.G'.ne_of_adj hadj) hadj
  obtain ⟨_, hdens_or⟩ := data.hunif hne
  refine ⟨hne, hdens_or.resolve_left fun hd0 ↦ ?_⟩
  have hpos : 0 < (data.G'.interedges (data.part i) (data.part i')).card :=
    Finset.card_pos.mpr ⟨(u, w), (SimpleGraph.mem_interedges_iff data.G').mpr ⟨hu, hw, hadj⟩⟩
  have hposR : (0 : ℝ) < ((data.G'.interedges (data.part i) (data.part i')).card : ℝ) :=
    Nat.cast_pos.mpr hpos
  have hcard_eq : (data.part i).card = data.m := data.hpart_card i
  have hcard_eq' : (data.part i').card = data.m := data.hpart_card i'
  have hm_pos : (0 : ℝ) < (data.m : ℝ) := Nat.cast_pos.mpr data.hm_pos
  have hd_pos : (0 : ℝ) < (data.G'.edgeDensity (data.part i) (data.part i') : ℝ) := by
    simp only [SimpleGraph.edgeDensity, Rel.edgeDensity]
    rw [← SimpleGraph.interedges, hcard_eq, hcard_eq']
    push_cast
    positivity
  linarith

private abbrev OddWalkBetweenSpec {n s : ℕ} (k : ℕ) {ε : ℝ} (hε : 0 < ε)
    (G : SimpleGraph (Fin n)) (data : DomRegularData G s ε (ε / 7))
    (q_rep : Fin s → Fin n) : Prop :=
  ∀ j j', j ≠ j' →
    ∃ (x y : Fin n) (w : G.Walk x y),
      Odd w.length ∧ w.length ≤ 2 * k - 2 ∧
      degProfile (div_pos hε (by norm_num)) data x =
        degProfile (div_pos hε (by norm_num)) data (q_rep j) ∧
      degProfile (div_pos hε (by norm_num)) data y =
        degProfile (div_pos hε (by norm_num)) data (q_rep j')

private abbrev EvenWalkBetweenSpec {n s : ℕ} (k : ℕ) {ε : ℝ} (hε : 0 < ε)
    (G : SimpleGraph (Fin n)) (data : DomRegularData G s ε (ε / 7))
    (q_rep : Fin s → Fin n) : Prop :=
  ∀ j j', j ≠ j' →
    ∃ (x y : Fin n) (w : G.Walk x y),
      Even w.length ∧ w.length ≤ 2 * k - 2 ∧
      degProfile (div_pos hε (by norm_num)) data x =
        degProfile (div_pos hε (by norm_num)) data (q_rep j) ∧
      degProfile (div_pos hε (by norm_num)) data y =
        degProfile (div_pos hε (by norm_num)) data (q_rep j')

private abbrev BackWalkSpec {n s : ℕ} (k : ℕ) {ε : ℝ} (hε : 0 < ε)
    (G : SimpleGraph (Fin n)) (data : DomRegularData G s ε (ε / 7))
    (q_rep : Fin s → Fin n) : Prop :=
  ∀ j, ∃ (x y : Fin n) (w : G.Walk x y),
    w.length = 2 * k - 1 ∧
    degProfile (div_pos hε (by norm_num)) data x =
      degProfile (div_pos hε (by norm_num)) data (q_rep j) ∧
    degProfile (div_pos hε (by norm_num)) data y =
      degProfile (div_pos hε (by norm_num)) data (q_rep j)

/-- Claim `cl:disjoint-supports`: the supports $\mathrm{supp}(Q_1), \dots, \mathrm{supp}(Q_s)$
are pairwise disjoint. -/
private lemma supp_pairwise_disjoint {n k s : ℕ} {G : SimpleGraph (Fin n)}
    (hfree : FamilyFree (oddCycleFamily (2 * k + 1)) G) {ε : ℝ} (hε : 0 < ε)
    (data : DomRegularData G s ε (ε / 7)) (q_rep : Fin s → Fin n)
    (hodd_bw : OddWalkBetweenSpec k hε G data q_rep) :
    Pairwise (Disjoint on fun j : Fin s ↦ vertSupp data (q_rep j)) := by
  let η : ℝ := ε / 7
  have hη : 0 < η := by positivity
  have hmR : (0 : ℝ) < (data.m : ℝ) := Nat.cast_pos.mpr data.hm_pos
  intro j j' hne
  dsimp only [Function.onFun]
  rw [Finset.disjoint_left]
  intro i hi hi'
  rw [mem_vertSupp_iff] at hi hi'
  obtain ⟨x, y, w₁, hw₁_odd, hw₁_le, hprof_x, hprof_y⟩ := hodd_bw j j' hne
  have hmu_x : 0 < muVal data x i := by rwa [muVal_eq_of_degProfile_eq hη data hprof_x i]
  have hmu_y : 0 < muVal data y i := by rwa [muVal_eq_of_degProfile_eq hη data hprof_y i]
  have hx_card : 0 < (dataNeighborFinset data x ∩ data.part i).card :=
    Nat.cast_pos.mp (lt_of_lt_of_le (mul_pos hη hmR) ((pos_muVal_iff hη data x i).mp hmu_x))
  have hy_card : 0 < (dataNeighborFinset data y ∩ data.part i).card :=
    Nat.cast_pos.mp (lt_of_lt_of_le (mul_pos hη hmR) ((pos_muVal_iff hη data y i).mp hmu_y))
  obtain ⟨u, hu⟩ := Finset.card_pos.mp hx_card
  obtain ⟨w, hw⟩ := Finset.card_pos.mp hy_card
  obtain ⟨hu_adj, hu_part⟩ := mem_inter.mp hu
  obtain ⟨hw_adj, hw_part⟩ := mem_inter.mp hw
  obtain ⟨z, huz, hwz⟩ := data.hcommon i u hu_part w hw_part
  let w₂ : G.Walk x y :=
    Walk.cons (data.hG'_le ((mem_dataNeighborFinset data x u).mp hu_adj))
      (Walk.cons huz (Walk.cons hwz.symm
        (Walk.cons (data.hG'_le ((mem_dataNeighborFinset data y w).mp hw_adj)).symm .nil)))
  have hk2 : 2 ≤ k := by
    have := Nat.odd_iff.mp hw₁_odd
    omega
  have hw₁_le' : w₁.length ≤ 2 * k - 3 := by
    have := Nat.odd_iff.mp hw₁_odd
    omega
  have hw₂_len : w₂.length = 4 := rfl
  have hodd' : Odd (w₁.length + w₂.length) := by
    simpa [hw₂_len] using hw₁_odd.add_even (by decide : Even 4)
  have hsub : 2 * k - 3 + 4 = 2 * k + 1 := by omega
  have hle' : w₁.length + w₂.length ≤ 2 * k + 1 := by linarith
  exact false_of_odd_walk_pair hfree w₁ w₂ hodd' hle'

/-- Claim `cl:large-supports`: $|\mathrm{supp}(Q_j)| \ge 2(1/(3s) + \varepsilon - 6\eta)p$
for every $j \in [s]$. -/
private lemma card_supp_ge {n k s : ℕ} (hk : 2 ≤ k) (hs : 3 ≤ s) {G : SimpleGraph (Fin n)}
    (hfree : FamilyFree (oddCycleFamily (2 * k + 1)) G) {ε : ℝ} (hε : 0 < ε)
    (data : DomRegularData G s ε (ε / 7)) (q_rep : Fin s → Fin n)
    (hback : BackWalkSpec k hε G data q_rep) (j : Fin s) :
    2 * (1 / (3 * (s : ℝ)) + ε - 6 * (ε / 7)) * (data.p : ℝ) ≤
      ((vertSupp data (q_rep j)).card : ℝ) := by
  let η : ℝ := ε / 7
  have hη : 0 < η := by positivity
  have hmR : (0 : ℝ) < (data.m : ℝ) := Nat.cast_pos.mpr data.hm_pos
  obtain ⟨x, y, w₁, hw₁_len, hprof_x, hprof_y⟩ := hback j
  have hmu_le_half : ∀ i : Fin data.p, muVal data (q_rep j) i ≤ 1 / 2 := by
    intro i
    by_contra hgt
    push Not at hgt
    have hgt_x : 1 / 2 < muVal data x i := by rwa [muVal_eq_of_degProfile_eq hη data hprof_x i]
    have hgt_y : 1 / 2 < muVal data y i := by rwa [muVal_eq_of_degProfile_eq hη data hprof_y i]
    have hcx : (1 / 2) * (data.m : ℝ) <
        ((dataNeighborFinset data x ∩ data.part i).card : ℝ) :=
      lt_of_lt_of_le (mul_lt_mul_of_pos_right hgt_x hmR) (muVal_mul_m_le hη data x i)
    have hcy : (1 / 2) * (data.m : ℝ) <
        ((dataNeighborFinset data y ∩ data.part i).card : ℝ) :=
      lt_of_lt_of_le (mul_lt_mul_of_pos_right hgt_y hmR) (muVal_mul_m_le hη data y i)
    have hsum_gt : data.m <
        (dataNeighborFinset data x ∩ data.part i).card +
          (dataNeighborFinset data y ∩ data.part i).card := by
      have hsumR : (data.m : ℝ) <
          ((dataNeighborFinset data x ∩ data.part i).card : ℝ) +
            ((dataNeighborFinset data y ∩ data.part i).card : ℝ) := by linarith
      exact Nat.cast_lt.mp (by push_cast; exact hsumR)
    have hinter_ne :
        ((dataNeighborFinset data x ∩ data.part i) ∩
          (dataNeighborFinset data y ∩ data.part i)).Nonempty := by
      rw [← Finset.card_pos]
      have hunion_le :
          ((dataNeighborFinset data x ∩ data.part i) ∪
            (dataNeighborFinset data y ∩ data.part i)).card ≤ data.m :=
        (card_le_card (union_subset inter_subset_right inter_subset_right)).trans
          (data.hpart_card i).le
      have hinc := card_union_add_card_inter
        (dataNeighborFinset data x ∩ data.part i) (dataNeighborFinset data y ∩ data.part i)
      omega
    obtain ⟨z, hz⟩ := hinter_ne
    obtain ⟨hzx, hzy⟩ := mem_inter.mp hz
    let w₂ : G.Walk x y :=
      Walk.cons (data.hG'_le ((mem_dataNeighborFinset data x z).mp (mem_inter.mp hzx).1))
        (Walk.cons (data.hG'_le ((mem_dataNeighborFinset data y z).mp (mem_inter.mp hzy).1)).symm
          .nil)
    exact @false_of_odd_walk_pair _ G k hfree _ _ w₁ w₂
      ⟨k, by simp [w₂, hw₁_len]; omega⟩
      (by simp [w₂, hw₁_len]; omega)
  have hsum_eq : ∑ i : Fin data.p, muVal data (q_rep j) i =
      ∑ i ∈ vertSupp data (q_rep j), muVal data (q_rep j) i := by
    symm
    refine Finset.sum_subset (subset_univ _) fun i _ hi ↦ ?_
    rw [mem_vertSupp_iff] at hi
    exact le_antisymm (not_lt.mp hi) (muVal_nonneg hη data (q_rep j) i)
  have h2sum : 2 * ∑ i ∈ vertSupp data (q_rep j), muVal data (q_rep j) i ≤
      ((vertSupp data (q_rep j)).card : ℝ) := by
    calc 2 * ∑ i ∈ vertSupp data (q_rep j), muVal data (q_rep j) i
      _ = ∑ i ∈ vertSupp data (q_rep j), 2 * muVal data (q_rep j) i := Finset.mul_sum _ _ _
      _ ≤ ∑ _i ∈ vertSupp data (q_rep j), (1 : ℝ) :=
          Finset.sum_le_sum fun i _ ↦ by linarith [hmu_le_half i]
      _ = ((vertSupp data (q_rep j)).card : ℝ) := by simp
  have hbase := sum_muVal_ge hs hε data (q_rep j)
  linarith [hsum_eq ▸ hbase]

/-- Claim `cl:supp-edgeless`: there is no $G'$-edge between $V_i$ and $V_{i'}$ for any
$i, i' \in \bigcup_{j \in [s]} \mathrm{supp}(Q_j)$. -/
private lemma supp_edgeless {n k s : ℕ} (hk : 2 ≤ k) {G : SimpleGraph (Fin n)}
    (hfree : FamilyFree (oddCycleFamily (2 * k + 1)) G) {ε : ℝ} (hε : 0 < ε)
    (data : DomRegularData G s ε (ε / 7)) (q_rep : Fin s → Fin n)
    (heven_bw : EvenWalkBetweenSpec k hε G data q_rep)
    {j j' : Fin s} {i i' : Fin data.p}
    (hi : i ∈ vertSupp data (q_rep j)) (hi' : i' ∈ vertSupp data (q_rep j'))
    {u w : Fin n} (hu : u ∈ data.part i) (hw : w ∈ data.part i') :
    ¬ data.G'.Adj u w := by
  let _ := data.decG'
  intro hadj
  let η : ℝ := ε / 7
  have hη : 0 < η := by positivity
  obtain ⟨hne, hdens⟩ := hdens_of_part_edge data hu hw hadj
  obtain ⟨hunif, _⟩ := data.hunif hne
  rw [mem_vertSupp_iff] at hi hi'
  by_cases hjj' : j = j'
  · subst hjj'
    let x := q_rep j
    have hA : (data.part i).card * η ≤ (dataNeighborFinset data x ∩ data.part i).card := by
      rw [data.hpart_card i, mul_comm]
      exact (pos_muVal_iff hη data x i).mp hi
    have hB : (data.part i').card * η ≤ (dataNeighborFinset data x ∩ data.part i').card := by
      rw [data.hpart_card i', mul_comm]
      exact (pos_muVal_iff hη data x i').mp hi'
    obtain ⟨a, ha, b, hb, hab⟩ := exists_edge_between_of_isUniform_of_large data.G' hη
      inter_subset_right inter_subset_right hunif hdens hA hB
    let w₁ : G.Walk x b := Walk.cons (data.hG'_le ((mem_dataNeighborFinset data x b).mp
      (mem_inter.mp hb).1)) .nil
    let w₂ : G.Walk x b :=
      Walk.cons (data.hG'_le ((mem_dataNeighborFinset data x a).mp (mem_inter.mp ha).1))
        (Walk.cons (data.hG'_le hab) .nil)
    have hw₁_len : w₁.length = 1 := rfl
    have hw₂_len : w₂.length = 2 := rfl
    have hodd' : Odd (w₁.length + w₂.length) := ⟨1, by linarith⟩
    have hle' : w₁.length + w₂.length ≤ 2 * k + 1 := by linarith
    exact false_of_odd_walk_pair hfree w₁ w₂ hodd' hle'
  · obtain ⟨x, y, w₁, hw₁_even, hw₁_le, hprof_x, hprof_y⟩ := heven_bw j j' hjj'
    have hmu_x : 0 < muVal data x i := by rwa [muVal_eq_of_degProfile_eq hη data hprof_x i]
    have hmu_y : 0 < muVal data y i' := by rwa [muVal_eq_of_degProfile_eq hη data hprof_y i']
    have hA : (data.part i).card * η ≤ (dataNeighborFinset data x ∩ data.part i).card := by
      rw [data.hpart_card i, mul_comm]
      exact (pos_muVal_iff hη data x i).mp hmu_x
    have hB : (data.part i').card * η ≤ (dataNeighborFinset data y ∩ data.part i').card := by
      rw [data.hpart_card i', mul_comm]
      exact (pos_muVal_iff hη data y i').mp hmu_y
    obtain ⟨a, ha, b, hb, hab⟩ := exists_edge_between_of_isUniform_of_large data.G' hη
      inter_subset_right inter_subset_right hunif hdens hA hB
    let w₂ : G.Walk x y :=
      Walk.cons (data.hG'_le ((mem_dataNeighborFinset data x a).mp (mem_inter.mp ha).1))
        (Walk.cons (data.hG'_le hab)
          (Walk.cons (data.hG'_le ((mem_dataNeighborFinset data y b).mp (mem_inter.mp hb).1)).symm
            .nil))
    have hw₂_len : w₂.length = 3 := rfl
    have hodd' : Odd (w₁.length + w₂.length) := by
      simpa [hw₂_len] using hw₁_even.add_odd (by decide : Odd 3)
    have hsub : 2 * k - 2 + 3 = 2 * k + 1 := by omega
    have hle' : w₁.length + w₂.length ≤ 2 * k + 1 := by linarith
    exact false_of_odd_walk_pair hfree w₁ w₂ hodd' hle'

/-- Claim `cl:supp2-disjoint`: the second supports $\mathrm{supp}^2(Q_1), \dots,
\mathrm{supp}^2(Q_s)$ are pairwise disjoint. -/
private lemma supp2_pairwise_disjoint {n k s : ℕ} {G : SimpleGraph (Fin n)}
    (hfree : FamilyFree (oddCycleFamily (2 * k + 1)) G) {ε : ℝ} (hε : 0 < ε)
    (data : DomRegularData G s ε (ε / 7)) (q_rep : Fin s → Fin n)
    (hodd_bw : OddWalkBetweenSpec k hε G data q_rep) :
    Pairwise (Disjoint on fun j : Fin s ↦ secondSupp data (vertSupp data (q_rep j))) := by
  let _ := data.decG'
  let η : ℝ := ε / 7
  have hη : 0 < η := by positivity
  have hmR : (0 : ℝ) < (data.m : ℝ) := Nat.cast_pos.mpr data.hm_pos
  intro j j' hne
  dsimp only [Function.onFun]
  rw [Finset.disjoint_left]
  intro ℓ hℓ hℓ'
  obtain ⟨i, hi, u₁, hu₁_ℓ, w₁_v, hw₁_i, hadj₁⟩ :=
    (mem_secondSupp_iff data (vertSupp data (q_rep j)) ℓ).mp hℓ
  obtain ⟨i', hi', u₂, hu₂_ℓ, w₂_v, hw₂_i', hadj₂⟩ :=
    (mem_secondSupp_iff data (vertSupp data (q_rep j')) ℓ).mp hℓ'
  obtain ⟨hiℓ_ne, hdens_iℓ⟩ := hdens_of_part_edge data hw₁_i hu₁_ℓ hadj₁.symm
  obtain ⟨hunif_iℓ, _⟩ := data.hunif hiℓ_ne
  obtain ⟨hℓi'_ne, hdens_ℓi'⟩ := hdens_of_part_edge data hu₂_ℓ hw₂_i' hadj₂
  obtain ⟨hunif_ℓi', _⟩ := data.hunif hℓi'_ne
  obtain ⟨x, y, w₁, hw₁_odd, hw₁_le, hprof_x, hprof_y⟩ := hodd_bw j j' hne
  rw [mem_vertSupp_iff] at hi hi'
  have hmu_x : 0 < muVal data x i := by rwa [muVal_eq_of_degProfile_eq hη data hprof_x i]
  have hmu_y : 0 < muVal data y i' := by rwa [muVal_eq_of_degProfile_eq hη data hprof_y i']
  have hAx : η * (data.m : ℝ) ≤ ((dataNeighborFinset data x ∩ data.part i).card : ℝ) :=
    (pos_muVal_iff hη data x i).mp hmu_x
  have hBy : (data.part i').card * η ≤ ((dataNeighborFinset data y ∩ data.part i').card : ℝ) := by
    rw [data.hpart_card i', mul_comm]
    exact (pos_muVal_iff hη data y i').mp hmu_y
  have hsparse := card_sparse_vertices_lt_of_isUniform data.G' hη
    (Finset.card_pos.mp (by rw [data.hpart_card i]; exact data.hm_pos))
    (Finset.card_pos.mp (by rw [data.hpart_card ℓ]; exact data.hm_pos))
    (data.hpart_disj hiℓ_ne) hunif_iℓ hdens_iℓ
  rw [data.hpart_card i, data.hpart_card ℓ] at hsparse
  set sparse := (data.part i).filter
    fun u ↦ ((data.G'.neighborFinset u ∩ data.part ℓ).card : ℝ) < η * (data.m : ℝ)
  have hnonsparse : ((dataNeighborFinset data x ∩ data.part i) \ sparse).Nonempty := by
    rw [← Finset.card_pos]
    have hlt : sparse.card < (dataNeighborFinset data x ∩ data.part i).card := by
      have hltR : (sparse.card : ℝ) < ((dataNeighborFinset data x ∩ data.part i).card : ℝ) :=
        lt_of_lt_of_le hsparse hAx
      exact Nat.cast_lt.mp hltR
    have hle : (dataNeighborFinset data x ∩ data.part i).card ≤
        ((dataNeighborFinset data x ∩ data.part i) \ sparse).card + sparse.card := by
      calc (dataNeighborFinset data x ∩ data.part i).card
        _ ≤ (((dataNeighborFinset data x ∩ data.part i) \ sparse) ∪ sparse).card :=
            card_le_card fun z hz ↦ by by_cases hzs : z ∈ sparse <;> simp [hz, hzs]
        _ ≤ ((dataNeighborFinset data x ∩ data.part i) \ sparse).card + sparse.card :=
            card_union_le _ _
    omega
  obtain ⟨z, hz⟩ := hnonsparse
  obtain ⟨hz_nx, hz_not_sp⟩ := mem_sdiff.mp hz
  obtain ⟨hz_adj, hz_part⟩ := mem_inter.mp hz_nx
  have hz_dense :
      (data.part ℓ).card * η ≤ ((dataNeighborFinset data z ∩ data.part ℓ).card : ℝ) := by
    rw [data.hpart_card ℓ, mul_comm]
    by_contra hlt
    push Not at hlt
    have hlt' : ((data.G'.neighborFinset z ∩ data.part ℓ).card : ℝ) < η * (data.m : ℝ) := by
      have heq : data.G'.neighborFinset z = dataNeighborFinset data z := by
        ext w
        simp [mem_dataNeighborFinset]
      rwa [heq]
    exact hz_not_sp (mem_filter.mpr ⟨hz_part, hlt'⟩)
  obtain ⟨a, ha, b, hb, hab⟩ := exists_edge_between_of_isUniform_of_large data.G' hη
    inter_subset_right inter_subset_right hunif_ℓi' hdens_ℓi' hz_dense hBy
  let w₂ : G.Walk x y :=
    Walk.cons (data.hG'_le ((mem_dataNeighborFinset data x z).mp hz_adj))
      (Walk.cons (data.hG'_le ((mem_dataNeighborFinset data z a).mp (mem_inter.mp ha).1))
        (Walk.cons (data.hG'_le hab)
          (Walk.cons (data.hG'_le ((mem_dataNeighborFinset data y b).mp (mem_inter.mp hb).1)).symm
            .nil)))
  have hk2 : 2 ≤ k := by
    have := Nat.odd_iff.mp hw₁_odd
    omega
  have hw₁_le' : w₁.length ≤ 2 * k - 3 := by
    have := Nat.odd_iff.mp hw₁_odd
    omega
  have hw₂_len : w₂.length = 4 := rfl
  have hodd' : Odd (w₁.length + w₂.length) := by
    simpa [hw₂_len] using hw₁_odd.add_even (by decide : Even 4)
  have hsub : 2 * k - 3 + 4 = 2 * k + 1 := by omega
  have hle' : w₁.length + w₂.length ≤ 2 * k + 1 := by linarith
  exact false_of_odd_walk_pair hfree w₁ w₂ hodd' hle'

/-- Claim `cl:size-supp2`: $|\mathrm{supp}^2(Q_j)| \ge (1/(3s) + \varepsilon - 6\eta)p$
for every $j \in [s]$. -/
private lemma card_supp2_ge {n k s : ℕ} (hk : 2 ≤ k) (hs : 3 ≤ s) {G : SimpleGraph (Fin n)}
    (hfree : FamilyFree (oddCycleFamily (2 * k + 1)) G) {ε : ℝ} (hε : 0 < ε)
    (data : DomRegularData G s ε (ε / 7)) (q_rep : Fin s → Fin n)
    (hback : BackWalkSpec k hε G data q_rep) (j : Fin s) :
    (1 / (3 * (s : ℝ)) + ε - 6 * (ε / 7)) * (data.p : ℝ) ≤
      ((secondSupp data (vertSupp data (q_rep j))).card : ℝ) := by
  let η : ℝ := ε / 7
  have hη : 0 < η := by positivity
  have hmR : (0 : ℝ) < (data.m : ℝ) := Nat.cast_pos.mpr data.hm_pos
  have hpR : (0 : ℝ) < (data.p : ℝ) := Nat.cast_pos.mpr data.hp_pos
  have hθ_pos : 0 < 1 / (3 * (s : ℝ)) + ε - 6 * η := by
    have : (0 : ℝ) ≤ 1 / (3 * (s : ℝ)) := by positivity
    dsimp only [η]
    linarith
  have hsupp_ne : (vertSupp data (q_rep j)).Nonempty := by
    rw [← Finset.card_pos]
    have hposR : (0 : ℝ) < ((vertSupp data (q_rep j)).card : ℝ) :=
      lt_of_lt_of_le (mul_pos (mul_pos (by norm_num) hθ_pos) hpR)
        (card_supp_ge hk hs hfree hε data q_rep hback j)
    exact Nat.cast_pos.mp hposR
  obtain ⟨i, hi⟩ := hsupp_ne
  have hpart_ne : (data.part i).Nonempty :=
    Finset.card_pos.mp (by rw [data.hpart_card i]; exact data.hm_pos)
  obtain ⟨v, hv⟩ := hpart_ne
  have hsub : vertSupp data v ⊆ secondSupp data (vertSupp data (q_rep j)) := by
    intro i' hi'
    rw [mem_vertSupp_iff] at hi'
    have hcard_pos : 0 < (dataNeighborFinset data v ∩ data.part i').card :=
      Nat.cast_pos.mp (lt_of_lt_of_le (mul_pos hη hmR) ((pos_muVal_iff hη data v i').mp hi'))
    obtain ⟨u, hu⟩ := Finset.card_pos.mp hcard_pos
    obtain ⟨hu_adj, hu_part⟩ := mem_inter.mp hu
    exact (mem_secondSupp_iff data (vertSupp data (q_rep j)) i').mpr
      ⟨i, hi, u, hu_part, v, hv, ((mem_dataNeighborFinset data v u).mp hu_adj).symm⟩
  have hle : ((vertSupp data v).card : ℝ) ≤
      ((secondSupp data (vertSupp data (q_rep j))).card : ℝ) :=
    Nat.cast_le.mpr (card_le_card hsub)
  exact (card_vertSupp_ge hs hε data v).trans hle

/-- Claim `cl:all-disjoint` and final counting contradiction: the $2s$ disjoint sets
$\mathrm{supp}(Q_1), \dots, \mathrm{supp}(Q_s), \mathrm{supp}^2(Q_1), \dots,
\mathrm{supp}^2(Q_s)$ cannot all fit inside $[p]$. -/
private lemma false_of_lifted_walks {n k s : ℕ} (hk : 2 ≤ k) (hs : 3 ≤ s)
    {G : SimpleGraph (Fin n)} (hfree : FamilyFree (oddCycleFamily (2 * k + 1)) G)
    {ε : ℝ} (hε : 0 < ε) (data : DomRegularData G s ε (ε / 7))
    (q_rep : Fin s → Fin n)
    (hback : BackWalkSpec k hε G data q_rep)
    (hbetween : ∀ j j', j ≠ j' →
      (∃ (x y : Fin n) (w : G.Walk x y),
        Even w.length ∧ w.length ≤ 2 * k - 2 ∧
        degProfile (by positivity : 0 < ε / 7) data x =
          degProfile (by positivity : 0 < ε / 7) data (q_rep j) ∧
        degProfile (by positivity : 0 < ε / 7) data y =
          degProfile (by positivity : 0 < ε / 7) data (q_rep j')) ∧
      (∃ (x y : Fin n) (w : G.Walk x y),
        Odd w.length ∧ w.length ≤ 2 * k - 2 ∧
        degProfile (by positivity : 0 < ε / 7) data x =
          degProfile (by positivity : 0 < ε / 7) data (q_rep j) ∧
        degProfile (by positivity : 0 < ε / 7) data y =
          degProfile (by positivity : 0 < ε / 7) data (q_rep j'))) :
    False := by
  have heven_bw : EvenWalkBetweenSpec k hε G data q_rep := fun j j' hne ↦ (hbetween j j' hne).1
  have hodd_bw : OddWalkBetweenSpec k hε G data q_rep := fun j j' hne ↦ (hbetween j j' hne).2
  let η : ℝ := ε / 7
  have hpR : (0 : ℝ) < (data.p : ℝ) := Nat.cast_pos.mpr data.hp_pos
  have hsR : (3 : ℝ) ≤ (s : ℝ) := Nat.cast_le.mpr hs
  let θ : ℝ := 1 / (3 * (s : ℝ)) + ε - 6 * η
  let supp : Fin s → Finset (Fin data.p) := fun j ↦ vertSupp data (q_rep j)
  let supp2 : Fin s → Finset (Fin data.p) := fun j ↦ secondSupp data (supp j)
  have hsupp_disj := supp_pairwise_disjoint hfree hε data q_rep hodd_bw
  have hsupp2_disj := supp2_pairwise_disjoint hfree hε data q_rep hodd_bw
  have hsupp_disj_supp2 : ∀ j j' : Fin s, Disjoint (supp j) (supp2 j') := by
    intro j j'
    rw [Finset.disjoint_left]
    intro ℓ hℓ hℓ'
    obtain ⟨i', hi', u, hu_ℓ, w, hw_i', hadj⟩ := (mem_secondSupp_iff data (supp j') ℓ).mp hℓ'
    exact supp_edgeless hk hfree hε data q_rep heven_bw hℓ hi' hu_ℓ hw_i' hadj
  let bigUnion : Finset (Fin data.p) := univ.biUnion (fun j : Fin s ↦ supp j ∪ supp2 j)
  have hbig_card : bigUnion.card = ∑ j : Fin s, ((supp j).card + (supp2 j).card) := by
    rw [card_biUnion]
    · refine Finset.sum_congr rfl fun j _ ↦ ?_
      exact card_union_of_disjoint (hsupp_disj_supp2 j j)
    · intro j _ j' _ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_union_left, Finset.disjoint_union_right, Finset.disjoint_union_right]
      exact ⟨⟨hsupp_disj hne, hsupp_disj_supp2 j j'⟩,
        ⟨(hsupp_disj_supp2 j' j).symm, hsupp2_disj hne⟩⟩
  have hbig_le_p : (bigUnion.card : ℝ) ≤ (data.p : ℝ) := by
    have h1 : bigUnion.card ≤ data.p := by
      simpa using card_le_univ bigUnion
    exact_mod_cast h1
  have hbig_ge : (s : ℝ) * (3 * θ * (data.p : ℝ)) ≤ (bigUnion.card : ℝ) := by
    have hcardR : (bigUnion.card : ℝ) =
        ∑ j : Fin s, (((supp j).card : ℝ) + ((supp2 j).card : ℝ)) := by
      exact_mod_cast hbig_card
    rw [hcardR]
    calc (s : ℝ) * (3 * θ * (data.p : ℝ))
      _ = ∑ _j : Fin s, 3 * θ * (data.p : ℝ) := by
          rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
      _ ≤ ∑ j : Fin s, (((supp j).card : ℝ) + ((supp2 j).card : ℝ)) :=
          Finset.sum_le_sum fun j _ ↦ by
            dsimp only [θ, η]
            linarith [card_supp_ge hk hs hfree hε data q_rep hback j,
              card_supp2_ge hk hs hfree hε data q_rep hback j]
  have hs_pos : (0 : ℝ) < (s : ℝ) := by linarith
  have hfinal : (s : ℝ) * (3 * θ * (data.p : ℝ)) =
      (1 + 3 * (s : ℝ) * ε / 7) * (data.p : ℝ) := by
    dsimp only [θ, η]
    field_simp
    ring
  rw [hfinal] at hbig_ge
  have hpos3 : 0 < 3 * (s : ℝ) * ε / 7 := by positivity
  have hgt_p : (data.p : ℝ) < (1 + 3 * (s : ℝ) * ε / 7) * (data.p : ℝ) := by
    nlinarith
  linarith

/-! ### 5. Main Upper Bound Theorem (Proposition `prop:proof-upper-bound`) -/

/-- For every $k \ge 2$, $t \ge 3$, and $\varepsilon > 0$, `IsAsymHomAdmissible` holds for
$\mathcal{F}_1 = \{C_3, \dots, C_{2k+1}\}$ and
$\mathcal{F}_2 = \{C_3, \dots, C_{2k-3}, \Gamma_{k-2}^t\}$ at density
$\frac{1}{3|V(\Gamma_{k-2}^t)|} + \varepsilon$. -/
theorem isAsymHomAdmissible_iteratedGenMycielski (k t : ℕ) (hk : 2 ≤ k) (ht : 3 ≤ t)
    {ε : ℝ} (hε : 0 < ε) :
    IsAsymHomAdmissible (oddCycleFamily (2 * k + 1))
      (insert (toFinPattern (iteratedGenMycielski (k - 2) t))
        (oddCycleFamily (2 * k - 3)))
      (1 / (3 * (Fintype.card (IteratedGenMycielskiVert (k - 2) t) : ℝ)) + ε) := by
  let ℱ₁ := oddCycleFamily (2 * k + 1)
  let ℱ₂ := insert (toFinPattern (iteratedGenMycielski (k - 2) t)) (oddCycleFamily (2 * k - 3))
  set s := Fintype.card (IteratedGenMycielskiVert (k - 2) t)
  have hs : 3 ≤ s := three_le_card_iteratedGenMycielskiVert (k - 2) t ht
  by_cases h_ge_one : 1 ≤ 1 / (3 * (s : ℝ)) + ε
  · exact (isAsymHomAdmissible_one fun p hp ↦
      (pattern_nonempty_preconnected k t ht p hp).1).mono h_ge_one
  · push Not at h_ge_one
    set η : ℝ := ε / 7
    have hη : 0 < η := by positivity
    obtain ⟨M, hM⟩ := exists_dom_regular_partition hs hε h_ge_one.le
    let K_prof : ℕ := Nat.floor (1 / η) + 1
    let N₀ : ℕ := max 1 (towerBound (K_prof ^ M) (k - 1))
    refine exists_uniform_target_of_bounded_target
      (pattern_nonempty_preconnected k t ht) N₀ fun n G _ hG hdeg ↦ ?_
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · refine ⟨1, ⊥, le_max_left 1 _, fun p hp ⟨φ⟩ ↦ ?_,
        ⟨⟨Fin.elim0, fun {a} _ ↦ Fin.elim0 a⟩⟩⟩
      obtain ⟨hp_pos, _, hdeg_p⟩ := pattern_nonempty_preconnected k t ht p hp
      obtain ⟨w, hadj⟩ := hdeg_p ⟨0, hp_pos⟩
      exact φ.toHom.map_rel hadj
    · obtain ⟨data, hp_le⟩ := hM hn G hdeg
      let eProf : (Fin data.p → Fin K_prof) ≃ Fin (Fintype.card (Fin data.p → Fin K_prof)) :=
        Fintype.equivFin _
      let embedProf : Fin (Fintype.card (Fin data.p → Fin K_prof)) ↪ Fin (K_prof ^ M) :=
        Fin.castLEEmb (by
          rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
          exact Nat.pow_le_pow_right (Nat.succ_pos _) hp_le)
      let profile : Fin n → Fin (K_prof ^ M) := fun v ↦ embedProf (eProf (degProfile hη data v))
      have hindep : ∀ u v : Fin n, profile u = profile v → ¬ G.Adj u v := by
        intro u v hprof
        have hdeg_eq : degProfile hη data u = degProfile hη data v :=
          eProf.injective (embedProf.injective hprof)
        exact not_adj_of_degProfile_eq hk hs hG hε data hdeg_eq
      obtain ⟨N_quot, quotGraph, hN_le, hhom, hlifts⟩ :=
        exists_quotient_hom_and_lifted_walks hk ht G profile hindep
      refine ⟨N_quot, quotGraph, hN_le.trans (le_max_right 1 _), ?_, hhom⟩
      by_contra hnot_free
      obtain ⟨q_rep, hback, hbetween⟩ := hlifts hnot_free
      exact false_of_lifted_walks hk hs hG hε data q_rep
        (fun j ↦ by
          obtain ⟨x, y, w, hwlen, hx, hy⟩ := hback j
          exact ⟨x, y, w, hwlen,
            eProf.injective (embedProf.injective hx),
            eProf.injective (embedProf.injective hy)⟩)
        (fun j j' hne ↦ by
          obtain ⟨⟨xe, ye, we, hev, helen, hxe, hye⟩,
            ⟨xo, yo, wo, hodd, holen, hxo, hyo⟩⟩ := hbetween j j' hne
          exact ⟨⟨xe, ye, we, hev, helen,
              eProf.injective (embedProf.injective hxe),
              eProf.injective (embedProf.injective hye)⟩,
            ⟨xo, yo, wo, hodd, holen,
              eProf.injective (embedProf.injective hxo),
              eProf.injective (embedProf.injective hyo)⟩⟩)

/-- **Proposition `prop:proof-upper-bound`**: for every $k \ge 2$ and $t \ge 3$,
$$\delta_{\hom}(\{C_3, C_5, \ldots, C_{2k+1}\}, \{C_3, \ldots, C_{2k-3}, \Gamma_{k-2}^t\})
\le \frac{1}{3|V(\Gamma_{k-2}^t)|}.$$ -/
theorem asymHomThreshold_iteratedGenMycielski_le (k t : ℕ) (hk : 2 ≤ k) (ht : 3 ≤ t) :
    asymHomThreshold (oddCycleFamily (2 * k + 1))
      (insert (toFinPattern (iteratedGenMycielski (k - 2) t))
        (oddCycleFamily (2 * k - 3))) ≤
      1 / (3 * (Fintype.card (IteratedGenMycielskiVert (k - 2) t) : ℝ)) :=
  asymHomThreshold_le_of_forall_gt (by positivity) fun ε hε ↦
    isAsymHomAdmissible_iteratedGenMycielski k t hk ht hε

end Papers.arxiv_2609_25390
