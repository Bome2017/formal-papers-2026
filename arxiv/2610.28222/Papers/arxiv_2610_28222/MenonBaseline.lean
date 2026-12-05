module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Qingcheng Zeng, Yumei Xue, Cheng Zeng,
   Dehui Wang, "Secure Domination in Odd-order Sierpinski Graphs", arXiv:2610.28222 (v1),
   https://arxiv.org/abs/2610.28222. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SimpleGraph.SecureDomination
public import Papers.arxiv_2610_28222.Defs

import PaperLib.Combinatorics.EdgeColoring.Factorization
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Int.ModEq
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Papers.arxiv_2610_28222.LocalInequalities

/-!
# Known Baseline Values for Security and Secure Domination in Sierpiński Graphs

This file proves all four baseline formulas of Menon, Chithra, and Savitha (`[MCS2023]`):

- $s(S_k^n) = k - 1$ for $n, k > 1$;
- $\gamma_s(S_k^n) = k^n / 2$ for $n, k \ge 1$ with $k$ even;
- $\gamma_s(S_k^2) = k \lceil k / 2 \rceil - 1$ for odd $k > 1$;
- $\gamma_s(S_k^1) = \gamma_s(K_k) = \lceil k / 2 \rceil$ for $k \ge 1$.

## Main declarations

- `thm_known_menon_securityNumber`: $s(S_k^n) = k - 1$ for $1 < n$ and $1 < k$.
- `thm_known_menon_even`: $\gamma_s(S_k^n) = k^n / 2$ for $1 \le n$, $1 \le k$, and `Even k`.
- `thm_known_menon_two_odd`: $\gamma_s(S_k^2) = k ((k + 1) / 2) - 1$ for $1 < k$ and `Odd k`.
- `thm_known_menon_one`: $\gamma_s(S_k^1) = \gamma_s(K_k) = (k + 1) / 2$ for $1 \le k$.
- `thm_known_menon`: bundled conjunction of all four parts.

## Source correspondence

`Sierpinski_graph_odd_k.tex` (`arXiv:2610.28222v1`, Section 1):
- `\label{thm:known-menon}`: `thm_known_menon_securityNumber`, `thm_known_menon_even`,
  `thm_known_menon_two_odd`, `thm_known_menon_one`, and `thm_known_menon`.


All results are proved under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2610_28222

/-! ### 1. Private Finset, Regular-Factor, and Terminal-Clique Helpers -/

private theorem biUnion_terminalClique_subset_closedNeighbor {k m : ℕ}
    (X : Finset (Fin (m + 1) → Fin k)) :
    (X.image Fin.init).biUnion (terminalClique k m) ⊆
      (sierpinskiGraph k (m + 1)).finsetClosedNeighborFinset X := by
  intro y hy
  obtain ⟨u, hu, hyQ⟩ := Finset.mem_biUnion.mp hy
  obtain ⟨x, hxX, rfl⟩ := Finset.mem_image.mp hu
  rw [(sierpinskiGraph k (m + 1)).mem_finsetClosedNeighborFinset]
  by_cases hyx : y = x
  · exact Or.inl (hyx ▸ hxX)
  · exact Or.inr ⟨x, hxX, terminalClique_isClique k m (Fin.init x) (by simp) hyQ (Ne.symm hyx)⟩

private theorem card_biUnion_terminalClique {k m : ℕ} (T : Finset (Fin m → Fin k)) :
    (T.biUnion (terminalClique k m)).card = T.card * k := by
  rw [Finset.card_biUnion fun u₁ _ u₂ _ hne ↦ terminalClique_disjoint hne]
  simp

private theorem card_biUnion_terminalClique_inter {k m : ℕ}
    (D : Finset (Fin (m + 1) → Fin k)) (T : Finset (Fin m → Fin k)) :
    (T.biUnion (terminalClique k m) ∩ D).card = ∑ u ∈ T, cliqueCount k m D u := by
  have hbi : T.biUnion (terminalClique k m) ∩ D = T.biUnion fun u ↦ D ∩ terminalClique k m u := by
    ext z
    simp only [Finset.mem_inter, Finset.mem_biUnion]
    exact ⟨fun ⟨⟨u, hu, hzu⟩, hzD⟩ ↦ ⟨u, hu, hzD, hzu⟩,
      fun ⟨u, hu, hzD, hzu⟩ ↦ ⟨⟨u, hu, hzu⟩, hzD⟩⟩
  rw [hbi, Finset.card_biUnion fun u₁ _ u₂ _ hne ↦
    (terminalClique_disjoint hne).mono Finset.inter_subset_right Finset.inter_subset_right]
  exact Finset.sum_congr rfl fun u _ ↦ (cliqueCount_def k m D u).symm

private theorem card_biUnion_terminalClique_sdiff {k m : ℕ}
    (D : Finset (Fin (m + 1) → Fin k)) (T : Finset (Fin m → Fin k)) :
    (T.biUnion (terminalClique k m) \ D).card = ∑ u ∈ T, (k - cliqueCount k m D u) := by
  have hbi : T.biUnion (terminalClique k m) \ D = T.biUnion fun u ↦ terminalClique k m u \ D := by
    ext z
    simp only [Finset.mem_sdiff, Finset.mem_biUnion]
    exact ⟨fun ⟨⟨u, hu, hzu⟩, hzD⟩ ↦ ⟨u, hu, hzu, hzD⟩,
      fun ⟨u, hu, hzu, hzD⟩ ↦ ⟨⟨u, hu, hzu⟩, hzD⟩⟩
  rw [hbi, Finset.card_biUnion fun u₁ _ u₂ _ hne ↦
    (terminalClique_disjoint hne).mono Finset.sdiff_subset Finset.sdiff_subset]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  have h := Finset.card_sdiff_add_card_inter (terminalClique k m u) D
  rw [terminalClique_card, Finset.inter_comm, ← cliqueCount_def] at h
  omega

private theorem isDominatingSet_of_forall_cliqueCount_pos {k m : ℕ}
    {D : Finset (Fin (m + 1) → Fin k)} (hpos : ∀ u : Fin m → Fin k, 1 ≤ cliqueCount k m D u) :
    (sierpinskiGraph k (m + 1)).IsDominatingSet (D : Set (Fin (m + 1) → Fin k)) := by
  rw [SimpleGraph.isDominatingSet_iff]
  intro y hyD
  have hne : (D ∩ terminalClique k m (Fin.init y)).Nonempty :=
    Finset.card_pos.mp (by rw [← cliqueCount_def]; exact hpos (Fin.init y))
  obtain ⟨x, hx⟩ := hne
  rw [Finset.mem_inter] at hx
  refine ⟨x, hx.1, terminalClique_isClique k m (Fin.init y) (by simp) hx.2 ?_⟩
  rintro rfl
  exact hyD hx.1

private theorem exists_isKFactor_top_of_two_mul {V : Type*} [Fintype V] {r : ℕ} (hr : 1 ≤ r)
    (hcard : Fintype.card V = 2 * r) :
    ∃ F : SimpleGraph V, (⊤ : SimpleGraph V).IsKFactor F r := by
  classical
  have heven : Even (Fintype.card V) := ⟨r, by omega⟩
  obtain ⟨H, hH⟩ := SimpleGraph.exists_isKFactorization_top_of_even_card heven
  let castIdx : Fin r → Fin (Fintype.card V - 1) := Fin.castLE (by omega)
  let R : SimpleGraph V := ⨆ i : Fin r, H (castIdx i)
  refine ⟨R, SimpleGraph.isKFactor_top_iff.mpr fun v ↦ ?_⟩
  have hfin : R.neighborFinset v =
      Finset.univ.biUnion fun i : Fin r ↦ (H (castIdx i)).neighborFinset v := by
    ext w
    simp only [SimpleGraph.mem_neighborFinset, Finset.mem_biUnion, Finset.mem_univ, true_and, R,
      SimpleGraph.iSup_adj]
  have hdisj : ((Finset.univ : Finset (Fin r)) : Set (Fin r)).PairwiseDisjoint
      fun i : Fin r ↦ (H (castIdx i)).neighborFinset v := by
    intro i _ j _ hij
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro w hwi hwj
    rw [SimpleGraph.mem_neighborFinset] at hwi hwj
    have hcast : castIdx i ≠ castIdx j := fun heq ↦
      hij (Fin.ext (by simpa [castIdx] using congrArg Fin.val heq))
    exact (hH.pairwise_disjoint hcast).le_bot ⟨hwi, hwj⟩
  have hcard_fin : (R.neighborFinset v).card = r := by
    rw [hfin, Finset.card_biUnion hdisj]
    have hterm : ∀ i ∈ (Finset.univ : Finset (Fin r)),
        ((H (castIdx i)).neighborFinset v).card = 1 := fun i _ ↦ by
      rw [SimpleGraph.card_neighborFinset_eq_degree]
      exact (hH.isKFactor _).degree_eq v
    rw [Finset.sum_congr rfl hterm]
    simp
  rw [← R.coe_neighborFinset v, Set.encard_coe_eq_coe_finsetCard, hcard_fin]

private theorem sierpinskiGraph_two_adj_swap {k : ℕ} {x : Fin 2 → Fin k} (hne : x 0 ≠ x 1) :
    (sierpinskiGraph k 2).Adj x (fun t ↦ if t = 0 then x 1 else x 0) := by
  rw [sierpinskiGraph_adj_iff]
  refine ⟨0, fun t ht ↦ absurd ht (Fin.not_lt_zero t), by simpa using hne, fun t ht ↦ ?_⟩
  fin_cases t
  · exact absurd ht (lt_irrefl 0)
  · simp

private theorem fin_snoc_zero {k : ℕ} (u : Fin 1 → Fin k) (a : Fin k) :
    (Fin.snoc u a : Fin 2 → Fin k) 0 = u 0 :=
  Fin.snoc_castSucc (α := fun _ ↦ Fin k) a u 0

private theorem fin_snoc_one {k : ℕ} (u : Fin 1 → Fin k) (a : Fin k) :
    (Fin.snoc u a : Fin 2 → Fin k) 1 = a :=
  Fin.snoc_last (α := fun _ ↦ Fin k) a u

/-! ### 2. Part 1: Security Number of $S_k^n$ -/

/-- Security number of $S_k^n$ for $n > 1$ and $k > 1$: $s(S_k^n) = k - 1$. -/
theorem thm_known_menon_securityNumber {k n : ℕ} (hn : 1 < n) (hk : 1 < k) :
    (sierpinskiGraph k n).securityNumber = k - 1 := by
  rcases n with _ | m
  · omega
  have hm : 1 ≤ m := by omega
  have : Nonempty (Fin (m + 1) → Fin k) := ⟨fun _ ↦ ⟨0, by omega⟩⟩
  refine le_antisymm ?_ ?_
  · let a₀ : Fin k := ⟨0, by omega⟩
    let a₁ : Fin k := ⟨k - 1, by omega⟩
    have ha_ne : a₁ ≠ a₀ := by
      intro h
      have hv := congrArg Fin.val h
      dsimp [a₁, a₀] at hv
      omega
    let u₀ : Fin m → Fin k := extremeVertex k m a₀
    let e₀ : Fin (m + 1) → Fin k := extremeVertex k (m + 1) a₀
    let v₁ : Fin (m + 1) → Fin k := Fin.snoc u₀ a₁
    have he₀_mem : e₀ ∈ terminalClique k m u₀ := by simp [e₀, u₀]
    have hv₁_mem : v₁ ∈ terminalClique k m u₀ := snoc_mem_terminalClique k m u₀ a₁
    have he₀_ne_v₁ : e₀ ≠ v₁ := by
      intro h
      apply ha_ne
      have hlast := congrArg (fun f ↦ f (Fin.last m)) h
      simpa [e₀, v₁] using hlast.symm
    let S : Finset (Fin (m + 1) → Fin k) := (terminalClique k m u₀).erase v₁
    have hScard : S.card = k - 1 := by
      rw [Finset.card_erase_of_mem hv₁_mem, terminalClique_card]
    have he₀S : e₀ ∈ S := Finset.mem_erase.mpr ⟨he₀_ne_v₁, he₀_mem⟩
    have hSne : S.Nonempty := ⟨e₀, he₀S⟩
    have hSsec : (sierpinskiGraph k (m + 1)).IsSecureSet (S : Set (Fin (m + 1) → Fin k)) := by
      classical
      rw [(sierpinskiGraph k (m + 1)).isSecureSet_coe_iff_finsetClosedNeighborFinset]
      refine ⟨hSne, fun X hXne hXS ↦ ?_⟩
      have hXQ : X ⊆ terminalClique k m u₀ := hXS.trans (Finset.erase_subset _ _)
      have hQsub :
          terminalClique k m u₀ ⊆ (sierpinskiGraph k (m + 1)).finsetClosedNeighborFinset X := by
        obtain ⟨x₀, hx₀⟩ := hXne
        intro y hy
        rw [(sierpinskiGraph k (m + 1)).mem_finsetClosedNeighborFinset]
        by_cases hyx : y = x₀
        · exact Or.inl (hyx ▸ hx₀)
        · exact Or.inr ⟨x₀, hx₀, terminalClique_isClique k m u₀ (hXQ hx₀) hy (Ne.symm hyx)⟩
      have hSsub : S ⊆ (sierpinskiGraph k (m + 1)).finsetClosedNeighborFinset X :=
        (Finset.erase_subset _ _).trans hQsub
      rw [Finset.inter_eq_right.mpr hSsub, hScard]
      let outMap : (Fin (m + 1) → Fin k) → (Fin (m + 1) → Fin k) := fun x ↦
        if hx : ¬ IsExtremeVertex k (m + 1) x then outNeighbor hx else x
      let Xne := X.filter fun x ↦ ¬ IsExtremeVertex k (m + 1) x
      have h_sdiff_sub :
          (sierpinskiGraph k (m + 1)).finsetClosedNeighborFinset X \ S ⊆
            insert v₁ (Xne.image outMap) := by
        intro y hy
        rw [Finset.mem_sdiff, (sierpinskiGraph k (m + 1)).mem_finsetClosedNeighborFinset] at hy
        rcases hy.1 with hyX | ⟨x, hxX, hxy⟩
        · exact absurd (hXS hyX) hy.2
        · by_cases hyQ : y ∈ terminalClique k m u₀
          · rw [Finset.mem_insert]
            left
            by_contra hy_ne
            exact hy.2 (Finset.mem_erase.mpr ⟨hy_ne, hyQ⟩)
          · rw [Finset.mem_insert]
            right
            rw [Finset.mem_image]
            have hinit : Fin.init x = u₀ := (mem_terminalClique_iff k m u₀ x).mp (hXQ hxX)
            have hx_ne : ¬ IsExtremeVertex k (m + 1) x :=
              (not_isExtremeVertex_iff_exists_adj_not_mem_terminalClique x).mpr
                ⟨y, by simpa [hinit] using hyQ, hxy⟩
            have hyeq := eq_outNeighbor_of_adj hx_ne (by simpa [hinit] using hyQ) hxy
            refine ⟨x, Finset.mem_filter.mpr ⟨hxX, hx_ne⟩, ?_⟩
            simp only [outMap, dite_eq_left hx_ne, hyeq]
      have hXne_sub : Xne ⊆ S.erase e₀ := by
        intro x hx
        rw [Finset.mem_filter] at hx
        refine Finset.mem_erase.mpr ⟨?_, hXS hx.1⟩
        rintro rfl
        exact hx.2 (isExtremeVertex_extremeVertex k (m + 1) a₀)
      have h_card_le : (insert v₁ (Xne.image outMap)).card ≤ k - 1 := by
        calc (insert v₁ (Xne.image outMap)).card
            ≤ (Xne.image outMap).card + 1 := Finset.card_insert_le _ _
          _ ≤ Xne.card + 1 := Nat.add_le_add_right Finset.card_image_le 1
          _ ≤ (S.erase e₀).card + 1 := Nat.add_le_add_right (Finset.card_le_card hXne_sub) 1
          _ = k - 1 := by rw [Finset.card_erase_of_mem he₀S, hScard]; omega
      exact (Finset.card_le_card h_sdiff_sub).trans h_card_le
    exact hScard ▸ (sierpinskiGraph k (m + 1)).securityNumber_le_of_isSecureSet hSsec
  · obtain ⟨S, hSsec, hScard⟩ :=
      (sierpinskiGraph k (m + 1)).exists_isSecureSet_card_eq_securityNumber
    rw [← hScard]
    classical
    obtain ⟨hSne, hbdh⟩ :=
      ((sierpinskiGraph k (m + 1)).isSecureSet_coe_iff_finsetClosedNeighborFinset S).mp hSsec
    have hcond := hbdh S hSne Finset.Subset.rfl
    have hSsub : S ⊆ (sierpinskiGraph k (m + 1)).finsetClosedNeighborFinset S := by
      intro x hx
      rw [(sierpinskiGraph k (m + 1)).mem_finsetClosedNeighborFinset]
      exact Or.inl hx
    rw [Finset.inter_eq_right.mpr hSsub] at hcond
    set T := S.image Fin.init
    have hTne : T.Nonempty := hSne.image Fin.init
    by_cases hT2 : 2 ≤ T.card
    · have hQsub := biUnion_terminalClique_subset_closedNeighbor (k := k) (m := m) S
      have hQsdiff :
          T.biUnion (terminalClique k m) \ S ⊆
            (sierpinskiGraph k (m + 1)).finsetClosedNeighborFinset S \ S :=
        Finset.sdiff_subset_sdiff hQsub Finset.Subset.rfl
      have hcs := Finset.card_sdiff_add_card_inter (T.biUnion (terminalClique k m)) S
      rw [card_biUnion_terminalClique] at hcs
      have hinter : (T.biUnion (terminalClique k m) ∩ S).card ≤ S.card :=
        Finset.card_le_card Finset.inter_subset_right
      have hle := Finset.card_le_card hQsdiff
      have h2k : 2 * k ≤ T.card * k := Nat.mul_le_mul_right k hT2
      omega
    · have hT1 : T.card = 1 := by
        have hpos : 1 ≤ T.card := Finset.card_pos.mpr hTne
        omega
      obtain ⟨u, huT⟩ := Finset.card_eq_one.mp hT1
      have hSQ : S ⊆ terminalClique k m u := by
        intro x hx
        rw [mem_terminalClique_iff]
        have hxT : Fin.init x ∈ T := Finset.mem_image_of_mem Fin.init hx
        rw [huT, Finset.mem_singleton] at hxT
        exact hxT
      have hQsub :
          terminalClique k m u ⊆ (sierpinskiGraph k (m + 1)).finsetClosedNeighborFinset S := by
        obtain ⟨x₀, hx₀⟩ := hSne
        intro y hy
        rw [(sierpinskiGraph k (m + 1)).mem_finsetClosedNeighborFinset]
        by_cases hyx : y = x₀
        · exact Or.inl (hyx ▸ hx₀)
        · exact Or.inr ⟨x₀, hx₀, terminalClique_isClique k m u (hSQ hx₀) hy (Ne.symm hyx)⟩
      let Sext := S.filter fun x ↦ IsExtremeVertex k (m + 1) x
      let Sne := S.filter fun x ↦ ¬ IsExtremeVertex k (m + 1) x
      have hSext_le : Sext.card ≤ 1 := by
        rw [Finset.card_le_one]
        intro x₁ hx₁ x₂ hx₂
        rw [Finset.mem_filter] at hx₁ hx₂
        obtain ⟨i₁, rfl⟩ := (isExtremeVertex_iff k (m + 1) x₁).mp hx₁.2
        obtain ⟨i₂, rfl⟩ := (isExtremeVertex_iff k (m + 1) x₂).mp hx₂.2
        have hu1 : extremeVertex k m i₁ = u := by
          simpa using (mem_terminalClique_iff k m u _).mp (hSQ hx₁.1)
        have hu2 : extremeVertex k m i₂ = u := by
          simpa using (mem_terminalClique_iff k m u _).mp (hSQ hx₂.1)
        have : NeZero m := ⟨by omega⟩
        have hi : i₁ = i₂ := extremeVertex_injective k m (hu1.trans hu2.symm)
        rw [hi]
      have hpart : Sext.card + Sne.card = S.card :=
        Finset.card_filter_add_card_filter_not _ (s := S)
      let outMap : (Fin (m + 1) → Fin k) → (Fin (m + 1) → Fin k) := fun x ↦
        if hx : ¬ IsExtremeVertex k (m + 1) x then outNeighbor hx else x
      let O := Sne.image outMap
      have hOcard : O.card = Sne.card := by
        refine Finset.card_image_of_injOn fun x₁ hx₁ x₂ hx₂ heq ↦ ?_
        rw [Finset.mem_coe, Finset.mem_filter] at hx₁ hx₂
        dsimp only [outMap] at heq
        rw [dite_eq_left hx₁.2, dite_eq_left hx₂.2] at heq
        by_contra hne
        exact ne_outNeighbor_of_ne hx₁.2 hx₂.2 hne heq
      have hO_notQ : ∀ y ∈ O, y ∉ terminalClique k m u := by
        intro y hy
        obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
        rw [Finset.mem_filter] at hx
        have hinit : Fin.init x = u := (mem_terminalClique_iff k m u x).mp (hSQ hx.1)
        dsimp only [outMap]
        rw [dite_eq_left hx.2]
        simpa [hinit] using outNeighbor_not_mem_terminalClique hx.2
      have hO_sub : O ⊆ (sierpinskiGraph k (m + 1)).finsetClosedNeighborFinset S \ S := by
        intro y hy
        obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
        have hx' := Finset.mem_filter.mp hx
        rw [Finset.mem_sdiff, (sierpinskiGraph k (m + 1)).mem_finsetClosedNeighborFinset]
        refine ⟨Or.inr ⟨x, hx'.1, ?_⟩, fun hyS ↦
          hO_notQ _ (Finset.mem_image_of_mem outMap hx) (hSQ hyS)⟩
        dsimp only [outMap]
        rw [dite_eq_left hx'.2]
        exact adj_outNeighbor hx'.2
      have hQsdiff_sub :
          terminalClique k m u \ S ⊆
            (sierpinskiGraph k (m + 1)).finsetClosedNeighborFinset S \ S :=
        Finset.sdiff_subset_sdiff hQsub Finset.Subset.rfl
      have hdisj : Disjoint (terminalClique k m u \ S) O := by
        rw [Finset.disjoint_left]
        intro y hyQ hyO
        exact hO_notQ y hyO (Finset.mem_sdiff.mp hyQ).1
      have hunion_le :
          (terminalClique k m u \ S).card + O.card ≤
            ((sierpinskiGraph k (m + 1)).finsetClosedNeighborFinset S \ S).card := by
        rw [← Finset.card_union_of_disjoint hdisj]
        exact Finset.card_le_card (Finset.union_subset hQsdiff_sub hO_sub)
      have hQsdiff_card : (terminalClique k m u \ S).card + S.card = k := by
        have h := Finset.card_sdiff_add_card_inter (terminalClique k m u) S
        rw [terminalClique_card, Finset.inter_eq_right.mpr hSQ] at h
        exact h
      have hSpos : 1 ≤ S.card := Finset.card_pos.mpr hSne
      omega

/-! ### 3. Part 2: Secure Domination Number of $S_k^n$ for Even $k$ -/

private theorem even_upper_of_regular_subgraph {k m r : ℕ} (hr : 1 ≤ r) (hk : k = 2 * r)
    (F : SimpleGraph (Fin m → Fin k)) (hFle : F ≤ sierpinskiGraph k m)
    (hF : (⊤ : SimpleGraph (Fin m → Fin k)).IsKFactor F r) :
    (sierpinskiGraph k (m + 1)).secureDominationNumber ≤ k ^ (m + 1) / 2 := by
  classical
  let pairs : Finset ((Fin m → Fin k) × (Fin m → Fin k)) :=
    Finset.univ.filter fun p ↦ F.Adj p.1 p.2
  let toBridge : ((Fin m → Fin k) × (Fin m → Fin k)) → (Fin (m + 1) → Fin k) := fun p ↦
    if h : (sierpinskiGraph k m).Adj p.1 p.2 then bridgeEndpoint h else fun _ ↦ ⟨0, by omega⟩
  let D : Finset (Fin (m + 1) → Fin k) := pairs.image toBridge
  have hmem_D : ∀ {u v} (huv : F.Adj u v), bridgeEndpoint (hFle huv) ∈ D := fun {u v} huv ↦ by
    refine Finset.mem_image.mpr ⟨(u, v), Finset.mem_filter.mpr ⟨Finset.mem_univ _, huv⟩, ?_⟩
    exact dite_eq_left (hFle huv)
  have hD_elim : ∀ {x}, x ∈ D → ∃ u v, ∃ huv : F.Adj u v, x = bridgeEndpoint (hFle huv) := by
    intro x hx
    obtain ⟨⟨u, v⟩, hp, rfl⟩ := Finset.mem_image.mp hx
    have huv : F.Adj u v := (Finset.mem_filter.mp hp).2
    exact ⟨u, v, huv, dite_eq_left (hFle huv)⟩
  have hinj : Set.InjOn toBridge (pairs : Set ((Fin m → Fin k) × (Fin m → Fin k))) := by
    rintro ⟨u₁, v₁⟩ h₁ ⟨u₂, v₂⟩ h₂ heq
    have huv₁ : F.Adj u₁ v₁ := (Finset.mem_filter.mp h₁).2
    have huv₂ : F.Adj u₂ v₂ := (Finset.mem_filter.mp h₂).2
    dsimp only [toBridge] at heq
    rw [dite_eq_left (hFle huv₁), dite_eq_left (hFle huv₂)] at heq
    have hu : u₁ = u₂ := by
      have hi := congrArg Fin.init heq
      simpa using hi
    subst hu
    have hv : v₁ = v₂ := bridgeEndpoint_inj_right (hFle huv₁) (hFle huv₂) heq
    subst hv
    rfl
  have hDcard : D.card = k ^ (m + 1) / 2 := by
    rw [Finset.card_image_of_injOn hinj]
    have hpairs : pairs = Finset.univ.biUnion fun u : Fin m → Fin k ↦
        (F.neighborFinset u).map ⟨fun v ↦ (u, v), fun _ _ h ↦ (Prod.ext_iff.mp h).2⟩ := by
      ext ⟨u, v⟩
      rw [Finset.mem_filter, Finset.mem_biUnion]
      simp only [Finset.mem_univ, true_and, Finset.mem_map, SimpleGraph.mem_neighborFinset]
      exact ⟨fun huv ↦ ⟨u, v, huv, rfl⟩, fun ⟨u', v', huv, heq⟩ ↦ by
        obtain ⟨rfl, rfl⟩ := Prod.ext_iff.mp heq; exact huv⟩
    have hdisj : ((Finset.univ : Finset (Fin m → Fin k)) : Set (Fin m → Fin k)).PairwiseDisjoint
        fun u ↦ (F.neighborFinset u).map
          ⟨fun v ↦ (u, v), fun _ _ h ↦ (Prod.ext_iff.mp h).2⟩ := by
      intro u₁ _ u₂ _ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      rintro ⟨a, b⟩ h1 h2
      rw [Finset.mem_map] at h1 h2
      obtain ⟨_, -, heq1⟩ := h1
      obtain ⟨_, -, heq2⟩ := h2
      exact hne ((Prod.ext_iff.mp heq1).1.trans (Prod.ext_iff.mp heq2).1.symm)
    have hcard_pairs : pairs.card = k ^ m * r := by
      rw [hpairs, Finset.card_biUnion hdisj]
      have hterm : ∀ u ∈ (Finset.univ : Finset (Fin m → Fin k)),
          ((F.neighborFinset u).map
            ⟨fun v ↦ (u, v), fun _ _ h ↦ (Prod.ext_iff.mp h).2⟩).card = r := fun u _ ↦ by
        rw [Finset.card_map, SimpleGraph.card_neighborFinset_eq_degree]
        exact hF.degree_eq u
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, smul_eq_mul, Finset.card_univ,
        Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
    have hmul : k ^ (m + 1) = (k ^ m * r) * 2 := by rw [pow_succ, hk]; ring
    rw [hcard_pairs, hmul, Nat.mul_div_cancel _ (by omega : 0 < 2)]
  have hcnt : ∀ u : Fin m → Fin k, cliqueCount k m D u = r := by
    intro u
    have hinter : D ∩ terminalClique k m u =
        (F.neighborFinset u).image fun v ↦ toBridge (u, v) := by
      ext x
      rw [Finset.mem_inter, mem_terminalClique_iff]
      constructor
      · rintro ⟨hxD, rfl⟩
        rw [Finset.mem_image]
        obtain ⟨u', v, huv, rfl⟩ := hD_elim hxD
        rw [init_bridgeEndpoint]
        exact ⟨v, (SimpleGraph.mem_neighborFinset _ _ _).mpr huv, dite_eq_left (hFle huv)⟩
      · intro hx
        rw [Finset.mem_image] at hx
        obtain ⟨v, hv, rfl⟩ := hx
        rw [SimpleGraph.mem_neighborFinset] at hv
        dsimp only [toBridge]
        rw [dite_eq_left (hFle hv)]
        exact ⟨hmem_D hv, init_bridgeEndpoint (hFle hv)⟩
    rw [cliqueCount_def, hinter, Finset.card_image_of_injOn]
    · rw [SimpleGraph.card_neighborFinset_eq_degree]
      exact hF.degree_eq u
    · intro v₁ hv₁ v₂ hv₂ heq
      rw [Finset.mem_coe, SimpleGraph.mem_neighborFinset] at hv₁ hv₂
      dsimp only [toBridge] at heq
      rw [dite_eq_left (hFle hv₁), dite_eq_left (hFle hv₂)] at heq
      exact bridgeEndpoint_inj_right (hFle hv₁) (hFle hv₂) heq
  have hdom : (sierpinskiGraph k (m + 1)).IsDominatingSet (D : Set (Fin (m + 1) → Fin k)) :=
    isDominatingSet_of_forall_cliqueCount_pos fun u ↦ by rw [hcnt u]; exact hr
  have houtD : ∀ x ∈ D, ∀ y : Fin (m + 1) → Fin k,
      (sierpinskiGraph k (m + 1)).Adj x y → y ∉ terminalClique k m (Fin.init x) → y ∈ D := by
    intro x hxD y hxy hyQ
    obtain ⟨u, v, huv, rfl⟩ := hD_elim hxD
    have hinit : Fin.init (bridgeEndpoint (hFle huv)) = u := init_bridgeEndpoint (hFle huv)
    have hbr_not : bridgeEndpoint (hFle huv).symm ∉ terminalClique k m u := by
      rw [mem_terminalClique_iff, init_bridgeEndpoint]
      exact (hFle huv).ne'
    have hyeq := adj_not_mem_terminalClique_unique (by simpa [hinit] using hyQ) hxy
      (by simpa [hinit] using hbr_not) (bridgeEndpoint_adj_swap (hFle huv))
    rw [hyeq]
    exact hmem_D huv.symm
  have hSne : D.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro hDe
    have hc := hcnt (fun _ ↦ ⟨0, by omega⟩)
    rw [cliqueCount_def, hDe, Finset.empty_inter, Finset.card_empty] at hc
    omega
  have hsec : (sierpinskiGraph k (m + 1)).IsSecureSet (D : Set (Fin (m + 1) → Fin k)) := by
    rw [(sierpinskiGraph k (m + 1)).isSecureSet_coe_iff_finsetClosedNeighborFinset]
    refine ⟨hSne, fun X hXne hXD ↦ ?_⟩
    set T := X.image Fin.init
    set Q_T := T.biUnion (terminalClique k m)
    have hQsub := biUnion_terminalClique_subset_closedNeighbor X
    have h_inter_le :
        T.card * r ≤ ((sierpinskiGraph k (m + 1)).finsetClosedNeighborFinset X ∩ D).card := by
      calc T.card * r
          = ∑ _u ∈ T, r := by simp
        _ = ∑ u ∈ T, cliqueCount k m D u := Finset.sum_congr rfl fun u _ ↦ (hcnt u).symm
        _ = (Q_T ∩ D).card := (card_biUnion_terminalClique_inter D T).symm
        _ ≤ ((sierpinskiGraph k (m + 1)).finsetClosedNeighborFinset X ∩ D).card :=
            Finset.card_le_card (Finset.inter_subset_inter_right hQsub)
    have h_sdiff_sub : (sierpinskiGraph k (m + 1)).finsetClosedNeighborFinset X \ D ⊆ Q_T \ D := by
      intro y hy
      rw [Finset.mem_sdiff, (sierpinskiGraph k (m + 1)).mem_finsetClosedNeighborFinset] at hy
      refine Finset.mem_sdiff.mpr ⟨?_, hy.2⟩
      rcases hy.1 with hyX | ⟨x, hxX, hxy⟩
      · exact Finset.mem_biUnion.mpr ⟨Fin.init y, Finset.mem_image_of_mem Fin.init hyX, by simp⟩
      · by_cases hyQ : y ∈ terminalClique k m (Fin.init x)
        · exact Finset.mem_biUnion.mpr ⟨Fin.init x, Finset.mem_image_of_mem Fin.init hxX, hyQ⟩
        · exact absurd (houtD x (hXD hxX) y hxy hyQ) hy.2
    have h_sdiff_le :
        ((sierpinskiGraph k (m + 1)).finsetClosedNeighborFinset X \ D).card ≤ T.card * r := by
      calc ((sierpinskiGraph k (m + 1)).finsetClosedNeighborFinset X \ D).card
          ≤ (Q_T \ D).card := Finset.card_le_card h_sdiff_sub
        _ = ∑ u ∈ T, (k - cliqueCount k m D u) := card_biUnion_terminalClique_sdiff D T
        _ = ∑ _u ∈ T, r := Finset.sum_congr rfl fun u _ ↦ by rw [hcnt u]; omega
        _ = T.card * r := by simp
    exact h_sdiff_le.trans h_inter_le
  exact hDcard ▸ (sierpinskiGraph k (m + 1)).secureDominationNumber_le_of_isSecureDominatingSet
    (((sierpinskiGraph k (m + 1)).isSecureDominatingSet_iff _).mpr ⟨hsec, hdom⟩)

/-- Secure domination number of $S_k^n$ for even $k \ge 1$ and $n \ge 1$:
$\gamma_s(S_k^n) = k^n / 2$. -/
theorem thm_known_menon_even {k n : ℕ} (hn : 1 ≤ n) (hk : 1 ≤ k) (heven : Even k) :
    (sierpinskiGraph k n).secureDominationNumber = k ^ n / 2 := by
  obtain ⟨r, hr_eq⟩ := heven
  have hr : 1 ≤ r := by omega
  have hk2r : k = 2 * r := by omega
  refine le_antisymm ?_ ?_
  · rcases n with _ | m
    · omega
    by_cases hm0 : m = 0
    · subst hm0
      have : Nonempty (Fin k) := ⟨⟨0, by omega⟩⟩
      rw [(sierpinskiGraph_one_iso k).secureDominationNumber_eq,
        SimpleGraph.secureDominationNumber_top, Fintype.card_fin, pow_one]
      omega
    · rcases m with _ | m'
      · exact absurd rfl hm0
      obtain ⟨R, hR⟩ := exists_isKFactor_top_of_two_mul (V := Fin k) hr
        (by rw [Fintype.card_fin]; exact hk2r)
      let F : SimpleGraph (Fin (m' + 1) → Fin k) :=
        { Adj := fun u v ↦ Fin.init u = Fin.init v ∧ R.Adj (u (Fin.last m')) (v (Fin.last m'))
          symm := ⟨fun _ _ ⟨hi, ha⟩ ↦ ⟨hi.symm, ha.symm⟩⟩
          loopless := ⟨fun _ ⟨_, ha⟩ ↦ R.loopless.irrefl _ ha⟩ }
      have hFle : F ≤ sierpinskiGraph k (m' + 1) := by
        intro u v huv
        rw [← Fin.snoc_init_self u, ← Fin.snoc_init_self v, sierpinskiGraph_snoc_adj_iff]
        exact Or.inl ⟨huv.1, R.ne_of_adj huv.2⟩
      have hF : (⊤ : SimpleGraph (Fin (m' + 1) → Fin k)).IsKFactor F r := by
        classical
        refine SimpleGraph.isKFactor_top_iff.mpr fun u ↦ ?_
        have hfin : F.neighborFinset u =
            (R.neighborFinset (u (Fin.last m'))).image (Fin.snoc (Fin.init u)) := by
          ext v
          rw [SimpleGraph.mem_neighborFinset, Finset.mem_image]
          constructor
          · rintro ⟨hi, ha⟩
            refine ⟨v (Fin.last m'), (SimpleGraph.mem_neighborFinset _ _ _).mpr ha, ?_⟩
            rw [hi, Fin.snoc_init_self]
          · rintro ⟨a, ha, rfl⟩
            rw [SimpleGraph.mem_neighborFinset] at ha
            simpa [F] using ha
        have hinj : Function.Injective (Fin.snoc (Fin.init u) : Fin k → Fin (m' + 1) → Fin k) :=
          fun _ _ h ↦ (Fin.snoc_inj.mp h).2
        rw [← F.coe_neighborFinset u, Set.encard_coe_eq_coe_finsetCard, hfin,
          Finset.card_image_of_injective _ hinj, SimpleGraph.card_neighborFinset_eq_degree,
          hR.degree_eq (u (Fin.last m'))]
      exact even_upper_of_regular_subgraph hr hk2r F hFle hF
  · have hhalf := lem_half (sierpinskiGraph k n)
    rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin] at hhalf
    rcases n with _ | m
    · omega
    have hkn : k ^ (m + 1) = (r * k ^ m) + (r * k ^ m) := by rw [pow_succ', hk2r]; ring
    omega

/-! ### 4. Part 3: Secure Domination Number of $S_k^2$ for Odd $k$ -/

private theorem thm_known_menon_two_odd_upper {k r : ℕ} (hr : 1 ≤ r) (hk : k = 2 * r + 1) :
    (sierpinskiGraph k 2).secureDominationNumber ≤ k * (r + 1) - 1 := by
  classical
  have : NeZero k := ⟨by omega⟩
  have hV0_card : Fintype.card {i : Fin k // i ≠ 0} = 2 * r := by
    rw [Fintype.card_subtype]
    have hfilt : Finset.univ.filter (fun i : Fin k ↦ i ≠ 0) = Finset.univ.erase (0 : Fin k) := by
      ext i; simp
    rw [hfilt, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
    omega
  obtain ⟨F, hF⟩ := exists_isKFactor_top_of_two_mul hr hV0_card
  let P : (Fin 2 → Fin k) → Prop := fun x ↦
    let i := x 0
    let j := x 1
    (i = 0 ∧ 1 ≤ j.val ∧ j.val ≤ r) ∨
    (j = 0 ∧ 1 ≤ i.val ∧ i.val ≤ r) ∨
    (∃ (hi : i ≠ 0) (hj : j ≠ 0), F.Adj ⟨i, hi⟩ ⟨j, hj⟩) ∨
    (i = j ∧ r < i.val)
  let D : Finset (Fin 2 → Fin k) := Finset.univ.filter P
  have hmem_D_iff : ∀ x : Fin 2 → Fin k, x ∈ D ↔ P x := fun x ↦ by simp [D]
  have hcnt_zero : ∀ u : Fin 1 → Fin k, u 0 = 0 → cliqueCount k 1 D u = r := by
    intro u hu0
    let lowSet : Finset (Fin k) := Finset.univ.filter fun j : Fin k ↦ 1 ≤ j.val ∧ j.val ≤ r
    have hlow_card : lowSet.card = r := by
      let g : Fin r → Fin k := fun t ↦ ⟨t.val + 1, by omega⟩
      have hbij : lowSet = Finset.univ.image g := by
        ext j
        simp only [lowSet, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, g]
        constructor
        · rintro ⟨h1, h2⟩
          exact ⟨⟨j.val - 1, by omega⟩, Fin.ext (by dsimp; omega)⟩
        · rintro ⟨t, rfl⟩
          exact ⟨by dsimp; omega, by dsimp; omega⟩
      have hinj : Function.Injective g := fun t₁ t₂ h ↦
        Fin.ext (by have := congrArg Fin.val h; dsimp [g] at this; omega)
      rw [hbij, Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]
    have hbij : D ∩ terminalClique k 1 u = lowSet.image (Fin.snoc u) := by
      ext x
      rw [Finset.mem_inter, Finset.mem_image, hmem_D_iff, mem_terminalClique_iff]
      constructor
      · rintro ⟨hPx, hx_init⟩
        have hx0 : x 0 = 0 := (congrFun hx_init 0).trans hu0
        have hx0_val : (x 0).val = 0 := congrArg Fin.val hx0
        have hsnoc : Fin.snoc u (x (Fin.last 1)) = x := by
          rw [← hx_init, Fin.snoc_init_self x]
        rcases hPx with ⟨_, h1, h2⟩ | ⟨_, h1, _⟩ | ⟨hi, -⟩ | ⟨hxeq, _⟩
        · exact ⟨x (Fin.last 1), Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1, h2⟩, hsnoc⟩
        · omega
        · exact absurd hx0 hi
        · omega
      · rintro ⟨j, hj, rfl⟩
        rw [Finset.mem_filter] at hj
        refine ⟨Or.inl ⟨?_, ?_, ?_⟩, by simp⟩
        · rw [fin_snoc_zero, hu0]
        · rw [fin_snoc_one]; exact hj.2.1
        · rw [fin_snoc_one]; exact hj.2.2
    have hinj : Function.Injective (Fin.snoc (α := fun _ ↦ Fin k) u) := fun a b h ↦ by
      have h1 := congrFun h 1
      rwa [fin_snoc_one, fin_snoc_one] at h1
    rw [cliqueCount_def, hbij, Finset.card_image_of_injective _ hinj, hlow_card]
  have hcnt_nz : ∀ u : Fin 1 → Fin k, u 0 ≠ 0 → cliqueCount k 1 D u = r + 1 := by
    intro u hu0
    let extra : Fin k := if (u 0).val ≤ r then 0 else u 0
    have hextra_mem : extra ∈ (Finset.univ.filter fun j : Fin k ↦ P (Fin.snoc u j)) := by
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_⟩
      by_cases hle : (u 0).val ≤ r
      · refine Or.inr (Or.inl ⟨?_, ?_, ?_⟩)
        · rw [fin_snoc_one]; simp [extra, hle]
        · rw [fin_snoc_zero]
          have hv : (u 0).val ≠ 0 := fun h ↦ hu0 (Fin.ext h)
          omega
        · rw [fin_snoc_zero]; exact hle
      · refine Or.inr (Or.inr (Or.inr ⟨?_, ?_⟩))
        · rw [fin_snoc_zero, fin_snoc_one]; simp [extra, hle]
        · rw [fin_snoc_zero]; omega
    let nbrs : Finset (Fin k) := (F.neighborFinset ⟨u 0, hu0⟩).image Subtype.val
    have hextra_not : extra ∉ nbrs := by
      rw [Finset.mem_image]
      rintro ⟨⟨j, hj⟩, hjn, hjeq⟩
      rw [SimpleGraph.mem_neighborFinset] at hjn
      by_cases hle : (u 0).val ≤ r
      · simp only [extra, hle, ↓reduceIte] at hjeq
        exact hj hjeq
      · simp only [extra, hle, ↓reduceIte] at hjeq
        have heq : (⟨u 0, hu0⟩ : {i : Fin k // i ≠ 0}) = ⟨j, hj⟩ := Subtype.ext hjeq.symm
        rw [← heq] at hjn
        exact F.loopless.irrefl _ hjn
    have hbij : D ∩ terminalClique k 1 u = (insert extra nbrs).image (Fin.snoc u) := by
      ext x
      rw [Finset.mem_inter, Finset.mem_image, hmem_D_iff, mem_terminalClique_iff]
      constructor
      · rintro ⟨hPx, hx_init⟩
        have hsnoc : Fin.snoc u (x (Fin.last 1)) = x := by
          rw [← hx_init, Fin.snoc_init_self x]
        refine ⟨x (Fin.last 1), ?_, hsnoc⟩
        have hx0 : x 0 = u 0 := congrFun hx_init 0
        rw [Finset.mem_insert, Finset.mem_image]
        rcases hPx with ⟨hi0, -⟩ | ⟨hj0, -, hir⟩ | ⟨hi, hj, hadj⟩ | ⟨hij, hgt⟩
        · exact absurd hi0 (hx0 ▸ hu0)
        · left
          have hle : (u 0).val ≤ r := hx0 ▸ hir
          change x 1 = extra
          simp only [extra, hle, ↓reduceIte, hj0]
        · right
          refine ⟨⟨x 1, hj⟩, (SimpleGraph.mem_neighborFinset _ _ _).mpr ?_, rfl⟩
          have heq : (⟨u 0, hu0⟩ : {i : Fin k // i ≠ 0}) = ⟨x 0, hi⟩ := Subtype.ext hx0.symm
          exact heq ▸ hadj
        · left
          have hnot : ¬ (u 0).val ≤ r := by rw [← hx0]; omega
          change x 1 = extra
          simp only [extra, hnot, ↓reduceIte, ← hij, hx0]
      · rintro ⟨j, hj, rfl⟩
        rw [Finset.mem_insert, Finset.mem_image] at hj
        rcases hj with rfl | ⟨⟨j₀, hj₀⟩, hjn, rfl⟩
        · exact ⟨(Finset.mem_filter.mp hextra_mem).2, by simp⟩
        · rw [SimpleGraph.mem_neighborFinset] at hjn
          have h0 : (Fin.snoc u j₀ : Fin 2 → Fin k) 0 = u 0 := fin_snoc_zero u j₀
          have h1 : (Fin.snoc u j₀ : Fin 2 → Fin k) 1 = j₀ := fin_snoc_one u j₀
          have hu0' : (Fin.snoc u j₀ : Fin 2 → Fin k) 0 ≠ 0 := h0 ▸ hu0
          have hj0' : (Fin.snoc u j₀ : Fin 2 → Fin k) 1 ≠ 0 := h1 ▸ hj₀
          have heq0 :
              (⟨(Fin.snoc u j₀ : Fin 2 → Fin k) 0, hu0'⟩ : {i : Fin k // i ≠ 0}) =
                ⟨u 0, hu0⟩ :=
            Subtype.ext h0
          have heq1 :
              (⟨(Fin.snoc u j₀ : Fin 2 → Fin k) 1, hj0'⟩ : {i : Fin k // i ≠ 0}) =
                ⟨j₀, hj₀⟩ :=
            Subtype.ext h1
          have hAdj :
              F.Adj ⟨(Fin.snoc u j₀ : Fin 2 → Fin k) 0, hu0'⟩
                ⟨(Fin.snoc u j₀ : Fin 2 → Fin k) 1, hj0'⟩ := by
            rw [heq0, heq1]; exact hjn
          exact ⟨Or.inr (Or.inr (Or.inl ⟨hu0', hj0', hAdj⟩)), by simp⟩
    have hinj : Function.Injective (Fin.snoc (α := fun _ ↦ Fin k) u) := fun a b h ↦ by
      have h1 := congrFun h 1
      rwa [fin_snoc_one, fin_snoc_one] at h1
    have hnbr_card : nbrs.card = r := by
      rw [Finset.card_image_of_injective _ Subtype.val_injective,
        SimpleGraph.card_neighborFinset_eq_degree, hF.degree_eq ⟨u 0, hu0⟩]
    rw [cliqueCount_def, hbij, Finset.card_image_of_injective _ hinj,
      Finset.card_insert_of_notMem hextra_not, hnbr_card, add_comm]
  have hDcard : D.card = k * (r + 1) - 1 := by
    rw [← sum_cliqueCount_eq_card]
    let u₀ : Fin 1 → Fin k := fun _ ↦ 0
    have hsplit := Finset.add_sum_erase (Finset.univ : Finset (Fin 1 → Fin k))
      (fun u ↦ cliqueCount k 1 D u) (Finset.mem_univ u₀)
    have hterm : ∀ u ∈ Finset.univ.erase u₀, cliqueCount k 1 D u = r + 1 := fun u hu ↦ by
      rw [Finset.mem_erase] at hu
      refine hcnt_nz u fun hu0 ↦ hu.1 ?_
      funext t; fin_cases t; exact hu0
    rw [← hsplit, hcnt_zero u₀ rfl, Finset.sum_congr rfl hterm, Finset.sum_const, smul_eq_mul,
      Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fun,
      Fintype.card_fin, Fintype.card_fin, pow_one]
    have h1 : k - 1 = 2 * r := by omega
    have h2 : r + 2 * r * (r + 1) + 1 = (2 * r + 1) * (r + 1) := by ring
    rw [h1, hk]
    omega
  have hge : ∀ u : Fin 1 → Fin k, r ≤ cliqueCount k 1 D u := fun u ↦ by
    by_cases hu0 : u 0 = 0
    · rw [hcnt_zero u hu0]
    · rw [hcnt_nz u hu0]; omega
  have hdom : (sierpinskiGraph k 2).IsDominatingSet (D : Set (Fin 2 → Fin k)) :=
    isDominatingSet_of_forall_cliqueCount_pos fun u ↦ le_trans hr (hge u)
  have hbridge : ∀ v, cliqueCount k 1 D v = r → ∀ x ∈ D ∩ terminalClique k 1 v,
      ∃ y ∈ D \ terminalClique k 1 v,
        (sierpinskiGraph k 2).Adj x y ∧ r + 1 ≤ cliqueCount k 1 D (Fin.init y) := by
    intro v hv_cnt x hx
    rw [Finset.mem_inter, hmem_D_iff, mem_terminalClique_iff] at hx
    have hv0 : v 0 = 0 := by
      by_contra hv_nz
      have := hcnt_nz v hv_nz
      omega
    have hx0 : x 0 = 0 := (congrFun hx.2 0).trans hv0
    have hx0_val : (x 0).val = 0 := congrArg Fin.val hx0
    have hx1 : 1 ≤ (x 1).val ∧ (x 1).val ≤ r := by
      rcases hx.1 with ⟨_, h1, h2⟩ | ⟨_, h1, _⟩ | ⟨hi, -⟩ | ⟨hxeq, _⟩
      · exact ⟨h1, h2⟩
      · omega
      · exact absurd hx0 hi
      · omega
    let y : Fin 2 → Fin k := fun t ↦ if t = 0 then x 1 else x 0
    have hne : x 0 ≠ x 1 := fun heq ↦ by
      have := congrArg Fin.val heq
      omega
    have hy0_nz : y 0 ≠ 0 := by
      intro h
      have hv := congrArg Fin.val h
      simp only [y, ↓reduceIte, Fin.val_zero] at hv
      omega
    have hyD : y ∈ D := (hmem_D_iff y).mpr (Or.inr (Or.inl ⟨by simp [y, hx0],
      by simpa [y] using hx1.1, by simpa [y] using hx1.2⟩))
    have hy_notQ : y ∉ terminalClique k 1 v := by
      rw [mem_terminalClique_iff]
      intro heq
      have h0 : Fin.init y 0 = v 0 := congrFun heq 0
      exact hy0_nz (h0.trans hv0)
    have hy_cnt : r + 1 ≤ cliqueCount k 1 D (Fin.init y) := by
      rw [hcnt_nz (Fin.init y) hy0_nz]
    exact ⟨y, Finset.mem_sdiff.mpr ⟨hyD, hy_notQ⟩, sierpinskiGraph_two_adj_swap hne, hy_cnt⟩
  have hcap : ∀ u, r + 1 ≤ cliqueCount k 1 D u →
      (minOccBridgeCount k 1 r D u : ℤ) ≤ cliqueCapacity k 1 D u := by
    intro u hu_high
    have hu0 : u 0 ≠ 0 := by
      intro hz
      have := hcnt_zero u hz
      omega
    have hu_cnt : cliqueCount k 1 D u = r + 1 := hcnt_nz u hu0
    have hB_empty : outUnselectedSet k 1 D u = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro x hxB
      obtain ⟨hxD, hxQ, hx_ne, houtD⟩ := (mem_outUnselectedSet k 1 D u x).mp hxB
      have hinit : Fin.init x = u := (mem_terminalClique_iff k 1 u x).mp hxQ
      have hx0 : x 0 ≠ 0 := by
        have : x 0 = u 0 := congrFun hinit 0
        rw [this]; exact hu0
      have hne : x 0 ≠ x 1 := by
        intro heq
        apply hx_ne
        refine (isExtremeVertex_iff k 2 x).mpr ⟨x 0, funext fun t ↦ ?_⟩
        fin_cases t <;> simp [heq]
      let y : Fin 2 → Fin k := fun t ↦ if t = 0 then x 1 else x 0
      have hy_notQ : y ∉ terminalClique k 1 (Fin.init x) := by
        rw [mem_terminalClique_iff]
        intro heq
        have h0 : y 0 = x 0 := congrFun heq 0
        exact hne (by simpa [y] using h0.symm)
      have hyeq : y = outNeighbor hx_ne :=
        eq_outNeighbor_of_adj hx_ne hy_notQ (sierpinskiGraph_two_adj_swap hne)
      apply houtD
      rw [← hyeq, hmem_D_iff]
      rcases (hmem_D_iff x).mp hxD with ⟨hi0, -⟩ | ⟨hj0, h1, h2⟩ | ⟨hi, hj, hadj⟩ | ⟨hij, -⟩
      · exact absurd hi0 hx0
      · exact Or.inl ⟨by simp [y, hj0], by simpa [y] using h1, by simpa [y] using h2⟩
      · exact Or.inr (Or.inr (Or.inl ⟨by simpa [y] using hj, by simpa [y] using hi, hadj.symm⟩))
      · exact absurd hij hne
    have hB0 : outUnselectedCount k 1 D u = 0 := by
      rw [outUnselectedCount_def, hB_empty, Finset.card_empty]
    have hT_sub : minOccBridgeSet k 1 r D u ⊆ {fun _ : Fin 1 ↦ (0 : Fin k)} := by
      intro v hv
      have hvr : cliqueCount k 1 D v = r := ((mem_minOccBridgeSet k 1 r D u v).mp hv).1
      have hv0 : v 0 = 0 := by
        by_contra hnz
        have := hcnt_nz v hnz
        omega
      rw [Finset.mem_singleton]
      funext t; fin_cases t; exact hv0
    have hT1 : minOccBridgeCount k 1 r D u ≤ 1 := by
      rw [minOccBridgeCount_def]
      exact (Finset.card_le_card hT_sub).trans (by simp)
    rw [cliqueCapacity_def, hu_cnt, hB0]
    have hkZ : (k : ℤ) = 2 * (r : ℤ) + 1 := by exact_mod_cast hk
    omega
  have hsec := prop_suff_low hk hdom (fun u _ ↦ hge u) hbridge hcap
  exact hDcard ▸ (sierpinskiGraph k 2).secureDominationNumber_le_of_isSecureDominatingSet hsec

private theorem thm_known_menon_two_odd_lower {k r : ℕ} (hk : k = 2 * r + 1) (hr2 : 2 ≤ r) :
    k * (r + 1) - 1 ≤ (sierpinskiGraph k 2).secureDominationNumber := by
  classical
  have : Nonempty (Fin 2 → Fin k) := ⟨fun _ ↦ ⟨0, by omega⟩⟩
  obtain ⟨D, hDsec, hDcard⟩ :=
    (sierpinskiGraph k 2).exists_isSecureDominatingSet_card_eq_secureDominationNumber
  rw [← hDcard]
  obtain ⟨-, hDdom⟩ := ((sierpinskiGraph k 2).isSecureDominatingSet_iff _).mp hDsec
  have hfree_empty : freeCliques k 1 D = ∅ := by
    rw [Finset.eq_empty_iff_forall_notMem]
    intro u hu
    exact (lem_empty (hm := le_rfl) hDdom).2.1 u hu (isExtremeVertex_one k u)
  have hadj_free : ∀ u, adjFreeCount k 1 D u = 0 := fun u ↦ by
    rw [adjFreeCount_def, hfree_empty, Finset.inter_empty, Finset.card_empty]
  have hmin := lem_minocc (hm := le_rfl) hk hDsec
  have hge : ∀ u : Fin 1 → Fin k, r ≤ cliqueCount k 1 D u :=
    fun u ↦ hmin.1 u (by simp [hfree_empty])
  have hex := lem_excess (hm := le_rfl) hk hDsec
  have hsdiff_univ : Finset.univ \ freeCliques k 1 D = Finset.univ := by
    rw [hfree_empty, Finset.sdiff_empty]
  let L : Finset (Fin 1 → Fin k) := Finset.univ.filter fun v ↦ cliqueCount k 1 D v = r
  let H : Finset (Fin 1 → Fin k) := Finset.univ.filter fun u ↦ r + 1 ≤ cliqueCount k 1 D u
  have hLH_disj : Disjoint L H := by
    rw [Finset.disjoint_left]
    intro u huL huH
    simp only [L, H, Finset.mem_filter] at huL huH
    omega
  have hLH_union : L ∪ H = Finset.univ := by
    ext u
    simp only [L, H, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    have := hge u
    omega
  have hLH_card : L.card + H.card = k := by
    rw [← Finset.card_union_of_disjoint hLH_disj, hLH_union, Finset.card_univ, Fintype.card_fun,
      Fintype.card_fin, Fintype.card_fin, pow_one]
  by_cases hL0 : L.card = 0
  · have hH_univ : H = Finset.univ := by
      rw [Finset.card_eq_zero] at hL0
      simpa [hL0] using hLH_union
    have hsum : ∑ _u : Fin 1 → Fin k, (r + 1) ≤ ∑ u : Fin 1 → Fin k, cliqueCount k 1 D u := by
      refine Finset.sum_le_sum fun u _ ↦ ?_
      have huH : u ∈ H := hH_univ ▸ Finset.mem_univ u
      exact (Finset.mem_filter.mp huH).2
    rw [sum_cliqueCount_eq_card] at hsum
    simp only [Finset.sum_const, smul_eq_mul, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
      pow_one] at hsum
    omega
  · have htot : 2 * (r : ℤ) - 1 ≤ totalExcess k 1 D := by
      have hsum_tot :
          totalExcess k 1 D =
            ∑ v ∈ L, cliqueExcess k 1 D v + ∑ u ∈ H, cliqueExcess k 1 D u := by
        rw [hex.1, hsdiff_univ, ← hLH_union, Finset.sum_union hLH_disj]
      have hL_sum : ∑ v ∈ L, cliqueExcess k 1 D v = -(L.card : ℤ) := by
        have hterm : ∀ v ∈ L, cliqueExcess k 1 D v = -1 := fun v hv ↦
          hex.2.1 v (by simp [hfree_empty]) (Finset.mem_filter.mp hv).2
        rw [Finset.sum_congr rfl hterm]
        simp
      by_cases hL1 : L.card = 1
      · have hH_card : H.card = 2 * r := by omega
        have hH_sum : (H.card : ℤ) ≤ ∑ u ∈ H, cliqueExcess k 1 D u := by
          have hterm : ∀ u ∈ H, (1 : ℤ) ≤ cliqueExcess k 1 D u := fun u hu ↦ by
            have hu_high : r + 1 ≤ cliqueCount k 1 D u := (Finset.mem_filter.mp hu).2
            have hnonneg : 0 ≤ cliqueExcess k 1 D u :=
              (hex.2.2.1 u (by simp [hfree_empty]) hu_high).2.2
            have hmod := hex.2.2.2 u (by simp [hfree_empty])
            rw [hadj_free u, Nat.cast_zero, add_zero, Int.modEq_iff_dvd] at hmod
            obtain ⟨q, hq⟩ := hmod
            omega
          calc (H.card : ℤ) = ∑ _u ∈ H, (1 : ℤ) := by simp
            _ ≤ ∑ u ∈ H, cliqueExcess k 1 D u := Finset.sum_le_sum hterm
        linarith
      · have hL2 : 2 ≤ L.card := by omega
        let outInit : (Fin 2 → Fin k) → (Fin 1 → Fin k) := fun x ↦
          if hx : ¬ IsExtremeVertex k 2 x then Fin.init (outNeighbor hx) else Fin.init x
        have h_bridge_out : ∀ v ∈ L, ∀ x ∈ D ∩ terminalClique k 1 v,
            ∃ hx : ¬ IsExtremeVertex k 2 x,
              outInit x ∈ H ∧ v ∈ minOccBridgeSet k 1 r D (outInit x) ∧
                outInit x ≠ v := by
          intro v hv x hx
          have hv_cnt : cliqueCount k 1 D v = r := (Finset.mem_filter.mp hv).2
          have hminv := hmin.2 v (by simp [hfree_empty]) hv_cnt
          have hx_ne : ¬ IsExtremeVertex k 2 x := hminv.2.1 x hx
          obtain ⟨y, hy, hxy⟩ := hminv.2.2 x hx
          rw [Finset.mem_sdiff] at hy
          rw [Finset.mem_inter] at hx
          have hinit_x : Fin.init x = v := (mem_terminalClique_iff k 1 v x).mp hx.2
          have hyeq : y = outNeighbor hx_ne :=
            eq_outNeighbor_of_adj hx_ne (by simpa [hinit_x] using hy.2) hxy
          have houtInit : outInit x = Fin.init y := by
            simp only [outInit, dite_eq_left hx_ne, hyeq]
          set u := Fin.init y
          have huv_ne : u ≠ v := by
            intro heq
            apply hy.2
            rw [mem_terminalClique_iff]
            exact heq
          have huv : (sierpinskiGraph k 1).Adj u v := by
            rw [← hinit_x]
            exact init_adj_of_adj_ne_init (by simpa [u, hinit_x] using huv_ne) hxy.symm
          have hbx : bridgeEndpoint huv.symm = x :=
            (eq_bridgeEndpoint_right_of_adj huv (by simp [u]) hx.2 hxy.symm).symm
          have hby : bridgeEndpoint huv = y :=
            (eq_bridgeEndpoint_of_adj huv (by simp [u]) hx.2 hxy.symm).symm
          have hu_ne_r : cliqueCount k 1 D u ≠ r := by
            intro hur
            rcases lem_minmin hk hDsec huv hur hv_cnt with h1 | h2
            · exact h1 (hby ▸ hy.1)
            · exact h2 (hbx ▸ hx.1)
          have hu_high : r + 1 ≤ cliqueCount k 1 D u := by
            have := hge u
            omega
          have huH : outInit x ∈ H := by
            rw [houtInit]
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu_high⟩
          have hv_mem : v ∈ minOccBridgeSet k 1 r D (outInit x) := by
            rw [houtInit, mem_minOccBridgeSet]
            exact ⟨hv_cnt, huv, hby ▸ hy.1, hbx ▸ hx.1⟩
          exact ⟨hx_ne, huH, hv_mem, houtInit ▸ huv_ne⟩
        have hinj_v : ∀ v ∈ L,
            Set.InjOn outInit ((D ∩ terminalClique k 1 v : Finset _) : Set _) := by
          intro v hv x₁ hx₁ x₂ hx₂ heq
          rw [Finset.mem_coe] at hx₁ hx₂
          obtain ⟨hx1_ne, -, -, hne1⟩ := h_bridge_out v hv x₁ hx₁
          obtain ⟨hx2_ne, -, -, -⟩ := h_bridge_out v hv x₂ hx₂
          have hout₁ : outNeighbor hx1_ne ∈ terminalClique k 1 (outInit x₁) := by
            rw [mem_terminalClique_iff]
            dsimp only [outInit]
            rw [dite_eq_left hx1_ne]
          have hout₂ : outNeighbor hx2_ne ∈ terminalClique k 1 (outInit x₁) := by
            rw [heq, mem_terminalClique_iff]
            dsimp only [outInit]
            rw [dite_eq_left hx2_ne]
          exact (ne_init_of_adj_outside_same_terminalClique hne1.symm
            (Finset.mem_inter.mp hx₁).2 hout₁ (adj_outNeighbor hx1_ne)
            (Finset.mem_inter.mp hx₂).2 hout₂ (adj_outNeighbor hx2_ne)).1
        have hcount_v : ∀ v ∈ L, r ≤ (H.filter fun u ↦ v ∈ minOccBridgeSet k 1 r D u).card := by
          intro v hv
          have hmaps : ∀ x ∈ D ∩ terminalClique k 1 v,
              outInit x ∈ H.filter fun u ↦ v ∈ minOccBridgeSet k 1 r D u := by
            intro x hx
            obtain ⟨-, huH, hv_mem, -⟩ := h_bridge_out v hv x hx
            exact Finset.mem_filter.mpr ⟨huH, hv_mem⟩
          have hc := Finset.card_le_card_of_injOn outInit hmaps (hinj_v v hv)
          rw [← cliqueCount_def, (Finset.mem_filter.mp hv).2] at hc
          exact hc
        have hdouble : L.card * r ≤ ∑ u ∈ H, minOccBridgeCount k 1 r D u := by
          calc L.card * r
              = ∑ _v ∈ L, r := by simp
            _ ≤ ∑ v ∈ L, (H.filter fun u ↦ v ∈ minOccBridgeSet k 1 r D u).card :=
                Finset.sum_le_sum hcount_v
            _ = ∑ v ∈ L, ∑ u ∈ H, if v ∈ minOccBridgeSet k 1 r D u then 1 else 0 := by
                refine Finset.sum_congr rfl fun v _ ↦ ?_
                rw [Finset.card_filter]
            _ = ∑ u ∈ H, ∑ v ∈ L, if v ∈ minOccBridgeSet k 1 r D u then 1 else 0 := Finset.sum_comm
            _ = ∑ u ∈ H, (L.filter fun v ↦ v ∈ minOccBridgeSet k 1 r D u).card := by
                refine Finset.sum_congr rfl fun u _ ↦ ?_
                rw [Finset.card_filter]
            _ ≤ ∑ u ∈ H, minOccBridgeCount k 1 r D u := by
                refine Finset.sum_le_sum fun u _ ↦ ?_
                rw [minOccBridgeCount_def]
                exact Finset.card_le_card fun v hv ↦ (Finset.mem_filter.mp hv).2
        have hH_ge : (L.card : ℤ) * (r : ℤ) ≤ ∑ u ∈ H, cliqueExcess k 1 D u := by
          have hdoubleZ : (L.card : ℤ) * (r : ℤ) ≤ ∑ u ∈ H, (minOccBridgeCount k 1 r D u : ℤ) := by
            exact_mod_cast hdouble
          refine hdoubleZ.trans (Finset.sum_le_sum fun u hu ↦ ?_)
          have hu_high : r + 1 ≤ cliqueCount k 1 D u := (Finset.mem_filter.mp hu).2
          have hcap_le := lem_capacity hk hDsec hu_high
          have hex_u := hex.2.2.1 u (by simp [hfree_empty]) hu_high
          linarith
        have htot_ge : (L.card : ℤ) * ((r : ℤ) - 1) ≤ totalExcess k 1 D := by
          linarith
        by_cases hL3 : 3 ≤ L.card
        · nlinarith
        · have hL_eq : L.card = 2 := by omega
          rw [hL_eq] at htot_ge
          have hpow : (k : ℤ) ^ (1 + 1) = 4 * ((r : ℤ) * (r : ℤ) + (r : ℤ)) + 1 := by
            have hkZ : (k : ℤ) = 2 * (r : ℤ) + 1 := by exact_mod_cast hk
            rw [hkZ]
            ring
          rw [totalExcess_def, hpow] at htot_ge ⊢
          omega
    have hkZ : (k : ℤ) = 2 * (r : ℤ) + 1 := by exact_mod_cast hk
    have hpow : (k : ℤ) ^ (1 + 1) = 4 * ((r : ℤ) * (r : ℤ) + (r : ℤ)) + 1 := by
      rw [hkZ]; ring
    have hmul : (k : ℤ) * ((r : ℤ) + 1) = 2 * ((r : ℤ) * (r : ℤ) + (r : ℤ)) + (r : ℤ) + 1 := by
      rw [hkZ]; ring
    rw [totalExcess_def, hpow] at htot
    zify [show 1 ≤ k * (r + 1) by nlinarith]
    rw [hmul]
    omega

/-- Secure domination number of $S_k^2$ for odd $k > 1$:
$\gamma_s(S_k^2) = k \lceil k / 2 \rceil - 1$. -/
theorem thm_known_menon_two_odd {k : ℕ} (hk : 1 < k) (hodd : Odd k) :
    (sierpinskiGraph k 2).secureDominationNumber = k * ((k + 1) / 2) - 1 := by
  obtain ⟨r, hk_eq⟩ := hodd
  have hr : 1 ≤ r := by omega
  have hceil : (k + 1) / 2 = r + 1 := by omega
  rw [hceil]
  refine le_antisymm (thm_known_menon_two_odd_upper hr hk_eq) ?_
  by_cases hr1 : r = 1
  · subst hr1
    have hk3 : k = 3 := by omega
    subst hk3
    have hhalf := lem_half (sierpinskiGraph 3 2)
    rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin] at hhalf
    omega
  · exact thm_known_menon_two_odd_lower hk_eq (by omega)

/-! ### 5. Part 4: Order-1 Identity and Bundled Theorem -/

/-- Secure domination number of $S_k^1 \cong K_k$ for $k \ge 1$:
$\gamma_s(S_k^1) = \gamma_s(K_k) = \lceil k / 2 \rceil$. -/
theorem thm_known_menon_one {k : ℕ} (hk : 1 ≤ k) :
    (sierpinskiGraph k 1).secureDominationNumber =
      (⊤ : SimpleGraph (Fin k)).secureDominationNumber ∧
    (⊤ : SimpleGraph (Fin k)).secureDominationNumber = (k + 1) / 2 := by
  have : Nonempty (Fin k) := ⟨⟨0, by omega⟩⟩
  refine ⟨(sierpinskiGraph_one_iso k).secureDominationNumber_eq, ?_⟩
  rw [SimpleGraph.secureDominationNumber_top, Fintype.card_fin]

/-- Bundled statement combining all four parts of `thm:known-menon`. -/
theorem thm_known_menon :
    (∀ {k n : ℕ}, 1 < n → 1 < k → (sierpinskiGraph k n).securityNumber = k - 1) ∧
    (∀ {k n : ℕ}, 1 ≤ n → 1 ≤ k → Even k →
      (sierpinskiGraph k n).secureDominationNumber = k ^ n / 2) ∧
    (∀ {k : ℕ}, 1 < k → Odd k →
      (sierpinskiGraph k 2).secureDominationNumber = k * ((k + 1) / 2) - 1) ∧
    (∀ {k : ℕ}, 1 ≤ k →
      (sierpinskiGraph k 1).secureDominationNumber =
        (⊤ : SimpleGraph (Fin k)).secureDominationNumber ∧
      (⊤ : SimpleGraph (Fin k)).secureDominationNumber = (k + 1) / 2) :=
  ⟨thm_known_menon_securityNumber, thm_known_menon_even,
   thm_known_menon_two_odd, thm_known_menon_one⟩

end Papers.arxiv_2610_28222
