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

public import Papers.arxiv_2609_25390.BorsukConstruction
public import Papers.arxiv_2609_25390.UpperBound

/-!
# Main Asymmetric Homomorphism Threshold Theorems

This module deduces the three main theorems of Bourneuf, Steiner, Thomassé, and Wigderson
(*Asymmetric Homomorphism Thresholds for Graphs of Large Odd Girth*, `arXiv:2609.25390`) from the
matching Borsuk-graph lower bound (`le_asymHomThreshold_iteratedGenMycielski`) and regularity upper
bound (`asymHomThreshold_iteratedGenMycielski_le`):

## Main declarations

* `asymHomThreshold_iteratedGenMycielski_eq`: for every $k \ge 2$ and $t \ge 3$,
  $$\delta_{\hom}(\{C_3, \ldots, C_{2k+1}\}, \{C_3, \ldots, C_{2k-3}, \Gamma_{k-2}^t\})
  = \frac{1}{3|V(\Gamma_{k-2}^t)|}.$$
* `asymHomThreshold_oddCycle_pattern_pos` (`thm:threshold-odd-girth`): for every $k \ge 2$ and
  every nonempty finite graph $H$ of odd girth at least $2k - 1$,
  $$\delta_{\hom}(\{C_3, \ldots, C_{2k+1}\}, \{C_3, \ldots, C_{2k-3}, H\}) > 0.$$
* `asymHomThreshold_c3_c5_clique_eq` and `asymHomThreshold_c3_c5_single_pos` (`thm:threshold-Kt`):
  $\delta_{\hom}(\{C_3, C_5\}, \{K_t\}) = \frac{1}{3t}$ for every $t \ge 3$, and
  $\delta_{\hom}(\{C_3, C_5\}, \{H\}) > 0$ for every nonempty finite graph $H$.
* `asymHomThreshold_c3_c5_triangle_eq` (`thm:threshold-triangle`):
  $\delta_{\hom}(\{C_3, C_5\}, \{C_3\}) = \frac{1}{9}$.
* `not_ghwAsymmetricOddCyclesConjecture`: refutation of Gishboliner, Hurley, and Wigderson's
  conjecture `SimpleGraph.GhwAsymmetricOddCyclesConjecture` that $\delta_{\hom}(\mathcal{C}_{2t+3};
  \mathcal{C}_{2t+1}) = 0$ for all $t \ge 1$.

## Source correspondence

* `thm:threshold-triangle` (`main.tex:115-117`): `asymHomThreshold_c3_c5_triangle_eq`.
* `thm:threshold-Kt` (`main.tex:123-126`): `asymHomThreshold_c3_c5_clique_eq`,
  `asymHomThreshold_c3_c5_single_pos`.
* `thm:threshold-odd-girth` (`main.tex:136-138`): `asymHomThreshold_oddCycle_pattern_pos`.
* Exact Mycielskian threshold (`main.tex:143, 671`): `asymHomThreshold_iteratedGenMycielski_eq`.
* Refutation of Gishboliner–Hurley–Wigderson conjecture (`main.tex:76, 113, 132-138`):
  `not_ghwAsymmetricOddCyclesConjecture`.
-/

@[expose] public section

namespace Papers.arxiv_2609_25390

open SimpleGraph

/-! ### Private Pattern Equivalence and Subgraph Helpers -/

private lemma oddCycleFamily_one_eq_empty : oddCycleFamily 1 = ∅ := by
  ext P
  simp only [mem_oddCycleFamily_iff, Set.mem_empty_iff_false, iff_false, not_exists, not_and]
  intro j hj1 hle _
  omega

private lemma familyFree_insert_iff_of_iso {V : Type*} [Fintype V] {m : ℕ}
    {G : SimpleGraph V} {H : SimpleGraph (Fin m)} (e : G ≃g H)
    (ℱ : Set (Σ n : ℕ, SimpleGraph (Fin n))) {U : Type*} (J : SimpleGraph U) :
    FamilyFree (insert (toFinPattern G) ℱ) J ↔
      FamilyFree (insert ⟨m, H⟩ ℱ) J := by
  have eGH : (toFinPattern G).2 ≃g (⟨m, H⟩ : Σ n : ℕ, SimpleGraph (Fin n)).2 :=
    (isoToFinPattern G).trans e
  rw [familyFree_insert_iff, familyFree_insert_iff]
  refine and_congr_left' ⟨fun hfree hH ↦ hfree (eGH.isContained.trans hH),
    fun hfree hG ↦ hfree (eGH.symm.isContained.trans hG)⟩

private lemma asymHomThreshold_insert_eq_of_iso {V : Type*} [Fintype V] {m : ℕ}
    {G : SimpleGraph V} {H : SimpleGraph (Fin m)} (e : G ≃g H)
    (ℱ₁ ℱ₂ : Set (Σ n : ℕ, SimpleGraph (Fin n))) :
    asymHomThreshold ℱ₁ (insert (toFinPattern G) ℱ₂) =
      asymHomThreshold ℱ₁ (insert ⟨m, H⟩ ℱ₂) := by
  simp only [asymHomThreshold_def, isAsymHomAdmissible_def]
  congr 1
  ext c
  refine and_congr_right fun _ ↦ exists_congr fun N ↦ exists_congr fun J ↦ ?_
  exact and_congr_left' (familyFree_insert_iff_of_iso e ℱ₂ J)

private lemma isContained_genMycielskian_self {V : Type*} (k : ℕ) (G : SimpleGraph V) :
    G ⊑ genMycielskian k G :=
  ⟨⟨⟨fun v ↦ Sum.inl (v, Fin.last k), fun hadj ↦ ⟨hadj, Or.inl ⟨rfl, rfl⟩⟩⟩,
    fun _ _ h ↦ (Prod.mk.inj (Sum.inl.inj h)).1⟩⟩

private lemma isContained_iteratedGenMycielski_mono (k : ℕ) :
    ∀ {a b : ℕ}, 2 ≤ a → a ≤ b →
      iteratedGenMycielski k a ⊑ iteratedGenMycielski k b
  | 0, _, ha, _ => by omega
  | 1, _, ha, _ => by omega
  | a + 2, 0, _, hab => by omega
  | a + 2, 1, _, hab => by omega
  | a + 2, 2, _, hab => by
      have ha0 : a = 0 := by omega
      subst ha0
      exact IsContained.rfl
  | a + 2, b + 3, ha, hab => by
      by_cases heq : a + 2 = b + 3
      · exact heq ▸ IsContained.rfl
      · have hab' : a + 2 ≤ b + 2 := by omega
        exact (isContained_iteratedGenMycielski_mono k ha hab').trans
          (isContained_genMycielskian_self k (iteratedGenMycielski k (b + 2)))

private def cycleGraphThreeIsoTop : cycleGraph 3 ≃g (⊤ : SimpleGraph (Fin 3)) where
  toEquiv := Equiv.refl (Fin 3)
  map_rel_iff' := by
    intro a b
    fin_cases a <;> fin_cases b <;> decide

/-! ### 1. Exact Threshold for Iterated Generalized Mycielskians -/

/-- **Exact asymmetric homomorphism threshold for iterated generalized Mycielskians**: for every
$k \ge 2$ and $t \ge 3$,
$$\delta_{\hom}(\{C_3, C_5, \ldots, C_{2k+1}\}, \{C_3, \ldots, C_{2k-3}, \Gamma_{k-2}^t\})
= \frac{1}{3|V(\Gamma_{k-2}^t)|}.$$ -/
theorem asymHomThreshold_iteratedGenMycielski_eq (k t : ℕ) (hk : 2 ≤ k) (ht : 3 ≤ t) :
    asymHomThreshold (oddCycleFamily (2 * k + 1))
      (insert (toFinPattern (iteratedGenMycielski (k - 2) t))
        (oddCycleFamily (2 * k - 3))) =
      1 / (3 * (Fintype.card (IteratedGenMycielskiVert (k - 2) t) : ℝ)) :=
  le_antisymm
    (asymHomThreshold_iteratedGenMycielski_le k t hk ht)
    (le_asymHomThreshold_iteratedGenMycielski k t hk ht)

/-! ### 2. Positivity for Arbitrary Graphs of Odd Girth at Least $2k - 1$ -/

/-- **Theorem `thm:threshold-odd-girth`**: for every $k \ge 2$ and every nonempty finite graph $H$
of odd girth at least $2k - 1$,
$$\delta_{\hom}(\{C_3, C_5, \ldots, C_{2k+1}\}, \{C_3, \ldots, C_{2k-3}, H\}) > 0.$$ -/
theorem asymHomThreshold_oddCycle_pattern_pos (k : ℕ) (hk : 2 ≤ k) {m : ℕ} (hm : 0 < m)
    (H : SimpleGraph (Fin m)) (hH : ((2 * k - 1 : ℕ) : ℕ∞) ≤ H.eoddGirth) :
    0 < asymHomThreshold (oddCycleFamily (2 * k + 1))
      (insert ⟨m, H⟩ (oddCycleFamily (2 * k - 3))) := by
  have hH_gt : ((2 * (k - 2) + 1 : ℕ) : ℕ∞) < H.eoddGirth :=
    lt_of_lt_of_le (ENat.natCast_lt_natCast.mpr (by omega)) hH
  let t₀ : ℕ := max m 2
  let t : ℕ := max m 3
  have ht3 : 3 ≤ t := le_max_right m 3
  have hsub₀ : H ⊑ iteratedGenMycielski (k - 2) t₀ := by
    have h0 := isContained_iteratedGenMycielski_max_card (k - 2) H hH_gt
    rwa [Fintype.card_fin] at h0
  have hsub_mono : iteratedGenMycielski (k - 2) t₀ ⊑ iteratedGenMycielski (k - 2) t :=
    isContained_iteratedGenMycielski_mono (k - 2) (le_max_right m 2) (by omega)
  have hsub : H ⊑ (toFinPattern (iteratedGenMycielski (k - 2) t)).2 :=
    (hsub₀.trans hsub_mono).trans (isoToFinPattern _).symm.isContained
  let ℱ₁ := oddCycleFamily (2 * k + 1)
  let ℱH : Set (Σ n : ℕ, SimpleGraph (Fin n)) := insert ⟨m, H⟩ (oddCycleFamily (2 * k - 3))
  let ℱΓ := insert (toFinPattern (iteratedGenMycielski (k - 2) t)) (oddCycleFamily (2 * k - 3))
  have hnonemptyH : ∀ p ∈ ℱH, 0 < p.1 := by
    intro p hp
    rcases Set.mem_insert_iff.mp hp with rfl | hcyc
    · exact hm
    · obtain ⟨i, _, _, rfl⟩ := hcyc
      dsimp only; omega
  have hle_thresh : asymHomThreshold ℱ₁ ℱΓ ≤ asymHomThreshold ℱ₁ ℱH := by
    have hsetH : {α : ℝ | 0 ≤ α ∧ IsAsymHomAdmissible ℱ₁ ℱH α}.Nonempty :=
      ⟨1, zero_le_one, isAsymHomAdmissible_one hnonemptyH⟩
    refine csInf_le_csInf (bddBelow_asymHomAdmissibleSet ℱ₁ ℱΓ) hsetH ?_
    intro c hc
    obtain ⟨hc1, N, J, hJfree, hmap⟩ := hc
    refine ⟨hc1, N, J, ?_, hmap⟩
    intro p hp hcopy
    rcases Set.mem_insert_iff.mp hp with rfl | hcyc
    · exact hJfree _ (Set.mem_insert _ _) (hsub.trans hcopy)
    · exact hJfree _ (Set.mem_insert_of_mem _ hcyc) hcopy
  have hnb : ¬ (iteratedGenMycielski (k - 2) t).IsBipartite :=
    eoddGirth_ne_top.mp (by
      rw [eoddGirth_iteratedGenMycielski (k - 2) t ht3]
      exact ENat.natCast_ne_top _)
  have hΓ_pos : (0 : ℝ) < (Fintype.card (IteratedGenMycielskiVert (k - 2) t) : ℝ) :=
    Nat.cast_pos.mpr
      (lt_of_lt_of_le (by omega : 0 < 3) ((three_le_oddGirth hnb).trans (oddGirth_le_card hnb)))
  have heq : asymHomThreshold ℱ₁ ℱΓ =
      1 / (3 * (Fintype.card (IteratedGenMycielskiVert (k - 2) t) : ℝ)) :=
    asymHomThreshold_iteratedGenMycielski_eq k t hk ht3
  have hpos : (0 : ℝ) < 1 / (3 * (Fintype.card (IteratedGenMycielskiVert (k - 2) t) : ℝ)) := by
    positivity
  change 0 < asymHomThreshold ℱ₁ ℱH
  linarith

/-! ### 3. Exact Threshold for Cliques and Positivity for All Finite Graphs ($k = 2$) -/

/-- **Theorem `thm:threshold-Kt` (Part 1)**: for every $t \ge 3$,
$$\delta_{\hom}(\{C_3, C_5\}, \{K_t\}) = \frac{1}{3t}.$$ -/
theorem asymHomThreshold_c3_c5_clique_eq (t : ℕ) (ht : 3 ≤ t) :
    asymHomThreshold (oddCycleFamily 5) {⟨t, (⊤ : SimpleGraph (Fin t))⟩} =
      1 / (3 * (t : ℝ)) := by
  have hbase := asymHomThreshold_iteratedGenMycielski_eq 2 t le_rfl ht
  simp only [Nat.sub_self, show 2 * 2 + 1 = 5 by decide, show 2 * 2 - 3 = 1 by decide,
    oddCycleFamily_one_eq_empty, card_iteratedGenMycielskiVert_zero (by omega : 2 ≤ t)] at hbase
  rw [asymHomThreshold_insert_eq_of_iso (iteratedGenMycielskiZeroIsoTop t (by omega))] at hbase
  simpa only [insert_empty_eq] using hbase

/-- **Theorem `thm:threshold-Kt` (Part 2)**: for every nonempty finite graph $H$,
$$\delta_{\hom}(\{C_3, C_5\}, \{H\}) > 0.$$ -/
theorem asymHomThreshold_c3_c5_single_pos {m : ℕ} (hm : 0 < m) (H : SimpleGraph (Fin m)) :
    0 < asymHomThreshold (oddCycleFamily 5) {⟨m, H⟩} := by
  let t : ℕ := max m 3
  have ht3 : 3 ≤ t := le_max_right m 3
  have hsub : H ⊑ (⊤ : SimpleGraph (Fin t)) :=
    ⟨⟨⟨Fin.castLE (le_max_left m 3),
        fun hadj ↦ (Fin.castLE_injective (le_max_left m 3)).ne (H.ne_of_adj hadj)⟩,
      Fin.castLE_injective (le_max_left m 3)⟩⟩
  have hnonemptyH : ∀ p ∈ ({⟨m, H⟩} : Set (Σ n : ℕ, SimpleGraph (Fin n))), 0 < p.1 := by
    intro p hp
    rw [Set.mem_singleton_iff] at hp
    subst hp
    exact hm
  have hle :
      asymHomThreshold (oddCycleFamily 5) {⟨t, (⊤ : SimpleGraph (Fin t))⟩} ≤
      asymHomThreshold (oddCycleFamily 5) {⟨m, H⟩} := by
    have hsetH : {α : ℝ | 0 ≤ α ∧ IsAsymHomAdmissible (oddCycleFamily 5) {⟨m, H⟩} α}.Nonempty :=
      ⟨1, zero_le_one, isAsymHomAdmissible_one hnonemptyH⟩
    refine csInf_le_csInf (bddBelow_asymHomAdmissibleSet _ _) hsetH ?_
    intro c hc
    obtain ⟨hc1, N, J, hJfree, hmap⟩ := hc
    refine ⟨hc1, N, J, ?_, hmap⟩
    intro p hp hcopy
    rw [Set.mem_singleton_iff] at hp
    subst hp
    exact hJfree _ (Set.mem_singleton _) (hsub.trans hcopy)
  rw [asymHomThreshold_c3_c5_clique_eq t ht3] at hle
  have ht_pos : (0 : ℝ) < (t : ℝ) := Nat.cast_pos.mpr (by omega)
  have hpos : (0 : ℝ) < 1 / (3 * (t : ℝ)) := by positivity
  linarith

/-! ### 4. Exact Threshold for Triangle-Free Targets & Conjecture Refutation -/

/-- **Theorem `thm:threshold-triangle`**:
$$\delta_{\hom}(\{C_3, C_5\}, \{C_3\}) = \frac{1}{9}.$$ -/
theorem asymHomThreshold_c3_c5_triangle_eq :
    asymHomThreshold (oddCycleFamily 5) (oddCycleFamily 3) = 1 / 9 := by
  have h3 := asymHomThreshold_c3_c5_clique_eq 3 le_rfl
  rw [oddCycleFamily_three]
  have hfree_iff : ∀ {N : ℕ} (J : SimpleGraph (Fin N)),
      FamilyFree ({⟨3, (⊤ : SimpleGraph (Fin 3))⟩} : Set (Σ n : ℕ, SimpleGraph (Fin n))) J ↔
        FamilyFree ({⟨3, cycleGraph 3⟩} : Set (Σ n : ℕ, SimpleGraph (Fin n))) J := by
    intro N J
    simp only [familyFree_singleton]
    exact ⟨fun h hC3 ↦ h (cycleGraphThreeIsoTop.symm.isContained.trans hC3),
      fun h hK3 ↦ h (cycleGraphThreeIsoTop.isContained.trans hK3)⟩
  have heq :
      asymHomThreshold (oddCycleFamily 5) {⟨3, cycleGraph 3⟩} =
      asymHomThreshold (oddCycleFamily 5) {⟨3, (⊤ : SimpleGraph (Fin 3))⟩} := by
    simp only [asymHomThreshold_def, isAsymHomAdmissible_def]
    congr 1
    ext c
    refine and_congr_right fun _ ↦ exists_congr fun N ↦ exists_congr fun J ↦ ?_
    exact and_congr_left' (hfree_iff J).symm
  rw [heq, h3]
  norm_num

/-- **Refutation of Gishboliner–Hurley–Wigderson's conjecture (`main.tex:76, 113, 132-138`)**:
it is false that $\delta_{\hom}(\{C_3, \ldots, C_{2t+3}\}, \{C_3, \ldots, C_{2t+1}\}) = 0$ for all
$t \ge 1$, since at $t = 1$ we have $\delta_{\hom}(\{C_3, C_5\}, \{C_3\}) = \frac{1}{9} \ne 0$. -/
theorem not_ghwAsymmetricOddCyclesConjecture :
    ¬ SimpleGraph.GhwAsymmetricOddCyclesConjecture := by
  rw [ghwAsymmetricOddCyclesConjecture_iff]
  intro hconj
  have h1 := hconj 1 le_rfl
  have h2 := asymHomThreshold_c3_c5_triangle_eq
  linarith

end Papers.arxiv_2609_25390
