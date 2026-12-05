module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shagnik Das, Bruce Reed, Jozef Skokan, "On
   Balance, To What Degree is Burr's Conjecture True?", arXiv:2606.11410,
   https://arxiv.org/abs/2606.11410. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_11410.CommonBipartite

/-!
# Upper Bound on Ramsey Numbers of Unbalanced Trees: Non-Centered Case (Proposition 3.1, Case 1)

Formalization of threshold arithmetic and **Case 1** (`lines 450–465`) of Proposition 3.1
(`Proposition \ref{mainlem}`) in Shagnik Das, Bruce Reed, and Jozef Skokan,
*On Balance, To What Degree is Burr's Conjecture True?* (`arXiv:2606.11410`).

## Main declarations

- `mainlem_threshold_le_two_point_zero_one_mul`, `five_mul_le_floor_two_point_zero_one_mul`:
  arithmetic comparisons between `2 * t₂ + max(5 * t₁² / (2 * t₂), 20 * √t₁)`, `2 * t₂ + 5 * t₁`,
  and `2.01 * t₂` across the regimes `16 ≤ t₁` and `1 ≤ t₁ ≤ 15`.
- `partition_card_sum`, `partition_D_card_ge`, `approx_part_degrees`: partition degree helpers.
- `exists_copy_compl_of_no_center_of_approxExtremalPartition`:
  Case 1 (`lines 450–465`), embedding `T` into `Gᶜ` when `T` has no center via pair-adaptive
  greedy embedding in `Gᶜ[C, D]` and Hall's theorem.

## Source correspondence

- `RamseyUnbalancedTrees.tex`:
  - Proposition `\ref{mainlem}`, Case 1 (`lines 450–465`).

## Formalization Notes

None.
-/

@[expose] public section

open scoped Finset

namespace Papers.arxiv_2606_11410

open SimpleGraph

/-! ### 1. Threshold Arithmetic, Partition Bounds, and Counting Helpers -/

section ArithmeticAndPartition

/-- Reindexes a subgraph copy across an equality of vertex sets. -/
def copyCastMain {W V : Type*} {T : SimpleGraph W} {G : SimpleGraph V}
    {A B : Set W} (hAB : A = B) (φ : (T.induce A).Copy G) : (T.induce B).Copy G := by
  subst hAB; exact φ

lemma copyCastMain_apply {W V : Type*} {T : SimpleGraph W} {G : SimpleGraph V}
    {A B : Set W} (hAB : A = B) (φ : (T.induce A).Copy G) (x : B) :
    copyCastMain hAB φ x = φ ⟨x.1, hAB ▸ x.2⟩ := by subst hAB; rfl

/-- For `16 ≤ t₁` and `500 * t₁ ≤ t₂`, the Proposition 3.1 threshold satisfies
`2 * t₂ + max(5 * t₁² / (2 * t₂), 20 * √t₁) ≤ (201 / 100) * t₂`. -/
theorem mainlem_threshold_le_two_point_zero_one_mul {t₁ t₂ : ℕ}
    (ht₁ : 16 ≤ t₁) (h500 : 500 * t₁ ≤ t₂) :
    2 * (t₂ : ℝ) + max (5 * (t₁ : ℝ) ^ 2 / (2 * (t₂ : ℝ))) (20 * Real.sqrt (t₁ : ℝ)) ≤
      (201 / 100 : ℝ) * (t₂ : ℝ) := by
  have ht₁r : (16 : ℝ) ≤ (t₁ : ℝ) := by exact_mod_cast ht₁
  have h500r : 500 * (t₁ : ℝ) ≤ (t₂ : ℝ) := by exact_mod_cast h500
  have ht₂_pos : (0 : ℝ) < (t₂ : ℝ) := by linarith
  have hsqrt_ge : (4 : ℝ) ≤ Real.sqrt (t₁ : ℝ) :=
    (Real.le_sqrt (by positivity) (by positivity)).mpr (by linarith)
  have hsqrt_sq : Real.sqrt (t₁ : ℝ) ^ 2 = (t₁ : ℝ) := Real.sq_sqrt (by linarith)
  have hterm2 : 20 * Real.sqrt (t₁ : ℝ) ≤ 5 * (t₁ : ℝ) := by nlinarith
  have hterm1 : 5 * (t₁ : ℝ) ^ 2 / (2 * (t₂ : ℝ)) ≤ 5 * (t₁ : ℝ) := by
    rw [div_le_iff₀ (by linarith)]; nlinarith
  have hmax : max (5 * (t₁ : ℝ) ^ 2 / (2 * (t₂ : ℝ))) (20 * Real.sqrt (t₁ : ℝ)) ≤
      5 * (t₁ : ℝ) := max_le hterm1 hterm2
  linarith

/-- For `500 * t₁ ≤ t₂`, `n = ⌊(201 / 100) * t₂⌋₊` satisfies
`2 * t₂ + 5 * t₁ ≤ n` and `(n : ℝ) ≤ (201 / 100) * t₂`. -/
theorem five_mul_le_floor_two_point_zero_one_mul {t₁ t₂ : ℕ}
    (h500 : 500 * t₁ ≤ t₂) :
    2 * t₂ + 5 * t₁ ≤ Nat.floor ((201 / 100 : ℝ) * (t₂ : ℝ)) ∧
      (Nat.floor ((201 / 100 : ℝ) * (t₂ : ℝ)) : ℝ) ≤ (201 / 100 : ℝ) * (t₂ : ℝ) := by
  have h500r : 500 * (t₁ : ℝ) ≤ (t₂ : ℝ) := by exact_mod_cast h500
  refine ⟨Nat.le_floor (by push_cast; linarith), Nat.floor_le (by positivity)⟩

lemma partition_card_sum {n : ℕ} {C D : Finset (Fin n)}
    (hdisj : Disjoint C D) (hcov : C ∪ D = Finset.univ) :
    C.card + D.card = n := by
  rw [← Finset.card_union_of_disjoint hdisj, hcov, Finset.card_univ, Fintype.card_fin]

lemma partition_D_card_ge {n t₁ t₂ : ℕ} {C D : Finset (Fin n)}
    (hsum : C.card + D.card = n) (hCD_le : C.card ≤ D.card)
    (hn_lo : 2 * (t₂ : ℝ) +
      max (5 * (t₁ : ℝ) ^ 2 / (2 * (t₂ : ℝ))) (20 * Real.sqrt (t₁ : ℝ)) ≤ (n : ℝ)) :
    (t₂ : ℝ) + max ((5 / 4 : ℝ) * (t₁ : ℝ) ^ 2 / (t₂ : ℝ)) (10 * Real.sqrt (t₁ : ℝ)) ≤
      (D.card : ℝ) := by
  have h2D : (n : ℝ) ≤ 2 * (D.card : ℝ) := by exact_mod_cast (by omega : n ≤ 2 * D.card)
  have hmax : 2 * max ((5 / 4 : ℝ) * (t₁ : ℝ) ^ 2 / (t₂ : ℝ)) (10 * Real.sqrt (t₁ : ℝ)) ≤
      max (5 * (t₁ : ℝ) ^ 2 / (2 * (t₂ : ℝ))) (20 * Real.sqrt (t₁ : ℝ)) := by
    rcases le_total ((5 / 4 : ℝ) * (t₁ : ℝ) ^ 2 / (t₂ : ℝ)) (10 * Real.sqrt (t₁ : ℝ)) with h | h
    · rw [max_eq_right h]; exact le_trans (by linarith) (le_max_right _ _)
    · rw [max_eq_left h]; refine le_trans ?_ (le_max_left _ _); ring_nf; linarith
  linarith

lemma partition_D_card_ge_nat {n t₁ t₂ : ℕ} {C D : Finset (Fin n)}
    (hsum : C.card + D.card = n) (hCD_le : C.card ≤ D.card)
    (hn_lo : 2 * (t₂ : ℝ) +
      max (5 * (t₁ : ℝ) ^ 2 / (2 * (t₂ : ℝ))) (20 * Real.sqrt (t₁ : ℝ)) ≤ (n : ℝ)) :
    t₂ ≤ D.card := by
  have hD := partition_D_card_ge hsum hCD_le hn_lo
  have hnn : (0 : ℝ) ≤ max ((5 / 4 : ℝ) * (t₁ : ℝ) ^ 2 / (t₂ : ℝ)) (10 * Real.sqrt (t₁ : ℝ)) :=
    le_trans (by positivity) (le_max_right _ _)
  exact_mod_cast (show (t₂ : ℝ) ≤ (D.card : ℝ) by linarith)

lemma approx_part_degrees {n t₁ t₂ : ℕ} {G : SimpleGraph (Fin n)}
    [DecidableRel G.Adj] {C D : Finset (Fin n)}
    (hpart : IsApproxExtremalPartition G t₁ C D) (hCD_le : C.card ≤ D.card) (ht₂ : 1 ≤ t₂)
    (hn_lo : 2 * (t₂ : ℝ) +
      max (5 * (t₁ : ℝ) ^ 2 / (2 * (t₂ : ℝ))) (20 * Real.sqrt (t₁ : ℝ)) ≤ (n : ℝ)) :
    (∀ x ∈ C, t₂ - 2 * t₁ ≤ (Gᶜ.neighborFinset x ∩ D).card ∧
      (G.neighborFinset x ∩ D).card ≤ t₁ ∧
      t₂ - 2 * t₁ ≤ (G.neighborFinset x ∩ C).card) ∧
    (∀ y ∈ D, t₂ - 2 * t₁ ≤ (Gᶜ.neighborFinset y ∩ C).card ∧
      (G.neighborFinset y ∩ C).card ≤ t₁ ∧
      t₂ - 2 * t₁ ≤ (G.neighborFinset y ∩ D).card) ∧
    t₂ - 2 * t₁ ≤ C.card := by
  have hsum := partition_card_sum hpart.1 hpart.2.1
  have hD_ge : t₂ ≤ D.card := partition_D_card_ge_nat hsum hCD_le hn_lo
  have hn_ge : 2 * t₂ ≤ n := by
    have hnonneg : (0 : ℝ) ≤ max (5 * (t₁ : ℝ) ^ 2 / (2 * (t₂ : ℝ))) (20 * Real.sqrt (t₁ : ℝ)) :=
      le_max_of_le_left (by positivity)
    exact_mod_cast (show 2 * (t₂ : ℝ) ≤ (n : ℝ) by linarith only [hn_lo, hnonneg])
  have hnat_of_real : ∀ k : ℕ, (n : ℝ) / 2 - 2 * (t₁ : ℝ) ≤ (k : ℝ) → t₂ - 2 * t₁ ≤ k := by
    intro k hk
    have h2 : n ≤ 2 * k + 4 * t₁ := by
      exact_mod_cast (show (n : ℝ) ≤ 2 * (k : ℝ) + 4 * (t₁ : ℝ) by linarith)
    omega
  rw [isApproxExtremalPartition_iff] at hpart
  refine ⟨fun x hx ↦ ?_, fun y hy ↦ ?_, ?_⟩
  · obtain ⟨h1, h2, h3⟩ := (hpart.2.2).1 x hx
    exact ⟨hnat_of_real _ h1, h2, hnat_of_real _ h3⟩
  · obtain ⟨h1, h2, h3⟩ := (hpart.2.2).2 y hy
    exact ⟨hnat_of_real _ h1, h2, hnat_of_real _ h3⟩
  · obtain ⟨y₀, hy₀⟩ := Finset.card_pos.mp (by omega : 0 < D.card)
    exact (hnat_of_real _ ((hpart.2.2).2 y₀ hy₀).1).trans
      (Finset.card_le_card Finset.inter_subset_right)

lemma sdiff_compl_neighborFinset_inter_eq {n : ℕ} (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] {C D : Finset (Fin n)} (hdisj : Disjoint C D) {x : Fin n} (hx : x ∈ C) :
    D \ Gᶜ.neighborFinset x = G.neighborFinset x ∩ D := by
  ext y; simp only [Finset.mem_sdiff, mem_neighborFinset, compl_adj, Finset.mem_inter]
  refine ⟨fun ⟨hyD, hnot⟩ ↦ ?_, fun ⟨hadj, hyD⟩ ↦ ⟨hyD, fun h ↦ h.2 hadj⟩⟩
  have hne : x ≠ y := fun h ↦ Finset.disjoint_left.mp hdisj hx (h ▸ hyD)
  by_cases hadj : G.Adj x y
  · exact ⟨hadj, hyD⟩
  · exact False.elim (hnot ⟨hne, hadj⟩)

lemma card_compl_neighborFinset_inter_add {n : ℕ} (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] {C D : Finset (Fin n)} (hdisj : Disjoint C D) {x : Fin n} (hx : x ∈ C) :
    (Gᶜ.neighborFinset x ∩ D).card + (G.neighborFinset x ∩ D).card = D.card := by
  rw [← sdiff_compl_neighborFinset_inter_eq G hdisj hx, Finset.inter_comm]
  exact Finset.card_inter_add_card_sdiff D (Gᶜ.neighborFinset x)

lemma degree_add_compl_eq_pred {n : ℕ} (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] (v : Fin n) :
    G.degree v + Gᶜ.degree v = n - 1 := by
  classical
  have hdisj : Disjoint (G.neighborFinset v) (Gᶜ.neighborFinset v) := Finset.disjoint_left.mpr
    fun u h1 h2 ↦ ((Gᶜ.mem_neighborFinset v u).mp h2).2 ((G.mem_neighborFinset v u).mp h1)
  have hunion : G.neighborFinset v ∪ Gᶜ.neighborFinset v = Finset.univ.erase v := by
    ext u; simp only [Finset.mem_union, mem_neighborFinset, compl_adj, Finset.mem_erase,
      Finset.mem_univ, and_true]
    exact ⟨fun h ↦ h.elim (fun hG ↦ hG.ne.symm) (fun hGc ↦ hGc.1.symm),
      fun hne ↦ (em (G.Adj v u)).elim Or.inl fun hnot ↦ Or.inr ⟨hne.symm, hnot⟩⟩
  rw [← G.card_neighborFinset_eq_degree, ← Gᶜ.card_neighborFinset_eq_degree,
    ← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_erase_of_mem (Finset.mem_univ v),
    Finset.card_univ, Fintype.card_fin]

lemma sum_card_neighborFinset_inter_comm {n : ℕ} (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] (A B : Finset (Fin n)) :
    ∑ x ∈ A, (G.neighborFinset x ∩ B).card = ∑ y ∈ B, (G.neighborFinset y ∩ A).card := by
  have hL : ∑ x ∈ A, (G.neighborFinset x ∩ B).card =
      ∑ x ∈ A, ∑ y ∈ B, if G.Adj x y then (1 : ℕ) else 0 :=
    Finset.sum_congr rfl fun x _ ↦ by
      rw [Finset.inter_comm, ← Finset.filter_mem_eq_inter, Finset.card_filter]
      exact Finset.sum_congr rfl fun y _ ↦ by simp [mem_neighborFinset]
  have hR : ∑ y ∈ B, (G.neighborFinset y ∩ A).card =
      ∑ y ∈ B, ∑ x ∈ A, if G.Adj x y then (1 : ℕ) else 0 :=
    Finset.sum_congr rfl fun y _ ↦ by
      rw [Finset.inter_comm, ← Finset.filter_mem_eq_inter, Finset.card_filter]
      exact Finset.sum_congr rfl fun x _ ↦ by simp [mem_neighborFinset, G.adj_comm]
  rw [hL, hR, Finset.sum_comm]

lemma ncard_inter_add_inter_compl {n : ℕ} {C D : Finset (Fin n)}
    (hdisj : Disjoint C D) (hcov : C ∪ D = Finset.univ) (U : Set (Fin n)) :
    (U ∩ (D : Set (Fin n))).ncard + (U ∩ (C : Set (Fin n))).ncard = U.ncard := by
  have hdisj_U : Disjoint (U ∩ (D : Set (Fin n))) (U ∩ (C : Set (Fin n))) :=
    Set.disjoint_left.mpr fun _ h1 h2 ↦ Finset.disjoint_left.mp hdisj h2.2 h1.2
  have hunion_U : (U ∩ (D : Set (Fin n))) ∪ (U ∩ (C : Set (Fin n))) = U := by
    ext z; simp only [Set.mem_union, Set.mem_inter_iff, Finset.mem_coe]
    refine ⟨fun h ↦ h.elim And.left And.left, fun hzU ↦ ?_⟩
    rcases Finset.mem_union.mp (hcov ▸ Finset.mem_univ z) with hzC | hzD
    exacts [Or.inr ⟨hzU, hzC⟩, Or.inl ⟨hzU, hzD⟩]
  rw [← Set.ncard_union_eq hdisj_U (Set.toFinite _) (Set.toFinite _), hunion_U]

lemma ncard_preimage_le_ncard_set {W V : Type*} [Finite W] {T : SimpleGraph W}
    {G : SimpleGraph V} {S : Set W} (φ : (T.induce S).Copy G) (U : Set V) :
    ((φ : S → V) ⁻¹' U).ncard ≤ S.ncard := by
  have h1 : ((φ : S → V) ⁻¹' U).ncard ≤ (Set.univ : Set S).ncard :=
    Set.ncard_le_ncard (Set.subset_univ _) (Set.toFinite _)
  rwa [Set.ncard_univ, Nat.card_coe_set_eq] at h1

lemma ncard_sdiff_singleton_of_mem {W : Type*} [Finite W] {S : Set W} {w : W}
    (hw : w ∈ S) : (S \ {w}).ncard + 1 = S.ncard := by
  have h := Set.ncard_sdiff_add_ncard_of_subset (Set.singleton_subset_iff.mpr hw) (Set.toFinite S)
  rwa [Set.ncard_singleton] at h

lemma bridgeReachSet_sdiff_singleton_ncard {W : Type*} [Finite W] (T : SimpleGraph W)
    (y c : W) : (T.bridgeReachSet y c \ {y}).ncard = (T.bridgeReachSet y c).ncard - 1 := by
  have h := ncard_sdiff_singleton_of_mem (T.self_mem_bridgeReachSet y c); omega

lemma disjoint_bridgeReachSet_of_ne_root {W : Type*} {T : SimpleGraph W} (hT : T.IsTree)
    {c y₁ y₂ : W} (hy₁ : T.Adj c y₁) (hy₂ : T.Adj c y₂) (hne : y₁ ≠ y₂) :
    Disjoint (T.bridgeReachSet y₁ c) (T.bridgeReachSet y₂ c) :=
  hT.pairwise_disjoint_bridgeReachSet_neighborSet c (i := ⟨y₁, hy₁⟩) (j := ⟨y₂, hy₂⟩)
    (fun h ↦ hne (congrArg Subtype.val h))

lemma mem_bridgeReachSet_of_adj_of_ne {W : Type*} {T : SimpleGraph W} (hT : T.IsTree)
    {c y w p : W} (hcy : T.Adj c y) (hwB : w ∈ T.bridgeReachSet y c \ {y})
    (hpw : T.Adj p w) (hpy : p ≠ y) :
    p ∈ T.bridgeReachSet y c \ {y} := by
  have hp_in : p ∈ T.bridgeReachSet y c := by
    have h1 := hwB.1
    rw [mem_bridgeReachSet] at h1 ⊢
    refine h1.trans (Adj.reachable (deleteEdges_adj.mpr ⟨hpw.symm, fun heq ↦ ?_⟩))
    rcases Sym2.eq_iff.mp (Set.mem_singleton_iff.mp heq) with ⟨_, h1'⟩ | ⟨_, h2'⟩
    · exact Set.disjoint_left.mp (disjoint_bridgeReachSet_of_ne_root hT (h1' ▸ hpw) hcy hwB.2)
        (T.self_mem_bridgeReachSet w c) hwB.1
    · exact hpy h2'
  exact ⟨hp_in, hpy⟩

lemma not_adj_root_of_notMem_subtree {W : Type*} {T : SimpleGraph W} (hT : T.IsTree)
    {S : Set W} (hS : (T.induce S).IsTree) {c p w : W} (hc : c ∈ S) (hp : p ∈ S)
    (hpc : p ≠ c) (hw : w ∉ S) (hpw : T.Adj p w) : ¬ T.Adj c w := fun hcw ↦ by
  let r := hS.uniquePath ⟨c, hc⟩ ⟨p, hp⟩
  let rT : T.Walk c p := r.map (Embedding.induce (G := T) S).toHom
  have hrT : rT.IsPath := (hS.uniquePath_isPath ⟨c, hc⟩ ⟨p, hp⟩).map Subtype.val_injective
  let cT : T.Walk c p := .cons hcw (.cons hpw.symm .nil)
  have hcT : cT.IsPath := Walk.IsPath.mk' (by
    simp [cT, hcw.ne, hpc.symm, hpw.ne.symm])
  have heq : rT = cT := Subtype.mk.inj
    ((hT.isAcyclic.subsingleton_path c p).elim ⟨rT, hrT⟩ ⟨cT, hcT⟩)
  have hw_supp : w ∈ (r.map (Embedding.induce (G := T) S).toHom).support := by
    change w ∈ rT.support; rw [heq]; simp [cT]
  rw [Walk.support_map, List.mem_map] at hw_supp
  obtain ⟨x, _, rfl⟩ := hw_supp
  exact hw x.2

lemma greedy_const_target_lhs_lt {W V : Type*} [Finite W] {T : SimpleGraph W}
    {G : SimpleGraph V} {S₀ S₁ : Set W} (hS₀ : S₀ ⊆ S₁) (φ₀ : (T.induce S₀).Copy G)
    (target : W → Set V) (T_const : Set V) (_htarget : ∀ x ∈ S₁ \ S₀, target x = T_const)
    {w : W} (hw : w ∈ S₁ \ S₀) :
    {x : S₀ | φ₀ x ∈ target w}.ncard +
      {x ∈ (S₁ \ S₀) \ {w} | ¬ Disjoint (target x) (target w)}.ncard < S₁.ncard := by
  have h1 : {x : S₀ | φ₀ x ∈ target w}.ncard ≤ S₀.ncard := by
    have := Set.ncard_le_ncard (Set.subset_univ {x : S₀ | φ₀ x ∈ target w}) (Set.toFinite _)
    rwa [Set.ncard_univ, Nat.card_coe_set_eq] at this
  have hsub : {x ∈ (S₁ \ S₀) \ {w} | ¬ Disjoint (target x) (target w)} ⊆ (S₁ \ S₀) \ {w} :=
    fun x hx ↦ hx.1
  have h2 := Set.ncard_le_ncard hsub (Set.toFinite _)
  have h3 := ncard_sdiff_singleton_of_mem hw
  have h4 := Set.ncard_sdiff_add_ncard_of_subset hS₀ (Set.toFinite S₁)
  omega

lemma exists_antitone_fin_equiv {m : ℕ} (w : Fin m → ℕ) :
    ∃ σ : Fin m ≃ Fin m, Antitone (w ∘ σ) := by
  induction m with
  | zero => exact ⟨Equiv.refl _, fun i ↦ Fin.elim0 i⟩
  | succ m ih =>
    obtain ⟨i₀, _, hi₀⟩ := Finset.exists_max_image Finset.univ w Finset.univ_nonempty
    let e₀ : Fin (m + 1) ≃ Fin (m + 1) := Equiv.swap 0 i₀
    let w' : Fin m → ℕ := fun j ↦ w (e₀ j.succ)
    obtain ⟨σ', hσ'⟩ := ih w'
    let lift : Fin (m + 1) ≃ Fin (m + 1) :=
      { toFun := Fin.cases 0 (fun j ↦ (σ' j).succ)
        invFun := Fin.cases 0 (fun j ↦ (σ'.symm j).succ)
        left_inv := Fin.cases rfl (fun j ↦ by simp)
        right_inv := Fin.cases rfl (fun j ↦ by simp) }
    refine ⟨lift.trans e₀, fun a b hab ↦ ?_⟩
    cases a using Fin.cases with
    | zero => exact hi₀ _ (Finset.mem_univ _)
    | succ a =>
      cases b using Fin.cases with
      | zero => exact absurd hab (Nat.not_le.mpr (Fin.succ_pos a))
      | succ b => exact hσ' (Fin.succ_le_succ_iff.mp hab)

lemma subtree_growth_chain_props {W : Type*} [Finite W] {T : SimpleGraph W}
    (hT : T.IsTree) {S₀ S₁ : Set W} (hS₀ : (T.induce S₀).IsTree) (hS₁ : (T.induce S₁).IsTree)
    (hsub : S₀ ⊆ S₁) :
    ∃ S : ℕ → Set W,
      S 0 = S₀ ∧
      S (S₁.ncard - S₀.ncard) = S₁ ∧
      (∀ k ≤ S₁.ncard - S₀.ncard, (T.induce (S k)).IsTree) ∧
      (∀ k ≤ S₁.ncard - S₀.ncard, S₀ ⊆ S k) ∧
      (∀ k ≤ S₁.ncard - S₀.ncard, S k ⊆ S₁) ∧
      (∀ k ≤ S₁.ncard - S₀.ncard, (S k).ncard = S₀.ncard + k) ∧
      (∀ k < S₁.ncard - S₀.ncard,
        S k ⊆ S (k + 1) ∧ ∃ w ∉ S k, S (k + 1) = insert w (S k) ∧
          ∃ p ∈ S k, T.Adj p w ∧ ∀ q ∈ S k, T.Adj q w → q = p) := by
  obtain ⟨S, hS0, hSm, hSt, hStep⟩ := IsTree.exists_subtree_growth_chain hT hS₀ hS₁ hsub
  refine ⟨S, hS0, hSm, hSt, fun k hk ↦ ?_, fun k hk ↦ ?_, fun k hk ↦ ?_, fun k hk ↦ ?_⟩
  · induction k with
    | zero => rw [hS0]
    | succ k ih => exact (ih (by omega)).trans (hStep k (by omega)).1
  · induction hn : S₁.ncard - S₀.ncard - k generalizing k with
    | zero => rw [show k = S₁.ncard - S₀.ncard by omega, hSm]
    | succ d ih => exact (hStep k (by omega)).1.trans (ih (k + 1) (by omega) (by omega))
  · induction k with
    | zero => rw [hS0, add_zero]
    | succ k ih =>
      obtain ⟨_, w, hw_not, hSk1_eq, _⟩ := hStep k (by omega)
      rw [hSk1_eq, Set.ncard_insert_of_notMem hw_not (Set.toFinite _), ih (by omega), add_assoc]
  · obtain ⟨h1, w, hw, h2, p, ⟨hp1, hp2⟩, hp3⟩ := hStep k hk
    exact ⟨h1, w, hw, h2, p, hp1, hp2, fun q hq1 hq2 ↦ hp3 q ⟨hq1, hq2⟩⟩

end ArithmeticAndPartition

/-! ### 2. Case 1: `T` Has No Center (`lines 450–465`) -/

section CaseNoCenter

private lemma exists_pair_partner_in_C {n t₁ t₂ : ℕ} (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] {C D : Finset (Fin n)}
    (hpart : IsApproxExtremalPartition G t₁ C D) (hCD_le : C.card ≤ D.card)
    (ht₁ : 1 ≤ t₁) (h500 : 500 * t₁ ≤ t₂)
    (hn_lo : 2 * (t₂ : ℝ) +
      max (5 * (t₁ : ℝ) ^ 2 / (2 * (t₂ : ℝ))) (20 * Real.sqrt (t₁ : ℝ)) ≤ (n : ℝ))
    {vj : Fin n} (hvj : vj ∈ C) {u : Fin n} (hu : u ∈ D)
    {used : Finset (Fin n)} (hused : (used ∩ C).card < t₁) :
    ∃ x ∈ (Gᶜ.neighborFinset u ∩ C) \ used,
      t₂ ≤ ((Gᶜ.neighborFinset vj ∪ Gᶜ.neighborFinset x) ∩ D).card := by
  classical
  have hsum := partition_card_sum hpart.1 hpart.2.1
  have hD_real := partition_D_card_ge hsum hCD_le hn_lo
  obtain ⟨hCdeg, hDdeg, _⟩ := approx_part_degrees hpart hCD_le (by omega) hn_lo
  let R : Finset (Fin n) := D \ Gᶜ.neighborFinset vj
  have hR_eq : R = G.neighborFinset vj ∩ D :=
    sdiff_compl_neighborFinset_inter_eq G hpart.1 hvj
  have hR_card : R.card ≤ t₁ := hR_eq ▸ (hCdeg vj hvj).2.1
  have hsum_edges : ∑ x ∈ C, (G.neighborFinset x ∩ R).card ≤ t₁ ^ 2 := by
    rw [sum_card_neighborFinset_inter_comm G C R]
    calc ∑ y ∈ R, (G.neighborFinset y ∩ C).card
        ≤ ∑ _y ∈ R, t₁ := Finset.sum_le_sum fun y hy ↦ (hDdeg y (Finset.mem_sdiff.mp hy).1).2.1
      _ = R.card * t₁ := by simp
      _ ≤ t₁ * t₁ := Nat.mul_le_mul_right t₁ hR_card
      _ = t₁ ^ 2 := (sq t₁).symm
  let thresh : ℝ := (5 / 4 : ℝ) * (t₁ : ℝ) ^ 2 / (t₂ : ℝ)
  let Bad : Finset (Fin n) := C.filter fun x ↦ thresh < ((G.neighborFinset x ∩ R).card : ℝ)
  have ht₁r : (1 : ℝ) ≤ (t₁ : ℝ) := by exact_mod_cast ht₁
  have h500r : 500 * (t₁ : ℝ) ≤ (t₂ : ℝ) := by exact_mod_cast h500
  have ht₂_pos : (0 : ℝ) < (t₂ : ℝ) := by linarith
  have hBad_card : (Bad.card : ℝ) ≤ (4 / 5 : ℝ) * (t₂ : ℝ) := by
    have hmul : (Bad.card : ℝ) * thresh ≤ (t₁ : ℝ) ^ 2 := by
      calc (Bad.card : ℝ) * thresh
          = ∑ _x ∈ Bad, thresh := by simp
        _ ≤ ∑ x ∈ Bad, ((G.neighborFinset x ∩ R).card : ℝ) :=
            Finset.sum_le_sum fun x hx ↦ (Finset.mem_filter.mp hx).2.le
        _ ≤ ∑ x ∈ C, ((G.neighborFinset x ∩ R).card : ℝ) :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ C)
              fun _ _ _ ↦ Nat.cast_nonneg _
        _ ≤ (t₁ : ℝ) ^ 2 := by exact_mod_cast hsum_edges
    have h1 : (Bad.card : ℝ) * ((5 / 4 : ℝ) * (t₁ : ℝ) ^ 2) ≤ (t₁ : ℝ) ^ 2 * (t₂ : ℝ) := by
      have := (div_le_iff₀ ht₂_pos).mp (show (Bad.card : ℝ) * ((5 / 4 : ℝ) * (t₁ : ℝ) ^ 2) /
        (t₂ : ℝ) ≤ (t₁ : ℝ) ^ 2 by simpa [thresh, mul_div_assoc] using hmul)
      linarith
    have ht₁_sq_pos : (0 : ℝ) < (t₁ : ℝ) ^ 2 := by positivity
    nlinarith
  let Avail : Finset (Fin n) := (Gᶜ.neighborFinset u ∩ C) \ used
  have hAvail_card : t₂ - 3 * t₁ ≤ Avail.card := by
    have h1 := (hDdeg u hu).1
    have h2 := Finset.card_sdiff_add_card_inter (Gᶜ.neighborFinset u ∩ C) used
    have h3 : ((Gᶜ.neighborFinset u ∩ C) ∩ used).card ≤ (used ∩ C).card :=
      Finset.card_le_card fun z hz ↦ by
        simp only [Finset.mem_inter] at hz ⊢; exact ⟨hz.2, hz.1.2⟩
    dsimp only [Avail]; omega
  have hAvail_not_sub : ¬ Avail ⊆ Bad := by
    intro hsub
    have hle : (Avail.card : ℝ) ≤ (Bad.card : ℝ) := Nat.cast_le.mpr (Finset.card_le_card hsub)
    have hAv_real : (t₂ : ℝ) ≤ (Avail.card : ℝ) + 3 * (t₁ : ℝ) := by
      exact_mod_cast (show t₂ ≤ Avail.card + 3 * t₁ by omega)
    linarith
  obtain ⟨x, hxAv, hxBad⟩ := Finset.not_subset.mp hAvail_not_sub
  refine ⟨x, hxAv, ?_⟩
  have hxC : x ∈ C := (Finset.mem_inter.mp (Finset.mem_sdiff.mp hxAv).1).2
  have hx_le : ((G.neighborFinset x ∩ R).card : ℝ) ≤ thresh := by
    simp only [Bad, Finset.mem_filter] at hxBad; exact le_of_not_gt fun h ↦ hxBad ⟨hxC, h⟩
  have hdisj_union : ((Gᶜ.neighborFinset vj ∪ Gᶜ.neighborFinset x) ∩ D).card +
      (G.neighborFinset x ∩ R).card = D.card := by
    have hcompl : D \ (Gᶜ.neighborFinset vj ∪ Gᶜ.neighborFinset x) =
        G.neighborFinset x ∩ R := by
      ext y; simp only [Finset.mem_sdiff, Finset.mem_inter, Finset.mem_union, mem_neighborFinset,
        compl_adj, R]
      refine ⟨fun ⟨hyD, hnot⟩ ↦ ?_, fun ⟨hG, hyD, h1⟩ ↦
        ⟨hyD, fun hor ↦ hor.elim h1 fun h2 ↦ h2.2 hG⟩⟩
      have hne : x ≠ y := fun h ↦ Finset.disjoint_left.mp hpart.1 hxC (h ▸ hyD)
      have h1 : ¬ Gᶜ.Adj vj y := fun h ↦ hnot (Or.inl h)
      have h2 : ¬ Gᶜ.Adj x y := fun h ↦ hnot (Or.inr h)
      refine ⟨?_, hyD, h1⟩; by_contra hG; exact h2 ⟨hne, hG⟩
    rw [← hcompl, Finset.inter_comm]
    exact Finset.card_inter_add_card_sdiff D (Gᶜ.neighborFinset vj ∪ Gᶜ.neighborFinset x)
  have hD_split : (((Gᶜ.neighborFinset vj ∪ Gᶜ.neighborFinset x) ∩ D).card : ℝ) +
      ((G.neighborFinset x ∩ R).card : ℝ) = (D.card : ℝ) := by exact_mod_cast hdisj_union
  have hmax_le : (5 / 4 : ℝ) * (t₁ : ℝ) ^ 2 / (t₂ : ℝ) ≤
      max ((5 / 4 : ℝ) * (t₁ : ℝ) ^ 2 / (t₂ : ℝ)) (10 * Real.sqrt (t₁ : ℝ)) := le_max_left _ _
  exact_mod_cast (show (t₂ : ℝ) ≤ (((Gᶜ.neighborFinset vj ∪ Gᶜ.neighborFinset x) ∩ D).card : ℝ) by
    dsimp [thresh] at hx_le; linarith)

private lemma no_center_hall_obstruction {W : Type*} [Finite W] {T : SimpleGraph W}
    {t₁ t₂ n : ℕ} (hT : IsUnbalancedTree T t₁ t₂) (ht₁ : 1 ≤ t₁) (h500 : 500 * t₁ ≤ t₂)
    {I₁ I₂ : Set W} (hBip : T.IsBipartiteWith I₁ I₂) (hcov : I₁ ∪ I₂ = Set.univ)
    (hc₁ : I₁.ncard = t₁) (hc₂ : I₂.ncard = t₂)
    (hno_center : ∀ c : W, ¬ IsTreeCenter T I₂ t₂ c)
    {G : SimpleGraph (Fin n)} [DecidableRel G.Adj] {C D : Finset (Fin n)}
    (hdisj : Disjoint C D) (hcovCD : C ∪ D = Finset.univ)
    (hC_deg : ∀ x ∈ C, t₂ - 2 * t₁ ≤ (Gᶜ.neighborFinset x ∩ D).card)
    (s : Fin t₁ ≃ I₁)
    (hanti : Antitone (fun i : Fin t₁ ↦ (T.neighborSet (s i).1 ∩ treeLeavesInPart₂ T I₂).ncard))
    (φ : (T.induce ((treeLeavesInPart₂ T I₂)ᶜ : Set W)).Copy Gᶜ)
    (hφ₁ : ∀ x : ((treeLeavesInPart₂ T I₂)ᶜ : Set W), x.1 ∈ I₁ → φ x ∈ C)
    (hpair : ∀ i : ℕ, ∀ hi : 2 * i + 1 < t₁,
      t₂ ≤ ((Gᶜ.neighborFinset (φ ⟨(s ⟨2 * i, by omega⟩).1, fun hL ↦
          Set.disjoint_left.mp hBip.disjoint (s ⟨2 * i, by omega⟩).2 hL.2⟩) ∪
        Gᶜ.neighborFinset (φ ⟨(s ⟨2 * i + 1, hi⟩).1, fun hL ↦
          Set.disjoint_left.mp hBip.disjoint (s ⟨2 * i + 1, hi⟩).2 hL.2⟩)) ∩ D).card) :
    ¬ ∃ L' : Set W, L' ⊆ treeLeavesInPart₂ T I₂ ∧ L'.Nonempty ∧
      let U : Set (Fin n) :=
        {v : Fin n | ∃ p : ((treeLeavesInPart₂ T I₂)ᶜ : Set W),
          (∃ ℓ ∈ L', T.Adj ℓ p.1) ∧ Gᶜ.Adj (φ p) v}
      U.ncard < L'.ncard + (φ ⁻¹' U).ncard := by
  classical
  have := Fintype.ofFinite W
  let L₂ := treeLeavesInPart₂ T I₂
  rintro ⟨L', hL'sub, ⟨ℓ₀, hℓ₀⟩, hlt⟩
  let U : Set (Fin n) :=
    {v : Fin n | ∃ p : (L₂ᶜ : Set W), (∃ ℓ ∈ L', T.Adj ℓ p.1) ∧ Gᶜ.Adj (φ p) v}
  let P_U : Set (L₂ᶜ : Set W) := Set.preimage φ U
  change U.ncard < L'.ncard + P_U.ncard at hlt
  let Widx : Finset (Fin t₁) := Finset.univ.filter fun j : Fin t₁ ↦ ∃ ℓ ∈ L', T.Adj ℓ (s j).1
  by_cases hex_pair : ∃ i : ℕ, ∃ hi : 2 * i + 1 < t₁,
      (⟨2 * i, by omega⟩ : Fin t₁) ∈ Widx ∧ (⟨2 * i + 1, hi⟩ : Fin t₁) ∈ Widx
  · obtain ⟨i, hi, h2i, h2i1⟩ := hex_pair
    obtain ⟨ℓ₁, hℓ₁L', hℓ₁_adj⟩ := (Finset.mem_filter.mp h2i).2
    obtain ⟨ℓ₂, hℓ₂L', hℓ₂_adj⟩ := (Finset.mem_filter.mp h2i1).2
    let p₁ : (L₂ᶜ : Set W) := ⟨(s ⟨2 * i, by omega⟩).1, fun hL ↦
      Set.disjoint_left.mp hBip.disjoint (s ⟨2 * i, by omega⟩).2 hL.2⟩
    let p₂ : (L₂ᶜ : Set W) := ⟨(s ⟨2 * i + 1, hi⟩).1, fun hL ↦
      Set.disjoint_left.mp hBip.disjoint (s ⟨2 * i + 1, hi⟩).2 hL.2⟩
    have hUD_sub : (((Gᶜ.neighborFinset (φ p₁) ∪ Gᶜ.neighborFinset (φ p₂)) ∩ D : Finset (Fin n)) :
        Set (Fin n)) ⊆ U ∩ (D : Set (Fin n)) := by
      intro z hz
      simp only [Finset.mem_coe, Finset.mem_inter, Finset.mem_union, mem_neighborFinset] at hz
      refine ⟨?_, hz.2⟩
      rcases hz.1 with h1 | h2
      exacts [⟨p₁, ⟨ℓ₁, hℓ₁L', hℓ₁_adj⟩, h1⟩, ⟨p₂, ⟨ℓ₂, hℓ₂L', hℓ₂_adj⟩, h2⟩]
    have hUD_ge : t₂ ≤ (U ∩ (D : Set (Fin n))).ncard :=
      (hpair i hi).trans (Set.ncard_coe_finset _ ▸ Set.ncard_le_ncard hUD_sub (Set.toFinite _))
    let fφ : (L₂ᶜ : Set W) → Fin n := fun x ↦ φ x
    have hfφ_inj : Function.Injective fφ := fun x y h ↦ φ.injective h
    have hU_split := ncard_inter_add_inter_compl hdisj hcovCD U
    have hpre_split := ncard_inter_add_inter_compl hdisj hcovCD (fφ '' P_U)
    rw [Set.ncard_image_of_injective _ hfφ_inj] at hpre_split
    have hpre_C : ((fφ '' P_U) ∩ (C : Set (Fin n))).ncard ≤ (U ∩ (C : Set (Fin n))).ncard :=
      Set.ncard_le_ncard (by rintro _ ⟨⟨x, hx, heq⟩, hxC⟩; exact ⟨heq ▸ hx, hxC⟩) (Set.toFinite _)
    have hpre_D : ((fφ '' P_U) ∩ (D : Set (Fin n))).ncard ≤ (I₂ \ L₂).ncard := by
      have himg : ((fφ '' P_U) ∩ (D : Set (Fin n))) ⊆
          fφ '' {x : (L₂ᶜ : Set W) | x.1 ∈ I₂ \ L₂} := by
        rintro _ ⟨⟨x, _, heq⟩, hxD⟩
        refine ⟨x, ⟨?_, x.2⟩, heq⟩
        rcases Set.eq_univ_iff_forall.mp hcov x.1 with hx₁ | hx₂
        · have hxD' : fφ x ∈ D := heq.symm ▸ hxD
          exact False.elim (Finset.disjoint_left.mp hdisj (hφ₁ x hx₁) hxD')
        · exact hx₂
      refine (Set.ncard_le_ncard himg (Set.toFinite _)).trans ?_
      rw [Set.ncard_image_of_injective _ hfφ_inj,
        ← Set.ncard_image_of_injective _ (Subtype.val_injective :
          Function.Injective fun x : (L₂ᶜ : Set W) ↦ x.1)]
      exact Set.ncard_le_ncard (by rintro _ ⟨x, hx, heq⟩; exact heq ▸ hx) (Set.toFinite _)
    have hI₂_sum : L₂.ncard + (I₂ \ L₂).ncard = t₂ := by
      rw [add_comm]
      exact (Set.ncard_sdiff_add_ncard_of_subset Set.inter_subset_right
        (Set.toFinite I₂)).trans hc₂
    have hL'L₂ : L'.ncard ≤ L₂.ncard := Set.ncard_le_ncard hL'sub (Set.toFinite L₂)
    omega
  · push Not at hex_pair
    have hcompl := noncenter_leaf_pair_complement_lt hT ht₁ h500 hBip hcov hc₁ hc₂
      hno_center s hanti Widx fun i hi ⟨h1, h2⟩ ↦ hex_pair i hi h1 h2
    let f : Fin t₁ → Finset W := fun j ↦ (T.neighborSet (s j).1 ∩ L₂).toFinset
    have hL'sub_bi : L'.toFinset ⊆ Widx.biUnion f := by
      intro ℓ hℓ
      have hℓL' : ℓ ∈ L' := Set.mem_toFinset.mp hℓ
      have hℓL₂ : ℓ ∈ L₂ := hL'sub hℓL'
      let j₀ : Fin t₁ := s.symm ⟨leafParent T ℓ, leafParent_mem_part₁ hBip hℓL₂.1 hℓL₂.2⟩
      have hℓ_adj : T.Adj ℓ (s j₀).1 := by
        have h_eq : (s j₀).1 = leafParent T ℓ := congrArg Subtype.val (s.apply_symm_apply _)
        rw [h_eq]; exact adj_leafParent_of_isLeaf hℓL₂.1
      refine Finset.mem_biUnion.mpr ⟨j₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ℓ, hℓL', hℓ_adj⟩,
        Set.mem_toFinset.mpr ⟨hℓ_adj.symm, hℓL₂⟩⟩
    have hL'_le_sum : (L'.ncard : ℝ) ≤
        ∑ j ∈ Widx, ((T.neighborSet (s j).1 ∩ L₂).ncard : ℝ) := by
      have hnat : L'.ncard ≤ ∑ j ∈ Widx, (T.neighborSet (s j).1 ∩ L₂).ncard := by
        rw [Set.ncard_eq_toFinset_card' L']
        refine (Finset.card_le_card hL'sub_bi).trans (Finset.card_biUnion_le.trans ?_)
        exact Finset.sum_le_sum fun j _ ↦ by rw [Set.ncard_eq_toFinset_card']
      exact_mod_cast hnat
    have hℓ₀L₂ : ℓ₀ ∈ L₂ := hL'sub hℓ₀
    let j₀ : Fin t₁ := s.symm ⟨leafParent T ℓ₀, leafParent_mem_part₁ hBip hℓ₀L₂.1 hℓ₀L₂.2⟩
    have hℓ₀_adj : T.Adj ℓ₀ (s j₀).1 := by
      have h_eq : (s j₀).1 = leafParent T ℓ₀ := congrArg Subtype.val (s.apply_symm_apply _)
      rw [h_eq]; exact adj_leafParent_of_isLeaf hℓ₀L₂.1
    let p₀ : (L₂ᶜ : Set W) := ⟨(s j₀).1, fun hL ↦
      Set.disjoint_left.mp hBip.disjoint (s j₀).2 hL.2⟩
    have hU_ge : t₂ - 2 * t₁ ≤ U.ncard := by
      have hsub : ((Gᶜ.neighborFinset (φ p₀) ∩ D : Finset (Fin n)) : Set (Fin n)) ⊆ U := by
        intro z hz; simp only [Finset.mem_coe, Finset.mem_inter, mem_neighborFinset] at hz
        exact ⟨p₀, ⟨ℓ₀, hℓ₀, hℓ₀_adj⟩, hz.1⟩
      exact (hC_deg (φ p₀) (hφ₁ p₀ (s j₀).2)).trans
        (Set.ncard_coe_finset _ ▸ Set.ncard_le_ncard hsub (Set.toFinite _))
    have hpre_le : P_U.ncard ≤ 2 * t₁ - 1 :=
      (ncard_preimage_le_ncard_set φ U).trans
        (ncard_compl_treeLeavesInPart₂_le hT.isTree hBip hcov hc₁ hc₂ ht₁ hT.pos_right)
    have h500r : 500 * (t₁ : ℝ) ≤ (t₂ : ℝ) := by exact_mod_cast h500
    have hU_real : (t₂ : ℝ) ≤ (U.ncard : ℝ) + 2 * (t₁ : ℝ) := by
      exact_mod_cast (show t₂ ≤ U.ncard + 2 * t₁ by omega)
    have hpre_real : (P_U.ncard : ℝ) ≤ 2 * (t₁ : ℝ) := by
      exact_mod_cast (show P_U.ncard ≤ 2 * t₁ by omega)
    have hlt_real : (U.ncard : ℝ) < (L'.ncard : ℝ) + (P_U.ncard : ℝ) := by exact_mod_cast hlt
    linarith

/-- **Proposition 3.1, Case 1 (`lines 450–465`)**: if `T` is a `(t₁, t₂)`-tree (`1 ≤ t₁`,
`500 * t₁ ≤ t₂`) with no center in `I₁`, `2 * t₂ + max(5 * t₁² / (2 * t₂), 20 * √t₁) ≤ n`,
and `(C, D)` is an approximate extremal partition for `G` with `C.card ≤ D.card`, then `T ⊑ Gᶜ`. -/
theorem exists_copy_compl_of_no_center_of_approxExtremalPartition {W : Type*} [Finite W]
    {T : SimpleGraph W} {t₁ t₂ n : ℕ} (hT : IsUnbalancedTree T t₁ t₂)
    (ht₁ : 1 ≤ t₁) (h500 : 500 * t₁ ≤ t₂)
    {I₁ I₂ : Set W} (hBip : T.IsBipartiteWith I₁ I₂) (hcov : I₁ ∪ I₂ = Set.univ)
    (hc₁ : I₁.ncard = t₁) (hc₂ : I₂.ncard = t₂)
    (hno_center : ∀ c : W, ¬ IsTreeCenter T I₂ t₂ c)
    (hn_lo : 2 * (t₂ : ℝ) +
      max (5 * (t₁ : ℝ) ^ 2 / (2 * (t₂ : ℝ))) (20 * Real.sqrt (t₁ : ℝ)) ≤ (n : ℝ))
    (G : SimpleGraph (Fin n)) {C D : Finset (Fin n)}
    (hpart : IsApproxExtremalPartition G t₁ C D) (hCD_le : C.card ≤ D.card) :
    T ⊑ Gᶜ := by
  classical
  have := Fintype.ofFinite W
  obtain ⟨hCdeg, hDdeg, hCcard⟩ := approx_part_degrees hpart hCD_le hT.pos_right hn_lo
  obtain ⟨s, hanti⟩ := exists_antitone_part₁_equiv T I₁ I₂ hc₁
  let L₂ := treeLeavesInPart₂ T I₂
  let S_full : Set W := (L₂ᶜ : Set W)
  have hS_full_card : S_full.ncard ≤ 2 * t₁ - 1 :=
    ncard_compl_treeLeavesInPart₂_le hT.isTree hBip hcov hc₁ hc₂ ht₁ hT.pos_right
  let w₀ : W := (s ⟨0, ht₁⟩).1
  have hw₀_I₁ : w₀ ∈ I₁ := (s ⟨0, ht₁⟩).2
  have hw₀_S : w₀ ∈ S_full := fun hL ↦ Set.disjoint_left.mp hBip.disjoint hw₀_I₁ hL.2
  have hS_full_tree : (T.induce S_full).IsTree :=
    IsTree.induce_compl_of_subset_leafSet hT.isTree (treeLeavesInPart₂_subset_leafSet T I₂)
      ⟨w₀, hw₀_S⟩
  have hS₀_tree : (T.induce ({w₀} : Set W)).IsTree := by
    have : Unique ({w₀} : Set W) := ⟨⟨⟨w₀, rfl⟩⟩, fun x ↦ Subtype.ext x.2⟩
    exact ⟨⟨fun x y ↦ Subsingleton.elim x y ▸ Reachable.refl x⟩, hT.isTree.isAcyclic.induce _⟩
  obtain ⟨S, hS0_eq, hSm_eq, _, _, hSk_sub, _, hSk_step⟩ :=
    subtree_growth_chain_props hT.isTree hS₀_tree hS_full_tree (Set.singleton_subset_iff.mpr hw₀_S)
  let PairInv (k : ℕ) (φ : (T.induce (S k)).Copy Gᶜ) : Prop :=
    (∀ x : S k, x.1 ∈ I₁ → φ x ∈ C) ∧ (∀ x : S k, x.1 ∈ I₂ → φ x ∈ D) ∧
    ∀ i : ℕ, ∀ hi : 2 * i + 1 < t₁,
      ∀ (h2i : (s ⟨2 * i, by omega⟩).1 ∈ S k) (h2i1 : (s ⟨2 * i + 1, hi⟩).1 ∈ S k),
        t₂ ≤ ((Gᶜ.neighborFinset (φ ⟨(s ⟨2 * i, by omega⟩).1, h2i⟩) ∪
          Gᶜ.neighborFinset (φ ⟨(s ⟨2 * i + 1, hi⟩).1, h2i1⟩)) ∩ D).card
  obtain ⟨v₀, hv₀C⟩ := Finset.card_pos.mp (by omega : 0 < C.card)
  have hchain : ∀ k (hk : k ≤ S_full.ncard - ({w₀} : Set W).ncard),
      ∃ φ : (T.induce (S k)).Copy Gᶜ, PairInv k φ := by
    intro k; induction k with
    | zero =>
      intro _
      let φ₀ : (T.induce (S 0)).Copy Gᶜ :=
        ⟨⟨fun _ ↦ v₀, fun {x y} hxy ↦ by
          have hx : x.1 = w₀ := Set.mem_singleton_iff.mp (hS0_eq ▸ x.2)
          have hy : y.1 = w₀ := Set.mem_singleton_iff.mp (hS0_eq ▸ y.2)
          have hxy' : T.Adj x.1 y.1 := hxy
          rw [hx, hy] at hxy'; exact False.elim (T.loopless.irrefl w₀ hxy')⟩,
          fun x y _ ↦ by
            have hx : x.1 = w₀ := Set.mem_singleton_iff.mp (hS0_eq ▸ x.2)
            have hy : y.1 = w₀ := Set.mem_singleton_iff.mp (hS0_eq ▸ y.2)
            exact Subtype.ext (hx.trans hy.symm)⟩
      refine ⟨φ₀, fun _ _ ↦ hv₀C, fun x hx₂ ↦ ?_, fun i hi h2i h2i1 ↦ ?_⟩
      · have hx : x.1 = w₀ := Set.mem_singleton_iff.mp (hS0_eq ▸ x.2)
        exact False.elim (Set.disjoint_left.mp hBip.disjoint hw₀_I₁ (hx ▸ hx₂))
      · have h1 : (s ⟨2 * i, by omega⟩).1 = w₀ := Set.mem_singleton_iff.mp (hS0_eq ▸ h2i)
        have h2 : (s ⟨2 * i + 1, hi⟩).1 = w₀ := Set.mem_singleton_iff.mp (hS0_eq ▸ h2i1)
        have heq := congrArg Fin.val (s.injective (Subtype.ext (h1.trans h2.symm)))
        dsimp at heq; omega
    | succ k ih =>
      intro hk; have hklt : k < S_full.ncard - ({w₀} : Set W).ncard := by omega
      obtain ⟨φ, hφ₁, hφ₂, hφpair⟩ := ih hklt.le
      obtain ⟨hSk_sub_next, w, hw_not, hSk1_eq, p, hpS, hpw, hp_uniq⟩ := hSk_step k hklt
      let used : Finset (Fin n) := Finset.univ.image (fun x : S k ↦ φ x)
      have hused_lt : used.card < 2 * t₁ := by
        have h1 : used.card ≤ (S k).ncard := by
          rw [Set.ncard_eq_toFinset_card' (S k)]; exact Finset.card_image_le.trans (by simp)
        have h2 : (S k).ncard + 1 ≤ S_full.ncard := by
          have hsdiff := Set.ncard_sdiff_add_ncard_of_subset (hSk_sub k hklt.le) (Set.toFinite _)
          have hpos : 1 ≤ (S_full \ S k).ncard := (Set.ncard_pos (Set.toFinite _)).mpr
            ⟨w, hSk_sub (k + 1) hk (hSk1_eq ▸ Set.mem_insert w (S k)), hw_not⟩
          omega
        omega
      have hused_C_lt : ∀ (hw₁ : w ∈ I₁), (used ∩ C).card < t₁ := fun hw₁ ↦ by
        have hsub_img : used ∩ C ⊆ (S k ∩ I₁).toFinset.image (fun y : W ↦
            if hy : y ∈ S k then φ ⟨y, hy⟩ else v₀) := by
          intro z hz; obtain ⟨hzU, hzC⟩ := Finset.mem_inter.mp hz
          obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hzU
          have hx₁ : x.1 ∈ I₁ := by
            rcases Set.eq_univ_iff_forall.mp hcov x.1 with h1 | h2
            · exact h1
            · exact False.elim (Finset.disjoint_left.mp hpart.1 hzC (hφ₂ x h2))
          refine Finset.mem_image.mpr ⟨x.1, Set.mem_toFinset.mpr ⟨x.2, hx₁⟩, ?_⟩
          simp [x.2]
        have hcard1 : (used ∩ C).card ≤ (S k ∩ I₁).ncard := by
          rw [Set.ncard_eq_toFinset_card']
          exact (Finset.card_le_card hsub_img).trans Finset.card_image_le
        have hcard2 : (S k ∩ I₁).ncard < I₁.ncard := by
          have hsdiff := Set.ncard_sdiff_add_ncard_of_subset
            (Set.inter_subset_right : S k ∩ I₁ ⊆ I₁) (Set.toFinite I₁)
          have hpos : 0 < (I₁ \ (S k ∩ I₁)).ncard := (Set.ncard_pos (Set.toFinite _)).mpr
            ⟨w, hw₁, fun h ↦ hw_not h.1⟩
          omega
        omega
      let StepEx : Prop := ∃ v : Fin n, v ∉ used ∧ Gᶜ.Adj (φ ⟨p, hpS⟩) v ∧
          (w ∈ I₁ → v ∈ C) ∧ (w ∈ I₂ → v ∈ D) ∧
          (∀ i : ℕ, ∀ hi : 2 * i + 1 < t₁,
            (w = (s ⟨2 * i, by omega⟩).1 →
              ∀ h2i1 : (s ⟨2 * i + 1, hi⟩).1 ∈ S k,
                t₂ ≤ ((Gᶜ.neighborFinset v ∪
                  Gᶜ.neighborFinset (φ ⟨(s ⟨2 * i + 1, hi⟩).1, h2i1⟩)) ∩ D).card) ∧
            (w = (s ⟨2 * i + 1, hi⟩).1 →
              ∀ h2i : (s ⟨2 * i, by omega⟩).1 ∈ S k,
                t₂ ≤ ((Gᶜ.neighborFinset (φ ⟨(s ⟨2 * i, by omega⟩).1, h2i⟩) ∪
                  Gᶜ.neighborFinset v) ∩ D).card))
      have hex_v : StepEx := by
        rcases Set.eq_univ_iff_forall.mp hcov w with hw₁ | hw₂
        · have hp₂ : p ∈ I₂ := hBip.mem_of_mem_adj hw₁ hpw.symm
          have hpuD : φ ⟨p, hpS⟩ ∈ D := hφ₂ ⟨p, hpS⟩ hp₂
          let idx : Fin t₁ := s.symm ⟨w, hw₁⟩
          have hw_eq : (s idx).1 = w := congrArg Subtype.val (s.apply_symm_apply ⟨w, hw₁⟩)
          have hidx_of : ∀ {j : Fin t₁}, w = (s j).1 → j = idx :=
            fun h ↦ s.injective (Subtype.ext (h.symm.trans hw_eq.symm))
          let partner : Option (Fin t₁) :=
            if hev : Even idx.1 then
              if h1 : 2 * (idx.1 / 2) + 1 < t₁ then some ⟨2 * (idx.1 / 2) + 1, h1⟩ else none
            else some ⟨2 * (idx.1 / 2), by omega⟩
          have hpartner_spec : ∀ j : Fin t₁, partner = some j →
              ∃ i : ℕ, ∃ hi : 2 * i + 1 < t₁,
                (idx = ⟨2 * i, by omega⟩ ∧ j = ⟨2 * i + 1, hi⟩) ∨
                (idx = ⟨2 * i + 1, hi⟩ ∧ j = ⟨2 * i, by omega⟩) := by
            intro j hj
            dsimp only [partner] at hj
            split_ifs at hj with hev h1
            · obtain ⟨k', hk'⟩ := hev
              refine ⟨idx.1 / 2, h1, Or.inl ⟨Fin.ext (by dsimp; omega), Option.some.inj hj.symm⟩⟩
            · obtain ⟨m, hm_lt, hm_eq⟩ : ∃ m < t₁, m = (s.symm ⟨w, hw₁⟩).1 :=
                ⟨_, (s.symm ⟨w, hw₁⟩).2, rfl⟩
              have hm_mod : m % 2 = 1 := Nat.not_even_iff.mp (by
                have hne : ¬ Even (s.symm ⟨w, hw₁⟩).1 := hev
                rwa [← hm_eq] at hne)
              refine ⟨m / 2, by omega, Or.inr ⟨Fin.ext (by dsimp [idx]; omega),
                (Option.some.inj hj.symm).trans (Fin.ext (by dsimp [idx]; omega))⟩⟩
          have hpartner_none : partner = none → ∀ i : ℕ, ∀ hi : 2 * i + 1 < t₁,
              idx ≠ ⟨2 * i, by omega⟩ ∧ idx ≠ ⟨2 * i + 1, hi⟩ := by
            intro hn i hi
            dsimp only [partner] at hn
            split_ifs at hn with hev h1
            refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
            · have hv := congrArg Fin.val h; dsimp at hv; omega
            · obtain ⟨k', hk'⟩ := hev
              have hv := congrArg Fin.val h; dsimp at hv; omega
          have hfallback : (∀ i : ℕ, ∀ hi : 2 * i + 1 < t₁,
              (w = (s ⟨2 * i, by omega⟩).1 → (s ⟨2 * i + 1, hi⟩).1 ∉ S k) ∧
              (w = (s ⟨2 * i + 1, hi⟩).1 → (s ⟨2 * i, by omega⟩).1 ∉ S k)) → StepEx :=
            fun hfail ↦ by
              obtain ⟨x, hxN, hx_not⟩ := Finset.not_subset.mp fun hsub :
                  Gᶜ.neighborFinset (φ ⟨p, hpS⟩) ∩ C ⊆ used ↦ by
                have := (hDdeg (φ ⟨p, hpS⟩) hpuD).1
                have := Finset.card_le_card (Finset.subset_inter hsub Finset.inter_subset_right)
                have := hused_C_lt hw₁; omega
              obtain ⟨hxG, hxC⟩ := Finset.mem_inter.mp hxN
              exact ⟨x, hx_not, (Gᶜ.mem_neighborFinset _ _).mp hxG, fun _ ↦ hxC,
                fun hw₂ ↦ False.elim (Set.disjoint_left.mp hBip.disjoint hw₁ hw₂),
                fun i' hi' ↦ ⟨fun hw_i' h2i1' ↦ False.elim ((hfail i' hi').1 hw_i' h2i1'),
                  fun hw_i' h2i' ↦ False.elim ((hfail i' hi').2 hw_i' h2i')⟩⟩
          cases hp_eq : partner with
          | none =>
            exact hfallback fun i' hi' ↦ ⟨fun hw_i' _ ↦
                absurd (hidx_of hw_i').symm (hpartner_none hp_eq i' hi').1,
              fun hw_i' _ ↦ absurd (hidx_of hw_i').symm (hpartner_none hp_eq i' hi').2⟩
          | some j =>
            by_cases hjS : (s j).1 ∈ S k
            · obtain ⟨x, hxAv, hx_pair⟩ := exists_pair_partner_in_C G hpart hCD_le ht₁ h500
                hn_lo (hφ₁ ⟨(s j).1, hjS⟩ (s j).2) hpuD (hused_C_lt hw₁)
              obtain ⟨hxN, hx_not⟩ := Finset.mem_sdiff.mp hxAv
              obtain ⟨hxG, hxC⟩ := Finset.mem_inter.mp hxN
              obtain ⟨i, hi, hor⟩ := hpartner_spec j hp_eq
              refine ⟨x, hx_not, (Gᶜ.mem_neighborFinset _ _).mp hxG, fun _ ↦ hxC,
                fun hw₂ ↦ False.elim (Set.disjoint_left.mp hBip.disjoint hw₁ hw₂),
                fun i' hi' ↦ ⟨fun hw_i' _ ↦ ?_, fun hw_i' _ ↦ ?_⟩⟩
              · have h1 := hidx_of hw_i'
                rcases hor with ⟨hidx1, hj1⟩ | ⟨hidx1, _⟩
                · have hi_eq : i' = i := by
                    have hv := congrArg Fin.val (h1.trans hidx1); dsimp at hv; omega
                  subst hi_eq
                  have hsub_eq : (⟨(s ⟨2 * i' + 1, hi'⟩).1, ‹_›⟩ : S k) = ⟨(s j).1, hjS⟩ :=
                    Subtype.ext (congrArg (fun x : Fin t₁ ↦ (s x).1) hj1.symm)
                  rw [hsub_eq, Finset.union_comm]; exact hx_pair
                · have hv := congrArg Fin.val (h1.trans hidx1); dsimp at hv; omega
              · have h1 := hidx_of hw_i'
                rcases hor with ⟨hidx1, _⟩ | ⟨hidx1, hj1⟩
                · have hv := congrArg Fin.val (h1.trans hidx1); dsimp at hv; omega
                · have hi_eq : i' = i := by
                    have hv := congrArg Fin.val (h1.trans hidx1); dsimp at hv; omega
                  subst hi_eq
                  have hsub_eq : (⟨(s ⟨2 * i', by omega⟩).1, ‹_›⟩ : S k) = ⟨(s j).1, hjS⟩ :=
                    Subtype.ext (congrArg (fun x : Fin t₁ ↦ (s x).1) hj1.symm)
                  rw [hsub_eq]; exact hx_pair
            · obtain ⟨i, hi, hor⟩ := hpartner_spec j hp_eq
              exact hfallback fun i' hi' ↦ ⟨fun hw_i' h2i1' ↦ by
                  have h1 := hidx_of hw_i'
                  rcases hor with ⟨hidx1, hj1⟩ | ⟨hidx1, _⟩
                  · have hi_eq : i' = i := by
                      have hv := congrArg Fin.val (h1.trans hidx1); dsimp at hv; omega
                    subst hi_eq; exact hjS (hj1 ▸ h2i1')
                  · have hv := congrArg Fin.val (h1.trans hidx1); dsimp at hv; omega,
                fun hw_i' h2i' ↦ by
                  have h1 := hidx_of hw_i'
                  rcases hor with ⟨hidx1, _⟩ | ⟨hidx1, hj1⟩
                  · have hv := congrArg Fin.val (h1.trans hidx1); dsimp at hv; omega
                  · have hi_eq : i' = i := by
                      have hv := congrArg Fin.val (h1.trans hidx1); dsimp at hv; omega
                    subst hi_eq; exact hjS (hj1 ▸ h2i')⟩
        · have hp₁ : p ∈ I₁ := hBip.symm.mem_of_mem_adj hw₂ hpw.symm
          have hpuC : φ ⟨p, hpS⟩ ∈ C := hφ₁ ⟨p, hpS⟩ hp₁
          obtain ⟨y, hyN, hy_not⟩ := Finset.not_subset.mp fun hsub :
              Gᶜ.neighborFinset (φ ⟨p, hpS⟩) ∩ D ⊆ used ↦ by
            have := (hCdeg (φ ⟨p, hpS⟩) hpuC).1; have := Finset.card_le_card hsub; omega
          obtain ⟨hyG, hyD⟩ := Finset.mem_inter.mp hyN
          refine ⟨y, hy_not, (Gᶜ.mem_neighborFinset _ _).mp hyG,
            fun hw₁ ↦ False.elim (Set.disjoint_left.mp hBip.disjoint hw₁ hw₂), fun _ ↦ hyD,
            fun i' hi' ↦ ⟨fun hw_i' _ ↦ False.elim (Set.disjoint_left.mp hBip.disjoint
              (hw_i' ▸ (s ⟨2 * i', by omega⟩).2) hw₂),
            fun hw_i' _ ↦ False.elim (Set.disjoint_left.mp hBip.disjoint
              (hw_i' ▸ (s ⟨2 * i' + 1, hi'⟩).2) hw₂)⟩⟩
      obtain ⟨v, hv_used, hv_adj, hvC, hvD, hv_pair⟩ := hex_v
      have hv_rng : v ∉ Set.range φ := fun ⟨x, hx⟩ ↦
        hv_used (Finset.mem_image.mpr ⟨x, Finset.mem_univ _, hx⟩)
      obtain ⟨ψ, hψ_ext, hψ_w⟩ := Copy.exists_extend_insert hw_not hpS hp_uniq φ hv_rng hv_adj
      let ψ' : (T.induce (S (k + 1))).Copy Gᶜ := copyCastMain hSk1_eq.symm ψ
      have hψ'_old : ∀ (x : W) (hxS : x ∈ S k), ψ' ⟨x, hSk_sub_next hxS⟩ = φ ⟨x, hxS⟩ := by
        intro x hxS; dsimp [ψ']; rw [copyCastMain_apply]; exact hψ_ext ⟨x, hxS⟩
      have hψ'_new : ∀ (hw1 : w ∈ S (k + 1)), ψ' ⟨w, hw1⟩ = v := by
        intro hw1; dsimp [ψ']; rw [copyCastMain_apply]; exact hψ_w
      refine ⟨ψ', fun x hx₁ ↦ ?_, fun x hx₂ ↦ ?_, fun i hi h2i h2i1 ↦ ?_⟩
      · by_cases hxw : x.1 = w
        · rw [show x = ⟨w, hxw ▸ x.2⟩ from Subtype.ext hxw, hψ'_new]; exact hvC (hxw ▸ hx₁)
        · have hxS : x.1 ∈ S k := (Set.mem_insert_iff.mp (hSk1_eq ▸ x.2)).resolve_left hxw
          rw [show x = ⟨x.1, hSk_sub_next hxS⟩ from rfl, hψ'_old]; exact hφ₁ ⟨x.1, hxS⟩ hx₁
      · by_cases hxw : x.1 = w
        · rw [show x = ⟨w, hxw ▸ x.2⟩ from Subtype.ext hxw, hψ'_new]; exact hvD (hxw ▸ hx₂)
        · have hxS : x.1 ∈ S k := (Set.mem_insert_iff.mp (hSk1_eq ▸ x.2)).resolve_left hxw
          rw [show x = ⟨x.1, hSk_sub_next hxS⟩ from rfl, hψ'_old]; exact hφ₂ ⟨x.1, hxS⟩ hx₂
      · by_cases h1w : (s ⟨2 * i, by omega⟩).1 = w
        · have h2i1_S : (s ⟨2 * i + 1, hi⟩).1 ∈ S k := by
            refine (Set.mem_insert_iff.mp (hSk1_eq ▸ h2i1)).resolve_left fun h2w ↦ ?_
            have hval := congrArg Fin.val (s.injective (Subtype.ext (h1w.trans h2w.symm)))
            dsimp at hval; omega
          rw [show (⟨(s ⟨2 * i, by omega⟩).1, h2i⟩ : S (k + 1)) = ⟨w, h1w ▸ h2i⟩ from
                Subtype.ext h1w,
            hψ'_new, show (⟨(s ⟨2 * i + 1, hi⟩).1, h2i1⟩ : S (k + 1)) =
              ⟨(s ⟨2 * i + 1, hi⟩).1, hSk_sub_next h2i1_S⟩ from rfl, hψ'_old]
          exact (hv_pair i hi).1 h1w.symm h2i1_S
        · have h2i_S : (s ⟨2 * i, by omega⟩).1 ∈ S k :=
            (Set.mem_insert_iff.mp (hSk1_eq ▸ h2i)).resolve_left h1w
          by_cases h2w : (s ⟨2 * i + 1, hi⟩).1 = w
          · rw [show (⟨(s ⟨2 * i, by omega⟩).1, h2i⟩ : S (k + 1)) =
                ⟨(s ⟨2 * i, by omega⟩).1, hSk_sub_next h2i_S⟩ from rfl, hψ'_old,
              show (⟨(s ⟨2 * i + 1, hi⟩).1, h2i1⟩ : S (k + 1)) = ⟨w, h2w ▸ h2i1⟩ from
                Subtype.ext h2w,
              hψ'_new]
            exact (hv_pair i hi).2 h2w.symm h2i_S
          · have h2i1_S : (s ⟨2 * i + 1, hi⟩).1 ∈ S k :=
              (Set.mem_insert_iff.mp (hSk1_eq ▸ h2i1)).resolve_left h2w
            rw [show (⟨(s ⟨2 * i, by omega⟩).1, h2i⟩ : S (k + 1)) =
                ⟨(s ⟨2 * i, by omega⟩).1, hSk_sub_next h2i_S⟩ from rfl, hψ'_old,
              show (⟨(s ⟨2 * i + 1, hi⟩).1, h2i1⟩ : S (k + 1)) =
                ⟨(s ⟨2 * i + 1, hi⟩).1, hSk_sub_next h2i1_S⟩ from rfl, hψ'_old]
            exact hφpair i hi h2i_S h2i1_S
  obtain ⟨φ_end, hφ₁, _, hφpair⟩ := hchain (S_full.ncard - ({w₀} : Set W).ncard) le_rfl
  let φ : (T.induce S_full).Copy Gᶜ := copyCastMain hSm_eq φ_end
  have hall := (exists_extend_tree_copy_of_hall hBip (Set.Subset.refl L₂) φ).mpr
  refine ⟨(hall ?_).choose⟩
  exact no_center_hall_obstruction hT ht₁ h500 hBip hcov hc₁ hc₂ hno_center hpart.1 hpart.2.1
    (fun x hx ↦ (hCdeg x hx).1) s hanti φ
    (fun x hx₁ ↦ by dsimp [φ]; rw [copyCastMain_apply]; exact hφ₁ _ hx₁)
    (fun i hi ↦ by dsimp [φ]; rw [copyCastMain_apply, copyCastMain_apply]; exact hφpair i hi _ _)

end CaseNoCenter

end Papers.arxiv_2606_11410
