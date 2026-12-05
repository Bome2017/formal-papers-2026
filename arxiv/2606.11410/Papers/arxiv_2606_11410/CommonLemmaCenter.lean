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

public import Papers.arxiv_2606_11410.CommonLemmaCenterDense

/-!
# Approximate Extremal Partition for Centered Unbalanced Trees (`Lemma \ref{commonlem}`, Case 1)

Formalization of **Case 1** (`lines 323–370`) of Lemma `\label{commonlem}` in Shagnik Das,
Bruce Reed, and Jozef Skokan, *On Balance, To What Degree is Burr's Conjecture True?*
(`arXiv:2606.11410`).

## Main declarations

- `exists_isApproxExtremalPartition_of_center`: Case 1 of Lemma `\label{commonlem}`.

## Source correspondence

- `RamseyUnbalancedTrees.tex`:
  - Lemma `\label{commonlem}`, Case 1 (`lines 323–370`):
    `exists_isApproxExtremalPartition_of_center`.

## Formalization Notes

None.
-/

@[expose] public section

open scoped Finset

namespace Papers.arxiv_2606_11410

open SimpleGraph

/-! ### 4. Regular Case and Main Case 1 Assembly -/

section Main

private lemma card_le_of_subset_union₄_center {α : Type*} [DecidableEq α] {S A B C D : Finset α}
    (h : S ⊆ A ∪ B ∪ C ∪ D) : S.card ≤ A.card + B.card + C.card + D.card := by
  have h1 := (Finset.card_le_card h).trans (Finset.card_union_le (A ∪ B ∪ C) D)
  have h2 := Finset.card_union_le (A ∪ B) C
  have h3 := Finset.card_union_le A B
  omega

private lemma sum_neighborFinset_inter_comm_center {n : ℕ} (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] (A B : Finset (Fin n)) :
    ∑ a ∈ A, (G.neighborFinset a ∩ B).card = ∑ b ∈ B, (G.neighborFinset b ∩ A).card := by
  have hL : ∑ a ∈ A, (G.neighborFinset a ∩ B).card =
      ∑ a ∈ A, ∑ b ∈ B, if G.Adj a b then (1 : ℕ) else 0 :=
    Finset.sum_congr rfl fun a _ ↦ by
      rw [Finset.inter_comm, ← Finset.filter_mem_eq_inter, Finset.card_filter]
      exact Finset.sum_congr rfl fun b _ ↦ by simp [mem_neighborFinset]
  have hR : ∑ b ∈ B, (G.neighborFinset b ∩ A).card =
      ∑ b ∈ B, ∑ a ∈ A, if G.Adj a b then (1 : ℕ) else 0 :=
    Finset.sum_congr rfl fun b _ ↦ by
      rw [Finset.inter_comm, ← Finset.filter_mem_eq_inter, Finset.card_filter]
      exact Finset.sum_congr rfl fun a _ ↦ by simp [mem_neighborFinset, G.adj_comm]
  rw [hL, hR, Finset.sum_comm]

private lemma sum_le_card_mul_of_forall {α : Type*} (S : Finset α) (f : α → ℕ) (c : ℕ)
    (h : ∀ x ∈ S, f x ≤ c) : ∑ x ∈ S, f x ≤ S.card * c := by
  calc ∑ x ∈ S, f x ≤ ∑ _x ∈ S, c := Finset.sum_le_sum h
    _ = S.card * c := by simp

private lemma card_mul_le_sum_of_forall {α : Type*} (S : Finset α) (f : α → ℕ) (c : ℕ)
    (h : ∀ x ∈ S, c ≤ f x) : S.card * c ≤ ∑ x ∈ S, f x := by
  calc S.card * c = ∑ _x ∈ S, c := by simp
    _ ≤ ∑ x ∈ S, f x := Finset.sum_le_sum h

private lemma sparse_cross_reg_side {n t₁ t₂ : ℕ} (ht₁ : 1 ≤ t₁) (h500 : 500 * t₁ ≤ t₂)
    (hn_eq : n = 2 * t₂ - 1) (H : SimpleGraph (Fin n)) [DecidableRel H.Adj]
    {X Y C' D' : Finset (Fin n)} {v₀ : Fin n} (hdisjXY : Disjoint X Y)
    (hcovXY : ∀ z : Fin n, z ≠ v₀ → z ∈ X ∪ Y) (hC'sub : C' ⊆ X) (hD'sub : D' ⊆ Y)
    (hX_eq : X.card = t₂ - 1) (hY_eq : Y.card = t₂ - 1)
    (hreg_H : ∀ x ∈ C', H.degree x = t₂ - 1)
    {K : ℝ} (hK_le : K ≤ (99 / 1000 : ℝ) * (t₂ : ℝ))
    (hdel : ((X.card - C'.card : ℕ) : ℝ) + ((Y.card - D'.card : ℕ) : ℝ) < K)
    (hcross : ∀ x ∈ C', ((H.neighborFinset x ∩ D').card : ℝ) < K) :
    ((n : ℝ) / 2 - (1 / 10 : ℝ) * (t₂ : ℝ) - 6 * (t₁ : ℝ) + 2 ≤ (C'.card : ℝ)) ∧
    (∀ x ∈ C', (3 / 4 : ℝ) * (t₂ : ℝ) + 2 * (t₁ : ℝ) ≤
      ((H.neighborFinset x ∩ C').card : ℝ)) ∧
    (∀ x ∈ C', (3 / 4 : ℝ) * (t₂ : ℝ) + 2 * (t₁ : ℝ) ≤
      ((Hᶜ.neighborFinset x ∩ D').card : ℝ)) := by
  classical
  have ht₁r : (1 : ℝ) ≤ (t₁ : ℝ) := by exact_mod_cast ht₁
  have h500r : 500 * (t₁ : ℝ) ≤ (t₂ : ℝ) := by exact_mod_cast h500
  have hn_r : (n : ℝ) = 2 * (t₂ : ℝ) - 1 := by
    have h1 : n + 1 = 2 * t₂ := by omega
    have h2 : (n : ℝ) + 1 = 2 * (t₂ : ℝ) := by exact_mod_cast h1
    linarith
  have hC'le : C'.card ≤ X.card := Finset.card_le_card hC'sub
  have hD'le : D'.card ≤ Y.card := Finset.card_le_card hD'sub
  have hX_r : (X.card : ℝ) = (t₂ : ℝ) - 1 := by
    have h1 : X.card + 1 = t₂ := by omega
    have h2 : (X.card : ℝ) + 1 = (t₂ : ℝ) := by exact_mod_cast h1
    linarith
  have hY_r : (Y.card : ℝ) = (t₂ : ℝ) - 1 := by
    have h1 : Y.card + 1 = t₂ := by omega
    have h2 : (Y.card : ℝ) + 1 = (t₂ : ℝ) := by exact_mod_cast h1
    linarith
  have hdelX_r : (X.card : ℝ) - (C'.card : ℝ) ≤ K := by
    have h1 : (X.card : ℝ) - (C'.card : ℝ) = ((X.card - C'.card : ℕ) : ℝ) :=
      (Nat.cast_sub hC'le).symm
    have h2 : (0 : ℝ) ≤ ((Y.card - D'.card : ℕ) : ℝ) := Nat.cast_nonneg _
    linarith
  have hdelY_r : (Y.card : ℝ) - (D'.card : ℝ) ≤ K := by
    have h1 : (Y.card : ℝ) - (D'.card : ℝ) = ((Y.card - D'.card : ℕ) : ℝ) :=
      (Nat.cast_sub hD'le).symm
    have h2 : (0 : ℝ) ≤ ((X.card - C'.card : ℕ) : ℝ) := Nat.cast_nonneg _
    linarith
  refine ⟨by linarith, fun x hx ↦ ?_, fun x hx ↦ ?_⟩
  · have hsub : H.neighborFinset x ⊆
        (H.neighborFinset x ∩ C') ∪ (X \ C') ∪ (H.neighborFinset x ∩ D') ∪ (Y \ D') ∪ {v₀} := by
      intro z hz
      by_cases hzv : z = v₀
      · subst hzv; exact Finset.mem_union_right _ (Finset.mem_singleton_self _)
      · rcases Finset.mem_union.mp (hcovXY z hzv) with hzX | hzY
        · by_cases hzC : z ∈ C'
          · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
              (Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨hz, hzC⟩))))
          · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
              (Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hzX, hzC⟩))))
        · by_cases hzD : z ∈ D'
          · exact Finset.mem_union_left _ (Finset.mem_union_left _
              (Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨hz, hzD⟩)))
          · exact Finset.mem_union_left _ (Finset.mem_union_right _
              (Finset.mem_sdiff.mpr ⟨hzY, hzD⟩))
    have hc2 : H.degree x ≤ (H.neighborFinset x ∩ C').card + (X \ C').card +
        (H.neighborFinset x ∩ D').card + (Y \ D').card + ({v₀} : Finset (Fin n)).card :=
      ((H.card_neighborFinset_eq_degree x).symm.le.trans (Finset.card_le_card hsub)).trans
        ((Finset.card_union_le _ {v₀}).trans
          (Nat.add_le_add_right (card_le_of_subset_union₄_center Finset.Subset.rfl) _))
    rw [hreg_H x hx, Finset.card_sdiff_of_subset hC'sub, Finset.card_sdiff_of_subset hD'sub,
      Finset.card_singleton] at hc2
    have hnat : t₂ ≤ (H.neighborFinset x ∩ C').card + (X.card - C'.card) +
        (H.neighborFinset x ∩ D').card + (Y.card - D'.card) + 1 + 1 := by omega
    have hreal : (t₂ : ℝ) ≤ ((H.neighborFinset x ∩ C').card : ℝ) +
        ((X.card - C'.card : ℕ) : ℝ) + ((H.neighborFinset x ∩ D').card : ℝ) +
        ((Y.card - D'.card : ℕ) : ℝ) + 1 + 1 := by exact_mod_cast hnat
    have hcr := hcross x hx
    linarith
  · have hx_not_D' : x ∉ D' := fun hxD ↦
      Finset.disjoint_left.mp hdisjXY (hC'sub hx) (hD'sub hxD)
    have hpart := card_neighborFinset_inter_add_compl H x D'
    rw [Finset.erase_eq_of_notMem hx_not_D'] at hpart
    have hpart_r : ((H.neighborFinset x ∩ D').card : ℝ) +
        ((Hᶜ.neighborFinset x ∩ D').card : ℝ) = (D'.card : ℝ) := by exact_mod_cast hpart
    have hcr := hcross x hx
    linarith

private lemma exists_isApproxExtremalPartition_of_sparse_cross_reg {W : Type*} [Fintype W]
    {T : SimpleGraph W} {t₁ t₂ n : ℕ} (hT : IsUnbalancedTree T t₁ t₂) (ht₁ : 1 ≤ t₁)
    (h500 : 500 * t₁ ≤ t₂) {I₁ I₂ : Set W} (hBip : T.IsBipartiteWith I₁ I₂)
    (hcov : I₁ ∪ I₂ = Set.univ) (hc₁ : I₁.ncard = t₁) (hc₂ : I₂.ncard = t₂)
    {c : W} (hc_center : IsTreeCenter T I₂ t₂ c)
    (hn_eq : n = 2 * t₂ - 1)
    (hn_deg : ∀ [DecidableRel T.Adj], n = 2 * t₂ - 1 → T.maxDegree < t₂)
    (H : SimpleGraph (Fin n)) [DecidableRel H.Adj]
    (hnoH : ¬ (T ⊑ H)) (hnoHc : ¬ (T ⊑ Hᶜ))
    (hreg : ∀ v : Fin n, H.degree v = t₂ - 1 ∧ Hᶜ.degree v = t₂ - 1)
    (v₀ : Fin n)
    (hsparse : ∑ x ∈ H.neighborFinset v₀,
      ((H.neighborFinset x ∩ Hᶜ.neighborFinset v₀).card : ℝ) <
      (49 / 10 : ℝ) * (t₁ : ℝ) * (t₂ : ℝ)) :
    (∃ C D : Finset (Fin n), IsApproxExtremalPartition H t₁ C D ∧ C.card ≤ D.card ∧
      (∀ [DecidableRel Hᶜ.Adj], Hᶜ.maxDegree < t₂)) := by
  classical
  let X₀ := H.neighborFinset v₀
  let Y₀ := Hᶜ.neighborFinset v₀
  have hdisjXY : Disjoint X₀ Y₀ := disjoint_neighborFinset_compl H v₀
  have hcovXY : ∀ z : Fin n, z ≠ v₀ → z ∈ X₀ ∪ Y₀ := fun z hzv ↦ by
    simp only [X₀, Y₀, Finset.mem_union, mem_neighborFinset, compl_adj]
    by_cases hadj : H.Adj v₀ z
    · exact Or.inl hadj
    · exact Or.inr ⟨hzv.symm, hadj⟩
  have hX₀_eq : X₀.card = t₂ - 1 := (H.card_neighborFinset_eq_degree v₀).trans (hreg v₀).1
  have hY₀_eq : Y₀.card = t₂ - 1 := (Hᶜ.card_neighborFinset_eq_degree v₀).trans (hreg v₀).2
  have ht₁r : (1 : ℝ) ≤ (t₁ : ℝ) := by exact_mod_cast ht₁
  have h500r : 500 * (t₁ : ℝ) ≤ (t₂ : ℝ) := by exact_mod_cast h500
  have ht₁_pos : (0 : ℝ) < (t₁ : ℝ) := by linarith
  have ht₂_pos : (0 : ℝ) < (t₂ : ℝ) := by linarith
  have hpos : 0 < (49 / 10 : ℝ) * (t₁ : ℝ) * (t₂ : ℝ) := by positivity
  let K : ℝ := Real.sqrt ((49 / 10 : ℝ) * (t₁ : ℝ) * (t₂ : ℝ))
  have hK_sq : K ^ 2 = (49 / 10 : ℝ) * (t₁ : ℝ) * (t₂ : ℝ) := Real.sq_sqrt hpos.le
  have hK_pos : 0 < K := Real.sqrt_pos.mpr hpos
  have hK_le : K ≤ (99 / 1000 : ℝ) * (t₂ : ℝ) := by
    nlinarith only [hK_sq, sq_nonneg (K - (99 / 1000 : ℝ) * (t₂ : ℝ)), h500r, ht₁r]
  obtain ⟨C', hC'sub, D', hD'sub, hdel, hC'D'_lt, hD'C'_lt⟩ :=
    exists_bipartite_maxDeg_lt_after_delete H hK_pos (by linarith)
  have h1 := sparse_cross_reg_side ht₁ h500 hn_eq H hdisjXY hcovXY hC'sub hD'sub
    hX₀_eq hY₀_eq (fun x _ ↦ (hreg x).1) hK_le hdel hC'D'_lt
  have h2 := sparse_cross_reg_side ht₁ h500 hn_eq H hdisjXY.symm
    (fun z hzv ↦ Finset.union_comm X₀ Y₀ ▸ hcovXY z hzv) hD'sub hC'sub
    hY₀_eq hX₀_eq (fun y _ ↦ (hreg y).1) hK_le
    (add_comm ((X₀.card - C'.card : ℕ) : ℝ) _ ▸ hdel) hD'C'_lt
  have hn_hi : (n : ℝ) ≤ (201 / 100 : ℝ) * (t₂ : ℝ) := by
    have : (n : ℝ) ≤ 2 * (t₂ : ℝ) := by exact_mod_cast (by omega : n ≤ 2 * t₂)
    linarith
  exact exists_isApproxExtremalPartition_of_dense_halves hT ht₁ h500 hBip hcov hc₁ hc₂ hc_center
    (by omega) hn_hi hn_deg H hnoH hnoHc (hdisjXY.mono hC'sub hD'sub) h1.2.2 h2.2.2 h1.2.1 h2.2.1
    h1.1 h2.1

private lemma exists_isApproxExtremalPartition_of_center_of_regular {W : Type*} [Fintype W]
    {T : SimpleGraph W} {t₁ t₂ n : ℕ} (hT : IsUnbalancedTree T t₁ t₂) (ht₁ : 1 ≤ t₁)
    (h500 : 500 * t₁ ≤ t₂) {I₁ I₂ : Set W} (hBip : T.IsBipartiteWith I₁ I₂)
    (hcov : I₁ ∪ I₂ = Set.univ) (hc₁ : I₁.ncard = t₁) (hc₂ : I₂.ncard = t₂)
    {c : W} (hc_center : IsTreeCenter T I₂ t₂ c)
    (hn_eq : n = 2 * t₂ - 1)
    (hn_deg : ∀ [DecidableRel T.Adj], n = 2 * t₂ - 1 → T.maxDegree < t₂)
    (H : SimpleGraph (Fin n)) [DecidableRel H.Adj]
    (hnoH : ¬ (T ⊑ H)) (hnoHc : ¬ (T ⊑ Hᶜ))
    (hreg : ∀ v : Fin n, H.degree v = t₂ - 1 ∧ Hᶜ.degree v = t₂ - 1)
    (v₀ : Fin n) :
    (∃ C D : Finset (Fin n), IsApproxExtremalPartition H t₁ C D ∧ C.card ≤ D.card ∧
      (∀ [DecidableRel Hᶜ.Adj], Hᶜ.maxDegree < t₂)) ∨
    (∃ C D : Finset (Fin n), IsApproxExtremalPartition Hᶜ t₁ C D ∧ C.card ≤ D.card ∧
      (∀ [DecidableRel H.Adj], H.maxDegree < t₂)) := by
  classical
  have ht₁_ge2 : 2 ≤ t₁ := by
    by_contra hlt1
    have ht₁_eq1 : t₁ = 1 := by omega
    have hc_I₁ : c ∈ I₁ := hc_center.mem_part₁ hBip hcov
    have hI₁_eq : I₁ = {c} :=
      (Set.eq_of_subset_of_ncard_le (Set.singleton_subset_iff.mpr hc_I₁)
        (by rw [Set.ncard_singleton, hc₁, ht₁_eq1]) (Set.toFinite I₁)).symm
    have hI₂_sub : I₂ ⊆ T.neighborSet c := fun y hy₂ ↦ by
      have hyc : y ≠ c := fun h ↦ Set.disjoint_left.mp hBip.disjoint (h ▸ hc_I₁) hy₂
      obtain ⟨p⟩ := hT.isTree.connected y c
      cases p with
      | nil => exact False.elim (hyc rfl)
      | @cons _ u _ hyu _ =>
        have hu₁ : u ∈ I₁ := hBip.symm.mem_of_mem_adj hy₂ hyu
        rw [hI₁_eq, Set.mem_singleton_iff] at hu₁
        exact hu₁ ▸ hyu.symm
    have hnc_le : t₂ ≤ (T.neighborSet c).ncard :=
      hc₂ ▸ Set.ncard_le_ncard hI₂_sub (Set.toFinite _)
    have hmaxT : T.maxDegree < t₂ := hn_deg hn_eq
    rw [T.ncard_neighborSet] at hnc_le
    have := T.degree_le_maxDegree c
    omega
  have hn_lo : 2 * t₂ - 1 ≤ n := by omega
  have h500r : 500 * (t₁ : ℝ) ≤ (t₂ : ℝ) := by exact_mod_cast h500
  have ht₁r : (1 : ℝ) ≤ (t₁ : ℝ) := by exact_mod_cast ht₁
  have hn_hi : (n : ℝ) ≤ (201 / 100 : ℝ) * (t₂ : ℝ) := by
    have : (n : ℝ) ≤ 2 * (t₂ : ℝ) := by exact_mod_cast (by omega : n ≤ 2 * t₂)
    linarith
  let X₀ := H.neighborFinset v₀
  let Y₀ := Hᶜ.neighborFinset v₀
  let Z₀ : Finset (Fin n) := ∅
  have hZ0_deg : ∀ v : ((Z₀ᶜ : Finset (Fin n)) : Set (Fin n)),
      (n : ℝ) / 2 - 6 * (t₁ : ℝ) + 2 ≤
        ((H.induce ((Z₀ᶜ : Finset (Fin n)) : Set (Fin n))).degree v : ℝ) := fun v ↦ by
    rw [induce_compl_degree_eq_card_sdiff]
    have hcard : (H.neighborFinset v.1 \ Z₀).card = t₂ - 1 := by
      simp [Z₀, H.card_neighborFinset_eq_degree, (hreg v.1).1]
    have hnat : (H.neighborFinset v.1 \ Z₀).card + 1 = t₂ := by omega
    have hr : ((H.neighborFinset v.1 \ Z₀).card : ℝ) + 1 = (t₂ : ℝ) := by exact_mod_cast hnat
    have hn_r : (n : ℝ) + 1 = 2 * (t₂ : ℝ) := by exact_mod_cast (by omega : n + 1 = 2 * t₂)
    linarith only [hr, hn_r, ht₁r]
  rcases lt_or_ge (∑ x ∈ X₀, ((H.neighborFinset x ∩ Y₀).card : ℝ))
    ((49 / 10 : ℝ) * (t₁ : ℝ) * (t₂ : ℝ)) with hsparse | hdense
  · exact Or.inl (exists_isApproxExtremalPartition_of_sparse_cross_reg hT ht₁ h500 hBip hcov
      hc₁ hc₂ hc_center hn_eq hn_deg H hnoH hnoHc hreg v₀ hsparse)
  · have hdisjXY : Disjoint X₀ Y₀ := disjoint_neighborFinset_compl H v₀
    have hcovXY : X₀ ∪ Y₀ = Finset.univ.erase v₀ := by
      ext z; simp only [X₀, Y₀, Finset.mem_union, mem_neighborFinset, compl_adj,
        Finset.mem_erase, Finset.mem_univ, and_true]
      by_cases hzv : z = v₀
      · subst hzv; simp
      · simp [hzv]; tauto
    have hX₀_eq : X₀.card = t₂ - 1 := (H.card_neighborFinset_eq_degree v₀).trans (hreg v₀).1
    have hY₀_eq : Y₀.card = t₂ - 1 := (Hᶜ.card_neighborFinset_eq_degree v₀).trans (hreg v₀).2
    have hsum_gt : (t₁ - 1) * (X₀.card + Y₀.card) <
        ∑ x ∈ X₀, (H.neighborFinset x ∩ Y₀).card :=
      sum_gt_of_sum_real_ge ht₁ h500 (by omega : X₀.card + Y₀.card ≤ n) hn_hi
        (by nlinarith only [hdense, ht₁r, h500r])
    obtain ⟨A, hAsub, B, hBsub, hAne, hBne, hAdeg, hBdeg, hloss, hmaxA, hmaxB⟩ :=
      exists_maximal_bipartite_core H ht₁ hsum_gt
    have hAle : A.card ≤ t₂ - 1 := (Finset.card_le_card hAsub).trans hX₀_eq.le
    have hBle : B.card ≤ t₂ - 1 := (Finset.card_le_card hBsub).trans hY₀_eq.le
    have hAsub₀ : A ⊆ H.neighborFinset v₀ \ Z₀ := by simpa [Z₀] using hAsub
    have hBsub₀ : B ⊆ Hᶜ.neighborFinset v₀ \ Z₀ := by simpa [Z₀] using hBsub
    have hB_in_Y₀_or : ∀ b ∈ B,
        (H.neighborFinset b ∩ Y₀).card ≤ 2 * t₁ ∨ (H.neighborFinset b ∩ B).card = 0 := by
      intro b hbB
      by_cases hb_adjB : ∃ b₀ ∈ B, H.Adj b b₀
      · left
        have h_lt : (H.neighborFinset v₀ ∪ H.neighborFinset b).card < t₂ + 2 * t₁ := by
          by_contra hge; push Not at hge
          obtain ⟨a₀, ha₀⟩ := Finset.card_pos.mp (ht₁.trans (hBdeg b hbB))
          obtain ⟨hba₀, ha₀A⟩ := Finset.mem_inter.mp ha₀
          exact hnoH (exists_copy_of_center_and_pair_union_large hT ht₁ h500 hBip hcov hc₁ hc₂
            hc_center hn_deg H hZ0_deg (hreg v₀).1 hn_eq hAsub₀ hBsub₀ hBne
            (Finset.mem_sdiff.mpr ⟨hBsub hbB, by simp [Z₀]⟩)
            ⟨⟨a₀, ha₀A, (H.mem_neighborFinset b a₀).mp hba₀⟩, hb_adjB⟩ hge hAdeg hBdeg)
        have hu := Finset.card_union_add_card_inter (H.neighborFinset v₀) (H.neighborFinset b)
        rw [H.card_neighborFinset_eq_degree, H.card_neighborFinset_eq_degree,
          (hreg v₀).1, (hreg b).1] at hu
        have hdisj : Disjoint (H.neighborFinset v₀ ∩ H.neighborFinset b)
            (H.neighborFinset b ∩ Y₀) :=
          hdisjXY.mono Finset.inter_subset_left Finset.inter_subset_right
        have hsub : (H.neighborFinset v₀ ∩ H.neighborFinset b) ∪ (H.neighborFinset b ∩ Y₀) ⊆
            H.neighborFinset b :=
          Finset.union_subset Finset.inter_subset_right Finset.inter_subset_left
        have hle := (Finset.card_union_of_disjoint hdisj).symm.trans_le
          ((Finset.card_le_card hsub).trans
            ((H.card_neighborFinset_eq_degree b).trans (hreg b).1).le)
        omega
      · right; push Not at hb_adjB
        have hemp : H.neighborFinset b ∩ B = ∅ :=
          Finset.eq_empty_iff_forall_notMem.mpr fun z hz ↦ by
            obtain ⟨hz1, hz2⟩ := Finset.mem_inter.mp hz
            exact hb_adjB z hz2 ((H.mem_neighborFinset b z).mp hz1)
        rw [hemp, Finset.card_empty]
    have hB_in_B : ∀ b ∈ B, (H.neighborFinset b ∩ B).card ≤ 2 * t₁ := fun b hbB ↦ by
      rcases hB_in_Y₀_or b hbB with hle | h0
      · exact (Finset.card_le_card (Finset.inter_subset_inter_left hBsub)).trans hle
      · omega
    by_cases hB_big : t₂ - 3 * t₁ + 1 ≤ B.card
    · have hB_in_X₀ : ∀ b ∈ B, t₂ - 3 * t₁ + 1 ≤ (H.neighborFinset b ∩ X₀).card := fun b hbB ↦ by
        have hY₀_le : (H.neighborFinset b ∩ Y₀).card ≤ 3 * t₁ - 2 := by
          rcases hB_in_Y₀_or b hbB with hle | h0
          · omega
          · have hsub : H.neighborFinset b ∩ Y₀ ⊆ Y₀ \ B := fun z hz ↦ by
              obtain ⟨hz1, hz2⟩ := Finset.mem_inter.mp hz
              refine Finset.mem_sdiff.mpr ⟨hz2, fun hzB ↦ ?_⟩
              have hne := Finset.card_pos.mpr ⟨z, Finset.mem_inter.mpr ⟨hz1, hzB⟩⟩
              omega
            have hc := (Finset.card_le_card hsub).trans_eq (Finset.card_sdiff_of_subset hBsub)
            omega
        have hsub : H.neighborFinset b ⊆ (H.neighborFinset b ∩ X₀) ∪ (H.neighborFinset b ∩ Y₀) := by
          intro z hz
          have hzv : z ≠ v₀ := fun h ↦ by
            subst h
            exact ((Hᶜ.mem_neighborFinset z b).mp (hBsub hbB)).2
              ((H.mem_neighborFinset b z).mp hz).symm
          rcases Finset.mem_union.mp (hcovXY ▸ Finset.mem_erase.mpr ⟨hzv, Finset.mem_univ z⟩) with
            hzX | hzY
          · exact Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨hz, hzX⟩)
          · exact Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨hz, hzY⟩)
        have hc := ((H.card_neighborFinset_eq_degree b).trans (hreg b).1).symm.le.trans
          ((Finset.card_le_card hsub).trans (Finset.card_union_le _ _))
        omega
      have hA_big : t₂ - 4 * t₁ + 1 ≤ A.card := by
        by_contra hlt; push Not at hlt
        let d : ℕ := t₂ - 3 * t₁ + 1 - A.card
        have hd_ge : t₁ + 1 ≤ d := by dsimp [d]; omega
        have hsum1 : B.card * d ≤ ∑ b ∈ B, (H.neighborFinset b ∩ (X₀ \ A)).card := by
          refine card_mul_le_sum_of_forall _ _ _ fun b hbB ↦ ?_
          have hsub : H.neighborFinset b ∩ X₀ ⊆ (H.neighborFinset b ∩ (X₀ \ A)) ∪ A := by
            intro z hz; obtain ⟨hz1, hz2⟩ := Finset.mem_inter.mp hz
            by_cases hzA : z ∈ A
            · exact Finset.mem_union_right _ hzA
            · exact Finset.mem_union_left _
                (Finset.mem_inter.mpr ⟨hz1, Finset.mem_sdiff.mpr ⟨hz2, hzA⟩⟩)
          have hc := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
          have := hB_in_X₀ b hbB; dsimp [d]; omega
        have hsum2 : ∑ x ∈ X₀ \ A, (H.neighborFinset x ∩ B).card ≤
            (X₀.card - A.card) * (t₁ - 1) := by
          rw [← Finset.card_sdiff_of_subset hAsub]
          exact sum_le_card_mul_of_forall _ _ _ hmaxA
        have hprod1 : B.card * d ≤ (X₀.card - A.card) * (t₁ - 1) :=
          hsum1.trans ((sum_neighborFinset_inter_comm_center H B (X₀ \ A)).le.trans hsum2)
        have hprod2 : (497 * t₁ + 1) * d ≤ B.card * d := Nat.mul_le_mul_right d (by omega)
        have hprod3 : (X₀.card - A.card) * (t₁ - 1) ≤ (4 * d) * t₁ :=
          Nat.mul_le_mul (by dsimp [d]; omega) (by omega)
        nlinarith only [hprod1, hprod2, hprod3, hd_ge, ht₁]
      have hB_compl_A : ∀ b ∈ B, (Hᶜ.neighborFinset b ∩ A).card ≤ 3 * t₁ - 2 := fun b hbB ↦ by
        have hpart := card_neighborFinset_inter_add_compl H b A
        rw [Finset.erase_eq_of_notMem fun hbA ↦
          Finset.disjoint_left.mp (hdisjXY.mono hAsub hBsub) hbA hbB] at hpart
        have hsub : H.neighborFinset b ∩ X₀ ⊆ (H.neighborFinset b ∩ A) ∪ (X₀ \ A) := by
          intro z hz; obtain ⟨hz1, hz2⟩ := Finset.mem_inter.mp hz
          by_cases hzA : z ∈ A
          · exact Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨hz1, hzA⟩)
          · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hz2, hzA⟩)
        have hc := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
        rw [Finset.card_sdiff_of_subset hAsub] at hc
        have := hB_in_X₀ b hbB; omega
      let A' : Finset (Fin n) := A.filter fun a ↦
        ((Hᶜ.neighborFinset a ∩ B).card : ℝ) ≤ (1 / 7 : ℝ) * (t₂ : ℝ)
      have hA'_sub : A' ⊆ A := Finset.filter_subset _ A
      have hA'_big : (t₂ : ℝ) - 25 * (t₁ : ℝ) + 1 ≤ (A'.card : ℝ) := by
        let Bad := A \ A'
        have hpartA : A'.card + Bad.card = A.card := by
          rw [add_comm]; exact Finset.card_sdiff_add_card_eq_card hA'_sub
        have hBad_sum : (Bad.card : ℝ) * ((1 / 7 : ℝ) * (t₂ : ℝ)) ≤
            ∑ a ∈ A, ((Hᶜ.neighborFinset a ∩ B).card : ℝ) := by
          calc (Bad.card : ℝ) * ((1 / 7 : ℝ) * (t₂ : ℝ))
              = ∑ _a ∈ Bad, ((1 / 7 : ℝ) * (t₂ : ℝ)) := by simp
            _ ≤ ∑ a ∈ Bad, ((Hᶜ.neighborFinset a ∩ B).card : ℝ) := Finset.sum_le_sum fun a ha ↦ by
                have hnot : ¬ ((Hᶜ.neighborFinset a ∩ B).card : ℝ) ≤ (1 / 7 : ℝ) * (t₂ : ℝ) :=
                  fun hle ↦ (Finset.mem_sdiff.mp ha).2
                    (Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp ha).1, hle⟩)
                linarith
            _ ≤ ∑ a ∈ A, ((Hᶜ.neighborFinset a ∩ B).card : ℝ) :=
                Finset.sum_le_sum_of_subset_of_nonneg Finset.sdiff_subset
                  fun _ _ _ ↦ Nat.cast_nonneg _
        have hsum_Hc_le : ∑ b ∈ B, (Hᶜ.neighborFinset b ∩ A).card ≤ B.card * (3 * t₁) :=
          sum_le_card_mul_of_forall _ _ _ fun b hb ↦ (hB_compl_A b hb).trans (by omega)
        have hsum_Hc_comm : ∑ a ∈ A, (Hᶜ.neighborFinset a ∩ B).card =
            ∑ b ∈ B, (Hᶜ.neighborFinset b ∩ A).card :=
          sum_neighborFinset_inter_comm_center Hᶜ A B
        have hsum_r : ∑ a ∈ A, ((Hᶜ.neighborFinset a ∩ B).card : ℝ) ≤
            (t₂ : ℝ) * (3 * (t₁ : ℝ)) := by
          exact_mod_cast (hsum_Hc_comm.le.trans hsum_Hc_le).trans
            (Nat.mul_le_mul_right _ (by omega))
        have hBad_le : (Bad.card : ℝ) ≤ 21 * (t₁ : ℝ) := by
          have ht₂_pos : (0 : ℝ) < (t₂ : ℝ) := by linarith only [ht₁r, h500r]
          nlinarith only [hBad_sum, hsum_r, ht₂_pos]
        have hA_r : (t₂ : ℝ) - 4 * (t₁ : ℝ) + 1 ≤ (A.card : ℝ) := by
          have : (t₂ : ℝ) + 1 ≤ (A.card : ℝ) + 4 * (t₁ : ℝ) := by
            exact_mod_cast (by omega : t₂ + 1 ≤ A.card + 4 * t₁)
          linarith only [this]
        have hpart_r : (A'.card : ℝ) + (Bad.card : ℝ) = (A.card : ℝ) := by exact_mod_cast hpartA
        linarith only [hA_r, hpart_r, hBad_le]
      have hB_r : (t₂ : ℝ) - 3 * (t₁ : ℝ) + 1 ≤ (B.card : ℝ) := by
        have : (t₂ : ℝ) + 1 ≤ (B.card : ℝ) + 3 * (t₁ : ℝ) := by
          exact_mod_cast (by omega : t₂ + 1 ≤ B.card + 3 * t₁)
        linarith only [this]
      have hA'_deg_B_tight : ∀ a ∈ A', (6 / 7 : ℝ) * (t₂ : ℝ) - 3 * (t₁ : ℝ) + 1 ≤
          ((H.neighborFinset a ∩ B).card : ℝ) := fun a ha ↦ by
        have hpart := card_neighborFinset_inter_add_compl H a B
        rw [Finset.erase_eq_of_notMem fun haB ↦
          Finset.disjoint_left.mp (hdisjXY.mono hAsub hBsub) (hA'_sub ha) haB] at hpart
        have hpart_r : ((H.neighborFinset a ∩ B).card : ℝ) +
            ((Hᶜ.neighborFinset a ∩ B).card : ℝ) = (B.card : ℝ) := by exact_mod_cast hpart
        have ha_le : ((Hᶜ.neighborFinset a ∩ B).card : ℝ) ≤ (1 / 7 : ℝ) * (t₂ : ℝ) :=
          (Finset.mem_filter.mp ha).2
        linarith only [hpart_r, ha_le, hB_r]
      have hA'_deg_B : ∀ a ∈ A', (3 / 4 : ℝ) * (t₂ : ℝ) + 2 * (t₁ : ℝ) ≤
          ((H.neighborFinset a ∩ B).card : ℝ) := fun a ha ↦ by
        have := hA'_deg_B_tight a ha; linarith only [this, h500r]
      have hB_deg_A' : ∀ b ∈ B, (3 / 4 : ℝ) * (t₂ : ℝ) + 2 * (t₁ : ℝ) ≤
          ((H.neighborFinset b ∩ A').card : ℝ) := fun b hbB ↦ by
        have hpart := card_neighborFinset_inter_add_compl H b A'
        rw [Finset.erase_eq_of_notMem fun hbA' ↦
          Finset.disjoint_left.mp (hdisjXY.mono hAsub hBsub) (hA'_sub hbA') hbB] at hpart
        have hle : (Hᶜ.neighborFinset b ∩ A').card ≤ 3 * t₁ :=
          ((Finset.card_le_card (Finset.inter_subset_inter_left hA'_sub)).trans
            (hB_compl_A b hbB)).trans (by omega)
        have hpart_r : ((H.neighborFinset b ∩ A').card : ℝ) +
            ((Hᶜ.neighborFinset b ∩ A').card : ℝ) = (A'.card : ℝ) := by exact_mod_cast hpart
        have hle_r : ((Hᶜ.neighborFinset b ∩ A').card : ℝ) ≤ 3 * (t₁ : ℝ) := by exact_mod_cast hle
        linarith only [hpart_r, hle_r, hA'_big, h500r]
      have hA'_compl : ∀ a ∈ A', (3 / 4 : ℝ) * (t₂ : ℝ) + 2 * (t₁ : ℝ) ≤
          ((Hᶜ.neighborFinset a ∩ A').card : ℝ) := fun a ha ↦ by
        have hpart := card_neighborFinset_inter_add_compl H a A'
        rw [Finset.card_erase_of_mem ha] at hpart
        have hH_le : (H.neighborFinset a ∩ A').card + (H.neighborFinset a ∩ B).card ≤ t₂ := by
          have hsub : (H.neighborFinset a ∩ A') ∪ (H.neighborFinset a ∩ B) ⊆ H.neighborFinset a :=
            Finset.union_subset Finset.inter_subset_left Finset.inter_subset_left
          exact ((Finset.card_union_of_disjoint ((hdisjXY.mono (hA'_sub.trans hAsub) hBsub).mono
            Finset.inter_subset_right Finset.inter_subset_right)).symm.trans_le
            ((Finset.card_le_card hsub).trans
              ((H.card_neighborFinset_eq_degree a).trans (hreg a).1).le)).trans (by omega)
        have hA'_pos : 1 ≤ A'.card := Finset.card_pos.mpr ⟨a, ha⟩
        have hpart_r : ((H.neighborFinset a ∩ A').card : ℝ) +
            ((Hᶜ.neighborFinset a ∩ A').card : ℝ) + 1 = (A'.card : ℝ) := by
          exact_mod_cast (by omega :
            (H.neighborFinset a ∩ A').card + (Hᶜ.neighborFinset a ∩ A').card + 1 = A'.card)
        have hH_r : ((H.neighborFinset a ∩ A').card : ℝ) +
            ((H.neighborFinset a ∩ B).card : ℝ) ≤ (t₂ : ℝ) := by exact_mod_cast hH_le
        have hAB := hA'_deg_B_tight a ha
        linarith only [hpart_r, hH_r, hAB, hA'_big, h500r]
      have hB_compl : ∀ b ∈ B, (3 / 4 : ℝ) * (t₂ : ℝ) + 2 * (t₁ : ℝ) ≤
          ((Hᶜ.neighborFinset b ∩ B).card : ℝ) := fun b hbB ↦ by
        have hpart := card_neighborFinset_inter_add_compl H b B
        rw [Finset.card_erase_of_mem hbB] at hpart
        have hB_pos : 1 ≤ B.card := Finset.card_pos.mpr ⟨b, hbB⟩
        have hpart_r : ((H.neighborFinset b ∩ B).card : ℝ) +
            ((Hᶜ.neighborFinset b ∩ B).card : ℝ) + 1 = (B.card : ℝ) := by
          exact_mod_cast (by omega :
            (H.neighborFinset b ∩ B).card + (Hᶜ.neighborFinset b ∩ B).card + 1 = B.card)
        have hBB_r : ((H.neighborFinset b ∩ B).card : ℝ) ≤ 2 * (t₁ : ℝ) := by
          exact_mod_cast hB_in_B b hbB
        linarith only [hpart_r, hBB_r, hB_r, h500r]
      have hHcc_no : ¬ (T ⊑ (Hᶜ)ᶜ) := by rwa [compl_compl]
      have hHcc_nbr : ∀ x : Fin n, ∀ [DecidableRel (Hᶜ)ᶜ.Adj],
          (Hᶜ)ᶜ.neighborFinset x = H.neighborFinset x := fun x _ ↦ by
        ext y; simp [mem_neighborFinset]
      have hn_r : (n : ℝ) ≤ 2 * (t₂ : ℝ) := by exact_mod_cast (by omega : n ≤ 2 * t₂)
      obtain ⟨C, D, hpart, hCD_le, hmaxHcc⟩ := exists_isApproxExtremalPartition_of_dense_halves
        hT ht₁ h500 hBip hcov hc₁ hc₂ hc_center hn_lo hn_hi hn_deg Hᶜ hnoHc hHcc_no
        (hdisjXY.mono (hA'_sub.trans hAsub) hBsub)
        (fun a ha ↦ by simpa only [hHcc_nbr a] using hA'_deg_B a ha)
        (fun b hb ↦ by simpa only [hHcc_nbr b] using hB_deg_A' b hb)
        hA'_compl hB_compl
        (by linarith only [hA'_big, hn_r, h500r, ht₁r])
        (by linarith only [hB_r, hn_r, h500r, ht₁r])
      refine Or.inr ⟨C, D, hpart, hCD_le, fun {_} ↦ ?_⟩
      convert hmaxHcc using 2
      exact (compl_compl H).symm
    · push Not at hB_big
      by_cases h_union_lt : ∀ w ∈ B, (H.neighborFinset v₀ ∪ H.neighborFinset w).card < t₂ + 2 * t₁
      · have h_inter_gt : ∀ w ∈ B,
            t₂ - 2 * t₁ - 1 ≤ (H.neighborFinset v₀ ∩ H.neighborFinset w).card := fun w hwB ↦ by
          have hu := Finset.card_union_add_card_inter (H.neighborFinset v₀) (H.neighborFinset w)
          rw [H.card_neighborFinset_eq_degree, H.card_neighborFinset_eq_degree,
            (hreg v₀).1, (hreg w).1] at hu
          have hlt := h_union_lt w hwB
          omega
        have hB_out_le : ∀ {S : Finset (Fin n)}, S ⊆ Y₀ →
            ∀ b ∈ B, (H.neighborFinset b ∩ S).card ≤ 2 * t₁ := fun {S} hSY b hbB ↦ by
          have hdisj : Disjoint (H.neighborFinset v₀ ∩ H.neighborFinset b)
              (H.neighborFinset b ∩ Y₀) :=
            hdisjXY.mono Finset.inter_subset_left Finset.inter_subset_right
          have hsub : (H.neighborFinset v₀ ∩ H.neighborFinset b) ∪ (H.neighborFinset b ∩ Y₀) ⊆
              H.neighborFinset b :=
            Finset.union_subset Finset.inter_subset_right Finset.inter_subset_left
          have hle := (Finset.card_union_of_disjoint hdisj).symm.trans_le
            ((Finset.card_le_card hsub).trans
              ((H.card_neighborFinset_eq_degree b).trans (hreg b).1).le)
          have hinter := h_inter_gt b hbB
          have hS_le := Finset.card_le_card (Finset.inter_subset_inter_left hSY :
            H.neighborFinset b ∩ S ⊆ H.neighborFinset b ∩ Y₀)
          omega
        have hB_ge : 2 * t₁ - 1 ≤ B.card := by
          by_contra hlt; push Not at hlt
          have hsum_AB : ∑ x ∈ A, (H.neighborFinset x ∩ B).card ≤ A.card * B.card :=
            sum_le_card_mul_of_forall _ _ _ fun _ _ ↦ Finset.card_le_card Finset.inter_subset_right
          have hprod1 : A.card * B.card ≤ (t₂ - 1) * (2 * t₁ - 2) :=
            Nat.mul_le_mul hAle (by omega)
          have hnat_bound : ∑ x ∈ X₀, (H.neighborFinset x ∩ Y₀).card ≤
              (t₂ - 1) * (2 * t₁ - 2) + (t₁ - 1) * (X₀.card + Y₀.card) := by omega
          have hloss_r : (∑ x ∈ X₀, ((H.neighborFinset x ∩ Y₀).card : ℝ)) -
              ((t₁ : ℝ) - 1) * ((X₀.card : ℝ) + (Y₀.card : ℝ)) ≤
              ((t₂ : ℝ) - 1) * (2 * (t₁ : ℝ) - 2) := by
            have h2 : (∑ x ∈ X₀, ((H.neighborFinset x ∩ Y₀).card : ℝ)) ≤
                (((t₂ - 1) * (2 * t₁ - 2) : ℕ) : ℝ) +
                (((t₁ - 1) * (X₀.card + Y₀.card) : ℕ) : ℝ) := by exact_mod_cast hnat_bound
            have h3 : (((t₂ - 1) * (2 * t₁ - 2) : ℕ) : ℝ) =
                ((t₂ : ℝ) - 1) * (2 * (t₁ : ℝ) - 2) := by
              push_cast [Nat.cast_sub (by omega : 1 ≤ t₂), Nat.cast_sub (by omega : 2 ≤ 2 * t₁)]
              ring
            have h4 : (((t₁ - 1) * (X₀.card + Y₀.card) : ℕ) : ℝ) =
                ((t₁ : ℝ) - 1) * ((X₀.card : ℝ) + (Y₀.card : ℝ)) := by
              push_cast [Nat.cast_sub ht₁]; ring
            linarith only [h2, h3, h4]
          have hXY_r : (X₀.card : ℝ) + (Y₀.card : ℝ) ≤ 2 * (t₂ : ℝ) - 2 := by
            have : (X₀.card : ℝ) + (Y₀.card : ℝ) + 2 ≤ 2 * (t₂ : ℝ) := by
              exact_mod_cast (by omega : X₀.card + Y₀.card + 2 ≤ 2 * t₂)
            linarith only [this]
          have hmul_bound : ((t₂ : ℝ) - 1) * (2 * (t₁ : ℝ) - 2) +
              ((t₁ : ℝ) - 1) * ((X₀.card : ℝ) + (Y₀.card : ℝ)) ≤
              ((t₂ : ℝ) - 1) * (4 * (t₁ : ℝ) - 4) := by
            nlinarith only [ht₁r, h500r, hXY_r]
          nlinarith only [ht₁r, h500r, hdense, hloss_r, hmul_bound]
        have hA_ge : t₂ - 4 * t₁ + 1 ≤ A.card := by
          by_contra hlt; push Not at hlt
          let d : ℕ := t₂ - 2 * t₁ - 1 - A.card
          have hd_ge : 2 * t₁ - 1 ≤ d := by dsimp [d]; omega
          have hsum1 : B.card * d ≤ ∑ b ∈ B, (H.neighborFinset b ∩ (X₀ \ A)).card := by
            refine card_mul_le_sum_of_forall _ _ _ fun b hbB ↦ ?_
            have hsub1 : H.neighborFinset v₀ ∩ H.neighborFinset b ⊆
                (H.neighborFinset b ∩ (X₀ \ A)) ∪ A := by
              intro z hz; obtain ⟨hzv, hzb⟩ := Finset.mem_inter.mp hz
              by_cases hzA : z ∈ A
              · exact Finset.mem_union_right _ hzA
              · exact Finset.mem_union_left _
                  (Finset.mem_inter.mpr ⟨hzb, Finset.mem_sdiff.mpr ⟨hzv, hzA⟩⟩)
            have hc := (h_inter_gt b hbB).trans
              ((Finset.card_le_card hsub1).trans (Finset.card_union_le _ _))
            dsimp [d]; omega
          have hsum2 : ∑ x ∈ X₀ \ A, (H.neighborFinset x ∩ B).card ≤
              (X₀.card - A.card) * (t₁ - 1) := by
            rw [← Finset.card_sdiff_of_subset hAsub]
            exact sum_le_card_mul_of_forall _ _ _ hmaxA
          have hprod1 : B.card * d ≤ (X₀.card - A.card) * (t₁ - 1) :=
            hsum1.trans ((sum_neighborFinset_inter_comm_center H B (X₀ \ A)).le.trans hsum2)
          have hprod2 : (2 * t₁ - 1) * d ≤ B.card * d := Nat.mul_le_mul_right d hB_ge
          have hXA_eq : X₀.card - A.card = d + 2 * t₁ := by dsimp [d]; omega
          rw [hXA_eq] at hprod1
          have hcmp : (2 * t₁ - 1) * d ≤ (d + 2 * t₁) * (t₁ - 1) := hprod2.trans hprod1
          zify [ht₁, show 1 ≤ 2 * t₁ by omega] at hcmp
          have hd_z : 2 * (t₁ : ℤ) - 1 ≤ (d : ℤ) := by omega
          have ht₁_z : (1 : ℤ) ≤ (t₁ : ℤ) := by exact_mod_cast ht₁
          nlinarith only [hcmp, hd_z, ht₁_z]
        let U₀ : Finset (Fin n) := Y₀ \ B
        have hU₀_card : U₀.card = Y₀.card - B.card := Finset.card_sdiff_of_subset hBsub
        have hU₀_union : ∀ y ∈ U₀,
            t₂ + 2 * t₁ ≤ (H.neighborFinset v₀ ∪ H.neighborFinset y).card := by
          intro y hyU
          have hsub : H.neighborFinset v₀ ∩ H.neighborFinset y ⊆
              (H.neighborFinset y ∩ A) ∪ (X₀ \ A) := by
            intro z hz; obtain ⟨hzv, hzy⟩ := Finset.mem_inter.mp hz
            by_cases hzA : z ∈ A
            · exact Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨hzy, hzA⟩)
            · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hzv, hzA⟩)
          have hc := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
          rw [Finset.card_sdiff_of_subset hAsub] at hc
          have hyA := hmaxB y hyU
          have hu := Finset.card_union_add_card_inter (H.neighborFinset v₀) (H.neighborFinset y)
          rw [H.card_neighborFinset_eq_degree, H.card_neighborFinset_eq_degree,
            (hreg v₀).1, (hreg y).1] at hu
          omega
        by_cases hU₀_AB : ∃ w' ∈ U₀, (∃ a₀ ∈ A, H.Adj w' a₀) ∧ (∃ b₀ ∈ B, H.Adj w' b₀)
        · obtain ⟨w', hw'U, hw'_adj⟩ := hU₀_AB
          exact False.elim (hnoH (exists_copy_of_center_and_pair_union_large hT ht₁ h500 hBip hcov
            hc₁ hc₂ hc_center hn_deg H hZ0_deg (hreg v₀).1 hn_eq hAsub₀ hBsub₀ hBne
            (Finset.mem_sdiff.mpr ⟨(Finset.mem_sdiff.mp hw'U).1, by simp [Z₀]⟩)
            hw'_adj (hU₀_union w' hw'U) hAdeg hBdeg))
        · push Not at hU₀_AB
          by_cases hU₀_A : ∃ w' ∈ U₀, ∃ a₀ ∈ A, H.Adj w' a₀
          · obtain ⟨w', hw'U, a₀, ha₀A, hw'a₀⟩ := hU₀_A
            have hU₀_noB : ∀ y ∈ U₀, (∃ a ∈ A, H.Adj y a) → ∀ b ∈ B, ¬ H.Adj y b :=
              fun y hy ha b hb ↦ hU₀_AB y hy ha b hb
            let U₁ : Finset (Fin n) := U₀.filter fun y ↦ 5 * t₁ + 3 ≤ (H.neighborFinset y ∩ U₀).card
            have hU₁_sub_U₀ : U₁ ⊆ U₀ := Finset.filter_subset _ U₀
            have hU₁_sub_Y₀ : U₁ ⊆ Hᶜ.neighborFinset v₀ \ Z₀ := by
              simpa [Z₀] using hU₁_sub_U₀.trans Finset.sdiff_subset
            have hdisj_BU₁ : Disjoint B U₁ := Finset.disjoint_sdiff.mono_right hU₁_sub_U₀
            have h_in_U₀_of_A : ∀ y ∈ U₀, (∃ a ∈ A, H.Adj y a) →
                t₂ - 5 * t₁ + 2 ≤ (H.neighborFinset y ∩ U₀).card := fun y hy hyA ↦ by
              have hsub : H.neighborFinset y ⊆
                  (H.neighborFinset y ∩ U₀) ∪ (H.neighborFinset y ∩ A) ∪ (X₀ \ A) := by
                intro z hz
                have hzv : z ≠ v₀ := fun h ↦ by
                  subst h
                  exact ((Hᶜ.mem_neighborFinset z y).mp (Finset.mem_sdiff.mp hy).1).2
                    ((H.mem_neighborFinset y z).mp hz).symm
                rcases Finset.mem_union.mp
                  (hcovXY ▸ Finset.mem_erase.mpr ⟨hzv, Finset.mem_univ z⟩) with hzX | hzY
                · by_cases hzA : z ∈ A
                  · exact Finset.mem_union_left _
                      (Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨hz, hzA⟩))
                  · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hzX, hzA⟩)
                · by_cases hzB : z ∈ B
                  · exact False.elim (hU₀_noB y hy hyA z hzB ((H.mem_neighborFinset y z).mp hz))
                  · exact Finset.mem_union_left _ (Finset.mem_union_left _
                      (Finset.mem_inter.mpr ⟨hz, Finset.mem_sdiff.mpr ⟨hzY, hzB⟩⟩))
              have hc := ((H.card_neighborFinset_eq_degree y).trans (hreg y).1).symm.le.trans
                ((Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans
                  (Nat.add_le_add_right (Finset.card_union_le _ _) _)))
              rw [Finset.card_sdiff_of_subset hAsub] at hc
              have := hmaxB y hy; omega
            have hw'U₁ : w' ∈ U₁ := Finset.mem_filter.mpr
              ⟨hw'U, by have := h_in_U₀_of_A w' hw'U ⟨a₀, ha₀A, hw'a₀⟩; omega⟩
            have hU₀_sdiff_le : (U₀ \ U₁).card ≤ 3 * t₁ := by
              by_contra hgt; push Not at hgt
              have hsum1 : (U₀ \ U₁).card * (t₂ - 9 * t₁ - 1) ≤
                  ∑ y ∈ U₀ \ U₁, (H.neighborFinset y ∩ B).card := by
                refine card_mul_le_sum_of_forall _ _ _ fun y hy ↦ ?_
                obtain ⟨hyU₀, hyU₁⟩ := Finset.mem_sdiff.mp hy
                have hnoA : ∀ a ∈ A, ¬ H.Adj y a := fun a ha hadj ↦ hyU₁
                  (Finset.mem_filter.mpr ⟨hyU₀, by
                    have := h_in_U₀_of_A y hyU₀ ⟨a, ha, hadj⟩; omega⟩)
                have hlt_U₀ : (H.neighborFinset y ∩ U₀).card ≤ 5 * t₁ + 2 := by
                  by_contra hge; push Not at hge
                  exact hyU₁ (Finset.mem_filter.mpr ⟨hyU₀, hge⟩)
                have hsub : H.neighborFinset y ⊆
                    (H.neighborFinset y ∩ B) ∪ (H.neighborFinset y ∩ U₀) ∪ (X₀ \ A) := by
                  intro z hz
                  have hzv : z ≠ v₀ := fun h ↦ by
                    subst h
                    exact ((Hᶜ.mem_neighborFinset z y).mp (Finset.mem_sdiff.mp hyU₀).1).2
                      ((H.mem_neighborFinset y z).mp hz).symm
                  rcases Finset.mem_union.mp
                    (hcovXY ▸ Finset.mem_erase.mpr ⟨hzv, Finset.mem_univ z⟩) with hzX | hzY
                  · by_cases hzA : z ∈ A
                    · exact False.elim (hnoA z hzA ((H.mem_neighborFinset y z).mp hz))
                    · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hzX, hzA⟩)
                  · by_cases hzB : z ∈ B
                    · exact Finset.mem_union_left _
                        (Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨hz, hzB⟩))
                    · exact Finset.mem_union_left _ (Finset.mem_union_right _
                        (Finset.mem_inter.mpr ⟨hz, Finset.mem_sdiff.mpr ⟨hzY, hzB⟩⟩))
                have hc := ((H.card_neighborFinset_eq_degree y).trans (hreg y).1).symm.le.trans
                  ((Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans
                    (Nat.add_le_add_right (Finset.card_union_le _ _) _)))
                rw [Finset.card_sdiff_of_subset hAsub] at hc; omega
              have hsum2 : ∑ b ∈ B, (H.neighborFinset b ∩ (U₀ \ U₁)).card ≤ B.card * (2 * t₁) :=
                sum_le_card_mul_of_forall _ _ _
                  (hB_out_le (Finset.sdiff_subset.trans Finset.sdiff_subset : U₀ \ U₁ ⊆ Y₀))
              have hprod1 : (U₀ \ U₁).card * (t₂ - 9 * t₁ - 1) ≤ B.card * (2 * t₁) :=
                hsum1.trans ((sum_neighborFinset_inter_comm_center H (U₀ \ U₁) B).le.trans hsum2)
              have hprod2 : (3 * t₁ + 1) * (t₂ - 9 * t₁ - 1) ≤ (U₀ \ U₁).card * (t₂ - 9 * t₁ - 1) :=
                Nat.mul_le_mul_right _ hgt
              have hprod3 : B.card * (2 * t₁) ≤ (t₂ - 3 * t₁) * (2 * t₁) :=
                Nat.mul_le_mul_right _ (by omega)
              have h9 : t₂ - 9 * t₁ - 1 + (9 * t₁ + 1) = t₂ := by omega
              have h3 : t₂ - 3 * t₁ + 3 * t₁ = t₂ := by omega
              nlinarith only [hprod1, hprod2, hprod3, ht₁, h500, h9, h3]
            have hU₁_deg : ∀ y ∈ U₁, 2 * t₁ + 3 ≤ (H.neighborFinset y ∩ U₁).card := fun y hy ↦ by
              have hge := (Finset.mem_filter.mp hy).2
              have hsub : H.neighborFinset y ∩ U₀ ⊆ (H.neighborFinset y ∩ U₁) ∪ (U₀ \ U₁) := by
                intro z hz; obtain ⟨hz1, hz2⟩ := Finset.mem_inter.mp hz
                by_cases hzU₁ : z ∈ U₁
                · exact Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨hz1, hzU₁⟩)
                · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hz2, hzU₁⟩)
              have hc := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
              omega
            exact False.elim (hnoH (exists_copy_of_center_and_outside_Y₀_dense hT ht₁ h500 hBip
              hcov hc₁ hc₂ hc_center hn_deg H hZ0_deg (hreg v₀).1 hn_eq hAsub₀ hBsub₀ hBne
              hAdeg hBdeg hU₁_sub_Y₀ hdisj_BU₁ hw'U₁ hU₁_deg ⟨a₀, ha₀A, hw'a₀⟩
              (hU₀_union w' hw'U)))
          · push Not at hU₀_A
            have hB_small : B.card ≤ 5 * t₁ - 1 := by
              by_contra hgt; push Not at hgt
              have hU₀_B_ge : ∀ w' ∈ U₀, B.card - 4 * t₁ + 3 ≤
                  (H.neighborFinset w' ∩ B).card := fun w' hw' ↦ by
                have hsub : H.neighborFinset w' ⊆
                    (H.neighborFinset w' ∩ B) ∪ (X₀ \ A) ∪ (U₀.erase w') := by
                  intro z hz
                  have hzv : z ≠ v₀ := fun h ↦ by
                    subst h
                    exact ((Hᶜ.mem_neighborFinset z w').mp (Finset.mem_sdiff.mp hw').1).2
                      ((H.mem_neighborFinset w' z).mp hz).symm
                  rcases Finset.mem_union.mp
                    (hcovXY ▸ Finset.mem_erase.mpr ⟨hzv, Finset.mem_univ z⟩) with hzX | hzY
                  · by_cases hzA : z ∈ A
                    · exact False.elim (hU₀_A w' hw' z hzA ((H.mem_neighborFinset w' z).mp hz))
                    · exact Finset.mem_union_left _
                        (Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hzX, hzA⟩))
                  · by_cases hzB : z ∈ B
                    · exact Finset.mem_union_left _
                        (Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨hz, hzB⟩))
                    · have hzw' : z ≠ w' := (H.ne_of_adj ((H.mem_neighborFinset w' z).mp hz)).symm
                      exact Finset.mem_union_right _
                        (Finset.mem_erase.mpr ⟨hzw', Finset.mem_sdiff.mpr ⟨hzY, hzB⟩⟩)
                have hc := ((H.card_neighborFinset_eq_degree w').trans (hreg w').1).symm.le.trans
                  ((Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans
                    (Nat.add_le_add_right (Finset.card_union_le _ _) _)))
                rw [Finset.card_sdiff_of_subset hAsub, Finset.card_erase_of_mem hw'] at hc
                omega
              have hsum1 : U₀.card * (B.card - 4 * t₁ + 3) ≤
                  ∑ w' ∈ U₀, (H.neighborFinset w' ∩ B).card :=
                card_mul_le_sum_of_forall _ _ _ hU₀_B_ge
              have hsum2 : ∑ b ∈ B, (H.neighborFinset b ∩ U₀).card ≤ B.card * (2 * t₁) :=
                sum_le_card_mul_of_forall _ _ _ (hB_out_le Finset.sdiff_subset)
              have hprod : U₀.card * (B.card - 4 * t₁ + 3) ≤ B.card * (2 * t₁) :=
                hsum1.trans ((sum_neighborFinset_inter_comm_center H U₀ B).le.trans hsum2)
              have hprod_z : ((t₂ : ℤ) - 1 - (B.card : ℤ)) * ((B.card : ℤ) - 4 * (t₁ : ℤ) + 3) ≤
                  (B.card : ℤ) * (2 * (t₁ : ℤ)) := by
                zify [show 1 ≤ t₂ by omega, show 4 * t₁ ≤ B.card by omega] at hprod ⊢
                have hU : (U₀.card : ℤ) = (t₂ : ℤ) - 1 - (B.card : ℤ) := by omega
                rw [hU] at hprod; exact hprod
              have hb_lo : (0 : ℤ) ≤ (B.card : ℤ) - 5 * (t₁ : ℤ) := by omega
              have hb_hi : (0 : ℤ) ≤ (t₂ : ℤ) - 3 * (t₁ : ℤ) - (B.card : ℤ) := by omega
              have hquad := mul_nonneg hb_lo hb_hi
              have ht₁_2 : (2 : ℤ) ≤ (t₁ : ℤ) := by exact_mod_cast ht₁_ge2
              have h500_z : 500 * (t₁ : ℤ) ≤ (t₂ : ℤ) := by exact_mod_cast h500
              nlinarith only [hprod_z, hquad, ht₁_2, h500_z, hb_hi]
            have hA_r : (t₂ : ℝ) - 4 * (t₁ : ℝ) + 1 ≤ (A.card : ℝ) := by
              have : (t₂ : ℝ) + 1 ≤ (A.card : ℝ) + 4 * (t₁ : ℝ) := by
                exact_mod_cast (by omega : t₂ + 1 ≤ A.card + 4 * t₁)
              linarith only [this]
            have hU₀_r : (t₂ : ℝ) - 5 * (t₁ : ℝ) ≤ (U₀.card : ℝ) := by
              have : (t₂ : ℝ) ≤ (U₀.card : ℝ) + 5 * (t₁ : ℝ) := by
                exact_mod_cast (by omega : t₂ ≤ U₀.card + 5 * t₁)
              linarith only [this]
            have hAU₀_compl : ∀ a ∈ A, (3 / 4 : ℝ) * (t₂ : ℝ) + 2 * (t₁ : ℝ) ≤
                ((Hᶜ.neighborFinset a ∩ U₀).card : ℝ) := fun a haA ↦ by
              have heq : Hᶜ.neighborFinset a ∩ U₀ = U₀ := by
                ext z; simp only [Finset.mem_inter, mem_neighborFinset, compl_adj,
                  and_iff_right_iff_imp]
                intro hzU
                exact ⟨fun h ↦ Finset.disjoint_left.mp (hdisjXY.mono hAsub Finset.sdiff_subset)
                  (h ▸ haA) hzU, fun hadj ↦ hU₀_A z hzU a haA hadj.symm⟩
              rw [heq]; linarith only [hU₀_r, h500r, ht₁r]
            have hU₀A_compl : ∀ w' ∈ U₀, (3 / 4 : ℝ) * (t₂ : ℝ) + 2 * (t₁ : ℝ) ≤
                ((Hᶜ.neighborFinset w' ∩ A).card : ℝ) := fun w' hw' ↦ by
              have heq : Hᶜ.neighborFinset w' ∩ A = A := by
                ext z; simp only [Finset.mem_inter, mem_neighborFinset, compl_adj,
                  and_iff_right_iff_imp]
                intro hzA
                exact ⟨fun h ↦ Finset.disjoint_left.mp (hdisjXY.mono hAsub Finset.sdiff_subset)
                  (h ▸ hzA) hw', fun hadj ↦ hU₀_A w' hw' z hzA hadj⟩
              rw [heq]; linarith only [hA_r, h500r, ht₁r]
            have hAA_deg : ∀ a ∈ A, (3 / 4 : ℝ) * (t₂ : ℝ) + 2 * (t₁ : ℝ) ≤
                ((H.neighborFinset a ∩ A).card : ℝ) := fun a haA ↦ by
              have hsub : H.neighborFinset a ⊆ (H.neighborFinset a ∩ A) ∪ (X₀ \ A) ∪ B ∪ {v₀} := by
                intro z hz
                by_cases hzv : z = v₀
                · subst hzv; exact Finset.mem_union_right _ (Finset.mem_singleton_self _)
                · rcases Finset.mem_union.mp
                    (hcovXY ▸ Finset.mem_erase.mpr ⟨hzv, Finset.mem_univ z⟩) with hzX | hzY
                  · by_cases hzA : z ∈ A
                    · exact Finset.mem_union_left _ (Finset.mem_union_left _
                        (Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨hz, hzA⟩)))
                    · exact Finset.mem_union_left _ (Finset.mem_union_left _
                        (Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hzX, hzA⟩)))
                  · by_cases hzB : z ∈ B
                    · exact Finset.mem_union_left _ (Finset.mem_union_right _ hzB)
                    · exact False.elim (hU₀_A z (Finset.mem_sdiff.mpr ⟨hzY, hzB⟩) a haA
                        ((H.mem_neighborFinset a z).mp hz).symm)
              have hc := ((H.card_neighborFinset_eq_degree a).trans (hreg a).1).symm.le.trans
                (card_le_of_subset_union₄_center hsub)
              rw [Finset.card_sdiff_of_subset hAsub, Finset.card_singleton] at hc
              have h_r : (t₂ : ℝ) ≤ ((H.neighborFinset a ∩ A).card : ℝ) + 9 * (t₁ : ℝ) := by
                exact_mod_cast (by omega : t₂ ≤ (H.neighborFinset a ∩ A).card + 9 * t₁)
              linarith only [h_r, h500r, ht₁r]
            have hU₀U₀_deg : ∀ w' ∈ U₀, (3 / 4 : ℝ) * (t₂ : ℝ) + 2 * (t₁ : ℝ) ≤
                ((H.neighborFinset w' ∩ U₀).card : ℝ) := fun w' hw' ↦ by
              have hsub : H.neighborFinset w' ⊆ (H.neighborFinset w' ∩ U₀) ∪ (X₀ \ A) ∪ B := by
                intro z hz
                have hzv : z ≠ v₀ := fun h ↦ by
                  subst h
                  exact ((Hᶜ.mem_neighborFinset z w').mp (Finset.mem_sdiff.mp hw').1).2
                    ((H.mem_neighborFinset w' z).mp hz).symm
                rcases Finset.mem_union.mp
                  (hcovXY ▸ Finset.mem_erase.mpr ⟨hzv, Finset.mem_univ z⟩) with hzX | hzY
                · by_cases hzA : z ∈ A
                  · exact False.elim (hU₀_A w' hw' z hzA ((H.mem_neighborFinset w' z).mp hz))
                  · exact Finset.mem_union_left _
                      (Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hzX, hzA⟩))
                · by_cases hzB : z ∈ B
                  · exact Finset.mem_union_right _ hzB
                  · exact Finset.mem_union_left _ (Finset.mem_union_left _
                      (Finset.mem_inter.mpr ⟨hz, Finset.mem_sdiff.mpr ⟨hzY, hzB⟩⟩))
              have hc := ((H.card_neighborFinset_eq_degree w').trans (hreg w').1).symm.le.trans
                ((Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans
                  (Nat.add_le_add_right (Finset.card_union_le _ _) _)))
              rw [Finset.card_sdiff_of_subset hAsub] at hc
              have h_r : (t₂ : ℝ) ≤ ((H.neighborFinset w' ∩ U₀).card : ℝ) + 9 * (t₁ : ℝ) := by
                exact_mod_cast (by omega : t₂ ≤ (H.neighborFinset w' ∩ U₀).card + 9 * t₁)
              linarith only [h_r, h500r, ht₁r]
            have hn_r : (n : ℝ) ≤ 2 * (t₂ : ℝ) := by exact_mod_cast (by omega : n ≤ 2 * t₂)
            exact Or.inl (exists_isApproxExtremalPartition_of_dense_halves hT ht₁ h500 hBip hcov
              hc₁ hc₂ hc_center hn_lo hn_hi hn_deg H hnoH hnoHc
              (hdisjXY.mono hAsub Finset.sdiff_subset) hAU₀_compl hU₀A_compl hAA_deg hU₀U₀_deg
              (by linarith only [hA_r, hn_r, h500r, ht₁r])
              (by linarith only [hU₀_r, hn_r, h500r, ht₁r]))
      · push Not at h_union_lt
        obtain ⟨w, hwB, hw_union⟩ := h_union_lt
        have hwY₀ : w ∈ Hᶜ.neighborFinset v₀ \ Z₀ :=
          Finset.mem_sdiff.mpr ⟨hBsub hwB, by simp [Z₀]⟩
        have hmaxT : T.maxDegree < t₂ := hn_deg hn_eq
        have hNc_le : (T.neighborSet c).ncard ≤ t₂ - 1 := by
          rw [T.ncard_neighborSet]; have := T.degree_le_maxDegree c; omega
        rcases exists_noncenter_leaf_parent_or_deep_branch hT hBip hcov hc₂ hc_center hNc_le with
          ⟨ℓ₁, hℓ₁L, hncℓ₁, hall_leaf⟩ | ⟨p₂, ⟨hp₂_I₂L, hncp₂⟩, hu₁_p₂, hu₁_I₁, hu₁_ne_c, hC_leaf⟩
        · obtain ⟨a₀, ha₀⟩ := Finset.card_pos.mp (ht₁.trans (hBdeg w hwB))
          obtain ⟨hwa₀, ha₀A⟩ := Finset.mem_inter.mp ha₀
          exact False.elim (hnoH (exists_copy_of_center_and_noncenter_leaf_parent hT ht₁ h500 hBip
            hcov hc₁ hc₂ hc_center (by omega) H hZ0_deg (hreg v₀).1 hAsub₀ hBsub₀ hBne hwY₀
            ⟨a₀, ha₀A, (H.mem_neighborFinset w a₀).mp hwa₀⟩ hw_union hAdeg hBdeg
            hℓ₁L hncℓ₁ hall_leaf))
        · have hw_noB : ∀ b₀ ∈ B, ¬ H.Adj w b₀ := fun b₀ hb₀ hwb₀ ↦
            hnoH (exists_copy_of_center_deep_branch_union_large hT ht₁ h500 hBip hcov hc₁ hc₂
              hc_center H hZ0_deg (hreg v₀).1 hn_eq hAsub₀ hBsub₀ hBne hwY₀
              ⟨b₀, hb₀, hwb₀⟩ hw_union hAdeg hBdeg hp₂_I₂L hncp₂ hu₁_p₂ hu₁_I₁ hu₁_ne_c hC_leaf)
          let U₀ : Finset (Fin n) := Y₀ \ B
          have hwU₀_ge : 2 * t₁ + 1 ≤ (H.neighborFinset w ∩ U₀).card := by
            have hsub : H.neighborFinset w \ H.neighborFinset v₀ ⊆ H.neighborFinset w ∩ U₀ := by
              intro z hz
              obtain ⟨hzw, hznv⟩ := Finset.mem_sdiff.mp hz
              have hzv : z ≠ v₀ := fun h ↦ by
                subst h
                exact ((Hᶜ.mem_neighborFinset z w).mp (hBsub hwB)).2
                  ((H.mem_neighborFinset w z).mp hzw).symm
              have hzY : z ∈ Y₀ :=
                (Finset.mem_union.mp
                  (hcovXY ▸ Finset.mem_erase.mpr ⟨hzv, Finset.mem_univ z⟩)).resolve_left hznv
              exact Finset.mem_inter.mpr ⟨hzw, Finset.mem_sdiff.mpr
                ⟨hzY, fun hzB ↦ hw_noB z hzB ((H.mem_neighborFinset w z).mp hzw)⟩⟩
            have h2 := Finset.card_sdiff_add_card_eq_card (Finset.subset_union_left :
              H.neighborFinset v₀ ⊆ H.neighborFinset v₀ ∪ H.neighborFinset w)
            have h3 : (H.neighborFinset v₀ ∪ H.neighborFinset w) \ H.neighborFinset v₀ =
                H.neighborFinset w \ H.neighborFinset v₀ := by ext z; simp
            rw [h3, H.card_neighborFinset_eq_degree, (hreg v₀).1] at h2
            exact (by omega : 2 * t₁ + 1 ≤ (H.neighborFinset w \ H.neighborFinset v₀).card).trans
              (Finset.card_le_card hsub)
          obtain ⟨y, hy⟩ := Finset.card_pos.mp (by omega : 0 < (H.neighborFinset w ∩ U₀).card)
          obtain ⟨hwy, hyU₀⟩ := Finset.mem_inter.mp hy
          have hyY₀ : y ∈ Hᶜ.neighborFinset v₀ \ Z₀ :=
            Finset.mem_sdiff.mpr ⟨(Finset.mem_sdiff.mp hyU₀).1, by simp [Z₀]⟩
          have hy_union_lt : (H.neighborFinset v₀ ∪ H.neighborFinset y).card < t₂ + 2 * t₁ := by
            by_contra hge; push Not at hge
            exact hnoH (exists_copy_of_center_deep_branch_union_large hT ht₁ h500 hBip hcov hc₁ hc₂
              hc_center H hZ0_deg (hreg v₀).1 hn_eq hAsub₀ hBsub₀ hBne hyY₀
              ⟨w, hwB, ((H.mem_neighborFinset w y).mp hwy).symm⟩ hge hAdeg hBdeg
              hp₂_I₂L hncp₂ hu₁_p₂ hu₁_I₁ hu₁_ne_c hC_leaf)
          have hA_le : A.card ≤ 3 * t₁ - 1 := by
            have hu := Finset.card_union_add_card_inter (H.neighborFinset v₀) (H.neighborFinset y)
            rw [H.card_neighborFinset_eq_degree, H.card_neighborFinset_eq_degree,
              (hreg v₀).1, (hreg y).1] at hu
            have hsub : H.neighborFinset v₀ ∩ H.neighborFinset y ⊆
                (H.neighborFinset y ∩ A) ∪ (X₀ \ A) := by
              intro z hz; obtain ⟨hzv, hzy⟩ := Finset.mem_inter.mp hz
              by_cases hzA : z ∈ A
              · exact Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨hzy, hzA⟩)
              · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hzv, hzA⟩)
            have hc := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
            rw [Finset.card_sdiff_of_subset hAsub] at hc
            have hyA := hmaxB y hyU₀
            omega
          have hB_XA : ∀ b ∈ B, B.card - (5 * t₁ - 1) ≤ (H.neighborFinset b ∩ (X₀ \ A)).card := by
            intro b hbB
            have hsub : H.neighborFinset b ⊆
                (H.neighborFinset b ∩ (X₀ \ A)) ∪ A ∪ (H.neighborFinset b ∩ B) ∪ U₀ := by
              intro z hz
              have hzv : z ≠ v₀ := fun h ↦ by
                subst h
                exact ((Hᶜ.mem_neighborFinset z b).mp (hBsub hbB)).2
                  ((H.mem_neighborFinset b z).mp hz).symm
              rcases Finset.mem_union.mp
                (hcovXY ▸ Finset.mem_erase.mpr ⟨hzv, Finset.mem_univ z⟩) with hzX | hzY
              · by_cases hzA : z ∈ A
                · exact Finset.mem_union_left _ (Finset.mem_union_left _
                    (Finset.mem_union_right _ hzA))
                · exact Finset.mem_union_left _ (Finset.mem_union_left _
                    (Finset.mem_union_left _
                      (Finset.mem_inter.mpr ⟨hz, Finset.mem_sdiff.mpr ⟨hzX, hzA⟩⟩)))
              · by_cases hzB : z ∈ B
                · exact Finset.mem_union_left _ (Finset.mem_union_right _
                    (Finset.mem_inter.mpr ⟨hz, hzB⟩))
                · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hzY, hzB⟩)
            have hc := ((H.card_neighborFinset_eq_degree b).trans (hreg b).1).symm.le.trans
              (card_le_of_subset_union₄_center hsub)
            rw [Finset.card_sdiff_of_subset hBsub] at hc
            have := hB_in_B b hbB
            omega
          have hB_le_tenth : (B.card : ℝ) ≤ (1 / 10 : ℝ) * (t₂ : ℝ) := by
            by_contra hgt; push Not at hgt
            have hB_5 : 5 * t₁ ≤ B.card := by
              have : 5 * (t₁ : ℝ) ≤ (B.card : ℝ) := by linarith only [h500r, hgt]
              exact_mod_cast this
            have hsum1 : B.card * (B.card - (5 * t₁ - 1)) ≤
                ∑ b ∈ B, (H.neighborFinset b ∩ (X₀ \ A)).card :=
              card_mul_le_sum_of_forall _ _ _ hB_XA
            have hsum2 : ∑ x ∈ X₀ \ A, (H.neighborFinset x ∩ B).card ≤
                (X₀.card - A.card) * (t₁ - 1) := by
              rw [← Finset.card_sdiff_of_subset hAsub]
              exact sum_le_card_mul_of_forall _ _ _ hmaxA
            have hprod_nat : B.card * (B.card - (5 * t₁ - 1)) ≤ (t₂ - 1) * (t₁ - 1) :=
              (hsum1.trans ((sum_neighborFinset_inter_comm_center H B (X₀ \ A)).le.trans
                hsum2)).trans (Nat.mul_le_mul_right _ (by omega))
            have hprod_r : (B.card : ℝ) * ((B.card : ℝ) - (5 * (t₁ : ℝ) - 1)) ≤
                (t₂ : ℝ) * (t₁ : ℝ) := by
              have h1 : ((B.card * (B.card - (5 * t₁ - 1)) : ℕ) : ℝ) ≤
                  (((t₂ - 1) * (t₁ - 1) : ℕ) : ℝ) := Nat.cast_le.mpr hprod_nat
              push_cast [Nat.cast_sub (by omega : 5 * t₁ - 1 ≤ B.card),
                Nat.cast_sub (by omega : 1 ≤ 5 * t₁),
                Nat.cast_sub (by omega : 1 ≤ t₂), Nat.cast_sub ht₁] at h1
              nlinarith only [h1, ht₁r, h500r]
            nlinarith only [hprod_r, hgt, h500r, ht₁r]
          have hsum_AB : (∑ x ∈ A, ((H.neighborFinset x ∩ B).card : ℝ)) ≤
              (3 / 10 : ℝ) * (t₁ : ℝ) * (t₂ : ℝ) := by
            have h1 : ∑ x ∈ A, (H.neighborFinset x ∩ B).card ≤ A.card * B.card :=
              sum_le_card_mul_of_forall _ _ _ fun _ _ ↦
                Finset.card_le_card Finset.inter_subset_right
            have h1r : (∑ x ∈ A, ((H.neighborFinset x ∩ B).card : ℝ)) ≤
                (A.card : ℝ) * (B.card : ℝ) := by exact_mod_cast h1
            have hAr : (A.card : ℝ) ≤ 3 * (t₁ : ℝ) := by exact_mod_cast (by omega : A.card ≤ 3 * t₁)
            have hBn : (0 : ℝ) ≤ (B.card : ℝ) := Nat.cast_nonneg _
            nlinarith only [h1r, hAr, hB_le_tenth, hBn, ht₁r]
          have hloss_r : (∑ x ∈ X₀, ((H.neighborFinset x ∩ Y₀).card : ℝ)) ≤
              ((t₁ : ℝ) - 1) * ((X₀.card : ℝ) + (Y₀.card : ℝ)) +
              (∑ x ∈ A, ((H.neighborFinset x ∩ B).card : ℝ)) := by
            have h1 : ∑ x ∈ X₀, (H.neighborFinset x ∩ Y₀).card ≤
                (t₁ - 1) * (X₀.card + Y₀.card) + ∑ x ∈ A, (H.neighborFinset x ∩ B).card := by omega
            have h2 : (∑ x ∈ X₀, ((H.neighborFinset x ∩ Y₀).card : ℝ)) ≤
                (((t₁ - 1) * (X₀.card + Y₀.card) : ℕ) : ℝ) +
                (∑ x ∈ A, ((H.neighborFinset x ∩ B).card : ℝ)) := by exact_mod_cast h1
            push_cast [Nat.cast_sub ht₁] at h2
            exact h2
          have hXY_r : (X₀.card : ℝ) + (Y₀.card : ℝ) ≤ 2 * (t₂ : ℝ) := by
            exact_mod_cast (by omega : X₀.card + Y₀.card ≤ 2 * t₂)
          nlinarith only [hdense, hloss_r, hsum_AB, hXY_r, ht₁r, h500r]


private lemma exists_isApproxExtremalPartition_of_highDeg_in_Z {W : Type*} [Fintype W]
    {T : SimpleGraph W} {t₁ t₂ n : ℕ} (hT : IsUnbalancedTree T t₁ t₂) (ht₁ : 1 ≤ t₁)
    (h500 : 500 * t₁ ≤ t₂) {I₁ I₂ : Set W} (hBip : T.IsBipartiteWith I₁ I₂)
    (hcov : I₁ ∪ I₂ = Set.univ) (hc₁ : I₁.ncard = t₁) (hc₂ : I₂.ncard = t₂)
    {c : W} (hc_center : IsTreeCenter T I₂ t₂ c)
    (hn_eq : n = 2 * t₂ - 1)
    (hn_deg : ∀ [DecidableRel T.Adj], n = 2 * t₂ - 1 → T.maxDegree < t₂)
    (H : SimpleGraph (Fin n)) [DecidableRel H.Adj]
    (hnoH : ¬ (T ⊑ H)) (hnoHc : ¬ (T ⊑ Hᶜ))
    {Z : Finset (Fin n)} (hZcard : Z.card ≤ 4 * t₁ - 2)
    (hZdeg_H : ∀ v : ((Zᶜ : Finset (Fin n)) : Set (Fin n)),
      (n : ℝ) / 2 - 6 * (t₁ : ℝ) + 2 ≤
        ((H.induce ((Zᶜ : Finset (Fin n)) : Set (Fin n))).degree v : ℝ))
    (hZdeg_Hc : ∀ v : ((Zᶜ : Finset (Fin n)) : Set (Fin n)),
      (n : ℝ) / 2 - 6 * (t₁ : ℝ) + 2 ≤
        ((Hᶜ.induce ((Zᶜ : Finset (Fin n)) : Set (Fin n))).degree v : ℝ))
    {v_hi : Fin n} (hv_hiZ : v_hi ∈ Z) (hv_hi : t₂ ≤ H.degree v_hi) :
    (∃ C D : Finset (Fin n), IsApproxExtremalPartition H t₁ C D ∧ C.card ≤ D.card ∧
      (∀ [DecidableRel Hᶜ.Adj], Hᶜ.maxDegree < t₂)) := by
  classical
  have hn_lo : 2 * t₂ - 1 ≤ n := by omega
  have h500r : 500 * (t₁ : ℝ) ≤ (t₂ : ℝ) := by exact_mod_cast h500
  have ht₁r : (1 : ℝ) ≤ (t₁ : ℝ) := by exact_mod_cast ht₁
  have hn_hi : (n : ℝ) ≤ (201 / 100 : ℝ) * (t₂ : ℝ) := by
    have : (n : ℝ) ≤ 2 * (t₂ : ℝ) := by exact_mod_cast (by omega : n ≤ 2 * t₂)
    linarith
  let X_hi := H.neighborFinset v_hi \ Z
  let Y_hi := Hᶜ.neighborFinset v_hi \ Z
  have hX_ge_nat : t₂ - (4 * t₁ - 2) ≤ X_hi.card := by
    have hsub : H.neighborFinset v_hi ⊆ X_hi ∪ Z := fun z hz ↦ by
      by_cases hzZ : z ∈ Z
      · exact Finset.mem_union_right _ hzZ
      · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hz, hzZ⟩)
    have h1 := (H.card_neighborFinset_eq_degree v_hi).symm.le.trans
      ((Finset.card_le_card hsub).trans (Finset.card_union_le X_hi Z))
    omega
  by_cases hY_small : Y_hi.card < t₂ - 10 * t₁
  · have hHc_deg_le : Hᶜ.degree v_hi ≤ t₂ - 6 * t₁ - 3 := by
      have hsub : Hᶜ.neighborFinset v_hi ⊆ Y_hi ∪ Z := fun z hz ↦ by
        by_cases hzZ : z ∈ Z
        · exact Finset.mem_union_right _ hzZ
        · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hz, hzZ⟩)
      have h1 := (Hᶜ.card_neighborFinset_eq_degree v_hi).symm.le.trans (Finset.card_le_card hsub)
      have h2 := Finset.card_union_le Y_hi Z
      omega
    have hH_deg_ge : t₂ + 6 * t₁ + 1 ≤ H.degree v_hi := by
      have hsum := degree_add_degree_compl H v_hi; omega
    have hX_min_deg : ∀ x ∈ X_hi, 4 * t₁ + 2 ≤ (H.neighborFinset x ∩ X_hi).card := fun x hx ↦ by
      have hxZc : x ∈ ((Zᶜ : Finset (Fin n)) : Set (Fin n)) :=
        Finset.mem_coe.mpr (Finset.mem_compl.mpr (Finset.mem_sdiff.mp hx).2)
      have hdeg_r := hZdeg_H ⟨x, hxZc⟩; rw [induce_compl_degree_eq_card_sdiff] at hdeg_r
      have hn_r : (n : ℝ) = 2 * (t₂ : ℝ) - 1 := by
        have h1 : n + 1 = 2 * t₂ := by omega
        have h2 : (n : ℝ) + 1 = 2 * (t₂ : ℝ) := by exact_mod_cast h1
        linarith
      have hdeg_nat : t₂ - 6 * t₁ + 1 ≤ (H.neighborFinset x \ Z).card := by
        have hnat2 : t₂ + 1 ≤ (H.neighborFinset x \ Z).card + 6 * t₁ := by
          exact_mod_cast (show (t₂ : ℝ) + 1 ≤ ((H.neighborFinset x \ Z).card : ℝ) + 6 * (t₁ : ℝ) by
            linarith)
        omega
      have hsub : H.neighborFinset x \ Z ⊆ (H.neighborFinset x ∩ X_hi) ∪ Y_hi := by
        intro z hz; obtain ⟨hzN, hzZ⟩ := Finset.mem_sdiff.mp hz
        have hzne : z ≠ v_hi := fun h ↦ hzZ (h ▸ hv_hiZ)
        by_cases hadj : H.Adj v_hi z
        · exact Finset.mem_union_left _ (Finset.mem_inter.mpr
            ⟨hzN, Finset.mem_sdiff.mpr ⟨(H.mem_neighborFinset _ _).mpr hadj, hzZ⟩⟩)
        · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr
            ⟨(Hᶜ.mem_neighborFinset _ _).mpr ⟨hzne.symm, hadj⟩, hzZ⟩)
      have h1 := Finset.card_le_card hsub
      have h2 := Finset.card_union_le (H.neighborFinset x ∩ X_hi) Y_hi
      omega
    exfalso; apply hnoH
    have hc_I₁ : c ∈ I₁ := hc_center.mem_part₁ hBip hcov
    let L := treeLeavesInPart₂ T I₂
    have hc_not_L : c ∉ L := fun h ↦ Set.disjoint_left.mp hBip.disjoint hc_I₁ h.2
    have hLc_tree : (T.induce (Lᶜ : Set W)).IsTree :=
      IsTree.induce_compl_of_subset_leafSet hT.isTree (treeLeavesInPart₂_subset_leafSet T I₂)
        ⟨c, hc_not_L⟩
    have hLc_card : (Lᶜ : Set W).ncard ≤ 2 * t₁ - 1 :=
      ncard_compl_treeLeavesInPart₂_le hT.isTree hBip hcov hc₁ hc₂ ht₁ hT.pos_right
    let φ₀ : (T.induce ({c} : Set W)).Copy H := singletonCopy c v_hi
    obtain ⟨φ, hφ_c, hφ_t⟩ := exists_extend_forest_copy_greedy hT.isTree
      (isTree_induce_singleton hT.isTree c) hLc_tree
      (Set.singleton_subset_iff.mpr hc_not_L) φ₀ (fun _ ↦ (X_hi : Set (Fin n)))
      (fun w ⟨hwL, hwc⟩ p hpLc hpw u hu₀ hu_not ↦ by
        have hzero : {x : ({c} : Set W) | φ₀ x ∈ (X_hi : Set (Fin n))}.ncard = 0 := by
          have hemp : {x : ({c} : Set W) | φ₀ x ∈ (X_hi : Set (Fin n))} = ∅ :=
            Set.eq_empty_iff_forall_notMem.mpr fun x hx ↦
              (Finset.mem_sdiff.mp (show v_hi ∈ X_hi from hx)).2 hv_hiZ
          rw [hemp, Set.ncard_empty]
        have hused : {x ∈ ((Lᶜ : Set W) \ {c}) \ {w} |
            ¬ Disjoint (X_hi : Set (Fin n)) (X_hi : Set (Fin n))}.ncard ≤ 2 * t₁ - 1 := by
          refine (Set.ncard_le_ncard (t := (Lᶜ : Set W)) ?_ (Set.toFinite _)).trans hLc_card
          rintro x ⟨⟨⟨hx, _⟩, _⟩, _⟩; exact hx
        have hnbr_ge : 4 * t₁ + 2 ≤ (H.neighborSet u ∩ (X_hi : Set (Fin n))).ncard := by
          by_cases hpc : p = c
          · have heq : u = v_hi := hu₀ (Set.mem_singleton_iff.mpr hpc)
            have hsub : (X_hi : Set (Fin n)) ⊆ H.neighborSet u ∩ (X_hi : Set (Fin n)) := by
              intro z hz; rw [heq]
              exact ⟨(H.mem_neighborFinset v_hi z).mp (Finset.mem_sdiff.mp hz).1, hz⟩
            have hsubX : H.neighborFinset v_hi ⊆ X_hi ∪ Z := fun z hz ↦ by
              by_cases hzZ : z ∈ Z
              · exact Finset.mem_union_right _ hzZ
              · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hz, hzZ⟩)
            have hX_ge : t₂ + 2 * t₁ + 3 ≤ X_hi.card := by
              have h1 := (H.card_neighborFinset_eq_degree v_hi).symm.le.trans
                ((Finset.card_le_card hsubX).trans (Finset.card_union_le X_hi Z))
              omega
            have hnc := Set.ncard_le_ncard hsub (Set.toFinite _)
            rw [Set.ncard_coe_finset] at hnc; omega
          · have huX : u ∈ X_hi := hu_not hpc
            have hsub : ((H.neighborFinset u ∩ X_hi : Finset (Fin n)) : Set (Fin n)) ⊆
                H.neighborSet u ∩ (X_hi : Set (Fin n)) := by
              intro z hz; obtain ⟨hzN, hzX⟩ := Finset.mem_inter.mp (Finset.mem_coe.mp hz)
              exact ⟨(H.mem_neighborFinset u z).mp hzN, hzX⟩
            have hnc := Set.ncard_le_ncard hsub (Set.toFinite _)
            rw [Set.ncard_coe_finset] at hnc
            exact (hX_min_deg u huX).trans hnc
        omega)
    refine ⟨((exists_extend_tree_copy_of_hall hBip Set.Subset.rfl φ).mpr ?_).choose⟩
    rintro ⟨L', hL'sub, _, hlt⟩
    let U : Set (Fin n) :=
      {z : Fin n | ∃ p : (Lᶜ : Set W), (∃ ℓ ∈ L', T.Adj ℓ p.1) ∧ H.Adj (φ p) z}
    by_cases h_c : ∃ ℓ ∈ L', T.Adj ℓ c
    · obtain ⟨ℓ₀, hℓ₀, hℓ₀c⟩ := h_c
      let M := H.neighborFinset v_hi
      have hM_sub_U : (M : Set (Fin n)) ⊆ U := fun z hz ↦ by
        refine ⟨⟨c, hc_not_L⟩, ⟨ℓ₀, hℓ₀, hℓ₀c⟩, ?_⟩
        rw [hφ_c ⟨c, rfl⟩]; exact (H.mem_neighborFinset v_hi z).mp hz
      have hL'_le : L'.ncard ≤ t₂ :=
        (Set.ncard_le_ncard hL'sub (Set.toFinite L)).trans
          ((Set.ncard_le_ncard Set.inter_subset_right (Set.toFinite I₂)).trans_eq hc₂)
      have hpre_le : (φ ⁻¹' (U ∩ M)).ncard ≤ 2 * t₁ - 1 := by
        have h1 : (φ ⁻¹' (U ∩ M)).ncard ≤ (Lᶜ : Set W).ncard := by
          have := Set.ncard_le_ncard (Set.subset_univ (φ ⁻¹' (U ∩ M))) (Set.toFinite _)
          rwa [Set.ncard_univ, Nat.card_coe_set_eq] at this
        exact h1.trans hLc_card
      have hM_ge : t₂ + 6 * t₁ + 1 ≤ M.card :=
        (H.card_neighborFinset_eq_degree v_hi).symm ▸ hH_deg_ge
      exact not_lt.mpr (hall_bound_of_subset_U φ φ.injective hM_sub_U (by omega)) hlt
    · exact center_hall_noncenter_obstruction_ZCompl hT ht₁ h500 hBip hcov hc₁ hc₂ hc_center
        hn_lo H hZdeg_H φ hL'sub h_c
        (fun p _ hpc _ ↦ Finset.mem_compl.mpr (Finset.mem_sdiff.mp (hφ_t p hpc)).2) hlt
  · push Not at hY_small
    have hn_r : (n : ℝ) = 2 * (t₂ : ℝ) - 1 := by
      have h1 : n + 1 = 2 * t₂ := by omega
      have h2 : (n : ℝ) + 1 = 2 * (t₂ : ℝ) := by exact_mod_cast h1
      linarith
    have hX₀_ge : (n : ℝ) / 2 - 10 * (t₁ : ℝ) ≤ (X_hi.card : ℝ) := by
      have h1 : (t₂ : ℝ) ≤ (X_hi.card : ℝ) + 4 * (t₁ : ℝ) := by
        exact_mod_cast (by omega : t₂ ≤ X_hi.card + 4 * t₁)
      linarith
    have hY₀_ge : (n : ℝ) / 2 - 10 * (t₁ : ℝ) ≤ (Y_hi.card : ℝ) := by
      have h1 : (t₂ : ℝ) ≤ (Y_hi.card : ℝ) + 10 * (t₁ : ℝ) := by
        exact_mod_cast (by omega : t₂ ≤ Y_hi.card + 10 * t₁)
      linarith
    rcases lt_or_ge (∑ x ∈ X_hi, ((H.neighborFinset x ∩ Y_hi).card : ℝ))
      ((201 / 100 : ℝ) * (t₁ : ℝ) * (t₂ : ℝ)) with hsparse | hdense
    · exact exists_isApproxExtremalPartition_of_sparse_cross hT ht₁ h500 hBip hcov hc₁ hc₂ hc_center
        hn_lo hn_hi hn_deg H hnoH hnoHc hZcard hZdeg_H hZdeg_Hc hX₀_ge hY₀_ge hsparse
    · have hdisj_hi : Disjoint X_hi Y_hi :=
        (disjoint_neighborFinset_compl H v_hi).mono Finset.sdiff_subset Finset.sdiff_subset
      have hXY_le : X_hi.card + Y_hi.card ≤ n := by
        rw [← Finset.card_union_of_disjoint hdisj_hi]
        exact (Finset.card_le_univ _).trans_eq (Fintype.card_fin n)
      obtain ⟨A, hAsub, B, hBsub, hAne, hBne, hAdeg, hBdeg, _⟩ :=
        exists_bipartite_core_of_sum_gt H ht₁
          (sum_gt_of_sum_real_ge ht₁ h500 hXY_le hn_hi hdense)
      exact False.elim (hnoH (exists_copy_of_center_and_bipartite_core_large hT ht₁ h500 hBip
        hcov hc₁ hc₂ hc_center hn_lo H hZdeg_H hv_hi hAsub hBsub hAne hBne hAdeg hBdeg))

private lemma exists_isApproxExtremalPartition_of_center_symm {W : Type*} [Fintype W]
    {T : SimpleGraph W} {t₁ t₂ n : ℕ} (hT : IsUnbalancedTree T t₁ t₂) (ht₁ : 1 ≤ t₁)
    (h500 : 500 * t₁ ≤ t₂) {I₁ I₂ : Set W} (hBip : T.IsBipartiteWith I₁ I₂)
    (hcov : I₁ ∪ I₂ = Set.univ) (hc₁ : I₁.ncard = t₁) (hc₂ : I₂.ncard = t₂)
    {c : W} (hc_center : IsTreeCenter T I₂ t₂ c)
    (hn_lo : 2 * t₂ - 1 ≤ n) (hn_hi : (n : ℝ) ≤ (201 / 100 : ℝ) * (t₂ : ℝ))
    (hn_deg : ∀ [DecidableRel T.Adj], n = 2 * t₂ - 1 → T.maxDegree < t₂)
    (H : SimpleGraph (Fin n)) [DecidableRel H.Adj]
    (hnoH : ¬ (T ⊑ H)) (hnoHc : ¬ (T ⊑ Hᶜ))
    {Z : Finset (Fin n)} (hZcard : Z.card ≤ 4 * t₁ - 2)
    (hZdeg_H : ∀ v : ((Zᶜ : Finset (Fin n)) : Set (Fin n)),
      (n : ℝ) / 2 - 6 * (t₁ : ℝ) + 2 ≤
        ((H.induce ((Zᶜ : Finset (Fin n)) : Set (Fin n))).degree v : ℝ))
    (hZdeg_Hc : ∀ v : ((Zᶜ : Finset (Fin n)) : Set (Fin n)),
      (n : ℝ) / 2 - 6 * (t₁ : ℝ) + 2 ≤
        ((Hᶜ.induce ((Zᶜ : Finset (Fin n)) : Set (Fin n))).degree v : ℝ))
    (hn_eq_of_in_Z : ∀ {v : Fin n}, v ∈ Z → t₂ ≤ H.degree v → n = 2 * t₂ - 1)
    {v_hi : Fin n} (hv_hi : t₂ ≤ H.degree v_hi) :
    (∃ C D : Finset (Fin n), IsApproxExtremalPartition H t₁ C D ∧ C.card ≤ D.card ∧
      (∀ [DecidableRel Hᶜ.Adj], Hᶜ.maxDegree < t₂)) := by
  by_cases hv_hiZ : v_hi ∉ Z
  · exact exists_isApproxExtremalPartition_of_center_of_highDeg hT ht₁ h500 hBip hcov
      hc₁ hc₂ hc_center hn_lo hn_hi hn_deg H hnoH hnoHc hZcard hZdeg_H hZdeg_Hc hv_hiZ hv_hi
  · push Not at hv_hiZ
    exact exists_isApproxExtremalPartition_of_highDeg_in_Z hT ht₁ h500 hBip hcov
      hc₁ hc₂ hc_center (hn_eq_of_in_Z hv_hiZ hv_hi) hn_deg H hnoH hnoHc
      hZcard hZdeg_H hZdeg_Hc hv_hiZ hv_hi

/-- **Case 1 of Lemma `\label{commonlem}` (`lines 323–370`)**: if `T` is a `(t₁, t₂)`-tree
(`1 ≤ t₁`, `500 * t₁ ≤ t₂`) with center `c`, `2 * t₂ - 1 ≤ n ≤ 2.01 * t₂`, and
`Δ(T) < t₂` whenever `n = 2 * t₂ - 1`, then any `2`-edge-coloring `(G, Gᶜ)` of `K_n`
with neither `T ⊑ G` nor `T ⊑ Gᶜ` admits, up to swapping colors, an approximate extremal
partition `(C, D)` (`#C ≤ #D`) whose cross-color has maximum degree strictly less than `t₂`. -/
theorem exists_isApproxExtremalPartition_of_center {W : Type*} [Fintype W] {T : SimpleGraph W}
    {t₁ t₂ n : ℕ} (hT : IsUnbalancedTree T t₁ t₂) (ht₁ : 1 ≤ t₁) (h500 : 500 * t₁ ≤ t₂)
    {I₁ I₂ : Set W} (hBip : T.IsBipartiteWith I₁ I₂) (hcov : I₁ ∪ I₂ = Set.univ)
    (hc₁ : I₁.ncard = t₁) (hc₂ : I₂.ncard = t₂)
    {c : W} (hc_center : IsTreeCenter T I₂ t₂ c)
    (hn_lo : 2 * t₂ - 1 ≤ n) (hn_hi : (n : ℝ) ≤ (201 / 100 : ℝ) * (t₂ : ℝ))
    (hn_deg : ∀ [DecidableRel T.Adj], n = 2 * t₂ - 1 → T.maxDegree < t₂)
    (G : SimpleGraph (Fin n)) (hnoB : ¬ (T ⊑ G)) (hnoR : ¬ (T ⊑ Gᶜ)) :
    (∃ C D : Finset (Fin n), IsApproxExtremalPartition G t₁ C D ∧ C.card ≤ D.card ∧
      (∀ [DecidableRel Gᶜ.Adj], Gᶜ.maxDegree < t₂)) ∨
    (∃ C D : Finset (Fin n), IsApproxExtremalPartition Gᶜ t₁ C D ∧ C.card ≤ D.card ∧
      (∀ [DecidableRel G.Adj], G.maxDegree < t₂)) := by
  classical
  have h500r : 500 * (t₁ : ℝ) ≤ (t₂ : ℝ) := by exact_mod_cast h500
  have ht₁r : (1 : ℝ) ≤ (t₁ : ℝ) := by exact_mod_cast ht₁
  obtain ⟨Z, hZcard, hZbounds⟩ := exists_delete_high_degree_bounds hT ht₁ hn_lo G hnoB hnoR
  have hZdeg_G : ∀ v : ((Zᶜ : Finset (Fin n)) : Set (Fin n)),
      (n : ℝ) / 2 - 6 * (t₁ : ℝ) + 2 ≤
        ((G.induce ((Zᶜ : Finset (Fin n)) : Set (Fin n))).degree v : ℝ) :=
    fun v ↦ (hZbounds v).1.1
  have hZdeg_Gc : ∀ v : ((Zᶜ : Finset (Fin n)) : Set (Fin n)),
      (n : ℝ) / 2 - 6 * (t₁ : ℝ) + 2 ≤
        ((Gᶜ.induce ((Zᶜ : Finset (Fin n)) : Set (Fin n))).degree v : ℝ) :=
    fun v ↦ (hZbounds v).2.1
  have hZdeg_Gcc : ∀ v : ((Zᶜ : Finset (Fin n)) : Set (Fin n)),
      (n : ℝ) / 2 - 6 * (t₁ : ℝ) + 2 ≤
        (((Gᶜ)ᶜ.induce ((Zᶜ : Finset (Fin n)) : Set (Fin n))).degree v : ℝ) := fun v ↦ by
    have h1 := hZdeg_G v
    rw [induce_compl_degree_eq_card_sdiff] at h1 ⊢
    have hnbr : (Gᶜ)ᶜ.neighborFinset v.1 \ Z = G.neighborFinset v.1 \ Z := by
      ext u; simp [mem_neighborFinset]
    rwa [hnbr]
  have hZc_ne : (Zᶜ : Finset (Fin n)).Nonempty := by
    rw [← Finset.card_pos, Finset.card_compl, Fintype.card_fin]
    omega
  obtain ⟨v₀, hv₀Zc⟩ := hZc_ne
  have hv₀Z : v₀ ∉ Z := Finset.mem_compl.mp hv₀Zc
  by_cases hv₀_G : t₂ ≤ G.degree v₀
  · exact Or.inl (exists_isApproxExtremalPartition_of_center_of_highDeg hT ht₁ h500 hBip hcov
      hc₁ hc₂ hc_center hn_lo hn_hi hn_deg G hnoB hnoR hZcard hZdeg_G hZdeg_Gc hv₀Z hv₀_G)
  · by_cases hv₀_Gc : t₂ ≤ Gᶜ.degree v₀
    · have hnoR' : ¬ (T ⊑ (Gᶜ)ᶜ) := by rwa [compl_compl]
      obtain ⟨C, D, hpart, hCD_le, hmax⟩ := exists_isApproxExtremalPartition_of_center_of_highDeg
        hT ht₁ h500 hBip hcov hc₁ hc₂ hc_center hn_lo hn_hi hn_deg Gᶜ hnoR hnoR'
        hZcard hZdeg_Gc hZdeg_Gcc hv₀Z hv₀_Gc
      refine Or.inr ⟨C, D, hpart, hCD_le, fun {_} ↦ ?_⟩
      convert hmax using 2
      exact (compl_compl G).symm
    · push Not at hv₀_G hv₀_Gc
      have hdeg_sum₀ := degree_add_degree_compl G v₀
      have hn_eq : n = 2 * t₂ - 1 := by omega
      by_cases hG_hi : ∃ v : Fin n, t₂ ≤ G.degree v
      · obtain ⟨v_hi, hv_hi⟩ := hG_hi
        exact Or.inl (exists_isApproxExtremalPartition_of_center_symm hT ht₁ h500 hBip hcov
          hc₁ hc₂ hc_center hn_lo hn_hi hn_deg G hnoB hnoR hZcard hZdeg_G hZdeg_Gc
          (fun _ _ ↦ hn_eq) hv_hi)
      · by_cases hGc_hi : ∃ v : Fin n, t₂ ≤ Gᶜ.degree v
        · obtain ⟨v_hi, hv_hi⟩ := hGc_hi
          have hnoR' : ¬ (T ⊑ (Gᶜ)ᶜ) := by rwa [compl_compl]
          obtain ⟨C, D, hpart, hCD_le, hmax⟩ := exists_isApproxExtremalPartition_of_center_symm
            hT ht₁ h500 hBip hcov hc₁ hc₂ hc_center hn_lo hn_hi hn_deg Gᶜ hnoR hnoR'
            hZcard hZdeg_Gc hZdeg_Gcc (fun _ _ ↦ hn_eq) hv_hi
          refine Or.inr ⟨C, D, hpart, hCD_le, fun {_} ↦ ?_⟩
          convert hmax using 2
          exact (compl_compl G).symm
        · push Not at hG_hi hGc_hi
          refine exists_isApproxExtremalPartition_of_center_of_regular hT ht₁ h500 hBip hcov
            hc₁ hc₂ hc_center hn_eq hn_deg G hnoB hnoR (fun v ↦ ?_) v₀
          have h1 := hG_hi v; have h2 := hGc_hi v; have h3 := degree_add_degree_compl G v
          omega

end Main

end Papers.arxiv_2606_11410
