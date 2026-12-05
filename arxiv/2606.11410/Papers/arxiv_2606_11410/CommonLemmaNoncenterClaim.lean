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
# Approximate Extremal Partition for Non-Centered Unbalanced Trees

Formalization of **Case 2** (`lines 373–441`, including **Claim 3.5** at `lines 377–395`) of
Lemma `\label{commonlem}` in Shagnik Das, Bruce Reed, and Jozef Skokan,
*On Balance, To What Degree is Burr's Conjecture True?* (`arXiv:2606.11410`).

## Main declarations

- `exists_isApproxExtremalPartition_of_no_center`: if `T` is a `(t₁, t₂)`-tree (`1 ≤ t₁`,
  `500 * t₁ ≤ t₂`) with no center in `I₁`, `2 * t₂ - 1 ≤ n ≤ 2.01 * t₂`, and neither `G` nor
  `Gᶜ` contains a copy of `T`, then either `G` or `Gᶜ` admits an approximate extremal
  partition `(C, D)` at parameter `t₁` with `C.card ≤ D.card`.

## Source correspondence

- `RamseyUnbalancedTrees.tex`:
  - Claim 3.5 (`lines 377–395`): existence of a vertex `v ∉ Z` with few common
    `(Gᶜ, G)`-neighbors via ordered pair-partner embedding and `exists_extend_tree_copy_of_hall`.
  - Case 2 partition & centripetal component-splitting (`lines 397–441`):
    `exists_isApproxExtremalPartition_of_no_center`.

## Formalization Notes

None.
-/

@[expose] public section

open scoped Finset

namespace Papers.arxiv_2606_11410

open SimpleGraph

/-! ### 1. Induced-Degree and Double-Counting Helpers -/

section GraphHelpers

private def copyCast {W V : Type*} {T : SimpleGraph W} {G : SimpleGraph V}
    {A B : Set W} (hAB : A = B) (φ : (T.induce A).Copy G) : (T.induce B).Copy G := by
  subst hAB; exact φ

private lemma copyCast_apply {W V : Type*} {T : SimpleGraph W} {G : SimpleGraph V}
    {A B : Set W} (hAB : A = B) (φ : (T.induce A).Copy G) (x : B) :
    copyCast hAB φ x = φ ⟨x.1, hAB ▸ x.2⟩ := by subst hAB; rfl

private lemma degree_induce_compl_eq {n : ℕ} (H : SimpleGraph (Fin n)) [DecidableRel H.Adj]
    (Z : Finset (Fin n)) {u : Fin n} (hu : u ∉ Z) :
    (H.induce ((Zᶜ : Finset (Fin n)) : Set (Fin n))).degree
      ⟨u, Finset.mem_coe.mpr (Finset.mem_compl.mpr hu)⟩ = (H.neighborFinset u \ Z).card := by
  classical
  let H' := H.induce ((Zᶜ : Finset (Fin n)) : Set (Fin n))
  rw [← H'.card_neighborFinset_eq_degree]
  refine Finset.card_bij (fun x _ ↦ x.1) (fun x hx ↦ Finset.mem_sdiff.mpr
    ⟨(H.mem_neighborFinset u x.1).mpr ((H'.mem_neighborFinset _ x).mp hx),
      Finset.mem_compl.mp (Finset.mem_coe.mp x.2)⟩)
    (fun _ _ _ _ h ↦ Subtype.ext h) fun y hy ↦ ?_
  obtain ⟨hyH, hyZ⟩ := Finset.mem_sdiff.mp hy
  exact ⟨⟨y, Finset.mem_coe.mpr (Finset.mem_compl.mpr hyZ)⟩,
    (H'.mem_neighborFinset _ _).mpr ((H.mem_neighborFinset u y).mp hyH), rfl⟩

/-- Partitioning `X.erase x` into `H`-neighbors and `Hᶜ`-neighbors of `x` in `X`. -/
lemma card_subset_le_neighborFinset_add_compl {n : ℕ} (H : SimpleGraph (Fin n))
    [DecidableRel H.Adj] [DecidableRel Hᶜ.Adj] (X : Finset (Fin n)) (x : Fin n) :
    (X.erase x).card ≤ (H.neighborFinset x ∩ X).card + (Hᶜ.neighborFinset x ∩ X).card := by
  refine (Finset.card_le_card fun z hz ↦ ?_).trans (Finset.card_union_le _ _)
  obtain ⟨hzx, hzX⟩ := Finset.mem_erase.mp hz
  by_cases hadj : H.Adj x z
  · exact Finset.mem_union_left _
      (Finset.mem_inter.mpr ⟨(H.mem_neighborFinset x z).mpr hadj, hzX⟩)
  · exact Finset.mem_union_right _
      (Finset.mem_inter.mpr ⟨(Hᶜ.mem_neighborFinset x z).mpr ⟨hzx.symm, hadj⟩, hzX⟩)

private lemma card_sdiff_le_of_inter_le {n : ℕ} (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] [DecidableRel Gᶜ.Adj]
    (Z : Finset (Fin n)) {t₁ : ℕ} {v y : Fin n}
    (hy_deg : (n : ℝ) / 2 - 6 * (t₁ : ℝ) + 2 ≤ ((Gᶜ.neighborFinset y \ Z).card : ℝ))
    (hv_deg : ((Gᶜ.neighborFinset v \ Z).card : ℝ) ≤ (n : ℝ) / 2 + 2 * (t₁ : ℝ))
    (hyv : (Gᶜ.neighborFinset y ∩ G.neighborFinset v).card ≤ 7 * t₁) :
    (G.neighborFinset y ∩ (Gᶜ.neighborFinset v \ Z)).card ≤ 15 * t₁ := by
  have hsub1 : Gᶜ.neighborFinset y \ Z ⊆
      insert v ((Gᶜ.neighborFinset y ∩ (Gᶜ.neighborFinset v \ Z)) ∪
        (Gᶜ.neighborFinset y ∩ G.neighborFinset v)) := fun w hw ↦ by
    obtain ⟨hwy, hwZ⟩ := Finset.mem_sdiff.mp hw
    by_cases hwv : w = v
    · exact Finset.mem_insert.mpr (Or.inl hwv)
    · refine Finset.mem_insert_of_mem ?_
      by_cases hadj : G.Adj v w
      · exact Finset.mem_union_right _
          (Finset.mem_inter.mpr ⟨hwy, (G.mem_neighborFinset v w).mpr hadj⟩)
      · exact Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨hwy,
          Finset.mem_sdiff.mpr ⟨(Gᶜ.mem_neighborFinset v w).mpr ⟨Ne.symm hwv, hadj⟩, hwZ⟩⟩)
  have hcard1 : (Gᶜ.neighborFinset y \ Z).card ≤ 1 +
      (Gᶜ.neighborFinset y ∩ (Gᶜ.neighborFinset v \ Z)).card +
        (Gᶜ.neighborFinset y ∩ G.neighborFinset v).card := by
    have := Finset.card_le_card hsub1; have := Finset.card_insert_le v
      ((Gᶜ.neighborFinset y ∩ (Gᶜ.neighborFinset v \ Z)) ∪
        (Gᶜ.neighborFinset y ∩ G.neighborFinset v))
    have := Finset.card_union_le (Gᶜ.neighborFinset y ∩ (Gᶜ.neighborFinset v \ Z))
      (Gᶜ.neighborFinset y ∩ G.neighborFinset v); omega
  have hdisj : Disjoint (Gᶜ.neighborFinset y ∩ (Gᶜ.neighborFinset v \ Z))
      (G.neighborFinset y ∩ (Gᶜ.neighborFinset v \ Z)) :=
    Finset.disjoint_left.mpr fun w h1 h2 ↦ ((Gᶜ.mem_neighborFinset y w).mp
      (Finset.mem_inter.mp h1).1).2 ((G.mem_neighborFinset y w).mp (Finset.mem_inter.mp h2).1)
  have hcard2 : (Gᶜ.neighborFinset y ∩ (Gᶜ.neighborFinset v \ Z)).card +
      (G.neighborFinset y ∩ (Gᶜ.neighborFinset v \ Z)).card ≤ (Gᶜ.neighborFinset v \ Z).card :=
    (Finset.card_union_of_disjoint hdisj).symm ▸ Finset.card_le_card
      (Finset.union_subset Finset.inter_subset_right Finset.inter_subset_right)
  have h1r : ((Gᶜ.neighborFinset y \ Z).card : ℝ) ≤ 1 +
      ((Gᶜ.neighborFinset y ∩ (Gᶜ.neighborFinset v \ Z)).card : ℝ) +
      ((Gᶜ.neighborFinset y ∩ G.neighborFinset v).card : ℝ) := by exact_mod_cast hcard1
  have h2r : ((Gᶜ.neighborFinset y ∩ (Gᶜ.neighborFinset v \ Z)).card : ℝ) +
      ((G.neighborFinset y ∩ (Gᶜ.neighborFinset v \ Z)).card : ℝ) ≤
      ((Gᶜ.neighborFinset v \ Z).card : ℝ) := by exact_mod_cast hcard2
  have h3r : ((Gᶜ.neighborFinset y ∩ G.neighborFinset v).card : ℝ) ≤ 7 * (t₁ : ℝ) := by
    exact_mod_cast hyv
  exact_mod_cast (by linarith :
    ((G.neighborFinset y ∩ (Gᶜ.neighborFinset v \ Z)).card : ℝ) ≤ 15 * (t₁ : ℝ))

private lemma double_count_partition_dichotomy {n : ℕ} (H₁ H₂ : SimpleGraph (Fin n))
    [DecidableRel H₁.Adj] [DecidableRel H₂.Adj]
    (hcov : ∀ x y, x ≠ y → H₁.Adj x y ∨ H₂.Adj x y)
    {t₁ : ℕ} (ht₁ : 1 ≤ t₁) {A B : Finset (Fin n)}
    (hA : ∀ a ∈ A, (H₁.neighborFinset a ∩ B).card ≤ 8 * t₁)
    (hB : ∀ b ∈ B, (H₂.neighborFinset b ∩ A).card ≤ 15 * t₁) :
    A.card ≤ 20 * t₁ ∨ B.card ≤ 33 * t₁ := by
  by_contra hnot; push Not at hnot; obtain ⟨hA_gt, hB_gt⟩ := hnot
  have hcnt : ∀ (X Y : Finset (Fin n)), ∑ x ∈ X, (H₁.neighborFinset x ∩ Y).card =
      ∑ x ∈ X, ∑ y ∈ Y, if H₁.Adj x y then (1 : ℕ) else 0 := fun X Y ↦
    Finset.sum_congr rfl fun x _ ↦ by
      rw [Finset.inter_comm, ← Finset.filter_mem_eq_inter, Finset.card_filter]
      exact Finset.sum_congr rfl fun y _ ↦ by simp [mem_neighborFinset]
  have hcomm :
      ∑ a ∈ A, (H₁.neighborFinset a ∩ B).card = ∑ b ∈ B, (H₁.neighborFinset b ∩ A).card := by
    rw [hcnt, hcnt, Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by simp [H₁.adj_comm]
  have hupper : ∑ a ∈ A, (H₁.neighborFinset a ∩ B).card ≤ A.card * (8 * t₁) :=
    (Finset.sum_le_sum hA).trans (by simp)
  have hlower :
      B.card * (A.card - (15 * t₁ + 1)) ≤ ∑ b ∈ B, (H₁.neighborFinset b ∩ A).card := by
    have heach :
        ∀ b ∈ B, A.card - (15 * t₁ + 1) ≤ (H₁.neighborFinset b ∩ A).card := fun b hb ↦ by
      have := Finset.pred_card_le_card_erase (s := A) (a := b)
      have hsub : A.erase b ⊆ (H₁.neighborFinset b ∩ A) ∪ (H₂.neighborFinset b ∩ A) := fun z hz ↦ by
        obtain ⟨hzb, hzA⟩ := Finset.mem_erase.mp hz
        exact (hcov b z hzb.symm).elim
          (fun h1 ↦ Finset.mem_union_left _
            (Finset.mem_inter.mpr ⟨(H₁.mem_neighborFinset b z).mpr h1, hzA⟩))
          (fun h2 ↦ Finset.mem_union_right _
            (Finset.mem_inter.mpr ⟨(H₂.mem_neighborFinset b z).mpr h2, hzA⟩))
      have := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
      have := hB b hb; omega
    exact (by simp : B.card * (A.card - (15 * t₁ + 1)) =
      ∑ _b ∈ B, (A.card - (15 * t₁ + 1))).trans_le (Finset.sum_le_sum heach)
  have hmul : B.card * (A.card - (15 * t₁ + 1)) ≤ A.card * (8 * t₁) := by omega
  have hA_sub : A.card - (15 * t₁ + 1) + (15 * t₁ + 1) = A.card := by omega
  nlinarith

private lemma sqrt_mul_le_of_sq_le {x c : ℝ} (hc : 0 ≤ c) (hsq : x ≤ c ^ 2) : Real.sqrt x ≤ c :=
  Real.sqrt_le_iff.mpr ⟨hc, hsq⟩

end GraphHelpers

/-! ### 2. Claim 3.5: Finding a Vertex with Few Common `(Gᶜ, G)`-Neighbors -/

section Claim35

/-- Vertices `u` having strictly more than `3 * t₁` common neighbors in `Gᶜ` (from `u`) and `G`
(from `v`). -/
def commonComplAdjFinset {n : ℕ} (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] [DecidableRel Gᶜ.Adj] (t₁ : ℕ) (v : Fin n) : Finset (Fin n) :=
  Finset.univ.filter fun u : Fin n ↦ 3 * t₁ < (Gᶜ.neighborFinset u ∩ G.neighborFinset v).card

/-- Existence of a vertex `v ∉ Z` with fewer than `n / 2 + 8 * t₁` vertices `u` having more
than `3 * t₁` common `(Gᶜ, G)`-neighbors with `v`. -/
lemma exists_claim35_vertex {W : Type*} [Finite W] {T : SimpleGraph W}
    {t₁ t₂ n : ℕ} (hT : IsUnbalancedTree T t₁ t₂) (ht₁ : 1 ≤ t₁) (h500 : 500 * t₁ ≤ t₂)
    {I₁ I₂ : Set W} (hBip : T.IsBipartiteWith I₁ I₂) (hcov : I₁ ∪ I₂ = Set.univ)
    (hc₁ : I₁.ncard = t₁) (hc₂ : I₂.ncard = t₂)
    (hno_center : ∀ c : W, ¬ IsTreeCenter T I₂ t₂ c)
    (hn_lo : 2 * t₂ - 1 ≤ n)
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] [DecidableRel Gᶜ.Adj]
    (hnoR : ¬ (T ⊑ Gᶜ))
    {Z : Finset (Fin n)} (hZcard : Z.card ≤ 4 * t₁ - 2)
    (hZdeg : ∀ v : ((Zᶜ : Finset (Fin n)) : Set (Fin n)),
      (n : ℝ) / 2 - 6 * (t₁ : ℝ) + 2 ≤
        ((Gᶜ.induce ((Zᶜ : Finset (Fin n)) : Set (Fin n))).degree v : ℝ))
    (hZdeg_full : ∀ v ∉ Z, (n : ℝ) / 2 - 2 * (t₁ : ℝ) ≤ (Gᶜ.degree v : ℝ)) :
    ∃ v ∈ (Zᶜ : Finset (Fin n)),
      ((commonComplAdjFinset G t₁ v).card : ℝ) < (n : ℝ) / 2 + 8 * (t₁ : ℝ) := by
  classical
  by_contra hnone; push Not at hnone
  obtain ⟨s, hanti⟩ := exists_antitone_part₁_equiv T I₁ I₂ hc₁
  let L₂ := treeLeavesInPart₂ T I₂; let R : Set W := (L₂ᶜ : Set W)
  have hI₁_sub : I₁ ⊆ R := fun w hw hwL ↦
    Set.disjoint_left.mp hBip.disjoint hw (Set.inter_subset_right hwL)
  have hR_card : R.ncard ≤ 2 * t₁ - 1 :=
    ncard_compl_treeLeavesInPart₂_le hT.isTree hBip hcov hc₁ hc₂ ht₁ hT.pos_right
  let w₀ : W := (s ⟨0, ht₁⟩).1; have hw₀R : w₀ ∈ R := hI₁_sub (s ⟨0, ht₁⟩).2
  have hS₀_tree : (T.induce ({w₀} : Set W)).IsTree := by
    have : Unique ({w₀} : Set W) := ⟨⟨⟨w₀, rfl⟩⟩, fun x ↦ Subtype.ext x.2⟩
    exact ⟨⟨fun x y ↦ Subsingleton.elim x y ▸ Reachable.refl x⟩, hT.isTree.isAcyclic.induce _⟩
  have hR_tree : (T.induce R).IsTree :=
    IsTree.induce_compl_of_subset_leafSet hT.isTree
      (treeLeavesInPart₂_subset_leafSet T I₂) ⟨w₀, hw₀R⟩
  obtain ⟨S, hS0_eq, hSm_eq, _, hSk_step⟩ :=
    IsTree.exists_subtree_growth_chain hT.isTree
      hS₀_tree hR_tree (Set.singleton_subset_iff.mpr hw₀R)
  have hSk_sub : ∀ k ≤ R.ncard - ({w₀} : Set W).ncard, S k ⊆ R := fun k hk ↦ by
    induction hn : R.ncard - ({w₀} : Set W).ncard - k generalizing k with
    | zero => rw [show k = R.ncard - ({w₀} : Set W).ncard by omega, hSm_eq]
    | succ d ih => exact (hSk_step k (by omega)).1.trans (ih (k + 1) (by omega) (by omega))
  have hSk_card :
      ∀ k ≤ R.ncard - ({w₀} : Set W).ncard, (S k).ncard ≤ 2 * t₁ - 1 := fun k hk ↦
    (Set.ncard_le_ncard (hSk_sub k hk) (Set.toFinite R)).trans hR_card
  obtain ⟨v₀, hv₀⟩ : (Zᶜ : Finset (Fin n)).Nonempty := by
    rw [← Finset.card_pos, Finset.card_compl, Fintype.card_fin]; omega
  let V' := ((Zᶜ : Finset (Fin n)) : Set (Fin n)); let G' := Gᶜ.induce V'
  have hdeg_lo :
      ∀ u : V', n + 4 ≤ 2 * (Gᶜ.neighborFinset u.1 \ Z).card + 12 * t₁ := fun u ↦ by
    have hr := hZdeg u
    rw [degree_induce_compl_eq Gᶜ Z (Finset.mem_compl.mp (Finset.mem_coe.mp u.2))] at hr
    have : (n : ℤ) + 4 ≤ 2 * (((Gᶜ.neighborFinset u.1 \ Z).card : ℤ) + 6 * (t₁ : ℤ)) := by
      exact_mod_cast (by linarith :
        (n : ℝ) + 4 ≤ 2 * (((Gᶜ.neighborFinset u.1 \ Z).card : ℝ) + 6 * (t₁ : ℝ)))
    omega
  have hbad_lo :
      ∀ v : V', n + 16 * t₁ ≤ 2 * (commonComplAdjFinset G t₁ v.1).card := fun v ↦ by
    have hr := hnone v.1 v.2
    exact_mod_cast (by linarith :
      (n : ℝ) + 16 * (t₁ : ℝ) ≤ 2 * ((commonComplAdjFinset G t₁ v.1).card : ℝ))
  let isBadPair (u v : Fin n) : Prop :=
    v ∈ commonComplAdjFinset G t₁ u ∨ u ∈ commonComplAdjFinset G t₁ v
  have hchain : ∀ k (hk : k ≤ R.ncard - ({w₀} : Set W).ncard),
      ∃ φ : (T.induce (S k)).Copy G', ∀ i : ℕ, ∀ hi : 2 * i + 1 < t₁,
        ∀ ha : (s ⟨2 * i, by omega⟩).1 ∈ S k, ∀ hb : (s ⟨2 * i + 1, hi⟩).1 ∈ S k,
        isBadPair
          (φ ⟨(s ⟨2 * i, by omega⟩).1, ha⟩).1 (φ ⟨(s ⟨2 * i + 1, hi⟩).1, hb⟩).1 := by
    intro k; induction k with
    | zero =>
      intro _
      refine ⟨copyCast hS0_eq.symm
        ⟨⟨fun _ ↦ ⟨v₀, Finset.mem_coe.mpr hv₀⟩, fun {x y} hxy ↦ by
          have hxy' : T.Adj x.1 y.1 := hxy
          rw [x.2, y.2] at hxy'; exact False.elim (T.loopless.irrefl w₀ hxy')⟩,
          fun x y _ ↦ Subtype.ext (x.2.trans y.2.symm)⟩, fun i hi ha hb ↦ False.elim ?_⟩
      have hidx := s.injective (Subtype.ext ((Set.mem_singleton_iff.mp (hS0_eq ▸ ha)).trans
        (Set.mem_singleton_iff.mp (hS0_eq ▸ hb)).symm))
      simp only [Fin.mk.injEq] at hidx; omega
    | succ k ih =>
      intro hk; have hklt : k < R.ncard - ({w₀} : Set W).ncard := by omega
      obtain ⟨φ, hφ_pair⟩ := ih hklt.le
      obtain ⟨_, w, hw_not, hSk1_eq, p, ⟨hpS, hpw⟩, hp_uniq⟩ := hSk_step k hklt
      have := Fintype.ofFinite (S k)
      let used : Finset V' := Finset.univ.image φ
      have hused_card : used.card ≤ 2 * t₁ - 1 := by
        have h2 : Fintype.card (S k) = (S k).ncard := by
          rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq]
        exact (Finset.card_image_le.trans_eq (Finset.card_univ.trans h2)).trans (hSk_card k hklt.le)
      let nbr : Finset V' := G'.neighborFinset (φ ⟨p, hpS⟩)
      have hnbr_lo : n + 4 ≤ 2 * nbr.card + 12 * t₁ := by
        have := hdeg_lo (φ ⟨p, hpS⟩)
        have : nbr.card = (Gᶜ.neighborFinset (φ ⟨p, hpS⟩).1 \ Z).card := by
          rw [SimpleGraph.card_neighborFinset_eq_degree, degree_induce_compl_eq Gᶜ Z
            (Finset.mem_compl.mp (Finset.mem_coe.mp (φ ⟨p, hpS⟩).2))]
        omega
      have hpick : ∃ y : V', y ∈ nbr ∧ y ∉ used ∧
          ∀ i : ℕ, ∀ hi : 2 * i + 1 < t₁,
            ∀ ha : (s ⟨2 * i, by omega⟩).1 ∈ insert w (S k),
            ∀ hb : (s ⟨2 * i + 1, hi⟩).1 ∈ insert w (S k),
            let f : ↥(insert w (S k)) → V' := fun x ↦ if hx : x.1 ∈ S k then φ ⟨x.1, hx⟩ else y
            isBadPair (f ⟨(s ⟨2 * i, by omega⟩).1, ha⟩).1
              (f ⟨(s ⟨2 * i + 1, hi⟩).1, hb⟩).1 := by
        by_cases hpartner : ∃ i : ℕ, ∃ hi : 2 * i + 1 < t₁,
            (w = (s ⟨2 * i + 1, hi⟩).1 ∧ (s ⟨2 * i, by omega⟩).1 ∈ S k) ∨
            (w = (s ⟨2 * i, by omega⟩).1 ∧ (s ⟨2 * i + 1, hi⟩).1 ∈ S k)
        · obtain ⟨i₀, hi₀, hcase⟩ := hpartner
          obtain ⟨partner, hpartner_eq⟩ : ∃ q : S k,
              (w = (s ⟨2 * i₀ + 1, hi₀⟩).1 ∧ q.1 = (s ⟨2 * i₀, by omega⟩).1) ∨
              (w = (s ⟨2 * i₀, by omega⟩).1 ∧ q.1 = (s ⟨2 * i₀ + 1, hi₀⟩).1) := hcase.elim
            (fun ⟨hw1, ha⟩ ↦ ⟨⟨(s ⟨2 * i₀, by omega⟩).1, ha⟩, Or.inl ⟨hw1, rfl⟩⟩)
            fun ⟨hw0, hb⟩ ↦ ⟨⟨(s ⟨2 * i₀ + 1, hi₀⟩).1, hb⟩, Or.inr ⟨hw0, rfl⟩⟩
          let BadG' : Finset V' := Finset.univ.filter fun z : V' ↦
            z.1 ∈ commonComplAdjFinset G t₁ (φ partner).1
          have hBadG'_card : (commonComplAdjFinset G t₁ (φ partner).1).card ≤
              BadG'.card + Z.card := by
            have hsub : commonComplAdjFinset G t₁ (φ partner).1 ⊆
                BadG'.image Subtype.val ∪ Z := fun z hz ↦ by
              by_cases hzZ : z ∈ Z
              · exact Finset.mem_union.mpr (Or.inr hzZ)
              · refine Finset.mem_union.mpr (Or.inl (Finset.mem_image.mpr ?_))
                exact ⟨⟨z, Finset.mem_coe.mpr (Finset.mem_compl.mpr hzZ)⟩,
                  Finset.mem_filter.mpr ⟨Finset.mem_univ _, hz⟩, rfl⟩
            exact (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans
              (Nat.add_le_add_right Finset.card_image_le _))
          have hunion_le : (nbr ∪ BadG').card ≤ n - Z.card := by
            dsimp only [V']
            calc (nbr ∪ BadG').card ≤ (Finset.univ : Finset (Zᶜ : Finset (Fin n))).card :=
                  Finset.card_le_univ _
              _ = n - Z.card := by
                  rw [Finset.card_univ, Fintype.card_coe, Finset.card_compl, Fintype.card_fin]
          have hinter_gt : 2 * t₁ - 1 < (nbr ∩ BadG').card := by
            have := Finset.card_union_add_card_inter nbr BadG'
            have := hbad_lo (φ partner); omega
          obtain ⟨y, hy_inter, hy_not_used⟩ := Finset.not_subset.mp fun hsub :
              nbr ∩ BadG' ⊆ used ↦ by have := Finset.card_le_card hsub; omega
          obtain ⟨hy_nbr, hy_bad⟩ := Finset.mem_inter.mp hy_inter
          have hy_bad' : y.1 ∈ commonComplAdjFinset G t₁ (φ partner).1 :=
            (Finset.mem_filter.mp hy_bad).2
          have hstep_new : ∀ {a b : Fin t₁}, (s a).1 ∈ S k → (s b).1 ∉ S k →
              (s b).1 ∈ insert w (S k) →
              (∃ i : ℕ,
                (a.1 = 2 * i ∧ b.1 = 2 * i + 1) ∨ (a.1 = 2 * i + 1 ∧ b.1 = 2 * i)) →
              (if hx : (s b).1 ∈ S k then φ ⟨(s b).1, hx⟩ else y).1 ∈
                commonComplAdjFinset G t₁
                  (if hx : (s a).1 ∈ S k then φ ⟨(s a).1, hx⟩ else y).1 := by
            intro a b haS hbS hb_ins ⟨i, hab⟩
            have hbw : (s b).1 = w := (Set.mem_insert_iff.mp hb_ins).resolve_right hbS
            have hpa : (⟨(s a).1, haS⟩ : S k) = partner := by
              rcases hpartner_eq with ⟨hw1, hq⟩ | ⟨hw0, hq⟩
              · have hidx := congrArg Fin.val (s.injective (Subtype.ext (hbw.trans hw1)))
                simp only at hidx
                exact Subtype.ext (hq ▸ congrArg (fun j : Fin t₁ ↦ (s j).1)
                  (Fin.ext (by simp only; omega)))
              · have hidx := congrArg Fin.val (s.injective (Subtype.ext (hbw.trans hw0)))
                simp only at hidx
                exact Subtype.ext (hq ▸ congrArg (fun j : Fin t₁ ↦ (s j).1)
                  (Fin.ext (by simp only; omega)))
            simp only [haS, hbS, ↓reduceDIte]; rw [hpa]; exact hy_bad'
          refine ⟨y, hy_nbr, hy_not_used, fun i hi ha hb ↦ ?_⟩; dsimp only
          by_cases haS : (s ⟨2 * i, by omega⟩).1 ∈ S k <;>
            by_cases hbS : (s ⟨2 * i + 1, hi⟩).1 ∈ S k
          · simp only [haS, hbS, ↓reduceDIte]; exact hφ_pair i hi haS hbS
          · exact Or.inl (hstep_new haS hbS hb ⟨i, Or.inl ⟨rfl, rfl⟩⟩)
          · exact Or.inr (hstep_new hbS haS ha ⟨i, Or.inr ⟨rfl, rfl⟩⟩)
          · have hidx := s.injective (Subtype.ext
              (((Set.mem_insert_iff.mp ha).resolve_right haS).trans
                ((Set.mem_insert_iff.mp hb).resolve_right hbS).symm)); simp at hidx
        · obtain ⟨y, hy_nbr, hy_not_used⟩ := Finset.not_subset.mp fun hsub : nbr ⊆ used ↦ by
            have := Finset.card_le_card hsub; omega
          refine ⟨y, hy_nbr, hy_not_used, fun i hi ha hb ↦ ?_⟩; dsimp only
          obtain ⟨haS, hbS⟩ :
              (s ⟨2 * i, by omega⟩).1 ∈ S k ∧ (s ⟨2 * i + 1, hi⟩).1 ∈ S k := by
            rcases Set.mem_insert_iff.mp ha with haw | haS <;>
              rcases Set.mem_insert_iff.mp hb with hbw | hbS
            · have hidx := s.injective (Subtype.ext (haw.trans hbw.symm)); simp at hidx
            · exact False.elim (hpartner ⟨i, hi, Or.inr ⟨haw.symm, hbS⟩⟩)
            · exact False.elim (hpartner ⟨i, hi, Or.inl ⟨hbw.symm, haS⟩⟩)
            · exact ⟨haS, hbS⟩
          simp only [haS, hbS, ↓reduceDIte]; exact hφ_pair i hi haS hbS
      obtain ⟨y, hy_nbr, hy_not_used, hy_pair⟩ := hpick
      obtain ⟨ψ, hψ_ext, hψ_w⟩ := Copy.exists_extend_insert hw_not hpS
        (fun q hq hqw ↦ hp_uniq q ⟨hq, hqw⟩) φ
        (fun ⟨x, hx⟩ ↦ hy_not_used (Finset.mem_image.mpr ⟨x, Finset.mem_univ x, hx⟩))
        ((G'.mem_neighborFinset _ _).mp hy_nbr)
      refine ⟨copyCast hSk1_eq.symm ψ, fun i hi ha hb ↦ ?_⟩
      have hval : ∀ x : ↥(insert w (S k)),
          copyCast hSk1_eq.symm ψ ⟨x.1, hSk1_eq.symm ▸ x.2⟩ =
          if hx : x.1 ∈ S k then φ ⟨x.1, hx⟩ else y := fun x ↦ by
        rw [copyCast_apply]
        by_cases hx : x.1 ∈ S k
        · simp only [hx, ↓reduceDIte]; exact hψ_ext ⟨x.1, hx⟩
        · simp only [hx, ↓reduceDIte]
          rw [show x = ⟨w, Set.mem_insert w (S k)⟩ from
            Subtype.ext ((Set.mem_insert_iff.mp x.2).resolve_right hx)]; exact hψ_w
      have ha' : (s ⟨2 * i, by omega⟩).1 ∈ insert w (S k) := hSk1_eq ▸ ha
      have hb' : (s ⟨2 * i + 1, hi⟩).1 ∈ insert w (S k) := hSk1_eq ▸ hb
      have hres := hy_pair i hi ha' hb'; dsimp only at hres
      rwa [← hval ⟨(s ⟨2 * i, by omega⟩).1, ha'⟩, ← hval ⟨(s ⟨2 * i + 1, hi⟩).1, hb'⟩] at hres
  obtain ⟨φ_end, hφ_end⟩ := hchain (R.ncard - ({w₀} : Set W).ncard) le_rfl
  let φ_R : (T.induce R).Copy G' := copyCast hSm_eq φ_end
  let φ : (T.induce R).Copy Gᶜ :=
    ⟨(⟨Subtype.val, fun h ↦ h⟩ : G' →g Gᶜ).comp φ_R.toHom,
      Subtype.val_injective.comp φ_R.injective⟩
  have hφ_mem : ∀ x : R, φ x ∈ (Zᶜ : Finset (Fin n)) := fun x ↦ Finset.mem_coe.mp (φ_R x).2
  have hφ_pair : ∀ i : ℕ, ∀ hi : 2 * i + 1 < t₁,
      isBadPair (φ ⟨(s ⟨2 * i, by omega⟩).1, hI₁_sub (s ⟨2 * i, by omega⟩).2⟩)
        (φ ⟨(s ⟨2 * i + 1, hi⟩).1, hI₁_sub (s ⟨2 * i + 1, hi⟩).2⟩) := fun i hi ↦ by
    have h1 := hφ_end i hi (hSm_eq.symm ▸ hI₁_sub (s ⟨2 * i, by omega⟩).2)
      (hSm_eq.symm ▸ hI₁_sub (s ⟨2 * i + 1, hi⟩).2)
    have hcast : ∀ (w : W) (hwR : w ∈ R), φ ⟨w, hwR⟩ = (φ_end ⟨w, hSm_eq.symm ▸ hwR⟩).1 :=
      fun w hwR ↦ by change (φ_R ⟨w, hwR⟩).1 = _; dsimp only [φ_R]; rw [copyCast_apply]
    rwa [← hcast _ _, ← hcast _ _] at h1
  refine hnoR ⟨(exists_extend_tree_copy_of_hall hBip (by simp [L₂]) φ).mpr ?_ |>.choose⟩
  rintro ⟨L', hL'sub, ⟨ℓ₀, hℓ₀⟩, hlt⟩
  let U : Set (Fin n) := {v : Fin n | ∃ p : R, (∃ ℓ ∈ L', T.Adj ℓ p.1) ∧ Gᶜ.Adj (φ p) v}
  change U.ncard < L'.ncard + (φ ⁻¹' U).ncard at hlt
  let pUp : Fin t₁ → Prop := fun j ↦ ∃ ℓ ∈ L', T.Adj ℓ (s j).1
  let Up : Finset (Fin t₁) := @Finset.filter (Fin t₁) pUp (Classical.decPred pUp) Finset.univ
  have hL'_sum : (L'.ncard : ℝ) ≤
      ∑ j ∈ Up, ((T.neighborSet (s j).1 ∩ treeLeavesInPart₂ T I₂).ncard : ℝ) := by
    have := Fintype.ofFinite W
    let f : Fin t₁ → Finset W :=
      fun j ↦ (T.neighborSet (s j).1 ∩ treeLeavesInPart₂ T I₂).toFinset
    have hsub : L'.toFinset ⊆ Up.biUnion f := fun ℓ hℓ ↦ by
      have hℓL' : ℓ ∈ L' := Set.mem_toFinset.mp hℓ
      have hℓL₂ : ℓ ∈ treeLeavesInPart₂ T I₂ := hL'sub hℓL'
      let j := s.symm ⟨leafParent T ℓ, leafParent_mem_part₁ hBip hℓL₂.1 hℓL₂.2⟩
      have heq : (s j).1 = leafParent T ℓ := congrArg Subtype.val (s.apply_symm_apply _)
      refine Finset.mem_biUnion.mpr
        ⟨j, @Finset.mem_filter _ _ (Classical.decPred pUp) _ _ |>.mpr
        ⟨Finset.mem_univ _, ⟨ℓ, hℓL', by rw [heq]; exact adj_leafParent_of_isLeaf hℓL₂.1⟩⟩,
        Set.mem_toFinset.mpr ⟨by rw [heq]; exact (adj_leafParent_of_isLeaf hℓL₂.1).symm, hℓL₂⟩⟩
    have hL' : L'.ncard = L'.toFinset.card := Set.ncard_eq_toFinset_card' L'
    have hcard : L'.toFinset.card ≤
        ∑ j ∈ Up, (T.neighborSet (s j).1 ∩ treeLeavesInPart₂ T I₂).ncard :=
      (Finset.card_le_card hsub).trans (Finset.card_biUnion_le.trans
        (Finset.sum_le_sum fun j _ ↦ (Set.ncard_eq_toFinset_card' _).ge))
    exact_mod_cast hL'.trans_le hcard
  have hpre_le : (φ ⁻¹' U).ncard ≤ R.ncard := by
    simpa [Nat.card_coe_set_eq] using
      Set.ncard_le_ncard (Set.subset_univ (φ ⁻¹' U)) (Set.toFinite _)
  by_cases hboth : ∃ i : ℕ, ∃ hi : 2 * i + 1 < t₁,
      (⟨2 * i, by omega⟩ : Fin t₁) ∈ Up ∧ (⟨2 * i + 1, hi⟩ : Fin t₁) ∈ Up
  · obtain ⟨i, hi, haUp, hbUp⟩ := hboth
    have ha_adj : pUp ⟨2 * i, by omega⟩ :=
      (@Finset.mem_filter _ _ (Classical.decPred pUp) _ _ |>.mp haUp).2
    have hb_adj : pUp ⟨2 * i + 1, hi⟩ :=
      (@Finset.mem_filter _ _ (Classical.decPred pUp) _ _ |>.mp hbUp).2
    let pa : R := ⟨(s ⟨2 * i, by omega⟩).1, hI₁_sub (s ⟨2 * i, by omega⟩).2⟩
    let pb : R := ⟨(s ⟨2 * i + 1, hi⟩).1, hI₁_sub (s ⟨2 * i + 1, hi⟩).2⟩
    have hU_ge : ∀ x y : R, (∃ ℓ ∈ L', T.Adj ℓ x.1) → (∃ ℓ ∈ L', T.Adj ℓ y.1) →
        φ y ∈ commonComplAdjFinset G t₁ (φ x) → t₁ + t₂ + 1 ≤ U.ncard := fun x y hx hy hbad ↦ by
      have hsub : ((Gᶜ.neighborFinset (φ x) ∪
          (Gᶜ.neighborFinset (φ y) ∩ G.neighborFinset (φ x)) : Finset (Fin n)) :
          Set (Fin n)) ⊆ U := fun z hz ↦
        (Finset.mem_union.mp (Finset.mem_coe.mp hz)).elim
          (fun h1 ↦ ⟨x, hx, (Gᶜ.mem_neighborFinset _ _).mp h1⟩)
          fun h2 ↦ ⟨y, hy, (Gᶜ.mem_neighborFinset _ _).mp (Finset.mem_inter.mp h2).1⟩
      have hdisj : Disjoint (Gᶜ.neighborFinset (φ x))
          (Gᶜ.neighborFinset (φ y) ∩ G.neighborFinset (φ x)) :=
        Finset.disjoint_left.mpr fun z hz1 hz2 ↦ ((Gᶜ.mem_neighborFinset _ _).mp hz1).2
          ((G.mem_neighborFinset _ _).mp (Finset.mem_inter.mp hz2).2)
      have hdeg_x_real := hZdeg_full (φ x) (Finset.mem_compl.mp (hφ_mem x))
      have hdeg_x_nat : n ≤ 2 * (Gᶜ.neighborFinset (φ x)).card + 4 * t₁ := by
        rw [Gᶜ.card_neighborFinset_eq_degree]
        exact_mod_cast (by linarith : (n : ℝ) ≤ 2 * (Gᶜ.degree (φ x) : ℝ) + 4 * (t₁ : ℝ))
      have hbad_gt := (Finset.mem_filter.mp hbad).2
      have hcard_union : t₁ + t₂ + 1 ≤
          (Gᶜ.neighborFinset (φ x) ∪ (Gᶜ.neighborFinset (φ y) ∩ G.neighborFinset (φ x))).card := by
        rw [Finset.card_union_of_disjoint hdisj]; omega
      exact hcard_union.trans
        (Set.ncard_coe_finset _ ▸ Set.ncard_le_ncard hsub (Set.toFinite U))
    have hU_big : t₁ + t₂ + 1 ≤ U.ncard :=
      (hφ_pair i hi).elim (hU_ge pa pb ha_adj hb_adj) (hU_ge pb pa hb_adj ha_adj)
    have := Set.ncard_le_ncard hL'sub (Set.toFinite L₂)
    have : L₂.ncard + R.ncard = t₁ + t₂ := by
      rw [Set.ncard_add_ncard_compl L₂ (Set.toFinite _), hT.card_eq]
    have : U.ncard < L'.ncard + (φ ⁻¹' U).ncard := hlt; omega
  · push Not at hboth
    have hlt_23 := noncenter_leaf_pair_complement_lt hT ht₁ h500 hBip hcov hc₁ hc₂
      hno_center s hanti Up fun i hi ⟨ha, hb⟩ ↦ hboth i hi ha hb
    have hℓ₀L₂ : ℓ₀ ∈ treeLeavesInPart₂ T I₂ := hL'sub hℓ₀
    let p₀ : R := ⟨leafParent T ℓ₀, hI₁_sub (leafParent_mem_part₁ hBip hℓ₀L₂.1 hℓ₀L₂.2)⟩
    have hU_ge : (n : ℝ) / 2 - 6 * (t₁ : ℝ) + 2 ≤ (U.ncard : ℝ) := by
      have hsub :
          ((Gᶜ.neighborFinset (φ p₀) \ Z : Finset (Fin n)) : Set (Fin n)) ⊆ U := fun z hz ↦
        ⟨p₀, ⟨ℓ₀, hℓ₀, adj_leafParent_of_isLeaf hℓ₀L₂.1⟩,
          (Gᶜ.mem_neighborFinset _ _).mp (Finset.mem_sdiff.mp (Finset.mem_coe.mp hz)).1⟩
      have hdeg_p₀ := hZdeg ⟨φ p₀, Finset.mem_coe.mpr (hφ_mem p₀)⟩
      rw [degree_induce_compl_eq Gᶜ Z (Finset.mem_compl.mp (hφ_mem p₀))] at hdeg_p₀
      exact hdeg_p₀.trans (Nat.cast_le.mpr
        (Set.ncard_coe_finset _ ▸ Set.ncard_le_ncard hsub (Set.toFinite U)))
    have hn_real :
        2 * (t₂ : ℝ) ≤ (n : ℝ) + 1 := by exact_mod_cast (by omega : 2 * t₂ ≤ n + 1)
    have h500r : 500 * (t₁ : ℝ) ≤ (t₂ : ℝ) := by exact_mod_cast h500
    have hpre_r : ((φ ⁻¹' U).ncard : ℝ) ≤ 2 * (t₁ : ℝ) :=
      (Nat.cast_le.mpr (hpre_le.trans hR_card)).trans
        ((Nat.cast_le.mpr (Nat.sub_le (2 * t₁) 1)).trans_eq (by push_cast; ring))
    have hlt_r : (U.ncard : ℝ) < (L'.ncard : ℝ) + ((φ ⁻¹' U).ncard : ℝ) := by exact_mod_cast hlt
    linarith

end Claim35

/-! ### 3. Dense Bipartite Subgraph Extraction from Claim 3.5 (`lines 397–418`) -/

section PartitionFromClaim35

private lemma filter_bipartite_large_side {n t₁ t₂ : ℕ} (ht₁ : 1 ≤ t₁) (h500 : 500 * t₁ ≤ t₂)
    (hn_lo : 2 * t₂ - 1 ≤ n) (H : SimpleGraph (Fin n))
    [DecidableRel H.Adj] [DecidableRel Hᶜ.Adj]
    {A B : Finset (Fin n)} (hdisjAB : Disjoint A B)
    {c_a k_max : ℝ} (hc_a : 0 ≤ c_a) (hA_lo : (n : ℝ) / 2 - c_a * (t₁ : ℝ) ≤ (A.card : ℝ))
    (hB_lo : (n : ℝ) / 2 - 6 * (t₁ : ℝ) + 2 ≤ (B.card : ℝ))
    {d_max : ℕ} (hd_le : (d_max : ℝ) ≤ 15 * (t₁ : ℝ))
    (hA_max : ∀ a ∈ A, (H.neighborFinset a ∩ B).card ≤ d_max)
    {c_k : ℝ} (hc_pos : 0 < c_k) (hk_pos : 0 < k_max)
    (hk_sq : c_k ≤ k_max ^ 2 * 500)
    (hslack : c_a + 5 ≤ 500 * (1 / 4 - k_max)) (hk_q : 25 ≤ 500 * (1 / 4 - k_max))
    (hprod_lt : (A.card : ℝ) * (d_max : ℝ) < c_k * (t₁ : ℝ) * (t₂ : ℝ)) :
    ∃ B' : Finset (Fin n), Disjoint A B' ∧
      (3 / 4 : ℝ) * (t₂ : ℝ) + 4 * (t₁ : ℝ) ≤ (A.card : ℝ) ∧
      (3 / 4 : ℝ) * (t₂ : ℝ) + 4 * (t₁ : ℝ) ≤ (B'.card : ℝ) ∧
      (∀ x ∈ A,
        (3 / 4 : ℝ) * (t₂ : ℝ) + 4 * (t₁ : ℝ) ≤ ((Hᶜ.neighborFinset x ∩ B').card : ℝ)) ∧
      (∀ y ∈ B',
        (3 / 4 : ℝ) * (t₂ : ℝ) + 4 * (t₁ : ℝ) ≤ ((Hᶜ.neighborFinset y ∩ A).card : ℝ)) := by
  have ht₁r : (1 : ℝ) ≤ (t₁ : ℝ) := by exact_mod_cast ht₁
  have h500r : 500 * (t₁ : ℝ) ≤ (t₂ : ℝ) := by exact_mod_cast h500
  have ht₂r : (1 : ℝ) ≤ (t₂ : ℝ) := by linarith
  have hn_lor : 2 * (t₂ : ℝ) ≤ (n : ℝ) + 1 := by exact_mod_cast (by omega : 2 * t₂ ≤ n + 1)
  have hq_nonneg : 0 ≤ 1 / 4 - k_max := by linarith
  have hslack_t : (c_a + 5) * (t₁ : ℝ) ≤ (1 / 4 - k_max) * (t₂ : ℝ) := by nlinarith
  have hq_t : 25 * (t₁ : ℝ) ≤ (1 / 4 - k_max) * (t₂ : ℝ) := by nlinarith
  let K : ℝ := Real.sqrt (c_k * (t₁ : ℝ) * (t₂ : ℝ))
  have hK_pos : 0 < K := Real.sqrt_pos.mpr (by positivity)
  have hK_sq : K ^ 2 = c_k * (t₁ : ℝ) * (t₂ : ℝ) := Real.sq_sqrt (by positivity)
  have hK_le : K ≤ k_max * (t₂ : ℝ) := by
    refine sqrt_mul_le_of_sq_le (by positivity) ?_
    calc c_k * (t₁ : ℝ) * (t₂ : ℝ)
        ≤ (k_max ^ 2 * 500) * ((t₂ : ℝ) / 500) * (t₂ : ℝ) := by gcongr; linarith
      _ = (k_max * (t₂ : ℝ)) ^ 2 := by ring
  have hsum_lt : ∑ a ∈ A, ((H.neighborFinset a ∩ B).card : ℝ) < K ^ 2 := by
    have h1 : ∑ a ∈ A, ((H.neighborFinset a ∩ B).card : ℝ) ≤ ∑ _a ∈ A, (d_max : ℝ) :=
      Finset.sum_le_sum fun a ha ↦ by exact_mod_cast hA_max a ha
    have h2 : ∑ _a ∈ A, (d_max : ℝ) = (A.card : ℝ) * (d_max : ℝ) := by simp
    linarith
  obtain ⟨B', hB'sub, _, hB'deg⟩ := exists_bipartite_maxDeg_lt_right_filter H hK_pos hsum_lt
  have hB'card : (n : ℝ) / 2 - 6 * (t₁ : ℝ) + 2 - K ≤ (B'.card : ℝ) := by
    have : ((B.card - B'.card : ℕ) : ℝ) = (B.card : ℝ) - (B'.card : ℝ) :=
      Nat.cast_sub (Finset.card_le_card hB'sub)
    linarith
  have hpart_le : ∀ {X : Finset (Fin n)} {z : Fin n}, (∀ w ∈ X, z ≠ w) → (X.card : ℝ) ≤
      ((Hᶜ.neighborFinset z ∩ X).card : ℝ) + ((H.neighborFinset z ∩ X).card : ℝ) :=
    fun {X z} hne ↦ by
      have hsub : X ⊆ (Hᶜ.neighborFinset z ∩ X) ∪ (H.neighborFinset z ∩ X) := fun w hw ↦ by
        by_cases hadj : H.Adj z w
        · exact Finset.mem_union_right _
            (Finset.mem_inter.mpr ⟨(H.mem_neighborFinset z w).mpr hadj, hw⟩)
        · exact Finset.mem_union_left _
            (Finset.mem_inter.mpr ⟨(Hᶜ.mem_neighborFinset z w).mpr ⟨hne w hw, hadj⟩, hw⟩)
      exact_mod_cast (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
  refine ⟨B', hdisjAB.mono_right hB'sub, by linarith, by linarith, fun x hx ↦ ?_, fun y hy ↦ ?_⟩
  · have := hpart_le (fun y hy hxy ↦ Finset.disjoint_left.mp hdisjAB (hxy ▸ hx) (hB'sub hy))
    have : ((H.neighborFinset x ∩ B').card : ℝ) ≤ (d_max : ℝ) := Nat.cast_le.mpr
      ((Finset.card_le_card (Finset.inter_subset_inter_left hB'sub)).trans (hA_max x hx))
    linarith
  · have := hpart_le (fun x hx hyx ↦ Finset.disjoint_left.mp hdisjAB hx (hyx ▸ hB'sub hy))
    have := hB'deg y hy; linarith

/-- Existence of a dense bipartite subgraph in `G` or `Gᶜ` with parts of size at least
`(3 / 4) * t₂ + 4 * t₁` and minimum cross-degree at least `(3 / 4) * t₂ + 4 * t₁`. -/
abbrev HasDenseBipartiteSubgraph {n : ℕ} (G : SimpleGraph (Fin n)) (t₁ t₂ : ℕ) : Prop :=
  ∃ (H₁ : SimpleGraph (Fin n)) (_ : DecidableRel H₁.Adj),
    (H₁ = G ∨ H₁ = Gᶜ) ∧ ∃ C' D' : Finset (Fin n), Disjoint C' D' ∧
      (3 / 4 : ℝ) * (t₂ : ℝ) + 4 * (t₁ : ℝ) ≤ (C'.card : ℝ) ∧
      (3 / 4 : ℝ) * (t₂ : ℝ) + 4 * (t₁ : ℝ) ≤ (D'.card : ℝ) ∧
      (∀ x ∈ C',
        (3 / 4 : ℝ) * (t₂ : ℝ) + 4 * (t₁ : ℝ) ≤ ((H₁.neighborFinset x ∩ D').card : ℝ)) ∧
      (∀ y ∈ D',
        (3 / 4 : ℝ) * (t₂ : ℝ) + 4 * (t₁ : ℝ) ≤ ((H₁.neighborFinset y ∩ C').card : ℝ))

private lemma claim35_sparse_Y₁_branch {n t₁ t₂ : ℕ} (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] [DecidableRel Gᶜ.Adj] (ht₁ : 1 ≤ t₁) (h500 : 500 * t₁ ≤ t₂)
    (hn_lo : 2 * t₂ - 1 ≤ n) (hn_hi : (n : ℝ) ≤ (201 / 100 : ℝ) * (t₂ : ℝ))
    {Z Y Nᵥ Y₂ : Finset (Fin n)} {v : Fin n}
    (hYZ : ∀ x ∈ Y, x ∉ Z)
    (hNᵥ_eq : Nᵥ = Gᶜ.neighborFinset v) (hY₂_eq : Y₂ = Y \ Nᵥ)
    (hY₂_card : (n : ℝ) / 2 - 32 * (t₁ : ℝ) ≤ (Y₂.card : ℝ))
    (hv_Gc_lo : (n : ℝ) / 2 - 6 * (t₁ : ℝ) + 2 ≤ ((Gᶜ.neighborFinset v \ Z).card : ℝ))
    (hv_G_hi : ((G.neighborFinset v \ Z).card : ℝ) ≤ (n : ℝ) / 2 + 2 * (t₁ : ℝ))
    (hY₂_deg : ∀ a ∈ Y₂, (G.neighborFinset a ∩ (Nᵥ \ Z)).card ≤ 15 * t₁) :
    HasDenseBipartiteSubgraph G t₁ t₂ := by
  have ht₁r : (1 : ℝ) ≤ (t₁ : ℝ) := by exact_mod_cast ht₁
  have h500r : 500 * (t₁ : ℝ) ≤ (t₂ : ℝ) := by exact_mod_cast h500
  have hdisjAB : Disjoint Y₂ (Nᵥ \ Z) := Finset.disjoint_left.mpr fun x hxA hxB ↦
    (Finset.mem_sdiff.mp (hY₂_eq ▸ hxA)).2 (Finset.mem_sdiff.mp hxB).1
  have hA_le_t₂ : (Y₂.card : ℝ) ≤ (1011 / 1000 : ℝ) * (t₂ : ℝ) := by
    have hsub : Y₂ ⊆ insert v (G.neighborFinset v \ Z) := fun x hx ↦ by
      have hxY : x ∈ Y := (Finset.mem_sdiff.mp (hY₂_eq ▸ hx)).1
      by_cases hxv : x = v
      · exact Finset.mem_insert.mpr (Or.inl hxv)
      · refine Finset.mem_insert_of_mem
          (Finset.mem_sdiff.mpr ⟨(G.mem_neighborFinset v x).mpr ?_, hYZ x hxY⟩)
        by_contra hnot
        have hxN : x ∈ Nᵥ := hNᵥ_eq ▸ (Gᶜ.mem_neighborFinset v x).mpr ⟨Ne.symm hxv, hnot⟩
        exact (Finset.mem_sdiff.mp (hY₂_eq ▸ hx)).2 hxN
    have := Finset.card_le_card hsub
    have := Finset.card_insert_le v (G.neighborFinset v \ Z)
    have hcard_le : (Y₂.card : ℝ) ≤ 1 + ((G.neighborFinset v \ Z).card : ℝ) := by
      exact_mod_cast (by omega : Y₂.card ≤ 1 + (G.neighborFinset v \ Z).card)
    linarith
  have hprod1 :
      (Y₂.card : ℝ) * ((15 * t₁ : ℕ) : ℝ) < (152 / 10 : ℝ) * (t₁ : ℝ) * (t₂ : ℝ) := by
    rw [Nat.cast_mul, Nat.cast_ofNat]
    have ht₁_pos : (0 : ℝ) < (t₁ : ℝ) := by linarith
    have ht₂_pos : (0 : ℝ) < (t₂ : ℝ) := by linarith
    have : 0 < (t₁ : ℝ) * (t₂ : ℝ) := mul_pos ht₁_pos ht₂_pos
    nlinarith
  obtain ⟨B', hB'disj, hA', hB', hdegA, hdegB⟩ := filter_bipartite_large_side ht₁ h500 hn_lo G
    hdisjAB (by norm_num) hY₂_card (hNᵥ_eq ▸ hv_Gc_lo) (by norm_num) hY₂_deg
    (c_k := 152 / 10) (k_max := 175 / 1000) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) hprod1
  exact ⟨Gᶜ, inferInstance, Or.inr rfl, Y₂, B', hB'disj, hA', hB', hdegA, hdegB⟩

private lemma claim35_sparse_Y₂_branch {n t₁ t₂ : ℕ} (G : SimpleGraph (Fin n))
    [DecidableRel Gᶜ.Adj] (ht₁ : 1 ≤ t₁) (h500 : 500 * t₁ ≤ t₂)
    (hn_lo : 2 * t₂ - 1 ≤ n) (hn_hi : (n : ℝ) ≤ (201 / 100 : ℝ) * (t₂ : ℝ))
    {Z Y Nᵥ Y₁ : Finset (Fin n)} {v : Fin n}
    (hYZ : ∀ x ∈ Y, x ∉ Z)
    (hNᵥ_eq : Nᵥ = Gᶜ.neighborFinset v) (hY₁_eq : Y₁ = Y ∩ Nᵥ)
    (hZ_real : (Z.card : ℝ) ≤ 4 * (t₁ : ℝ) - 2)
    (hY₁_card : (n : ℝ) / 2 - 45 * (t₁ : ℝ) ≤ (Y₁.card : ℝ))
    (hv_Gc_hi : ((Gᶜ.neighborFinset v \ Z).card : ℝ) ≤ (n : ℝ) / 2 + 2 * (t₁ : ℝ))
    (hY₁_deg : ∀ a ∈ Y₁, (Gᶜ.neighborFinset a ∩ (Finset.univ \ Nᵥ)).card ≤ 8 * t₁) :
    HasDenseBipartiteSubgraph G t₁ t₂ := by
  classical
  have ht₁r : (1 : ℝ) ≤ (t₁ : ℝ) := by exact_mod_cast ht₁
  have h500r : 500 * (t₁ : ℝ) ≤ (t₂ : ℝ) := by exact_mod_cast h500
  have hNᵥZ : ((Nᵥ \ Z).card : ℝ) ≤ (n : ℝ) / 2 + 2 * (t₁ : ℝ) := hNᵥ_eq ▸ hv_Gc_hi
  have hNᵥ_le : (Nᵥ.card : ℝ) ≤ (n : ℝ) / 2 + 6 * (t₁ : ℝ) - 2 := by
    have := Finset.card_sdiff_add_card_inter Nᵥ Z
    have := Finset.card_le_card (Finset.inter_subset_right (s₁ := Nᵥ) (s₂ := Z))
    have : (Nᵥ.card : ℝ) ≤ ((Nᵥ \ Z).card : ℝ) + (Z.card : ℝ) := by
      exact_mod_cast (by omega : Nᵥ.card ≤ (Nᵥ \ Z).card + Z.card)
    linarith
  have hB_card : (n : ℝ) / 2 - 6 * (t₁ : ℝ) + 2 ≤ ((Finset.univ \ Nᵥ).card : ℝ) := by
    have : Nᵥ.card ≤ n := (Finset.card_le_univ Nᵥ).trans_eq (by simp)
    have : ((Finset.univ \ Nᵥ).card : ℝ) + (Nᵥ.card : ℝ) = (n : ℝ) := by
      exact_mod_cast (by rw [Finset.card_sdiff_of_subset (Finset.subset_univ Nᵥ),
        Finset.card_univ, Fintype.card_fin]; omega : (Finset.univ \ Nᵥ).card + Nᵥ.card = n)
    linarith
  have hdisjAB : Disjoint Y₁ (Finset.univ \ Nᵥ) :=
    Finset.disjoint_left.mpr fun x hxA hxB ↦
      (Finset.mem_sdiff.mp hxB).2 (Finset.mem_inter.mp (hY₁_eq ▸ hxA)).2
  have hA_le_t₂ : (Y₁.card : ℝ) ≤ (1009 / 1000 : ℝ) * (t₂ : ℝ) := by
    have hsub : Y₁ ⊆ Nᵥ \ Z := fun x hx ↦ Finset.mem_sdiff.mpr
      ⟨(Finset.mem_inter.mp (hY₁_eq ▸ hx)).2,
        hYZ x (Finset.mem_inter.mp (hY₁_eq ▸ hx)).1⟩
    have : (Y₁.card : ℝ) ≤ ((Nᵥ \ Z).card : ℝ) := Nat.cast_le.mpr (Finset.card_le_card hsub)
    linarith
  have hprod2 :
      (Y₁.card : ℝ) * ((8 * t₁ : ℕ) : ℝ) < (81 / 10 : ℝ) * (t₁ : ℝ) * (t₂ : ℝ) := by
    rw [Nat.cast_mul, Nat.cast_ofNat]
    have ht₁_pos : (0 : ℝ) < (t₁ : ℝ) := by linarith
    have ht₂_pos : (0 : ℝ) < (t₂ : ℝ) := by linarith
    have : 0 < (t₁ : ℝ) * (t₂ : ℝ) := mul_pos ht₁_pos ht₂_pos
    nlinarith
  obtain ⟨B', hB'disj, hA', hB', hdegA, hdegB⟩ := filter_bipartite_large_side ht₁ h500 hn_lo Gᶜ
    hdisjAB (by norm_num) hY₁_card hB_card (by push_cast; linarith) hY₁_deg
    (c_k := 81 / 10) (k_max := 128 / 1000) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) hprod2
  have hGcc_nbr : ∀ z : Fin n, (Gᶜ)ᶜ.neighborFinset z = G.neighborFinset z := fun z ↦ by
    ext w; simp [mem_neighborFinset]
  exact ⟨G, inferInstance, Or.inl rfl, Y₁, B', hB'disj, hA', hB',
    fun x hx ↦ by simpa [hGcc_nbr] using hdegA x hx,
    fun y hy ↦ by simpa [hGcc_nbr] using hdegB y hy⟩

private lemma claim35_Y_card_le {n t₁ t₂ : ℕ} (ht₁ : 1 ≤ t₁) (h500 : 500 * t₁ ≤ t₂)
    (hn_lo : 2 * t₂ - 1 ≤ n) {Z Bad Y : Finset (Fin n)} (hZcard : Z.card ≤ 4 * t₁ - 2)
    (hv_bad : (Bad.card : ℝ) < (n : ℝ) / 2 + 8 * (t₁ : ℝ))
    (hY_eq : Y = (Zᶜ : Finset (Fin n)) \ Bad) :
    (n : ℝ) / 2 - 12 * (t₁ : ℝ) ≤ (Y.card : ℝ) := by
  have ht₁r : (1 : ℝ) ≤ (t₁ : ℝ) := by exact_mod_cast ht₁
  have hZ_real : (Z.card : ℝ) ≤ 4 * (t₁ : ℝ) - 2 := by
    have h1 : (Z.card : ℝ) + 2 ≤ 4 * (t₁ : ℝ) := by exact_mod_cast (by omega : Z.card + 2 ≤ 4 * t₁)
    linarith only [h1]
  have h2 : ((Zᶜ : Finset (Fin n)).card : ℝ) + (Z.card : ℝ) = (n : ℝ) := by
    exact_mod_cast (by rw [Finset.card_compl, Fintype.card_fin]; omega :
      (Zᶜ : Finset (Fin n)).card + Z.card = n)
  have h3 : ((Zᶜ : Finset (Fin n)).card : ℝ) ≤ (Y.card : ℝ) + (Bad.card : ℝ) := by
    have h1 : (Zᶜ : Finset (Fin n)).card - Bad.card ≤ Y.card := by
      rw [hY_eq]; exact Finset.le_card_sdiff _ _
    exact_mod_cast (by omega : (Zᶜ : Finset (Fin n)).card ≤ Y.card + Bad.card)
  linarith only [h2, h3, hZ_real, hv_bad, ht₁r]

private lemma claim35_compl_Nᵥ_le {n t₁ : ℕ} (ht₁ : 1 ≤ t₁) (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] [DecidableRel Gᶜ.Adj] {Nᵥ : Finset (Fin n)} {v y : Fin n}
    (hNᵥ_eq : Nᵥ = Gᶜ.neighborFinset v)
    (hy_bad : (Gᶜ.neighborFinset y ∩ G.neighborFinset v).card ≤ 7 * t₁) :
    (Gᶜ.neighborFinset y ∩ (Finset.univ \ Nᵥ)).card ≤ 8 * t₁ := by
  have hsub : Gᶜ.neighborFinset y ∩ (Finset.univ \ Nᵥ) ⊆
      insert v (Gᶜ.neighborFinset y ∩ G.neighborFinset v) := fun w hw ↦ by
    obtain ⟨hwy, hwB⟩ := Finset.mem_inter.mp hw
    by_cases hwv : w = v
    · exact Finset.mem_insert.mpr (Or.inl hwv)
    · refine Finset.mem_insert_of_mem
        (Finset.mem_inter.mpr ⟨hwy, (G.mem_neighborFinset v w).mpr ?_⟩)
      by_contra hnot
      have hwN : w ∈ Nᵥ := by
        rw [hNᵥ_eq]; exact (Gᶜ.mem_neighborFinset v w).mpr ⟨Ne.symm hwv, hnot⟩
      exact (Finset.mem_sdiff.mp hwB).2 hwN
  have := Finset.card_le_card hsub
  have := Finset.card_insert_le v (Gᶜ.neighborFinset y ∩ G.neighborFinset v)
  omega

private lemma claim35_Y_decomposition_bounds {n : ℕ} (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] [DecidableRel Gᶜ.Adj] {t₁ t₂ : ℕ} (ht₁ : 1 ≤ t₁) (h500 : 500 * t₁ ≤ t₂)
    (hn_lo : 2 * t₂ - 1 ≤ n)
    {Z Bad Y Nᵥ Y₁ Y₂ : Finset (Fin n)} (hZcard : Z.card ≤ 4 * t₁ - 2)
    (hZdeg_Gc_lo : ∀ z ∉ Z,
      (n : ℝ) / 2 - 6 * (t₁ : ℝ) + 2 ≤ ((Gᶜ.neighborFinset z \ Z).card : ℝ))
    {v : Fin n}
    (hv_Gc_hi : ((Gᶜ.neighborFinset v \ Z).card : ℝ) ≤ (n : ℝ) / 2 + 2 * (t₁ : ℝ))
    (hv_bad : (Bad.card : ℝ) < (n : ℝ) / 2 + 8 * (t₁ : ℝ))
    (hBad_mem : ∀ y, y ∉ Bad → (Gᶜ.neighborFinset y ∩ G.neighborFinset v).card ≤ 7 * t₁)
    (hY_eq : Y = (Zᶜ : Finset (Fin n)) \ Bad)
    (hNᵥ_eq : Nᵥ = Gᶜ.neighborFinset v)
    (hY₁_eq : Y₁ = Y ∩ Nᵥ)
    (hY₂_eq : Y₂ = Y \ Nᵥ) :
    (∀ x ∈ Y, x ∉ Z) ∧
    (Z.card : ℝ) ≤ 4 * (t₁ : ℝ) - 2 ∧
    (n : ℝ) / 2 - 12 * (t₁ : ℝ) ≤ (Y₁.card : ℝ) + (Y₂.card : ℝ) ∧
    (∀ y ∈ Y₁, (Gᶜ.neighborFinset y ∩ Y₂).card ≤ 8 * t₁) ∧
    (∀ y ∈ Y₁, (Gᶜ.neighborFinset y ∩ (Finset.univ \ Nᵥ)).card ≤ 8 * t₁) ∧
    (∀ z ∈ Y₂, (G.neighborFinset z ∩ (Nᵥ \ Z)).card ≤ 15 * t₁) ∧
    (∀ z ∈ Y₂, (G.neighborFinset z ∩ Y₁).card ≤ 15 * t₁) := by
  have hY_mem : ∀ x, x ∈ Y ↔ x ∈ (Zᶜ : Finset (Fin n)) \ Bad := Finset.ext_iff.mp hY_eq
  have hNᵥ_mem : ∀ x, x ∈ Nᵥ ↔ x ∈ Gᶜ.neighborFinset v := Finset.ext_iff.mp hNᵥ_eq
  have hY₁_mem : ∀ x, x ∈ Y₁ ↔ x ∈ Y ∩ Nᵥ := Finset.ext_iff.mp hY₁_eq
  have hY₂_mem : ∀ x, x ∈ Y₂ ↔ x ∈ Y \ Nᵥ := Finset.ext_iff.mp hY₂_eq
  have hYZ : ∀ x ∈ Y, x ∉ Z := fun x hx ↦
    Finset.mem_compl.mp (Finset.mem_sdiff.mp ((hY_mem x).mp hx)).1
  have hZ_real : (Z.card : ℝ) ≤ 4 * (t₁ : ℝ) - 2 := by
    have h1 : (Z.card : ℝ) + 2 ≤ 4 * (t₁ : ℝ) := by exact_mod_cast (by omega : Z.card + 2 ≤ 4 * t₁)
    linarith only [h1]
  have hY_card := claim35_Y_card_le ht₁ h500 hn_lo hZcard hv_bad hY_eq
  have hY_split : (Y₁.card : ℝ) + (Y₂.card : ℝ) = (Y.card : ℝ) := by
    have h1 : (Y ∩ Nᵥ).card + (Y \ Nᵥ).card = Y.card := Finset.card_inter_add_card_sdiff Y Nᵥ
    have h2 : Y₁.card = (Y ∩ Nᵥ).card := congrArg Finset.card hY₁_eq
    have h3 : Y₂.card = (Y \ Nᵥ).card := congrArg Finset.card hY₂_eq
    exact_mod_cast (by omega : Y₁.card + Y₂.card = Y.card)
  have hY_not_bad : ∀ y ∈ Y, (Gᶜ.neighborFinset y ∩ G.neighborFinset v).card ≤ 7 * t₁ :=
    fun y hy ↦ hBad_mem y (Finset.mem_sdiff.mp ((hY_mem y).mp hy)).2
  have hY_compl_Nᵥ : ∀ y ∈ Y, (Gᶜ.neighborFinset y ∩ (Finset.univ \ Nᵥ)).card ≤ 8 * t₁ :=
    fun y hy ↦ claim35_compl_Nᵥ_le ht₁ G hNᵥ_eq (hY_not_bad y hy)
  have hY₁_deg : ∀ y ∈ Y₁, (Gᶜ.neighborFinset y ∩ Y₂).card ≤ 8 * t₁ := fun y hy ↦
    (Finset.card_le_card (Finset.inter_subset_inter_left fun w hw ↦
      Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, (Finset.mem_sdiff.mp ((hY₂_mem w).mp hw)).2⟩)).trans
      (hY_compl_Nᵥ y (Finset.mem_inter.mp ((hY₁_mem y).mp hy)).1)
  have hY₂_deg_Nᵥ : ∀ z ∈ Y₂, (G.neighborFinset z ∩ (Nᵥ \ Z)).card ≤ 15 * t₁ := fun z hz ↦ by
    have hzY : z ∈ Y := (Finset.mem_sdiff.mp ((hY₂_mem z).mp hz)).1
    have hzZ : z ∉ Z := hYZ z hzY
    have hsub : G.neighborFinset z ∩ (Nᵥ \ Z) ⊆
        G.neighborFinset z ∩ (Gᶜ.neighborFinset v \ Z) :=
      Finset.inter_subset_inter_left fun w hw ↦ by
        obtain ⟨hwN, hwZ⟩ := Finset.mem_sdiff.mp hw
        exact Finset.mem_sdiff.mpr ⟨(hNᵥ_mem w).mp hwN, hwZ⟩
    exact (Finset.card_le_card hsub).trans
      (card_sdiff_le_of_inter_le G Z (hZdeg_Gc_lo z hzZ) hv_Gc_hi (hY_not_bad z hzY))
  have hY₂_deg_Y₁ : ∀ z ∈ Y₂, (G.neighborFinset z ∩ Y₁).card ≤ 15 * t₁ := fun z hz ↦ by
    have hsub : G.neighborFinset z ∩ Y₁ ⊆ G.neighborFinset z ∩ (Nᵥ \ Z) :=
      Finset.inter_subset_inter_left fun w hw ↦ by
        obtain ⟨hwY, hwN⟩ := Finset.mem_inter.mp ((hY₁_mem w).mp hw)
        exact Finset.mem_sdiff.mpr ⟨hwN, hYZ w hwY⟩
    exact (Finset.card_le_card hsub).trans (hY₂_deg_Nᵥ z hz)
  have hY_sum : (n : ℝ) / 2 - 12 * (t₁ : ℝ) ≤ (Y₁.card : ℝ) + (Y₂.card : ℝ) := by
    linarith only [hY_card, hY_split]
  have hY₁_compl : ∀ a ∈ Y₁, (Gᶜ.neighborFinset a ∩ (Finset.univ \ Nᵥ)).card ≤ 8 * t₁ :=
    fun a ha ↦ hY_compl_Nᵥ a (Finset.mem_inter.mp ((hY₁_mem a).mp ha)).1
  exact ⟨hYZ, hZ_real, hY_sum, hY₁_deg, hY₁_compl, hY₂_deg_Nᵥ, hY₂_deg_Y₁⟩

/-- Extracting a dense bipartite subgraph in `G` or `Gᶜ` from a Claim 3.5 vertex `v ∉ Z` with
few common `(Gᶜ, G)`-neighbors. -/
lemma exists_dense_bipartite_of_claim35 {n : ℕ} (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] [DecidableRel Gᶜ.Adj] {t₁ t₂ : ℕ} (ht₁ : 1 ≤ t₁) (h500 : 500 * t₁ ≤ t₂)
    (hn_lo : 2 * t₂ - 1 ≤ n) (hn_hi : (n : ℝ) ≤ (201 / 100 : ℝ) * (t₂ : ℝ))
    {Z : Finset (Fin n)} (hZcard : Z.card ≤ 4 * t₁ - 2)
    (hZdeg : ∀ v : ((Zᶜ : Finset (Fin n)) : Set (Fin n)),
      ((n : ℝ) / 2 - 6 * (t₁ : ℝ) + 2 ≤
        ((G.induce ((Zᶜ : Finset (Fin n)) : Set (Fin n))).degree v : ℝ) ∧
      ((G.induce ((Zᶜ : Finset (Fin n)) : Set (Fin n))).degree v : ℝ) ≤
        (n : ℝ) / 2 + 2 * (t₁ : ℝ)) ∧
      ((n : ℝ) / 2 - 6 * (t₁ : ℝ) + 2 ≤
        ((Gᶜ.induce ((Zᶜ : Finset (Fin n)) : Set (Fin n))).degree v : ℝ) ∧
      ((Gᶜ.induce ((Zᶜ : Finset (Fin n)) : Set (Fin n))).degree v : ℝ) ≤
        (n : ℝ) / 2 + 2 * (t₁ : ℝ)))
    {v : Fin n} (hvZ : v ∈ (Zᶜ : Finset (Fin n)))
    (hv_bad : ((commonComplAdjFinset G t₁ v).card : ℝ) < (n : ℝ) / 2 + 8 * (t₁ : ℝ)) :
    HasDenseBipartiteSubgraph G t₁ t₂ := by
  have hv_notZ : v ∉ Z := Finset.mem_compl.mp hvZ
  have hZdeg_Gc_lo : ∀ z ∉ Z,
      (n : ℝ) / 2 - 6 * (t₁ : ℝ) + 2 ≤ ((Gᶜ.neighborFinset z \ Z).card : ℝ) := fun z hz ↦ by
    have h := (hZdeg ⟨z, Finset.mem_coe.mpr (Finset.mem_compl.mpr hz)⟩).2.1
    rwa [degree_induce_compl_eq Gᶜ Z hz] at h
  have hv_Gc_hi : ((Gᶜ.neighborFinset v \ Z).card : ℝ) ≤ (n : ℝ) / 2 + 2 * (t₁ : ℝ) := by
    have h := (hZdeg ⟨v, Finset.mem_coe.mpr hvZ⟩).2.2
    rwa [degree_induce_compl_eq Gᶜ Z hv_notZ] at h
  have hv_G_hi : ((G.neighborFinset v \ Z).card : ℝ) ≤ (n : ℝ) / 2 + 2 * (t₁ : ℝ) := by
    have h := (hZdeg ⟨v, Finset.mem_coe.mpr hvZ⟩).1.2
    rwa [degree_induce_compl_eq G Z hv_notZ] at h
  obtain ⟨Y, hY_eq⟩ : ∃ Y : Finset (Fin n),
      Y = (Zᶜ : Finset (Fin n)) \ commonComplAdjFinset G t₁ v := ⟨_, rfl⟩
  obtain ⟨Nᵥ, hNᵥ_eq⟩ : ∃ Nᵥ : Finset (Fin n), Nᵥ = Gᶜ.neighborFinset v := ⟨_, rfl⟩
  obtain ⟨Y₁, hY₁_eq⟩ : ∃ Y₁ : Finset (Fin n), Y₁ = Y ∩ Nᵥ := ⟨_, rfl⟩
  obtain ⟨Y₂, hY₂_eq⟩ : ∃ Y₂ : Finset (Fin n), Y₂ = Y \ Nᵥ := ⟨_, rfl⟩
  have hBad_mem : ∀ y, y ∉ commonComplAdjFinset G t₁ v →
      (Gᶜ.neighborFinset y ∩ G.neighborFinset v).card ≤ 7 * t₁ := fun y hy ↦
    (not_lt.mp fun hlt ↦ hy (Finset.mem_filter.mpr ⟨Finset.mem_univ y, hlt⟩)).trans (by omega)
  obtain ⟨hYZ, hZ_real, hY_sum, hY₁_deg, hY₁_compl, hY₂_deg_Nᵥ, hY₂_deg_Y₁⟩ :=
    claim35_Y_decomposition_bounds G ht₁ h500 hn_lo hZcard hZdeg_Gc_lo
      hv_Gc_hi hv_bad hBad_mem hY_eq hNᵥ_eq hY₁_eq hY₂_eq
  have hcovG : ∀ x y : Fin n, x ≠ y → Gᶜ.Adj x y ∨ G.Adj x y := fun x y hne ↦ by
    by_cases hadj : G.Adj x y
    · exact Or.inr hadj
    · exact Or.inl ⟨hne, hadj⟩
  rcases double_count_partition_dichotomy Gᶜ G hcovG (A := Y₁) (B := Y₂) ht₁
      hY₁_deg hY₂_deg_Y₁ with hY₁_le | hY₂_le
  · have hY₁_r : (Y₁.card : ℝ) ≤ 20 * (t₁ : ℝ) := by exact_mod_cast hY₁_le
    exact claim35_sparse_Y₁_branch G ht₁ h500 hn_lo hn_hi hYZ hNᵥ_eq hY₂_eq
      (by linarith only [hY_sum, hY₁_r]) (hZdeg_Gc_lo v hv_notZ) hv_G_hi hY₂_deg_Nᵥ
  · have hY₂_r : (Y₂.card : ℝ) ≤ 33 * (t₁ : ℝ) := by exact_mod_cast hY₂_le
    exact claim35_sparse_Y₂_branch G ht₁ h500 hn_lo hn_hi hYZ hNᵥ_eq hY₁_eq hZ_real
      (by linarith only [hY_sum, hY₂_r]) hv_Gc_hi hY₁_compl

end PartitionFromClaim35

end Papers.arxiv_2606_11410
