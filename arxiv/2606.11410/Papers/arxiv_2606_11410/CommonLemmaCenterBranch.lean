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
# Centered Branch Helpers for Approximate Extremal Partitions (`Lemma \ref{commonlem}`, Case 1)

Branch-embedding and Hall obstruction helpers for **Case 1** (`lines 323–370`) of Lemma
`\label{commonlem}` in Shagnik Das, Bruce Reed, and Jozef Skokan,
*On Balance, To What Degree is Burr's Conjecture True?* (`arXiv:2606.11410`).

## Main declarations

- `singletonCopy`, `isTree_induce_singleton`, `disjoint_neighborFinset_compl`,
  `degree_add_degree_compl`, `card_neighborFinset_inter_add_compl`: neighborhood and singleton
  helpers.
- `exists_copy_of_center_and_bipartite_core_large`, `exists_copy_of_center_and_edge_seed`,
  `exists_copy_of_center_and_noncenter_leaf_parent`, `exists_copy_of_center_and_pair_union_large`:
  center branch embedding lemmas under Hall's theorem.

## Source correspondence

- `RamseyUnbalancedTrees.tex`:
  - Lemma `\label{commonlem}`, Case 1 (`lines 323–370`).

## Formalization Notes

None.
-/

@[expose] public section

open scoped Finset

namespace Papers.arxiv_2606_11410

open SimpleGraph

/-! ### 1. Tree Leaf-Parent, Distance, and Non-Center Hall Helpers -/

section TreeHelpers

/-- Embeds a singleton vertex `{c}` of `T` into `G` by sending `c` to `v`. -/
def singletonCopy {W V : Type*} {T : SimpleGraph W} {G : SimpleGraph V}
    (c : W) (v : V) : ((T.induce ({c} : Set W)).Copy G) :=
  ⟨⟨fun _ ↦ v, fun {x y} hxy ↦ by
    have h1 : x = y := Subtype.ext ((Set.mem_singleton_iff.mp x.2).trans
      (Set.mem_singleton_iff.mp y.2).symm)
    exact False.elim (T.loopless.irrefl x.1 (h1 ▸ hxy))⟩,
    fun x y _ ↦ Subtype.ext ((Set.mem_singleton_iff.mp x.2).trans
      (Set.mem_singleton_iff.mp y.2).symm)⟩

/-- Any singleton induced subgraph of a tree `T` is a tree. -/
lemma isTree_induce_singleton {W : Type*} {T : SimpleGraph W} (hT : T.IsTree) (c : W) :
    (T.induce ({c} : Set W)).IsTree := by
  have : Unique ({c} : Set W) := ⟨⟨⟨c, rfl⟩⟩, fun x ↦ Subtype.ext x.2⟩
  exact ⟨⟨fun x y ↦ Subsingleton.elim x y ▸ Reachable.refl x⟩, hT.isAcyclic.induce _⟩

private noncomputable def edgeCopy {W V : Type*} [DecidableEq W] {T : SimpleGraph W}
    {G : SimpleGraph V} {p u : W} (_hpu : T.Adj p u) {a w : V} (haw : G.Adj a w) :
    ((T.induce ({p, u} : Set W)).Copy G) :=
  ⟨⟨fun x ↦ if x.1 = p then a else w, fun {x y} hxy ↦ by
    have hxy' : T.Adj x.1 y.1 := hxy
    by_cases hxp : x.1 = p <;> by_cases hyp : y.1 = p
    · rw [hxp, hyp] at hxy'; exact False.elim (T.loopless.irrefl p hxy')
    · simp only [hxp, hyp, ↓reduceIte]; exact haw
    · simp only [hxp, hyp, ↓reduceIte]; exact haw.symm
    · rw [(x.2).resolve_left hxp, (y.2).resolve_left hyp] at hxy'
      exact False.elim (T.loopless.irrefl u hxy')⟩,
  fun x y heq ↦ by
    by_cases hxp : x.1 = p <;> by_cases hyp : y.1 = p
    · exact Subtype.ext (hxp.trans hyp.symm)
    · change (if x.1 = p then a else w) = (if y.1 = p then a else w) at heq
      split_ifs at heq; exact False.elim (haw.ne heq)
    · change (if x.1 = p then a else w) = (if y.1 = p then a else w) at heq
      split_ifs at heq; exact False.elim (haw.ne heq.symm)
    · exact Subtype.ext (((x.2).resolve_left hxp).trans ((y.2).resolve_left hyp).symm)⟩

private lemma edgeCopy_apply_left {W V : Type*} [DecidableEq W] {T : SimpleGraph W}
    {G : SimpleGraph V} {p u : W} (hpu : T.Adj p u) {a w : V} (haw : G.Adj a w)
    (z : ({p, u} : Set W)) (hzp : z.1 = p) :
    edgeCopy hpu haw z = a :=
  ite_eq_left_iff.mpr fun h ↦ absurd hzp h

private lemma edgeCopy_apply_right {W V : Type*} [DecidableEq W] {T : SimpleGraph W}
    {G : SimpleGraph V} {p u : W} (hpu : T.Adj p u) {a w : V} (haw : G.Adj a w)
    (z : ({p, u} : Set W)) (hzp : z.1 ≠ p) :
    edgeCopy hpu haw z = w :=
  ite_eq_right_iff.mpr fun h ↦ absurd h hzp

private lemma isTree_induce_pair {W : Type*} {T : SimpleGraph W}
    (hT : T.IsTree) {p u : W} (hpu : T.Adj p u) :
    (T.induce ({p, u} : Set W)).IsTree := by
  refine ⟨⟨fun x y ↦ ?_⟩, hT.isAcyclic.induce _⟩
  have hrc : ∀ z : ({p, u} : Set W),
      (T.induce ({p, u} : Set W)).Reachable ⟨p, Set.mem_insert p {u}⟩ z := fun z ↦ by
    rcases z.2 with hzp | hzu
    · exact (Subtype.ext hzp : z = ⟨p, Set.mem_insert p {u}⟩) ▸ Reachable.refl _
    · exact (Subtype.ext (Set.mem_singleton_iff.mp hzu) :
        z = ⟨u, Set.mem_insert_of_mem p rfl⟩) ▸ Adj.reachable hpu
  exact (hrc x).symm.trans (hrc y)

private lemma ncard_preimage_sdiff_le' {α β : Type*} [Finite β]
    (φ : α → β) (hf : Function.Injective φ) (U M : Set β) :
    (φ ⁻¹' (U \ M)).ncard ≤ (U \ M).ncard := by
  rw [← Set.ncard_image_of_injective (φ ⁻¹' (U \ M)) hf]
  exact Set.ncard_le_ncard (Set.image_preimage_subset φ (U \ M)) (Set.toFinite _)

/-- Transfers a Hall surplus bound `k + |φ⁻¹(U ∩ M)| ≤ |M|` from a subset `M ⊆ U` to `U`. -/
lemma hall_bound_of_subset_U {α β : Type*} [Finite β] (φ : α → β)
    (hf : Function.Injective φ) {U : Set β} {M : Finset β} (hMU : (M : Set β) ⊆ U)
    {k : ℕ} (hk : k + (φ ⁻¹' (U ∩ M)).ncard ≤ M.card) :
    k + (φ ⁻¹' U).ncard ≤ U.ncard := by
  have := Finite.of_injective φ hf
  have hM_eq : U ∩ M = M := Set.inter_eq_right.mpr hMU
  have hU_split := Set.ncard_sdiff_add_ncard_of_subset
    (Set.inter_subset_left : U ∩ M ⊆ U) (Set.toFinite U)
  have hU_sdiff_eq : U \ (U ∩ M) = U \ M := by ext z; simp
  rw [hU_sdiff_eq, hM_eq, Set.ncard_coe_finset] at hU_split
  have hpre_split := Set.ncard_sdiff_add_ncard_of_subset
    (Set.preimage_mono Set.inter_subset_left : φ ⁻¹' (U ∩ M) ⊆ φ ⁻¹' U) (Set.toFinite (φ ⁻¹' U))
  have hpre_sdiff_eq : (φ ⁻¹' U) \ (φ ⁻¹' (U ∩ M)) = φ ⁻¹' (U \ M) := by ext x; simp
  rw [hpre_sdiff_eq] at hpre_split
  have hpre_sdiff_le := ncard_preimage_sdiff_le' φ hf U M
  omega

/-- Basic structural properties and cardinality bounds for the non-leaf subtree `(L₂)ᶜ`
when `c` is a center of the `(t₁, t₂)`-unbalanced tree `T`. -/
lemma center_nonLeaf_setup {W : Type*} [Finite W] {T : SimpleGraph W}
    {t₁ t₂ : ℕ} (hT : IsUnbalancedTree T t₁ t₂) (ht₁ : 1 ≤ t₁) {I₁ I₂ : Set W}
    (hBip : T.IsBipartiteWith I₁ I₂) (hcov : I₁ ∪ I₂ = Set.univ)
    (hc₁ : I₁.ncard = t₁) (hc₂ : I₂.ncard = t₂)
    {c : W} (hc_center : IsTreeCenter T I₂ t₂ c) :
    c ∈ I₁ ∧ c ∉ treeLeavesInPart₂ T I₂ ∧
    (T.induce ((treeLeavesInPart₂ T I₂)ᶜ : Set W)).IsTree ∧
    ((treeLeavesInPart₂ T I₂)ᶜ : Set W).ncard ≤ 2 * t₁ - 1 ∧
    (I₁ \ {c}).ncard = t₁ - 1 ∧
    (I₂ \ treeLeavesInPart₂ T I₂).ncard ≤ t₁ - 1 ∧
    (treeLeavesInPart₂ T I₂).ncard + (I₂ \ treeLeavesInPart₂ T I₂).ncard = t₂ := by
  have hc_I₁ : c ∈ I₁ := hc_center.mem_part₁ hBip hcov
  have hc_not_L : c ∉ treeLeavesInPart₂ T I₂ :=
    fun h ↦ Set.disjoint_left.mp hBip.disjoint hc_I₁ h.2
  have hI₁_diff : (I₁ \ {c}).ncard = t₁ - 1 := by
    have h1 := Set.ncard_sdiff_add_ncard_of_subset (Set.singleton_subset_iff.mpr hc_I₁)
      (Set.toFinite I₁)
    rw [Set.ncard_singleton, hc₁] at h1; omega
  have hL_I₂ : (treeLeavesInPart₂ T I₂).ncard + (I₂ \ treeLeavesInPart₂ T I₂).ncard = t₂ := by
    have h1 := Set.ncard_sdiff_add_ncard_of_subset
      (Set.inter_subset_right : treeLeavesInPart₂ T I₂ ⊆ I₂) (Set.toFinite I₂)
    change (I₂ \ treeLeavesInPart₂ T I₂).ncard + (treeLeavesInPart₂ T I₂).ncard = I₂.ncard at h1
    rw [hc₂] at h1; omega
  exact ⟨hc_I₁, hc_not_L,
    IsTree.induce_compl_of_subset_leafSet hT.isTree (treeLeavesInPart₂_subset_leafSet T I₂)
      ⟨c, hc_not_L⟩,
    ncard_compl_treeLeavesInPart₂_le hT.isTree hBip hcov hc₁ hc₂ ht₁ hT.pos_right,
    hI₁_diff, hT.card_sdiff_treeLeavesInPart₂_le ht₁ hBip hcov hc₁ hc₂, hL_I₂⟩

/-- Rules out any Hall obstruction `L'` whose leaf-parents lie outside `c` whenever each
non-center parent image has neighborhood size at least `(3 / 4) * t₂ + 2 * t₁`. -/
lemma center_hall_noncenter_obstruction' {W : Type*} [Finite W] {T : SimpleGraph W}
    {V : Type*} [Finite V] {H : SimpleGraph V}
    {t₁ t₂ : ℕ} (hT : IsUnbalancedTree T t₁ t₂) (ht₁ : 1 ≤ t₁) {I₁ I₂ : Set W}
    (hBip : T.IsBipartiteWith I₁ I₂) (hcov : I₁ ∪ I₂ = Set.univ)
    (hc₁ : I₁.ncard = t₁) (hc₂ : I₂.ncard = t₂)
    {c : W} (hc_center : IsTreeCenter T I₂ t₂ c)
    (L : Set W) (hL : L = treeLeavesInPart₂ T I₂)
    (φ : (T.induce (Lᶜ : Set W)).Copy H)
    {L' : Set W} (hL'sub : L' ⊆ L) (hno_c : ¬ ∃ ℓ ∈ L', T.Adj ℓ c)
    (hU_deg : ∀ p : (Lᶜ : Set W), p.1 ∈ I₁ → p.1 ≠ c → (∃ ℓ ∈ L', T.Adj ℓ p.1) →
      (3 / 4 : ℝ) * (t₂ : ℝ) + 2 * (t₁ : ℝ) ≤ (H.neighborSet (φ p)).ncard) :
    ¬ ({v : V | ∃ p : (Lᶜ : Set W), (∃ ℓ ∈ L', T.Adj ℓ p.1) ∧ H.Adj (φ p) v}.ncard <
      L'.ncard + (φ ⁻¹' {v : V | ∃ p : (Lᶜ : Set W),
        (∃ ℓ ∈ L', T.Adj ℓ p.1) ∧ H.Adj (φ p) v}).ncard) := by
  intro hlt
  let U : Set V := {v : V | ∃ p : (Lᶜ : Set W), (∃ ℓ ∈ L', T.Adj ℓ p.1) ∧ H.Adj (φ p) v}
  change U.ncard < L'.ncard + (φ ⁻¹' U).ncard at hlt
  have hL'ne : L'.Nonempty := by
    by_contra he; rw [Set.not_nonempty_iff_eq_empty] at he; subst he; simp [U] at hlt
  obtain ⟨ℓ₀, hℓ₀⟩ := hL'ne
  have hℓ₀L : ℓ₀ ∈ treeLeavesInPart₂ T I₂ := hL ▸ hL'sub hℓ₀
  let p₀ : (Lᶜ : Set W) := ⟨leafParent T ℓ₀, fun hpL ↦
    Set.disjoint_left.mp hBip.disjoint (leafParent_mem_part₁ hBip hℓ₀L.1 hℓ₀L.2) (hL ▸ hpL).2⟩
  have hp₀_adj : T.Adj ℓ₀ p₀.1 := adj_leafParent_of_isLeaf hℓ₀L.1
  have hp₀_ne_c : p₀.1 ≠ c := fun h ↦ hno_c ⟨ℓ₀, hℓ₀, h ▸ hp₀_adj⟩
  have hU_ge : (3 / 4 : ℝ) * (t₂ : ℝ) + 2 * (t₁ : ℝ) ≤ (U.ncard : ℝ) :=
    (hU_deg p₀ (leafParent_mem_part₁ hBip hℓ₀L.1 hℓ₀L.2) hp₀_ne_c ⟨ℓ₀, hℓ₀, hp₀_adj⟩).trans
      (Nat.cast_le.mpr (Set.ncard_le_ncard
        (fun v hv ↦ ⟨p₀, ⟨ℓ₀, hℓ₀, hp₀_adj⟩, hv⟩) (Set.toFinite U)))
  have hc_sub : T.neighborSet c ∩ treeLeavesInPart₂ T I₂ ⊆ L \ L' := fun ℓ hℓ ↦
    ⟨hL ▸ hℓ.2, fun hℓL' ↦ hno_c ⟨ℓ, hℓL', hℓ.1.symm⟩⟩
  have hL_sdiff : (L \ L').ncard ≤ L.ncard - L'.ncard := by
    have := Set.ncard_sdiff_add_ncard_of_subset hL'sub (Set.toFinite L); omega
  have hc_lt : (t₂ : ℝ) / 4 < ((L.ncard - L'.ncard : ℕ) : ℝ) :=
    (isTreeCenter_iff.mp hc_center).trans_le
      (Nat.cast_le.mpr ((Set.ncard_le_ncard hc_sub (Set.toFinite _)).trans hL_sdiff))
  have hL_le : L.ncard ≤ t₂ :=
    hL ▸ hc₂ ▸ Set.ncard_le_ncard Set.inter_subset_right (Set.toFinite I₂)
  have hL'_real : (L'.ncard : ℝ) < (3 / 4 : ℝ) * (t₂ : ℝ) := by
    have h1 : (L'.ncard : ℝ) + ((L.ncard - L'.ncard : ℕ) : ℝ) = (L.ncard : ℝ) := by
      exact_mod_cast Nat.add_sub_of_le (Set.ncard_le_ncard hL'sub (Set.toFinite L))
    have h2 : (L.ncard : ℝ) ≤ (t₂ : ℝ) := Nat.cast_le.mpr hL_le
    linarith
  have hpre_le : (φ ⁻¹' U).ncard ≤ 2 * t₁ - 1 := by
    have hsub_compl : (φ ⁻¹' U).ncard ≤ (Lᶜ : Set W).ncard := by
      simpa [Nat.card_coe_set_eq] using
        Set.ncard_le_ncard (Set.subset_univ (φ ⁻¹' U)) (Set.toFinite _)
    exact hsub_compl.trans (hL ▸ ncard_compl_treeLeavesInPart₂_le hT.isTree hBip hcov hc₁ hc₂
      ht₁ hT.pos_right)
  have hpre_real : ((φ ⁻¹' U).ncard : ℝ) ≤ 2 * (t₁ : ℝ) := by
    have : ((φ ⁻¹' U).ncard : ℝ) ≤ ((2 * t₁ - 1 : ℕ) : ℝ) := Nat.cast_le.mpr hpre_le
    have : ((2 * t₁ - 1 : ℕ) : ℝ) ≤ 2 * (t₁ : ℝ) := by exact_mod_cast Nat.sub_le (2 * t₁) 1
    linarith
  have hlt_real : (U.ncard : ℝ) < (L'.ncard : ℝ) + ((φ ⁻¹' U).ncard : ℝ) := by exact_mod_cast hlt
  linarith

private lemma induce_compl_degree_le_ncard {n : ℕ} (H : SimpleGraph (Fin n))
    [DecidableRel H.Adj] (Z : Finset (Fin n))
    (v : ((Zᶜ : Finset (Fin n)) : Set (Fin n))) :
    ((H.induce ((Zᶜ : Finset (Fin n)) : Set (Fin n))).degree v : ℝ) ≤
      ((H.neighborSet v.1).ncard : ℝ) := by
  have hsub : (((H.induce ((Zᶜ : Finset (Fin n)) : Set (Fin n))).neighborFinset v :
      Finset ((Zᶜ : Finset (Fin n)) : Set (Fin n))).image Subtype.val : Set (Fin n)) ⊆
      H.neighborSet v.1 := by
    rintro z hz; obtain ⟨w', hw', rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hz)
    exact ((H.induce ((Zᶜ : Finset (Fin n)) : Set (Fin n))).mem_neighborFinset v w').mp hw'
  have hdeg_le : (H.induce ((Zᶜ : Finset (Fin n)) : Set (Fin n))).degree v ≤
      (H.neighborSet v.1).ncard := by
    rw [← SimpleGraph.card_neighborFinset_eq_degree,
      ← Finset.card_image_of_injective _ Subtype.val_injective, ← Set.ncard_coe_finset]
    exact Set.ncard_le_ncard hsub (Set.toFinite _)
  exact Nat.cast_le.mpr hdeg_le

/-- Rules out any Hall obstruction `L'` whose leaf-parents lie outside `c` when non-center
parents land in `Zᶜ` where minimum degree is at least `n / 2 - 6 * t₁ + 2`. -/
lemma center_hall_noncenter_obstruction_ZCompl {W : Type*} [Finite W] {T : SimpleGraph W}
    {t₁ t₂ n : ℕ} (hT : IsUnbalancedTree T t₁ t₂) (ht₁ : 1 ≤ t₁) (h500 : 500 * t₁ ≤ t₂)
    {I₁ I₂ : Set W} (hBip : T.IsBipartiteWith I₁ I₂) (hcov : I₁ ∪ I₂ = Set.univ)
    (hc₁ : I₁.ncard = t₁) (hc₂ : I₂.ncard = t₂)
    {c : W} (hc_center : IsTreeCenter T I₂ t₂ c) (hn_lo : 2 * t₂ - 1 ≤ n)
    (H : SimpleGraph (Fin n)) [DecidableRel H.Adj] {Z : Finset (Fin n)}
    (hZdeg : ∀ v : ((Zᶜ : Finset (Fin n)) : Set (Fin n)),
      (n : ℝ) / 2 - 6 * (t₁ : ℝ) + 2 ≤
        ((H.induce ((Zᶜ : Finset (Fin n)) : Set (Fin n))).degree v : ℝ))
    (φ : (T.induce ((treeLeavesInPart₂ T I₂)ᶜ : Set W)).Copy H)
    {L' : Set W} (hL'sub : L' ⊆ treeLeavesInPart₂ T I₂) (hno_c : ¬ ∃ ℓ ∈ L', T.Adj ℓ c)
    (hφZ : ∀ p : ((treeLeavesInPart₂ T I₂)ᶜ : Set W),
      p.1 ∈ I₁ → p.1 ≠ c → (∃ ℓ ∈ L', T.Adj ℓ p.1) → φ p ∈ (Zᶜ : Finset (Fin n))) :
    ¬ ({v : Fin n | ∃ p : ((treeLeavesInPart₂ T I₂)ᶜ : Set W),
        (∃ ℓ ∈ L', T.Adj ℓ p.1) ∧ H.Adj (φ p) v}.ncard <
      L'.ncard + (φ ⁻¹' {v : Fin n | ∃ p : ((treeLeavesInPart₂ T I₂)ᶜ : Set W),
        (∃ ℓ ∈ L', T.Adj ℓ p.1) ∧ H.Adj (φ p) v}).ncard) := by
  refine center_hall_noncenter_obstruction' hT ht₁ hBip hcov hc₁ hc₂ hc_center _ rfl φ
    hL'sub hno_c (fun p hp₁ hpc hex ↦ ?_)
  have hvZ := hφZ p hp₁ hpc hex
  have hdeg_real := hZdeg ⟨φ p, Finset.mem_coe.mpr hvZ⟩
  have hdeg_le := induce_compl_degree_le_ncard H Z ⟨φ p, Finset.mem_coe.mpr hvZ⟩
  have h500r : 500 * (t₁ : ℝ) ≤ (t₂ : ℝ) := by exact_mod_cast h500
  have hn_r : 2 * (t₂ : ℝ) - 1 ≤ (n : ℝ) := by
    have : 2 * (t₂ : ℝ) ≤ (n : ℝ) + 1 := by exact_mod_cast (by omega : 2 * t₂ ≤ n + 1)
    linarith
  linarith

/-- The neighbor finsets of a vertex `v` in `H` and in `Hᶜ` are disjoint. -/
lemma disjoint_neighborFinset_compl {n : ℕ} (H : SimpleGraph (Fin n))
    [DecidableRel H.Adj] [DecidableRel Hᶜ.Adj] (v : Fin n) :
    Disjoint (H.neighborFinset v) (Hᶜ.neighborFinset v) :=
  Finset.disjoint_left.mpr fun u h1 h2 ↦
    ((Hᶜ.mem_neighborFinset v u).mp h2).2 ((H.mem_neighborFinset v u).mp h1)

/-- In `Fin n`, `H.degree v + Hᶜ.degree v = n - 1`. -/
lemma degree_add_degree_compl {n : ℕ} (H : SimpleGraph (Fin n))
    [DecidableRel H.Adj] [DecidableRel Hᶜ.Adj] (v : Fin n) :
    H.degree v + Hᶜ.degree v = n - 1 := by
  have hunion : H.neighborFinset v ∪ Hᶜ.neighborFinset v = Finset.univ.erase v := by
    ext u; simp only [Finset.mem_union, mem_neighborFinset, compl_adj, Finset.mem_erase,
      Finset.mem_univ, and_true]
    exact ⟨fun h ↦ h.elim (fun hH ↦ hH.ne.symm) (fun hHc ↦ hHc.1.symm),
      fun hne ↦ (em (H.Adj v u)).elim Or.inl fun hnot ↦ Or.inr ⟨hne.symm, hnot⟩⟩
  rw [← H.card_neighborFinset_eq_degree, ← Hᶜ.card_neighborFinset_eq_degree,
    ← Finset.card_union_of_disjoint (disjoint_neighborFinset_compl H v), hunion,
    Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_univ, Fintype.card_fin]

/-- Partitions `S.erase v` into `H`-neighbors and `Hᶜ`-neighbors of `v`. -/
lemma card_neighborFinset_inter_add_compl {n : ℕ} (H : SimpleGraph (Fin n))
    [DecidableRel H.Adj] [DecidableRel Hᶜ.Adj] (v : Fin n) (S : Finset (Fin n)) :
    (H.neighborFinset v ∩ S).card + (Hᶜ.neighborFinset v ∩ S).card = (S.erase v).card := by
  have hunion : (H.neighborFinset v ∩ S) ∪ (Hᶜ.neighborFinset v ∩ S) = S.erase v := by
    ext z; simp only [Finset.mem_union, Finset.mem_inter, mem_neighborFinset,
      compl_adj, Finset.mem_erase, ne_eq]
    by_cases hzv : z = v
    · subst hzv; simp
    · simp [hzv]; tauto
  have hdisj : Disjoint (H.neighborFinset v ∩ S) (Hᶜ.neighborFinset v ∩ S) :=
    (disjoint_neighborFinset_compl H v).mono Finset.inter_subset_left Finset.inter_subset_left
  rw [← Finset.card_union_of_disjoint hdisj, hunion]

private lemma card_le_of_subset_union₃ {α : Type*} [DecidableEq α] {S A B C : Finset α}
    (h : S ⊆ A ∪ B ∪ C) : S.card ≤ A.card + B.card + C.card := by
  have := (Finset.card_le_card h).trans (Finset.card_union_le (A ∪ B) C)
  have := Finset.card_union_le A B
  omega

private lemma card_le_of_subset_union₄ {α : Type*} [DecidableEq α] {S A B C D : Finset α}
    (h : S ⊆ A ∪ B ∪ C ∪ D) : S.card ≤ A.card + B.card + C.card + D.card := by
  have := (Finset.card_le_card h).trans (Finset.card_union_le (A ∪ B ∪ C) D)
  have := card_le_of_subset_union₃ (Finset.Subset.rfl : A ∪ B ∪ C ⊆ A ∪ B ∪ C)
  omega

/-- Converts a real lower bound `2.01 * t₁ * t₂ ≤ ∑_{x ∈ X₀} f x` into the integer
bipartite-core threshold `(t₁ - 1) * (#X₀ + #Y₀) < ∑_{x ∈ X₀} f x`. -/
lemma sum_gt_of_sum_real_ge {n t₁ t₂ : ℕ} {X₀ Y₀ : Finset (Fin n)} {f : Fin n → ℕ}
    (ht₁ : 1 ≤ t₁) (h500 : 500 * t₁ ≤ t₂) (hXY : X₀.card + Y₀.card ≤ n)
    (hn_hi : (n : ℝ) ≤ (201 / 100 : ℝ) * (t₂ : ℝ))
    (hdense : (201 / 100 : ℝ) * (t₁ : ℝ) * (t₂ : ℝ) ≤ ∑ x ∈ X₀, (f x : ℝ)) :
    (t₁ - 1) * (X₀.card + Y₀.card) < ∑ x ∈ X₀, f x := by
  have h500r : 500 * (t₁ : ℝ) ≤ (t₂ : ℝ) := by exact_mod_cast h500
  have ht₁r : (1 : ℝ) ≤ (t₁ : ℝ) := by exact_mod_cast ht₁
  have hXY_r : (X₀.card : ℝ) + (Y₀.card : ℝ) ≤ (n : ℝ) := by exact_mod_cast hXY
  have hmul_le : (((t₁ - 1) * (X₀.card + Y₀.card) : ℕ) : ℝ) ≤
      ((t₁ : ℝ) - 1) * ((201 / 100 : ℝ) * (t₂ : ℝ)) := by
    push_cast [Nat.cast_sub ht₁]; nlinarith
  have hsum_r : (((t₁ - 1) * (X₀.card + Y₀.card) : ℕ) : ℝ) < ∑ x ∈ X₀, (f x : ℝ) := by
    nlinarith
  exact_mod_cast hsum_r

private lemma sum_neighborFinset_inter_comm' {n : ℕ} (H : SimpleGraph (Fin n))
    [DecidableRel H.Adj] (A B : Finset (Fin n)) :
    ∑ a ∈ A, (H.neighborFinset a ∩ B).card = ∑ b ∈ B, (H.neighborFinset b ∩ A).card := by
  have h1 : ∀ a, (H.neighborFinset a ∩ B).card = ∑ b ∈ B, if H.Adj a b then 1 else 0 :=
    fun a ↦ by
      rw [Finset.inter_comm, ← Finset.filter_mem_eq_inter, Finset.card_filter]
      simp [mem_neighborFinset]
  have h2 : ∀ b, (H.neighborFinset b ∩ A).card = ∑ a ∈ A, if H.Adj a b then 1 else 0 :=
    fun b ↦ by
      rw [Finset.inter_comm, ← Finset.filter_mem_eq_inter, Finset.card_filter]
      simp [mem_neighborFinset, adj_comm]
  simp_rw [h1, h2]; exact Finset.sum_comm

/-- Structural dichotomy for a center `c` of degree `≤ t₂ - 1`: either some `I₂`-leaf is not
adjacent to `c` and its parent has only leaf children, or some non-leaf `p₂ ∈ I₂ \ N(c)`
has all children in `I₁ \ {c}` as leaves. -/
lemma exists_noncenter_leaf_parent_or_deep_branch {W : Type*} [Finite W]
    {T : SimpleGraph W} {t₁ t₂ : ℕ} (hT : IsUnbalancedTree T t₁ t₂)
    {I₁ I₂ : Set W} (hBip : T.IsBipartiteWith I₁ I₂) (hcov : I₁ ∪ I₂ = Set.univ)
    (hc₂ : I₂.ncard = t₂) {c : W} (hc_center : IsTreeCenter T I₂ t₂ c)
    (hNc_le : (T.neighborSet c).ncard ≤ t₂ - 1) :
    (∃ ℓ₁ ∈ treeLeavesInPart₂ T I₂, ¬ T.Adj c ℓ₁ ∧
      ∀ x ∈ (treeLeavesInPart₂ T I₂)ᶜ,
        T.Adj (leafParent T ℓ₁) x → x = hT.isTree.treeParent c (leafParent T ℓ₁)) ∨
    (∃ p₂ ∈ (I₂ \ treeLeavesInPart₂ T I₂) \ T.neighborSet c,
      T.Adj (hT.isTree.treeParent c p₂) p₂ ∧ hT.isTree.treeParent c p₂ ∈ I₁ ∧
      hT.isTree.treeParent c p₂ ≠ c ∧
      ∀ u ∈ T.neighborSet p₂ \ {hT.isTree.treeParent c p₂}, T.IsLeaf u ∧ u ∈ I₁ \ {c}) := by
  classical
  have hc_I₁ : c ∈ I₁ := hc_center.mem_part₁ hBip hcov
  have ht₂ : 1 ≤ t₂ := hT.pos_right
  let L := treeLeavesInPart₂ T I₂
  by_cases hL_sub_Nc : L ⊆ T.neighborSet c
  · right
    have hI₂L_sub : ¬ ((I₂ \ L) ⊆ T.neighborSet c) := by
      intro hsub
      have hI₂_sub : I₂ ⊆ T.neighborSet c := fun y hy ↦
        if hyL : y ∈ L then hL_sub_Nc hyL else hsub ⟨hy, hyL⟩
      have hle := Set.ncard_le_ncard hI₂_sub (Set.toFinite _)
      rw [hc₂] at hle; omega
    rw [Set.not_subset] at hI₂L_sub
    obtain ⟨y₀, hy₀, hncy₀⟩ := hI₂L_sub
    let F_far : Finset W := (Set.toFinite ((I₂ \ L) \ T.neighborSet c)).toFinset
    have hF_ne : F_far.Nonempty := ⟨y₀, (Set.Finite.mem_toFinset _).mpr ⟨hy₀, hncy₀⟩⟩
    obtain ⟨p₂, hp₂_mem, hp₂_max⟩ := Finset.exists_max_image F_far (fun z ↦ T.dist c z) hF_ne
    obtain ⟨hp₂_I₂L, hncp₂⟩ := (Set.Finite.mem_toFinset _).mp hp₂_mem
    have hp₂_ne_c : p₂ ≠ c := fun h ↦ Set.disjoint_left.mp hBip.disjoint (h ▸ hc_I₁) hp₂_I₂L.1
    let u₁ : W := hT.isTree.treeParent c p₂
    have hu₁_p₂ : T.Adj u₁ p₂ := hT.isTree.adj_treeParent hp₂_ne_c
    have hu₁_I₁ : u₁ ∈ I₁ := hBip.symm.mem_of_mem_adj hp₂_I₂L.1 hu₁_p₂.symm
    have hu₁_ne_c : u₁ ≠ c := fun h ↦ hncp₂ (h ▸ hu₁_p₂)
    refine ⟨p₂, ⟨hp₂_I₂L, hncp₂⟩, hu₁_p₂, hu₁_I₁, hu₁_ne_c, fun u ⟨hp₂u, hne_u₁⟩ ↦ ?_⟩
    have hu_I₁ : u ∈ I₁ := hBip.symm.mem_of_mem_adj hp₂_I₂L.1 hp₂u
    have hu_ne_c : u ≠ c := fun h ↦ hncp₂ (show T.Adj c p₂ from h ▸ (hp₂u : T.Adj p₂ u).symm)
    refine ⟨⟨p₂, hp₂u.symm, fun y huy ↦ ?_⟩, hu_I₁, hu_ne_c⟩
    by_contra hyp₂
    have hy_I₂ : y ∈ I₂ := hBip.mem_of_mem_adj hu_I₁ huy
    have hy_ne_c : y ≠ c := fun h ↦ Set.disjoint_left.mp hBip.disjoint (h ▸ hc_I₁) hy_I₂
    have hp_u : hT.isTree.treeParent c u = p₂ :=
      (hT.isTree.treeParent_eq_iff hu_ne_c).mpr
        ((hT.isTree.adj_iff_isChild_or_isChild.mp hp₂u).resolve_right fun hch ↦
          hne_u₁ (hT.isTree.isAncestor_treeParent_of_isChild hch).symm)
    have hp_y : hT.isTree.treeParent c y = u :=
      (hT.isTree.treeParent_eq_iff hy_ne_c).mpr
        ((hT.isTree.adj_iff_isChild_or_isChild.mp huy).resolve_right fun hch ↦
          hyp₂ ((hT.isTree.isAncestor_treeParent_of_isChild hch).symm.trans hp_u))
    have hd1 := hT.isTree.vertexLength_treeParent_add_one hu_ne_c
    have hd2 := hT.isTree.vertexLength_treeParent_add_one hy_ne_c
    simp only [vertexLength_def, hp_u, hp_y] at hd1 hd2
    have hy_not_L : y ∉ L := fun hyL ↦ by
      have hp_yc : hT.isTree.treeParent c y = c :=
        (hT.isTree.treeParent_eq_iff hy_ne_c).mpr
          ((hT.isTree.adj_iff_isChild_or_isChild.mp (hL_sub_Nc hyL)).resolve_right fun hch ↦
            hch.ne_root rfl)
      exact hu_ne_c (hp_y.symm.trans hp_yc)
    have hncy : ¬ T.Adj c y := fun hcy ↦ hy_not_L ⟨⟨c, hcy.symm, fun z hyz ↦ by
      by_contra hzc
      have hp_z : hT.isTree.treeParent c z = y :=
        (hT.isTree.treeParent_eq_iff hzc).mpr
          ((hT.isTree.adj_iff_isChild_or_isChild.mp hyz).resolve_right fun hch ↦ by
            have hzu : z = u :=
              (hT.isTree.isAncestor_treeParent_of_isChild hch).symm.trans hp_y
            have hdcy := T.dist_eq_one_iff_adj.mpr hcy
            have hpos_u := hT.isTree.vertexLength_pos_of_ne hu_ne_c
            simp only [vertexLength_def] at hpos_u
            omega)
      have hdz := hT.isTree.vertexLength_treeParent_add_one hzc
      have hdcy := T.dist_eq_one_iff_adj.mpr hcy
      simp only [vertexLength_def, hp_z] at hdz; omega⟩, hy_I₂⟩
    have hle := hp₂_max y ((Set.Finite.mem_toFinset _).mpr ⟨⟨hy_I₂, hy_not_L⟩, hncy⟩)
    omega
  · rw [Set.not_subset] at hL_sub_Nc
    obtain ⟨ℓ₀, hℓ₀L, hncℓ₀⟩ := hL_sub_Nc
    let F_L : Finset W := (Set.toFinite (L \ T.neighborSet c)).toFinset
    have hF_L_ne : F_L.Nonempty := ⟨ℓ₀, (Set.Finite.mem_toFinset _).mpr ⟨hℓ₀L, hncℓ₀⟩⟩
    obtain ⟨ℓ₁, hℓ₁_mem, hℓ₁_max⟩ := Finset.exists_max_image F_L (fun z ↦ T.dist c z) hF_L_ne
    obtain ⟨hℓ₁L, hncℓ₁⟩ := (Set.Finite.mem_toFinset _).mp hℓ₁_mem
    let u₀ : W := leafParent T ℓ₁
    have hℓ₁u₀ : T.Adj ℓ₁ u₀ := adj_leafParent_of_isLeaf hℓ₁L.1
    have hu₀_I₁ : u₀ ∈ I₁ := leafParent_mem_part₁ hBip hℓ₁L.1 hℓ₁L.2
    have hu₀_ne_c : u₀ ≠ c := fun h ↦ hncℓ₁ (h ▸ hℓ₁u₀.symm)
    have hℓ₁_ne_c : ℓ₁ ≠ c := fun h ↦ Set.disjoint_left.mp hBip.disjoint (h ▸ hc_I₁) hℓ₁L.2
    have hp_ℓ₁ : hT.isTree.treeParent c ℓ₁ = u₀ :=
      (leafParent_eq_treeParent hT.isTree hℓ₁L.1 hℓ₁_ne_c).symm
    have hd_ℓ₁ : T.dist c u₀ + 1 = T.dist c ℓ₁ := by
      have hd := hT.isTree.vertexLength_treeParent_add_one hℓ₁_ne_c
      simp only [vertexLength_def, hp_ℓ₁] at hd; exact hd
    have hd_ℓ₁_ge2 : 2 ≤ T.dist c ℓ₁ := by
      have hpos : 0 < T.dist c ℓ₁ := by
        have := hT.isTree.vertexLength_pos_of_ne hℓ₁_ne_c
        simpa only [vertexLength_def] using this
      have hne1 : T.dist c ℓ₁ ≠ 1 := fun h1 ↦ hncℓ₁ (T.dist_eq_one_iff_adj.mp h1)
      omega
    by_cases hall_leaf : ∀ x ∈ Lᶜ, T.Adj u₀ x → x = hT.isTree.treeParent c u₀
    · left; exact ⟨ℓ₁, hℓ₁L, hncℓ₁, hall_leaf⟩
    · right
      push Not at hall_leaf
      obtain ⟨y, hyLc, hu₀y, hy_ne_par⟩ := hall_leaf
      have hy_I₂ : y ∈ I₂ := hBip.mem_of_mem_adj hu₀_I₁ hu₀y
      have hy_ne_c : y ≠ c := fun h ↦ Set.disjoint_left.mp hBip.disjoint (h ▸ hc_I₁) hy_I₂
      have hp_y : hT.isTree.treeParent c y = u₀ :=
        (hT.isTree.treeParent_eq_iff hy_ne_c).mpr
          ((hT.isTree.adj_iff_isChild_or_isChild.mp hu₀y).resolve_right fun hch ↦
            hy_ne_par (hT.isTree.isAncestor_treeParent_of_isChild hch).symm)
      have hd_y : T.dist c y = T.dist c ℓ₁ := by
        have hd := hT.isTree.vertexLength_treeParent_add_one hy_ne_c
        simp only [vertexLength_def, hp_y] at hd; omega
      have hnot_leaf_y : ¬ T.IsLeaf y := fun hly ↦ hyLc ⟨hly, hy_I₂⟩
      have hex_u' : ∃ u' : W, T.Adj y u' ∧ u' ≠ u₀ := by
        by_contra hno; push Not at hno
        exact hnot_leaf_y ⟨u₀, hu₀y.symm, hno⟩
      obtain ⟨u', hyu', hu'_ne_u₀⟩ := hex_u'
      have hu'_I₁ : u' ∈ I₁ := hBip.symm.mem_of_mem_adj hy_I₂ hyu'
      have hu'_ne_c : u' ≠ c := fun h ↦ hu₀_ne_c (hp_y.symm.trans
        ((hT.isTree.treeParent_eq_iff hy_ne_c).mpr
          ((hT.isTree.isChild_def _ _ _).mpr ⟨(h ▸ hyu').symm, hT.isTree.isAncestor_root c y⟩)))
      have hp_u' : hT.isTree.treeParent c u' = y :=
        (hT.isTree.treeParent_eq_iff hu'_ne_c).mpr
          ((hT.isTree.adj_iff_isChild_or_isChild.mp hyu').resolve_right fun hch ↦
            hu'_ne_u₀ ((hT.isTree.isAncestor_treeParent_of_isChild hch).symm.trans hp_y))
      have hd_u' : T.dist c u' = T.dist c ℓ₁ + 1 := by
        have hd := hT.isTree.vertexLength_treeParent_add_one hu'_ne_c
        simp only [vertexLength_def, hp_u'] at hd; omega
      let S_sub : Finset W := (Set.toFinite (hT.isTree.sector c y)).toFinset
      have hS_ne : S_sub.Nonempty :=
        ⟨y, (Set.Finite.mem_toFinset _).mpr (hT.isTree.self_mem_sector c y)⟩
      obtain ⟨z_max, hz_mem, hz_max⟩ := Finset.exists_max_image S_sub (fun z ↦ T.dist c z) hS_ne
      have hz_sec : hT.isTree.IsAncestor c y z_max :=
        (hT.isTree.mem_sector_iff).mp ((Set.Finite.mem_toFinset _).mp hz_mem)
      have hu'_sec : u' ∈ S_sub := (Set.Finite.mem_toFinset _).mpr
        ((hT.isTree.mem_sector_iff).mpr
          (show hT.isTree.IsAncestor c y u' from hp_u' ▸ hT.isTree.treeParent_isAncestor hu'_ne_c))
      have hdz_ge : T.dist c ℓ₁ + 1 ≤ T.dist c z_max := hd_u' ▸ hz_max u' hu'_sec
      have hz_ne_c : z_max ≠ c := fun h ↦ by subst h; rw [T.dist_self] at hdz_ge; omega
      have hz_leaf : T.IsLeaf z_max := by
        refine ⟨hT.isTree.treeParent c z_max, (hT.isTree.adj_treeParent hz_ne_c).symm,
          fun w hzw ↦ ?_⟩
        by_contra hne_par
        have hw_ne_c : w ≠ c := fun h ↦
          hne_par (h.trans ((hT.isTree.treeParent_eq_iff hz_ne_c).mpr
            ((hT.isTree.isChild_def _ _ _).mpr
              ⟨(h ▸ hzw).symm, hT.isTree.isAncestor_root c z_max⟩)).symm)
        have hp_w : hT.isTree.treeParent c w = z_max :=
          (hT.isTree.treeParent_eq_iff hw_ne_c).mpr
            ((hT.isTree.adj_iff_isChild_or_isChild.mp hzw).resolve_right fun hch ↦
              hne_par (hT.isTree.isAncestor_treeParent_of_isChild hch).symm)
        have hw_sec : w ∈ S_sub := (Set.Finite.mem_toFinset _).mpr
          ((hT.isTree.mem_sector_iff).mpr
            (hT.isTree.isAncestor_trans hz_sec
              (show hT.isTree.IsAncestor c z_max w from
                hp_w ▸ hT.isTree.treeParent_isAncestor hw_ne_c)))
        have hdw := hT.isTree.vertexLength_treeParent_add_one hw_ne_c
        have hdw_le := hz_max w hw_sec
        simp only [vertexLength_def, hp_w] at hdw; omega
      have hz_I₁ : z_max ∈ I₁ := (Set.eq_univ_iff_forall.mp hcov z_max).resolve_right fun hz₂ ↦ by
        have hncz : ¬ T.Adj c z_max := fun hcz ↦ by
          have := T.dist_eq_one_iff_adj.mpr hcz; omega
        have := hℓ₁_max z_max ((Set.Finite.mem_toFinset _).mpr ⟨⟨hz_leaf, hz₂⟩, hncz⟩)
        omega
      let p₂ : W := hT.isTree.treeParent c z_max
      have hp₂_z : T.Adj p₂ z_max := hT.isTree.adj_treeParent hz_ne_c
      have hp₂_I₂ : p₂ ∈ I₂ := hBip.mem_of_mem_adj hz_I₁ hp₂_z.symm
      have hp₂_ne_c : p₂ ≠ c := fun h ↦ Set.disjoint_left.mp hBip.disjoint (h ▸ hc_I₁) hp₂_I₂
      have hdp₂ : T.dist c p₂ + 1 = T.dist c z_max := by
        have hd := hT.isTree.vertexLength_treeParent_add_one hz_ne_c
        simp only [vertexLength_def] at hd; exact hd
      have hncp₂ : ¬ T.Adj c p₂ := fun hcp₂ ↦ by
        have := T.dist_eq_one_iff_adj.mpr hcp₂; omega
      have hp₂_sec : hT.isTree.IsAncestor c y p₂ := by
        have hne_yz : y ≠ z_max := fun h ↦ by subst h; omega
        exact ((hT.isTree.isAncestor_iff_eq_or_isAncestor_treeParent hz_ne_c).mp
          hz_sec).resolve_left hne_yz
      let u₁ : W := hT.isTree.treeParent c p₂
      have hu₁_p₂ : T.Adj u₁ p₂ := hT.isTree.adj_treeParent hp₂_ne_c
      have hu₁_I₁ : u₁ ∈ I₁ := hBip.symm.mem_of_mem_adj hp₂_I₂ hu₁_p₂.symm
      have hu₁_ne_c : u₁ ≠ c := fun h ↦ hncp₂ (h ▸ hu₁_p₂)
      have hp₂_not_L : p₂ ∉ L := fun hp₂L ↦ by
        have hu₁_eq_z : u₁ = z_max := hp₂L.1.eq_of_adj hu₁_p₂.symm hp₂_z
        have hd1 := hT.isTree.vertexLength_treeParent_add_one hp₂_ne_c
        simp only [vertexLength_def] at hd1
        change T.dist c u₁ + 1 = T.dist c p₂ at hd1
        rw [hu₁_eq_z] at hd1; omega
      refine ⟨p₂, ⟨⟨hp₂_I₂, hp₂_not_L⟩, hncp₂⟩, hu₁_p₂, hu₁_I₁, hu₁_ne_c, fun u ⟨hp₂u, hne_u₁⟩ ↦ ?_⟩
      have hu_I₁ : u ∈ I₁ := hBip.symm.mem_of_mem_adj hp₂_I₂ hp₂u
      have hu_ne_c : u ≠ c := fun h ↦ hncp₂ (show T.Adj c p₂ from h ▸ (hp₂u : T.Adj p₂ u).symm)
      have hp_u : hT.isTree.treeParent c u = p₂ :=
        (hT.isTree.treeParent_eq_iff hu_ne_c).mpr
          ((hT.isTree.adj_iff_isChild_or_isChild.mp hp₂u).resolve_right fun hch ↦
            hne_u₁ (hT.isTree.isAncestor_treeParent_of_isChild hch).symm)
      have hdu : T.dist c u = T.dist c z_max := by
        have hd := hT.isTree.vertexLength_treeParent_add_one hu_ne_c
        simp only [vertexLength_def, hp_u] at hd; omega
      refine ⟨⟨p₂, hp₂u.symm, fun w huw ↦ ?_⟩, hu_I₁, hu_ne_c⟩
      by_contra hwp₂
      have hw_I₂ : w ∈ I₂ := hBip.mem_of_mem_adj hu_I₁ huw
      have hw_ne_c : w ≠ c := fun h ↦ Set.disjoint_left.mp hBip.disjoint (h ▸ hc_I₁) hw_I₂
      have hp_w : hT.isTree.treeParent c w = u :=
        (hT.isTree.treeParent_eq_iff hw_ne_c).mpr
          ((hT.isTree.adj_iff_isChild_or_isChild.mp huw).resolve_right fun hch ↦
            hwp₂ ((hT.isTree.isAncestor_treeParent_of_isChild hch).symm.trans hp_u))
      have hw_sec : w ∈ S_sub := (Set.Finite.mem_toFinset _).mpr
        ((hT.isTree.mem_sector_iff).mpr
          (hT.isTree.isAncestor_trans hp₂_sec
            (hT.isTree.isAncestor_trans
              (show hT.isTree.IsAncestor c p₂ u from
                hp_u ▸ hT.isTree.treeParent_isAncestor hu_ne_c)
              (show hT.isTree.IsAncestor c u w from
                hp_w ▸ hT.isTree.treeParent_isAncestor hw_ne_c))))
      have hdw := hT.isTree.vertexLength_treeParent_add_one hw_ne_c
      have hdw_le := hz_max w hw_sec
      simp only [vertexLength_def, hp_w] at hdw; omega

end TreeHelpers

/-! ### 2. Maximal Bipartite Core and Branch A Embeddings -/

section BranchA

/-- Extracts an inclusion-maximal bipartite core `(A, B)` inside `(X₀, Y₀)` of minimum degree
at least `t₁` and edge surplus at least `e(X₀, Y₀) - (t₁ - 1) * (#X₀ + #Y₀)`. -/
lemma exists_maximal_bipartite_core {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] {X₀ Y₀ : Finset V} {t₁ : ℕ} (ht₁ : 1 ≤ t₁)
    (hsum : (t₁ - 1) * (X₀.card + Y₀.card) < ∑ x ∈ X₀, (H.neighborFinset x ∩ Y₀).card) :
    ∃ A ⊆ X₀, ∃ B ⊆ Y₀, A.Nonempty ∧ B.Nonempty ∧
      (∀ x ∈ A, t₁ ≤ (H.neighborFinset x ∩ B).card) ∧
      (∀ y ∈ B, t₁ ≤ (H.neighborFinset y ∩ A).card) ∧
      (∑ x ∈ X₀, (H.neighborFinset x ∩ Y₀).card) - (t₁ - 1) * (X₀.card + Y₀.card) ≤
        ∑ x ∈ A, (H.neighborFinset x ∩ B).card ∧
      (∀ x ∈ X₀ \ A, (H.neighborFinset x ∩ B).card ≤ t₁ - 1) ∧
      (∀ y ∈ Y₀ \ B, (H.neighborFinset y ∩ A).card ≤ t₁ - 1) := by
  classical
  let P := fun p : Finset V × Finset V ↦
    p.1.Nonempty ∧ p.2.Nonempty ∧
    (∀ x ∈ p.1, t₁ ≤ (H.neighborFinset x ∩ p.2).card) ∧
    (∀ y ∈ p.2, t₁ ≤ (H.neighborFinset y ∩ p.1).card) ∧
    (∑ x ∈ X₀, (H.neighborFinset x ∩ Y₀).card) - (t₁ - 1) * (X₀.card + Y₀.card) ≤
      ∑ x ∈ p.1, (H.neighborFinset x ∩ p.2).card
  let 𝒮 := (X₀.powerset ×ˢ Y₀.powerset).filter P
  obtain ⟨X₁, hX₁, Y₁, hY₁, hX1ne, hY1ne, hX1deg, hY1deg, hloss1⟩ :=
    exists_bipartite_core_of_sum_gt H ht₁ hsum
  have hmem1 : (X₁, Y₁) ∈ 𝒮 := Finset.mem_filter.mpr
    ⟨Finset.mem_product.mpr ⟨Finset.mem_powerset.mpr hX₁, Finset.mem_powerset.mpr hY₁⟩,
      hX1ne, hY1ne, hX1deg, hY1deg, hloss1⟩
  obtain ⟨⟨A, B⟩, hABmem, hABmax⟩ := Finset.exists_max_image 𝒮 (fun p ↦ p.1.card + p.2.card)
    ⟨(X₁, Y₁), hmem1⟩
  obtain ⟨hABsub, hAne, hBne, hAdeg, hBdeg, hloss⟩ := Finset.mem_filter.mp hABmem
  obtain ⟨hAsub, hBsub⟩ := Finset.mem_product.mp hABsub
  rw [Finset.mem_powerset] at hAsub hBsub
  dsimp only [P] at hAdeg hBdeg hloss
  refine ⟨A, hAsub, B, hBsub, hAne, hBne, hAdeg, hBdeg, hloss, fun x hx ↦ ?_, fun y hy ↦ ?_⟩
  · by_contra hgt; push Not at hgt
    obtain ⟨hxX₀, hxA⟩ := Finset.mem_sdiff.mp hx
    have hmem' : (insert x A, B) ∈ 𝒮 := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
        ⟨Finset.mem_powerset.mpr (Finset.insert_subset hxX₀ hAsub),
          Finset.mem_powerset.mpr hBsub⟩,
        Finset.insert_nonempty x A, hBne, ?_, ?_, ?_⟩
      · intro a ha; dsimp only
        rcases Finset.mem_insert.mp ha with rfl | haA
        · omega
        · exact hAdeg a haA
      · intro b hb; dsimp only
        exact (hBdeg b hb).trans (Finset.card_le_card
          (Finset.inter_subset_inter_left (Finset.subset_insert x A)))
      · dsimp only; rw [Finset.sum_insert hxA]; omega
    have hle := hABmax (insert x A, B) hmem'
    dsimp only at hle
    rw [Finset.card_insert_of_notMem hxA] at hle
    omega
  · by_contra hgt; push Not at hgt
    obtain ⟨hyY₀, hyB⟩ := Finset.mem_sdiff.mp hy
    have hmem' : (A, insert y B) ∈ 𝒮 := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
        ⟨Finset.mem_powerset.mpr hAsub,
          Finset.mem_powerset.mpr (Finset.insert_subset hyY₀ hBsub)⟩,
        hAne, Finset.insert_nonempty y B, ?_, ?_, ?_⟩
      · intro a ha; dsimp only
        exact (hAdeg a ha).trans (Finset.card_le_card
          (Finset.inter_subset_inter_left (Finset.subset_insert y B)))
      · intro b hb; dsimp only
        rcases Finset.mem_insert.mp hb with rfl | hbB
        · omega
        · exact hBdeg b hbB
      · dsimp only
        refine hloss.trans (Finset.sum_le_sum fun a _ ↦ Finset.card_le_card ?_)
        exact Finset.inter_subset_inter_left (Finset.subset_insert y B)
    have hle := hABmax (A, insert y B) hmem'
    dsimp only at hle
    rw [Finset.card_insert_of_notMem hyB] at hle
    omega

private lemma exists_copy_of_hall_center_split {W : Type*} [Finite W]
    {T : SimpleGraph W} {t₁ t₂ n : ℕ} (hT : IsUnbalancedTree T t₁ t₂) (ht₁ : 1 ≤ t₁)
    (h500 : 500 * t₁ ≤ t₂) {I₁ I₂ : Set W} (hBip : T.IsBipartiteWith I₁ I₂)
    (hcov : I₁ ∪ I₂ = Set.univ) (hc₁ : I₁.ncard = t₁) (hc₂ : I₂.ncard = t₂)
    {c : W} (hc_center : IsTreeCenter T I₂ t₂ c) (hn_lo : 2 * t₂ - 1 ≤ n)
    (H : SimpleGraph (Fin n)) [DecidableRel H.Adj] {Z : Finset (Fin n)}
    (hZdeg : ∀ v : ((Zᶜ : Finset (Fin n)) : Set (Fin n)),
      (n : ℝ) / 2 - 6 * (t₁ : ℝ) + 2 ≤
        ((H.induce ((Zᶜ : Finset (Fin n)) : Set (Fin n))).degree v : ℝ))
    (φ : (T.induce ((treeLeavesInPart₂ T I₂)ᶜ : Set W)).Copy H)
    (hZ_nonc : ∀ L' : Set W, L' ⊆ treeLeavesInPart₂ T I₂ → ¬ (∃ ℓ ∈ L', T.Adj ℓ c) →
      ∀ p : ((treeLeavesInPart₂ T I₂)ᶜ : Set W), p.1 ∈ I₁ → p.1 ≠ c →
        (∃ ℓ ∈ L', T.Adj ℓ p.1) → φ p ∈ (Zᶜ : Finset (Fin n)))
    (hc_case : ∀ L' : Set W, L' ⊆ treeLeavesInPart₂ T I₂ → (∃ ℓ ∈ L', T.Adj ℓ c) →
      ({z : Fin n | ∃ p : ((treeLeavesInPart₂ T I₂)ᶜ : Set W),
          (∃ ℓ ∈ L', T.Adj ℓ p.1) ∧ H.Adj (φ p) z}.ncard <
        L'.ncard + (φ ⁻¹' {z : Fin n | ∃ p : ((treeLeavesInPart₂ T I₂)ᶜ : Set W),
          (∃ ℓ ∈ L', T.Adj ℓ p.1) ∧ H.Adj (φ p) z}).ncard) → False) :
    T ⊑ H := by
  refine ⟨((exists_extend_tree_copy_of_hall hBip Set.Subset.rfl φ).mpr ?_).choose⟩
  rintro ⟨L', hL'sub, _, hlt⟩
  by_cases h_c : ∃ ℓ ∈ L', T.Adj ℓ c
  · exact False.elim (hc_case L' hL'sub h_c hlt)
  · exact center_hall_noncenter_obstruction_ZCompl hT ht₁ h500 hBip hcov hc₁ hc₂ hc_center
      hn_lo H hZdeg φ hL'sub h_c (hZ_nonc L' hL'sub h_c) hlt

/-- Embeds a centered `(t₁, t₂)`-tree `T` into `H` when a vertex `v₀` has `H`-degree `≥ t₂`
and its `H`- and `Hᶜ`-neighborhoods outside `Z` contain a bipartite core `(A, B)` of
minimum degree `≥ t₁`. -/
lemma exists_copy_of_center_and_bipartite_core_large {W : Type*} [Finite W]
    {T : SimpleGraph W} {t₁ t₂ n : ℕ} (hT : IsUnbalancedTree T t₁ t₂) (ht₁ : 1 ≤ t₁)
    (h500 : 500 * t₁ ≤ t₂) {I₁ I₂ : Set W} (hBip : T.IsBipartiteWith I₁ I₂)
    (hcov : I₁ ∪ I₂ = Set.univ) (hc₁ : I₁.ncard = t₁) (hc₂ : I₂.ncard = t₂)
    {c : W} (hc_center : IsTreeCenter T I₂ t₂ c) (hn_lo : 2 * t₂ - 1 ≤ n)
    (H : SimpleGraph (Fin n)) [DecidableRel H.Adj]
    {Z A B : Finset (Fin n)} {v₀ : Fin n}
    (hZdeg : ∀ v : ((Zᶜ : Finset (Fin n)) : Set (Fin n)),
      (n : ℝ) / 2 - 6 * (t₁ : ℝ) + 2 ≤
        ((H.induce ((Zᶜ : Finset (Fin n)) : Set (Fin n))).degree v : ℝ))
    (hv₀_deg : t₂ ≤ H.degree v₀)
    (hAsub : A ⊆ H.neighborFinset v₀ \ Z) (hBsub : B ⊆ Hᶜ.neighborFinset v₀ \ Z)
    (_hAne : A.Nonempty) (hBne : B.Nonempty)
    (hAdeg : ∀ a ∈ A, t₁ ≤ (H.neighborFinset a ∩ B).card)
    (hBdeg : ∀ b ∈ B, t₁ ≤ (H.neighborFinset b ∩ A).card) :
    T ⊑ H := by
  classical
  let L := treeLeavesInPart₂ T I₂
  obtain ⟨hc_I₁, hc_not_L, hLc_tree, _, hI₁_diff, hI₂_diff, hL_I₂⟩ :=
    center_nonLeaf_setup hT ht₁ hBip hcov hc₁ hc₂ hc_center
  have hAcard : t₁ ≤ A.card := by
    obtain ⟨b, hb⟩ := hBne
    exact (hBdeg b hb).trans (Finset.card_le_card Finset.inter_subset_right)
  have hdisjAB : Disjoint A B :=
    (disjoint_neighborFinset_compl H v₀).mono (hAsub.trans Finset.sdiff_subset)
      (hBsub.trans Finset.sdiff_subset)
  have hv₀A : v₀ ∉ A :=
    fun h ↦ H.notMem_neighborFinset_self v₀ (Finset.mem_sdiff.mp (hAsub h)).1
  have hv₀B : v₀ ∉ B :=
    fun h ↦ Hᶜ.notMem_neighborFinset_self v₀ (Finset.mem_sdiff.mp (hBsub h)).1
  let φ₀ : (T.induce ({c} : Set W)).Copy H := singletonCopy c v₀
  let target : W → Set (Fin n) :=
    fun w ↦ if w ∈ I₁ then (B : Set (Fin n)) else (A : Set (Fin n))
  obtain ⟨φ, hφ₀, hφt⟩ := exists_extend_forest_copy_greedy hT.isTree
    (isTree_induce_singleton hT.isTree c) hLc_tree
    (Set.singleton_subset_iff.mpr hc_not_L) φ₀ target
    (fun w ⟨hwL, hwc⟩ p _ hpw u hu₀ hu_not ↦ by
      rcases Set.eq_univ_iff_forall.mp hcov w with hw₁ | hw₂
      · have hp₂ : p ∈ I₂ := hBip.mem_of_mem_adj hw₁ hpw.symm
        have hpc : p ≠ c := fun h ↦ Set.disjoint_left.mp hBip.disjoint (h ▸ hc_I₁) hp₂
        have huA : u ∈ A := by
          simpa [target, Set.disjoint_right.mp hBip.disjoint hp₂] using hu_not (by simpa using hpc)
        have h0 : {x : ({c} : Set W) | φ₀ x ∈ target w}.ncard = 0 := by
          have hempty : {x : ({c} : Set W) | φ₀ x ∈ target w} = ∅ :=
            Set.eq_empty_iff_forall_notMem.mpr fun x hx ↦ by
              change φ₀ x ∈ target w at hx
              simp only [target, hw₁, ↓reduceIte, Finset.mem_coe] at hx
              exact hv₀B hx
          rw [hempty, Set.ncard_empty]
        have hsub1 : {x ∈ ((Lᶜ : Set W) \ {c}) \ {w} | ¬ Disjoint (target x) (target w)} ⊆
            (I₁ \ {c}) \ {w} := fun x hx ↦ ⟨⟨by
              by_contra hx₁
              exact hx.2 (by
                simpa [target, hx₁, hw₁] using Finset.disjoint_coe.mpr hdisjAB), hx.1.1.2⟩, hx.1.2⟩
        have h1_le : {x ∈ ((Lᶜ : Set W) \ {c}) \ {w} | ¬ Disjoint (target x) (target w)}.ncard ≤
            t₁ - 2 := by
          have hs := Set.ncard_sdiff_add_ncard_of_subset
            (Set.singleton_subset_iff.mpr (show w ∈ I₁ \ {c} from ⟨hw₁, hwc⟩))
            (Set.toFinite (I₁ \ {c}))
          rw [Set.ncard_singleton, hI₁_diff] at hs
          exact (Set.ncard_le_ncard hsub1 (Set.toFinite _)).trans (by omega)
        have hRHS : t₁ ≤ (H.neighborSet u ∩ target w).ncard := by
          have heq : H.neighborSet u ∩ target w = ((H.neighborFinset u ∩ B : Finset (Fin n)) :
              Set (Fin n)) := by ext z; simp [target, hw₁, mem_neighborSet]
          rw [heq, Set.ncard_coe_finset]; exact hAdeg u huA
        dsimp only [L] at h1_le
        omega
      · have hnw₁ : w ∉ I₁ := Set.disjoint_right.mp hBip.disjoint hw₂
        have hp₁ : p ∈ I₁ := hBip.symm.mem_of_mem_adj hw₂ hpw.symm
        have h0 : {x : ({c} : Set W) | φ₀ x ∈ target w}.ncard = 0 := by
          have hempty : {x : ({c} : Set W) | φ₀ x ∈ target w} = ∅ :=
            Set.eq_empty_iff_forall_notMem.mpr fun x hx ↦ by
              change φ₀ x ∈ target w at hx
              simp only [target, hnw₁, ↓reduceIte, Finset.mem_coe] at hx
              exact hv₀A hx
          rw [hempty, Set.ncard_empty]
        have hsub1 : {x ∈ ((Lᶜ : Set W) \ {c}) \ {w} | ¬ Disjoint (target x) (target w)} ⊆
            (I₂ \ L) \ {w} := fun x hx ↦ ⟨⟨(Set.eq_univ_iff_forall.mp hcov x).resolve_left fun hx₁ ↦
              hx.2 (by simpa [target, hx₁, hnw₁] using Finset.disjoint_coe.mpr hdisjAB.symm),
              hx.1.1.1⟩, hx.1.2⟩
        have h1_le : {x ∈ ((Lᶜ : Set W) \ {c}) \ {w} | ¬ Disjoint (target x) (target w)}.ncard ≤
            t₁ - 2 := by
          have hs := Set.ncard_sdiff_add_ncard_of_subset
            (Set.singleton_subset_iff.mpr (show w ∈ I₂ \ L from ⟨hw₂, hwL⟩))
            (Set.toFinite (I₂ \ L))
          rw [Set.ncard_singleton] at hs
          dsimp only [L] at hs hsub1
          exact (Set.ncard_le_ncard hsub1 (Set.toFinite _)).trans (by omega)
        have hRHS : t₁ ≤ (H.neighborSet u ∩ target w).ncard := by
          by_cases hpc : p = c
          · have hu_eq : u = v₀ := hu₀ (Set.mem_singleton_iff.mpr hpc)
            have heq : H.neighborSet u ∩ target w = (A : Set (Fin n)) := by
              ext z; simp only [Set.mem_inter_iff, mem_neighborSet, target, hnw₁, ↓reduceIte,
                Finset.mem_coe, and_iff_right_iff_imp]
              intro hzA; rw [hu_eq]
              exact (H.mem_neighborFinset v₀ z).mp (Finset.mem_sdiff.mp (hAsub hzA)).1
            rw [heq, Set.ncard_coe_finset]; exact hAcard
          · have huB : u ∈ B := by simpa [target, hp₁] using hu_not (by simpa using hpc)
            have heq : H.neighborSet u ∩ target w = ((H.neighborFinset u ∩ A : Finset (Fin n)) :
                Set (Fin n)) := by ext z; simp [target, hnw₁, mem_neighborSet]
            rw [heq, Set.ncard_coe_finset]; exact hBdeg u huB
        dsimp only [L] at h1_le
        omega)
  exact exists_copy_of_hall_center_split hT ht₁ h500 hBip hcov hc₁ hc₂ hc_center hn_lo H hZdeg
    φ
    (fun _ _ _ p hp₁ hpc _ ↦ by
      have hpB : φ p ∈ B := by simpa [target, hp₁] using hφt p hpc
      exact Finset.mem_compl.mpr (Finset.mem_sdiff.mp (hBsub hpB)).2)
    (fun L' hL'sub ⟨ℓ, hℓL', hℓc⟩ hlt ↦ by
      let U : Set (Fin n) :=
        {z : Fin n | ∃ p : (Lᶜ : Set W), (∃ ℓ ∈ L', T.Adj ℓ p.1) ∧ H.Adj (φ p) z}
      let M := H.neighborFinset v₀
      have hM_sub_U : (M : Set (Fin n)) ⊆ U := fun z hz ↦
        ⟨⟨c, hc_not_L⟩, ⟨ℓ, hℓL', hℓc⟩, (hφ₀ ⟨c, rfl⟩).symm ▸ (H.mem_neighborFinset v₀ z).mp hz⟩
      have hpre_M : φ ⁻¹' (U ∩ M) ⊆ Subtype.val ⁻¹' (I₂ \ L) := by
        rintro x ⟨_, hxM⟩
        by_cases hxc : x.1 = c
        · have hφx : φ x = v₀ := (congrArg φ (Subtype.ext hxc)).trans (hφ₀ ⟨c, rfl⟩)
          exact False.elim (H.notMem_neighborFinset_self v₀ (by rwa [hφx] at hxM))
        · rcases Set.eq_univ_iff_forall.mp hcov x.1 with hx₁ | hx₂
          · have hxB : φ x ∈ B := by simpa [target, hx₁] using hφt x hxc
            exact False.elim (((Hᶜ.mem_neighborFinset v₀ (φ x)).mp
              (Finset.mem_sdiff.mp (hBsub hxB)).1).2 ((H.mem_neighborFinset v₀ (φ x)).mp hxM))
          · exact ⟨hx₂, x.2⟩
      have hpre_M_card : (φ ⁻¹' (U ∩ M)).ncard ≤ (I₂ \ L).ncard := by
        rw [← Set.ncard_image_of_injective _ Subtype.val_injective]
        exact Set.ncard_le_ncard (by rintro y ⟨x, hx, rfl⟩; exact hpre_M hx) (Set.toFinite _)
      have hL'L : L'.ncard ≤ L.ncard := Set.ncard_le_ncard hL'sub (Set.toFinite L)
      have hM_card : t₂ ≤ M.card := (H.card_neighborFinset_eq_degree v₀).symm ▸ hv₀_deg
      dsimp only [L] at hL'L hpre_M_card
      exact not_lt.mpr (hall_bound_of_subset_U φ φ.injective hM_sub_U (by omega)) hlt)

private lemma exists_copy_of_center_and_edge_seed {W : Type*} [Finite W]
    {T : SimpleGraph W} {t₁ t₂ n : ℕ} (hT : IsUnbalancedTree T t₁ t₂) (ht₁ : 1 ≤ t₁)
    {I₁ I₂ : Set W} (hBip : T.IsBipartiteWith I₁ I₂)
    (hcov : I₁ ∪ I₂ = Set.univ) (hc₁ : I₁.ncard = t₁) (hc₂ : I₂.ncard = t₂)
    {c : W} (hc_center : IsTreeCenter T I₂ t₂ c)
    (H : SimpleGraph (Fin n)) [DecidableRel H.Adj]
    {Z A B : Finset (Fin n)} {v₀ a_p a_u : Fin n}
    (hAsub : A ⊆ H.neighborFinset v₀ \ Z) (hBsub : B ⊆ Hᶜ.neighborFinset v₀ \ Z)
    (hBne : B.Nonempty)
    (hAdeg : ∀ a ∈ A, t₁ ≤ (H.neighborFinset a ∩ B).card)
    (hBdeg : ∀ b ∈ B, t₁ ≤ (H.neighborFinset b ∩ A).card)
    {S₁ : Set W} (hS₁_sub : S₁ ⊆ (treeLeavesInPart₂ T I₂)ᶜ)
    (hS₁_tree : (T.induce S₁).IsTree) (hcS₁ : c ∈ S₁)
    {p_s u_s : W} (hpS₁ : p_s ∈ S₁) (huS₁ : u_s ∈ S₁)
    (hp_I₂ : p_s ∈ I₂) (hu_I₁ : u_s ∈ I₁) (hu_ne_c : u_s ≠ c)
    (hpu : T.Adj p_s u_s) (hpu_adj : H.Adj a_p a_u)
    (hap_mem : a_p ∈ A ∨ (a_p ∈ Hᶜ.neighborFinset v₀ \ Z ∧ ¬ T.Adj c p_s ∧
      ∀ x ∈ S₁, T.Adj p_s x → x = u_s))
    (hau_mem : a_u ∈ Hᶜ.neighborFinset v₀ \ Z)
    (hau_B_or : a_u ∈ B ∨ ∀ x ∈ S₁, T.Adj u_s x → x = p_s) :
    ∃ φ : (T.induce S₁).Copy H,
      φ ⟨c, hcS₁⟩ = v₀ ∧ φ ⟨p_s, hpS₁⟩ = a_p ∧ φ ⟨u_s, huS₁⟩ = a_u ∧
      (∀ x : S₁, x.1 ∈ I₁ → x.1 ≠ c → φ x ∈ insert a_u B) ∧
      (∀ x : S₁, x.1 ∈ I₂ → φ x ∈ insert a_p A) := by
  classical
  let L := treeLeavesInPart₂ T I₂
  obtain ⟨hc_I₁, _, _, _, _, hI₂_diff, _⟩ :=
    center_nonLeaf_setup hT ht₁ hBip hcov hc₁ hc₂ hc_center
  have hAcard : t₁ ≤ A.card := by
    obtain ⟨b, hb⟩ := hBne
    exact (hBdeg b hb).trans (Finset.card_le_card Finset.inter_subset_right)
  have hdisjAB : Disjoint A B :=
    (disjoint_neighborFinset_compl H v₀).mono (hAsub.trans Finset.sdiff_subset)
      (hBsub.trans Finset.sdiff_subset)
  have hv₀A : v₀ ∉ A :=
    fun h ↦ H.notMem_neighborFinset_self v₀ (Finset.mem_sdiff.mp (hAsub h)).1
  have hv₀B : v₀ ∉ B :=
    fun h ↦ Hᶜ.notMem_neighborFinset_self v₀ (Finset.mem_sdiff.mp (hBsub h)).1
  have hv₀_ap : a_p ≠ v₀ := hap_mem.elim (fun h ha ↦ hv₀A (ha ▸ h))
    (fun h ha ↦ Hᶜ.notMem_neighborFinset_self v₀ (ha ▸ (Finset.mem_sdiff.mp h.1).1))
  have hv₀_au : a_u ≠ v₀ :=
    fun h ↦ Hᶜ.notMem_neighborFinset_self v₀ (h ▸ (Finset.mem_sdiff.mp hau_mem).1)
  have hau_not_A : a_u ∉ A := fun hauA ↦
    ((Hᶜ.mem_neighborFinset v₀ a_u).mp (Finset.mem_sdiff.mp hau_mem).1).2
      ((H.mem_neighborFinset v₀ a_u).mp (Finset.mem_sdiff.mp (hAsub hauA)).1)
  let S₀ : Set W := {p_s, u_s}
  have hS₀_sub : S₀ ⊆ S₁ := by rintro z (rfl | rfl); exacts [hpS₁, huS₁]
  let φ₀ : (T.induce S₀).Copy H := edgeCopy hpu hpu_adj
  let target : W → Set (Fin n) := fun x ↦
    if x = c then ({v₀} : Set (Fin n))
    else if x ∈ I₁ then ((B.erase a_u : Finset (Fin n)) : Set (Fin n))
    else ((A.erase a_p : Finset (Fin n)) : Set (Fin n))
  obtain ⟨φ, hφ_S₀, hφ_t⟩ := exists_extend_forest_copy_greedy hT.isTree
    (isTree_induce_pair hT.isTree hpu) hS₁_tree hS₀_sub φ₀ target
    (fun x ⟨hxS₁, hxS₀⟩ p _ hpx u hu₀ hu_not ↦ by
      have hx_ne_p : x ≠ p_s := fun h ↦ hxS₀ (Or.inl h)
      have hx_ne_u : x ≠ u_s := fun h ↦ hxS₀ (Or.inr h)
      by_cases hxc : x = c
      · have hp_I₂ : p ∈ I₂ := hBip.mem_of_mem_adj hc_I₁ (hxc ▸ hpx).symm
        have h0 : {z : S₀ | φ₀ z ∈ target x}.ncard = 0 := by
          have hemp : {z : S₀ | φ₀ z ∈ target x} = ∅ :=
            Set.eq_empty_iff_forall_notMem.mpr fun z hz ↦ by
              change φ₀ z ∈ target x at hz
              simp only [target, hxc, ↓reduceIte, Set.mem_singleton_iff] at hz
              by_cases hzp : z.1 = p_s
              · exact hv₀_ap ((edgeCopy_apply_left hpu hpu_adj z hzp).symm.trans hz)
              · exact hv₀_au ((edgeCopy_apply_right hpu hpu_adj z hzp).symm.trans hz)
          rw [hemp, Set.ncard_empty]
        have h1 : {z ∈ (S₁ \ S₀) \ {x} | ¬ Disjoint (target z) (target x)}.ncard = 0 := by
          have hemp : {z ∈ (S₁ \ S₀) \ {x} | ¬ Disjoint (target z) (target x)} = ∅ :=
            Set.eq_empty_iff_forall_notMem.mpr fun z hz ↦ by
              apply hz.2; simp only [target, hxc, ↓reduceIte, Set.disjoint_singleton_right]
              by_cases hzc : z = c
              · exact False.elim (hz.1.2 (Set.mem_singleton_iff.mpr (hzc.trans hxc.symm)))
              · simp only [hzc, ↓reduceIte]
                by_cases hz₁ : z ∈ I₁ <;> simp only [hz₁, ↓reduceIte, Finset.mem_coe]
                · exact fun hvB ↦ hv₀B (Finset.mem_of_mem_erase hvB)
                · exact fun hvA ↦ hv₀A (Finset.mem_of_mem_erase hvA)
          rw [hemp, Set.ncard_empty]
        have huA : u ∈ A := by
          by_cases hpS₀ : p ∈ S₀
          · rcases hpS₀ with hpp | hpu'
            · rcases hap_mem with hapA | ⟨_, hncp, _⟩
              · exact ((hu₀ (Or.inl hpp)).trans (edgeCopy_apply_left hpu hpu_adj _ hpp)) ▸ hapA
              · exact False.elim (hncp (hpp ▸ (hxc ▸ hpx).symm))
            · exact False.elim (Set.disjoint_left.mp hBip.disjoint (hpu' ▸ hu_I₁) hp_I₂)
          · have hm := hu_not hpS₀
            have hpc : p ≠ c := fun h ↦ Set.disjoint_left.mp hBip.disjoint (h ▸ hc_I₁) hp_I₂
            simp only [target, hpc, Set.disjoint_right.mp hBip.disjoint hp_I₂, ↓reduceIte,
              Finset.mem_coe] at hm
            exact Finset.mem_of_mem_erase hm
        have hRHS : 1 ≤ (H.neighborSet u ∩ target x).ncard := by
          have heq : H.neighborSet u ∩ target x = ({v₀} : Set (Fin n)) := by
            ext z; simp only [Set.mem_inter_iff, mem_neighborSet, target, hxc, ↓reduceIte,
              Set.mem_singleton_iff, and_iff_right_iff_imp]
            intro hz; rw [hz]
            exact ((H.mem_neighborFinset v₀ u).mp (Finset.mem_sdiff.mp (hAsub huA)).1).symm
          rw [heq, Set.ncard_singleton]
        dsimp only [S₀] at h0 h1
        omega
      · rcases Set.eq_univ_iff_forall.mp hcov x with hx₁ | hx₂
        · have hp₂ : p ∈ I₂ := hBip.mem_of_mem_adj hx₁ hpx.symm
          have hpc : p ≠ c := fun h ↦ Set.disjoint_left.mp hBip.disjoint (h ▸ hc_I₁) hp₂
          have hnp₁ : p ∉ I₁ := Set.disjoint_right.mp hBip.disjoint hp₂
          have huA : u ∈ A := by
            by_cases hpS₀ : p ∈ S₀
            · rcases hpS₀ with hpp | hpu'
              · rcases hap_mem with hapA | ⟨_, _, huniq_p⟩
                · exact ((hu₀ (Or.inl hpp)).trans (edgeCopy_apply_left hpu hpu_adj _ hpp)) ▸ hapA
                · exact False.elim (hx_ne_u (huniq_p x hxS₁ (hpp ▸ hpx)))
              · exact False.elim (hnp₁ (hpu' ▸ hu_I₁))
            · have hm := hu_not hpS₀
              simp only [target, hpc, hnp₁, ↓reduceIte, Finset.mem_coe] at hm
              exact Finset.mem_of_mem_erase hm
          have h0 : {z : S₀ | φ₀ z ∈ target x}.ncard ≤ 1 := by
            have hsub0 : Subtype.val '' {z : S₀ | φ₀ z ∈ target x} ⊆ ({p_s} : Set W) := by
              rintro y ⟨z, hz, rfl⟩
              change φ₀ z ∈ target x at hz
              simp only [target, hxc, hx₁, ↓reduceIte, Finset.mem_coe, Finset.mem_erase] at hz
              by_cases hzp : z.1 = p_s
              · exact Set.mem_singleton_iff.mpr hzp
              · exact False.elim (hz.1 (edgeCopy_apply_right hpu hpu_adj z hzp))
            rw [← Set.ncard_image_of_injective _ Subtype.val_injective]
            exact (Set.ncard_le_ncard hsub0 (Set.toFinite _)).trans (by simp)
          have hsub1 : {z ∈ (S₁ \ S₀) \ {x} | ¬ Disjoint (target z) (target x)} ⊆
              I₁ \ {c, u_s, x} := by
            intro z hz; refine ⟨?_, fun hmem ↦ ?_⟩
            · by_contra hnz₁; apply hz.2
              have hzc : z ≠ c := fun h ↦ hz.2 (by
                simp only [target, hxc, hx₁, h, ↓reduceIte, Set.disjoint_singleton_left,
                  Finset.mem_coe]
                exact fun hvB ↦ hv₀B (Finset.mem_of_mem_erase hvB))
              simp only [target, hxc, hx₁, hzc, hnz₁, ↓reduceIte]
              exact Finset.disjoint_coe.mpr
                (hdisjAB.mono (Finset.erase_subset _ _) (Finset.erase_subset _ _))
            · rcases hmem with rfl | rfl | rfl
              · exact hz.2 (by
                  simp only [target, hxc, hx₁, ↓reduceIte, Set.disjoint_singleton_left,
                    Finset.mem_coe]
                  exact fun hvB ↦ hv₀B (Finset.mem_of_mem_erase hvB))
              · exact hz.1.1.2 (Or.inr rfl)
              · exact hz.1.2 rfl
          have htriple_sub : ({c, u_s, x} : Set W) ⊆ I₁ := by
            rintro z (rfl | rfl | rfl) <;> assumption
          have htriple_card : ({c, u_s, x} : Set W).ncard = 3 := by
            rw [Set.ncard_insert_of_notMem, Set.ncard_pair hx_ne_u.symm]
            rintro (rfl | rfl)
            · exact hu_ne_c rfl
            · exact hxc rfl
          have h1_le : {z ∈ (S₁ \ S₀) \ {x} | ¬ Disjoint (target z) (target x)}.ncard ≤
              t₁ - 3 := by
            have hs := Set.ncard_sdiff_add_ncard_of_subset htriple_sub (Set.toFinite I₁)
            rw [htriple_card, hc₁] at hs
            exact (Set.ncard_le_ncard hsub1 (Set.toFinite _)).trans (by omega)
          have hRHS : t₁ - 1 ≤ (H.neighborSet u ∩ target x).ncard := by
            have heq : H.neighborSet u ∩ target x =
                (((H.neighborFinset u ∩ B).erase a_u : Finset (Fin n)) : Set (Fin n)) := by
              ext z; simp only [Set.mem_inter_iff, mem_neighborSet, target, hxc, hx₁,
                ↓reduceIte, Finset.mem_coe, Finset.mem_erase, Finset.mem_inter,
                mem_neighborFinset]
              tauto
            rw [heq, Set.ncard_coe_finset]
            have h1 : (H.neighborFinset u ∩ B).card - 1 ≤
                ((H.neighborFinset u ∩ B).erase a_u).card := Finset.pred_card_le_card_erase
            have h2 := hAdeg u huA; omega
          have ht₁_ge3 : 3 ≤ t₁ := by
            rw [← hc₁, ← htriple_card]; exact Set.ncard_le_ncard htriple_sub (Set.toFinite I₁)
          dsimp only [S₀] at h0 h1_le
          omega
        · have hnx₁ : x ∉ I₁ := Set.disjoint_right.mp hBip.disjoint hx₂
          have hp₁ : p ∈ I₁ := hBip.symm.mem_of_mem_adj hx₂ hpx.symm
          have h0 : {z : S₀ | φ₀ z ∈ target x}.ncard = 0 := by
            have hemp : {z : S₀ | φ₀ z ∈ target x} = ∅ :=
              Set.eq_empty_iff_forall_notMem.mpr fun z hz ↦ by
                change φ₀ z ∈ target x at hz
                simp only [target, hxc, hnx₁, ↓reduceIte, Finset.mem_coe, Finset.mem_erase] at hz
                by_cases hzp : z.1 = p_s
                · exact hz.1 (edgeCopy_apply_left hpu hpu_adj z hzp)
                · exact hau_not_A ((edgeCopy_apply_right hpu hpu_adj z hzp) ▸ hz.2)
            rw [hemp, Set.ncard_empty]
          have hsub1 : {z ∈ (S₁ \ S₀) \ {x} | ¬ Disjoint (target z) (target x)} ⊆
              (I₂ \ L) \ {p_s, x} := by
            intro z hz
            have hz₂ : z ∈ I₂ := (Set.eq_univ_iff_forall.mp hcov z).resolve_left fun hz₁ ↦ by
              apply hz.2; simp only [target, hxc, hnx₁, hz₁, ↓reduceIte]
              by_cases hzc : z = c
              · simp only [hzc, ↓reduceIte, Set.disjoint_singleton_left, Finset.mem_coe]
                exact fun hvA ↦ hv₀A (Finset.mem_of_mem_erase hvA)
              · simp only [hzc, ↓reduceIte]
                exact Finset.disjoint_coe.mpr
                  (hdisjAB.symm.mono (Finset.erase_subset _ _) (Finset.erase_subset _ _))
            refine ⟨⟨hz₂, hS₁_sub hz.1.1.1⟩, fun hmem ↦ ?_⟩
            rcases hmem with rfl | rfl
            · exact hz.1.1.2 (Or.inl rfl)
            · exact hz.1.2 rfl
          have hpair_sub : ({p_s, x} : Set W) ⊆ I₂ \ L := by
            rintro z (rfl | rfl); exacts [⟨hp_I₂, hS₁_sub hpS₁⟩, ⟨hx₂, hS₁_sub hxS₁⟩]
          have h1_le : {z ∈ (S₁ \ S₀) \ {x} | ¬ Disjoint (target z) (target x)}.ncard ≤
              t₁ - 3 := by
            have hs := Set.ncard_sdiff_add_ncard_of_subset hpair_sub (Set.toFinite (I₂ \ L))
            rw [Set.ncard_pair hx_ne_p.symm] at hs
            dsimp only [L] at hs hsub1
            exact (Set.ncard_le_ncard hsub1 (Set.toFinite _)).trans (by omega)
          have hRHS : t₁ - 1 ≤ (H.neighborSet u ∩ target x).ncard := by
            by_cases hpc : p = c
            · have hp_not_S₀ : p ∉ S₀ := by
                rintro (rfl | rfl)
                · exact Set.disjoint_left.mp hBip.disjoint (hpc ▸ hc_I₁) hp_I₂
                · exact hu_ne_c (hpc ▸ rfl)
              have hu_eq : u = v₀ := by
                have hm := hu_not hp_not_S₀
                simp only [target, hpc, ↓reduceIte, Set.mem_singleton_iff] at hm; exact hm
              have heq : H.neighborSet u ∩ target x =
                  ((A.erase a_p : Finset (Fin n)) : Set (Fin n)) := by
                ext z; simp only [Set.mem_inter_iff, mem_neighborSet, target, hxc, hnx₁,
                  ↓reduceIte, Finset.mem_coe, and_iff_right_iff_imp]
                intro hzA; rw [hu_eq]
                exact (H.mem_neighborFinset v₀ z).mp
                  (Finset.mem_sdiff.mp (hAsub (Finset.mem_of_mem_erase hzA))).1
              rw [heq, Set.ncard_coe_finset]
              have h1 : A.card - 1 ≤ (A.erase a_p).card := Finset.pred_card_le_card_erase; omega
            · have huB : u ∈ B := by
                by_cases hpS₀ : p ∈ S₀
                · rcases hpS₀ with hpp | hpu'
                  · exact False.elim (Set.disjoint_left.mp hBip.disjoint (hpp ▸ hp₁) hp_I₂)
                  · rcases hau_B_or with hauB | huniq_u
                    · have hp_eq : p = u_s := hpu'
                      have hu_eq : u = a_u := (hu₀ (Or.inr hpu')).trans
                        (edgeCopy_apply_right hpu hpu_adj _ (hp_eq ▸ hpu.ne.symm))
                      exact hu_eq ▸ hauB
                    · exact False.elim (hx_ne_p (huniq_u x hxS₁ (hpu' ▸ hpx)))
                · have hm := hu_not hpS₀
                  simp only [target, hpc, hp₁, ↓reduceIte, Finset.mem_coe] at hm
                  exact Finset.mem_of_mem_erase hm
              have heq : H.neighborSet u ∩ target x =
                  (((H.neighborFinset u ∩ A).erase a_p : Finset (Fin n)) : Set (Fin n)) := by
                ext z; simp only [Set.mem_inter_iff, mem_neighborSet, target, hxc, hnx₁,
                  ↓reduceIte, Finset.mem_coe, Finset.mem_erase, Finset.mem_inter,
                  mem_neighborFinset]
                tauto
              rw [heq, Set.ncard_coe_finset]
              have h1 : (H.neighborFinset u ∩ A).card - 1 ≤
                  ((H.neighborFinset u ∩ A).erase a_p).card := Finset.pred_card_le_card_erase
              have h2 := hBdeg u huB; omega
          have ht₁_ge2 : 2 ≤ t₁ := by
            have hsub2 : ({c, u_s} : Set W) ⊆ I₁ := by rintro z (rfl | rfl) <;> assumption
            have := Set.ncard_le_ncard hsub2 (Set.toFinite I₁)
            rw [Set.ncard_pair hu_ne_c.symm, hc₁] at this; exact this
          dsimp only [S₀] at h0 h1_le
          omega)
  refine ⟨φ, ?_, ?_, ?_, fun x hx₁ hxc ↦ ?_, fun x hx₂ ↦ ?_⟩
  · have hcS₀ : c ∉ S₀ := by
      rintro (rfl | rfl)
      · exact Set.disjoint_left.mp hBip.disjoint hc_I₁ hp_I₂
      · exact hu_ne_c rfl
    simpa [target] using hφ_t ⟨c, hcS₁⟩ hcS₀
  · exact (hφ_S₀ ⟨p_s, Or.inl rfl⟩).trans (edgeCopy_apply_left hpu hpu_adj ⟨p_s, Or.inl rfl⟩ rfl)
  · exact (hφ_S₀ ⟨u_s, Or.inr rfl⟩).trans
      (edgeCopy_apply_right hpu hpu_adj ⟨u_s, Or.inr rfl⟩ hpu.ne.symm)
  · by_cases hxS₀ : x.1 ∈ S₀
    · rcases hxS₀ with hxp | hxu
      · exact False.elim (Set.disjoint_left.mp hBip.disjoint hx₁ (hxp ▸ hp_I₂))
      · rw [(Subtype.ext (show x.1 = u_s from hxu) : x = ⟨u_s, huS₁⟩), hφ_S₀ ⟨u_s, Or.inr rfl⟩]
        exact Finset.mem_insert.mpr
          (Or.inl (edgeCopy_apply_right hpu hpu_adj ⟨u_s, Or.inr rfl⟩ hpu.ne.symm))
    · have hm := hφ_t x hxS₀
      simp only [target, hxc, hx₁, ↓reduceIte, Finset.mem_coe] at hm
      exact Finset.mem_insert_of_mem (Finset.mem_of_mem_erase hm)
  · by_cases hxS₀ : x.1 ∈ S₀
    · rcases hxS₀ with hxp | hxu
      · rw [(Subtype.ext (show x.1 = p_s from hxp) : x = ⟨p_s, hpS₁⟩), hφ_S₀ ⟨p_s, Or.inl rfl⟩]
        exact Finset.mem_insert.mpr
          (Or.inl (edgeCopy_apply_left hpu hpu_adj ⟨p_s, Or.inl rfl⟩ rfl))
      · exact False.elim (Set.disjoint_left.mp hBip.disjoint (hxu ▸ hu_I₁) hx₂)
    · have hxc : x.1 ≠ c := fun h ↦ Set.disjoint_left.mp hBip.disjoint (h ▸ hc_I₁) hx₂
      have hm := hφ_t x hxS₀
      simp only [target, hxc, Set.disjoint_right.mp hBip.disjoint hx₂, ↓reduceIte,
        Finset.mem_coe] at hm
      exact Finset.mem_insert_of_mem (Finset.mem_of_mem_erase hm)

/-- Embeds a centered `(t₁, t₂)`-tree `T` into `H` when `H.degree v₀ = t₂ - 1`, a vertex
`w ∈ Hᶜ.neighborFinset v₀ \ Z` has `|N_H(v₀) ∪ N_H(w)| ≥ t₂ + 2 * t₁` and an `H`-neighbor in `A`,
and some `I₂`-leaf `ℓ₁` of `T` is not adjacent to `c` and its parent has only leaf children. -/
lemma exists_copy_of_center_and_noncenter_leaf_parent {W : Type*} [Finite W]
    {T : SimpleGraph W} {t₁ t₂ n : ℕ} (hT : IsUnbalancedTree T t₁ t₂) (ht₁ : 1 ≤ t₁)
    (h500 : 500 * t₁ ≤ t₂) {I₁ I₂ : Set W} (hBip : T.IsBipartiteWith I₁ I₂)
    (hcov : I₁ ∪ I₂ = Set.univ) (hc₁ : I₁.ncard = t₁) (hc₂ : I₂.ncard = t₂)
    {c : W} (hc_center : IsTreeCenter T I₂ t₂ c) (hn_lo : 2 * t₂ - 1 ≤ n)
    (H : SimpleGraph (Fin n)) [DecidableRel H.Adj]
    {Z A B : Finset (Fin n)} {v₀ w : Fin n}
    (hZdeg : ∀ v : ((Zᶜ : Finset (Fin n)) : Set (Fin n)),
      (n : ℝ) / 2 - 6 * (t₁ : ℝ) + 2 ≤
        ((H.induce ((Zᶜ : Finset (Fin n)) : Set (Fin n))).degree v : ℝ))
    (hv₀_eq : H.degree v₀ = t₂ - 1)
    (hAsub : A ⊆ H.neighborFinset v₀ \ Z) (hBsub : B ⊆ Hᶜ.neighborFinset v₀ \ Z)
    (hBne : B.Nonempty)
    (hwY₀ : w ∈ Hᶜ.neighborFinset v₀ \ Z)
    (hw_A : ∃ a₀ ∈ A, H.Adj w a₀)
    (hunion_ge : t₂ + 2 * t₁ ≤ (H.neighborFinset v₀ ∪ H.neighborFinset w).card)
    (hAdeg : ∀ a ∈ A, t₁ ≤ (H.neighborFinset a ∩ B).card)
    (hBdeg : ∀ b ∈ B, t₁ ≤ (H.neighborFinset b ∩ A).card)
    {ℓ₁ : W} (hℓ₁L : ℓ₁ ∈ treeLeavesInPart₂ T I₂) (hncℓ₁ : ¬ T.Adj c ℓ₁)
    (hall_leaf : ∀ x ∈ (treeLeavesInPart₂ T I₂)ᶜ,
      T.Adj (leafParent T ℓ₁) x → x = hT.isTree.treeParent c (leafParent T ℓ₁)) :
    T ⊑ H := by
  classical
  let L := treeLeavesInPart₂ T I₂
  obtain ⟨hc_I₁, hc_not_L, hLc_tree, hLc_card, _, hI₂_diff, hL_I₂_sum⟩ :=
    center_nonLeaf_setup hT ht₁ hBip hcov hc₁ hc₂ hc_center
  let u₀ : W := leafParent T ℓ₁
  have hℓ₁u₀ : T.Adj ℓ₁ u₀ := adj_leafParent_of_isLeaf hℓ₁L.1
  have hu₀_I₁ : u₀ ∈ I₁ := leafParent_mem_part₁ hBip hℓ₁L.1 hℓ₁L.2
  have hu₀_ne_c : u₀ ≠ c := fun h ↦ hncℓ₁ (h ▸ hℓ₁u₀.symm)
  let p₀ : W := hT.isTree.treeParent c u₀
  have hp₀u₀ : T.Adj p₀ u₀ := hT.isTree.adj_treeParent hu₀_ne_c
  have hp₀_I₂ : p₀ ∈ I₂ := hBip.mem_of_mem_adj hu₀_I₁ hp₀u₀.symm
  have hp₀_ne_c : p₀ ≠ c := fun h ↦ Set.disjoint_left.mp hBip.disjoint (h ▸ hc_I₁) hp₀_I₂
  have hp₀_not_L : p₀ ∉ L := fun hp₀L ↦ by
    have hp_par : hT.isTree.treeParent c p₀ = u₀ :=
      hp₀L.1.eq_of_adj (hT.isTree.adj_treeParent hp₀_ne_c).symm hp₀u₀
    have hd1 := hT.isTree.vertexLength_treeParent_add_one hu₀_ne_c
    have hd2 := hT.isTree.vertexLength_treeParent_add_one hp₀_ne_c
    simp only [vertexLength_def] at hd1 hd2
    change T.dist c p₀ + 1 = T.dist c u₀ at hd1
    rw [hp_par] at hd2; omega
  have hu₀_not_L : u₀ ∉ L := fun hu₀L ↦ Set.disjoint_left.mp hBip.disjoint hu₀_I₁ hu₀L.2
  obtain ⟨a₀, ha₀A, hwa₀⟩ := hw_A
  obtain ⟨φ, hφ_c, _, hφ_u₀, hφ_I₁, _⟩ := exists_copy_of_center_and_edge_seed hT ht₁ hBip
    hcov hc₁ hc₂ hc_center H hAsub hBsub hBne hAdeg hBdeg Set.Subset.rfl hLc_tree hc_not_L
    hp₀_not_L hu₀_not_L hp₀_I₂ hu₀_I₁ hu₀_ne_c hp₀u₀ hwa₀.symm (Or.inl ha₀A) hwY₀
    (Or.inr hall_leaf)
  exact exists_copy_of_hall_center_split hT ht₁ h500 hBip hcov hc₁ hc₂ hc_center hn_lo H hZdeg
    φ
    (fun _ _ _ p hp₁ hpc _ ↦ by
      rcases Finset.mem_insert.mp (hφ_I₁ p hp₁ hpc) with hfw | hfB'
      · exact Finset.mem_compl.mpr (Finset.mem_sdiff.mp (hfw ▸ hwY₀)).2
      · exact Finset.mem_compl.mpr (Finset.mem_sdiff.mp (hBsub hfB')).2)
    (fun L' hL'sub ⟨ℓ, hℓL', hℓc⟩ hlt ↦ by
      let U : Set (Fin n) :=
        {z : Fin n | ∃ p : (Lᶜ : Set W), (∃ ℓ ∈ L', T.Adj ℓ p.1) ∧ H.Adj (φ p) z}
      by_cases h_u₀ : ∃ ℓ ∈ L', T.Adj ℓ u₀
      · let M : Finset (Fin n) := H.neighborFinset v₀ ∪ H.neighborFinset w
        have hM_sub_U : (M : Set (Fin n)) ⊆ U := fun z hz ↦ by
          rcases Finset.mem_union.mp hz with hzv | hzw
          · exact ⟨⟨c, hc_not_L⟩, ⟨ℓ, hℓL', hℓc⟩, hφ_c ▸ (H.mem_neighborFinset v₀ z).mp hzv⟩
          · obtain ⟨ℓ', hℓ'L', hℓ'u⟩ := h_u₀
            exact ⟨⟨u₀, hu₀_not_L⟩, ⟨ℓ', hℓ'L', hℓ'u⟩, hφ_u₀ ▸ (H.mem_neighborFinset w z).mp hzw⟩
        have hpre_M : φ ⁻¹' (U ∩ M) ⊆ Subtype.val ⁻¹' ((Lᶜ : Set W) \ {c, u₀}) := by
          rintro x ⟨_, hxM⟩
          refine ⟨x.2, fun hx_cu ↦ ?_⟩
          have hxM' : φ x ∈ H.neighborFinset v₀ ∪ H.neighborFinset w := hxM
          rcases hx_cu with hxc | hxu
          · rw [(congrArg φ (Subtype.ext hxc)).trans hφ_c] at hxM'
            rcases Finset.mem_union.mp hxM' with hv1 | hv2
            · exact H.notMem_neighborFinset_self v₀ hv1
            · exact ((Hᶜ.mem_neighborFinset v₀ w).mp (Finset.mem_sdiff.mp hwY₀).1).2
                ((H.mem_neighborFinset w v₀).mp hv2).symm
          · rw [(congrArg φ (Subtype.ext (show x.1 = u₀ from hxu))).trans hφ_u₀] at hxM'
            rcases Finset.mem_union.mp hxM' with hw1 | hw2
            · exact ((Hᶜ.mem_neighborFinset v₀ w).mp (Finset.mem_sdiff.mp hwY₀).1).2
                ((H.mem_neighborFinset v₀ w).mp hw1)
            · exact H.notMem_neighborFinset_self w hw2
        have hpre_M_card : (φ ⁻¹' (U ∩ M)).ncard ≤ 2 * t₁ - 3 := by
          have hs := Set.ncard_sdiff_add_ncard_of_subset
            (by rintro z (rfl | rfl); exacts [hc_not_L, hu₀_not_L] : ({c, u₀} : Set W) ⊆ Lᶜ)
            (Set.toFinite (Lᶜ : Set W))
          rw [Set.ncard_pair hu₀_ne_c.symm] at hs
          have hdiff : ((Lᶜ : Set W) \ {c, u₀}).ncard ≤ 2 * t₁ - 3 := by
            change ((Lᶜ : Set W) \ {c, u₀}).ncard + 2 = (treeLeavesInPart₂ T I₂)ᶜ.ncard at hs
            omega
          rw [← Set.ncard_image_of_injective _ Subtype.val_injective]
          exact (Set.ncard_le_ncard
            (by rintro y ⟨x, hx, rfl⟩; exact hpre_M hx) (Set.toFinite _)).trans hdiff
        have hL'_le : L'.ncard ≤ (treeLeavesInPart₂ T I₂).ncard :=
          Set.ncard_le_ncard hL'sub (Set.toFinite L)
        have hunion_M : t₂ + 2 * t₁ ≤ M.card := hunion_ge
        exact not_lt.mpr (hall_bound_of_subset_U φ φ.injective hM_sub_U (by omega)) hlt
      · have hL'_le : L'.ncard ≤ (treeLeavesInPart₂ T I₂).ncard - 1 := by
          have hs := Set.ncard_sdiff_add_ncard_of_subset
            (Set.singleton_subset_iff.mpr hℓ₁L) (Set.toFinite L)
          rw [Set.ncard_singleton] at hs
          have hsub' : L' ⊆ L \ {ℓ₁} := fun ℓ' hℓ' ↦
            ⟨hL'sub hℓ', fun h ↦ h_u₀ ⟨ℓ', hℓ', h ▸ hℓ₁u₀⟩⟩
          change (L \ {ℓ₁}).ncard + 1 = (treeLeavesInPart₂ T I₂).ncard at hs
          exact (Set.ncard_le_ncard hsub' (Set.toFinite _)).trans (by omega)
        let M : Finset (Fin n) := H.neighborFinset v₀
        have hM_sub_U : (M : Set (Fin n)) ⊆ U := fun z hz ↦
          ⟨⟨c, hc_not_L⟩, ⟨ℓ, hℓL', hℓc⟩, hφ_c ▸ (H.mem_neighborFinset v₀ z).mp hz⟩
        have hpre_M : φ ⁻¹' (U ∩ M) ⊆ Subtype.val ⁻¹' (I₂ \ L) := by
          rintro x ⟨_, hxM⟩
          have hxM' : φ x ∈ H.neighborFinset v₀ := hxM
          rcases Set.eq_univ_iff_forall.mp hcov x.1 with hx₁ | hx₂
          · by_cases hxc : x.1 = c
            · exact False.elim (H.notMem_neighborFinset_self v₀
                (((congrArg φ (Subtype.ext hxc)).trans hφ_c) ▸ hxM'))
            · have hfY : φ x ∈ Hᶜ.neighborFinset v₀ \ Z := by
                rcases Finset.mem_insert.mp (hφ_I₁ x hx₁ hxc) with hfw | hfB'
                exacts [hfw ▸ hwY₀, hBsub hfB']
              exact False.elim (((Hᶜ.mem_neighborFinset v₀ _).mp
                (Finset.mem_sdiff.mp hfY).1).2 ((H.mem_neighborFinset v₀ _).mp hxM'))
          · exact ⟨hx₂, x.2⟩
        have hpre_M_card : (φ ⁻¹' (U ∩ M)).ncard ≤ (I₂ \ treeLeavesInPart₂ T I₂).ncard := by
          rw [← Set.ncard_image_of_injective _ Subtype.val_injective]
          exact Set.ncard_le_ncard (by rintro y ⟨x, hx, rfl⟩; exact hpre_M hx) (Set.toFinite _)
        have hM_card : M.card = t₂ - 1 := (H.card_neighborFinset_eq_degree v₀).trans hv₀_eq
        have hL_pos : 1 ≤ (treeLeavesInPart₂ T I₂).ncard :=
          (Set.ncard_pos (Set.toFinite L)).mpr ⟨ℓ₁, hℓ₁L⟩
        exact not_lt.mpr (hall_bound_of_subset_U φ φ.injective hM_sub_U (by omega)) hlt)

/-- Embeds a centered `(t₁, t₂)`-tree `T` into `H` on `n = 2 * t₂ - 1` vertices (`Δ(T) < t₂`)
when `H.degree v₀ = t₂ - 1`, `T` falls in the deep-branch case `p₂ ∈ (I₂ \ L) \ N(c)`, and some
`w ∈ Hᶜ.neighborFinset v₀ \ Z` has an `H`-neighbor in `B` and satisfies
`|N_H(v₀) ∪ N_H(w)| ≥ t₂ + 2 * t₁`. -/
lemma exists_copy_of_center_deep_branch_union_large {W : Type*} [Finite W]
    {T : SimpleGraph W} {t₁ t₂ n : ℕ} (hT : IsUnbalancedTree T t₁ t₂) (ht₁ : 1 ≤ t₁)
    (h500 : 500 * t₁ ≤ t₂) {I₁ I₂ : Set W} (hBip : T.IsBipartiteWith I₁ I₂)
    (hcov : I₁ ∪ I₂ = Set.univ) (hc₁ : I₁.ncard = t₁) (hc₂ : I₂.ncard = t₂)
    {c : W} (hc_center : IsTreeCenter T I₂ t₂ c)
    (H : SimpleGraph (Fin n)) [DecidableRel H.Adj]
    {Z A B : Finset (Fin n)} {v₀ w : Fin n}
    (hZdeg : ∀ v : ((Zᶜ : Finset (Fin n)) : Set (Fin n)),
      (n : ℝ) / 2 - 6 * (t₁ : ℝ) + 2 ≤
        ((H.induce ((Zᶜ : Finset (Fin n)) : Set (Fin n))).degree v : ℝ))
    (hv₀_eq : H.degree v₀ = t₂ - 1) (hn_eq : n = 2 * t₂ - 1)
    (hAsub : A ⊆ H.neighborFinset v₀ \ Z) (hBsub : B ⊆ Hᶜ.neighborFinset v₀ \ Z)
    (hBne : B.Nonempty)
    (hwY₀ : w ∈ Hᶜ.neighborFinset v₀ \ Z)
    (hw_B : ∃ b₀ ∈ B, H.Adj w b₀)
    (hunion_ge : t₂ + 2 * t₁ ≤ (H.neighborFinset v₀ ∪ H.neighborFinset w).card)
    (hAdeg : ∀ a ∈ A, t₁ ≤ (H.neighborFinset a ∩ B).card)
    (hBdeg : ∀ b ∈ B, t₁ ≤ (H.neighborFinset b ∩ A).card)
    {p₂ : W} (hp₂_I₂L : p₂ ∈ I₂ \ treeLeavesInPart₂ T I₂) (hncp₂ : ¬ T.Adj c p₂)
    (hu₁_p₂ : T.Adj (hT.isTree.treeParent c p₂) p₂)
    (hu₁_I₁ : hT.isTree.treeParent c p₂ ∈ I₁)
    (hu₁_ne_c : hT.isTree.treeParent c p₂ ≠ c)
    (hC_leaf : ∀ u ∈ T.neighborSet p₂ \ {hT.isTree.treeParent c p₂},
      T.IsLeaf u ∧ u ∈ I₁ \ {c}) :
    T ⊑ H := by
  classical
  let L := treeLeavesInPart₂ T I₂
  obtain ⟨hc_I₁, hc_not_L, hLc_tree, hLc_card, _, hI₂_diff, hL_I₂_sum⟩ :=
    center_nonLeaf_setup hT ht₁ hBip hcov hc₁ hc₂ hc_center
  let u₁ : W := hT.isTree.treeParent c p₂
  let C_p₂ : Set W := T.neighborSet p₂ \ {u₁}
  let S₁ : Set W := (Lᶜ : Set W) \ C_p₂
  have hS₁_sub_Lc : S₁ ⊆ (Lᶜ : Set W) := Set.sdiff_subset
  have hS₁_tree : (T.induce S₁).IsTree := by
    have heq : S₁ = ((L ∪ C_p₂)ᶜ : Set W) := by ext z; simp [S₁]
    rw [heq]
    refine IsTree.induce_compl_of_subset_leafSet hT.isTree ?_ ⟨c, fun h ↦ by
      rcases h with hcL | hcC; exacts [hc_not_L hcL, (hC_leaf c hcC).2.2 rfl]⟩
    rintro z (hzL | hzC); exacts [hzL.1, (hC_leaf z hzC).1]
  have hp₂S₁ : p₂ ∈ S₁ := ⟨hp₂_I₂L.2, fun hzC ↦
    Set.disjoint_left.mp hBip.disjoint (hC_leaf p₂ hzC).2.1 hp₂_I₂L.1⟩
  have hu₁S₁ : u₁ ∈ S₁ := ⟨fun huL ↦ Set.disjoint_left.mp hBip.disjoint hu₁_I₁ huL.2,
    fun huC ↦ huC.2 rfl⟩
  have hcS₁ : c ∈ S₁ := ⟨hc_not_L, fun hcC ↦ (hC_leaf c hcC).2.2 rfl⟩
  obtain ⟨b₀, hb₀B, hwb₀⟩ := hw_B
  obtain ⟨φ₁, hφ₁_c, hφ₁_p₂, _, hφ₁_I₁, hφ₁_I₂⟩ := exists_copy_of_center_and_edge_seed hT ht₁ hBip
    hcov hc₁ hc₂ hc_center H hAsub hBsub hBne hAdeg hBdeg hS₁_sub_Lc hS₁_tree hcS₁
    hp₂S₁ hu₁S₁ hp₂_I₂L.1 hu₁_I₁ hu₁_ne_c hu₁_p₂.symm hwb₀
    (Or.inr ⟨hwY₀, hncp₂, fun x hxS₁ hp₂x ↦ by
      by_contra hxu₁; exact hxS₁.2 ⟨hp₂x, hxu₁⟩⟩)
    (hBsub hb₀B) (Or.inl hb₀B)
  let U_leaf : Set (Fin n) :=
    (((H.neighborFinset w \ H.neighborFinset v₀).erase v₀ : Finset (Fin n)) : Set (Fin n))
  have hU_leaf_card : 2 * t₁ ≤ U_leaf.ncard := by
    dsimp only [U_leaf]; rw [Set.ncard_coe_finset]
    have h1 : (H.neighborFinset w \ H.neighborFinset v₀).card - 1 ≤
        ((H.neighborFinset w \ H.neighborFinset v₀).erase v₀).card :=
      Finset.pred_card_le_card_erase
    have h2 := Finset.card_sdiff_add_card_eq_card (Finset.subset_union_left :
      H.neighborFinset v₀ ⊆ H.neighborFinset v₀ ∪ H.neighborFinset w)
    have h3 : (H.neighborFinset v₀ ∪ H.neighborFinset w) \ H.neighborFinset v₀ =
        H.neighborFinset w \ H.neighborFinset v₀ := by ext z; simp
    rw [h3, H.card_neighborFinset_eq_degree, hv₀_eq] at h2; omega
  obtain ⟨φ, hφ_S₁, hφ_C⟩ := exists_extend_forest_copy_greedy hT.isTree hS₁_tree hLc_tree
    hS₁_sub_Lc φ₁ (fun _ ↦ U_leaf)
    (fun x ⟨hxLc, hxS₁⟩ p _ hpx u hu₀ _ ↦ by
      have hxC : x ∈ C_p₂ := by_contra fun hnC ↦ hxS₁ ⟨hxLc, hnC⟩
      have hpx_eq : p = p₂ := (hC_leaf x hxC).1.eq_of_adj hpx.symm hxC.1.symm
      have hu_eq : u = w := (hu₀ (hpx_eq ▸ hp₂S₁)).trans
        ((congrArg φ₁ (Subtype.ext hpx_eq)).trans hφ₁_p₂)
      have heq_nbr : H.neighborSet u ∩ U_leaf = U_leaf := by
        ext z; simp only [Set.mem_inter_iff, mem_neighborSet, U_leaf, Finset.mem_coe,
          Finset.mem_erase, Finset.mem_sdiff, mem_neighborFinset, and_iff_right_iff_imp]
        intro hz; exact hu_eq ▸ hz.2.1
      rw [heq_nbr]
      have h0_le : {z : S₁ | φ₁ z ∈ U_leaf}.ncard ≤ S₁.ncard :=
        (Set.ncard_le_ncard (Set.subset_univ _) (Set.toFinite _)).trans_eq
          ((Set.ncard_univ S₁).trans (Nat.card_coe_set_eq S₁))
      have h1_le : {z ∈ ((Lᶜ : Set W) \ S₁) \ {x} | ¬ Disjoint U_leaf U_leaf}.ncard ≤
          (((Lᶜ : Set W) \ S₁) \ {x}).ncard :=
        Set.ncard_le_ncard (fun z hz ↦ hz.1) (Set.toFinite _)
      have hsplit1 := Set.ncard_sdiff_add_ncard_of_subset hS₁_sub_Lc (Set.toFinite (Lᶜ : Set W))
      have hsplit2 := Set.ncard_sdiff_add_ncard_of_subset
        (Set.singleton_subset_iff.mpr (show x ∈ (Lᶜ : Set W) \ S₁ from ⟨hxLc, hxS₁⟩))
        (Set.toFinite ((Lᶜ : Set W) \ S₁))
      rw [Set.ncard_singleton] at hsplit2
      change ((Lᶜ : Set W) \ S₁).ncard + S₁.ncard = (treeLeavesInPart₂ T I₂)ᶜ.ncard at hsplit1
      change {z : S₁ | φ₁ z ∈ U_leaf}.ncard +
        {z ∈ ((treeLeavesInPart₂ T I₂)ᶜ \ S₁) \ {x} | ¬ Disjoint U_leaf U_leaf}.ncard <
        U_leaf.ncard
      change {z ∈ ((treeLeavesInPart₂ T I₂)ᶜ \ S₁) \ {x} | ¬ Disjoint U_leaf U_leaf}.ncard ≤
        (((Lᶜ : Set W) \ S₁) \ {x}).ncard at h1_le
      omega)
  exact exists_copy_of_hall_center_split hT ht₁ h500 hBip hcov hc₁ hc₂ hc_center (by omega)
    H hZdeg φ
    (fun L' hL'sub _ p hp₁ hpc ⟨ℓ, hℓL', hℓp⟩ ↦ by
      by_cases hpS₁ : p.1 ∈ S₁
      · rw [hφ_S₁ ⟨p.1, hpS₁⟩]
        rcases Finset.mem_insert.mp (hφ₁_I₁ ⟨p.1, hpS₁⟩ hp₁ hpc) with rfl | h
        · exact Finset.mem_compl.mpr (Finset.mem_sdiff.mp (hBsub hb₀B)).2
        · exact Finset.mem_compl.mpr (Finset.mem_sdiff.mp (hBsub h)).2
      · have hpC : p.1 ∈ C_p₂ := by_contra fun hnC ↦ hpS₁ ⟨p.2, hnC⟩
        have hℓ_eq : ℓ = p₂ := (hC_leaf p.1 hpC).1.eq_of_adj hℓp.symm hpC.1.symm
        exact False.elim (hp₂_I₂L.2 (hℓ_eq ▸ hL'sub hℓL')))
    (fun L' hL'sub ⟨ℓ₀, hℓ₀L', hℓ₀c⟩ hlt ↦ by
      let U : Set (Fin n) :=
        {z : Fin n | ∃ p : (Lᶜ : Set W), (∃ ℓ ∈ L', T.Adj ℓ p.1) ∧ H.Adj (φ p) z}
      let M : Finset (Fin n) := H.neighborFinset v₀
      have hM_sub_U : (M : Set (Fin n)) ⊆ U := fun z hz ↦
        ⟨⟨c, hc_not_L⟩, ⟨ℓ₀, hℓ₀L', hℓ₀c⟩,
          ((hφ_S₁ ⟨c, hcS₁⟩).trans hφ₁_c).symm ▸ (H.mem_neighborFinset v₀ z).mp hz⟩
      have hpre_M : φ ⁻¹' (U ∩ M) ⊆ Subtype.val ⁻¹' ((I₂ \ L) \ {p₂}) := by
        rintro x ⟨_, hxM⟩
        have hxM' : φ x ∈ H.neighborFinset v₀ := hxM
        by_cases hxS₁ : x.1 ∈ S₁
        · rw [hφ_S₁ ⟨x.1, hxS₁⟩] at hxM'
          rcases Set.eq_univ_iff_forall.mp hcov x.1 with hx₁ | hx₂
          · by_cases hxc : x.1 = c
            · have hφx : φ₁ ⟨x.1, hxS₁⟩ = v₀ :=
                (congrArg φ₁ (Subtype.ext (show (⟨x.1, hxS₁⟩ : S₁).1 = c from hxc))).trans hφ₁_c
              exact False.elim (H.notMem_neighborFinset_self v₀ (hφx ▸ hxM'))
            · have hfB' : φ₁ ⟨x.1, hxS₁⟩ ∈ B := by
                rcases Finset.mem_insert.mp (hφ₁_I₁ ⟨x.1, hxS₁⟩ hx₁ hxc) with rfl | h
                exacts [hb₀B, h]
              exact False.elim (((Hᶜ.mem_neighborFinset v₀ _).mp
                (Finset.mem_sdiff.mp (hBsub hfB')).1).2 ((H.mem_neighborFinset v₀ _).mp hxM'))
          · refine ⟨⟨hx₂, x.2⟩, fun hxp₂ ↦ ?_⟩
            have hφx : φ₁ ⟨x.1, hxS₁⟩ = w :=
              (congrArg φ₁ (Subtype.ext (show (⟨x.1, hxS₁⟩ : S₁).1 = p₂ from hxp₂))).trans
                hφ₁_p₂
            exact ((Hᶜ.mem_neighborFinset v₀ w).mp (Finset.mem_sdiff.mp hwY₀).1).2
              ((H.mem_neighborFinset v₀ w).mp (hφx ▸ hxM'))
        · have hxU := hφ_C x hxS₁
          simp only [U_leaf, Finset.mem_coe, Finset.mem_erase, Finset.mem_sdiff,
            mem_neighborFinset] at hxU
          exact False.elim (hxU.2.2 ((H.mem_neighborFinset v₀ _).mp hxM'))
      have hpre_M_card : (φ ⁻¹' (U ∩ M)).ncard ≤ (I₂ \ treeLeavesInPart₂ T I₂).ncard - 1 := by
        have hs := Set.ncard_sdiff_add_ncard_of_subset
          (Set.singleton_subset_iff.mpr hp₂_I₂L) (Set.toFinite (I₂ \ L))
        rw [Set.ncard_singleton] at hs
        rw [← Set.ncard_image_of_injective _ Subtype.val_injective]
        have himg : Subtype.val '' (φ ⁻¹' (U ∩ M)) ⊆ (I₂ \ L) \ {p₂} := by
          rintro y ⟨x, hx, rfl⟩; exact hpre_M hx
        change ((I₂ \ L) \ {p₂}).ncard + 1 = (I₂ \ treeLeavesInPart₂ T I₂).ncard at hs
        exact (Set.ncard_le_ncard himg (Set.toFinite _)).trans (by omega)
      have hL'_le : L'.ncard ≤ (treeLeavesInPart₂ T I₂).ncard :=
        Set.ncard_le_ncard hL'sub (Set.toFinite L)
      have hM_card : M.card = t₂ - 1 := (H.card_neighborFinset_eq_degree v₀).trans hv₀_eq
      have hI₂L_pos : 1 ≤ (I₂ \ treeLeavesInPart₂ T I₂).ncard :=
        (Set.ncard_pos (Set.toFinite (I₂ \ L))).mpr ⟨p₂, hp₂_I₂L⟩
      exact not_lt.mpr (hall_bound_of_subset_U φ φ.injective hM_sub_U (by omega)) hlt)

/-- Embeds a centered `(t₁, t₂)`-tree `T` into `H` on `n = 2 * t₂ - 1` vertices (`Δ(T) < t₂`)
when `H.degree v₀ = t₂ - 1` and some `w ∈ Hᶜ.neighborFinset v₀ \ Z` has `H`-neighbors in both
sides `A, B` of a bipartite core and satisfies `|N_H(v₀) ∪ N_H(w)| ≥ t₂ + 2 * t₁`. -/
lemma exists_copy_of_center_and_pair_union_large {W : Type*} [Fintype W]
    {T : SimpleGraph W} {t₁ t₂ n : ℕ} (hT : IsUnbalancedTree T t₁ t₂) (ht₁ : 1 ≤ t₁)
    (h500 : 500 * t₁ ≤ t₂) {I₁ I₂ : Set W} (hBip : T.IsBipartiteWith I₁ I₂)
    (hcov : I₁ ∪ I₂ = Set.univ) (hc₁ : I₁.ncard = t₁) (hc₂ : I₂.ncard = t₂)
    {c : W} (hc_center : IsTreeCenter T I₂ t₂ c)
    (hn_deg : ∀ [DecidableRel T.Adj], n = 2 * t₂ - 1 → T.maxDegree < t₂)
    (H : SimpleGraph (Fin n)) [DecidableRel H.Adj]
    {Z A B : Finset (Fin n)} {v₀ w : Fin n}
    (hZdeg : ∀ v : ((Zᶜ : Finset (Fin n)) : Set (Fin n)),
      (n : ℝ) / 2 - 6 * (t₁ : ℝ) + 2 ≤
        ((H.induce ((Zᶜ : Finset (Fin n)) : Set (Fin n))).degree v : ℝ))
    (hv₀_eq : H.degree v₀ = t₂ - 1) (hn_eq : n = 2 * t₂ - 1)
    (hAsub : A ⊆ H.neighborFinset v₀ \ Z) (hBsub : B ⊆ Hᶜ.neighborFinset v₀ \ Z)
    (hBne : B.Nonempty)
    (hwY₀ : w ∈ Hᶜ.neighborFinset v₀ \ Z)
    (hw_adj : (∃ a₀ ∈ A, H.Adj w a₀) ∧ (∃ b₀ ∈ B, H.Adj w b₀))
    (hunion_ge : t₂ + 2 * t₁ ≤ (H.neighborFinset v₀ ∪ H.neighborFinset w).card)
    (hAdeg : ∀ a ∈ A, t₁ ≤ (H.neighborFinset a ∩ B).card)
    (hBdeg : ∀ b ∈ B, t₁ ≤ (H.neighborFinset b ∩ A).card) :
    T ⊑ H := by
  classical
  have hmaxT : T.maxDegree < t₂ := hn_deg hn_eq
  have hNc_le : (T.neighborSet c).ncard ≤ t₂ - 1 := by
    rw [T.ncard_neighborSet]; have := T.degree_le_maxDegree c; omega
  rcases exists_noncenter_leaf_parent_or_deep_branch hT hBip hcov hc₂ hc_center hNc_le with
    ⟨ℓ₁, hℓ₁L, hncℓ₁, hall_leaf⟩ | ⟨p₂, ⟨hp₂_I₂L, hncp₂⟩, hu₁_p₂, hu₁_I₁, hu₁_ne_c, hC_leaf⟩
  · exact exists_copy_of_center_and_noncenter_leaf_parent hT ht₁ h500 hBip hcov hc₁ hc₂
      hc_center (by omega) H hZdeg hv₀_eq hAsub hBsub hBne hwY₀ hw_adj.1 hunion_ge
      hAdeg hBdeg hℓ₁L hncℓ₁ hall_leaf
  · exact exists_copy_of_center_deep_branch_union_large hT ht₁ h500 hBip hcov hc₁ hc₂
      hc_center H hZdeg hv₀_eq hn_eq hAsub hBsub hBne hwY₀ hw_adj.2 hunion_ge
      hAdeg hBdeg hp₂_I₂L hncp₂ hu₁_p₂ hu₁_I₁ hu₁_ne_c hC_leaf


end BranchA

end Papers.arxiv_2606_11410
