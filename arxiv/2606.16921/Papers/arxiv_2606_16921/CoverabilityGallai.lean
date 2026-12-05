module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Eli Berger, Ron Holzman, "A sharp bound on the integrality gap in the 3-set cover problem",
arXiv:2606.16921 (v1), https://arxiv.org/abs/2606.16921. Original paper copyright (c) 2026
Eli Berger, Ron Holzman, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2606_16921.CoverabilityShortening

/-!
# Gallai–Edmonds Decomposition Transport Under Component Contraction

This module formalizes the behavior of the Gallai–Edmonds decomposition under contracting a subset
`X ⊆ K` of a factor-critical component `K` when `G[K \ X]` admits a perfect matching, for
Subsection 3.3 of Eli Berger and Ron Holzman,
*A sharp bound on the integrality gap in the $3$-set cover problem* (`arXiv:2606.16921v1`).

## Main declarations

- **Gallai–Edmonds component contraction**:
  `Papers.arxiv_2606_16921.gallaiEdmonds_contract_comp`.

## Source correspondence

Corresponds to Subsection 3.3 (equations (486)–(489)) of
`3_cover.tex` (`arXiv:2606.16921v1`), under standard Lean axioms.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2606_16921

open scoped Finset _root_.Hypergraph
open _root_.Papers.arxiv_2606_16921.Hypergraph _root_.Papers.arxiv_2606_16921.SimpleGraph
open _root_.SimpleGraph (matchedOn matchedOn_def even_matchedOn unmatchedOn unmatchedOn_def
  matchedOn_add_unmatchedOn)

universe u

section GallaiEdmondsContract

variable {V : Type*}

/-- Contracting a nonempty subset `X ⊆ K` of a Gallai–Edmonds component `K` such that `H[K \ X]`
has a perfect matching preserves `A(H, univ)` (under `contractVert X`) and replaces `K` by
`{none} ∪ contractVert X '' (K \ X)` in `gallaiEdmondsComps`. -/
lemma gallaiEdmonds_contract_comp [Fintype V] [DecidableEq V]
    (H_sub : SimpleGraph V) {K : Finset V} (hK : K ∈ H_sub.gallaiEdmondsComps Finset.univ)
    {X : Set V} (hXK : X ⊆ (K : Set V)) (hXne : X.Nonempty)
    (hpm_K : ∃ M : (H_sub.induce ((K : Set V) \ X)).Subgraph, M.IsPerfectMatching)
    [DecidablePred (· ∉ X)]
    [Fintype (Option {v : V // v ∉ X})] [DecidableEq (Option {v : V // v ∉ X})] :
    (contract H_sub X).gallaiEdmondsA Finset.univ =
      (H_sub.gallaiEdmondsA Finset.univ).image (contractVert X) ∧
    (contract H_sub X).gallaiEdmondsComps Finset.univ =
      insert (insert none ((K.filter (· ∉ X)).image (contractVert X)))
        (((H_sub.gallaiEdmondsComps Finset.univ).erase K).image
          (fun L ↦ L.image (contractVert X))) := by
  classical
  let V' := Option {v : V // v ∉ X}
  let H' := contract H_sub X
  let A := H_sub.gallaiEdmondsA Finset.univ
  let Comps := H_sub.gallaiEdmondsComps Finset.univ
  let C := gallaiEdmondsC H_sub Finset.univ
  let D := H_sub.gallaiEdmondsD Finset.univ
  let A' : Finset V' := A.image (contractVert X)
  let K' : Finset V' := insert none ((K.filter (· ∉ X)).image (contractVert X))
  let Comps' : Finset (Finset V') :=
    insert K' ((Comps.erase K).image (fun L ↦ L.image (contractVert X)))
  let C' : Finset V' := C.image (contractVert X)
  let D' : Finset V' := Comps'.biUnion id
  obtain ⟨hCbasic, hCclosed, hCdisj, hCun⟩ := H_sub.gallaiEdmondsComps_props Finset.univ
  have hKD : K ⊆ D := (hCbasic K hK).2.1
  have hX_disj_D_compl : ∀ v : V, v ∉ K → v ∉ X := fun v hvK hvX ↦ hvK (hXK hvX)
  have hX_disj_A : ∀ a ∈ A, a ∉ X := fun a ha ↦
    hX_disj_D_compl a (fun haK ↦
      Finset.disjoint_left.mp (H_sub.disjoint_gallaiEdmondsD_gallaiEdmondsA Finset.univ)
        (hKD haK) ha)
  have hX_disj_C : ∀ c ∈ C, c ∉ X := fun c hc ↦
    hX_disj_D_compl c (fun hcK ↦
      Finset.disjoint_left.mp (disjoint_gallaiEdmondsD_gallaiEdmondsC H_sub Finset.univ)
        (hKD hcK) hc)
  have hX_disj_L : ∀ L ∈ Comps.erase K, ∀ v ∈ L, v ∉ X := by
    intro L hL v hvL
    obtain ⟨hLK, hLComps⟩ := Finset.mem_erase.mp hL
    exact hX_disj_D_compl v fun hvK ↦
      Finset.disjoint_left.mp (hCdisj hLComps hK hLK) hvL hvK
  have hK'_fc : (H'.induce (K' : Set V')).IsFactorCritical := by
    let X_K : Set (K : Set V) := {u : (K : Set V) | u.1 ∈ X}
    have hXK_ne : X_K.Nonempty := by
      obtain ⟨x₀, hx₀⟩ := hXne
      exact ⟨⟨x₀, hXK hx₀⟩, hx₀⟩
    have hpm_XK : ∃ M : ((H_sub.induce (K : Set V)).induce X_Kᶜ).Subgraph, M.IsPerfectMatching :=
      exists_pm_of_bij
        (fun x ↦ ⟨⟨x.1, x.2.1⟩, x.2.2⟩)
        (fun y ↦ ⟨y.1.1, ⟨y.1.2, y.2⟩⟩)
        (fun _ ↦ rfl) (fun _ ↦ rfl) (fun _ _ ↦ Iff.rfl) hpm_K
    have hcontract_fc : (contract (H_sub.induce (K : Set V)) X_K).IsFactorCritical :=
      IsFactorCritical.contract_of_hasPerfectMatching
        (gallaiEdmonds_comp_isFactorCritical hK) hpm_XK
    let isoK : contract (H_sub.induce (K : Set V)) X_K ≃g H'.induce (K' : Set V') :=
      { toEquiv :=
          { toFun := fun w ↦ match w with
              | none => ⟨none, Finset.mem_coe.mpr (Finset.mem_insert_self _ _)⟩
              | some u => ⟨some ⟨u.1.1, u.2⟩, Finset.mem_coe.mpr (Finset.mem_insert_of_mem
                  (Finset.mem_image.mpr ⟨u.1.1, Finset.mem_filter.mpr ⟨u.1.2, u.2⟩,
                    contractVert_of_notMem (X := X) u.2⟩))⟩
            invFun := fun z ↦ match z with
              | ⟨none, _⟩ => none
              | ⟨some u, hz⟩ =>
                have huK : u.1 ∈ K := by
                  rcases Finset.mem_insert.mp (Finset.mem_coe.mp hz) with h | h
                  · cases h
                  · obtain ⟨v, hv, hveq⟩ := Finset.mem_image.mp h
                    rw [contractVert_of_notMem (Finset.mem_filter.mp hv).2] at hveq
                    have hueq : u = ⟨v, (Finset.mem_filter.mp hv).2⟩ :=
                      (Option.some.inj hveq).symm
                    rw [hueq]; exact (Finset.mem_filter.mp hv).1
                some ⟨⟨u.1, huK⟩, u.2⟩
            left_inv := fun w ↦ by cases w <;> rfl
            right_inv := fun z ↦ by rcases z with ⟨_ | u, hz⟩ <;> rfl }
        map_rel_iff' := by
          intro a b
          rcases a with _ | u <;> rcases b with _ | w
          · exact Iff.rfl
          · constructor
            · rintro ⟨v, hvX, hvw⟩
              exact ⟨⟨v, hXK hvX⟩, hvX, hvw⟩
            · rintro ⟨v, hvX, hvw⟩
              exact ⟨v.1, hvX, hvw⟩
          · constructor
            · rintro ⟨v, hvX, huv⟩
              exact ⟨⟨v, hXK hvX⟩, hvX, huv⟩
            · rintro ⟨v, hvX, huv⟩
              exact ⟨v.1, hvX, huv⟩
          · exact Iff.rfl }
    intro v
    obtain ⟨M, hM⟩ := hcontract_fc (isoK.symm v)
    let isoDel : (contract (H_sub.induce (K : Set V)) X_K).induce ({isoK.symm v}ᶜ : Set _) ≃g
        (H'.induce (K' : Set V')).induce ({v}ᶜ : Set _) :=
      { toEquiv :=
          { toFun := fun x ↦ ⟨isoK x.1, fun h ↦
              x.2 (Set.mem_singleton_iff.mpr
                (isoK.injective ((Set.mem_singleton_iff.mp h).trans
                  (isoK.apply_symm_apply v).symm)))⟩
            invFun := fun y ↦ ⟨isoK.symm y.1, fun h ↦ y.2 (Set.mem_singleton_iff.mpr (by
              have := congrArg isoK (Set.mem_singleton_iff.mp h)
              simpa [isoK.apply_symm_apply] using this))⟩
            left_inv := fun x ↦ Subtype.ext (isoK.symm_apply_apply x.1)
            right_inv := fun y ↦ Subtype.ext (isoK.apply_symm_apply y.1) }
        map_rel_iff' := by
          intro x y
          exact isoK.map_rel_iff }
    exact (exists_isPerfectMatching_iff_of_iso isoDel).mp ⟨M, hM⟩
  have hL'_fc : ∀ L ∈ Comps.erase K,
      (H'.induce ((L.image (contractVert X) : Finset V') : Set V')).IsFactorCritical := by
    intro L hL
    have hLComps : L ∈ Comps := (Finset.mem_erase.mp hL).2
    let isoL : H_sub.induce (L : Set V) ≃g
        H'.induce ((L.image (contractVert X) : Finset V') : Set V') :=
      { toEquiv :=
          { toFun := fun u ↦ ⟨contractVert X u.1,
              Finset.mem_coe.mpr (Finset.mem_image_of_mem _ u.2)⟩
            invFun := fun z ↦
              have hex : ∃ v ∈ L, contractVert X v = z.1 :=
                Finset.mem_image.mp (Finset.mem_coe.mp z.2)
              ⟨hex.choose, hex.choose_spec.1⟩
            left_inv := fun u ↦ Subtype.ext (contractVert_injOn_compl X
              (hX_disj_L L hL _ (Finset.mem_image.mp (Finset.mem_coe.mp
                (Finset.mem_coe.mpr (Finset.mem_image_of_mem (contractVert X) u.2)))).choose_spec.1)
              (hX_disj_L L hL u.1 u.2)
              (Finset.mem_image.mp (Finset.mem_coe.mp
                (Finset.mem_coe.mpr (Finset.mem_image_of_mem (contractVert X) u.2)))).choose_spec.2)
            right_inv := fun z ↦
              Subtype.ext (Finset.mem_image.mp (Finset.mem_coe.mp z.2)).choose_spec.2 }
        map_rel_iff' := by
          intro a b
          change H'.Adj (contractVert X a.1) (contractVert X b.1) ↔ H_sub.Adj a.1 b.1
          have hna : contractVert X a.1 = some ⟨a.1, hX_disj_L L hL a.1 a.2⟩ :=
            contractVert_of_notMem (hX_disj_L L hL a.1 a.2)
          have hnb : contractVert X b.1 = some ⟨b.1, hX_disj_L L hL b.1 b.2⟩ :=
            contractVert_of_notMem (hX_disj_L L hL b.1 b.2)
          rw [hna, hnb]
          exact Iff.rfl }
    intro v
    obtain ⟨M, hM⟩ := gallaiEdmonds_comp_isFactorCritical hLComps (isoL.symm v)
    let isoDel : (H_sub.induce (L : Set V)).induce ({isoL.symm v}ᶜ : Set _) ≃g
        (H'.induce ((L.image (contractVert X) : Finset V') : Set V')).induce ({v}ᶜ : Set _) :=
      { toEquiv :=
          { toFun := fun x ↦ ⟨isoL x.1, fun h ↦
              x.2 (Set.mem_singleton_iff.mpr
                (isoL.injective ((Set.mem_singleton_iff.mp h).trans
                  (isoL.apply_symm_apply v).symm)))⟩
            invFun := fun y ↦ ⟨isoL.symm y.1, fun h ↦ y.2 (Set.mem_singleton_iff.mpr (by
              have := congrArg isoL (Set.mem_singleton_iff.mp h)
              simpa [isoL.apply_symm_apply] using this))⟩
            left_inv := fun x ↦ Subtype.ext (isoL.symm_apply_apply x.1)
            right_inv := fun y ↦ Subtype.ext (isoL.apply_symm_apply y.1) }
        map_rel_iff' := by
          intro x y
          exact isoL.map_rel_iff }
    exact (exists_isPerfectMatching_iff_of_iso isoDel).mp ⟨M, hM⟩
  have hComps'_fc : ∀ M' ∈ Comps', (H'.induce (M' : Set V')).IsFactorCritical := by
    intro M' hM'
    rcases Finset.mem_insert.mp hM' with rfl | hM'
    · exact hK'_fc
    · obtain ⟨L, hL, rfl⟩ := Finset.mem_image.mp hM'
      exact hL'_fc L hL
  have hComps'_disj : Set.PairwiseDisjoint (Comps' : Set (Finset V')) id := by
    intro M'₁ hM'₁ M'₂ hM'₂ hne
    change Disjoint M'₁ M'₂
    rw [Finset.disjoint_left]
    intro w' hw'₁ hw'₂
    rcases Finset.mem_insert.mp (Finset.mem_coe.mp hM'₁) with rfl | h1 <;>
      rcases Finset.mem_insert.mp (Finset.mem_coe.mp hM'₂) with rfl | h2
    · exact hne rfl
    · obtain ⟨L₂, hL₂, rfl⟩ := Finset.mem_image.mp h2
      obtain ⟨v₂, hv₂L₂, rfl⟩ := Finset.mem_image.mp hw'₂
      rcases Finset.mem_insert.mp hw'₁ with hnone | himg
      · exact hX_disj_L L₂ hL₂ v₂ hv₂L₂ (contractVert_eq_none_iff.mp hnone)
      · obtain ⟨v₁, hv₁K, hv₁eq⟩ := Finset.mem_image.mp himg
        have hv12 := contractVert_injOn_compl X (Finset.mem_filter.mp hv₁K).2
          (hX_disj_L L₂ hL₂ v₂ hv₂L₂) hv₁eq
        subst hv12
        exact Finset.disjoint_left.mp (hCdisj (Finset.mem_erase.mp hL₂).2 hK
          (Finset.mem_erase.mp hL₂).1) hv₂L₂ (Finset.mem_filter.mp hv₁K).1
    · obtain ⟨L₁, hL₁, rfl⟩ := Finset.mem_image.mp h1
      obtain ⟨v₁, hv₁L₁, rfl⟩ := Finset.mem_image.mp hw'₁
      rcases Finset.mem_insert.mp hw'₂ with hnone | himg
      · exact hX_disj_L L₁ hL₁ v₁ hv₁L₁ (contractVert_eq_none_iff.mp hnone)
      · obtain ⟨v₂, hv₂K, hv₂eq⟩ := Finset.mem_image.mp himg
        have hv12 := contractVert_injOn_compl X (hX_disj_L L₁ hL₁ v₁ hv₁L₁)
          (Finset.mem_filter.mp hv₂K).2 hv₂eq.symm
        subst hv12
        exact Finset.disjoint_left.mp (hCdisj (Finset.mem_erase.mp hL₁).2 hK
          (Finset.mem_erase.mp hL₁).1) hv₁L₁ (Finset.mem_filter.mp hv₂K).1
    · obtain ⟨L₁, hL₁, rfl⟩ := Finset.mem_image.mp h1
      obtain ⟨L₂, hL₂, rfl⟩ := Finset.mem_image.mp h2
      obtain ⟨v₁, hv₁L₁, rfl⟩ := Finset.mem_image.mp hw'₁
      obtain ⟨v₂, hv₂L₂, hv₂eq⟩ := Finset.mem_image.mp hw'₂
      have hv12 := contractVert_injOn_compl X (hX_disj_L L₁ hL₁ v₁ hv₁L₁)
        (hX_disj_L L₂ hL₂ v₂ hv₂L₂) hv₂eq.symm
      subst hv12
      have hL12 : L₁ ≠ L₂ := fun h ↦ hne (congrArg _ h)
      exact Finset.disjoint_left.mp (hCdisj (Finset.mem_erase.mp hL₁).2
        (Finset.mem_erase.mp hL₂).2 hL12) hv₁L₁ hv₂L₂
  have hD'_lift : ∀ w' ∈ D', ∃ w ∈ D, contractVert X w = w' := by
    intro w' hw'
    obtain ⟨M', hM', hw'M'⟩ := Finset.mem_biUnion.mp hw'
    rcases Finset.mem_insert.mp hM' with rfl | hM'
    · rcases Finset.mem_insert.mp hw'M' with rfl | himg
      · obtain ⟨x₀, hx₀X⟩ := hXne
        exact ⟨x₀, hKD (hXK hx₀X), contractVert_of_mem hx₀X⟩
      · obtain ⟨w, hwK, rfl⟩ := Finset.mem_image.mp himg
        exact ⟨w, hKD (Finset.mem_filter.mp hwK).1, rfl⟩
    · obtain ⟨L, hL, rfl⟩ := Finset.mem_image.mp hM'
      obtain ⟨w, hwL, rfl⟩ := Finset.mem_image.mp hw'M'
      exact ⟨w, (hCbasic L (Finset.mem_erase.mp hL).2).2.1 hwL, rfl⟩
  have hA'_proj : ∀ w : V, contractVert X w ∈ A' ↔ w ∈ A := by
    intro w
    constructor
    · intro hw
      obtain ⟨a, haA, haeq⟩ := Finset.mem_image.mp hw
      by_cases hwX : w ∈ X
      · rw [contractVert_of_mem hwX, contractVert_of_notMem (hX_disj_A a haA)] at haeq
        cases haeq
      · have hwa := contractVert_injOn_compl X (hX_disj_A a haA) hwX haeq
        rwa [← hwa]
    · exact Finset.mem_image_of_mem _
  have hC'_proj : ∀ w : V, contractVert X w ∈ C' ↔ w ∈ C := by
    intro w
    constructor
    · intro hw
      obtain ⟨c, hcC, hceq⟩ := Finset.mem_image.mp hw
      by_cases hwX : w ∈ X
      · rw [contractVert_of_mem hwX, contractVert_of_notMem (hX_disj_C c hcC)] at hceq
        cases hceq
      · have hwc := contractVert_injOn_compl X (hX_disj_C c hcC) hwX hceq
        rwa [← hwc]
    · exact Finset.mem_image_of_mem _
  have hD'_proj : ∀ w : V, contractVert X w ∈ D' ↔ w ∈ D := by
    intro w
    constructor
    · intro hw
      obtain ⟨w₀, hw₀D, hw₀eq⟩ := hD'_lift _ hw
      by_cases hwX : w ∈ X
      · exact hKD (hXK hwX)
      · have hw₀_notX : w₀ ∉ X := fun hw₀X ↦ by
          rw [contractVert_of_mem hw₀X, contractVert_of_notMem hwX] at hw₀eq
          cases hw₀eq
        have heq := contractVert_injOn_compl X hw₀_notX hwX hw₀eq
        rwa [← heq]
    · intro hwD
      obtain ⟨L, hL, hwL⟩ :=
        Finset.mem_biUnion.mp (show w ∈ (H_sub.gallaiEdmondsComps Finset.univ).biUnion id by
          rwa [hCun])
      by_cases hLK : L = K
      · subst hLK
        refine Finset.mem_biUnion.mpr ⟨K', Finset.mem_insert_self _ _, ?_⟩
        by_cases hwX : w ∈ X
        · rw [contractVert_of_mem hwX]; exact Finset.mem_insert_self _ _
        · exact Finset.mem_insert_of_mem (Finset.mem_image.mpr
            ⟨w, Finset.mem_filter.mpr ⟨hwL, hwX⟩, rfl⟩)
      · refine Finset.mem_biUnion.mpr ⟨L.image (contractVert X),
          Finset.mem_insert_of_mem (Finset.mem_image_of_mem _
            (Finset.mem_erase.mpr ⟨hLK, hL⟩)), Finset.mem_image_of_mem _ hwL⟩
  have hsurj : ∀ w' : V', ∃ w : V, contractVert X w = w' := by
    rintro (_ | u)
    · obtain ⟨x₀, hx₀X⟩ := hXne
      exact ⟨x₀, contractVert_of_mem hx₀X⟩
    · exact ⟨u.1, contractVert_of_notMem u.2⟩
  have huniv_part : ∀ w' : V', w' ∈ D' ∨ w' ∈ A' ∨ w' ∈ C' := by
    intro w'
    obtain ⟨w, rfl⟩ := hsurj w'
    rw [hD'_proj, hA'_proj, hC'_proj]
    have hmem : w ∈ D ∪ A ∪ C := by
      have hun := gallaiEdmonds_union_eq H_sub Finset.univ
      rw [hun]; exact Finset.mem_univ w
    simp only [Finset.mem_union] at hmem
    tauto
  have hdisj_DA' : Disjoint D' A' := by
    rw [Finset.disjoint_left]
    intro w' hw'D hw'A
    obtain ⟨w, rfl⟩ := hsurj w'
    exact Finset.disjoint_left.mp (H_sub.disjoint_gallaiEdmondsD_gallaiEdmondsA Finset.univ)
      ((hD'_proj w).mp hw'D) ((hA'_proj w).mp hw'A)
  have hdisj_DC' : Disjoint D' C' := by
    rw [Finset.disjoint_left]
    intro w' hw'D hw'C
    obtain ⟨w, rfl⟩ := hsurj w'
    exact Finset.disjoint_left.mp (disjoint_gallaiEdmondsD_gallaiEdmondsC H_sub Finset.univ)
      ((hD'_proj w).mp hw'D) ((hC'_proj w).mp hw'C)
  have hdisj_AC' : Disjoint A' C' := by
    rw [Finset.disjoint_left]
    intro w' hw'A hw'C
    obtain ⟨w, rfl⟩ := hsurj w'
    exact Finset.disjoint_left.mp (disjoint_gallaiEdmondsA_gallaiEdmondsC H_sub Finset.univ)
      ((hA'_proj w).mp hw'A) ((hC'_proj w).mp hw'C)
  have hadj_comp' : ∀ {M' : Finset V'} (hM' : M' ∈ Comps') {x' y' : V'},
      x' ∈ M' → H'.Adj x' y' → y' ∈ M' ∨ y' ∈ A' := by
    intro M' hM' x' y' hx' hadj
    obtain ⟨x, y, hxy, rfl, rfl⟩ := contract_adj_imp_exists_contractVert H_sub X hadj
    rcases Finset.mem_insert.mp hM' with rfl | hM'
    · have hxK : x ∈ K := by
        rcases Finset.mem_insert.mp hx' with hnone | himg
        · exact hXK (contractVert_eq_none_iff.mp hnone)
        · obtain ⟨v, hv, hveq⟩ := Finset.mem_image.mp himg
          have hx_notX : x ∉ X := fun hxX ↦
            (Finset.mem_filter.mp hv).2
              (contractVert_eq_none_iff.mp (hveq.trans (contractVert_of_mem hxX)))
          have hxv := contractVert_injOn_compl X (Finset.mem_filter.mp hv).2 hx_notX hveq
          rw [← hxv]; exact (Finset.mem_filter.mp hv).1
      rcases gallaiEdmonds_adj_mem_comp_or_A hK hxK (Finset.mem_univ y) hxy with hyK | hyA
      · refine Or.inl ?_
        by_cases hyX : y ∈ X
        · rw [contractVert_of_mem hyX]; exact Finset.mem_insert_self _ _
        · exact Finset.mem_insert_of_mem (Finset.mem_image.mpr
            ⟨y, Finset.mem_filter.mpr ⟨hyK, hyX⟩, rfl⟩)
      · exact Or.inr (Finset.mem_image_of_mem _ hyA)
    · obtain ⟨L, hL, rfl⟩ := Finset.mem_image.mp hM'
      obtain ⟨hLK, hLComps⟩ := Finset.mem_erase.mp hL
      obtain ⟨v, hvL, hveq⟩ := Finset.mem_image.mp hx'
      have hx_notX : x ∉ X := fun hxX ↦
        hX_disj_L L hL v hvL (contractVert_eq_none_iff.mp (hveq.trans (contractVert_of_mem hxX)))
      have hxv := contractVert_injOn_compl X (hX_disj_L L hL v hvL) hx_notX hveq
      rw [hxv] at hvL
      rcases gallaiEdmonds_adj_mem_comp_or_A hLComps hvL (Finset.mem_univ y) hxy with hyL | hyA
      · exact Or.inl (Finset.mem_image_of_mem _ hyL)
      · exact Or.inr (Finset.mem_image_of_mem _ hyA)
  have hA'_card : A'.card = A.card :=
    Finset.card_image_of_injOn fun a₁ ha₁ a₂ ha₂ h ↦
      contractVert_injOn_compl X (hX_disj_A a₁ ha₁) (hX_disj_A a₂ ha₂) h
  have hComps'_card : Comps'.card = Comps.card := by
    have hnot_mem : K' ∉ (Comps.erase K).image (fun L ↦ L.image (contractVert X)) := by
      rintro h
      obtain ⟨L, hL, hLeq⟩ := Finset.mem_image.mp h
      have hnone : (none : V') ∈ L.image (contractVert X) := hLeq ▸ Finset.mem_insert_self _ _
      obtain ⟨v, hvL, hvnone⟩ := Finset.mem_image.mp hnone
      exact hX_disj_L L hL v hvL (contractVert_eq_none_iff.mp hvnone)
    have hinj_img : Set.InjOn (fun L : Finset V ↦ L.image (contractVert X))
        ((Comps.erase K : Finset (Finset V)) : Set (Finset V)) := by
      intro L₁ hL₁ L₂ hL₂ hLeq
      obtain ⟨⟨v₁, hv₁⟩, _, _⟩ := hCbasic L₁ (Finset.mem_erase.mp (Finset.mem_coe.mp hL₁)).2
      have hmem : contractVert X v₁ ∈ L₂.image (contractVert X) := by
        change contractVert X v₁ ∈ (fun L ↦ Finset.image (contractVert X) L) L₂
        rw [← hLeq]; exact Finset.mem_image_of_mem _ hv₁
      obtain ⟨v₂, hv₂, hv12⟩ := Finset.mem_image.mp hmem
      have hv_eq := contractVert_injOn_compl X (hX_disj_L L₁ (Finset.mem_coe.mp hL₁) v₁ hv₁)
        (hX_disj_L L₂ (Finset.mem_coe.mp hL₂) v₂ hv₂) hv12.symm
      subst hv_eq
      by_contra hne
      exact Finset.disjoint_left.mp (hCdisj (Finset.mem_erase.mp (Finset.mem_coe.mp hL₁)).2
        (Finset.mem_erase.mp (Finset.mem_coe.mp hL₂)).2 hne) hv₁ hv₂
    dsimp only [Comps']
    rw [Finset.card_insert_of_notMem hnot_mem, Finset.card_image_of_injOn hinj_img,
      Finset.card_erase_of_mem hK]
    have hpos : 1 ≤ Comps.card := Finset.card_pos.mpr ⟨K, hK⟩
    dsimp only [Comps] at hpos ⊢
    omega
  have hM'_ne : ∀ M' ∈ Comps', M'.Nonempty := by
    intro M' hM'
    rcases Finset.mem_insert.mp hM' with rfl | hM'
    · exact ⟨none, Finset.mem_insert_self _ _⟩
    · obtain ⟨L, hL, rfl⟩ := Finset.mem_image.mp hM'
      exact (hCbasic L (Finset.mem_erase.mp hL).2).1.image _
  -- Tutte–Berge lower bound on unmatched vertices in `H'`
  have h_unm_ge : ∀ {m' : V' → Option V'}, H'.IsMatchOn Finset.univ m' →
      Comps'.card - A'.card ≤ unmatchedOn Finset.univ m' := by
    intro m' hm'
    let S_unm := Finset.univ.filter fun z : V' ↦ m' z = none
    have h_comp_wit : ∀ M' ∈ Comps', ∃ u' ∈ S_unm ∪ A',
        (u' ∈ M' ∧ m' u' = none) ∨ (u' ∈ A' ∧ ∃ z' ∈ M', m' z' = some u') := by
      intro M' hM'
      have : Nonempty (M' : Set V') := (hM'_ne M' hM').to_subtype
      have hoddM' : Odd M'.card := by
        simpa using _root_.Papers.arxiv_2606_16921.SimpleGraph.IsFactorCritical.odd_card
          (hComps'_fc M' hM')
      let M'_in := M'.filter fun z' ↦ ∃ y' ∈ M', m' z' = some y'
      have heven_in : Even M'_in.card := by
        let m_in : V' → Option V' := fun z' ↦ if z' ∈ M'_in then m' z' else none
        have hm_in : H'.IsMatchOn M'_in m_in := by
          refine ⟨fun a b hab ↦ ?_, fun a b hab ↦ ?_⟩
          · by_cases ha : a ∈ M'_in
            · dsimp only [m_in] at hab
              rw [ite_eq_left ha] at hab
              obtain ⟨_, y', hy'M', hmay'⟩ := Finset.mem_filter.mp ha
              have hby' : b = y' := Option.some.inj (hab.symm.trans hmay')
              subst hby'
              refine ⟨ha, Finset.mem_filter.mpr ⟨hy'M', a, (Finset.mem_filter.mp ha).1,
                hm'.2 a b hab⟩, (hm'.1 a b hab).2.2⟩
            · dsimp only [m_in] at hab; rw [ite_eq_right ha] at hab; cases hab
          · by_cases ha : a ∈ M'_in
            · dsimp only [m_in] at hab ⊢
              rw [ite_eq_left ha] at hab
              obtain ⟨_, y', hy'M', hmay'⟩ := Finset.mem_filter.mp ha
              have hby' : b = y' := Option.some.inj (hab.symm.trans hmay')
              subst hby'
              have hb : b ∈ M'_in := Finset.mem_filter.mpr
                ⟨hy'M', a, (Finset.mem_filter.mp ha).1, hm'.2 a b hab⟩
              rw [ite_eq_left hb]
              exact hm'.2 a b hab
            · dsimp only [m_in] at hab; rw [ite_eq_right ha] at hab; cases hab
        have hfull : matchedOn M'_in m_in = M'_in.card := by
          rw [matchedOn_def]
          congr 1; ext z'
          simp only [Finset.mem_filter, and_iff_left_iff_imp]
          intro hz'
          obtain ⟨_, y', _, hzy'⟩ := Finset.mem_filter.mp hz'
          simp [m_in, hz', hzy']
        rw [← hfull]
        exact even_matchedOn hm_in
      have hne_sdiff : (M' \ M'_in).Nonempty := by
        by_contra hempty
        rw [Finset.not_nonempty_iff_eq_empty, Finset.sdiff_eq_empty_iff_subset] at hempty
        have heq : M'_in = M' := Finset.eq_of_subset_of_card_le (Finset.filter_subset _ _)
          (Finset.card_le_card hempty)
        rw [← heq] at hoddM'
        obtain ⟨r, hr⟩ := hoddM'
        obtain ⟨s, hs⟩ := heven_in
        omega
      obtain ⟨z', hz'⟩ := hne_sdiff
      obtain ⟨hz'M', hz'not⟩ := Finset.mem_sdiff.mp hz'
      cases hmz' : m' z' with
      | none =>
        exact ⟨z', Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmz'⟩),
          Or.inl ⟨hz'M', hmz'⟩⟩
      | some y' =>
        have hy'notM' : y' ∉ M' := fun hy'M' ↦
          hz'not (Finset.mem_filter.mpr ⟨hz'M', y', hy'M', hmz'⟩)
        rcases hadj_comp' hM' hz'M' (hm'.1 z' y' hmz').2.2 with hy'M' | hy'A'
        · exact (hy'notM' hy'M').elim
        · exact ⟨y', Finset.mem_union_right _ hy'A', Or.inr ⟨hy'A', z', hz'M', hmz'⟩⟩
    let f : Finset V' → V' := fun M' ↦
      if hM' : M' ∈ Comps' then (h_comp_wit M' hM').choose else none
    have hmaps : Set.MapsTo f (Comps' : Set (Finset V')) ((S_unm ∪ A' : Finset V') : Set V') := by
      intro M' hM'
      have hM'' : M' ∈ Comps' := Finset.mem_coe.mp hM'
      dsimp only [f]; rw [dite_eq_left hM'']
      exact Finset.mem_coe.mpr (h_comp_wit M' hM'').choose_spec.1
    have hinj : Set.InjOn f (Comps' : Set (Finset V')) := by
      intro M'₁ hM'₁ M'₂ hM'₂ heq
      have h1 : M'₁ ∈ Comps' := Finset.mem_coe.mp hM'₁
      have h2 : M'₂ ∈ Comps' := Finset.mem_coe.mp hM'₂
      dsimp only [f] at heq
      rw [dite_eq_left h1, dite_eq_left h2] at heq
      have hw1 := (h_comp_wit M'₁ h1).choose_spec.2
      have hw2 := (h_comp_wit M'₂ h2).choose_spec.2
      rw [heq] at hw1
      by_contra hne
      rcases hw1 with ⟨huM'₁, hm1_none⟩ | ⟨huA', z₁, hz₁M'₁, hm1⟩ <;>
        rcases hw2 with ⟨huM'₂, hm2_none⟩ | ⟨_, z₂, hz₂M'₂, hm2⟩
      · exact Finset.disjoint_left.mp (hComps'_disj hM'₁ hM'₂ hne) huM'₁ huM'₂
      · have hmz₂ : m' _ = some z₂ := hm'.2 z₂ _ hm2
        rw [hmz₂] at hm1_none; cases hm1_none
      · have hmz₁ : m' _ = some z₁ := hm'.2 z₁ _ hm1
        rw [hmz₁] at hm2_none; cases hm2_none
      · have hmz₁ : m' _ = some z₁ := hm'.2 z₁ _ hm1
        have hmz₂ : m' _ = some z₂ := hm'.2 z₂ _ hm2
        have hz12 : z₁ = z₂ := Option.some.inj (hmz₁.symm.trans hmz₂)
        subst hz12
        exact Finset.disjoint_left.mp (hComps'_disj hM'₁ hM'₂ hne) hz₁M'₁ hz₂M'₂
    have hcard_le := Finset.card_le_card_of_injOn f hmaps hinj
    have hunion_le := Finset.card_union_le S_unm A'
    rw [unmatchedOn_def]
    change Comps'.card - A'.card ≤ S_unm.card
    omega
  -- Construct maximum matchings avoiding any chosen `w' ∈ D'`
  have hC'_pm : ∃ M : (H'.induce (C' : Set V')).Subgraph, M.IsPerfectMatching :=
    exists_pm_of_bij
      (fun u ↦ ⟨contractVert X u.1, Finset.mem_coe.mpr (Finset.mem_image_of_mem _ u.2)⟩)
      (fun z ↦
        have hex : ∃ v ∈ C, contractVert X v = z.1 :=
          Finset.mem_image.mp (Finset.mem_coe.mp z.2)
        ⟨hex.choose, hex.choose_spec.1⟩)
      (fun u ↦ Subtype.ext (contractVert_injOn_compl X
        (hX_disj_C _ (Finset.mem_image.mp (Finset.mem_coe.mp
          (Finset.mem_coe.mpr (Finset.mem_image_of_mem (contractVert X) u.2)))).choose_spec.1)
        (hX_disj_C u.1 u.2)
        (Finset.mem_image.mp (Finset.mem_coe.mp
          (Finset.mem_coe.mpr (Finset.mem_image_of_mem (contractVert X) u.2)))).choose_spec.2))
      (fun z ↦ Subtype.ext (Finset.mem_image.mp (Finset.mem_coe.mp z.2)).choose_spec.2)
      (fun a b ↦ by
        change H'.Adj (contractVert X a.1) (contractVert X b.1) ↔ H_sub.Adj a.1 b.1
        rw [contractVert_of_notMem (hX_disj_C a.1 a.2), contractVert_of_notMem (hX_disj_C b.1 b.2)]
        exact Iff.rfl)
      (gallaiEdmonds_C_has_perfectMatching H_sub Finset.univ)
  have hD'_wit : ∀ w' ∈ D', ∃ m' : V' → Option V',
      H'.IsMatchOn Finset.univ m' ∧ matchedOn Finset.univ m' = H'.maxMatchedOn Finset.univ ∧
        m' w' = none ∧ unmatchedOn Finset.univ m' ≤ Comps'.card - A'.card := by
    intro w' hw'D'
    obtain ⟨L', hL'Comps', hw'L'⟩ := Finset.mem_biUnion.mp hw'D'
    have hL_ex : ∃ L ∈ Comps,
        (L' = K' ∧ L = K) ∨ (L ∈ Comps.erase K ∧ L' = L.image (contractVert X)) := by
      rcases Finset.mem_insert.mp hL'Comps' with rfl | hL'
      · exact ⟨K, hK, Or.inl ⟨rfl, rfl⟩⟩
      · obtain ⟨L, hL, rfl⟩ := Finset.mem_image.mp hL'
        exact ⟨L, (Finset.mem_erase.mp hL).2, Or.inr ⟨hL, rfl⟩⟩
    obtain ⟨L, hL, hL_rel⟩ := hL_ex
    obtain ⟨φ, v, hφinj, hφne, hv⟩ := gallaiEdmonds_exists_matching_A_avoiding hL
    let mapComp : Finset V → Finset V' := fun M ↦
      if M = K then K' else M.image (contractVert X)
    have hmap_mem : ∀ M ∈ Comps, mapComp M ∈ Comps' := by
      intro M hM
      dsimp only [mapComp]
      split_ifs with hMK
      · exact Finset.mem_insert_self _ _
      · exact Finset.mem_insert_of_mem (Finset.mem_image_of_mem _
          (Finset.mem_erase.mpr ⟨hMK, hM⟩))
    have hmap_L : mapComp L = L' := by
      dsimp only [mapComp]
      rcases hL_rel with ⟨rfl, rfl⟩ | ⟨hLerase, rfl⟩
      · rw [ite_eq_left rfl]
      · rw [ite_eq_right (Finset.mem_erase.mp hLerase).1]
    have hmap_inj : Set.InjOn mapComp (Comps : Set (Finset V)) := by
      intro M₁ hM₁ M₂ hM₂ hMeq
      have h1 : M₁ ∈ Comps := Finset.mem_coe.mp hM₁
      have h2 : M₂ ∈ Comps := Finset.mem_coe.mp hM₂
      dsimp only [mapComp] at hMeq
      split_ifs at hMeq with h1K h2K h2K
      · exact h1K.trans h2K.symm
      · exfalso
        have hnone : (none : V') ∈ M₂.image (contractVert X) :=
          hMeq ▸ Finset.mem_insert_self _ _
        obtain ⟨u, huM₂, hunone⟩ := Finset.mem_image.mp hnone
        exact hX_disj_L M₂ (Finset.mem_erase.mpr ⟨h2K, h2⟩) u huM₂
          (contractVert_eq_none_iff.mp hunone)
      · exfalso
        have hnone : (none : V') ∈ M₁.image (contractVert X) :=
          hMeq.symm ▸ Finset.mem_insert_self _ _
        obtain ⟨u, huM₁, hunone⟩ := Finset.mem_image.mp hnone
        exact hX_disj_L M₁ (Finset.mem_erase.mpr ⟨h1K, h1⟩) u huM₁
          (contractVert_eq_none_iff.mp hunone)
      · obtain ⟨⟨u₁, hu₁⟩, _, _⟩ := hCbasic M₁ h1
        have hmem : contractVert X u₁ ∈ M₂.image (contractVert X) :=
          hMeq ▸ Finset.mem_image_of_mem _ hu₁
        obtain ⟨u₂, hu₂, hu12⟩ := Finset.mem_image.mp hmem
        have hueq := contractVert_injOn_compl X
          (hX_disj_L M₁ (Finset.mem_erase.mpr ⟨h1K, h1⟩) u₁ hu₁)
          (hX_disj_L M₂ (Finset.mem_erase.mpr ⟨h2K, h2⟩) u₂ hu₂) hu12.symm
        subst hueq
        by_contra hne
        exact Finset.disjoint_left.mp (hCdisj h1 h2 hne) hu₁ hu₂
    have h_a_lift : ∀ a' : {a' // a' ∈ A'}, ∃ a ∈ A, contractVert X a = a'.1 :=
      fun a' ↦ Finset.mem_image.mp a'.2
    let φ' : {a' // a' ∈ A'} → {M' // M' ∈ Comps'} := fun a' ↦
      let a : {a // a ∈ A} := ⟨(h_a_lift a').choose, (h_a_lift a').choose_spec.1⟩
      ⟨mapComp (φ a).1, hmap_mem (φ a).1 (φ a).2⟩
    let v' : {a' // a' ∈ A'} → V' := fun a' ↦
      let a : {a // a ∈ A} := ⟨(h_a_lift a').choose, (h_a_lift a').choose_spec.1⟩
      contractVert X (v a)
    have hφ'inj : Function.Injective φ' := by
      intro a'₁ a'₂ hφeq
      have hval : mapComp (φ ⟨(h_a_lift a'₁).choose, (h_a_lift a'₁).choose_spec.1⟩).1 =
          mapComp (φ ⟨(h_a_lift a'₂).choose, (h_a_lift a'₂).choose_spec.1⟩).1 :=
        congrArg (Subtype.val : {M' // M' ∈ Comps'} → Finset V') hφeq
      have hMeq := hmap_inj (φ _).2 (φ _).2 hval
      have ha_eq := hφinj (Subtype.ext hMeq)
      have ha_val : (h_a_lift a'₁).choose = (h_a_lift a'₂).choose :=
        congrArg (Subtype.val : {a // a ∈ A} → V) ha_eq
      exact Subtype.ext ((h_a_lift a'₁).choose_spec.2.symm.trans
        (ha_val ▸ (h_a_lift a'₂).choose_spec.2))
    have hφ'ne : ∀ a', (φ' a').1 ≠ L' := by
      intro a' hMeq
      rw [← hmap_L] at hMeq
      exact hφne _ (hmap_inj (φ _).2 hL hMeq)
    have hv' : ∀ a', v' a' ∈ (φ' a').1 ∧ H'.Adj (v' a') a'.1 := by
      intro a'
      let a : {a // a ∈ A} := ⟨(h_a_lift a').choose, (h_a_lift a').choose_spec.1⟩
      have hva := hv a
      refine ⟨?_, ?_⟩
      · dsimp only [φ', v', mapComp]
        split_ifs with hφK
        · by_cases hvX : v a ∈ X
          · rw [contractVert_of_mem hvX]; exact Finset.mem_insert_self _ _
          · exact Finset.mem_insert_of_mem (Finset.mem_image.mpr
              ⟨v a, Finset.mem_filter.mpr ⟨hφK ▸ hva.1, hvX⟩, rfl⟩)
        · exact Finset.mem_image_of_mem _ hva.1
      · rw [← (h_a_lift a').choose_spec.2]
        refine contract_adj_of_adj X hva.2 fun hcontra ↦ ?_
        have hvaD : v a ∈ D := (hCbasic (φ a).1 (φ a).2).2.1 hva.1
        have haD : a.1 ∈ D := (hD'_proj a.1).mp (hcontra ▸ (hD'_proj (v a)).mpr hvaD)
        exact Finset.disjoint_left.mp (H_sub.disjoint_gallaiEdmondsD_gallaiEdmondsA Finset.univ)
          haD a.2
    let uM' : {M' // M' ∈ Comps'} → V' := fun M' ↦
      if hM : M'.1 = L' then w'
      else if hex : ∃ a' : {a' // a' ∈ A'}, φ' a' = M' then v' hex.choose
      else (hM'_ne M'.1 M'.2).choose
    have huM' : ∀ M' : {M' // M' ∈ Comps'}, uM' M' ∈ M'.1 := by
      intro M'
      dsimp only [uM']
      split_ifs with hM hex
      · rw [hM]; exact hw'L'
      · have h1 := (hv' hex.choose).1
        rwa [hex.choose_spec] at h1
      · exact (hM'_ne M'.1 M'.2).choose_spec
    have huM'_match : ∀ a', uM' (φ' a') = v' a' := by
      intro a'
      dsimp only [uM']
      rw [dite_eq_right (hφ'ne a')]
      have hex : ∃ b' : {b' // b' ∈ A'}, φ' b' = φ' a' := ⟨a', rfl⟩
      rw [dite_eq_left hex]
      exact congrArg v' (hφ'inj hex.choose_spec)
    have hmM'_ex : ∀ M' : {M' // M' ∈ Comps'},
        ∃ mM : V' → Option V', H'.IsMatchOn (M'.1.erase (uM' M')) mM ∧
          matchedOn (M'.1.erase (uM' M')) mM = (M'.1.erase (uM' M')).card := by
      intro M'
      obtain ⟨M_sub, hM_sub⟩ := hComps'_fc M'.1 M'.2 ⟨uM' M', huM' M'⟩
      have hpm_erase : ∃ M : (H'.induce ((M'.1.erase (uM' M') : Finset V') : Set V')).Subgraph,
          M.IsPerfectMatching :=
        exists_pm_of_bij
          (fun x ↦ ⟨x.1.1, Finset.mem_coe.mpr (Finset.mem_erase.mpr
            ⟨fun h ↦ x.2 (Subtype.ext h), Finset.mem_coe.mp x.1.2⟩)⟩)
          (fun y ↦ ⟨⟨y.1, Finset.mem_coe.mpr (Finset.mem_erase.mp (Finset.mem_coe.mp y.2)).2⟩,
            fun h ↦ (Finset.mem_erase.mp (Finset.mem_coe.mp y.2)).1 (congrArg Subtype.val h)⟩)
          (fun _ ↦ rfl) (fun _ ↦ rfl) (fun _ _ ↦ Iff.rfl) ⟨M_sub, hM_sub⟩
      exact (exists_isPerfectMatching_iff_exists_isMatchOn H' (M'.1.erase (uM' M'))).mp hpm_erase
    obtain ⟨mC', hmC'⟩ := (exists_isPerfectMatching_iff_exists_isMatchOn H' C').mp hC'_pm
    let compOf : V' → {M' // M' ∈ Comps'} := fun z' ↦
      if hz' : z' ∈ D' then
        ⟨(Finset.mem_biUnion.mp hz').choose, (Finset.mem_biUnion.mp hz').choose_spec.1⟩
      else ⟨L', hL'Comps'⟩
    have hcompOf_mem : ∀ z' (hz' : z' ∈ D'), z' ∈ (compOf z').1 := by
      intro z' hz'
      dsimp only [compOf]; rw [dite_eq_left hz']
      exact (Finset.mem_biUnion.mp hz').choose_spec.2
    have hcompOf_eq : ∀ (M' : {M' // M' ∈ Comps'}) (z' : V'),
        z' ∈ M'.1 → compOf z' = M' := by
      intro M' z' hz'M'
      have hz'D' : z' ∈ D' := Finset.mem_biUnion.mpr ⟨M'.1, M'.2, hz'M'⟩
      by_contra hne
      exact Finset.disjoint_left.mp (hComps'_disj (compOf z').2 M'.2
        (fun h ↦ hne (Subtype.ext h))) (hcompOf_mem z' hz'D') hz'M'
    let m'_w : V' → Option V' := fun z' ↦
      if ha' : z' ∈ A' then some (v' ⟨z', ha'⟩)
      else if hc' : z' ∈ C' then mC' z'
      else if hd' : z' ∈ D' then
        let M' := compOf z'
        if hex : ∃ a' : {a' // a' ∈ A'}, φ' a' = M' ∧ v' a' = z' then some hex.choose.1
        else (hmM'_ex M').choose z'
      else none
    have hm'w_A : ∀ a' : {a' // a' ∈ A'}, m'_w a'.1 = some (v' a') := by
      intro a'; dsimp only [m'_w]; rw [dite_eq_left a'.2]
    have hm'w_C : ∀ z' ∈ C', m'_w z' = mC' z' := by
      intro z' hz'
      have hz'A' : z' ∉ A' := Finset.disjoint_left.mp hdisj_AC'.symm hz'
      dsimp only [m'_w]; rw [dite_eq_right hz'A', dite_eq_left hz']
    have hm'w_D : ∀ (M' : {M' // M' ∈ Comps'}) (z' : V'), z' ∈ M'.1 →
        m'_w z' = if hex : ∃ a' : {a' // a' ∈ A'}, φ' a' = M' ∧ v' a' = z' then some hex.choose.1
          else (hmM'_ex M').choose z' := by
      intro M' z' hz'M'
      have hz'D' : z' ∈ D' := Finset.mem_biUnion.mpr ⟨M'.1, M'.2, hz'M'⟩
      have hz'A' : z' ∉ A' := Finset.disjoint_left.mp hdisj_DA' hz'D'
      have hz'C' : z' ∉ C' := Finset.disjoint_left.mp hdisj_DC' hz'D'
      dsimp only [m'_w]
      rw [dite_eq_right hz'A', dite_eq_right hz'C', dite_eq_left hz'D', hcompOf_eq M' z' hz'M']
    have hm'w_v : ∀ a' : {a' // a' ∈ A'}, m'_w (v' a') = some a'.1 := by
      intro a'
      rw [hm'w_D (φ' a') (v' a') (hv' a').1]
      have hex : ∃ b' : {b' // b' ∈ A'}, φ' b' = φ' a' ∧ v' b' = v' a' := ⟨a', rfl, rfl⟩
      simp only [hex, ↓reduceDIte]
      exact congrArg (some ∘ Subtype.val) (hφ'inj hex.choose_spec.1)
    have hM'_full : ∀ (M' : {M' // M' ∈ Comps'}) (z' : V'),
        z' ∈ M'.1.erase (uM' M') →
          ∃ y' ∈ M'.1.erase (uM' M'), (hmM'_ex M').choose z' = some y' := by
      intro M' z' hz'
      have hsub : (M'.1.erase (uM' M')).filter (fun x ↦ ((hmM'_ex M').choose x).isSome) =
          M'.1.erase (uM' M') :=
        Finset.eq_of_subset_of_card_le (Finset.filter_subset _ _)
          (by rw [← matchedOn_def, (hmM'_ex M').choose_spec.2])
      have hz'' : z' ∈ (M'.1.erase (uM' M')).filter (fun x ↦ ((hmM'_ex M').choose x).isSome) :=
        hsub.symm ▸ hz'
      obtain ⟨y', hxy'⟩ := Option.isSome_iff_exists.mp (Finset.mem_filter.mp hz'').2
      exact ⟨y', ((hmM'_ex M').choose_spec.1.1 z' y' hxy').2.1, hxy'⟩
    have hC'_full : ∀ z' ∈ C', ∃ y' ∈ C', mC' z' = some y' := by
      intro z' hz'
      have hsub : C'.filter (fun x ↦ (mC' x).isSome) = C' :=
        Finset.eq_of_subset_of_card_le (Finset.filter_subset _ _)
          (by rw [← matchedOn_def, hmC'.2])
      have hz'' : z' ∈ C'.filter (fun x ↦ (mC' x).isSome) := hsub.symm ▸ hz'
      obtain ⟨y', hxy'⟩ := Option.isSome_iff_exists.mp (Finset.mem_filter.mp hz'').2
      exact ⟨y', (hmC'.1.1 z' y' hxy').2.1, hxy'⟩
    have hm'w_match : H'.IsMatchOn Finset.univ m'_w := by
      refine ⟨fun x' y' hxy' ↦ ?_, fun x' y' hxy' ↦ ?_⟩
      · by_cases hx'A' : x' ∈ A'
        · rw [hm'w_A ⟨x', hx'A'⟩] at hxy'; cases hxy'
          exact ⟨Finset.mem_univ _, Finset.mem_univ _, (hv' ⟨x', hx'A'⟩).2.symm⟩
        · by_cases hx'C' : x' ∈ C'
          · rw [hm'w_C x' hx'C'] at hxy'
            exact ⟨Finset.mem_univ _, Finset.mem_univ _, (hmC'.1.1 x' y' hxy').2.2⟩
          · have hx'D' : x' ∈ D' := by
              rcases huniv_part x' with h | h | h
              · exact h
              · exact (hx'A' h).elim
              · exact (hx'C' h).elim
            let M' := compOf x'
            rw [hm'w_D M' x' (hcompOf_mem x' hx'D')] at hxy'
            split_ifs at hxy' with hex
            · cases hxy'
              have hadj := (hv' hex.choose).2
              rw [hex.choose_spec.2] at hadj
              exact ⟨Finset.mem_univ _, Finset.mem_univ _, hadj⟩
            · exact ⟨Finset.mem_univ _, Finset.mem_univ _,
                ((hmM'_ex M').choose_spec.1.1 x' y' hxy').2.2⟩
      · by_cases hx'A' : x' ∈ A'
        · rw [hm'w_A ⟨x', hx'A'⟩] at hxy'; cases hxy'
          exact hm'w_v ⟨x', hx'A'⟩
        · by_cases hx'C' : x' ∈ C'
          · rw [hm'w_C x' hx'C'] at hxy'
            have hy'C' : y' ∈ C' := (hmC'.1.1 x' y' hxy').2.1
            rw [hm'w_C y' hy'C']; exact hmC'.1.2 x' y' hxy'
          · have hx'D' : x' ∈ D' := by
              rcases huniv_part x' with h | h | h
              · exact h
              · exact (hx'A' h).elim
              · exact (hx'C' h).elim
            let M' := compOf x'
            rw [hm'w_D M' x' (hcompOf_mem x' hx'D')] at hxy'
            split_ifs at hxy' with hex
            · cases hxy'
              rw [hm'w_A hex.choose, hex.choose_spec.2]
            · have hy'M' : y' ∈ M'.1.erase (uM' M') :=
                ((hmM'_ex M').choose_spec.1.1 x' y' hxy').2.1
              have hy'mem : y' ∈ M'.1 := Finset.mem_of_mem_erase hy'M'
              rw [hm'w_D M' y' hy'mem]
              have hnex : ¬ ∃ a' : {a' // a' ∈ A'}, φ' a' = M' ∧ v' a' = y' := by
                rintro ⟨a', hφeq, rfl⟩
                have h1 := huM'_match a'
                rw [hφeq] at h1
                exact (Finset.ne_of_mem_erase hy'M') h1.symm
              rw [dite_eq_right hnex]
              exact (hmM'_ex M').choose_spec.1.2 x' y' hxy'
    have hm'w_none : m'_w w' = none := by
      rw [hm'w_D ⟨L', hL'Comps'⟩ w' hw'L']
      have hnex : ¬ ∃ a' : {a' // a' ∈ A'}, φ' a' = ⟨L', hL'Comps'⟩ ∧ v' a' = w' := by
        rintro ⟨a', ha', _⟩
        exact hφ'ne a' (congrArg Subtype.val ha')
      rw [dite_eq_right hnex]
      have huL' : uM' ⟨L', hL'Comps'⟩ = w' := by
        dsimp only [uM']
        rw [dite_eq_left rfl]
      have hnot_mem : w' ∉ L'.erase (uM' ⟨L', hL'Comps'⟩) := by
        rw [huL']; exact Finset.notMem_erase w' L'
      by_contra hne
      obtain ⟨y', hy'⟩ := Option.ne_none_iff_exists'.mp hne
      exact hnot_mem ((hmM'_ex ⟨L', hL'Comps'⟩).choose_spec.1.1 w' y' hy').1
    have hunm_w : unmatchedOn Finset.univ m'_w ≤ Comps'.card - A'.card := by
      let S_unm := Finset.univ.filter fun z' : V' ↦ m'_w z' = none
      let matchedComps : Finset (Finset V') :=
        Finset.univ.image (fun a' : {a' // a' ∈ A'} ↦ (φ' a').1)
      have hmatched_sub : matchedComps ⊆ Comps' := by
        intro M' hM'
        obtain ⟨a', _, rfl⟩ := Finset.mem_image.mp hM'
        exact (φ' a').2
      have hmatched_card : matchedComps.card = A'.card := by
        rw [Finset.card_image_of_injective _ (fun a₁ a₂ h ↦ hφ'inj (Subtype.ext h)),
          Finset.card_univ, Fintype.card_coe]
      let g : V' → Finset V' := fun z' ↦ (compOf z').1
      have hmaps : Set.MapsTo g (S_unm : Set V') ((Comps' \ matchedComps : Finset _) : Set _) := by
        intro z' hz'
        have hmz' : m'_w z' = none := (Finset.mem_filter.mp (Finset.mem_coe.mp hz')).2
        have hz'NotA' : z' ∉ A' := fun hz'A' ↦ by
          rw [hm'w_A ⟨z', hz'A'⟩] at hmz'; cases hmz'
        have hz'NotC' : z' ∉ C' := fun hz'C' ↦ by
          obtain ⟨y', _, hzy'⟩ := hC'_full z' hz'C'
          rw [hm'w_C z' hz'C', hzy'] at hmz'; cases hmz'
        have hz'D' : z' ∈ D' := by
          rcases huniv_part z' with h | h | h
          · exact h
          · exact (hz'NotA' h).elim
          · exact (hz'NotC' h).elim
        let M' := compOf z'
        have hz'M' : z' ∈ M'.1 := hcompOf_mem z' hz'D'
        rw [hm'w_D M' z' hz'M'] at hmz'
        by_cases hex : ∃ a' : {a' // a' ∈ A'}, φ' a' = M' ∧ v' a' = z'
        · rw [dite_eq_left hex] at hmz'; cases hmz'
        · rw [dite_eq_right hex] at hmz'
          have hzu : z' = uM' M' := by
            by_contra hne
            obtain ⟨y', _, hzy'⟩ := hM'_full M' z' (Finset.mem_erase.mpr ⟨hne, hz'M'⟩)
            rw [hzy'] at hmz'; cases hmz'
          refine Finset.mem_coe.mpr (Finset.mem_sdiff.mpr ⟨M'.2, ?_⟩)
          intro hM'matched
          obtain ⟨a', _, ha'eq⟩ := Finset.mem_image.mp hM'matched
          have hφeq : φ' a' = M' := Subtype.ext ha'eq
          have hzv : z' = v' a' := by rw [hzu, ← hφeq, huM'_match a']
          exact hex ⟨a', hφeq, hzv.symm⟩
      have hinj : Set.InjOn g (S_unm : Set V') := by
        intro z'₁ hz'₁ z'₂ hz'₂ heq
        have hmz'₁ : m'_w z'₁ = none := (Finset.mem_filter.mp (Finset.mem_coe.mp hz'₁)).2
        have hmz'₂ : m'_w z'₂ = none := (Finset.mem_filter.mp (Finset.mem_coe.mp hz'₂)).2
        have hD'₁ : z'₁ ∈ D' := by
          rcases huniv_part z'₁ with h | h | h
          · exact h
          · rw [hm'w_A ⟨z'₁, h⟩] at hmz'₁; cases hmz'₁
          · obtain ⟨y', _, hzy'⟩ := hC'_full z'₁ h; rw [hm'w_C z'₁ h, hzy'] at hmz'₁; cases hmz'₁
        have hD'₂ : z'₂ ∈ D' := by
          rcases huniv_part z'₂ with h | h | h
          · exact h
          · rw [hm'w_A ⟨z'₂, h⟩] at hmz'₂; cases hmz'₂
          · obtain ⟨y', _, hzy'⟩ := hC'_full z'₂ h; rw [hm'w_C z'₂ h, hzy'] at hmz'₂; cases hmz'₂
        have hu1 : z'₁ = uM' (compOf z'₁) := by
          by_contra hne
          obtain ⟨y', _, hzy'⟩ := hM'_full (compOf z'₁) z'₁
            (Finset.mem_erase.mpr ⟨hne, hcompOf_mem z'₁ hD'₁⟩)
          rw [hm'w_D (compOf z'₁) z'₁ (hcompOf_mem z'₁ hD'₁)] at hmz'₁
          by_cases hex : ∃ a' : {a' // a' ∈ A'}, φ' a' = compOf z'₁ ∧ v' a' = z'₁
          · rw [dite_eq_left hex] at hmz'₁; cases hmz'₁
          · rw [dite_eq_right hex, hzy'] at hmz'₁; cases hmz'₁
        have hu2 : z'₂ = uM' (compOf z'₂) := by
          by_contra hne
          obtain ⟨y', _, hzy'⟩ := hM'_full (compOf z'₂) z'₂
            (Finset.mem_erase.mpr ⟨hne, hcompOf_mem z'₂ hD'₂⟩)
          rw [hm'w_D (compOf z'₂) z'₂ (hcompOf_mem z'₂ hD'₂)] at hmz'₂
          by_cases hex : ∃ a' : {a' // a' ∈ A'}, φ' a' = compOf z'₂ ∧ v' a' = z'₂
          · rw [dite_eq_left hex] at hmz'₂; cases hmz'₂
          · rw [dite_eq_right hex, hzy'] at hmz'₂; cases hmz'₂
        have hcomp_eq : compOf z'₁ = compOf z'₂ := Subtype.ext heq
        rw [hu1, hu2, hcomp_eq]
      have hcard_le := Finset.card_le_card_of_injOn g hmaps hinj
      rw [Finset.card_sdiff_of_subset hmatched_sub, hmatched_card] at hcard_le
      rw [unmatchedOn_def]
      exact hcard_le
    have hmax_w : matchedOn Finset.univ m'_w = H'.maxMatchedOn Finset.univ := by
      obtain ⟨m_opt, hm_opt, hmax_opt⟩ := H'.exists_isMatchOn_maxMatchedOn Finset.univ
      have h1 := h_unm_ge hm_opt
      have h2 := matchedOn_add_unmatchedOn (Finset.univ : Finset V') m'_w
      have h3 := matchedOn_add_unmatchedOn (Finset.univ : Finset V') m_opt
      have h4 := _root_.SimpleGraph.matchedOn_le_maxMatchedOn hm'w_match
      omega
    exact ⟨m'_w, hm'w_match, hmax_w, hm'w_none, hunm_w⟩
  have hD'_sub : D' ⊆ H'.gallaiEdmondsD Finset.univ := fun w' hw' ↦ by
    obtain ⟨m', hm', hmax', hnone', _⟩ := hD'_wit w' hw'
    exact _root_.SimpleGraph.mem_gallaiEdmondsD.mpr
      ⟨Finset.mem_univ w', m', hm', hmax', hnone'⟩
  have hD'_nonempty : D'.Nonempty := ⟨none, Finset.mem_biUnion.mpr
    ⟨K', Finset.mem_insert_self _ _, Finset.mem_insert_self _ _⟩⟩
  obtain ⟨w₀', hw₀'D'⟩ := hD'_nonempty
  obtain ⟨m_d, hm_d, hmax_d, _, hunm_d⟩ := hD'_wit w₀' hw₀'D'
  have hunm_opt : ∀ {m' : V' → Option V'}, H'.IsMatchOn Finset.univ m' →
      matchedOn Finset.univ m' = H'.maxMatchedOn Finset.univ →
      unmatchedOn Finset.univ m' = Comps'.card - A'.card := by
    intro m' hm' hmax'
    have h1 := h_unm_ge hm'
    have h2 := matchedOn_add_unmatchedOn (Finset.univ : Finset V') m'
    have h3 := matchedOn_add_unmatchedOn (Finset.univ : Finset V') m_d
    omega
  have hD'_eq : H'.gallaiEdmondsD Finset.univ = D' := by
      refine Finset.Subset.antisymm (fun w' hw'D ↦ ?_) hD'_sub
      rcases huniv_part w' with hw'D' | hw'A' | hw'C'
      · exact hw'D'
      · exfalso
        obtain ⟨_, m_a, hm_a, hmax_a, hma_none⟩ := _root_.SimpleGraph.mem_gallaiEdmondsD.mp hw'D
        have hunm_a := hunm_opt hm_a hmax_a
        -- Every `M' ∈ Comps'` has an unmatched vertex of `m_a` or a match in `A'.erase w'`
        let S_unm := Finset.univ.filter fun z' : V' ↦ m_a z' = none
        have h_wit_a : ∀ M' ∈ Comps', ∃ u' ∈ S_unm ∪ A'.erase w',
            (u' ∈ M' ∧ m_a u' = none) ∨ (u' ∈ A'.erase w' ∧ ∃ z' ∈ M', m_a z' = some u') := by
          intro M' hM'
          have : Nonempty (M' : Set V') := (hM'_ne M' hM').to_subtype
          have hoddM' : Odd M'.card := by
            simpa using _root_.Papers.arxiv_2606_16921.SimpleGraph.IsFactorCritical.odd_card
              (hComps'_fc M' hM')
          let M'_in := M'.filter fun z' ↦ ∃ y' ∈ M', m_a z' = some y'
          have heven_in : Even M'_in.card := by
            let m_in : V' → Option V' := fun z' ↦ if z' ∈ M'_in then m_a z' else none
            have hm_in : H'.IsMatchOn M'_in m_in := by
              refine ⟨fun a b hab ↦ ?_, fun a b hab ↦ ?_⟩
              · by_cases ha : a ∈ M'_in
                · dsimp only [m_in] at hab; rw [ite_eq_left ha] at hab
                  obtain ⟨_, y', hy'M', hmay'⟩ := Finset.mem_filter.mp ha
                  have hby' : b = y' := Option.some.inj (hab.symm.trans hmay')
                  subst hby'
                  refine ⟨ha, Finset.mem_filter.mpr ⟨hy'M', a, (Finset.mem_filter.mp ha).1,
                    hm_a.2 a b hab⟩, (hm_a.1 a b hab).2.2⟩
                · dsimp only [m_in] at hab; rw [ite_eq_right ha] at hab; cases hab
              · by_cases ha : a ∈ M'_in
                · dsimp only [m_in] at hab ⊢; rw [ite_eq_left ha] at hab
                  obtain ⟨_, y', hy'M', hmay'⟩ := Finset.mem_filter.mp ha
                  have hby' : b = y' := Option.some.inj (hab.symm.trans hmay')
                  subst hby'
                  have hb : b ∈ M'_in := Finset.mem_filter.mpr
                    ⟨hy'M', a, (Finset.mem_filter.mp ha).1, hm_a.2 a b hab⟩
                  rw [ite_eq_left hb]; exact hm_a.2 a b hab
                · dsimp only [m_in] at hab; rw [ite_eq_right ha] at hab; cases hab
            have hfull : matchedOn M'_in m_in = M'_in.card := by
              rw [matchedOn_def]; congr 1; ext z'
              simp only [Finset.mem_filter, and_iff_left_iff_imp]
              intro hz'; obtain ⟨_, y', _, hzy'⟩ := Finset.mem_filter.mp hz'
              simp [m_in, hz', hzy']
            rw [← hfull]; exact even_matchedOn hm_in
          have hne_sdiff : (M' \ M'_in).Nonempty := by
            by_contra hempty
            rw [Finset.not_nonempty_iff_eq_empty, Finset.sdiff_eq_empty_iff_subset] at hempty
            have heq : M'_in = M' := Finset.eq_of_subset_of_card_le (Finset.filter_subset _ _)
              (Finset.card_le_card hempty)
            rw [← heq] at hoddM'; obtain ⟨r, hr⟩ := hoddM'; obtain ⟨s, hs⟩ := heven_in; omega
          obtain ⟨z', hz'⟩ := hne_sdiff
          obtain ⟨hz'M', hz'not⟩ := Finset.mem_sdiff.mp hz'
          cases hmz' : m_a z' with
          | none =>
            exact ⟨z', Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmz'⟩),
              Or.inl ⟨hz'M', hmz'⟩⟩
          | some y' =>
            have hy'notM' : y' ∉ M' := fun hy'M' ↦
              hz'not (Finset.mem_filter.mpr ⟨hz'M', y', hy'M', hmz'⟩)
            rcases hadj_comp' hM' hz'M' (hm_a.1 z' y' hmz').2.2 with hy'M' | hy'A'
            · exact (hy'notM' hy'M').elim
            · have hyw' : y' ≠ w' := by
                intro h
                have hmw' : m_a y' = some z' := hm_a.2 z' y' hmz'
                rw [h, hma_none] at hmw'; cases hmw'
              exact ⟨y', Finset.mem_union_right _ (Finset.mem_erase.mpr ⟨hyw', hy'A'⟩),
                Or.inr ⟨Finset.mem_erase.mpr ⟨hyw', hy'A'⟩, z', hz'M', hmz'⟩⟩
        let fa : Finset V' → V' := fun M' ↦
          if hM' : M' ∈ Comps' then (h_wit_a M' hM').choose else none
        have hmaps_a : Set.MapsTo fa (Comps' : Set (Finset V'))
            ((S_unm ∪ A'.erase w' : Finset V') : Set V') := by
          intro M' hM'
          have hM'' : M' ∈ Comps' := Finset.mem_coe.mp hM'
          dsimp only [fa]; rw [dite_eq_left hM'']
          exact Finset.mem_coe.mpr (h_wit_a M' hM'').choose_spec.1
        have hinj_a : Set.InjOn fa (Comps' : Set (Finset V')) := by
          intro M'₁ hM'₁ M'₂ hM'₂ heq
          have h1 : M'₁ ∈ Comps' := Finset.mem_coe.mp hM'₁
          have h2 : M'₂ ∈ Comps' := Finset.mem_coe.mp hM'₂
          dsimp only [fa] at heq; rw [dite_eq_left h1, dite_eq_left h2] at heq
          have hw1 := (h_wit_a M'₁ h1).choose_spec.2
          have hw2 := (h_wit_a M'₂ h2).choose_spec.2
          rw [heq] at hw1
          by_contra hne
          rcases hw1 with ⟨hu1, hmu1⟩ | ⟨_, z₁, hz1, hm1⟩ <;>
            rcases hw2 with ⟨hu2, hmu2⟩ | ⟨_, z₂, hz2, hm2⟩
          · exact Finset.disjoint_left.mp (hComps'_disj hM'₁ hM'₂ hne) hu1 hu2
          · have hmz2 : m_a _ = some z₂ := hm_a.2 z₂ _ hm2; rw [hmz2] at hmu1; cases hmu1
          · have hmz1 : m_a _ = some z₁ := hm_a.2 z₁ _ hm1; rw [hmz1] at hmu2; cases hmu2
          · have hmz1 : m_a _ = some z₁ := hm_a.2 z₁ _ hm1
            have hmz2 : m_a _ = some z₂ := hm_a.2 z₂ _ hm2
            have hz12 : z₁ = z₂ := Option.some.inj (hmz1.symm.trans hmz2); subst hz12
            exact Finset.disjoint_left.mp (hComps'_disj hM'₁ hM'₂ hne) hz1 hz2
        have hle1 := Finset.card_le_card_of_injOn fa hmaps_a hinj_a
        have hle2 := Finset.card_union_le S_unm (A'.erase w')
        rw [Finset.card_erase_of_mem hw'A'] at hle2
        rw [unmatchedOn_def] at hunm_a
        change S_unm.card = Comps'.card - A'.card at hunm_a
        have hA'pos : 1 ≤ A'.card := Finset.card_pos.mpr ⟨w', hw'A'⟩
        have hlt_comp : A'.card < Comps'.card := by
          rw [hA'_card, hComps'_card]
          exact gallaiEdmonds_card_A_lt_card_comps
            ⟨(hCbasic K hK).1.choose, (hCbasic K hK).2.1 (hCbasic K hK).1.choose_spec⟩
        omega
      · exfalso
        obtain ⟨_, m_c, hm_c, hmax_c, hmc_none⟩ := _root_.SimpleGraph.mem_gallaiEdmondsD.mp hw'D
        have hunm_c := hunm_opt hm_c hmax_c
        -- Every `M' ∈ Comps'` has an unmatched vertex in `D'` or a match in `A'`, plus `w' ∈ C'`
        let S_unm_D := D'.filter fun z' : V' ↦ m_c z' = none
        have h_wit_c : ∀ M' ∈ Comps', ∃ u' ∈ S_unm_D ∪ A',
            (u' ∈ M' ∧ m_c u' = none) ∨ (u' ∈ A' ∧ ∃ z' ∈ M', m_c z' = some u') := by
          intro M' hM'
          have : Nonempty (M' : Set V') := (hM'_ne M' hM').to_subtype
          have hoddM' : Odd M'.card := by
            simpa using _root_.Papers.arxiv_2606_16921.SimpleGraph.IsFactorCritical.odd_card
              (hComps'_fc M' hM')
          let M'_in := M'.filter fun z' ↦ ∃ y' ∈ M', m_c z' = some y'
          have heven_in : Even M'_in.card := by
            let m_in : V' → Option V' := fun z' ↦ if z' ∈ M'_in then m_c z' else none
            have hm_in : H'.IsMatchOn M'_in m_in := by
              refine ⟨fun a b hab ↦ ?_, fun a b hab ↦ ?_⟩
              · by_cases ha : a ∈ M'_in
                · dsimp only [m_in] at hab; rw [ite_eq_left ha] at hab
                  obtain ⟨_, y', hy'M', hmay'⟩ := Finset.mem_filter.mp ha
                  have hby' : b = y' := Option.some.inj (hab.symm.trans hmay'); subst hby'
                  refine ⟨ha, Finset.mem_filter.mpr ⟨hy'M', a, (Finset.mem_filter.mp ha).1,
                    hm_c.2 a b hab⟩, (hm_c.1 a b hab).2.2⟩
                · dsimp only [m_in] at hab; rw [ite_eq_right ha] at hab; cases hab
              · by_cases ha : a ∈ M'_in
                · dsimp only [m_in] at hab ⊢; rw [ite_eq_left ha] at hab
                  obtain ⟨_, y', hy'M', hmay'⟩ := Finset.mem_filter.mp ha
                  have hby' : b = y' := Option.some.inj (hab.symm.trans hmay'); subst hby'
                  have hb : b ∈ M'_in := Finset.mem_filter.mpr
                    ⟨hy'M', a, (Finset.mem_filter.mp ha).1, hm_c.2 a b hab⟩
                  rw [ite_eq_left hb]; exact hm_c.2 a b hab
                · dsimp only [m_in] at hab; rw [ite_eq_right ha] at hab; cases hab
            have hfull : matchedOn M'_in m_in = M'_in.card := by
              rw [matchedOn_def]; congr 1; ext z'
              simp only [Finset.mem_filter, and_iff_left_iff_imp]
              intro hz'; obtain ⟨_, y', _, hzy'⟩ := Finset.mem_filter.mp hz'
              simp [m_in, hz', hzy']
            rw [← hfull]; exact even_matchedOn hm_in
          have hne_sdiff : (M' \ M'_in).Nonempty := by
            by_contra hempty
            rw [Finset.not_nonempty_iff_eq_empty, Finset.sdiff_eq_empty_iff_subset] at hempty
            have heq : M'_in = M' := Finset.eq_of_subset_of_card_le (Finset.filter_subset _ _)
              (Finset.card_le_card hempty)
            rw [← heq] at hoddM'; obtain ⟨r, hr⟩ := hoddM'; obtain ⟨s, hs⟩ := heven_in; omega
          obtain ⟨z', hz'⟩ := hne_sdiff
          obtain ⟨hz'M', hz'not⟩ := Finset.mem_sdiff.mp hz'
          cases hmz' : m_c z' with
          | none =>
            have hz'D' : z' ∈ D' := Finset.mem_biUnion.mpr ⟨M', hM', hz'M'⟩
            exact ⟨z', Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hz'D', hmz'⟩),
              Or.inl ⟨hz'M', hmz'⟩⟩
          | some y' =>
            have hy'notM' : y' ∉ M' := fun hy'M' ↦
              hz'not (Finset.mem_filter.mpr ⟨hz'M', y', hy'M', hmz'⟩)
            rcases hadj_comp' hM' hz'M' (hm_c.1 z' y' hmz').2.2 with hy'M' | hy'A'
            · exact (hy'notM' hy'M').elim
            · exact ⟨y', Finset.mem_union_right _ hy'A', Or.inr ⟨hy'A', z', hz'M', hmz'⟩⟩
        let fc : Finset V' → V' := fun M' ↦
          if hM' : M' ∈ Comps' then (h_wit_c M' hM').choose else none
        have hmaps_c : Set.MapsTo fc (Comps' : Set (Finset V'))
            ((S_unm_D ∪ A' : Finset V') : Set V') := by
          intro M' hM'
          have hM'' : M' ∈ Comps' := Finset.mem_coe.mp hM'
          dsimp only [fc]; rw [dite_eq_left hM'']
          exact Finset.mem_coe.mpr (h_wit_c M' hM'').choose_spec.1
        have hinj_c : Set.InjOn fc (Comps' : Set (Finset V')) := by
          intro M'₁ hM'₁ M'₂ hM'₂ heq
          have h1 : M'₁ ∈ Comps' := Finset.mem_coe.mp hM'₁
          have h2 : M'₂ ∈ Comps' := Finset.mem_coe.mp hM'₂
          dsimp only [fc] at heq; rw [dite_eq_left h1, dite_eq_left h2] at heq
          have hw1 := (h_wit_c M'₁ h1).choose_spec.2
          have hw2 := (h_wit_c M'₂ h2).choose_spec.2
          rw [heq] at hw1
          by_contra hne
          rcases hw1 with ⟨hu1, hmu1⟩ | ⟨_, z₁, hz1, hm1⟩ <;>
            rcases hw2 with ⟨hu2, hmu2⟩ | ⟨_, z₂, hz2, hm2⟩
          · exact Finset.disjoint_left.mp (hComps'_disj hM'₁ hM'₂ hne) hu1 hu2
          · have hmz2 : m_c _ = some z₂ := hm_c.2 z₂ _ hm2; rw [hmz2] at hmu1; cases hmu1
          · have hmz1 : m_c _ = some z₁ := hm_c.2 z₁ _ hm1; rw [hmz1] at hmu2; cases hmu2
          · have hmz1 : m_c _ = some z₁ := hm_c.2 z₁ _ hm1
            have hmz2 : m_c _ = some z₂ := hm_c.2 z₂ _ hm2
            have hz12 : z₁ = z₂ := Option.some.inj (hmz1.symm.trans hmz2); subst hz12
            exact Finset.disjoint_left.mp (hComps'_disj hM'₁ hM'₂ hne) hz1 hz2
        have hle1 := Finset.card_le_card_of_injOn fc hmaps_c hinj_c
        have hle2 := Finset.card_union_le S_unm_D A'
        have hsub_unm : insert w' S_unm_D ⊆ Finset.univ.filter fun z' : V' ↦ m_c z' = none := by
          intro z' hz'
          rcases Finset.mem_insert.mp hz' with rfl | hz'
          · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmc_none⟩
          · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hz').2⟩
        have hw'_not_D : w' ∉ S_unm_D := fun h ↦
          Finset.disjoint_left.mp hdisj_DC' (Finset.mem_filter.mp h).1 hw'C'
        have hle3 := Finset.card_le_card hsub_unm
        rw [Finset.card_insert_of_notMem hw'_not_D] at hle3
        rw [unmatchedOn_def] at hunm_c
        omega
  refine ⟨?_, ?_⟩
  · ext w'
    rw [_root_.SimpleGraph.mem_gallaiEdmondsA, hD'_eq]
    constructor
    · rintro ⟨_, hw'NotD', d', hd'D', hadj⟩
      rcases huniv_part w' with h | hw'A' | hw'C'
      · exact (hw'NotD' h).elim
      · exact hw'A'
      · obtain ⟨M', hM', hd'M'⟩ := Finset.mem_biUnion.mp hd'D'
        rcases hadj_comp' hM' hd'M' hadj with hw'M' | hw'A'
        · exact (Finset.disjoint_left.mp hdisj_DC'
            (Finset.mem_biUnion.mpr ⟨M', hM', hw'M'⟩) hw'C').elim
        · exact (Finset.disjoint_left.mp hdisj_AC' hw'A' hw'C').elim
    · intro hw'A'
      have hw'NotD' : w' ∉ D' := Finset.disjoint_left.mp hdisj_DA'.symm hw'A'
      obtain ⟨a, haA, rfl⟩ := Finset.mem_image.mp hw'A'
      obtain ⟨_, _, d, hdD, hadj⟩ := _root_.SimpleGraph.mem_gallaiEdmondsA.mp haA
      have hd'D' : contractVert X d ∈ D' := (hD'_proj d).mpr hdD
      have hne : contractVert X a ≠ contractVert X d := fun h ↦ hw'NotD' (h ▸ hd'D')
      exact ⟨Finset.mem_univ _, hw'NotD', contractVert X d, hd'D',
        contract_adj_of_adj X hadj hne.symm⟩
  · obtain ⟨hC'basic, hC'closed, hC'disj, hC'un⟩ := H'.gallaiEdmondsComps_props Finset.univ
    ext M'
    constructor
    · intro hM'
      obtain ⟨⟨z', hz'M'⟩, _, _⟩ := hC'basic M' hM'
      have hz'D' : z' ∈ D' := hD'_eq ▸ (hC'basic M' hM').2.1 hz'M'
      obtain ⟨N', hN'Comps', hz'N'⟩ := Finset.mem_biUnion.mp hz'D'
      suffices heq : M' = N' by rwa [heq]
      ext y'
      constructor
      · intro hy'M'
        obtain ⟨p⟩ := (hC'basic M' hM').2.2 ⟨z', hz'M'⟩ ⟨y', hy'M'⟩
        have hwalk : ∀ {a b : (M' : Set V')},
            (H'.induce (M' : Set V')).Walk a b → a.1 ∈ N' → b.1 ∈ N' := by
          intro a b q haN
          induction q with
          | nil => exact haN
          | @cons a b c hab _ ih =>
            rcases hadj_comp' hN'Comps' haN hab with hbN' | hbA'
            · exact ih hbN'
            · have hbD' : b.1 ∈ D' := hD'_eq ▸ (hC'basic M' hM').2.1 b.2
              exact (Finset.disjoint_left.mp hdisj_DA' hbD' hbA').elim
        exact hwalk p hz'N'
      · intro hy'N'
        have : Nonempty (N' : Set V') := (hM'_ne N' hN'Comps').to_subtype
        obtain ⟨p⟩ := IsFactorCritical.connected (hComps'_fc N' hN'Comps') ⟨z', hz'N'⟩ ⟨y', hy'N'⟩
        have hwalk : ∀ {a b : (N' : Set V')},
            (H'.induce (N' : Set V')).Walk a b → a.1 ∈ M' → b.1 ∈ M' := by
          intro a b q haM
          induction q with
          | nil => exact haM
          | @cons a b c hab _ ih =>
            have hbD : b.1 ∈ H'.gallaiEdmondsD Finset.univ :=
              hD'_eq ▸ Finset.mem_biUnion.mpr ⟨N', hN'Comps', b.2⟩
            exact ih (hC'closed M' hM' a.1 haM b.1 hbD hab)
        exact hwalk p hz'M'
    · intro hM'
      obtain ⟨z', hz'M'⟩ := hM'_ne M' hM'
      have hz'D : z' ∈ H'.gallaiEdmondsD Finset.univ :=
        hD'_eq ▸ Finset.mem_biUnion.mpr ⟨M', hM', hz'M'⟩
      obtain ⟨L', hL', hz'L'⟩ := Finset.mem_biUnion.mp (hC'un.symm ▸ hz'D)
      suffices heq : M' = L' by rwa [heq]
      ext y'
      constructor
      · intro hy'M'
        have : Nonempty (M' : Set V') := (hM'_ne M' hM').to_subtype
        obtain ⟨p⟩ := IsFactorCritical.connected (hComps'_fc M' hM') ⟨z', hz'M'⟩ ⟨y', hy'M'⟩
        have hwalk : ∀ {a b : (M' : Set V')},
            (H'.induce (M' : Set V')).Walk a b → a.1 ∈ L' → b.1 ∈ L' := by
          intro a b q haL
          induction q with
          | nil => exact haL
          | @cons a b c hab _ ih =>
            have hbD : b.1 ∈ H'.gallaiEdmondsD Finset.univ :=
              hD'_eq ▸ Finset.mem_biUnion.mpr ⟨M', hM', b.2⟩
            exact ih (hC'closed L' hL' a.1 haL b.1 hbD hab)
        exact hwalk p hz'L'
      · intro hy'L'
        obtain ⟨p⟩ := (hC'basic L' hL').2.2 ⟨z', hz'L'⟩ ⟨y', hy'L'⟩
        have hwalk : ∀ {a b : (L' : Set V')},
            (H'.induce (L' : Set V')).Walk a b → a.1 ∈ M' → b.1 ∈ M' := by
          intro a b q haM
          induction q with
          | nil => exact haM
          | @cons a b c hab _ ih =>
            rcases hadj_comp' hM' haM hab with hbM' | hbA'
            · exact ih hbM'
            · have hbD' : b.1 ∈ D' := hD'_eq ▸ (hC'basic L' hL').2.1 b.2
              exact (Finset.disjoint_left.mp hdisj_DA' hbD' hbA').elim
        exact hwalk p hz'M'

end GallaiEdmondsContract

end Papers.arxiv_2606_16921
