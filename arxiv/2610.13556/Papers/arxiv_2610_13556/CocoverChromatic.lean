module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jiang Jiang, Yuhan Jiang, Yiyang Li, Lujia
   Wang, Aitao Zhang, "Disjoint unions and fixed-parameter algorithms for chromatic villainy",
   arXiv:2610.13556, https://arxiv.org/abs/2610.13556. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2610_13556.Defs
public import Papers.arxiv_2610_13556.StructuralDichotomy

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Sort
public import Mathlib.Data.Nat.Log
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Chromatic Number on Graphs with a Small Complement Cover (`arXiv:2610.13556`, Lemma 5.6)

Formalizes **Lemma 5.6** of Jiang, Jiang, Li, Wang, and Zhang
(`arXiv:2610.13556`): when $V(G) \setminus U$ is a clique and $|U| = s$, enumerating all
independent-set partitions $\pi$ of $U$ and solving bipartite maximum matching between $\pi$
and $V(G) \setminus U$ computes $\chi(G)$ in $2^{O(s \log(s+2))}(n+1)^{O(1)}$ steps.

## Main declarations

- `Papers.arxiv_2610_13556.IsIndepPartition`, `Papers.arxiv_2610_13556.partCliqueBipartite`,
  `Papers.arxiv_2610_13556.chromaticNumber_toNat_eq_min_indepPartition`: min-max characterization
  $\chi(G) = \min_{\pi} (|\pi| + |U^c| - \nu(H_\pi))$.
- `Papers.arxiv_2610_13556.bipartiteMaxMatchingSize`,
  `Papers.arxiv_2610_13556.bipartiteMaxMatchingSize_eq_matchingNumber`: verified augmenting-path
  bipartite maximum matching algorithm.
- `Papers.arxiv_2610_13556.computeChromaticNumberCocover`,
  `Papers.arxiv_2610_13556.computeChromaticNumberCocover_eq`,
  `Papers.arxiv_2610_13556.chromaticNumberCocoverSteps_le`: exact FPT algorithm and
  $2^{O(s \log(s+2))}(n+1)^{O(1)}$ step bound (**Lemma 5.6**).

## Source correspondence & errata

- `chromatic_villainy_unions_recognition.tex` (`arXiv:2610.13556`),
  Section 5.4, Lemma 5.6 (, lines 1567–1586). Errata: None.
-/

@[expose] public section

namespace Papers.arxiv_2610_13556

open SimpleGraph Finset

section CliqueComplementChromatic

/-- A partition `π : Finset (Finset V)` of `U` into nonempty pairwise-disjoint independent sets
of `G`. -/
def IsIndepPartition {V : Type*} [DecidableEq V] (G : SimpleGraph V) (U : Finset V)
    (π : Finset (Finset V)) : Prop :=
  (∀ P ∈ π, P.Nonempty ∧ P ⊆ U ∧ G.IsIndepSet (P : Set V)) ∧
    (π : Set (Finset V)).PairwiseDisjoint id ∧
    π.biUnion id = U

lemma isIndepPartition_iff_finset {V : Type*} [DecidableEq V] (G : SimpleGraph V) (U : Finset V)
    (π : Finset (Finset V)) :
    IsIndepPartition G U π ↔
      (∀ P ∈ π, P.Nonempty ∧ P ⊆ U ∧ ∀ u ∈ P, ∀ v ∈ P, u ≠ v → ¬ G.Adj u v) ∧
        (∀ P₁ ∈ π, ∀ P₂ ∈ π, P₁ ≠ P₂ → Disjoint P₁ P₂) ∧
        π.biUnion id = U := by
  simp only [IsIndepPartition, SimpleGraph.IsIndepSet, Set.Pairwise, mem_coe]; rfl

instance decidableIsIndepPartition {V : Type*} [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (U : Finset V) (π : Finset (Finset V)) :
    Decidable (IsIndepPartition G U π) :=
  decidable_of_iff _ (isIndepPartition_iff_finset G U π).symm

/-- The finite set of all independent-set partitions of `U` in `G`. -/
def indepPartitions {V : Type*} [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (U : Finset V) : Finset (Finset (Finset V)) :=
  U.powerset.powerset.filter (IsIndepPartition G U)

lemma singletonPartition_mem_indepPartitions {V : Type*} [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (U : Finset V) :
    U.image singleton ∈ indepPartitions G U := by
  rw [indepPartitions, mem_filter]
  refine ⟨Finset.mem_powerset.mpr fun P hP ↦ ?_,
    fun P hP ↦ ?_, fun P₁ h1 P₂ h2 hne ↦ ?_, by ext v; simp⟩
  · rcases mem_image.mp hP with ⟨u, hu, rfl⟩
    exact Finset.mem_powerset.mpr (Finset.singleton_subset_iff.mpr hu)
  · rcases mem_image.mp hP with ⟨u, hu, rfl⟩
    refine ⟨Finset.singleton_nonempty u, Finset.singleton_subset_iff.mpr hu, fun x hx y hy hne ↦ ?_⟩
    rw [mem_coe, mem_singleton] at hx hy; exact (hne (hx.trans hy.symm)).elim
  · rcases mem_image.mp h1 with ⟨u₁, _, rfl⟩; rcases mem_image.mp h2 with ⟨u₂, _, rfl⟩
    exact Finset.disjoint_singleton.mpr fun h ↦ hne (congrArg singleton h)

lemma indepPartitions_nonempty {V : Type*} [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (U : Finset V) :
    (indepPartitions G U).Nonempty :=
  ⟨U.image singleton, singletonPartition_mem_indepPartitions G U⟩

lemma IsIndepPartition.card_le {V : Type*} [DecidableEq V] {G : SimpleGraph V} {U : Finset V}
    {π : Finset (Finset V)} (hπ : IsIndepPartition G U π) : #π ≤ #U := by
  have hex : ∀ P ∈ π, ∃ u ∈ U, u ∈ P := fun P hP ↦ by
    obtain ⟨⟨u, hu⟩, hsub, _⟩ := hπ.1 P hP; exact ⟨u, hsub hu, hu⟩
  choose f hfU hfP using hex
  by_cases hemp : π = ∅
  · simp [hemp]
  · obtain ⟨P₀, hP₀⟩ := Finset.nonempty_iff_ne_empty.mpr hemp
    refine Finset.card_le_card_of_injOn (fun P ↦ if hP : P ∈ π then f P hP else f P₀ hP₀)
      (fun P hP ↦ by rw [mem_coe] at hP ⊢; simp [hP, hfU P hP]) ?_
    intro P₁ hP₁ P₂ hP₂ heq; rw [mem_coe] at hP₁ hP₂; simp only [hP₁, hP₂, ↓reduceDIte] at heq
    by_contra hne
    exact Finset.disjoint_left.mp (hπ.2.1 hP₁ hP₂ hne) (hfP P₁ hP₁) (heq ▸ hfP P₂ hP₂)

/-- The bipartite graph between parts `P ∈ π` and clique vertices `v ∈ Uᶜ`, joining `P` to `v`
whenever `v` has no neighbor in `P`. -/
def partCliqueBipartite {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (U : Finset V) (π : Finset (Finset V)) :
    SimpleGraph ((π : Set (Finset V)) ⊕ ((Uᶜ : Finset V) : Set V)) where
  Adj
    | .inl P, .inr v => ∀ u ∈ P.1, ¬ G.Adj u v.1
    | .inr v, .inl P => ∀ u ∈ P.1, ¬ G.Adj u v.1
    | .inl _, .inl _ => False
    | .inr _, .inr _ => False
  symm := ⟨fun x y h ↦ by rcases x with P₁ | v₁ <;> rcases y with P₂ | v₂ <;> exact h⟩
  loopless := ⟨fun x h ↦ by rcases x with P | v <;> exact h⟩

private lemma matchingNumber_partCliqueBipartite_le {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (U : Finset V) (π : Finset (Finset V)) :
    (partCliqueBipartite G U π).maxMatchingSize ≤ #π := by
  obtain ⟨M, hM, hcard⟩ := (partCliqueBipartite G U π).exists_isMatchingSet_card_eq_maxMatchingSize
  rw [← hcard]
  have hex : ∀ e ∈ M, ∃ P : ↥π, (Sum.inl P : ↥π ⊕ ↥(Uᶜ)) ∈ e := by
    intro e he; have hadj := hM.1 he
    induction e using Sym2.ind with | _ a b =>
    rcases a with P | v <;> rcases b with P' | v'
    · exact (hadj : False).elim
    · exact ⟨P, Sym2.mem_mk_left _ _⟩
    · exact ⟨P', Sym2.mem_mk_right _ _⟩
    · exact (hadj : False).elim
  choose f hf using hex
  by_cases hM0 : M = ∅
  · simp [hM0]
  · obtain ⟨e₀, he₀⟩ := Finset.nonempty_iff_ne_empty.mpr hM0
    calc #M ≤ #(univ : Finset (↥π)) := by
          refine Finset.card_le_card_of_injOn (fun e ↦ if he : e ∈ M then f e he else f e₀ he₀)
            (fun _ _ ↦ mem_univ _) fun e₁ he₁ e₂ he₂ heq ↦ ?_
          rw [mem_coe] at he₁ he₂; simp only [he₁, he₂, ↓reduceDIte] at heq
          exact isMatchingSet_eq_of_mem hM he₁ he₂ (hf e₁ he₁) (heq ▸ hf e₂ he₂)
      _ = #π := Fintype.card_coe π

/-- **Lemma 5.6 (, structural formula)**: When `Uᶜ` is a clique in `G`,
`G.chromaticNumber.toNat` equals the minimum of
`#π + #(Uᶜ) - (partCliqueBipartite G U π).maxMatchingSize` over all independent-set partitions `π`
of `U`. -/
theorem chromaticNumber_toNat_eq_min_indepPartition
    {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (U : Finset V) (hclique : G.IsClique (Uᶜ : Set V)) :
    G.chromaticNumber.toNat =
      (indepPartitions G U).inf' (indepPartitions_nonempty G U) fun π ↦
        #π + #(Uᶜ) - (partCliqueBipartite G U π).maxMatchingSize := by
  apply le_antisymm
  · refine Finset.le_inf' _ _ fun π hπ_mem ↦ ?_
    have hπ : IsIndepPartition G U π := (mem_filter.mp hπ_mem).2
    obtain ⟨M, hM, hMcard⟩ :=
      (partCliqueBipartite G U π).exists_isMatchingSet_card_eq_maxMatchingSize
    have hM_le_π : #M ≤ #π := hMcard ▸ matchingNumber_partCliqueBipartite_le G U π
    let p := #π; let w := #(Uᶜ); let k := p + w - #M
    let eP : Fin p ≃ ↥π := (Fintype.equivFinOfCardEq (Fintype.card_coe π)).symm
    have hpart_uniq : ∀ u ∈ U, ∃! P : ↥π, u ∈ P.1 := by
      intro u hu; rcases mem_biUnion.mp (hπ.2.2.symm ▸ hu) with ⟨P, hP, huP⟩
      refine ⟨⟨P, hP⟩, huP, fun P' huP' ↦ Subtype.ext ?_⟩
      by_contra hne; exact Finset.disjoint_left.mp (hπ.2.1 P'.2 hP hne) huP' huP
    let matchedV : Finset (↥(Uᶜ)) := univ.filter fun v : ↥(Uᶜ) ↦
      ∃ P : ↥π, s((Sum.inl P : ↥π ⊕ ↥(Uᶜ)), Sum.inr v) ∈ M
    have hmatched_inj : ∀ v ∈ matchedV, ∃! P : ↥π,
        s((Sum.inl P : ↥π ⊕ ↥(Uᶜ)), Sum.inr v) ∈ M := by
      intro v hv; rcases (mem_filter.mp hv).2 with ⟨P, hP⟩
      refine ⟨P, hP, fun P' hP' ↦ ?_⟩
      rcases Sym2.eq_iff.mp
        (isMatchingSet_eq_of_mem hM hP' hP (Sym2.mem_mk_right _ _) (Sym2.mem_mk_right _ _))
        with ⟨hL, _⟩ | ⟨hL, _⟩
      · exact Sum.inl.inj hL
      · cases hL
    have hcard_matchedV : #matchedV = #M := by
      rw [Finset.card_bij (s := matchedV) (t := M)
        (fun v hv ↦ s(.inl (hmatched_inj v hv).choose, .inr v))
        (fun v hv ↦ (hmatched_inj v hv).choose_spec.1)
        (fun v₁ hv₁ v₂ hv₂ h ↦ by
          rcases Sym2.eq_iff.mp h with ⟨_, hR⟩ | ⟨hR, _⟩
          · exact Sum.inr.inj hR
          · cases hR) ?_]
      intro e he; have hadj := hM.1 he
      induction e using Sym2.ind with | _ a b =>
      rcases a with P | v <;> rcases b with P' | v'
      · exact (hadj : False).elim
      · have hv : v' ∈ matchedV := mem_filter.mpr ⟨mem_univ _, ⟨P, he⟩⟩
        exact ⟨v', hv, by rw [((hmatched_inj v' hv).choose_spec.2 P he).symm]⟩
      · have he' : s(Sum.inl P', Sum.inr v) ∈ M := by rwa [Sym2.eq_swap]
        have hv : v ∈ matchedV := mem_filter.mpr ⟨mem_univ _, ⟨P', he'⟩⟩
        exact ⟨v, hv, by rw [((hmatched_inj v hv).choose_spec.2 P' he').symm, Sym2.eq_swap]⟩
      · exact (hadj : False).elim
    have hp_le_k : p ≤ k := by
      have hMw : #M ≤ w :=
        hcard_matchedV ▸ (Finset.card_le_univ matchedV).trans_eq (Fintype.card_coe _)
      dsimp only [p, w, k]; omega
    let unmV := {v : ↥(Uᶜ) // v ∉ matchedV}
    let eUnm : unmV ≃ Fin (w - #M) := Fintype.equivOfCardEq (by
      simp only [unmV, Fintype.card_subtype_compl, Fintype.card_coe, hcard_matchedV,
        Fintype.card_fin]; rfl)
    let col : V → Fin k := fun x ↦
      if hxU : x ∈ U then
        let i := eP.symm (hpart_uniq x hxU).choose; ⟨i.1, Nat.lt_of_lt_of_le i.2 hp_le_k⟩
      else
        let v : ↥(Uᶜ) := ⟨x, mem_compl.mpr hxU⟩
        if hv : v ∈ matchedV then
          let i := eP.symm (hmatched_inj v hv).choose; ⟨i.1, Nat.lt_of_lt_of_le i.2 hp_le_k⟩
        else ⟨p + (eUnm ⟨v, hv⟩).1, by omega⟩
    have hcol_U : ∀ {x : V} (hxU : x ∈ U),
        (col x).1 = (eP.symm (hpart_uniq x hxU).choose).1 := fun hxU ↦ by simp [col, hxU]
    have hcol_matched : ∀ {x : V} (hxU : x ∉ U)
        (hv : (⟨x, mem_compl.mpr hxU⟩ : ↥(Uᶜ)) ∈ matchedV),
        (col x).1 = (eP.symm (hmatched_inj ⟨x, mem_compl.mpr hxU⟩ hv).choose).1 := fun hxU hv ↦ by
      simp [col, hxU, hv]
    have hcol_unm : ∀ {x : V} (hxU : x ∉ U)
        (hv : (⟨x, mem_compl.mpr hxU⟩ : ↥(Uᶜ)) ∉ matchedV),
        (col x).1 = p + (eUnm ⟨⟨x, mem_compl.mpr hxU⟩, hv⟩).1 := fun hxU hv ↦ by simp [col, hxU, hv]
    have hcol_valid : ∀ {x y : V}, G.Adj x y → col x ≠ col y := by
      intro x y hadj heq; have hval : (col x).1 = (col y).1 := congrArg Fin.val heq
      by_cases hxU : x ∈ U <;> by_cases hyU : y ∈ U
      · rw [hcol_U hxU, hcol_U hyU] at hval
        have hPeq := eP.symm.injective (Fin.ext hval)
        exact (hπ.1 _ (hpart_uniq x hxU).choose.2).2.2
          (hpart_uniq x hxU).choose_spec.1 (hPeq ▸ (hpart_uniq y hyU).choose_spec.1) hadj.ne hadj
      · let vy : ↥(Uᶜ) := ⟨y, mem_compl.mpr hyU⟩
        by_cases hvy : vy ∈ matchedV
        · rw [hcol_U hxU, hcol_matched hyU hvy] at hval
          have hPeq := eP.symm.injective (Fin.ext hval)
          exact (hM.1 (hmatched_inj vy hvy).choose_spec.1) x
            (hPeq ▸ (hpart_uniq x hxU).choose_spec.1) hadj
        · rw [hcol_U hxU, hcol_unm hyU hvy] at hval
          have hlt := (eP.symm (hpart_uniq x hxU).choose).2; omega
      · let vx : ↥(Uᶜ) := ⟨x, mem_compl.mpr hxU⟩
        by_cases hvx : vx ∈ matchedV
        · rw [hcol_matched hxU hvx, hcol_U hyU] at hval
          have hPeq := eP.symm.injective (Fin.ext hval)
          exact (hM.1 (hmatched_inj vx hvx).choose_spec.1) y
            (hPeq.symm ▸ (hpart_uniq y hyU).choose_spec.1) hadj.symm
        · rw [hcol_unm hxU hvx, hcol_U hyU] at hval
          have hlt := (eP.symm (hpart_uniq y hyU).choose).2; omega
      · let vx : ↥(Uᶜ) := ⟨x, mem_compl.mpr hxU⟩; let vy : ↥(Uᶜ) := ⟨y, mem_compl.mpr hyU⟩
        have hxy_ne : vx ≠ vy := fun h ↦ hadj.ne (congrArg Subtype.val h)
        by_cases hvx : vx ∈ matchedV <;> by_cases hvy : vy ∈ matchedV
        · rw [hcol_matched hxU hvx, hcol_matched hyU hvy] at hval
          have hPeq := eP.symm.injective (Fin.ext hval)
          rcases Sym2.eq_iff.mp (isMatchingSet_eq_of_mem hM (hmatched_inj vx hvx).choose_spec.1
            (hPeq ▸ (hmatched_inj vy hvy).choose_spec.1)
            (Sym2.mem_mk_left _ _) (Sym2.mem_mk_left _ _)) with ⟨_, hR⟩ | ⟨hR, _⟩
          · exact hxy_ne (Sum.inr.inj hR)
          · cases hR
        · rw [hcol_matched hxU hvx, hcol_unm hyU hvy] at hval
          have hlt := (eP.symm (hmatched_inj vx hvx).choose).2; omega
        · rw [hcol_unm hxU hvx, hcol_matched hyU hvy] at hval
          have hlt := (eP.symm (hmatched_inj vy hvy).choose).2; omega
        · rw [hcol_unm hxU hvx, hcol_unm hyU hvy] at hval
          exact hxy_ne (congrArg Subtype.val (eUnm.injective (Fin.ext (Nat.add_left_cancel hval))))
    have hle : G.chromaticNumber ≤ k :=
      (Coloring.mk col hcol_valid).colorable.chromaticNumber_le.trans_eq (by simp)
    have hne_top : G.chromaticNumber ≠ ⊤ :=
      ne_top_of_le_ne_top (ENat.natCast_ne_top _) G.chromaticNumber_le_card
    rw [← ENat.natCast_toNat hne_top] at hle
    simpa [k, p, w, hMcard] using Nat.cast_le.mp hle
  · have hne_top : G.chromaticNumber ≠ ⊤ :=
      ne_top_of_le_ne_top (ENat.natCast_ne_top _) G.chromaticNumber_le_card
    obtain ⟨y⟩ := colorable_of_chromaticNumber_ne_top hne_top
    let k := G.chromaticNumber.toNat
    let partOf : U → Finset V := fun u ↦ U.filter fun v ↦ y v = y u.1
    let π : Finset (Finset V) := univ.image partOf
    have hπ_mem : π ∈ indepPartitions G U := by
      rw [indepPartitions, mem_filter]
      refine ⟨Finset.mem_powerset.mpr fun P hP ↦ ?_, fun P hP ↦ ?_, fun P₁ h1 P₂ h2 hne ↦ ?_, ?_⟩
      · rcases mem_image.mp hP with ⟨u, _, rfl⟩; exact Finset.mem_powerset.mpr (filter_subset _ _)
      · rcases mem_image.mp hP with ⟨u, _, rfl⟩
        refine ⟨⟨u.1, mem_filter.mpr ⟨u.2, rfl⟩⟩, filter_subset _ _, fun a ha b hb _ hadj ↦ ?_⟩
        rw [mem_coe, mem_filter] at ha hb; exact y.valid hadj (ha.2.trans hb.2.symm)
      · rcases mem_image.mp h1 with ⟨u₁, _, rfl⟩; rcases mem_image.mp h2 with ⟨u₂, _, rfl⟩
        refine Finset.disjoint_left.mpr fun v hv₁ hv₂ ↦ hne ?_
        dsimp only [id_eq] at hv₁ hv₂; rw [mem_filter] at hv₁ hv₂
        ext z; simp only [partOf, mem_filter]
        exact ⟨fun ⟨hzU, hz1⟩ ↦ ⟨hzU, hz1.trans (hv₁.2.symm.trans hv₂.2)⟩,
          fun ⟨hzU, hz2⟩ ↦ ⟨hzU, hz2.trans (hv₂.2.symm.trans hv₁.2)⟩⟩
      · ext v; simp only [mem_biUnion, id_eq, π, mem_image, mem_univ, true_and]
        exact ⟨fun ⟨_, ⟨u, rfl⟩, hv⟩ ↦ (mem_filter.mp hv).1,
          fun hvU ↦ ⟨partOf ⟨v, hvU⟩, ⟨⟨v, hvU⟩, rfl⟩, mem_filter.mpr ⟨hvU, rfl⟩⟩⟩
    have hpart_col : ∀ P : ↥π, ∃ c : Fin k, ∀ u ∈ P.1, y u = c := by
      rintro ⟨P, hP⟩; rcases mem_image.mp hP with ⟨u, _, rfl⟩
      exact ⟨y u.1, fun v hv ↦ (mem_filter.mp hv).2⟩
    choose colP hcolP using hpart_col
    have hcolP_inj : Function.Injective colP := by
      intro P₁ P₂ heq
      obtain ⟨u₁, hu₁⟩ := ((mem_filter.mp hπ_mem).2.1 P₁.1 P₁.2).1
      obtain ⟨u₂, hu₂⟩ := ((mem_filter.mp hπ_mem).2.1 P₂.1 P₂.2).1
      by_contra hne
      rcases mem_image.mp P₁.2 with ⟨w₁, _, hw₁⟩
      have hu₁_filt : u₁ ∈ partOf w₁ := hw₁ ▸ hu₁
      have hu₂_in : u₂ ∈ P₁.1 := by
        rw [← hw₁]; refine mem_filter.mpr ⟨((mem_filter.mp hπ_mem).2.1 P₂.1 P₂.2).2.1 hu₂, ?_⟩
        rw [hcolP P₂ u₂ hu₂, ← heq, ← hcolP P₁ u₁ hu₁]; exact (mem_filter.mp hu₁_filt).2
      have hdisj := (mem_filter.mp hπ_mem).2.2.1 P₁.2 P₂.2 (fun h ↦ hne (Subtype.ext h))
      exact Finset.disjoint_left.mp hdisj hu₂_in hu₂
    have hy_compl_inj : ∀ v₁ ∈ Uᶜ, ∀ v₂ ∈ Uᶜ, y v₁ = y v₂ → v₁ = v₂ := by
      intro v₁ hv₁ v₂ hv₂ heq; by_contra hne
      exact y.valid (hclique (Finset.coe_compl U ▸ mem_coe.mpr hv₁)
        (Finset.coe_compl U ▸ mem_coe.mpr hv₂) hne) heq
    let sharedPairs : Finset (↥π × ↥(Uᶜ)) :=
      univ.filter fun p : ↥π × ↥(Uᶜ) ↦ colP p.1 = y p.2.1
    let M : Finset (Sym2 (↥π ⊕ ↥(Uᶜ))) :=
      sharedPairs.image fun p ↦ s(Sum.inl p.1, Sum.inr p.2)
    have hM_valid : (partCliqueBipartite G U π).IsMatchingSet (M : Set (Sym2 (↥π ⊕ ↥(Uᶜ)))) := by
      refine isMatchingSet_finset_iff.mpr ⟨fun e he ↦ ?_, fun e₁ he₁ e₂ he₂ hne z hz₁ hz₂ ↦ ?_⟩
      · rcases mem_image.mp he with ⟨⟨P, v⟩, hp, rfl⟩
        exact fun u hu hadj ↦ y.valid hadj ((hcolP P u hu).trans (mem_filter.mp hp).2)
      · rcases mem_image.mp he₁ with ⟨⟨P₁, v₁⟩, hp₁, rfl⟩
        rcases mem_image.mp he₂ with ⟨⟨P₂, v₂⟩, hp₂, rfl⟩
        have hc1 : colP P₁ = y v₁.1 := (mem_filter.mp hp₁).2
        have hc2 : colP P₂ = y v₂.1 := (mem_filter.mp hp₂).2
        rcases Sym2.mem_iff.mp hz₁ with rfl | rfl <;> rcases Sym2.mem_iff.mp hz₂ with h2 | h2
        · cases h2
          cases Subtype.ext (hy_compl_inj v₁.1 v₁.2 v₂.1 v₂.2 (hc1.symm.trans hc2))
          exact hne rfl
        · cases h2
        · cases h2
        · cases h2; cases hcolP_inj (hc1.trans hc2.symm); exact hne rfl
    have hcard_M : #M = #sharedPairs := by
      refine Finset.card_image_of_injective _ fun ⟨P₁, v₁⟩ ⟨P₂, v₂⟩ h ↦ ?_
      rcases Sym2.eq_iff.mp h with ⟨h1, h2⟩ | ⟨h1, _⟩
      · cases Sum.inl.inj h1; cases Sum.inr.inj h2; rfl
      · cases h1
    let colsU : Finset (Fin k) := univ.image colP; let colsW : Finset (Fin k) := (Uᶜ).image y
    have hcard_colsU : #colsU = #π :=
      (Finset.card_image_of_injective _ hcolP_inj).trans (Fintype.card_coe π)
    have hcard_colsW : #colsW = #(Uᶜ) :=
      Finset.card_image_of_injOn fun v₁ hv₁ v₂ hv₂ h ↦ hy_compl_inj v₁ hv₁ v₂ hv₂ h
    have hcard_inter : #(colsU ∩ colsW) = #sharedPairs := by
      rw [Finset.card_bij (s := sharedPairs) (t := colsU ∩ colsW) (fun p _ ↦ colP p.1)
        (fun ⟨P, v⟩ hp ↦ mem_inter.mpr ⟨mem_image.mpr ⟨P, mem_univ _, rfl⟩,
          (mem_filter.mp hp).2 ▸ mem_image.mpr ⟨v.1, v.2, rfl⟩⟩)
        (fun ⟨P₁, v₁⟩ hp₁ ⟨P₂, v₂⟩ hp₂ h ↦ by
          have hP := hcolP_inj h
          have hv : v₁ = v₂ := Subtype.ext (hy_compl_inj v₁.1 v₁.2 v₂.1 v₂.2
            ((mem_filter.mp hp₁).2.symm.trans (h.trans (mem_filter.mp hp₂).2)))
          cases hP; cases hv; rfl)
        (fun c hc ↦ by
          rcases mem_inter.mp hc with ⟨hcU, hcW⟩; rcases mem_image.mp hcU with ⟨P, _, rfl⟩
          rcases mem_image.mp hcW with ⟨v, hvW, hvy⟩
          exact ⟨(P, ⟨v, hvW⟩), mem_filter.mpr ⟨mem_univ _, hvy.symm⟩, rfl⟩)]
    have hunion_le : #(colsU ∪ colsW) ≤ k := (Finset.card_le_univ _).trans_eq (Fintype.card_fin k)
    have hM_le : #M ≤ (partCliqueBipartite G U π).maxMatchingSize :=
      hM_valid.card_le_maxMatchingSize
    have h_ie := Finset.card_union_add_card_inter colsU colsW
    calc (indepPartitions G U).inf' (indepPartitions_nonempty G U)
          (fun π' ↦ #π' + #(Uᶜ) - (partCliqueBipartite G U π').maxMatchingSize)
        ≤ #π + #(Uᶜ) - (partCliqueBipartite G U π).maxMatchingSize := Finset.inf'_le _ hπ_mem
      _ ≤ #π + #(Uᶜ) - #M := by omega
      _ ≤ k := by omega

/-! ### Computable bipartite matching and chromatic number algorithm -/

/-- Bipartite graph on `Fin p ⊕ Fin w` defined by a Boolean adjacency matrix `adj`. -/
def bipGraph {p w : ℕ} (adj : Fin p → Fin w → Bool) : SimpleGraph (Fin p ⊕ Fin w) where
  Adj
    | .inl i, .inr j => adj i j = true
    | .inr j, .inl i => adj i j = true
    | .inl _, .inl _ => False
    | .inr _, .inr _ => False
  symm := ⟨fun x y h ↦ by rcases x with i | j <;> rcases y with i' | j' <;> exact h⟩
  loopless := ⟨fun x h ↦ by rcases x with i | j <;> exact h⟩

/-- Partial matching from `Fin p` into `Fin w`. -/
def ValidMatch {p w : ℕ} (adj : Fin p → Fin w → Bool) (f : Fin p → Option (Fin w)) : Prop :=
  (∀ i j, f i = some j → adj i j = true) ∧
    (∀ i₁ i₂ j, f i₁ = some j → f i₂ = some j → i₁ = i₂)

/-- Number of matched left vertices in a partial matching `f : Fin p → Option (Fin w)`. -/
def matchSize {p w : ℕ} (f : Fin p → Option (Fin w)) : ℕ :=
  #(univ.filter fun i : Fin p ↦ (f i).isSome)

/-- Minimum element of a finite set as an `Option`, or `none` if empty. -/
def finsetMinOption {α : Type*} [LinearOrder α] (s : Finset α) : Option α :=
  match s.min with | ⊤ => none | (a : α) => some a

private lemma finsetMinOption_eq_some_iff {α : Type*} [LinearOrder α] {s : Finset α} {a : α} :
    finsetMinOption s = some a ↔ s.min = ↑a := by
  dsimp [finsetMinOption]; cases s.min <;> simp

private lemma finsetMinOption_eq_none_iff {α : Type*} [LinearOrder α] {s : Finset α} :
    finsetMinOption s = none ↔ s = ∅ := by
  rw [← Finset.min_eq_top]; dsimp [finsetMinOption]; cases s.min <;> simp

private lemma mem_of_finsetMinOption_eq_some {α : Type*} [LinearOrder α] {s : Finset α} {a : α}
    (h : finsetMinOption s = some a) : a ∈ s :=
  Finset.mem_of_min (finsetMinOption_eq_some_iff.mp h)

private lemma isSome_finsetMinOption_of_mem {α : Type*} [LinearOrder α] {s : Finset α} {a : α}
    (ha : a ∈ s) : (finsetMinOption s).isSome := by
  cases h : finsetMinOption s with
  | none => rw [finsetMinOption_eq_none_iff.mp h] at ha; exact (notMem_empty a ha).elim
  | some _ => rfl

/-- Left vertex matched to right vertex `j` under `f`, if any. -/
def matchPartnerL {p w : ℕ} (f : Fin p → Option (Fin w)) (j : Fin w) : Option (Fin p) :=
  finsetMinOption (univ.filter fun i : Fin p ↦ f i = some j)

private lemma matchPartnerL_eq_some_iff {p w : ℕ} {adj : Fin p → Fin w → Bool}
    {f : Fin p → Option (Fin w)} (hf : ValidMatch adj f) (i : Fin p) (j : Fin w) :
    matchPartnerL f j = some i ↔ f i = some j := by
  refine ⟨fun h ↦ (mem_filter.mp (mem_of_finsetMinOption_eq_some h)).2, fun h ↦ ?_⟩
  have hsub : univ.filter (fun i' : Fin p ↦ f i' = some j) = {i} := by
    ext i'; simp only [mem_filter, mem_univ, true_and, mem_singleton]
    exact ⟨fun h' ↦ hf.2 i' i j h' h, fun h' ↦ h' ▸ h⟩
  rw [matchPartnerL, hsub, finsetMinOption_eq_some_iff, Finset.min_singleton]

private lemma matchPartnerL_eq_none_iff {p w : ℕ} (f : Fin p → Option (Fin w)) (j : Fin w) :
    matchPartnerL f j = none ↔ ∀ i : Fin p, f i ≠ some j := by
  rw [matchPartnerL, finsetMinOption_eq_none_iff, Finset.eq_empty_iff_forall_notMem]; simp

lemma ValidMatch.toMatchingEdges {p w : ℕ} {adj : Fin p → Fin w → Bool}
    {f : Fin p → Option (Fin w)} (hf : ValidMatch adj f) :
    ∃ E : Finset (Sym2 (Fin p ⊕ Fin w)),
      (bipGraph adj).IsMatchingSet (E : Set (Sym2 (Fin p ⊕ Fin w))) ∧ #E = matchSize f := by
  let L := univ.filter fun i : Fin p ↦ (f i).isSome
  let g : L → Sym2 (Fin p ⊕ Fin w) := fun i ↦
    s(Sum.inl i.1, Sum.inr ((f i.1).get (mem_filter.mp i.2).2))
  have hg_inj : Function.Injective g := fun i₁ i₂ h ↦ by
    rcases Sym2.eq_iff.mp h with ⟨hL, _⟩ | ⟨hL, _⟩
    · exact Subtype.ext (Sum.inl.inj hL)
    · cases hL
  refine ⟨univ.image g,
    isMatchingSet_finset_iff.mpr ⟨fun e he ↦ ?_, fun e₁ he₁ e₂ he₂ hne z hz₁ hz₂ ↦ ?_⟩, ?_⟩
  · rcases mem_image.mp he with ⟨i, _, rfl⟩
    exact hf.1 i.1 _ (Option.some_get (mem_filter.mp i.2).2).symm
  · rcases mem_image.mp he₁ with ⟨i₁, _, rfl⟩; rcases mem_image.mp he₂ with ⟨i₂, _, rfl⟩
    have hs1 := Option.some_get (mem_filter.mp i₁.2).2
    have hs2 := Option.some_get (mem_filter.mp i₂.2).2
    rcases Sym2.mem_iff.mp hz₁ with rfl | rfl <;> rcases Sym2.mem_iff.mp hz₂ with h2 | h2
    · exact hne (congrArg g (Subtype.ext (Sum.inl.inj h2)))
    · cases h2
    · cases h2
    · exact hne (congrArg g (Subtype.ext (hf.2 i₁.1 i₂.1 _ hs1.symm ((Sum.inr.inj h2) ▸ hs2.symm))))
  · rw [Finset.card_image_of_injective _ hg_inj, Finset.card_univ, Fintype.card_coe]; rfl

/-- Appends edge `(i, j)` to an augmenting chain `P` while avoiding repeated left vertices. -/
def appendAugEdge {p w : ℕ} (P : List (Fin p × Fin w)) (i : Fin p) (j : Fin w) :
    List (Fin p × Fin w) :=
  match P with
  | [] => [(i, j)]
  | (i', j') :: rest => if i' = i then [(i, j)] else (i', j') :: appendAugEdge rest i j

/-- Predicate for a simple alternating chain ending at right vertex `j`. -/
private def IsAugChain {p w : ℕ} (adj : Fin p → Fin w → Bool) (f : Fin p → Option (Fin w))
    (j : Fin w) (P : List (Fin p × Fin w)) : Prop :=
  ∃ hP : P ≠ [], (∀ e ∈ P, adj e.1 e.2 = true) ∧
    (P.getLast hP).2 = j ∧ P.IsChain (fun e₁ e₂ ↦ f e₂.1 = some e₁.2) ∧
    (P.map Prod.fst).Nodup

/-- Predicate for an augmenting path from an unmatched left vertex to right vertex `j`. -/
private def IsAugPath {p w : ℕ} (adj : Fin p → Fin w → Bool) (f : Fin p → Option (Fin w))
    (j : Fin w) (P : List (Fin p × Fin w)) : Prop :=
  ∃ hP : P ≠ [], f (P.head hP).1 = none ∧ IsAugChain adj f j P

private lemma appendAugEdge_ne_nil {p w : ℕ} (P : List (Fin p × Fin w)) (i : Fin p) (j : Fin w) :
    appendAugEdge P i j ≠ [] := by
  cases P with
  | nil => simp [appendAugEdge]
  | cons hd tl => rcases hd with ⟨i', j'⟩; dsimp only [appendAugEdge]; split_ifs <;> simp

private lemma appendAugEdge_head_fst {p w : ℕ} {P : List (Fin p × Fin w)} (hP : P ≠ [])
    (i : Fin p) (j : Fin w) :
    ((appendAugEdge P i j).head (appendAugEdge_ne_nil P i j)).1 = (P.head hP).1 := by
  cases P with
  | nil => exact (hP rfl).elim
  | cons hd tl =>
    rcases hd with ⟨i', j'⟩; dsimp only [appendAugEdge]
    split_ifs with heq
    · subst heq; rfl
    · rfl

private lemma isAugChain_append {p w : ℕ} {adj : Fin p → Fin w → Bool} {f : Fin p → Option (Fin w)}
    {j_prev j : Fin w} {i : Fin p} {P : List (Fin p × Fin w)}
    (hP : IsAugChain adj f j_prev P) (hlink : f i = some j_prev) (hadj : adj i j = true) :
    IsAugChain adj f j (appendAugEdge P i j) := by
  rcases hP with ⟨hne, hadjP, hlast, hchain, hnodup⟩
  induction P with
  | nil => exact (hne rfl).elim
  | cons hd tl ih =>
    rcases hd with ⟨i', j'⟩; dsimp only [appendAugEdge]
    split_ifs with heq
    · subst heq
      exact ⟨List.cons_ne_nil _ _,
        fun e he ↦ by rcases List.mem_singleton.mp he with rfl; exact hadj,
        rfl, List.isChain_singleton _, List.nodup_singleton _⟩
    · cases tl with
      | nil =>
        dsimp only [List.getLast_singleton] at hlast; subst hlast
        refine ⟨List.cons_ne_nil _ _, fun e he ↦ ?_, rfl,
          List.isChain_cons_cons.mpr ⟨hlink, List.isChain_singleton _⟩, ?_⟩
        · rcases List.mem_cons.mp he with rfl | he'
          · exact hadjP _ List.mem_cons_self
          · rcases List.mem_singleton.mp he' with rfl; exact hadj
        · simpa [appendAugEdge] using heq
      | cons hd₂ tl₂ =>
        have htl_ne : hd₂ :: tl₂ ≠ [] := List.cons_ne_nil _ _
        rw [List.isChain_cons_cons] at hchain; rw [List.map_cons, List.nodup_cons] at hnodup
        obtain ⟨hne_tl, hadj_tl, hlast_tl, hchain_tl, hnodup_tl⟩ :=
          ih htl_ne (fun e he ↦ hadjP e (List.mem_cons_of_mem _ he))
            (by simpa using hlast) hchain.2 hnodup.2
        have hsub : ∀ Q : List (Fin p × Fin w),
            (appendAugEdge Q i j).map Prod.fst ⊆ i :: Q.map Prod.fst := by
          intro Q; induction Q with
          | nil =>
            intro x hx
            simp only [appendAugEdge, List.map_cons, List.map_nil, List.mem_cons,
              List.not_mem_nil, or_false] at hx
            subst hx; exact List.mem_cons_self
          | cons q qs ihQ =>
            rcases q with ⟨a, b⟩; dsimp only [appendAugEdge]; split_ifs
            · intro x hx
              simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil,
                or_false] at hx
              subst hx; exact List.mem_cons_self
            · intro x hx; simp only [List.map_cons, List.mem_cons] at hx ⊢
              rcases hx with rfl | hx'
              · exact Or.inr (Or.inl rfl)
              · rcases List.mem_cons.mp (ihQ hx') with rfl | hqs
                · exact Or.inl rfl
                · exact Or.inr (Or.inr hqs)
        have hnotmem : i' ∉ (appendAugEdge (hd₂ :: tl₂) i j).map Prod.fst := by
          intro hm
          rcases List.mem_cons.mp (hsub (hd₂ :: tl₂) hm) with rfl | hm'
          · exact heq rfl
          · exact hnodup.1 hm'
        have hhead_eq := appendAugEdge_head_fst htl_ne i j
        refine ⟨List.cons_ne_nil _ _, fun e he ↦ ?_,
          by simpa [List.getLast_cons hne_tl] using hlast_tl,
          ?_, List.nodup_cons.mpr ⟨hnotmem, hnodup_tl⟩⟩
        · rcases List.mem_cons.mp he with rfl | he'
          · exact hadjP _ List.mem_cons_self
          · exact hadj_tl e he'
        · cases hq : appendAugEdge (hd₂ :: tl₂) i j with
          | nil => exact (hne_tl hq).elim
          | cons q qs =>
            rw [List.isChain_cons_cons]; refine ⟨?_, hq ▸ hchain_tl⟩
            have hq1 : q.1 = hd₂.1 := by simpa [hq] using hhead_eq
            rw [hq1]; exact hchain.1

private lemma isAugPath_append {p w : ℕ} {adj : Fin p → Fin w → Bool} {f : Fin p → Option (Fin w)}
    {j_prev j : Fin w} {i : Fin p} {P : List (Fin p × Fin w)}
    (hP : IsAugPath adj f j_prev P) (hlink : f i = some j_prev) (hadj : adj i j = true) :
    IsAugPath adj f j (appendAugEdge P i j) := by
  rcases hP with ⟨hne, hhead, hchain⟩
  refine ⟨appendAugEdge_ne_nil P i j, ?_, isAugChain_append hchain hlink hadj⟩
  rwa [appendAugEdge_head_fst hne i j]

/-- Augments a partial matching `f` along an augmenting path `P`. -/
def augmentMatch {p w : ℕ} (f : Fin p → Option (Fin w)) :
    List (Fin p × Fin w) → Fin p → Option (Fin w)
  | [] => f
  | [(i, j)] => fun x ↦ if x = i then some j else f x
  | (i₁, j₁) :: (i₂, j₂) :: rest =>
      augmentMatch (fun x ↦ if x = i₁ then some j₁ else if x = i₂ then none else f x)
        ((i₂, j₂) :: rest)

private lemma isChain_congr_tail {p w : ℕ} {f f₁ : Fin p → Option (Fin w)} :
    ∀ {l : List (Fin p × Fin w)},
      List.IsChain (fun e₁ e₂ ↦ f e₂.1 = some e₁.2) l →
      (∀ e ∈ l.tail, f₁ e.1 = f e.1) →
      List.IsChain (fun e₁ e₂ ↦ f₁ e₂.1 = some e₁.2) l
  | [], _, _ => List.IsChain.nil
  | [_], _, _ => List.isChain_singleton _
  | a :: b :: bs, hc, hagree => by
    rw [List.isChain_cons_cons] at hc ⊢
    exact ⟨(hagree b List.mem_cons_self).trans hc.1,
      isChain_congr_tail hc.2 fun e he ↦ hagree e (List.mem_cons_of_mem _ he)⟩

private lemma valid_augmentMatch {p w : ℕ} {adj : Fin p → Fin w → Bool}
    {f : Fin p → Option (Fin w)} {j : Fin w} {P : List (Fin p × Fin w)} (hf : ValidMatch adj f)
    (hP : IsAugPath adj f j P) (hfreeR : ∀ i, f i ≠ some j) :
    ValidMatch adj (augmentMatch f P) ∧ matchSize (augmentMatch f P) = matchSize f + 1 := by
  induction P generalizing f with
  | nil => rcases hP with ⟨hne, _⟩; exact (hne rfl).elim
  | cons hd tl ih =>
    rcases hd with ⟨i₁, j₁⟩
    rcases hP with ⟨hne, hhead, _, hadjP, hlast, hchain, hnodup⟩
    dsimp only [List.head_cons] at hhead
    cases tl with
    | nil =>
      dsimp only [List.getLast_singleton] at hlast; subst hlast
      dsimp only [augmentMatch]
      refine ⟨⟨fun x y hxy ↦ ?_, fun x₁ x₂ y h1 h2 ↦ ?_⟩, ?_⟩
      · dsimp only at hxy
        split_ifs at hxy with hx
        · subst hx; cases Option.some.inj hxy; exact hadjP (x, j₁) List.mem_cons_self
        · exact hf.1 x y hxy
      · dsimp only at h1 h2
        split_ifs at h1 h2 with hx1 hx2 hx2
        · exact hx1.trans hx2.symm
        · cases Option.some.inj h1; exact (hfreeR x₂ h2).elim
        · cases Option.some.inj h2; exact (hfreeR x₁ h1).elim
        · exact hf.2 x₁ x₂ y h1 h2
      · dsimp only [matchSize]
        have hset : (univ.filter fun x : Fin p ↦ (if x = i₁ then some j₁ else f x).isSome) =
            insert i₁ (univ.filter fun x : Fin p ↦ (f x).isSome) := by
          ext x; simp only [mem_filter, mem_univ, true_and, mem_insert]
          by_cases hx : x = i₁ <;> simp [hx]
        rw [hset, Finset.card_insert_of_notMem (by simp [hhead])]
    | cons hd₂ tl₂ =>
      rcases hd₂ with ⟨i₂, j₂⟩
      rw [List.isChain_cons_cons] at hchain; rw [List.map_cons, List.nodup_cons] at hnodup
      have hne12 : i₁ ≠ i₂ := fun h ↦ hnodup.1 (h ▸ List.mem_cons_self)
      let f₁ : Fin p → Option (Fin w) :=
        fun x ↦ if x = i₁ then some j₁ else if x = i₂ then none else f x
      have hf₁ : ValidMatch adj f₁ := by
        refine ⟨?_, ?_⟩
        · intro x y hxy
          dsimp only [f₁] at hxy
          split_ifs at hxy with hx1 hx2
          · subst hx1; cases Option.some.inj hxy; exact hadjP (x, j₁) List.mem_cons_self
          · exact hf.1 x y hxy
        · intro x₁ x₂ y h1 h2
          dsimp only [f₁] at h1 h2
          split_ifs at h1 h2 with hx1 hx1' hx2' hx2 hx1' hx2'
          · exact hx1.trans hx1'.symm
          · cases Option.some.inj h1; exact (hx2' (hf.2 x₂ i₂ j₁ h2 hchain.1)).elim
          · cases Option.some.inj h2; exact (hx2 (hf.2 x₁ i₂ j₁ h1 hchain.1)).elim
          · exact hf.2 x₁ x₂ y h1 h2
      have hP_tl : IsAugPath adj f₁ j ((i₂, j₂) :: tl₂) := by
        refine ⟨List.cons_ne_nil _ _, by simp [f₁, hne12.symm], List.cons_ne_nil _ _,
          fun e he ↦ hadjP e (List.mem_cons_of_mem _ he), by simpa using hlast, ?_, hnodup.2⟩
        refine isChain_congr_tail hchain.2 fun e he ↦ ?_
        dsimp only [List.tail_cons] at he
        have hnd2 := List.nodup_cons.mp (by simpa using hnodup.2 : (i₂ :: tl₂.map Prod.fst).Nodup)
        have hmem_fst : e.1 ∈ tl₂.map Prod.fst := List.mem_map_of_mem he
        have hne1 : e.1 ≠ i₁ := fun h ↦ hnodup.1 (List.mem_cons_of_mem _ (by rwa [h] at hmem_fst))
        have hne2 : e.1 ≠ i₂ := fun h ↦ hnd2.1 (by rwa [h] at hmem_fst)
        simp [f₁, hne1, hne2]
      have hf₁_size : matchSize f₁ = matchSize f := by
        dsimp only [matchSize, f₁]
        let S := univ.filter fun x : Fin p ↦ (f x).isSome
        have hi2_mem : i₂ ∈ S := mem_filter.mpr ⟨mem_univ _, by simp [hchain.1]⟩
        have hset : (univ.filter fun x : Fin p ↦
            (if x = i₁ then some j₁ else if x = i₂ then none else f x).isSome) =
            insert i₁ (S.erase i₂) := by
          ext x; simp only [S, mem_filter, mem_univ, true_and, mem_insert, mem_erase]
          by_cases hx1 : x = i₁
          · subst hx1; simp
          · by_cases hx2 : x = i₂
            · subst hx2; simp [hx1]
            · simp [hx1, hx2]
        rw [hset, Finset.card_insert_of_notMem (by simp [S, hhead]),
          Finset.card_erase_of_mem hi2_mem, Nat.sub_add_cancel (Finset.card_pos.mpr ⟨i₂, hi2_mem⟩)]
      obtain ⟨hv, hs⟩ := ih hf₁ hP_tl fun i hi ↦ by
        dsimp only [f₁] at hi
        split_ifs at hi with hx1 hx2
        · cases Option.some.inj hi; exact hfreeR i₂ hchain.1
        · exact hfreeR i hi
      exact ⟨hv, hs.trans (by rw [hf₁_size])⟩

/-- Advances the alternating-path BFS state `(visL, visR, pathR)` by one alternating layer. -/
def bfsRound {p w : ℕ} (adj : Fin p → Fin w → Bool) (f : Fin p → Option (Fin w))
    (st : Finset (Fin p) × Finset (Fin w) × (Fin w → List (Fin p × Fin w))) :
    Finset (Fin p) × Finset (Fin w) × (Fin w → List (Fin p × Fin w)) :=
  let (visL, visR, pathR) := st
  let cand : Fin w → Option (Fin p) := fun j ↦
    finsetMinOption (univ.filter fun i : Fin p ↦ i ∈ visL ∧ adj i j = true ∧ f i ≠ some j)
  let visR' := visR ∪ univ.filter fun j : Fin w ↦ (cand j).isSome
  let pathR' : Fin w → List (Fin p × Fin w) := fun j ↦
    if j ∈ visR then pathR j
    else match cand j with
      | none => []
      | some i => match f i with
        | none => [(i, j)]
        | some j_prev => appendAugEdge (pathR j_prev) i j
  let visL' := visL ∪ univ.filter fun i : Fin p ↦ ∃ j ∈ visR', f i = some j
  (visL', visR', pathR')

/-- Iterates `bfsRound` a fixed number of steps. -/
def bfsIter {p w : ℕ} (adj : Fin p → Fin w → Bool) (f : Fin p → Option (Fin w)) :
    ℕ → Finset (Fin p) × Finset (Fin w) × (Fin w → List (Fin p × Fin w)) →
    Finset (Fin p) × Finset (Fin w) × (Fin w → List (Fin p × Fin w))
  | 0, st => st
  | k + 1, st => bfsIter adj f k (bfsRound adj f st)

/-- Loop invariant for `bfsRound`. -/
private def bfsStateInv {p w : ℕ} (adj : Fin p → Fin w → Bool) (f : Fin p → Option (Fin w))
    (st : Finset (Fin p) × Finset (Fin w) × (Fin w → List (Fin p × Fin w))) : Prop :=
  (∀ i : Fin p, f i = none → i ∈ st.1) ∧
  (∀ i ∈ st.1, ∀ j : Fin w, f i = some j → j ∈ st.2.1) ∧
  (∀ j ∈ st.2.1, IsAugPath adj f j (st.2.2 j))

private lemma bfsRound_inv {p w : ℕ} {adj : Fin p → Fin w → Bool} {f : Fin p → Option (Fin w)}
    {st : Finset (Fin p) × Finset (Fin w) × (Fin w → List (Fin p × Fin w))}
    (hinv : bfsStateInv adj f st) : bfsStateInv adj f (bfsRound adj f st) := by
  rcases st with ⟨visL, visR, pathR⟩
  rcases hinv with ⟨hfree, hmatchR, hpath⟩
  dsimp only [bfsRound, bfsStateInv]
  refine ⟨fun i hi ↦ mem_union_left _ (hfree i hi), fun i hi j hfi ↦ ?_, fun j hj ↦ ?_⟩
  · rcases mem_union.mp hi with hiL | hiNew
    · exact mem_union_left _ (hmatchR i hiL j hfi)
    · rcases (mem_filter.mp hiNew).2 with ⟨j', hj', hfi'⟩
      rw [hfi] at hfi'; cases Option.some.inj hfi'; exact hj'
  · by_cases hjR : j ∈ visR
    · simp only [hjR, ↓reduceIte]; exact hpath j hjR
    · simp only [hjR, ↓reduceIte]
      have hcand : (finsetMinOption
          (univ.filter fun i : Fin p ↦ i ∈ visL ∧ adj i j = true ∧ f i ≠ some j)).isSome := by
        rcases mem_union.mp hj with h1 | h2
        · exact (hjR h1).elim
        · exact (mem_filter.mp h2).2
      cases hopt : finsetMinOption
          (univ.filter fun i : Fin p ↦ i ∈ visL ∧ adj i j = true ∧ f i ≠ some j) with
      | none => rw [hopt] at hcand; simp at hcand
      | some i =>
        obtain ⟨hiL, hadj, _⟩ := (mem_filter.mp (mem_of_finsetMinOption_eq_some hopt)).2
        cases hfi : f i with
        | none =>
          simp only [hfi]
          exact ⟨List.cons_ne_nil _ _, hfi, List.cons_ne_nil _ _,
            fun e he ↦ by rcases List.mem_singleton.mp he with rfl; exact hadj,
            rfl, List.isChain_singleton _, List.nodup_singleton _⟩
        | some j_prev =>
          simp only [hfi]
          exact isAugPath_append (hpath j_prev (hmatchR i hiL j_prev hfi)) hfi hadj

private lemma bfsIter_inv {p w : ℕ} (adj : Fin p → Fin w → Bool) (f : Fin p → Option (Fin w))
    (k : ℕ) {st : Finset (Fin p) × Finset (Fin w) × (Fin w → List (Fin p × Fin w))}
    (hinv : bfsStateInv adj f st) : bfsStateInv adj f (bfsIter adj f k st) := by
  induction k generalizing st with
  | zero => exact hinv
  | succ k ih => exact ih (bfsRound_inv hinv)

private lemma bfsRound_subset_L {p w : ℕ} (adj : Fin p → Fin w → Bool) (f : Fin p → Option (Fin w))
    (st : Finset (Fin p) × Finset (Fin w) × (Fin w → List (Fin p × Fin w))) :
    st.1 ⊆ (bfsRound adj f st).1 := Finset.subset_union_left

private lemma bfsRound_stable_of_card_L_eq {p w : ℕ} (adj : Fin p → Fin w → Bool)
    (f : Fin p → Option (Fin w))
    (st : Finset (Fin p) × Finset (Fin w) × (Fin w → List (Fin p × Fin w)))
    (hcard : #(bfsRound adj f st).1 = #st.1) :
    (bfsRound (adj := adj) (f := f) (bfsRound adj f st)).1 = st.1 ∧
      (bfsRound (adj := adj) (f := f) (bfsRound adj f st)).2.1 = (bfsRound adj f st).2.1 := by
  have hL1 : (bfsRound adj f st).1 = st.1 :=
    (Finset.eq_of_subset_of_card_le (bfsRound_subset_L adj f st) hcard.le).symm
  rcases st with ⟨visL, visR, pathR⟩
  dsimp only [bfsRound] at hL1 ⊢
  let visR' := visR ∪ univ.filter fun j : Fin w ↦
    (finsetMinOption (univ.filter fun i : Fin p ↦ i ∈ visL ∧ adj i j = true ∧ f i ≠ some j)).isSome
  let visL' := visL ∪ univ.filter fun i : Fin p ↦ ∃ j ∈ visR', f i = some j
  have hL1_eq : visL' = visL := hL1
  have hR2 : visR' ∪ univ.filter (fun j : Fin w ↦
      (finsetMinOption
        (univ.filter fun i : Fin p ↦ i ∈ visL' ∧ adj i j = true ∧ f i ≠ some j)).isSome) =
      visR' := by
    rw [hL1_eq]
    exact Finset.union_eq_left.mpr fun j hj ↦ mem_union_right _ hj
  refine ⟨?_, hR2⟩
  rw [hR2]
  change visL' ∪ univ.filter (fun i : Fin p ↦ ∃ j ∈ visR', f i = some j) = visL
  rw [hL1_eq]; exact hL1_eq

private lemma bfsRound_fst_snd_congr {p w : ℕ} (adj : Fin p → Fin w → Bool)
    (f : Fin p → Option (Fin w))
    {s₁ s₂ : Finset (Fin p) × Finset (Fin w) × (Fin w → List (Fin p × Fin w))}
    (h1 : s₁.1 = s₂.1) (h2 : s₁.2.1 = s₂.2.1) :
    (bfsRound adj f s₁).1 = (bfsRound adj f s₂).1 ∧
      (bfsRound adj f s₁).2.1 = (bfsRound adj f s₂).2.1 := by
  rcases s₁ with ⟨l₁, r₁, p₁⟩; rcases s₂ with ⟨l₂, r₂, p₂⟩
  dsimp only at h1 h2; subst h1 h2; exact ⟨rfl, rfl⟩

private lemma bfsIter_fixpoint {p w : ℕ} (adj : Fin p → Fin w → Bool) (f : Fin p → Option (Fin w))
    (st : Finset (Fin p) × Finset (Fin w) × (Fin w → List (Fin p × Fin w)))
    (hinv : bfsStateInv adj f st) :
    let st' := bfsIter adj f (p + 1) st
    (∀ i ∈ st'.1, ∀ j : Fin w, adj i j = true → j ∈ st'.2.1) ∧
    (∀ i : Fin p, ∀ j ∈ st'.2.1, f i = some j → i ∈ st'.1) := by
  have hstep_iter : ∀ k s, bfsIter adj f (k + 1) s = bfsRound adj f (bfsIter adj f k s) := by
    intro k; induction k with
    | zero => intro s; rfl
    | succ k ih => intro s; exact ih (bfsRound adj f s)
  have hex_step : ∃ r ≤ p, #(bfsRound adj f (bfsIter adj f r st)).1 = #(bfsIter adj f r st).1 := by
    by_contra hnot; push Not at hnot
    have hgrow : ∀ r ≤ p + 1, r ≤ #(bfsIter adj f r st).1 := by
      intro r hr; induction r with
      | zero => exact Nat.zero_le _
      | succ r ih =>
        have hlt := hnot r (by omega)
        have hle := Finset.card_le_card (bfsRound_subset_L adj f (bfsIter adj f r st))
        rw [hstep_iter]; have := ih (by omega); omega
    have hbig := hgrow (p + 1) le_rfl
    have hle_univ : #(bfsIter adj f (p + 1) st).1 ≤ p :=
      (Finset.card_le_univ _).trans_eq (Fintype.card_fin p)
    omega
  obtain ⟨r, hr_le, hcard_r⟩ := hex_step
  have hL_r1 : (bfsIter adj f (r + 1) st).1 = (bfsIter adj f r st).1 := by
    rw [hstep_iter]
    exact (Finset.eq_of_subset_of_card_le
      (bfsRound_subset_L adj f (bfsIter adj f r st)) hcard_r.le).symm
  have hstab : ∀ d, (bfsIter adj f (r + 1 + d) st).1 = (bfsIter adj f (r + 1) st).1 ∧
      (bfsIter adj f (r + 1 + d) st).2.1 = (bfsIter adj f (r + 1) st).2.1 := by
    intro d; induction d with
    | zero => rw [Nat.add_zero]; exact ⟨rfl, rfl⟩
    | succ d ih =>
      rw [← Nat.add_assoc, hstep_iter]
      rcases ih with ⟨hL, hR⟩
      rcases bfsRound_stable_of_card_L_eq adj f (bfsIter adj f r st) hcard_r with ⟨hL2, hR2⟩
      have hL_eq : (bfsIter adj f (r + 1 + d) st).1 = (bfsRound adj f (bfsIter adj f r st)).1 := by
        rw [← hstep_iter]; exact hL
      have hR_eq :
          (bfsIter adj f (r + 1 + d) st).2.1 = (bfsRound adj f (bfsIter adj f r st)).2.1 := by
        rw [← hstep_iter]; exact hR
      rcases bfsRound_fst_snd_congr adj f hL_eq hR_eq with ⟨hc1, hc2⟩
      refine ⟨hc1.trans (hL2.trans hL_r1.symm), ?_⟩
      rw [hstep_iter]; exact hc2.trans hR2
  obtain ⟨hL_p1, hR_p1⟩ := hstab (p - r)
  obtain ⟨hL_p2, _⟩ := hstab (p - r + 1)
  have hidx1 : r + 1 + (p - r) = p + 1 := by omega
  have hidx2 : r + 1 + (p - r + 1) = p + 2 := by omega
  rw [hidx1] at hL_p1 hR_p1; rw [hidx2] at hL_p2
  dsimp only
  refine ⟨fun i hi j hadj ↦ ?_, fun i j hj hfi ↦ ?_⟩
  · rw [hL_p1, hL_r1] at hi
    rw [hR_p1, hstep_iter]
    simp only [bfsRound, mem_union, mem_filter, mem_univ, true_and]
    by_cases hfi : f i = some j
    · exact Or.inl ((bfsIter_inv adj f r hinv).2.1 i hi j hfi)
    · exact Or.inr (isSome_finsetMinOption_of_mem (mem_filter.mpr ⟨mem_univ _, hi, hadj, hfi⟩))
  · have hj' : j ∈ (bfsIter adj f (p + 1) st).2.1 := hj
    have hi_p2 : i ∈ (bfsIter adj f (p + 2) st).1 := by
      rw [hstep_iter]
      simp only [bfsRound, mem_union, mem_filter, mem_univ, true_and]
      exact Or.inr ⟨j, Or.inl hj', hfi⟩
    rwa [hL_p2, ← hL_p1] at hi_p2

private lemma matchSize_eq_matchingNumber_of_no_aug {p w : ℕ} {adj : Fin p → Fin w → Bool}
    {f : Fin p → Option (Fin w)} (hf : ValidMatch adj f)
    (hno : ∀ j : Fin w, j ∈ (bfsIter adj f (p + 1)
      (univ.filter fun i : Fin p ↦ (f i).isNone, ∅, fun _ ↦ [])).2.1 →
      (matchPartnerL f j).isSome) :
    matchSize f = (bipGraph adj).maxMatchingSize := by
  let st₀ := (univ.filter fun i : Fin p ↦ (f i).isNone, (∅ : Finset (Fin w)),
    fun _ : Fin w ↦ ([] : List (Fin p × Fin w)))
  let st' := bfsIter adj f (p + 1) st₀
  have hinv₀ : bfsStateInv adj f st₀ := by
    refine ⟨fun i hi ↦ mem_filter.mpr ⟨mem_univ _, by simp [hi]⟩, fun i hi j hfj ↦ ?_, fun _ h ↦ ?_⟩
    · simp only [st₀, mem_filter, mem_univ, true_and, Option.isNone_iff_eq_none] at hi
      rw [hi] at hfj; cases hfj
    · simp [st₀] at h
  obtain ⟨hfree, hmatchR, _⟩ := bfsIter_inv adj f (p + 1) hinv₀
  obtain ⟨hfix1, hfix2⟩ := bfsIter_fixpoint adj f st₀ hinv₀
  let K : Finset (Fin p ⊕ Fin w) :=
    (univ \ st'.1).image Sum.inl ∪ st'.2.1.image Sum.inr
  have hcov : (bipGraph adj).IsVertexCover (K : Set (Fin p ⊕ Fin w)) := by
    intro a b hadj
    rcases a with i | j <;> rcases b with i' | j'
    · exact (hadj : False).elim
    · by_cases hi : i ∈ st'.1
      · exact Or.inr (mem_coe.mpr (mem_union_right _ (mem_image.mpr ⟨j', hfix1 i hi j' hadj, rfl⟩)))
      · exact Or.inl (mem_coe.mpr (mem_union_left _
          (mem_image.mpr ⟨i, mem_sdiff.mpr ⟨mem_univ _, hi⟩, rfl⟩)))
    · by_cases hi' : i' ∈ st'.1
      · exact Or.inl (mem_coe.mpr (mem_union_right _ (mem_image.mpr ⟨j, hfix1 i' hi' j hadj, rfl⟩)))
      · exact Or.inr (mem_coe.mpr (mem_union_left _
          (mem_image.mpr ⟨i', mem_sdiff.mpr ⟨mem_univ _, hi'⟩, rfl⟩)))
    · exact (hadj : False).elim
  have hR_bij : #st'.2.1 = #(st'.1.filter fun i : Fin p ↦ (f i).isSome) := by
    refine Finset.card_bij (fun j hj ↦ (matchPartnerL f j).get (hno j hj))
      (fun j hj ↦ by
        have hspec := (matchPartnerL_eq_some_iff hf _ j).mp (Option.some_get (hno j hj)).symm
        exact mem_filter.mpr ⟨hfix2 _ j hj hspec, by simp [hspec]⟩)
      (fun j₁ hj₁ j₂ hj₂ heq ↦ by
        have h1 := (matchPartnerL_eq_some_iff hf _ j₁).mp (Option.some_get (hno j₁ hj₁)).symm
        have h2 := (matchPartnerL_eq_some_iff hf _ j₂).mp (Option.some_get (hno j₂ hj₂)).symm
        rw [heq, h2] at h1; exact Option.some.inj h1.symm)
      (fun i hi ↦ by
        obtain ⟨hiL, hsome⟩ := mem_filter.mp hi
        let j := (f i).get hsome
        have hfi : f i = some j := (Option.some_get hsome).symm
        exact ⟨j, hmatchR i hiL j hfi, by simp [(matchPartnerL_eq_some_iff hf i j).mpr hfi]⟩)
  have hL_out : univ \ st'.1 = (univ \ st'.1).filter fun i : Fin p ↦ (f i).isSome := by
    ext i; simp only [mem_sdiff, mem_univ, true_and, mem_filter]
    refine ⟨fun hi ↦ ⟨hi, ?_⟩, fun h ↦ h.1⟩
    cases hfi : f i with
    | none => exact (hi (hfree i hfi)).elim
    | some _ => rfl
  have hcard_K : #K = matchSize f := by
    have hdisj : Disjoint ((univ \ st'.1).image (Sum.inl : Fin p → Fin p ⊕ Fin w))
        (st'.2.1.image Sum.inr) := by
      refine Finset.disjoint_left.mpr fun x hx1 hx2 ↦ ?_
      rcases mem_image.mp hx1 with ⟨_, _, rfl⟩; rcases mem_image.mp hx2 with ⟨_, _, h⟩; cases h
    dsimp only [K]
    rw [Finset.card_union_of_disjoint hdisj,
      Finset.card_image_of_injective _ Sum.inl_injective,
      Finset.card_image_of_injective _ Sum.inr_injective, hR_bij, hL_out]
    have hpart := Finset.card_filter_add_card_filter_not
      (s := univ.filter fun i : Fin p ↦ (f i).isSome) (p := fun i ↦ i ∈ st'.1)
    have h1 : ((univ.filter fun i : Fin p ↦ (f i).isSome).filter fun i ↦ i ∈ st'.1) =
        st'.1.filter fun i : Fin p ↦ (f i).isSome := by ext i; simp [and_comm]
    have h2 : ((univ.filter fun i : Fin p ↦ (f i).isSome).filter fun i ↦ i ∉ st'.1) =
        (univ \ st'.1).filter fun i : Fin p ↦ (f i).isSome := by ext i; simp [and_comm]
    rw [h1, h2] at hpart; dsimp only [matchSize]; omega
  obtain ⟨M₀, hM₀, hM₀card⟩ := (bipGraph adj).exists_isMatchingSet_card_eq_maxMatchingSize
  obtain ⟨E, hE, hEcard⟩ := hf.toMatchingEdges
  have hle1 : matchSize f ≤ (bipGraph adj).maxMatchingSize := hEcard ▸ hE.card_le_maxMatchingSize
  have hle2 : (bipGraph adj).maxMatchingSize ≤ matchSize f := by
    rw [← hM₀card, ← hcard_K]; exact isMatchingSet_card_le_card_of_isVertexCover hM₀ hcov
  omega

/-- Auxiliary loop for `bipartiteMaxMatchingSize`. -/
def bipartiteMaxMatchingGo {p w : ℕ} (adj : Fin p → Fin w → Bool) :
    ℕ → (Fin p → Option (Fin w)) → (Fin p → Option (Fin w))
  | 0, f => f
  | k + 1, f =>
      let st₀ := (univ.filter fun i : Fin p ↦ (f i).isNone, ∅, fun _ ↦ [])
      let (_, visR, pathR) := bfsIter adj f (p + 1) st₀
      match finsetMinOption (univ.filter fun j : Fin w ↦ j ∈ visR ∧ (matchPartnerL f j).isNone) with
      | none => f
      | some j => bipartiteMaxMatchingGo adj k (augmentMatch f (pathR j))

/-- Computes maximum matching size of bipartite graph `adj : Fin p → Fin w → Bool`. -/
def bipartiteMaxMatchingSize {p w : ℕ} (adj : Fin p → Fin w → Bool) : ℕ :=
  matchSize (bipartiteMaxMatchingGo adj p fun _ ↦ none)

private lemma bfsIter_empty_of_left_empty {p w : ℕ} (adj : Fin p → Fin w → Bool)
    (f : Fin p → Option (Fin w)) :
    ∀ k (pathR : Fin w → List (Fin p × Fin w)),
      (bfsIter adj f k (∅, ∅, pathR)).1 = ∅ ∧ (bfsIter adj f k (∅, ∅, pathR)).2.1 = ∅
  | 0, _ => ⟨rfl, rfl⟩
  | k + 1, pathR => by
    have hstep : bfsRound adj f (∅, ∅, pathR) = (∅, ∅, fun _ ↦ []) := by
      ext x <;> simp [bfsRound, finsetMinOption]
    dsimp only [bfsIter]; rw [hstep]; exact bfsIter_empty_of_left_empty adj f k _

private lemma bipartiteMaxMatchingGo_spec {p w : ℕ} (adj : Fin p → Fin w → Bool) (k : ℕ)
    {f : Fin p → Option (Fin w)} (hf : ValidMatch adj f) (hk : p ≤ matchSize f + k) :
    matchSize (bipartiteMaxMatchingGo adj k f) = (bipGraph adj).maxMatchingSize := by
  induction k generalizing f with
  | zero =>
    dsimp only [bipartiteMaxMatchingGo]
    have hfull : matchSize f = p :=
      le_antisymm ((Finset.card_le_univ _).trans_eq (Fintype.card_fin p)) (by omega)
    refine matchSize_eq_matchingNumber_of_no_aug hf fun j hj ↦ ?_
    have hnone_empty : (univ.filter fun i : Fin p ↦ (f i).isNone) = ∅ := by
      have hpart := Finset.card_filter_add_card_filter_not
        (s := (univ : Finset (Fin p))) (p := fun i ↦ (f i).isSome)
      have hnot : (univ.filter fun i : Fin p ↦ ¬(f i).isSome) =
          univ.filter fun i : Fin p ↦ (f i).isNone := by ext i; simp
      rw [hnot, Finset.card_univ, Fintype.card_fin] at hpart
      change matchSize f + #(univ.filter fun i : Fin p ↦ (f i).isNone) = p at hpart
      exact Finset.card_eq_zero.mp (by omega)
    rw [hnone_empty, (bfsIter_empty_of_left_empty adj f (p + 1) _).2] at hj
    exact (notMem_empty j hj).elim
  | succ k ih =>
    dsimp only [bipartiteMaxMatchingGo]
    let st₀ := (univ.filter fun i : Fin p ↦ (f i).isNone, (∅ : Finset (Fin w)),
      fun _ : Fin w ↦ ([] : List (Fin p × Fin w)))
    let st' := bfsIter adj f (p + 1) st₀
    have hinv₀ : bfsStateInv adj f st₀ := by
      refine ⟨fun i hi ↦ mem_filter.mpr ⟨mem_univ _, by simp [hi]⟩,
        fun i hi j hfj ↦ ?_, fun _ h ↦ ?_⟩
      · simp only [st₀, mem_filter, mem_univ, true_and, Option.isNone_iff_eq_none] at hi
        rw [hi] at hfj; cases hfj
      · simp [st₀] at h
    obtain ⟨_, _, hpath⟩ := bfsIter_inv adj f (p + 1) hinv₀
    cases hopt : finsetMinOption
        (univ.filter fun j : Fin w ↦ j ∈ st'.2.1 ∧ (matchPartnerL f j).isNone) with
    | none =>
      refine matchSize_eq_matchingNumber_of_no_aug hf fun j hj ↦ ?_
      have hemp := finsetMinOption_eq_none_iff.mp hopt
      have hnot_mem : j ∉ univ.filter fun j : Fin w ↦ j ∈ st'.2.1 ∧ (matchPartnerL f j).isNone := by
        rw [hemp]; exact notMem_empty j
      simp only [mem_filter, mem_univ, true_and, not_and] at hnot_mem
      have hnot_none := hnot_mem hj
      cases hm : matchPartnerL f j with
      | none => rw [hm] at hnot_none; simp at hnot_none
      | some _ => rfl
    | some j =>
      obtain ⟨_, hjR, hnone⟩ := mem_filter.mp (mem_of_finsetMinOption_eq_some hopt)
      have hfreeR : ∀ i : Fin p, f i ≠ some j := by
        rw [← matchPartnerL_eq_none_iff]
        cases hm : matchPartnerL f j with | none => rfl | some _ => rw [hm] at hnone; simp at hnone
      obtain ⟨hf', hsize'⟩ := valid_augmentMatch hf (hpath j hjR) hfreeR
      refine ih hf' ?_
      change p ≤ matchSize (augmentMatch f (st'.2.2 j)) + k; rw [hsize']; omega

theorem bipartiteMaxMatchingSize_eq_matchingNumber {p w : ℕ} (adj : Fin p → Fin w → Bool) :
    bipartiteMaxMatchingSize adj = (bipGraph adj).maxMatchingSize :=
  bipartiteMaxMatchingGo_spec adj p ⟨fun _ _ h ↦ by simp at h, fun _ _ _ h ↦ by simp at h⟩
    (by simp)

/-- Inserts `u` into each compatible independent part of `parts`. -/
def insertIntoParts {V : Type*} [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (u : V) : List (Finset V) → List (List (Finset V))
  | [] => []
  | P :: rest =>
      let tail := (insertIntoParts G u rest).map (P :: ·)
      if ∀ x ∈ P, ¬ G.Adj u x then (insert u P :: rest) :: tail else tail

/-- Enumerates independent-set partitions of `L` as lists of nonempty disjoint indep sets. -/
def enumIndepPartitionsList {V : Type*} [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] : List V → List (List (Finset V))
  | [] => [[]]
  | u :: us => (enumIndepPartitionsList G us).flatMap fun parts ↦
      ({u} :: parts) :: insertIntoParts G u parts

/-- Duplicate-free list of nonempty pairwise-disjoint independent sets partitioning `U`. -/
def IsIndepPartitionList {V : Type*} [DecidableEq V] (G : SimpleGraph V)
    (U : Finset V) (parts : List (Finset V)) : Prop :=
  parts.Nodup ∧ (∀ P ∈ parts, P.Nonempty ∧ P ⊆ U ∧ G.IsIndepSet (P : Set V)) ∧
    parts.Pairwise Disjoint ∧ parts.toFinset.biUnion id = U

lemma IsIndepPartitionList.to_isIndepPartition {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    {U : Finset V} {parts : List (Finset V)} (h : IsIndepPartitionList G U parts) :
    IsIndepPartition G U parts.toFinset := by
  refine ⟨fun P hP ↦ h.2.1 P (List.mem_toFinset.mp hP), ?_, h.2.2.2⟩
  suffices ∀ l : List (Finset V), l.Pairwise Disjoint →
      (l.toFinset : Set (Finset V)).PairwiseDisjoint id from this parts h.2.2.1
  intro l hpw; induction l with
  | nil => simp
  | cons P rest ih =>
    rw [List.pairwise_cons] at hpw
    intro P₁ h1 P₂ h2 hne
    simp only [List.toFinset_cons, mem_coe, mem_insert] at h1 h2
    rcases h1 with rfl | h1' <;> rcases h2 with rfl | h2'
    · exact (hne rfl).elim
    · exact hpw.1 P₂ (List.mem_toFinset.mp h2')
    · exact (hpw.1 P₁ (List.mem_toFinset.mp h1')).symm
    · exact ih hpw.2 h1' h2' hne

lemma insertIntoParts_sound {V : Type*} [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {u : V} {us : Finset V} (hu : u ∉ us)
    {parts : List (Finset V)} (hp : IsIndepPartitionList G us parts)
    {parts' : List (Finset V)} (hmem : parts' ∈ insertIntoParts G u parts) :
    IsIndepPartitionList G (insert u us) parts' := by
  induction parts generalizing us parts' with
  | nil => simp [insertIntoParts] at hmem
  | cons P rest ih =>
    rcases hp with ⟨hnd, hcell, hpw, hbi⟩
    rw [List.nodup_cons] at hnd; rw [List.pairwise_cons] at hpw
    have hP_info := hcell P List.mem_cons_self
    have htail_sound : ∀ {tl' : List (Finset V)},
        tl' ∈ insertIntoParts G u rest → IsIndepPartitionList G (insert u us) (P :: tl') := by
      intro tl' htl'
      have hrest : IsIndepPartitionList G (us \ P) rest := by
        refine ⟨hnd.2, fun Q hQ ↦ ?_, hpw.2, ?_⟩
        · obtain ⟨h1, h2, h3⟩ := hcell Q (List.mem_cons_of_mem _ hQ)
          exact ⟨h1, Finset.subset_sdiff.mpr ⟨h2, (hpw.1 Q hQ).symm⟩, h3⟩
        · simp only [List.toFinset_cons, Finset.biUnion_insert, id_eq] at hbi
          ext x; simp only [mem_sdiff, mem_biUnion, id_eq]
          refine ⟨fun ⟨Q, hQ, hxQ⟩ ↦ ?_, fun hx ↦ ?_⟩
          · refine ⟨by rw [← hbi]; exact mem_union_right _ (mem_biUnion.mpr ⟨Q, hQ, hxQ⟩), ?_⟩
            intro hxP
            exact Finset.disjoint_left.mp (hpw.1 Q (List.mem_toFinset.mp hQ)) hxP hxQ
          · rcases mem_union.mp (by rw [hbi]; exact hx.1) with hxP' | hrest_mem
            · exact (hx.2 hxP').elim
            · exact mem_biUnion.mp hrest_mem
      obtain ⟨htl_nd, htl_cell, htl_pw, htl_bi⟩ := ih (fun h ↦ hu (mem_sdiff.mp h).1) hrest htl'
      have hP_disj : ∀ Q ∈ tl', Disjoint P Q := fun Q hQ ↦
        Finset.disjoint_left.mpr fun x hxP hxQ ↦ by
          rcases mem_insert.mp ((htl_cell Q hQ).2.1 hxQ) with rfl | hxs
          · exact hu (hP_info.2.1 hxP)
          · exact (mem_sdiff.mp hxs).2 hxP
      refine ⟨List.nodup_cons.mpr ⟨fun hm ↦ ?_, htl_nd⟩, fun Q hQ ↦ ?_,
        List.pairwise_cons.mpr ⟨hP_disj, htl_pw⟩, ?_⟩
      · obtain ⟨x, hx⟩ := hP_info.1; exact Finset.disjoint_left.mp (hP_disj P hm) hx hx
      · rcases List.mem_cons.mp hQ with rfl | hQr
        · exact ⟨hP_info.1, hP_info.2.1.trans (Finset.subset_insert u us), hP_info.2.2⟩
        · obtain ⟨h1, h2, h3⟩ := htl_cell Q hQr
          exact ⟨h1, h2.trans (Finset.insert_subset_insert u Finset.sdiff_subset), h3⟩
      · simp only [List.toFinset_cons, Finset.biUnion_insert, id_eq]
        rw [htl_bi, Finset.union_insert, Finset.union_sdiff_of_subset hP_info.2.1]
    dsimp only [insertIntoParts] at hmem
    split_ifs at hmem with hadj
    · rcases List.mem_cons.mp hmem with rfl | htail
      · refine ⟨List.nodup_cons.mpr ⟨fun hm ↦ ?_, hnd.2⟩, fun Q hQ ↦ ?_,
          List.pairwise_cons.mpr ⟨fun Q hQ ↦ ?_, hpw.2⟩, ?_⟩
        · obtain ⟨x, hx⟩ := hP_info.1
          exact Finset.disjoint_left.mp (hpw.1 (insert u P) hm) hx (mem_insert_of_mem hx)
        · rcases List.mem_cons.mp hQ with rfl | hQr
          · refine ⟨Finset.insert_nonempty u P, Finset.insert_subset_insert u hP_info.2.1, ?_⟩
            intro a ha b hb hne hadj_ab
            rcases mem_insert.mp ha with rfl | ha' <;> rcases mem_insert.mp hb with rfl | hb'
            · exact hne rfl
            · exact hadj b hb' hadj_ab
            · exact hadj a ha' hadj_ab.symm
            · exact hP_info.2.2 ha' hb' hne hadj_ab
          · obtain ⟨h1, h2, h3⟩ := hcell Q (List.mem_cons_of_mem _ hQr)
            exact ⟨h1, h2.trans (Finset.subset_insert u us), h3⟩
        · refine Finset.disjoint_left.mpr fun x hx1 hx2 ↦ ?_
          rcases mem_insert.mp hx1 with rfl | hxP
          · exact hu ((hcell Q (List.mem_cons_of_mem _ hQ)).2.1 hx2)
          · exact Finset.disjoint_left.mp (hpw.1 Q hQ) hxP hx2
        · simp only [List.toFinset_cons, Finset.biUnion_insert, id_eq] at hbi ⊢
          rw [Finset.insert_union, hbi]
      · rcases List.mem_map.mp htail with ⟨tl', htl', rfl⟩; exact htail_sound htl'
    · rcases List.mem_map.mp hmem with ⟨tl', htl', rfl⟩; exact htail_sound htl'

lemma enumIndepPartitionsList_sound {V : Type*} [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {L : List V} (hL : L.Nodup)
    {parts : List (Finset V)} (hmem : parts ∈ enumIndepPartitionsList G L) :
    IsIndepPartitionList G L.toFinset parts := by
  induction L generalizing parts with
  | nil =>
    simp only [enumIndepPartitionsList, List.mem_singleton] at hmem; subst hmem
    refine ⟨List.nodup_nil, ?_, List.Pairwise.nil, by simp⟩; intro _ h; cases h
  | cons u us ih =>
    rw [List.nodup_cons] at hL
    simp only [enumIndepPartitionsList, List.mem_flatMap, List.mem_cons] at hmem
    rcases hmem with ⟨base, hbase, rfl | hins⟩
    · obtain ⟨hnd, hcell, hpw, hbi⟩ := ih hL.2 hbase
      have hu : u ∉ us.toFinset := fun h ↦ hL.1 (List.mem_toFinset.mp h)
      have hdisj : ∀ Q ∈ base, Disjoint {u} Q := fun Q hQ ↦
        Finset.disjoint_singleton_left.mpr fun huQ ↦ hu ((hcell Q hQ).2.1 huQ)
      refine ⟨List.nodup_cons.mpr ⟨fun hm ↦ ?_, hnd⟩, fun Q hQ ↦ ?_,
        List.pairwise_cons.mpr ⟨hdisj, hpw⟩, ?_⟩
      · exact Finset.disjoint_left.mp (hdisj {u} hm) (mem_singleton_self u) (mem_singleton_self u)
      · rcases List.mem_cons.mp hQ with rfl | hQr
        · refine ⟨singleton_nonempty u, Finset.singleton_subset_iff.mpr (by simp), ?_⟩
          intro a ha b hb hne; rw [mem_coe, mem_singleton] at ha hb
          exact (hne (ha.trans hb.symm)).elim
        · obtain ⟨h1, h2, h3⟩ := hcell Q hQr; exact ⟨h1, h2.trans (by simp), h3⟩
      · simp only [List.toFinset_cons, Finset.biUnion_insert, id_eq, hbi]; ext x; simp
    · have hu : u ∉ us.toFinset := fun h ↦ hL.1 (List.mem_toFinset.mp h)
      simpa using insertIntoParts_sound G hu (ih hL.2 hbase) hins

lemma enumIndepPartitionsList_complete {V : Type*} [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {L : List V} (hL : L.Nodup)
    {π : Finset (Finset V)} (hπ : IsIndepPartition G L.toFinset π) :
    ∃ parts ∈ enumIndepPartitionsList G L, parts.toFinset = π := by
  induction L generalizing π with
  | nil =>
    have hemp : π = ∅ := by
      ext P; simp only [notMem_empty, iff_false]; intro hP
      obtain ⟨hne, hsub, _⟩ := hπ.1 P hP
      rw [List.toFinset_nil, Finset.subset_empty] at hsub; subst hsub
      exact Finset.not_nonempty_empty hne
    subst hemp; exact ⟨[], List.mem_singleton.mpr rfl, by simp⟩
  | cons u us ih =>
    rw [List.nodup_cons] at hL
    rcases mem_biUnion.mp (by rw [hπ.2.2]; simp : u ∈ π.biUnion id) with ⟨Pu, hPu_mem, hu_Pu⟩
    by_cases hsingle : Pu = {u}
    · let π' := π.erase Pu
      have hπ' : IsIndepPartition G us.toFinset π' := by
        refine ⟨fun Q hQ ↦ ?_,
          fun Q₁ h1 Q₂ h2 hne ↦ hπ.2.1 (mem_of_mem_erase h1) (mem_of_mem_erase h2) hne, ?_⟩
        · obtain ⟨hneQ, hQsub, hQind⟩ := hπ.1 Q (mem_of_mem_erase hQ)
          refine ⟨hneQ, fun x hx ↦ ?_, hQind⟩
          have hxL := hQsub hx; simp only [List.toFinset_cons, mem_insert] at hxL
          rcases hxL with rfl | hxus
          · exact (Finset.disjoint_left.mp (hπ.2.1 hPu_mem (mem_of_mem_erase hQ)
              (ne_of_mem_erase hQ).symm) hu_Pu hx).elim
          · exact hxus
        · ext x; simp only [π', mem_biUnion, mem_erase, id_eq, List.mem_toFinset]
          refine ⟨?_, fun hxus ↦ ?_⟩
          · rintro ⟨Q, ⟨hneQ, hQ⟩, hxQ⟩
            have hxL := (hπ.1 Q hQ).2.1 hxQ
            simp only [List.toFinset_cons, mem_insert, List.mem_toFinset] at hxL
            rcases hxL with rfl | hxus
            · exact (Finset.disjoint_left.mp (hπ.2.1 hPu_mem hQ hneQ.symm) hu_Pu hxQ).elim
            · exact hxus
          · rcases mem_biUnion.mp (by rw [hπ.2.2]; simp [hxus] : x ∈ π.biUnion id) with ⟨Q, hQ, hxQ⟩
            refine ⟨Q, ⟨fun h ↦ ?_, hQ⟩, hxQ⟩
            subst h; rw [hsingle] at hxQ; exact hL.1 ((mem_singleton.mp hxQ) ▸ hxus)
      obtain ⟨parts, hparts_mem, hparts_eq⟩ := ih hL.2 hπ'
      refine ⟨{u} :: parts, ?_, ?_⟩
      · simp only [enumIndepPartitionsList, List.mem_flatMap, List.mem_cons]
        exact ⟨parts, hparts_mem, Or.inl rfl⟩
      · rw [List.toFinset_cons, hparts_eq, ← hsingle, Finset.insert_erase hPu_mem]
    · let Pu' := Pu.erase u
      have hPu'_ne : Pu'.Nonempty := by
        by_contra hemp
        have hemp' : Pu' = ∅ := Finset.not_nonempty_iff_eq_empty.mp hemp
        have hsub : Pu ⊆ {u} := fun x hx ↦ by
          by_cases hxu : x = u
          · exact mem_singleton.mpr hxu
          · have hm : x ∈ Pu' := mem_erase.mpr ⟨hxu, hx⟩; rw [hemp'] at hm; cases hm
        exact hsingle (Finset.Subset.antisymm hsub (Finset.singleton_subset_iff.mpr hu_Pu))
      have hPu'_not_mem : Pu' ∉ π := fun hmem ↦ by
        have hne : Pu' ≠ Pu := fun h ↦ (mem_erase.mp (h.symm ▸ hu_Pu)).1 rfl
        obtain ⟨x, hx⟩ := hPu'_ne
        exact Finset.disjoint_left.mp (hπ.2.1 hmem hPu_mem hne) hx (mem_of_mem_erase hx)
      let π' := insert Pu' (π.erase Pu)
      have hπ' : IsIndepPartition G us.toFinset π' := by
        obtain ⟨_, hPusub, hPuind⟩ := hπ.1 Pu hPu_mem
        refine ⟨fun Q hQ ↦ ?_, fun Q₁ h1 Q₂ h2 hne ↦ ?_, ?_⟩
        · dsimp only [π'] at hQ; simp only [mem_insert, mem_erase] at hQ
          rcases hQ with rfl | ⟨hneQ, hQ⟩
          · refine ⟨hPu'_ne, fun x hx ↦ ?_, fun a ha b hb hne ↦
              hPuind (mem_of_mem_erase ha) (mem_of_mem_erase hb) hne⟩
            obtain ⟨hxu, hxPu⟩ := mem_erase.mp hx
            have hxL := hPusub hxPu; simp only [List.toFinset_cons, mem_insert] at hxL
            exact hxL.resolve_left hxu
          · obtain ⟨hneQ', hQsub, hQind⟩ := hπ.1 Q hQ
            refine ⟨hneQ', fun x hx ↦ ?_, hQind⟩
            have hxL := hQsub hx; simp only [List.toFinset_cons, mem_insert] at hxL
            rcases hxL with rfl | hxus
            · exact (Finset.disjoint_left.mp (hπ.2.1 hPu_mem hQ hneQ.symm) hu_Pu hx).elim
            · exact hxus
        · dsimp only [π'] at h1 h2; rw [mem_coe, mem_insert, mem_erase] at h1 h2
          rcases h1 with rfl | ⟨hne1, h1'⟩ <;> rcases h2 with rfl | ⟨hne2, h2'⟩
          · exact (hne rfl).elim
          · exact (hπ.2.1 hPu_mem h2' hne2.symm).mono_left (Finset.erase_subset _ _)
          · exact (hπ.2.1 h1' hPu_mem hne1).mono_right (Finset.erase_subset _ _)
          · exact hπ.2.1 h1' h2' hne
        · ext x; simp only [π', Finset.biUnion_insert, id_eq, mem_union, mem_biUnion, mem_erase,
            List.mem_toFinset]
          refine ⟨?_, fun hxus ↦ ?_⟩
          · rintro (hxPu' | ⟨Q, ⟨hneQ, hQ⟩, hxQ⟩)
            · obtain ⟨hxu, hxPu⟩ := mem_erase.mp hxPu'
              have hxL := hPusub hxPu
              simp only [List.toFinset_cons, mem_insert, List.mem_toFinset] at hxL
              exact hxL.resolve_left hxu
            · have hxL := (hπ.1 Q hQ).2.1 hxQ
              simp only [List.toFinset_cons, mem_insert, List.mem_toFinset] at hxL
              rcases hxL with rfl | hxus
              · exact (Finset.disjoint_left.mp (hπ.2.1 hPu_mem hQ hneQ.symm) hu_Pu hxQ).elim
              · exact hxus
          · rcases mem_biUnion.mp (by rw [hπ.2.2]; simp [hxus] : x ∈ π.biUnion id) with ⟨Q, hQ, hxQ⟩
            by_cases hQPu : Q = Pu
            · subst hQPu; left; exact mem_erase.mpr ⟨fun h ↦ hL.1 (h ▸ hxus), hxQ⟩
            · right; exact ⟨Q, ⟨hQPu, hQ⟩, hxQ⟩
      obtain ⟨parts, hparts_mem, hparts_eq⟩ := ih hL.2 hπ'
      have hparts_nd : parts.Nodup := (enumIndepPartitionsList_sound G hL.2 hparts_mem).1
      have hPu'_in_parts : Pu' ∈ parts :=
        List.mem_toFinset.mp (hparts_eq.symm ▸ mem_insert_self _ _)
      have hadj_u : ∀ x ∈ Pu', ¬ G.Adj u x := fun x hx ↦ by
        obtain ⟨hxu, hxPu⟩ := mem_erase.mp hx
        exact (hπ.1 Pu hPu_mem).2.2 hu_Pu hxPu (Ne.symm hxu)
      have hins_ex : ∀ (ps : List (Finset V)), ps.Nodup → Pu' ∈ ps →
          ∃ ps' ∈ insertIntoParts G u ps,
            ps'.toFinset = insert (insert u Pu') (ps.toFinset.erase Pu') := by
        intro ps; induction ps with
        | nil => intro _ h; cases h
        | cons Q qs ihq =>
          intro hnd_ps h; rw [List.nodup_cons] at hnd_ps; dsimp only [insertIntoParts]
          rcases List.mem_cons.mp h with rfl | hqs
          · split_ifs
            refine ⟨insert u Pu' :: qs, List.mem_cons_self, ?_⟩
            ext X; simp only [List.toFinset_cons, mem_insert, mem_erase, List.mem_toFinset]
            by_cases hX : X = Pu' <;> simp [hX, hnd_ps.1]
          · obtain ⟨tl', htl', hset⟩ := ihq hnd_ps.2 hqs
            have hQ_ne : Q ≠ Pu' := fun heq ↦ hnd_ps.1 (heq ▸ hqs)
            have hstep : Q :: tl' ∈ (if ∀ x ∈ Q, ¬G.Adj u x then
                (insert u Q :: qs) :: (insertIntoParts G u qs).map (Q :: ·)
              else (insertIntoParts G u qs).map (Q :: ·)) := by
              split_ifs
              · exact List.mem_cons_of_mem _ (List.mem_map.mpr ⟨tl', htl', rfl⟩)
              · exact List.mem_map.mpr ⟨tl', htl', rfl⟩
            refine ⟨Q :: tl', hstep, ?_⟩
            rw [List.toFinset_cons, hset]
            ext X; simp only [List.toFinset_cons, mem_insert, mem_erase]
            by_cases hXQ : X = Q
            · subst hXQ; simp [hQ_ne]
            · by_cases hXPu' : X = Pu'
              · subst hXPu'; simp [hXQ]
              · simp [hXQ, hXPu']
      obtain ⟨parts', hparts'_mem, hparts'_eq⟩ := hins_ex parts hparts_nd hPu'_in_parts
      have herase : (insert Pu' (π.erase Pu)).erase Pu' = π.erase Pu :=
        Finset.erase_insert (fun hm ↦ hPu'_not_mem (Finset.mem_of_mem_erase hm))
      have hins_erase : insert u Pu' = Pu := Finset.insert_erase (hu_Pu : u ∈ Pu)
      refine ⟨parts', ?_, ?_⟩
      · simp only [enumIndepPartitionsList, List.mem_flatMap, List.mem_cons]
        exact ⟨parts, hparts_mem, Or.inr hparts'_mem⟩
      · rw [hparts'_eq, hparts_eq, hins_erase]; dsimp only [π']
        rw [herase, Finset.insert_erase hPu_mem]

/-- Computes `G.chromaticNumber.toNat` on a graph `G` with clique complement `Uᶜ`. -/
def computeChromaticNumberCocover {V : Type*} [Fintype V] [LinearOrder V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (U : Finset V) : ℕ :=
  let w := #(Uᶜ)
  let isoW := (Uᶜ : Finset V).orderIsoOfFin rfl
  let evalPart : List (Finset V) → ℕ := fun parts ↦
    let p := parts.length
    let adj : Fin p → Fin w → Bool := fun i j ↦
      decide (∀ u ∈ parts[i.1], ¬ G.Adj u (isoW j).1)
    p + w - bipartiteMaxMatchingSize adj
  match (enumIndepPartitionsList G (U.sort (· ≤ ·))).map evalPart with
  | [] => 0
  | x :: xs => xs.foldl min x

lemma list_idxOf_getElem_of_nodup {α : Type*} [DecidableEq α] :
    ∀ {l : List α} (_ : l.Nodup) (i : ℕ) (hi : i < l.length), l.idxOf l[i] = i
  | [], _, _, hi => by cases hi
  | a :: as, hnd, 0, _ => by simp
  | a :: as, hnd, i + 1, hi => by
    rw [List.nodup_cons] at hnd
    have hlt : i < as.length := by simp at hi; omega
    have hne : a ≠ as[i] := fun h ↦ hnd.1 (h ▸ List.getElem_mem hlt)
    simp [hne, list_idxOf_getElem_of_nodup hnd.2 i hlt]

/-- **Lemma 5.6 (, algorithm correctness)**: When `Uᶜ` is a clique in `G`,
`computeChromaticNumberCocover G U = G.chromaticNumber.toNat`. -/
theorem computeChromaticNumberCocover_eq {V : Type*} [Fintype V] [LinearOrder V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (U : Finset V) (hclique : G.IsClique (Uᶜ : Set V)) :
    computeChromaticNumberCocover G U = G.chromaticNumber.toNat := by
  rw [chromaticNumber_toNat_eq_min_indepPartition G U hclique]
  let w := #(Uᶜ); let isoW := (Uᶜ : Finset V).orderIsoOfFin rfl
  let obj : Finset (Finset V) → ℕ := fun π ↦
    #π + #(Uᶜ) - (partCliqueBipartite G U π).maxMatchingSize
  let evalPart : List (Finset V) → ℕ := fun parts ↦
    let p := parts.length
    p + w - bipartiteMaxMatchingSize (fun i j ↦ decide (∀ u ∈ parts[i.1], ¬ G.Adj u (isoW j).1))
  have heval_eq : ∀ parts ∈ enumIndepPartitionsList G (U.sort (· ≤ ·)),
      evalPart parts = obj parts.toFinset := by
    intro parts hmem
    obtain ⟨hnd, _, _, _⟩ := enumIndepPartitionsList_sound G (U.sort_nodup (· ≤ ·)) hmem
    have hcard_p : #parts.toFinset = parts.length := List.toFinset_card_of_nodup hnd
    let eL : Fin parts.length ≃ ↥parts.toFinset :=
      { toFun := fun i ↦ ⟨parts[i.1], List.mem_toFinset.mpr (List.getElem_mem _)⟩
        invFun := fun P ↦ ⟨parts.idxOf P.1, List.idxOf_lt_length_iff.mpr (List.mem_toFinset.mp P.2)⟩
        left_inv := fun i ↦ Fin.ext (list_idxOf_getElem_of_nodup hnd i.1 i.2)
        right_inv := fun P ↦ Subtype.ext (List.getElem_idxOf (List.idxOf_lt_length_iff.mpr
          (List.mem_toFinset.mp P.2))) }
    let adj : Fin parts.length → Fin w → Bool := fun i j ↦
      decide (∀ u ∈ parts[i.1], ¬ G.Adj u (isoW j).1)
    let isoG : bipGraph adj ≃g partCliqueBipartite G U parts.toFinset :=
      { toEquiv := Equiv.sumCongr eL isoW.toEquiv
        map_rel_iff' := fun {a b} ↦ by
          rcases a with i | j <;> rcases b with i' | j' <;>
            simp [bipGraph, partCliqueBipartite, adj, eL] }
    dsimp only [evalPart, obj]
    rw [bipartiteMaxMatchingSize_eq_matchingNumber adj,
      SimpleGraph.maxMatchingSize_congr isoG, hcard_p]
  have hnonempty : (enumIndepPartitionsList G (U.sort (· ≤ ·))) ≠ [] := by
    obtain ⟨π, hπ⟩ := indepPartitions_nonempty G U
    have hπ' : IsIndepPartition G (U.sort (· ≤ ·)).toFinset π := by
      rw [Finset.sort_toFinset]; exact (mem_filter.mp hπ).2
    obtain ⟨parts, hmem, _⟩ := enumIndepPartitionsList_complete G (U.sort_nodup (· ≤ ·)) hπ'
    intro hemp; rw [hemp] at hmem; cases hmem
  have hfold_spec : ∀ (xs : List (List (Finset V))) (x : List (Finset V)),
      (xs.map evalPart).foldl min (evalPart x) ≤ evalPart x ∧
      (∀ y ∈ xs, (xs.map evalPart).foldl min (evalPart x) ≤ evalPart y) ∧
      ∃ z ∈ x :: xs, (xs.map evalPart).foldl min (evalPart x) = evalPart z := by
    intro xs; induction xs with
    | nil => intro x; refine ⟨le_rfl, ?_, x, List.mem_cons_self, rfl⟩; intro _ h; cases h
    | cons y ys ih =>
      intro x; simp only [List.map_cons, List.foldl_cons]
      obtain ⟨h1, h2, z, hz_mem, hz_eq⟩ := ih (if evalPart x ≤ evalPart y then x else y)
      have hmin_eq :
          min (evalPart x) (evalPart y) = evalPart (if evalPart x ≤ evalPart y then x else y) := by
        split_ifs <;> omega
      rw [hmin_eq]; refine ⟨?_, ?_, z, ?_, hz_eq⟩
      · refine h1.trans ?_; split_ifs <;> omega
      · intro w hw; rcases List.mem_cons.mp hw with rfl | hw'
        · refine h1.trans ?_; split_ifs <;> omega
        · exact h2 w hw'
      · rcases List.mem_cons.mp hz_mem with rfl | hzys
        · split_ifs
          · exact List.mem_cons_self
          · exact List.mem_cons_of_mem _ List.mem_cons_self
        · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hzys)
  dsimp only [computeChromaticNumberCocover]
  cases hlist : enumIndepPartitionsList G (U.sort (· ≤ ·)) with
  | nil => exact (hnonempty hlist).elim
  | cons x xs =>
    simp only [List.map_cons]; obtain ⟨h1, h2, z, hz_mem, hz_eq⟩ := hfold_spec xs x
    have hmem_all : ∀ y ∈ x :: xs, y ∈ enumIndepPartitionsList G (U.sort (· ≤ ·)) := by
      rw [hlist]; exact fun _ h ↦ h
    apply le_antisymm
    · refine Finset.le_inf' (indepPartitions_nonempty G U) obj fun π hπ_mem ↦ ?_
      have hπ' : IsIndepPartition G (U.sort (· ≤ ·)).toFinset π := by
        rw [Finset.sort_toFinset]; exact (mem_filter.mp hπ_mem).2
      obtain ⟨parts, hparts_mem, hparts_eq⟩ :=
        enumIndepPartitionsList_complete G (U.sort_nodup (· ≤ ·)) hπ'
      rw [hlist] at hparts_mem
      have hle : (xs.map evalPart).foldl min (evalPart x) ≤ evalPart parts := by
        rcases List.mem_cons.mp hparts_mem with rfl | hxs
        · exact h1
        · exact h2 parts hxs
      rw [heval_eq parts (hlist ▸ hparts_mem), hparts_eq] at hle; exact hle
    · rw [hz_eq, heval_eq z (hmem_all z hz_mem)]
      have hπz : z.toFinset ∈ indepPartitions G U := by
        rw [indepPartitions, mem_filter]
        have hpart := (enumIndepPartitionsList_sound G
          (U.sort_nodup (· ≤ ·)) (hmem_all z hz_mem)).to_isIndepPartition
        rw [Finset.sort_toFinset] at hpart
        exact ⟨Finset.mem_powerset.mpr fun P hP ↦ Finset.mem_powerset.mpr (hpart.1 P hP).2.1, hpart⟩
      exact Finset.inf'_le obj hπz

/-- Explicit step count for `computeChromaticNumberCocover`. -/
def chromaticNumberCocoverSteps {V : Type*} [Fintype V] [LinearOrder V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (U : Finset V) : ℕ :=
  (enumIndepPartitionsList G (U.sort (· ≤ ·))).length *
    ((#U + 1) ^ 3 * (Fintype.card V + 1) + 1) + 1

lemma enumIndepPartitionsList_length_le {V : Type*} [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (L : List V) :
    (enumIndepPartitionsList G L).length ≤ (L.length + 1) ^ L.length ∧
      ∀ parts ∈ enumIndepPartitionsList G L, parts.length ≤ L.length := by
  have hins_len : ∀ (u : V) (ps : List (Finset V)),
      (insertIntoParts G u ps).length ≤ ps.length ∧
        ∀ p ∈ insertIntoParts G u ps, p.length = ps.length := by
    intro u ps; induction ps with
    | nil => simp [insertIntoParts]
    | cons P rest ih =>
      dsimp only [insertIntoParts, List.length_cons]; split_ifs
      · refine ⟨by simp; omega, fun p hp ↦ ?_⟩
        rcases List.mem_cons.mp hp with rfl | htail
        · rfl
        · rcases List.mem_map.mp htail with ⟨q', hq', rfl⟩; simp [ih.2 q' hq']
      · refine ⟨by simp; omega, fun p hp ↦ ?_⟩
        rcases List.mem_map.mp hp with ⟨q', hq', rfl⟩; simp [ih.2 q' hq']
  have hsum_const : ∀ (l : List (List (Finset V))) (c : ℕ),
      (l.map fun _ ↦ c).sum = l.length * c := by
    intro l c; induction l with | nil => simp | cons _ tl ih => simp [Nat.succ_mul]; omega
  induction L with
  | nil => simp [enumIndepPartitionsList]
  | cons u us ih =>
    rcases ih with ⟨hlen, hpart_len⟩; dsimp only [enumIndepPartitionsList, List.length_cons]
    refine ⟨?_, ?_⟩
    · rw [List.length_flatMap]
      have hsum : ((enumIndepPartitionsList G us).map fun parts ↦
          (({u} :: parts) :: insertIntoParts G u parts).length).sum ≤
          ((enumIndepPartitionsList G us).map fun _ ↦ us.length + 1).sum := by
        refine List.sum_le_sum fun parts hparts ↦ ?_
        have h1 := (hins_len u parts).1; have h2 := hpart_len parts hparts; simp; omega
      rw [hsum_const (enumIndepPartitionsList G us) (us.length + 1)] at hsum
      calc ((enumIndepPartitionsList G us).map fun parts ↦
              (({u} :: parts) :: insertIntoParts G u parts).length).sum
          ≤ (enumIndepPartitionsList G us).length * (us.length + 1) := hsum
        _ ≤ (us.length + 1) ^ us.length * (us.length + 1) := Nat.mul_le_mul_right _ hlen
        _ = (us.length + 1) ^ (us.length + 1) := (pow_succ _ _).symm
        _ ≤ (us.length + 1 + 1) ^ (us.length + 1) := Nat.pow_le_pow_left (by omega) _
    · intro parts hparts; simp only [List.mem_flatMap, List.mem_cons] at hparts
      rcases hparts with ⟨base, hbase, rfl | hins⟩
      · have := hpart_len base hbase; simp; omega
      · rw [(hins_len u base).2 parts hins]; exact (hpart_len base hbase).trans (Nat.le_succ _)

/-- **Lemma 5.6 (, FPT step bound)**:
`chromaticNumberCocoverSteps G U ≤ 4 * 2 ^ (s * (Nat.log 2 (s + 2) + 1)) * (n + 1) ^ 4`
whenever `#U ≤ s`. -/
theorem chromaticNumberCocoverSteps_le {V : Type*} [Fintype V] [LinearOrder V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (U : Finset V) {s : ℕ} (hs : #U ≤ s) :
    chromaticNumberCocoverSteps G U ≤
      4 * 2 ^ (s * (Nat.log 2 (s + 2) + 1)) * (Fintype.card V + 1) ^ 4 := by
  let n := Fintype.card V; have hU_le_n : #U ≤ n := Finset.card_le_univ U
  have hsort_len : (U.sort (· ≤ ·)).length = #U := Finset.length_sort _
  have hparts_le : (enumIndepPartitionsList G (U.sort (· ≤ ·))).length ≤ (s + 1) ^ s := by
    have h1 := (enumIndepPartitionsList_length_le G (U.sort (· ≤ ·))).1
    rw [hsort_len] at h1
    exact h1.trans ((Nat.pow_le_pow_left (by omega) _).trans (Nat.pow_le_pow_right (by omega) hs))
  have hpow_le : (s + 1) ^ s ≤ 2 ^ (s * (Nat.log 2 (s + 2) + 1)) := by
    have hlt : s + 1 < 2 ^ (Nat.log 2 (s + 2) + 1) :=
      Nat.lt_of_lt_of_le (by omega) (Nat.lt_pow_succ_log_self (by omega : 1 < 2) (s + 2)).le
    rw [Nat.mul_comm, pow_mul]; exact Nat.pow_le_pow_left hlt.le s
  have hpoly : (#U + 1) ^ 3 * (n + 1) + 2 ≤ 4 * (n + 1) ^ 4 := by
    have h2 : (#U + 1) ^ 3 * (n + 1) ≤ (n + 1) ^ 4 :=
      (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by omega) 3)).trans_eq (pow_succ _ 3).symm
    have h3 : 1 ≤ (n + 1) ^ 4 := Nat.one_le_pow 4 (n + 1) (by omega)
    omega
  have hpos_exp : 1 ≤ 2 ^ (s * (Nat.log 2 (s + 2) + 1)) := Nat.one_le_pow _ 2 (by omega)
  dsimp only [chromaticNumberCocoverSteps]
  calc (enumIndepPartitionsList G (U.sort (· ≤ ·))).length * ((#U + 1) ^ 3 * (n + 1) + 1) + 1
      ≤ (s + 1) ^ s * ((#U + 1) ^ 3 * (n + 1) + 1) + 1 := by gcongr
    _ ≤ 2 ^ (s * (Nat.log 2 (s + 2) + 1)) * ((#U + 1) ^ 3 * (n + 1) + 1) +
        2 ^ (s * (Nat.log 2 (s + 2) + 1)) * 1 :=
        Nat.add_le_add (Nat.mul_le_mul_right _ hpow_le) (by simpa using hpos_exp)
    _ = 2 ^ (s * (Nat.log 2 (s + 2) + 1)) * ((#U + 1) ^ 3 * (n + 1) + 2) := by ring
    _ ≤ 2 ^ (s * (Nat.log 2 (s + 2) + 1)) * (4 * (n + 1) ^ 4) := Nat.mul_le_mul_left _ hpoly
    _ = 4 * 2 ^ (s * (Nat.log 2 (s + 2) + 1)) * (n + 1) ^ 4 := by ring
end CliqueComplementChromatic
end Papers.arxiv_2610_13556
