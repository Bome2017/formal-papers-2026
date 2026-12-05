/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zsuzsanna Jankó, Attila Joó, "Well-order
   a flame", arXiv:2602.01184v1, https://arxiv.org/abs/2602.01184. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2602_01184.RespectingFlames

import Papers.arxiv_2602_01184.CutCoverBound
import Papers.arxiv_2602_01184.FlameExtension

/-!
# Finite Single-Step Flame Extension for Almost Respecting Flames

Proves that for any almost `P`-respecting flame `F` in a loopless `r`-rooted directed multigraph `G`
equipped with a witnessing flame path system `P`, and any edge `e ∉ F`, there exists a finite
injective sequence of edges outside `F` containing `e` whose every initial segment added to `F`
remains a flame (`exists_finite_chain_isFlameIn_of_isAlmostPRespecting`).

## Main declarations

- **Finite chain extension of almost respecting flames**:
  `exists_finite_chain_isFlameIn_of_isAlmostPRespecting`.

## Source correspondence

`Well-order_a_flame.tex` (`arXiv:2602.01184v1`, Section 4,
lines 652–706):
- Lemma `\label{lem: add fin}` (lines 652–706):
  `exists_finite_chain_isFlameIn_of_isAlmostPRespecting`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2602_01184

open DirectedMultigraph TauCeti TauCeti.ArrowWalk

section AddFinite

universe u v

private lemma isFlameIn_insert_of_inEdgesAt_cover {V : Type u} {E : Type v}
    {G : DirectedMultigraph V E} {r : V} {F : Set E} (hG : G.IsLoopless) (hr : G.IsRooted r)
    (hF : IsFlameIn G r F) {e : E}
    (hcov : IsCoverable (restrict G (insert e F)) r (G.tgt e)
      (inEdgesAt (restrict G (insert e F)) Set.univ (G.tgt e))) :
    IsFlameIn G r (insert e F) := by
  rw [isFlameIn_def, isFlame_iff]
  refine ⟨isLoopless_restrict hG _, isRooted_restrict hr _, fun w hw ↦ ?_⟩
  by_cases hwe : w = G.tgt e
  · subst hwe; exact hcov
  · obtain ⟨-, Qs, hQ, hQdisj, hQcov⟩ := isCoverable_iff.mp (hF.isCoverable_inEdgesAt w hw)
    let lift_q : Qs → ArrowWalk (restrict G (insert e F)).ArrowHom r w := fun q ↦
      liftRestrict (mapRestrict q.1)
        ((edgeSet_mapRestrict_subset q.1).trans (Set.subset_insert e F))
    refine ⟨Set.Subset.rfl, Set.range lift_q, ?_, ?_, ?_⟩
    · rintro _ ⟨q, rfl⟩
      exact (isPath_liftRestrict _).mpr (isPath_mapRestrict.mpr (hQ q.1 q.2))
    · rintro _ ⟨q₁, rfl⟩ _ ⟨q₂, rfl⟩ hne
      dsimp only [lift_q]
      rw [disjoint_edgeSet_liftRestrict_iff, disjoint_edgeSet_mapRestrict_iff]
      exact hQdisj q₁.2 q₂.2 fun h ↦ hne (congrArg lift_q (Subtype.ext h))
    · rintro ⟨a, ha_ins⟩ ⟨_, hat⟩
      have hae : a ≠ e := fun h ↦ hwe (hat.symm.trans (congrArg G.tgt h))
      have haF : a ∈ F := ha_ins.elim (fun h ↦ (hae h).elim) id
      obtain ⟨q, hq, haq⟩ := Set.mem_iUnion₂.mp
        (hQcov (⟨Set.mem_univ _, hat⟩ : ⟨a, haF⟩ ∈ inEdgesAt (restrict G F) Set.univ w))
      have him : a ∈ Subtype.val '' edgeSet (lift_q ⟨q, hq⟩) := by
        dsimp only [lift_q]
        rw [← edgeSet_mapRestrict, mapRestrict_liftRestrict, edgeSet_mapRestrict]
        exact ⟨⟨a, haF⟩, haq, rfl⟩
      obtain ⟨b, hb, hba⟩ := him
      exact Set.mem_iUnion₂.mpr ⟨lift_q ⟨q, hq⟩, ⟨⟨q, hq⟩, rfl⟩,
        (Subtype.ext hba : b = ⟨a, ha_ins⟩) ▸ hb⟩

private lemma exists_good_insert_of_not_cover {V : Type u} {E : Type v}
    {G : DirectedMultigraph V E} {r : V}
    {P : ∀ e : E, ArrowWalk G.ArrowHom r (G.tgt e)}
    (hr : G.IsRooted r) (hP : IsFlamePathSystem G r P)
    {F : Set E} (hF_flame : IsFlameIn G r F) (hF_alm : IsAlmostPRespecting G P F)
    {e : E} (heF : e ∉ F)
    (hnot_cov : ¬ IsCoverable (restrict G (insert e F)) r (G.tgt e)
      (inEdgesAt (restrict G (insert e F)) Set.univ (G.tgt e))) :
    ∃ g ∈ (⋃ f ∈ insert e {f ∈ inEdgesAt G F (G.tgt e) | ¬ edgeSet (P f) ⊆ F},
        edgeSet (P f) \ F),
      g ∈ inCut G Set.univ (maxTightIn G r F (G.tgt e)) ∧
      G.src e ∈ maxTightIn G r F (G.tgt e) := by
  classical
  let v := G.tgt e
  have hv : v ≠ r := hr e
  let G₁ := restrict G (insert e F)
  let e₁ : ↥(insert e F) := ⟨e, Set.mem_insert e F⟩
  have hcov_sdiff : IsCoverable G₁ r v (inEdgesAt G₁ Set.univ v \ {e₁}) := by
    obtain ⟨-, Qs, hQ, hQdisj, hQcov⟩ := isCoverable_iff.mp (hF_flame.isCoverable_inEdgesAt v hv)
    let lift_q : Qs → ArrowWalk G₁.ArrowHom r v := fun q ↦
      liftRestrict (mapRestrict q.1)
        ((edgeSet_mapRestrict_subset q.1).trans (Set.subset_insert e F))
    refine ⟨Set.sdiff_subset, Set.range lift_q, ?_, ?_, ?_⟩
    · rintro _ ⟨q, rfl⟩
      exact (isPath_liftRestrict _).mpr (isPath_mapRestrict.mpr (hQ q.1 q.2))
    · rintro _ ⟨q₁, rfl⟩ _ ⟨q₂, rfl⟩ hne
      dsimp only [lift_q]
      rw [disjoint_edgeSet_liftRestrict_iff, disjoint_edgeSet_mapRestrict_iff]
      exact hQdisj q₁.2 q₂.2 fun h ↦ hne (congrArg lift_q (Subtype.ext h))
    · rintro ⟨a, ha_ins⟩ ⟨⟨_, hat⟩, hae₁⟩
      have haF : a ∈ F := ha_ins.elim (fun h ↦
        (hae₁ (Set.mem_singleton_iff.mpr
          (Subtype.ext h : (⟨a, ha_ins⟩ : ↥(insert e F)) = e₁))).elim) id
      obtain ⟨q, hq, haq⟩ := Set.mem_iUnion₂.mp
        (hQcov (⟨Set.mem_univ _, hat⟩ : ⟨a, haF⟩ ∈ inEdgesAt (restrict G F) Set.univ v))
      have him : a ∈ Subtype.val '' edgeSet (lift_q ⟨q, hq⟩) := by
        dsimp only [lift_q]
        rw [← edgeSet_mapRestrict, mapRestrict_liftRestrict, edgeSet_mapRestrict]
        exact ⟨⟨a, haF⟩, haq, rfl⟩
      obtain ⟨b, hb, hba⟩ := him
      exact Set.mem_iUnion₂.mpr ⟨lift_q ⟨q, hq⟩, ⟨⟨q, hq⟩, rfl⟩,
        (Subtype.ext hba : b = ⟨a, ha_ins⟩) ▸ hb⟩
  have huT : G.src e ∈ maxTightIn G r F v := by
    have he₁_in : e₁ ∈ inEdgesAt G₁ Set.univ v := ⟨Set.mem_univ _, rfl⟩
    have hsrc := (not_isCoverable_inEdgesAt_iff_src_mem_maxTightIn G₁ hv he₁_in
      hcov_sdiff).mp hnot_cov
    rwa [maxTightIn_restrict_insert_sdiff G heF] at hsrc
  let T := maxTightIn G r F v
  have hrT : r ∉ T := root_notMem_maxTightIn G r F v
  have hvT : v ∈ T := mem_maxTightIn_self G r F hv
  let S : Set E := {f ∈ inEdgesAt G F v | ¬ edgeSet (P f) ⊆ F}
  let A : Set E := insert e S
  let A' : Set E := ⋃ f ∈ A, edgeSet (P f)
  have hS_fin : S.Finite := hF_alm.subset fun _ hf ↦ ⟨hf.1.1, hf.2⟩
  have heS : e ∉ S := fun h ↦ heF h.1.1
  by_contra hnone
  push Not at hnone
  have hnone' : ∀ g ∈ A', g ∈ inCut G Set.univ T → g ∈ F := fun g hgA hgcut ↦
    by_contra fun hgF ↦ by
      obtain ⟨f, hfA, hgf⟩ := Set.mem_iUnion₂.mp hgA
      exact absurd huT (hnone g (Set.mem_iUnion₂.mpr ⟨f, hfA, hgf, hgF⟩) hgcut)
  have hA_tgt : ∀ f : A, G.tgt f.1 = v := fun f ↦
    (Set.mem_insert_iff.mp f.2).elim (fun h ↦ h ▸ rfl) fun h ↦ h.1.2
  let l_of : A → E := fun f ↦
    (exists_last_inCut_edge (P f.1) hrT (hA_tgt f ▸ hvT)).choose
  have hl_spec : ∀ f : A, l_of f ∈ edgeSet (P f.1) ∧ l_of f ∈ inCut G Set.univ T := fun f ↦ by
    have hs := (exists_last_inCut_edge (P f.1) hrT (hA_tgt f ▸ hvT)).choose_spec
    exact ⟨hs.choose, hs.choose_spec.1⟩
  have hl_inF : ∀ f : A, l_of f ∈ F := fun f ↦
    hnone' (l_of f) (Set.mem_iUnion₂.mpr ⟨f.1, f.2, (hl_spec f).1⟩) (hl_spec f).2
  let GoodF : Set E := inEdgesAt G F v \ S
  let lift_f : GoodF → ArrowWalk (restrict G F).ArrowHom r v := fun f ↦
    castEnd f.2.1.2 (liftRestrict (P f.1) (by
      have hf := f.2
      by_contra hnot
      exact hf.2 ⟨hf.1, hnot⟩))
  let Qs : Set (ArrowWalk (restrict G F).ArrowHom r v) := Set.range lift_f
  have hQ_path : ∀ q ∈ Qs, q.IsPath := by
    rintro _ ⟨f, rfl⟩
    dsimp only [lift_f]; rw [isPath_castEnd, isPath_liftRestrict]
    exact (hP.1 f.1).1
  have hQ_disj : Qs.Pairwise (fun q₁ q₂ ↦ Disjoint (edgeSet q₁) (edgeSet q₂)) := by
    rintro _ ⟨f₁, rfl⟩ _ ⟨f₂, rfl⟩ hne
    dsimp only [lift_f]
    rw [edgeSet_castEnd, edgeSet_castEnd, disjoint_edgeSet_liftRestrict_iff]
    exact hP.2 (fun h ↦ hne (congrArg lift_f (Subtype.ext h))) (f₁.2.1.2.trans f₂.2.1.2.symm)
  have hmiss_sub : inEdgesAt (restrict G F) Set.univ v \ (⋃ q ∈ Qs, edgeSet q) ⊆
      {a : F | a.1 ∈ S} := by
    rintro ⟨a, haF⟩ ⟨⟨_, hat⟩, haQ⟩
    by_contra haS
    have haG : a ∈ GoodF := ⟨⟨haF, hat⟩, haS⟩
    refine haQ (Set.mem_iUnion₂.mpr ⟨lift_f ⟨a, haG⟩, ⟨⟨a, haG⟩, rfl⟩, ?_⟩)
    dsimp only [lift_f]
    rw [edgeSet_castEnd]
    have hsub : edgeSet (P a) ⊆ F := by_contra fun hnot ↦ haS ⟨⟨haF, hat⟩, hnot⟩
    have him : Subtype.val '' edgeSet (liftRestrict (P a) hsub) = edgeSet (P a) := by
      rw [← edgeSet_mapRestrict, mapRestrict_liftRestrict]
    obtain ⟨⟨b, hbF⟩, hbm, hba⟩ := him.symm ▸ (hP.1 a).2
    dsimp at hba; subst hba; exact hbm
  have hS_inj_fin : {a : F | a.1 ∈ S}.Finite :=
    hS_fin.preimage (Subtype.val_injective.injOn)
  have hmiss_fin : (inEdgesAt (restrict G F) Set.univ v \ (⋃ q ∈ Qs, edgeSet q)).Finite :=
    hS_inj_fin.subset hmiss_sub
  have hmiss_card :
      (inEdgesAt (restrict G F) Set.univ v \ (⋃ q ∈ Qs, edgeSet q)).ncard ≤ S.ncard :=
    (Set.ncard_le_ncard hmiss_sub hS_inj_fin).trans
      (Set.ncard_le_ncard_of_injOn Subtype.val (fun _ h ↦ h) Subtype.val_injective.injOn hS_fin)
  have hT_tight : IsTight (restrict G F) r v T := isTightIn_maxTightIn G r F hv
  obtain ⟨hcut_fin, hcut_le⟩ := ncard_inCut_sdiff_lastInCutEdges_le (restrict G F) hv
    (hF_flame.isCoverable_inEdgesAt v hv) hT_tight hQ_path hQ_disj hmiss_fin rfl
  let L_F : Set F := {a : F | ∃ f : A, a.1 = l_of f}
  have hL_sub : L_F ⊆ inCut (restrict G F) Set.univ T \ lastInCutEdges (restrict G F) T Qs := by
    rintro ⟨a, haF⟩ ⟨f, rfl⟩
    refine ⟨⟨Set.mem_univ _, (hl_spec f).2.2⟩, fun hlast ↦ ?_⟩
    obtain ⟨-, q, ⟨f', rfl⟩, haq, -⟩ := hlast
    have haP_f' : l_of f ∈ edgeSet (P f'.1) := by
      have him : Subtype.val '' edgeSet (lift_f f') = edgeSet (P f'.1) := by
        dsimp only [lift_f]
        rw [edgeSet_castEnd, ← edgeSet_mapRestrict, mapRestrict_liftRestrict]
      exact him ▸ ⟨⟨l_of f, haF⟩, haq, rfl⟩
    have hff' : f.1 ≠ f'.1 := fun heq ↦
      (Set.mem_insert_iff.mp f.2).elim (fun h ↦ heF ((h.symm.trans heq) ▸ f'.2.1.1))
        fun hfS ↦ f'.2.2 (heq ▸ hfS)
    exact Set.disjoint_left.mp (hP.2 hff' ((hA_tgt f).trans f'.2.1.2.symm))
      (hl_spec f).1 haP_f'
  have hL_card : A.ncard ≤ L_F.ncard := by
    have hL_fin : L_F.Finite := hcut_fin.subset hL_sub
    let φ : A → L_F := fun f ↦ ⟨⟨l_of f, hl_inF f⟩, ⟨f, rfl⟩⟩
    have hφ_inj : Function.Injective φ := fun f₁ f₂ heq ↦ by
      by_contra hne
      have hl_eq : l_of f₁ = l_of f₂ := congrArg (fun x : L_F ↦ x.1.1) heq
      have hff' : f₁.1 ≠ f₂.1 := fun h ↦ hne (Subtype.ext h)
      exact Set.disjoint_left.mp (hP.2 hff' ((hA_tgt f₁).trans (hA_tgt f₂).symm))
        (hl_spec f₁).1 (hl_eq ▸ (hl_spec f₂).1)
    have hA_fin : A.Finite := hS_fin.insert e
    have := hA_fin.to_subtype
    have := hL_fin.to_subtype
    have hL_card' : (Set.univ : Set A).ncard ≤ (Set.univ : Set L_F).ncard :=
      Set.ncard_le_ncard_of_injOn φ (fun _ _ ↦ Set.mem_univ _)
        (fun _ _ _ _ h ↦ hφ_inj h) Set.finite_univ
    rwa [Set.ncard_univ, Set.ncard_univ, Nat.card_coe_set_eq, Nat.card_coe_set_eq] at hL_card'
  have hA_card : A.ncard = S.ncard + 1 := Set.ncard_insert_of_notMem heS hS_fin
  have hle_L := Set.ncard_le_ncard hL_sub hcut_fin
  omega

/-- Given an almost `P`-respecting flame `F` in a loopless `r`-rooted directed multigraph `G`
with witnessing flame path system `P` and an edge `e ∉ F`, there exists a finite injective
sequence `seq : Fin (n + 1) → E` outside `F` containing `e` such that `F ∪ {seq i | i ≤ m}` is a
flame for every `m : Fin (n + 1)`. -/
theorem exists_finite_chain_isFlameIn_of_isAlmostPRespecting {V : Type u} {E : Type v}
    {G : DirectedMultigraph V E} {r : V}
    {P : ∀ e : E, ArrowWalk G.ArrowHom r (G.tgt e)}
    (hG : G.IsLoopless) (hr : G.IsRooted r) (hP : IsFlamePathSystem G r P) :
    ∀ (F : Set E), IsFlameIn G r F → IsAlmostPRespecting G P F → ∀ e ∉ F,
      ∃ (n : ℕ) (seq : Fin (n + 1) → E),
        (∀ i, seq i ∉ F) ∧ Function.Injective seq ∧ (∃ i, seq i = e) ∧
        ∀ m : Fin (n + 1), IsFlameIn G r (F ∪ {seq i | i ≤ m}) := by
  classical
  have hind : ∀ k : ℕ, ∀ (F : Set E), IsFlameIn G r F → IsAlmostPRespecting G P F →
      ∀ e ∉ F,
        (⋃ f ∈ insert e {f ∈ inEdgesAt G F (G.tgt e) | ¬ edgeSet (P f) ⊆ F},
          edgeSet (P f) \ F).ncard ≤ k →
        ∃ (n : ℕ) (seq : Fin (n + 1) → E),
          (∀ i, seq i ∉ F) ∧ Function.Injective seq ∧ (∃ i, seq i = e) ∧
          ∀ m : Fin (n + 1), IsFlameIn G r (F ∪ {seq i | i ≤ m}) := by
    intro k
    induction k using Nat.strong_induction_on with
    | _ k ih =>
      intro F hF_flame hF_alm e heF hk
      let v := G.tgt e
      have hv : v ≠ r := hr e
      by_cases hcov_e : IsCoverable (restrict G (insert e F)) r v
          (inEdgesAt (restrict G (insert e F)) Set.univ v)
      · have hflame_ins := isFlameIn_insert_of_inEdgesAt_cover hG hr hF_flame hcov_e
        refine ⟨0, fun _ ↦ e, fun _ ↦ heF, fun i j _ ↦ Fin.ext (by omega), ⟨0, rfl⟩,
          fun m ↦ ?_⟩
        have hset : F ∪ {(fun _ : Fin 1 ↦ e) i | i ≤ m} = insert e F := by
          ext a; simp only [Set.mem_union, Set.mem_ofPred_eq, Set.mem_insert_iff]
          exact ⟨fun h ↦ h.elim Or.inr fun ⟨_, _, heq⟩ ↦ Or.inl heq.symm,
            fun h ↦ h.elim (fun hae ↦ Or.inr ⟨0, Fin.zero_le m, hae.symm⟩) Or.inl⟩
        rw [hset]; exact hflame_ins
      · obtain ⟨g, hgA', hg_cut, huT⟩ :=
          exists_good_insert_of_not_cover hr hP hF_flame hF_alm heF hcov_e
        rw [Set.mem_iUnion₂] at hgA'
        obtain ⟨f_g, hf_g_mem, hg_pf, hgF⟩ := hgA'
        have hge : g ≠ e := fun heq ↦ hg_cut.2.1 (heq ▸ huT)
        have hgt_ne : G.tgt g ≠ v := fun htv ↦ by
          have ht_f : G.tgt f_g = v := by
            rcases hf_g_mem with rfl | hfS; exacts [rfl, hfS.1.2]
          have hg_eq : g = f_g :=
            tgt_inj_on_isPath (hP.1 f_g).1 hg_pf (hP.1 f_g).2 (htv.trans ht_f.symm)
          rcases hf_g_mem with rfl | hfS
          · exact hge hg_eq
          · exact hgF (hg_eq ▸ hfS.1.1)
        have hg_flame : IsFlameIn G r (insert g F) :=
          hF_flame.insert_of_mem_inCut_maxTightIn hv hgF hg_cut
        have hg_alm : IsAlmostPRespecting G P (insert g F) := hF_alm.insert g
        have he_ins : e ∉ insert g F := fun h ↦ h.elim hge.symm heF
        let S₀ : Set E := {f ∈ inEdgesAt G F v | ¬ edgeSet (P f) ⊆ F}
        let A₀ : Set E := insert e S₀
        let S₁ : Set E := {f ∈ inEdgesAt G (insert g F) v | ¬ edgeSet (P f) ⊆ insert g F}
        let A₁ : Set E := insert e S₁
        have hS₁_sub : S₁ ⊆ S₀ := fun f ⟨⟨hf_ins, hft⟩, hnot⟩ ↦ by
          have hfg : f ≠ g := fun heq ↦ hgt_ne (heq ▸ hft)
          exact ⟨⟨hf_ins.elim (fun h ↦ (hfg h).elim) id, hft⟩,
            fun hsub ↦ hnot (hsub.trans (Set.subset_insert g F))⟩
        have hA₁_sub : A₁ ⊆ A₀ := Set.insert_subset_insert hS₁_sub
        let B₀ : Set E := ⋃ f ∈ A₀, edgeSet (P f) \ F
        let B₁ : Set E := ⋃ f ∈ A₁, edgeSet (P f) \ insert g F
        have hS₀_fin : S₀.Finite := hF_alm.subset fun _ hf ↦ ⟨hf.1.1, hf.2⟩
        have hB₀_fin : B₀.Finite :=
          (hS₀_fin.insert e).biUnion fun f _ ↦ (edgeSet_finite (P f)).sdiff
        have hB₁_sub : B₁ ⊆ B₀ \ {g} := by
          intro a ha
          obtain ⟨f, hf, ha_pf, ha_ins⟩ := Set.mem_iUnion₂.mp ha
          exact ⟨Set.mem_iUnion₂.mpr ⟨f, hA₁_sub hf, ha_pf, fun haF ↦ ha_ins (Or.inr haF)⟩,
            fun hag ↦ ha_ins (Or.inl hag)⟩
        have hgB₀ : g ∈ B₀ := Set.mem_iUnion₂.mpr ⟨f_g, hf_g_mem, hg_pf, hgF⟩
        have hB₀_le : B₀.ncard ≤ k := hk
        have hB_lt : B₁.ncard < k := by
          have h1 : B₁.ncard ≤ (B₀ \ {g}).ncard := Set.ncard_le_ncard hB₁_sub hB₀_fin.sdiff
          have h2 :=
            Set.ncard_sdiff_add_ncard_of_subset (Set.singleton_subset_iff.mpr hgB₀) hB₀_fin
          rw [Set.ncard_singleton] at h2
          omega
        obtain ⟨n', seq', hseq'_not, hseq'_inj, ⟨i₀, hi₀⟩, hseq'_flame⟩ :=
          ih B₁.ncard hB_lt (insert g F) hg_flame hg_alm e he_ins le_rfl
        refine ⟨n' + 1, Fin.cons (α := fun _ ↦ E) g seq', fun i ↦ ?_, fun i j hij ↦ ?_,
          ⟨i₀.succ, by simp [hi₀]⟩, fun m ↦ ?_⟩
        · refine Fin.cases hgF (fun j hF ↦ hseq'_not j (Set.mem_insert_of_mem g hF)) i
        · induction i using Fin.cases with
          | zero =>
            induction j using Fin.cases with
            | zero => rfl
            | succ j' =>
              have hcon : seq' j' = g := by simpa using hij.symm
              exact (hseq'_not j' (hcon ▸ Set.mem_insert _ _)).elim
          | succ i' =>
            induction j using Fin.cases with
            | zero =>
              have hcon : seq' i' = g := by simpa using hij
              exact (hseq'_not i' (hcon ▸ Set.mem_insert _ _)).elim
            | succ j' =>
              have heq' : seq' i' = seq' j' := by simpa using hij
              exact congrArg Fin.succ (hseq'_inj heq')
        · refine Fin.cases ?_ (fun m' ↦ ?_) m
          · have hset : F ∪ {Fin.cons (α := fun _ ↦ E) g seq' i | i ≤ 0} = insert g F := by
              ext a; simp only [Set.mem_union, Set.mem_ofPred_eq, Set.mem_insert_iff]
              refine ⟨fun h ↦ h.elim Or.inr ?_, fun h ↦ ?_⟩
              · rintro ⟨i, hi, rfl⟩
                rw [Fin.le_zero_iff.mp hi]; exact Or.inl rfl
              · exact h.elim (fun h ↦ Or.inr ⟨0, le_rfl, h.symm⟩) Or.inl
            rw [hset]; exact hg_flame
          · have hset : F ∪ {Fin.cons (α := fun _ ↦ E) g seq' i | i ≤ m'.succ} =
                insert g F ∪ {seq' j | j ≤ m'} := by
              ext a; simp only [Set.mem_union, Set.mem_ofPred_eq, Set.mem_insert_iff]
              constructor
              · rintro (haF | ⟨i, hi, rfl⟩)
                · exact Or.inl (Or.inr haF)
                · revert hi
                  refine Fin.cases (fun _ ↦ Or.inl (Or.inl rfl))
                    (fun j hj ↦ Or.inr ⟨j, Fin.succ_le_succ_iff.mp hj, rfl⟩) i
              · rintro ((rfl | haF) | ⟨j, hj, rfl⟩)
                · exact Or.inr ⟨0, Fin.zero_le _, rfl⟩
                · exact Or.inl haF
                · exact Or.inr ⟨j.succ, Fin.succ_le_succ_iff.mpr hj, rfl⟩
            rw [hset]; exact hseq'_flame m'
  exact fun F hF_flame hF_alm e heF ↦ hind _ F hF_flame hF_alm e heF le_rfl

end AddFinite

end Papers.arxiv_2602_01184
