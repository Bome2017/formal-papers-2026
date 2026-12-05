module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Geevarghese Philip, Erlend Raa Vågset,
   "ETH-Tight Complexity of Optimal Morse Matching on Bounded-Treewidth Complexes",
   arXiv:2603.05406, https://arxiv.org/abs/2603.05406, DOI:
   https://doi.org/10.4230/LIPIcs.SoCG.2026.85. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/


public import Papers.arxiv_2603_05406.WiPSTreewidth
import Mathlib.Tactic

/-!
# WiPS Correctness: Propositions 20, 22, 23 and Lemma 19

This module proves the full bidirectional equivalence between Directed Feedback Vertex Set on
`t.processedGraph` and two-dimensional Erasibility on `wipsComplex t base` at the root (`t.bag = ∅`)
of any valid `EdgeNiceTree V` (`00ARXIVmain.tex:634-755, 2491-2615`):

* **Proposition 20 (`\label{prop:gadget_erasibility}`, `gadget_erasibility`)**
* **Proposition 22 (`\label{PROP: Forward FVS->Erasibility}`, `forward_fvs_to_erasibility`)**
* **Proposition 23 (`\label{PROP: Backward FVS->Erasibility}`, `backward_fvs_to_erasibility`)**
* **Lemma 19 (`\label{lemma:optimal_solution_detonators}`, `optimal_solution_detonators`)**
* `exists_fvs_card_le_iff_exists_erasible_card_le`: exact root equivalence.
-/

public section

namespace Papers.arxiv_2603_05406

/-! ### Propositions 20, 22, 23 and Lemma 19 (WiPS correctness) -/

section Correctness

/-- **Proposition 20 (`\label{prop:gadget_erasibility}`, `00ARXIVmain.tex:660-666, 2491-2510`)**:
1. Deleting `detonator u` makes `triComplex (lockTri u)` erasible modulo its boundary and outgoing
   pinch circles;
2. `triComplex (fuseTri v)` is erasible modulo its boundary circle;
3. At the root (`t.bag = ∅`), for any arc `(u, v)` of `t.processedGraph`, if `deleteTwoSimplices
   (wipsComplex t base) S_del` collapses to `L` preserving `lockTri u` while removing some triangle
   of `lockTri v`, then `S_del` must contain at least one triangle of `vertexTris v`. -/
theorem gadget_erasibility {V : Type*} [DecidableEq V]
    {t : EdgeNiceTree V} (ht : t.Valid) (base : ℕ) :
    let S := wipsBuild t base
    (∀ u ∈ t.subtreeVerts,
      IsErasibleModAglet
        (Morse.PreAbstractSimplicialComplex.deleteTwoSimplices
          (triComplex (S.lockTri u)) {S.detonator u})
        ↑((S.lockBdry u).edges ∪ S.lockOutEdges u)) ∧
    (∀ v ∈ t.subtreeVerts,
      IsErasibleModAglet (triComplex (S.fuseTri v)) ↑(S.fuseBdry v).edges) ∧
    (t.bag = ∅ → ∀ u v, t.processedGraph.Adj u v →
      ∀ (S_del : Set (Finset ℕ)) (L : _root_.PreAbstractSimplicialComplex ℕ),
        _root_.PreAbstractSimplicialComplex.CollapsesTo
          (Morse.PreAbstractSimplicialComplex.deleteTwoSimplices (wipsComplex t base) S_del) L →
        (∀ τ ∈ S.lockTri u, τ ∈ L) →
        (∃ τ ∈ S.lockTri v, τ ∉ L) →
        ∃ τ ∈ S.vertexTris v, τ ∈ S_del) := by
  dsimp only
  set S := wipsBuild t base
  have hinv := wipsBuild_invariant ht base
  refine ⟨fun u hu => ?_, fun v hv => ?_, fun hbag u v hadj S_del L hcol hkeepU ⟨τ₀, hτ₀,
    hnotL⟩ => ?_⟩
  · have hL3 : ∀ τ ∈ S.lockTri u, τ.card = 3 := fun τ hτ =>
      (hinv.tri_bounds u τ (Finset.mem_union_left _ hτ)).1
    have hK2 := isTwoDim_triComplex hL3
    have hdel2 : Morse.PreAbstractSimplicialComplex.IsTwoDim
        (Morse.PreAbstractSimplicialComplex.deleteTwoSimplices
          (triComplex (S.lockTri u)) {S.detonator u}) :=
      hK2.mono (Morse.PreAbstractSimplicialComplex.deleteTwoSimplices_le _ {S.detonator u})
    refine (hinv.lock_peel_erase u hu (S.detonator u) (hinv.detonator_mem u hu)).isErasibleModAglet
      hdel2 fun σ => ?_
    rw [Morse.PreAbstractSimplicialComplex.mem_deleteTwoSimplices_of_isTwoDim hK2,
      Finset.mem_erase, Set.mem_singleton_iff]
    constructor
    · rintro ⟨⟨hσK, hnot⟩, hσ3⟩
      exact ⟨fun heq => hnot ⟨hσ3, heq⟩, (mem_triComplex_card_three_iff hL3).mp ⟨hσK, hσ3⟩⟩
    · rintro ⟨hne, hσL⟩
      obtain ⟨hσK, hσ3⟩ := (mem_triComplex_card_three_iff hL3).mpr hσL
      exact ⟨⟨hσK, fun ⟨_, heq⟩ => hne heq⟩, hσ3⟩
  · have hF3 : ∀ τ ∈ S.fuseTri v, τ.card = 3 := fun τ hτ =>
      (hinv.tri_bounds v τ (Finset.mem_union_right _ hτ)).1
    exact (hinv.fuse_peel_bdry v hv).isErasibleModAglet (isTwoDim_triComplex hF3)
      fun σ => mem_triComplex_card_three_iff hF3
  · by_contra hno
    push Not at hno
    obtain ⟨hu_sub, hv_sub, hne_uv⟩ := ht.adj_mem_subtreeVerts hadj
    obtain ⟨hsub_cyl, _, _, hpin_cov, hfb_cov, hcyl_core⟩ := hinv.edgeCyl_props u v hadj
    have hbd_v : S.lockBdry v = S.fuseBdry v :=
      hinv.bdry_eq_forgotten v hv_sub (by rw [hbag]; exact Finset.notMem_empty v)
    let K' := Morse.PreAbstractSimplicialComplex.deleteTwoSimplices (wipsComplex t base) S_del
    have hK2 : Morse.PreAbstractSimplicialComplex.IsTwoDim (wipsComplex t base) :=
      isTwoDim_wipsComplex ht base
    have hK'2 : Morse.PreAbstractSimplicialComplex.IsTwoDim K' :=
      hK2.mono (Morse.PreAbstractSimplicialComplex.deleteTwoSimplices_le _ _)
    let Zv : Finset (Finset ℕ) := S.edgeCyl u v ∪ S.lockTri v
    have hZv_K' : ∀ τ ∈ Zv, τ ∈ K' ∧ τ.card = 3 := by
      intro τ hτ
      have hτv : τ ∈ S.vertexTris v := by
        rcases Finset.mem_union.mp hτ with hcyl | hL
        · exact Finset.mem_union_right _ (hsub_cyl hcyl)
        · exact Finset.mem_union_left _ hL
      have hτT : τ ∈ S.allTris t.subtreeVerts := Finset.mem_biUnion.mpr ⟨v, hv_sub, hτv⟩
      have hτ3 : τ.card = 3 := (hinv.tri_bounds v τ hτv).1
      refine ⟨(Morse.PreAbstractSimplicialComplex.mem_deleteTwoSimplices_of_isTwoDim hK2).mpr
        ⟨(mem_triComplex_card_three_iff (fun _ h => (allTris_bounds hinv h).1)).mpr hτT |>.1,
          fun ⟨_, hS⟩ => hno τ hτv hS⟩, hτ3⟩
    have hstep : ∀ ⦃A B : _root_.PreAbstractSimplicialComplex ℕ⦄,
        _root_.PreAbstractSimplicialComplex.ElementaryCollapsesTo A B →
        (L ≤ B) → (Morse.PreAbstractSimplicialComplex.IsTwoDim A ∧ ∀ τ ∈ Zv, τ ∈ A) →
        (Morse.PreAbstractSimplicialComplex.IsTwoDim B ∧ ∀ τ ∈ Zv, τ ∈ B) := by
      intro A B hAB hLB ⟨hA2, hZA⟩
      obtain ⟨σ, τ₁, hfree, hcov, hmemB⟩ := hAB.exists_pair
      refine ⟨hA2.mono hAB.le, fun τ hτZ => ?_⟩
      have hτA : τ ∈ A := hZA τ hτZ
      have hτ3 : τ.card = 3 := (hZv_K' τ hτZ).2
      rw [hmemB]
      refine ⟨hτA, fun h1 => ?_, fun h2 => ?_⟩
      · subst h1
        have hlt := Finset.card_lt_card hfree.lower_ssubset_upper
        have hle := hA2 τ₁ hfree.upper_mem; omega
      · subst h2
        obtain ⟨a, hmem_a, haσ⟩ := Finset.exists_of_ssubset hcov.lt
        have her : τ.erase a = σ :=
          (hcov.eq_or_eq (Finset.subset_erase.mpr ⟨hcov.lt.le, haσ⟩)
            (Finset.erase_subset a τ)).resolve_right (Finset.erase_ssubset hmem_a).ne
        have hother : ∃ τ' ∈ A, τ' ≠ τ ∧ σ ⊂ τ' := by
          rcases Finset.mem_union.mp hτZ with hcyl | hL
          · rcases hcyl_core τ hcyl a hmem_a with heB | ⟨τ', hτ', hne, hss⟩
            · rw [her] at heB
              rcases Finset.mem_union.mp heB with heP | heF
              · obtain ⟨τ', hτ'U, hss⟩ := hpin_cov σ heP
                have hτ'A : τ' ∈ A := hAB.le (hLB (hkeepU τ' hτ'U))
                refine ⟨τ', hτ'A, fun heq => Finset.disjoint_left.mp
                  (hinv.pieces_disj.2 u v hne_uv)
                  (Finset.mem_union_left _ hτ'U) (heq ▸ Finset.mem_union_right _ (hsub_cyl hcyl)),
                  hss⟩
              · rw [← hbd_v] at heF
                obtain ⟨τ', hτ'L, hss⟩ := (hinv.lock_twoCore v hv_sub).2 σ heF
                refine ⟨τ', hZA τ' (Finset.mem_union_right _ hτ'L), fun heq =>
                  Finset.disjoint_left.mp (hinv.pieces_disj.1 v) hτ'L (heq ▸ hsub_cyl hcyl), hss⟩
            · rw [her] at hss
              exact ⟨τ', hZA τ' (Finset.mem_union_left _ hτ'), hne, hss⟩
          · rcases (hinv.lock_twoCore v hv_sub).1 τ hL a hmem_a with heB | ⟨τ', hτ', hne, hss⟩
            · rw [her, hbd_v] at heB
              obtain ⟨τ', hτ'C, hss⟩ := hfb_cov σ heB
              refine ⟨τ', hZA τ' (Finset.mem_union_left _ hτ'C), fun heq =>
                Finset.disjoint_left.mp (hinv.pieces_disj.1 v) (heq ▸ hL) (hsub_cyl hτ'C), hss⟩
            · rw [her] at hss
              exact ⟨τ', hZA τ' (Finset.mem_union_right _ hτ'), hne, hss⟩
        obtain ⟨τ', hτ'A, hne, hss⟩ := hother
        rcases hfree.eq_lower_or_eq_upper hτ'A hss.subset with rfl | rfl
        · exact hss.ne rfl
        · exact hne rfl
    have hpres : ∀ {A B : _root_.PreAbstractSimplicialComplex ℕ},
        _root_.PreAbstractSimplicialComplex.CollapsesTo A B → L ≤ B →
        (Morse.PreAbstractSimplicialComplex.IsTwoDim A ∧ ∀ τ ∈ Zv, τ ∈ A) →
        (Morse.PreAbstractSimplicialComplex.IsTwoDim B ∧ ∀ τ ∈ Zv, τ ∈ B) := by
      intro A B hAB
      refine _root_.PreAbstractSimplicialComplex.CollapsesTo.trans_induction_on hAB
        (fun _ _ h => h) (fun h1 hLB h => hstep h1 hLB h) ?_
      intro A C B hAC hCB ihAC ihCB hLB hA
      exact ihCB hLB (ihAC (hLB.trans hCB.le) hA)
    have hZL := hpres hcol le_rfl ⟨hK'2, fun τ hτ => (hZv_K' τ hτ).1⟩
    exact hnotL (hZL.2 τ₀ (Finset.mem_union_right _ hτ₀))

/-- **Proposition 22 (`\label{PROP: Forward FVS->Erasibility}`, `00ARXIVmain.tex:730-740,
2536-2565`)**: every feedback vertex set `J` of `t.processedGraph` yields erasibility of
`wipsComplex t base` after deleting the detonators `{detonator u | u ∈ J ∩ t.subtreeVerts}`
(at most `J.card` triangles). -/
theorem forward_fvs_to_erasibility {V : Type*} [DecidableEq V]
    {t : EdgeNiceTree V} (ht : t.Valid) (hbag : t.bag = ∅) (base : ℕ)
    {J : Finset V} (hJ : IsFeedbackVertexSet t.processedGraph (J : Set V)) :
    let S := wipsBuild t base
    let S_det := (J ∩ t.subtreeVerts).image S.detonator
    (∀ τ ∈ S_det, τ ∈ wipsComplex t base ∧ τ.card = 3) ∧
    S_det.card ≤ J.card ∧
    Morse.PreAbstractSimplicialComplex.IsErasible
      (Morse.PreAbstractSimplicialComplex.deleteTwoSimplices
        (wipsComplex t base) (S_det : Set (Finset ℕ))) := by
  classical
  dsimp only
  set S := wipsBuild t base
  set J₀ := J ∩ t.subtreeVerts
  set S_det := J₀.image S.detonator
  have hinv := wipsBuild_invariant ht base
  have hT3 : ∀ τ ∈ S.allTris t.subtreeVerts, τ.card = 3 := fun _ hτ => (allTris_bounds hinv hτ).1
  refine ⟨fun τ hτ => ?_, Finset.card_image_le.trans (Finset.card_le_card Finset.inter_subset_left),
    ?_⟩
  · obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hτ
    have hu_sub : u ∈ t.subtreeVerts := (Finset.mem_inter.mp hu).2
    have hmemT : S.detonator u ∈ S.allTris t.subtreeVerts :=
      Finset.mem_biUnion.mpr ⟨u, hu_sub, Finset.mem_union_left _ (hinv.detonator_mem u hu_sub)⟩
    exact (mem_triComplex_card_three_iff hT3).mpr hmemT
  · refine PeelsTo.isErasible_deleteTwoSimplices hT3 S_det ?_
    let L_det := J₀.biUnion fun u => (S.lockTri u).erase (S.detonator u)
    let R_all := (t.subtreeVerts \ J₀).biUnion S.vertexTris
    let F_det := J₀.biUnion S.fuseTri
    have hsdiff_eq : S.allTris t.subtreeVerts \ S_det = L_det ∪ (R_all ∪ F_det) := by
      ext τ
      simp only [Finset.mem_sdiff, WipsState.allTris_eq_biUnion, Finset.mem_biUnion, S_det,
        Finset.mem_image, Finset.mem_union, L_det, R_all, F_det, Finset.mem_erase,
        WipsState.vertexTris_eq]
      constructor
      · rintro ⟨⟨w, hw, hL | hF⟩, hnot⟩
        · by_cases hwJ : w ∈ J₀
          · refine Or.inl ⟨w, hwJ, ?_, hL⟩
            intro heq; exact hnot ⟨w, hwJ, heq.symm⟩
          · exact Or.inr (Or.inl ⟨w, ⟨hw, hwJ⟩, Or.inl hL⟩)
        · by_cases hwJ : w ∈ J₀
          · exact Or.inr (Or.inr ⟨w, hwJ, hF⟩)
          · exact Or.inr (Or.inl ⟨w, ⟨hw, hwJ⟩, Or.inr hF⟩)
      · rintro (⟨u, hu, hne, hL⟩ | ⟨w, ⟨hw_sub, hw_nJ⟩, hτw⟩ | ⟨u, hu, hF⟩)
        · have hu_sub := (Finset.mem_inter.mp hu).2
          refine ⟨⟨u, hu_sub, Or.inl hL⟩, ?_⟩
          rintro ⟨v, hv, heq⟩
          by_cases huv : v = u
          · subst v; exact hne heq.symm
          · exact Finset.disjoint_left.mp (hinv.pieces_disj.2 v u huv)
              (Finset.mem_union_left _ (hinv.detonator_mem v (Finset.mem_inter.mp hv).2))
              (heq ▸ Finset.mem_union_left _ hL)
        · refine ⟨⟨w, hw_sub, hτw⟩, ?_⟩
          rintro ⟨v, hv, heq⟩
          have hvw : v ≠ w := fun h => hw_nJ (h ▸ hv)
          exact Finset.disjoint_left.mp (hinv.pieces_disj.2 v w hvw)
            (Finset.mem_union_left _ (hinv.detonator_mem v (Finset.mem_inter.mp hv).2))
            (heq ▸ Finset.mem_union.mpr hτw)
        · have hu_sub := (Finset.mem_inter.mp hu).2
          refine ⟨⟨u, hu_sub, Or.inr hF⟩, ?_⟩
          rintro ⟨v, hv, heq⟩
          by_cases huv : v = u
          · subst v
            exact Finset.disjoint_left.mp (hinv.pieces_disj.1 u)
              (hinv.detonator_mem u hu_sub) (heq ▸ hF)
          · exact Finset.disjoint_left.mp (hinv.pieces_disj.2 v u huv)
              (Finset.mem_union_left _ (hinv.detonator_mem v (Finset.mem_inter.mp hv).2))
              (heq ▸ Finset.mem_union_right _ hF)
    rw [hsdiff_eq]
    -- Phase 1: peel all detonated locks `L_det`.
    have hphase1 : ∀ A : Finset V, A ⊆ J₀ →
        PeelsTo (∅ : Set (Finset ℕ))
          (A.biUnion (fun u => (S.lockTri u).erase (S.detonator u)) ∪ (R_all ∪ F_det))
          (R_all ∪ F_det) := by
      intro A
      induction A using Finset.induction_on with
      | empty => intro _; simp only [Finset.biUnion_empty, Finset.empty_union]; exact .refl _
      | @insert u A' hu_not ih =>
        intro hsub
        have huJ₀ : u ∈ J₀ := hsub (Finset.mem_insert_self u A')
        have hu_sub : u ∈ t.subtreeVerts := (Finset.mem_inter.mp huJ₀).2
        rw [Finset.biUnion_insert, Finset.union_assoc]
        have hp_u := hinv.lock_peel_erase u hu_sub (S.detonator u) (hinv.detonator_mem u hu_sub)
        have hstep1 : PeelsTo (∅ : Set (Finset ℕ))
            ((S.lockTri u).erase (S.detonator u) ∪
              (A'.biUnion (fun w => (S.lockTri w).erase (S.detonator w)) ∪ (R_all ∪ F_det)))
            (A'.biUnion (fun w => (S.lockTri w).erase (S.detonator w)) ∪ (R_all ∪ F_det)) := by
          refine (hp_u.peel_union_left _ fun τ₁ hτ₁ τ₂ hτ₂ e he2 he₁ he₂ => ?_).mono_aglet
            (Set.empty_subset _)
          have hτ₁L : τ₁ ∈ S.lockTri u := Finset.erase_subset _ _ hτ₁
          obtain ⟨z₀, hz₀⟩ := Finset.card_pos.mp (show 0 < e.card by omega)
          have hz₁ : z₀ ∈ S.lockVerts u :=
            Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨τ₁, hτ₁L, he₁ hz₀⟩)
          have hτ₂_cls : (∃ w ∈ t.subtreeVerts, w ≠ u ∧ τ₂ ∈ S.lockTri w) ∨
              (∃ w ∈ t.subtreeVerts, τ₂ ∈ S.fuseTri w) := by
            simp only [Finset.mem_union, Finset.mem_biUnion, R_all, F_det,
              WipsState.vertexTris_eq] at hτ₂
            rcases hτ₂ with ⟨w, hwA', hτ₂'⟩ | ⟨w, hwR, hL | hF⟩ | ⟨w, hwJ, hF⟩
            · have hwJ₀ : w ∈ J₀ := hsub (Finset.mem_insert_of_mem hwA')
              exact Or.inl ⟨w, (Finset.mem_inter.mp hwJ₀).2, fun h => hu_not (h ▸ hwA'),
                Finset.erase_subset _ _ hτ₂'⟩
            · obtain ⟨hw_sub, hw_nJ⟩ := Finset.mem_sdiff.mp hwR
              exact Or.inl ⟨w, hw_sub, fun h => hw_nJ (h ▸ huJ₀), hL⟩
            · exact Or.inr ⟨w, (Finset.mem_sdiff.mp hwR).1, hF⟩
            · exact Or.inr ⟨w, (Finset.mem_inter.mp hwJ).2, hF⟩
          rcases hτ₂_cls with ⟨w, hw_sub, hne, hτ₂L⟩ | ⟨w, _, hτ₂F⟩
          · exact (Finset.disjoint_left.mp (hinv.lockVerts_disj u hu_sub w hw_sub hne.symm) hz₁
              (Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨τ₂, hτ₂L, he₂ hz₀⟩))).elim
          · rcases hinv.lock_fuse_shared u w τ₁ hτ₁L τ₂ hτ₂F e he2 he₁ he₂ with
              ⟨rfl, _, heB⟩ | ⟨_, P, _, hp_out, heP⟩
            · exact Finset.mem_coe.mpr (Finset.mem_union_left _ heB)
            · exact Finset.mem_coe.mpr (Finset.mem_union_right _
                (Finset.mem_biUnion.mpr ⟨P, hp_out, heP⟩))
        exact hstep1.trans (ih (fun x hx => hsub (Finset.mem_insert_of_mem hx)))
    -- Phase 2: topologically peel remaining vertices `Rem ⊆ t.subtreeVerts \ J₀`.
    have hphase2 : ∀ (n : ℕ) (Rem : Finset V), Rem.card = n → Rem ⊆ t.subtreeVerts \ J₀ →
        PeelsTo (∅ : Set (Finset ℕ)) (Rem.biUnion S.vertexTris ∪ F_det) F_det := by
      intro n
      induction n with
      | zero =>
        intro Rem hcard _
        rw [Finset.card_eq_zero.mp hcard]
        simp only [Finset.biUnion_empty, Finset.empty_union]
        exact .refl _
      | succ n ih =>
        intro Rem hcard hsub
        have hne_Rem : Rem.Nonempty := Finset.card_pos.mp (by omega)
        have hnotJ : ∀ x ∈ Rem, x ∉ J := fun x hx hxJ =>
          (Finset.mem_sdiff.mp (hsub hx)).2
            (Finset.mem_inter.mpr ⟨hxJ, (Finset.mem_sdiff.mp (hsub hx)).1⟩)
        let anc (v : V) : Finset V := Rem.filter fun u =>
          ∃ hu : u ∉ J, ∃ hv : v ∉ J,
            Relation.TransGen (t.processedGraph.induce (J : Set V)ᶜ).Adj ⟨u, hu⟩ ⟨v, hv⟩
        obtain ⟨v₀, hv₀, hmin⟩ := Finset.exists_min_image Rem (fun v => (anc v).card) hne_Rem
        have hno_in : ∀ u ∈ Rem, ¬ t.processedGraph.Adj u v₀ := by
          intro u hu hadj
          have hss : anc u ⊂ anc v₀ := by
            rw [Finset.ssubset_iff_subset_ne]
            refine ⟨fun x hx => ?_, fun heq => ?_⟩
            · obtain ⟨hxR, hxJ, huJ, htr⟩ := Finset.mem_filter.mp hx
              exact Finset.mem_filter.mpr
                ⟨hxR, hxJ, hnotJ v₀ hv₀, htr.tail (Digraph.induce_adj.mpr hadj)⟩
            · have hu_in : u ∈ anc v₀ := Finset.mem_filter.mpr
                ⟨hu, hnotJ u hu, hnotJ v₀ hv₀, .single (Digraph.induce_adj.mpr hadj)⟩
              rw [← heq] at hu_in
              obtain ⟨_, huJ, huJ', htr⟩ := Finset.mem_filter.mp hu_in
              exact hJ ⟨u, huJ⟩ htr
          have hlt := Finset.card_lt_card hss
          have hle := hmin u hu
          omega
        have hv₀_sub : v₀ ∈ t.subtreeVerts := (Finset.mem_sdiff.mp (hsub hv₀)).1
        have hv₀_nJ₀ : v₀ ∉ J₀ := (Finset.mem_sdiff.mp (hsub hv₀)).2
        have hbd_v₀ : S.lockBdry v₀ = S.fuseBdry v₀ :=
          hinv.bdry_eq_forgotten v₀ hv₀_sub (by rw [hbag]; exact Finset.notMem_empty v₀)
        let Rem' := Rem.erase v₀
        have hsplit : Rem.biUnion S.vertexTris ∪ F_det =
            S.fuseTri v₀ ∪ (S.lockTri v₀ ∪ (Rem'.biUnion S.vertexTris ∪ F_det)) := by
          have hins : insert v₀ Rem' = Rem := Finset.insert_erase hv₀
          conv_lhs => rw [← hins, Finset.biUnion_insert]
          rw [WipsState.vertexTris_eq]
          rw [Finset.union_comm (S.lockTri v₀) (S.fuseTri v₀), Finset.union_assoc,
            Finset.union_assoc]
        rw [hsplit]
        have hpeel_F : PeelsTo (∅ : Set (Finset ℕ))
            (S.fuseTri v₀ ∪ (S.lockTri v₀ ∪ (Rem'.biUnion S.vertexTris ∪ F_det)))
            (S.lockTri v₀ ∪ (Rem'.biUnion S.vertexTris ∪ F_det)) := by
          refine ((hinv.fuse_peel_bdry v₀ hv₀_sub).peel_union_left _
            fun τ₁ hτ₁ τ₂ hτ₂ e he2 he₁ he₂ => ?_).mono_aglet (Set.empty_subset _)
          obtain ⟨z₀, hz₀⟩ := Finset.card_pos.mp (show 0 < e.card by omega)
          have hz₁ : z₀ ∈ S.fuseVerts v₀ :=
            Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨τ₁, hτ₁, he₁ hz₀⟩)
          have hτ₂_cls : (∃ w ∈ Rem, τ₂ ∈ S.lockTri w) ∨
              (∃ w ∈ t.subtreeVerts, w ≠ v₀ ∧ τ₂ ∈ S.fuseTri w) := by
            simp only [Finset.mem_union, Finset.mem_biUnion, F_det, WipsState.vertexTris_eq] at hτ₂
            rcases hτ₂ with hLv₀ | ⟨w, hwR', hL | hF⟩ | ⟨w, hwJ, hF⟩
            · exact Or.inl ⟨v₀, hv₀, hLv₀⟩
            · exact Or.inl ⟨w, Finset.mem_of_mem_erase hwR', hL⟩
            · exact Or.inr ⟨w, (Finset.mem_sdiff.mp (hsub (Finset.mem_of_mem_erase hwR'))).1,
                (Finset.mem_erase.mp hwR').1, hF⟩
            · exact Or.inr ⟨w, (Finset.mem_inter.mp hwJ).2, fun h => hv₀_nJ₀ (h ▸ hwJ), hF⟩
          rcases hτ₂_cls with ⟨w, hwR, hτ₂L⟩ | ⟨w, hw_sub, hne, hτ₂F⟩
          · rcases hinv.lock_fuse_shared w v₀ τ₂ hτ₂L τ₁ hτ₁ e he2 he₂ he₁ with
              ⟨rfl, _, heB⟩ | ⟨_, P, hp_in, _, _⟩
            · rw [hbd_v₀] at heB; exact Finset.mem_coe.mpr heB
            · exact (hno_in w hwR (hinv.inPins_valid v₀ (w, P) hp_in).1).elim
          · exact (Finset.disjoint_left.mp (hinv.fuseVerts_disj v₀ hv₀_sub w hw_sub hne.symm) hz₁
              (Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨τ₂, hτ₂F, he₂ hz₀⟩))).elim
        have hpeel_L : PeelsTo (∅ : Set (Finset ℕ))
            (S.lockTri v₀ ∪ (Rem'.biUnion S.vertexTris ∪ F_det))
            (Rem'.biUnion S.vertexTris ∪ F_det) := by
          refine ((hinv.lock_peel_bdry v₀ hv₀_sub).peel_union_left _
            fun τ₁ hτ₁ τ₂ hτ₂ e he2 he₁ he₂ => ?_).mono_aglet (Set.empty_subset _)
          obtain ⟨z₀, hz₀⟩ := Finset.card_pos.mp (show 0 < e.card by omega)
          have hz₁ : z₀ ∈ S.lockVerts v₀ :=
            Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨τ₁, hτ₁, he₁ hz₀⟩)
          have hτ₂_cls : (∃ w ∈ t.subtreeVerts, w ≠ v₀ ∧ τ₂ ∈ S.lockTri w) ∨
              (∃ w ∈ t.subtreeVerts, w ≠ v₀ ∧ τ₂ ∈ S.fuseTri w) := by
            simp only [Finset.mem_union, Finset.mem_biUnion, F_det, WipsState.vertexTris_eq] at hτ₂
            rcases hτ₂ with ⟨w, hwR', hL | hF⟩ | ⟨w, hwJ, hF⟩
            · exact Or.inl ⟨w, (Finset.mem_sdiff.mp (hsub (Finset.mem_of_mem_erase hwR'))).1,
                (Finset.mem_erase.mp hwR').1, hL⟩
            · exact Or.inr ⟨w, (Finset.mem_sdiff.mp (hsub (Finset.mem_of_mem_erase hwR'))).1,
                (Finset.mem_erase.mp hwR').1, hF⟩
            · exact Or.inr ⟨w, (Finset.mem_inter.mp hwJ).2, fun h => hv₀_nJ₀ (h ▸ hwJ), hF⟩
          rcases hτ₂_cls with ⟨w, hw_sub, hne, hτ₂L⟩ | ⟨w, _, hne, hτ₂F⟩
          · exact (Finset.disjoint_left.mp (hinv.lockVerts_disj v₀ hv₀_sub w hw_sub hne.symm) hz₁
              (Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨τ₂, hτ₂L, he₂ hz₀⟩))).elim
          · rcases hinv.lock_fuse_shared v₀ w τ₁ hτ₁ τ₂ hτ₂F e he2 he₁ he₂ with
              ⟨rfl, _, _⟩ | ⟨_, P, _, hp_out, heP⟩
            · exact (hne rfl).elim
            · exact Finset.mem_coe.mpr (Finset.mem_biUnion.mpr ⟨P, hp_out, heP⟩)
        have hcard' : Rem'.card = n := by rw [Finset.card_erase_of_mem hv₀, hcard]; omega
        exact hpeel_F.trans (hpeel_L.trans
          (ih Rem' hcard' (fun x hx => hsub (Finset.mem_of_mem_erase hx))))
    -- Phase 3: peel all remaining fuses `F_det` (pairwise vertex-disjoint).
    have hphase3 : ∀ A : Finset V, A ⊆ J₀ →
        PeelsTo (∅ : Set (Finset ℕ)) (A.biUnion S.fuseTri) ∅ := by
      intro A
      induction A using Finset.induction_on with
      | empty => intro _; simp only [Finset.biUnion_empty]; exact .refl _
      | @insert u A' hu_not ih =>
        intro hsub
        have hu_sub : u ∈ t.subtreeVerts :=
          (Finset.mem_inter.mp (hsub (Finset.mem_insert_self u A'))).2
        rw [Finset.biUnion_insert]
        have hstep3 : PeelsTo (∅ : Set (Finset ℕ))
            (S.fuseTri u ∪ A'.biUnion S.fuseTri) (A'.biUnion S.fuseTri) := by
          refine ((hinv.fuse_peel_bdry u hu_sub).peel_union_left _
            fun τ₁ hτ₁ τ₂ hτ₂ e he2 he₁ he₂ => ?_).mono_aglet (Set.empty_subset _)
          obtain ⟨z₀, hz₀⟩ := Finset.card_pos.mp (show 0 < e.card by omega)
          obtain ⟨w, hwA', hτ₂F⟩ := Finset.mem_biUnion.mp hτ₂
          have hw_sub := (Finset.mem_inter.mp (hsub (Finset.mem_insert_of_mem hwA'))).2
          have hne : u ≠ w := fun h => hu_not (h ▸ hwA')
          exact (Finset.disjoint_left.mp (hinv.fuseVerts_disj u hu_sub w hw_sub hne)
            (Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨τ₁, hτ₁, he₁ hz₀⟩))
            (Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨τ₂, hτ₂F, he₂ hz₀⟩))).elim
        exact hstep3.trans (ih (fun x hx => hsub (Finset.mem_insert_of_mem hx)))
    exact (hphase1 J₀ Finset.Subset.rfl).trans
      ((hphase2 (t.subtreeVerts \ J₀).card (t.subtreeVerts \ J₀) rfl Finset.Subset.rfl).trans
        (hphase3 J₀ Finset.Subset.rfl))

/-- **Proposition 23 (`\label{PROP: Backward FVS->Erasibility}`, `00ARXIVmain.tex:742-754,
2566-2615`)**: if deleting `S_del` makes `wipsComplex t base` erasible at the root (`t.bag = ∅`),
then the vertices whose gadgets intersect `S_del` form a feedback vertex set of `t.processedGraph`.
-/
theorem backward_fvs_to_erasibility {V : Type*} [DecidableEq V]
    {t : EdgeNiceTree V} (ht : t.Valid) (hbag : t.bag = ∅) (base : ℕ)
    {S_del : Set (Finset ℕ)}
    (her : Morse.PreAbstractSimplicialComplex.IsErasible
      (Morse.PreAbstractSimplicialComplex.deleteTwoSimplices (wipsComplex t base) S_del)) :
    IsFeedbackVertexSet t.processedGraph
      {u : V | u ∈ t.subtreeVerts ∧ ∃ τ ∈ (wipsBuild t base).vertexTris u, τ ∈ S_del} := by
  set S := wipsBuild t base
  set J : Set V := {u : V | u ∈ t.subtreeVerts ∧ ∃ τ ∈ S.vertexTris u, τ ∈ S_del}
  have hinv := wipsBuild_invariant ht base
  have hK2 : Morse.PreAbstractSimplicialComplex.IsTwoDim (wipsComplex t base) :=
    isTwoDim_wipsComplex ht base
  have hK'2 : Morse.PreAbstractSimplicialComplex.IsTwoDim
      (Morse.PreAbstractSimplicialComplex.deleteTwoSimplices (wipsComplex t base) S_del) :=
    hK2.mono (Morse.PreAbstractSimplicialComplex.deleteTwoSimplices_le _ _)
  intro v₀ hcyc
  let C : Set V := {u | ∃ hu : u ∉ J,
    Relation.TransGen (t.processedGraph.induce Jᶜ).Adj v₀ ⟨u, hu⟩ ∧
    Relation.ReflTransGen (t.processedGraph.induce Jᶜ).Adj ⟨u, hu⟩ v₀}
  have hv₀C : v₀.1 ∈ C := ⟨v₀.2, hcyc, .refl⟩
  have hC_pred : ∀ u ∈ C, ∃ p ∈ C, t.processedGraph.Adj p u := by
    rintro u ⟨hu, htr, hrt⟩
    cases htr with
    | single hadj => exact ⟨v₀.1, hv₀C, Digraph.induce_adj.mp hadj⟩
    | tail h1 h2 =>
      rename_i b
      exact ⟨b.1, ⟨b.2, h1, .head h2 hrt⟩, Digraph.induce_adj.mp h2⟩
  have hC_sub : ∀ u ∈ C, u ∈ t.subtreeVerts ∧ ∀ τ ∈ S.vertexTris u, τ ∉ S_del := by
    intro u huC
    obtain ⟨p, _, hadj⟩ := hC_pred u huC
    have hu_sub : u ∈ t.subtreeVerts := (ht.adj_mem_subtreeVerts hadj).2.1
    exact ⟨hu_sub, fun τ hτ hS => huC.1 ⟨hu_sub, τ, hτ, hS⟩⟩
  let Z : Set (Finset ℕ) :=
    {τ | (∃ u ∈ C, τ ∈ S.lockTri u) ∨
      (∃ p ∈ C, ∃ q ∈ C, t.processedGraph.Adj p q ∧ τ ∈ S.edgeCyl p q)}
  have hZne : Z.Nonempty :=
    ⟨S.detonator v₀.1, Or.inl ⟨v₀.1, hv₀C, hinv.detonator_mem v₀.1 (hC_sub v₀.1 hv₀C).1⟩⟩
  have hZK' : ∀ τ ∈ Z,
      τ ∈ Morse.PreAbstractSimplicialComplex.deleteTwoSimplices (wipsComplex t base) S_del ∧
      τ.card = 3 := by
    rintro τ (⟨u, huC, hL⟩ | ⟨p, _, q, hqC, hadj, hcyl⟩)
    · obtain ⟨hu_sub, hno⟩ := hC_sub u huC
      have hτv : τ ∈ S.vertexTris u := Finset.mem_union_left _ hL
      have hτT : τ ∈ S.allTris t.subtreeVerts := Finset.mem_biUnion.mpr ⟨u, hu_sub, hτv⟩
      have hτ3 : τ.card = 3 := (hinv.tri_bounds u τ hτv).1
      exact ⟨(Morse.PreAbstractSimplicialComplex.mem_deleteTwoSimplices_of_isTwoDim hK2).mpr
        ⟨(mem_triComplex_card_three_iff (fun _ h => (allTris_bounds hinv h).1)).mpr hτT |>.1,
          fun ⟨_, hS⟩ => hno τ hτv hS⟩, hτ3⟩
    · obtain ⟨hq_sub, hno⟩ := hC_sub q hqC
      have hsub_cyl := (hinv.edgeCyl_props p q hadj).1
      have hτv : τ ∈ S.vertexTris q := Finset.mem_union_right _ (hsub_cyl hcyl)
      have hτT : τ ∈ S.allTris t.subtreeVerts := Finset.mem_biUnion.mpr ⟨q, hq_sub, hτv⟩
      have hτ3 : τ.card = 3 := (hinv.tri_bounds q τ hτv).1
      exact ⟨(Morse.PreAbstractSimplicialComplex.mem_deleteTwoSimplices_of_isTwoDim hK2).mpr
        ⟨(mem_triComplex_card_three_iff (fun _ h => (allTris_bounds hinv h).1)).mpr hτT |>.1,
          fun ⟨_, hS⟩ => hno τ hτv hS⟩, hτ3⟩
  have hZcore : ∀ τ ∈ Z, ∀ x ∈ τ, ∃ τ' ∈ Z, τ' ≠ τ ∧ τ.erase x ⊂ τ' := by
    rintro τ (⟨u, huC, hL⟩ | ⟨p, hpC, q, hqC, hadj, hcyl⟩) x hx
    · obtain ⟨hu_sub, _⟩ := hC_sub u huC
      rcases (hinv.lock_twoCore u hu_sub).1 τ hL x hx with heB | ⟨τ', hτ', hne, hss⟩
      · obtain ⟨p, hpC, hadj⟩ := hC_pred u huC
        have hbd_u : S.lockBdry u = S.fuseBdry u :=
          hinv.bdry_eq_forgotten u hu_sub (by rw [hbag]; exact Finset.notMem_empty u)
        rw [hbd_u] at heB
        obtain ⟨hsub_cyl, _, _, _, hfb_cov, _⟩ := hinv.edgeCyl_props p u hadj
        obtain ⟨τ', hτ'C, hss⟩ := hfb_cov (τ.erase x) heB
        exact ⟨τ', Or.inr ⟨p, hpC, u, huC, hadj, hτ'C⟩, fun heq =>
          Finset.disjoint_left.mp (hinv.pieces_disj.1 u) (heq ▸ hL) (hsub_cyl hτ'C), hss⟩
      · exact ⟨τ', Or.inl ⟨u, huC, hτ'⟩, hne, hss⟩
    · obtain ⟨hsub_cyl, _, _, hpin_cov, _, hcyl_core⟩ := hinv.edgeCyl_props p q hadj
      obtain ⟨_, hq_sub, hne_pq⟩ := ht.adj_mem_subtreeVerts hadj
      rcases hcyl_core τ hcyl x hx with heB | ⟨τ', hτ', hne, hss⟩
      · rcases Finset.mem_union.mp heB with heP | heF
        · obtain ⟨τ', hτ'L, hss⟩ := hpin_cov (τ.erase x) heP
          exact ⟨τ', Or.inl ⟨p, hpC, hτ'L⟩, fun heq =>
            Finset.disjoint_left.mp (hinv.pieces_disj.2 p q hne_pq)
              (Finset.mem_union_left _ hτ'L) (heq ▸ Finset.mem_union_right _ (hsub_cyl hcyl)), hss⟩
        · have hbd_q : S.lockBdry q = S.fuseBdry q :=
            hinv.bdry_eq_forgotten q hq_sub (by rw [hbag]; exact Finset.notMem_empty q)
          rw [← hbd_q] at heF
          obtain ⟨τ', hτ'L, hss⟩ := (hinv.lock_twoCore q hq_sub).2 (τ.erase x) heF
          exact ⟨τ', Or.inl ⟨q, hqC, hτ'L⟩, fun heq =>
            Finset.disjoint_left.mp (hinv.pieces_disj.1 q) hτ'L (heq ▸ hsub_cyl hcyl), hss⟩
      · exact ⟨τ', Or.inr ⟨p, hpC, q, hqC, hadj, hτ'⟩, hne, hss⟩
  exact Morse.PreAbstractSimplicialComplex.not_isErasible_of_twoCore hK'2 hZne hZK' hZcore her

/-- **Lemma 19 (`\label{lemma:optimal_solution_detonators}`, `00ARXIVmain.tex:634-638,
2512-2534`)**: for any triangle deletion set `S_del` making `wipsComplex t base` erasible at the
root (`t.bag = ∅`), there exists a detonator-only deletion set `S_det ⊆ t.subtreeVerts.image
detonator` of cardinality `S_det.card ≤ S_del.card` that also makes `wipsComplex t base` erasible.
-/
theorem optimal_solution_detonators {V : Type*} [DecidableEq V]
    {t : EdgeNiceTree V} (ht : t.Valid) (hbag : t.bag = ∅) (base : ℕ)
    {S_del : Finset (Finset ℕ)}
    (her : Morse.PreAbstractSimplicialComplex.IsErasible
      (Morse.PreAbstractSimplicialComplex.deleteTwoSimplices
        (wipsComplex t base) (S_del : Set (Finset ℕ)))) :
    let S := wipsBuild t base
    ∃ S_det : Finset (Finset ℕ),
      S_det ⊆ t.subtreeVerts.image S.detonator ∧
      S_det.card ≤ S_del.card ∧
      Morse.PreAbstractSimplicialComplex.IsErasible
        (Morse.PreAbstractSimplicialComplex.deleteTwoSimplices
          (wipsComplex t base) (S_det : Set (Finset ℕ))) := by
  classical
  dsimp only
  set S := wipsBuild t base
  have hinv := wipsBuild_invariant ht base
  let J : Finset V := t.subtreeVerts.filter fun u => (S.vertexTris u ∩ S_del).Nonempty
  have hJ_set : (J : Set V) = {u | u ∈ t.subtreeVerts ∧ ∃ τ ∈ S.vertexTris u, τ ∈ S_del} := by
    ext u
    simp only [J, Finset.mem_coe, Finset.mem_filter, Finset.Nonempty, Finset.mem_inter,
      Set.mem_ofPred_eq]
  have hFVS : IsFeedbackVertexSet t.processedGraph (J : Set V) :=
    hJ_set ▸ backward_fvs_to_erasibility ht hbag base her
  have hJ_le : J.card ≤ S_del.card := by
    let f : V → Finset ℕ := fun u =>
      if h : (S.vertexTris u ∩ S_del).Nonempty then h.choose else ∅
    refine Finset.card_le_card_of_injOn f (fun u hu => ?_) (fun u₁ hu₁ u₂ hu₂ heq => ?_)
    · have hne := (Finset.mem_filter.mp hu).2
      dsimp only [f]; simp only [hne, ↓reduceDIte]
      exact (Finset.mem_inter.mp hne.choose_spec).2
    · have h1 := (Finset.mem_filter.mp hu₁).2
      have h2 := (Finset.mem_filter.mp hu₂).2
      dsimp only [f] at heq
      simp only [h1, h2, ↓reduceDIte] at heq
      by_contra hne
      exact Finset.disjoint_left.mp (hinv.pieces_disj.2 u₁ u₂ hne)
        (Finset.mem_inter.mp h1.choose_spec).1
        (heq ▸ (Finset.mem_inter.mp h2.choose_spec).1)
  obtain ⟨_, hcard_le, her_det⟩ := forward_fvs_to_erasibility ht hbag base hFVS
  refine ⟨(J ∩ t.subtreeVerts).image S.detonator,
    Finset.image_subset_image Finset.inter_subset_right, hcard_le.trans hJ_le, her_det⟩

/-- **Root equivalence between `DFVS` and 2D `Erasibility` (`00ARXIVmain.tex:727-755`)**:
at the root (`t.bag = ∅`) of any valid `EdgeNiceTree V`, `t.processedGraph` has a feedback vertex
set of size at most `B` if and only if `wipsComplex t base` becomes erasible after deleting at most
`B` triangles. -/
theorem exists_fvs_card_le_iff_exists_erasible_card_le {V : Type*} [DecidableEq V]
    {t : EdgeNiceTree V} (ht : t.Valid) (hbag : t.bag = ∅) (base B : ℕ) :
    (∃ J : Finset V, J.card ≤ B ∧ IsFeedbackVertexSet t.processedGraph (J : Set V)) ↔
    (∃ S_del : Finset (Finset ℕ),
      (∀ τ ∈ S_del, τ ∈ wipsComplex t base ∧ τ.card = 3) ∧
      S_del.card ≤ B ∧
      Morse.PreAbstractSimplicialComplex.IsErasible
        (Morse.PreAbstractSimplicialComplex.deleteTwoSimplices
          (wipsComplex t base) (S_del : Set (Finset ℕ)))) := by
  classical
  constructor
  · rintro ⟨J, hJB, hFVS⟩
    obtain ⟨hmem, hle, her⟩ := forward_fvs_to_erasibility ht hbag base hFVS
    exact ⟨_, hmem, hle.trans hJB, her⟩
  · rintro ⟨S_del, _, hSB, her⟩
    set S := wipsBuild t base
    have hinv := wipsBuild_invariant ht base
    let J : Finset V := t.subtreeVerts.filter fun u => (S.vertexTris u ∩ S_del).Nonempty
    have hJ_set : (J : Set V) = {u | u ∈ t.subtreeVerts ∧ ∃ τ ∈ S.vertexTris u, τ ∈ S_del} := by
      ext u
      simp only [J, Finset.mem_coe, Finset.mem_filter, Finset.Nonempty, Finset.mem_inter,
        Set.mem_ofPred_eq]
    have hFVS : IsFeedbackVertexSet t.processedGraph (J : Set V) :=
      hJ_set ▸ backward_fvs_to_erasibility ht hbag base her
    have hJ_le : J.card ≤ S_del.card := by
      let f : V → Finset ℕ := fun u =>
        if h : (S.vertexTris u ∩ S_del).Nonempty then h.choose else ∅
      refine Finset.card_le_card_of_injOn f (fun u hu => ?_) (fun u₁ hu₁ u₂ hu₂ heq => ?_)
      · have hne := (Finset.mem_filter.mp hu).2
        dsimp only [f]; simp only [hne, ↓reduceDIte]
        exact (Finset.mem_inter.mp hne.choose_spec).2
      · have h1 := (Finset.mem_filter.mp hu₁).2
        have h2 := (Finset.mem_filter.mp hu₂).2
        dsimp only [f] at heq
        simp only [h1, h2, ↓reduceDIte] at heq
        by_contra hne
        exact Finset.disjoint_left.mp (hinv.pieces_disj.2 u₁ u₂ hne)
          (Finset.mem_inter.mp h1.choose_spec).1
          (heq ▸ (Finset.mem_inter.mp h2.choose_spec).1)
    exact ⟨J, hJ_le.trans hSB, hFVS⟩

end Correctness

end Papers.arxiv_2603_05406
