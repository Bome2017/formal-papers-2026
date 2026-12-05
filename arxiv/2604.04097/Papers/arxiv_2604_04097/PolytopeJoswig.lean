module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sandro M. Roch, "Signotopes Induce Unique
   Sink Orientations on Grids", arXiv:2604.04097 (v1), https://arxiv.org/abs/2604.04097v1.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2604_04097.PolytopeSkeleton

/-!
# Joswig–Kaibel–Körner Theorem 4 and Deduction of Lemma 5

This module formalizes Joswig–Kaibel–Körner Theorem 4, the grid-polytope
vertex bridge (`prodSimplexVertexEquiv`), and the deduction of sink uniqueness
(`BlockSignotope.unique_sink_inducedOrientation_via_joswig`, Lemma 5) from Section 3 of
Sandro M. Roch, *Signotopes Induce Unique Sink Orientations on Grids* (`arXiv:2604.04097v1`).

## Source correspondence

* Section 3, lines 281–294:
  `joswig_kaibel_koerner_multi_sink`, `prodSimplexVertexEquiv`,
  `BlockSignotope.unique_sink_inducedOrientation_via_joswig`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2604_04097

open Finset
open scoped Matrix
private lemma exists_sink_reachable_on_face {F : Type*} [Fintype F] [DecidableEq F] {d : ℕ}
    {P : GeomHPolytope F d} (hP : P.IsCompactSimpleHPolytope) {O : PolytopeOrientation P}
    (hA : IsAcyclicPolytopeOrientation O) {σ : Finset F} {u : P.vertices}
    (hu : u.1 ∈ P.faceSet σ) :
    ∃ s : P.vertices, IsSinkOnFace P O σ s ∧
      Relation.ReflTransGen (fun x y ↦ x.1 ∈ P.faceSet σ ∧ y.1 ∈ P.faceSet σ ∧ O.arc x y) u s := by
  classical
  have hfin : Fintype P.vertices := hP.finite_vertices.fintype
  let R : P.vertices → P.vertices → Prop :=
    fun x y ↦ x.1 ∈ P.faceSet σ ∧ y.1 ∈ P.faceSet σ ∧ O.arc x y
  have hR_acyc : ∀ x, ¬Relation.TransGen R x x := fun x hcyc ↦ by
    have hlift : ∀ {a b}, Relation.TransGen R a b → Relation.TransGen O.arc a b := fun hr ↦ by
      induction hr with
      | single h1 => exact .single h1.2.2
      | tail _ h2 ih => exact ih.tail h2.2.2
    exact hA x (hlift hcyc)
  let rSet (x : P.vertices) : Finset P.vertices :=
    (@Finset.univ P.vertices hfin).filter fun z ↦ Relation.TransGen R x z
  have hmain : ∀ m : ℕ, ∀ x : P.vertices, x.1 ∈ P.faceSet σ → #(rSet x) ≤ m →
      ∃ s : P.vertices, IsSinkOnFace P O σ s ∧ Relation.ReflTransGen R x s := by
    intro m; induction m with
    | zero =>
      intro x hx hcard
      refine ⟨x, ⟨hx, fun w hw hadj ↦ (O.arc_total hadj).resolve_left fun hxw ↦ ?_⟩, .refl⟩
      have hpos : 0 < #(rSet x) := Finset.card_pos.mpr
        ⟨w, Finset.mem_filter.mpr ⟨@Finset.mem_univ _ hfin _, .single ⟨hx, hw, hxw⟩⟩⟩
      omega
    | succ m ih =>
      intro x hx hcard
      by_cases hsink : ∀ w : P.vertices, w.1 ∈ P.faceSet σ → (polytopeSkeleton P).Adj x w →
          O.arc w x
      · exact ⟨x, ⟨hx, hsink⟩, .refl⟩
      · push Not at hsink; obtain ⟨w, hw, hadj, hnot⟩ := hsink
        have hRxw : R x w := ⟨hx, hw, (O.arc_total hadj).resolve_right hnot⟩
        have hsub : rSet w ⊂ rSet x := Finset.ssubset_iff_subset_ne.mpr
          ⟨fun z hz ↦ Finset.mem_filter.mpr ⟨@Finset.mem_univ _ hfin _,
              .head hRxw (Finset.mem_filter.mp hz).2⟩,
            fun hEq ↦ by
              have hm : w ∈ rSet x :=
                Finset.mem_filter.mpr ⟨@Finset.mem_univ _ hfin _, Relation.TransGen.single hRxw⟩
              rw [← hEq] at hm
              exact hR_acyc w (Finset.mem_filter.mp hm).2⟩
        obtain ⟨s, hs, hreach⟩ := ih w hw (by have := Finset.card_lt_card hsub; omega)
        exact ⟨s, hs, .head hRxw hreach⟩
  exact hmain _ u hu le_rfl
/-- **Theorem 4** (`\label{thm:joswig}`, Joswig–Kaibel–Körner 2002 Lemma 6, Section 3,
lines 283–285): if `P` is a simple $d$-polytope, `2 ≤ k ≤ d - 1`, and `O` is an acyclic
orientation of the skeleton graph of `P` with more than one global sink, then there is a
`k`-face `P.faceSet σ` (`σ.card = d - k`) on which `O` has at least two distinct sinks. -/
theorem joswig_kaibel_koerner_multi_sink {F : Type*} [Fintype F] [DecidableEq F] {d k : ℕ}
    {P : GeomHPolytope F d} (hP : P.IsCompactSimpleHPolytope)
    (hk_lo : 2 ≤ k) (hk_hi : k ≤ d - 1) {O : PolytopeOrientation P}
    (hA : IsAcyclicPolytopeOrientation O) {s₁ s₂ : P.vertices}
    (hs₁ : IsSinkOnFace P O ∅ s₁) (hs₂ : IsSinkOnFace P O ∅ s₂) (hne : s₁ ≠ s₂) :
    ∃ σ ∈ P.geomNerve, σ.card = d - k ∧
      ∃ u₁ u₂ : P.vertices, IsSinkOnFace P O σ u₁ ∧ IsSinkOnFace P O σ u₂ ∧ u₁ ≠ u₂ := by
  classical
  have hfin : Fintype P.vertices := hP.finite_vertices.fintype
  let univV := @Finset.univ P.vertices hfin
  have hstep : ∀ (σ : Finset F), σ ∈ P.geomNerve → 3 ≤ d - σ.card →
      ∀ u₁ u₂ : P.vertices, IsSinkOnFace P O σ u₁ → IsSinkOnFace P O σ u₂ → u₁ ≠ u₂ →
      ∃ f ∉ σ, insert f σ ∈ P.geomNerve ∧
        ∃ w₁ w₂ : P.vertices, IsSinkOnFace P O (insert f σ) w₁ ∧
          IsSinkOnFace P O (insert f σ) w₂ ∧ w₁ ≠ w₂ := by
    intro σ _ hdim u₁ u₂ hu₁ hu₂ hne_u
    let Rσ : P.vertices → P.vertices → Prop :=
      fun x y ↦ x.1 ∈ P.faceSet σ ∧ y.1 ∈ P.faceSet σ ∧ O.arc x y
    let Reachσ := Relation.ReflTransGen Rσ
    let Sσ : Finset P.vertices := univV.filter fun s ↦ IsSinkOnFace P O σ s
    let reachSinks (v : P.vertices) : Finset P.vertices := Sσ.filter fun s ↦ Reachσ v s
    have hRS_ne : ∀ v : P.vertices, v.1 ∈ P.faceSet σ → (reachSinks v).Nonempty := fun v hv ↦ by
      obtain ⟨s, hs, hreach⟩ := exists_sink_reachable_on_face hP hA hv
      exact ⟨s, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨@Finset.mem_univ _ hfin _, hs⟩,
        hreach⟩⟩
    have hRS_sink : ∀ s ∈ Sσ, reachSinks s = {s} := fun s hs ↦ by
      ext z
      simp only [reachSinks, Sσ, univV, Finset.mem_filter, @Finset.mem_univ _ hfin, true_and,
        Finset.mem_singleton]
      refine ⟨fun ⟨_, hreach⟩ ↦ ?_,
        fun hEq ↦ by subst hEq; exact ⟨(Finset.mem_filter.mp hs).2, .refl⟩⟩
      cases Relation.ReflTransGen.cases_head hreach with
      | inl hEq => exact hEq.symm
      | inr hstep' =>
        obtain ⟨y, hsy, _⟩ := hstep'
        exact False.elim (O.arc_asymm hsy.2.2
          ((Finset.mem_filter.mp hs).2.2 y hsy.2.1 (O.arc_adj hsy.2.2)))
    have hRS_mono : ∀ {x y : P.vertices}, Rσ x y → reachSinks y ⊆ reachSinks x := fun hxy s hs ↦ by
      simp only [reachSinks, Finset.mem_filter] at hs ⊢; exact ⟨hs.1, .head hxy hs.2⟩
    let M : Finset P.vertices := univV.filter fun v ↦ v.1 ∈ P.faceSet σ ∧ 2 ≤ #(reachSinks v)
    have hM_ne : M.Nonempty := by
      by_contra hemp; rw [Finset.not_nonempty_iff_eq_empty] at hemp
      have hcard1 : ∀ v : P.vertices, v.1 ∈ P.faceSet σ → #(reachSinks v) = 1 := fun v hv ↦ by
        have hge := Finset.card_pos.mpr (hRS_ne v hv)
        have hlt2 : ¬(2 ≤ #(reachSinks v)) := fun h2 ↦
          Finset.notMem_empty v (hemp ▸ Finset.mem_filter.mpr
            ⟨@Finset.mem_univ _ hfin _, hv, h2⟩)
        omega
      have heq_adj : ∀ {x y : P.vertices}, x.1 ∈ P.faceSet σ → y.1 ∈ P.faceSet σ →
          (polytopeSkeleton P).Adj x y → reachSinks x = reachSinks y := fun {x y} hx hy hadj ↦ by
        rcases O.arc_total hadj with hxy | hyx
        · exact (Finset.eq_of_subset_of_card_le (hRS_mono ⟨hx, hy, hxy⟩)
            (by rw [hcard1 x hx, hcard1 y hy])).symm
        · exact Finset.eq_of_subset_of_card_le (hRS_mono ⟨hy, hx, hyx⟩)
            (by rw [hcard1 y hy, hcard1 x hx])
      obtain ⟨L, hhead, hlast, hmem, hchain⟩ := faceSet_skeleton_connected hP hu₁.1 hu₂.1
      have hchain_eq : ∀ {L' : List P.vertices}, L'.IsChain (polytopeSkeleton P).Adj →
          (∀ w ∈ L', w.1 ∈ P.faceSet σ) →
          ∀ a b, L'.head? = some a → L'.getLast? = some b → reachSinks a = reachSinks b := by
        intro L'; induction L' with
        | nil => intro _ _ _ _ hh _; simp at hh
        | cons x L'' ih =>
          intro hch hm a b hh hl
          simp only [List.head?_cons, Option.some.injEq] at hh; subst hh
          cases L'' with
          | nil => simp only [List.getLast?_singleton, Option.some.injEq] at hl; subst hl; rfl
          | cons y L''' =>
            rw [List.isChain_cons_cons] at hch
            exact (heq_adj (hm x (by simp)) (hm y (by simp)) hch.1).trans
              (ih hch.2 (fun w hw ↦ hm w (List.mem_cons_of_mem _ hw)) y b rfl hl)
      have hRS12 := hchain_eq hchain hmem u₁ u₂ hhead hlast
      rw [hRS_sink u₁ (Finset.mem_filter.mpr ⟨@Finset.mem_univ _ hfin _, hu₁⟩),
        hRS_sink u₂ (Finset.mem_filter.mpr ⟨@Finset.mem_univ _ hfin _, hu₂⟩),
        Finset.singleton_inj] at hRS12
      exact hne_u hRS12
    let rArc (x : P.vertices) : Finset P.vertices :=
      univV.filter fun z ↦ Relation.TransGen O.arc x z
    have hex_max : ∃ v ∈ M, ∀ w ∈ M, ¬O.arc v w := by
      have hsub_acyc : ∀ m : ℕ, ∀ v ∈ M, #(rArc v) ≤ m →
          ∃ vStar ∈ M, ∀ w ∈ M, ¬O.arc vStar w := by
        intro m; induction m with
        | zero =>
          intro v hv hcard
          refine ⟨v, hv, fun w _ hvw ↦ ?_⟩
          have hpos : 0 < #(rArc v) := Finset.card_pos.mpr
            ⟨w, Finset.mem_filter.mpr ⟨@Finset.mem_univ _ hfin _, .single hvw⟩⟩
          omega
        | succ m ih =>
          intro v hv hcard
          by_cases hno : ∀ w ∈ M, ¬O.arc v w
          · exact ⟨v, hv, hno⟩
          · push Not at hno; obtain ⟨w, hw, hvw⟩ := hno
            have hsub : rArc w ⊂ rArc v := Finset.ssubset_iff_subset_ne.mpr
              ⟨fun z hz ↦ Finset.mem_filter.mpr ⟨@Finset.mem_univ _ hfin _,
                  .head hvw (Finset.mem_filter.mp hz).2⟩,
                fun hEq ↦ by
                  have hm : w ∈ rArc v := Finset.mem_filter.mpr
                    ⟨@Finset.mem_univ _ hfin _, Relation.TransGen.single hvw⟩
                  rw [← hEq] at hm
                  exact hA w (Finset.mem_filter.mp hm).2⟩
            exact ih w hw (by have := Finset.card_lt_card hsub; omega)
      obtain ⟨v₀, hv₀⟩ := hM_ne; exact hsub_acyc _ v₀ hv₀ le_rfl
    obtain ⟨v, hvM, hvmax⟩ := hex_max
    obtain ⟨_, hvσ, hv2⟩ := Finset.mem_filter.mp hvM
    obtain ⟨q₁, hq₁RS, q₂, hq₂RS, hq₁₂⟩ := Finset.one_lt_card.mp (by omega : 1 < #(reachSinks v))
    have hstep_branch : ∀ {s : P.vertices}, s ∈ reachSinks v →
        ∃ w : P.vertices, w.1 ∈ P.faceSet σ ∧ (polytopeSkeleton P).Adj v w ∧
          O.arc v w ∧ reachSinks w = {s} := fun {s} hsRS ↦ by
      obtain ⟨hsS, hreach⟩ := Finset.mem_filter.mp hsRS
      rcases Relation.ReflTransGen.cases_head hreach with rfl | ⟨w, hvw, hreach'⟩
      · rw [hRS_sink v hsS, Finset.card_singleton] at hv2; omega
      · have hw_notM : w ∉ M := fun hwM ↦ hvmax w hwM hvw.2.2
        have hw_le1 : #(reachSinks w) ≤ 1 := by
          by_contra! h2
          exact hw_notM (Finset.mem_filter.mpr ⟨@Finset.mem_univ _ hfin _, hvw.2.1, h2⟩)
        have hs_in : s ∈ reachSinks w := Finset.mem_filter.mpr ⟨hsS, hreach'⟩
        have hcard1 : #(reachSinks w) = 1 := le_antisymm hw_le1 (Finset.card_pos.mpr ⟨s, hs_in⟩)
        exact ⟨w, hvw.2.1, O.arc_adj hvw.2.2, hvw.2.2,
          Finset.eq_singleton_iff_unique_mem.mpr ⟨hs_in, fun z hz ↦
            Finset.card_le_one.mp hcard1.le z hz s hs_in⟩⟩
    obtain ⟨w₁, hw₁σ, hadj₁, _, hRSw₁⟩ := hstep_branch hq₁RS
    obtain ⟨w₂, hw₂σ, hadj₂, _, hRSw₂⟩ := hstep_branch hq₂RS
    have hv_v := GeomHPolytope.mem_vertices_iff.mp v.2
    have hw₁_v := GeomHPolytope.mem_vertices_iff.mp w₁.2
    have hw₂_v := GeomHPolytope.mem_vertices_iff.mp w₂.2
    let A := P.activeFacets v.1 \ σ
    have hσ_sub : σ ⊆ P.activeFacets v.1 :=
      (GeomHPolytope.subset_activeFacets_iff_mem_faceSet hv_v.1).mpr hvσ
    have hA_card : A.card = d - σ.card := by rw [Finset.card_sdiff_of_subset hσ_sub, hv_v.2]
    have hex_f : ∃ f ∈ A, f ∈ P.activeFacets w₁.1 ∧ f ∈ P.activeFacets w₂.1 := by
      have hmiss : ∀ {w : P.vertices}, (polytopeSkeleton P).Adj v w →
          (A \ P.activeFacets w.1).card ≤ 1 := fun {w} hadj ↦ by
        have hsub : A \ P.activeFacets w.1 ⊆ P.activeFacets v.1 \ P.activeFacets w.1 :=
          Finset.sdiff_subset_sdiff Finset.sdiff_subset Finset.Subset.rfl
        have hcard_diff : (P.activeFacets v.1 \ P.activeFacets w.1).card = 1 := by
          have := Finset.card_sdiff_add_card_inter (P.activeFacets v.1) (P.activeFacets w.1)
          rw [hv_v.2, hadj.2] at this; omega
        exact (Finset.card_le_card hsub).trans hcard_diff.le
      have hunion_le : ((A \ P.activeFacets w₁.1) ∪ (A \ P.activeFacets w₂.1)).card ≤ 2 :=
        (Finset.card_union_le _ _).trans (Nat.add_le_add (hmiss hadj₁) (hmiss hadj₂))
      obtain ⟨f, hfA, hfnot⟩ := Finset.exists_mem_notMem_of_card_lt_card
        (s := (A \ P.activeFacets w₁.1) ∪ (A \ P.activeFacets w₂.1)) (t := A) (by omega)
      simp only [Finset.mem_union, Finset.mem_sdiff, not_or, not_and, not_not] at hfnot
      exact ⟨f, hfA, hfnot.1 hfA, hfnot.2 hfA⟩
    obtain ⟨f, hfA, hfw₁, hfw₂⟩ := hex_f
    obtain ⟨_, hfσ⟩ := Finset.mem_sdiff.mp hfA
    have hw₁_ins : w₁.1 ∈ P.faceSet (insert f σ) :=
      (GeomHPolytope.subset_activeFacets_iff_mem_faceSet hw₁_v.1).mp
        (Finset.insert_subset hfw₁
          ((GeomHPolytope.subset_activeFacets_iff_mem_faceSet hw₁_v.1).mpr hw₁σ))
    have hw₂_ins : w₂.1 ∈ P.faceSet (insert f σ) :=
      (GeomHPolytope.subset_activeFacets_iff_mem_faceSet hw₂_v.1).mp
        (Finset.insert_subset hfw₂
          ((GeomHPolytope.subset_activeFacets_iff_mem_faceSet hw₂_v.1).mpr hw₂σ))
    obtain ⟨t₁, ht₁, hreach₁⟩ := exists_sink_reachable_on_face hP hA hw₁_ins
    obtain ⟨t₂, ht₂, hreach₂⟩ := exists_sink_reachable_on_face hP hA hw₂_ins
    have htoRσ : ∀ {x y : P.vertices},
        Relation.ReflTransGen (fun a b ↦ a.1 ∈ P.faceSet (insert f σ) ∧
          b.1 ∈ P.faceSet (insert f σ) ∧ O.arc a b) x y → Reachσ x y := fun hr ↦ by
      induction hr with
      | refl => exact .refl
      | tail _ h2 ih => exact ih.tail ⟨P.faceSet_anti (Finset.subset_insert f σ) h2.1,
          P.faceSet_anti (Finset.subset_insert f σ) h2.2.1, h2.2.2⟩
    have ht₁RS : reachSinks t₁ ⊆ {q₁} := hRSw₁ ▸ fun s hs ↦
      Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hs).1,
        (htoRσ hreach₁).trans (Finset.mem_filter.mp hs).2⟩
    have ht₂RS : reachSinks t₂ ⊆ {q₂} := hRSw₂ ▸ fun s hs ↦
      Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hs).1,
        (htoRσ hreach₂).trans (Finset.mem_filter.mp hs).2⟩
    have ht₁₂ : t₁ ≠ t₂ := fun hEq ↦ by
      obtain ⟨z, hz⟩ := hRS_ne t₁ (P.faceSet_anti (Finset.subset_insert f σ) ht₁.1)
      exact hq₁₂ ((Finset.mem_singleton.mp (ht₁RS hz)).symm.trans
        (Finset.mem_singleton.mp (ht₂RS (hEq ▸ hz))))
    exact ⟨f, hfσ, GeomHPolytope.mem_geomNerve_iff.mpr ⟨w₁.1, hw₁_ins⟩, t₁, t₂, ht₁, ht₂, ht₁₂⟩
  have hind : ∀ m : ℕ, ∀ σ : Finset F, σ ∈ P.geomNerve → d - k - σ.card = m → k ≤ d - σ.card →
      ∀ u₁ u₂ : P.vertices, IsSinkOnFace P O σ u₁ → IsSinkOnFace P O σ u₂ → u₁ ≠ u₂ →
      ∃ τ ∈ P.geomNerve, τ.card = d - k ∧
        ∃ w₁ w₂ : P.vertices, IsSinkOnFace P O τ w₁ ∧ IsSinkOnFace P O τ w₂ ∧ w₁ ≠ w₂ := by
    intro m; induction m with
    | zero => intro σ hσ hm _ u₁ u₂ hu₁ hu₂ hne_u; exact ⟨σ, hσ, by omega, u₁, u₂, hu₁, hu₂, hne_u⟩
    | succ m ih =>
      intro σ hσ hm hle u₁ u₂ hu₁ hu₂ hne_u
      obtain ⟨f, hfσ, hins, w₁, w₂, hw₁, hw₂, hw₁₂⟩ := hstep σ hσ (by omega) u₁ u₂ hu₁ hu₂ hne_u
      have hcard_ins : (insert f σ).card = σ.card + 1 := Finset.card_insert_of_notMem hfσ
      exact ih (insert f σ) hins (by omega) (by omega) w₁ w₂ hw₁ hw₂ hw₁₂
  exact hind (d - k) ∅
    (GeomHPolytope.mem_geomNerve_iff.mpr ⟨s₁.1, GeomHPolytope.mem_faceSet_iff.mpr
      ⟨(GeomHPolytope.mem_vertices_iff.mp s₁.2).1, by simp⟩⟩)
    (by simp) (by simp; omega) s₁ s₂ hs₁ hs₂ hne

/-! ### 1. Grid-polytope vertex bridge -/

/-- The `∑ i, n i` active facets of `prodSimplex n` corresponding to a grid vertex
`x : (simplexGrid n).verts`. -/
def prodSimplexVertexFacets {h : ℕ} (n : Fin h → ℕ) (x : (simplexGrid n).verts) :
    Finset (Σ i : Fin h, Fin (n i + 1)) :=
  Finset.univ.filter fun p ↦ p.2.1 ≠ x.1 p.1

lemma mem_prodSimplexVertexFacets_iff {h : ℕ} (n : Fin h → ℕ) (x : (simplexGrid n).verts)
    (p : Σ i : Fin h, Fin (n i + 1)) :
    p ∈ prodSimplexVertexFacets n x ↔ p.2.1 ≠ x.1 p.1 := by
  simp [prodSimplexVertexFacets]

lemma prodSimplexVertexFacets_mem_nerve {h : ℕ} (n : Fin h → ℕ)
    (x : (simplexGrid n).verts) :
    prodSimplexVertexFacets n x ∈ (GeomHPolytope.prodSimplex n).geomNerve :=
  (GeomHPolytope.mem_geomNerve_prodSimplex_iff n _).mpr fun i hall ↦ by
    have hlt : x.1 i < n i + 1 :=
      Finset.mem_range.mp (simplexGrid_blocks n i ▸ Subgrid.mem_verts.mp x.2 i)
    exact (Finset.mem_filter.mp (hall ⟨x.1 i, hlt⟩)).2 rfl

lemma card_prodSimplexVertexFacets {h : ℕ} (n : Fin h → ℕ)
    (x : (simplexGrid n).verts) :
    (prodSimplexVertexFacets n x).card = ∑ i, n i := by
  have hslice : ∀ i : Fin h,
      (Finset.univ.filter fun r : Fin (n i + 1) ↦ r.1 ≠ x.1 i).card = n i := fun i ↦ by
    have hlt : x.1 i < n i + 1 :=
      Finset.mem_range.mp (simplexGrid_blocks n i ▸ Subgrid.mem_verts.mp x.2 i)
    have heq : (Finset.univ.filter fun r : Fin (n i + 1) ↦ r.1 ≠ x.1 i) =
        Finset.univ.erase ⟨x.1 i, hlt⟩ := by ext r; simp [Fin.ext_iff]
    rw [heq, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
    omega
  rw [← Finset.sum_congr rfl fun i _ ↦ hslice i, ← Finset.card_sigma]
  exact Finset.card_bij (fun p _ ↦ ⟨p.1, p.2⟩)
    (fun _ hp ↦ Finset.mem_sigma.mpr ⟨Finset.mem_univ _,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hp).2⟩⟩)
    (fun _ _ _ _ h ↦ h) (fun p hp ↦ ⟨⟨p.1, p.2⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      (Finset.mem_filter.mp (Finset.mem_sigma.mp hp).2).2⟩, rfl⟩)

/-- Bijection between vertices of `simplexGrid n` and vertices of `GeomHPolytope.prodSimplex n`. -/
noncomputable def prodSimplexVertexEquiv {h : ℕ} (n : Fin h → ℕ) (hn : ∀ i, 0 < n i) :
    (simplexGrid n).verts ≃ (GeomHPolytope.prodSimplex n).vertices where
  toFun x := (vertexActiveEquiv (GeomHPolytope.isCompactSimpleHPolytope_prodSimplex n hn)).symm
    ⟨prodSimplexVertexFacets n x, prodSimplexVertexFacets_mem_nerve n x,
      card_prodSimplexVertexFacets n x⟩
  invFun v :=
    have hex : ∀ i : Fin h, ∃ r : Fin (n i + 1),
        ⟨i, r⟩ ∉ (GeomHPolytope.prodSimplex n).activeFacets v.1 := fun i ↦
      not_forall.mp ((GeomHPolytope.mem_geomNerve_prodSimplex_iff n _).mp
        (vertexActiveEquiv (GeomHPolytope.isCompactSimpleHPolytope_prodSimplex n hn) v).2.1 i)
    ⟨fun i ↦ (Classical.choose (hex i)).1,
      Subgrid.mem_verts.mpr fun i ↦
        (simplexGrid_blocks n i).symm ▸ Finset.mem_range.mpr (Classical.choose (hex i)).2⟩
  left_inv x := Subtype.ext <| funext fun i ↦ by
    set hP := GeomHPolytope.isCompactSimpleHPolytope_prodSimplex n hn
    set v := (vertexActiveEquiv hP).symm ⟨prodSimplexVertexFacets n x,
      prodSimplexVertexFacets_mem_nerve n x, card_prodSimplexVertexFacets n x⟩
    have hv_act : (GeomHPolytope.prodSimplex n).activeFacets v.1 = prodSimplexVertexFacets n x :=
      congrArg Subtype.val ((vertexActiveEquiv hP).apply_symm_apply _)
    have hex : ∃ r : Fin (n i + 1), ⟨i, r⟩ ∉ (GeomHPolytope.prodSimplex n).activeFacets v.1 :=
      not_forall.mp ((GeomHPolytope.mem_geomNerve_prodSimplex_iff n _).mp
        (vertexActiveEquiv hP v).2.1 i)
    have hnot : ⟨i, Classical.choose hex⟩ ∉ prodSimplexVertexFacets n x :=
      hv_act ▸ Classical.choose_spec hex
    change (Classical.choose hex).1 = x.1 i
    by_contra hne; exact hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩)
  right_inv v := by
    set hP := GeomHPolytope.isCompactSimpleHPolytope_prodSimplex n hn
    apply (vertexActiveEquiv hP).injective; rw [(vertexActiveEquiv hP).apply_symm_apply]
    ext ⟨i, r⟩; simp only [prodSimplexVertexFacets, Finset.mem_filter, Finset.mem_univ, true_and]
    have hv_v := GeomHPolytope.mem_vertices_iff.mp v.2
    have hle_j : ∀ j : Fin h, (Finset.univ.filter fun r' : Fin (n j + 1) ↦
        ⟨j, r'⟩ ∈ (GeomHPolytope.prodSimplex n).activeFacets v.1).card ≤ n j := fun j ↦ by
      have hne := (GeomHPolytope.mem_geomNerve_prodSimplex_iff n _).mp
        (vertexActiveEquiv hP v).2.1 j
      set s_j := Finset.univ.filter fun r' : Fin (n j + 1) ↦
        ⟨j, r'⟩ ∈ (GeomHPolytope.prodSimplex n).activeFacets v.1
      have hssub : s_j ⊂ Finset.univ := Finset.ssubset_univ_iff.mpr fun huniv ↦ hne fun r' ↦ by
        have hm : r' ∈ s_j := by rw [huniv]; exact Finset.mem_univ r'
        exact (Finset.mem_filter.mp hm).2
      have hlt := Finset.card_lt_card hssub
      rw [Finset.card_univ, Fintype.card_fin] at hlt; omega
    have hsum : ∑ j : Fin h, (Finset.univ.filter fun r' : Fin (n j + 1) ↦
        ⟨j, r'⟩ ∈ (GeomHPolytope.prodSimplex n).activeFacets v.1).card = ∑ j, n j := by
      rw [← Finset.card_sigma]
      refine (Finset.card_bij (fun (p : (j : Fin h) × Fin (n j + 1)) _ ↦ ⟨p.1, p.2⟩)
        (fun p hp ↦ by
          have hr := (Finset.mem_sigma.mp hp).2; rw [Finset.mem_filter] at hr; exact hr.2)
        (fun _ _ _ _ h ↦ h)
        (fun p hp ↦ ⟨p, Finset.mem_sigma.mpr ⟨Finset.mem_univ p.1,
          Finset.mem_filter.mpr ⟨Finset.mem_univ p.2, hp⟩⟩, rfl⟩)).trans hv_v.2
    have hact_card : (Finset.univ.filter fun r' : Fin (n i + 1) ↦
        ⟨i, r'⟩ ∈ (GeomHPolytope.prodSimplex n).activeFacets v.1).card = n i := by
      by_contra hne_i
      have hsum_lt := Finset.sum_lt_sum (fun j _ ↦ hle_j j)
        ⟨i, Finset.mem_univ _, lt_of_le_of_ne (hle_j i) hne_i⟩
      linarith
    have hex_i : ∃ r' : Fin (n i + 1),
        ⟨i, r'⟩ ∉ (GeomHPolytope.prodSimplex n).activeFacets v.1 :=
      not_forall.mp ((GeomHPolytope.mem_geomNerve_prodSimplex_iff n _).mp
        (vertexActiveEquiv hP v).2.1 i)
    have hspec := Classical.choose_spec hex_i
    have herase : (Finset.univ.filter fun r' : Fin (n i + 1) ↦
        ⟨i, r'⟩ ∈ (GeomHPolytope.prodSimplex n).activeFacets v.1) =
        Finset.univ.erase (Classical.choose hex_i) := by
      refine Finset.eq_of_subset_of_card_le (fun r' hr' ↦ Finset.mem_erase.mpr
        ⟨fun hEq ↦ hspec (hEq ▸ (Finset.mem_filter.mp hr').2), Finset.mem_univ _⟩) ?_
      rw [hact_card, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
        Fintype.card_fin]
      omega
    have hiff : r ∈ (Finset.univ.filter fun r' : Fin (n i + 1) ↦
        ⟨i, r'⟩ ∈ (GeomHPolytope.prodSimplex n).activeFacets v.1) ↔
        r ∈ Finset.univ.erase (Classical.choose hex_i) := by rw [herase]
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, ne_eq,
      and_true, Fin.ext_iff] at hiff
    exact hiff.symm

lemma prodSimplexVertexEquiv_adj_iff {h : ℕ} (n : Fin h → ℕ) (hn : ∀ i, 0 < n i)
    (u v : (simplexGrid n).verts) :
    GridAdj u.1 v.1 ↔
      (polytopeSkeleton (GeomHPolytope.prodSimplex n)).Adj
        (prodSimplexVertexEquiv n hn u) (prodSimplexVertexEquiv n hn v) := by
  set hP := GeomHPolytope.isCompactSimpleHPolytope_prodSimplex n hn
  have hact_u : (GeomHPolytope.prodSimplex n).activeFacets (prodSimplexVertexEquiv n hn u).1 =
      prodSimplexVertexFacets n u :=
    congrArg Subtype.val ((vertexActiveEquiv hP).apply_symm_apply _)
  have hact_v : (GeomHPolytope.prodSimplex n).activeFacets (prodSimplexVertexEquiv n hn v).1 =
      prodSimplexVertexFacets n v :=
    congrArg Subtype.val ((vertexActiveEquiv hP).apply_symm_apply _)
  have hinter_card : (prodSimplexVertexFacets n u ∩ prodSimplexVertexFacets n v).card =
      ∑ i : Fin h, (if u.1 i = v.1 i then n i else n i - 1) := by
    have hslice : ∀ i : Fin h,
        (Finset.univ.filter fun r : Fin (n i + 1) ↦ r.1 ≠ u.1 i ∧ r.1 ≠ v.1 i).card =
          if u.1 i = v.1 i then n i else n i - 1 := fun i ↦ by
      have hltu : u.1 i < n i + 1 :=
        Finset.mem_range.mp (simplexGrid_blocks n i ▸ Subgrid.mem_verts.mp u.2 i)
      have hltv : v.1 i < n i + 1 :=
        Finset.mem_range.mp (simplexGrid_blocks n i ▸ Subgrid.mem_verts.mp v.2 i)
      split_ifs with hEq
      · have heq : (Finset.univ.filter fun r : Fin (n i + 1) ↦ r.1 ≠ u.1 i ∧ r.1 ≠ v.1 i) =
            Finset.univ.erase ⟨u.1 i, hltu⟩ := by ext r; simp [Fin.ext_iff, hEq]
        rw [heq, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
        omega
      · have heq : (Finset.univ.filter fun r : Fin (n i + 1) ↦ r.1 ≠ u.1 i ∧ r.1 ≠ v.1 i) =
            (Finset.univ.erase ⟨u.1 i, hltu⟩).erase ⟨v.1 i, hltv⟩ := by
          ext r
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, ne_eq,
            Fin.ext_iff]
          tauto
        rw [heq, Finset.card_erase_of_mem (Finset.mem_erase.mpr
            ⟨fun h ↦ hEq (Fin.ext_iff.mp h).symm, Finset.mem_univ _⟩),
          Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
        have := hn i; omega
    rw [← Finset.sum_congr rfl fun i _ ↦ hslice i, ← Finset.card_sigma]
    exact Finset.card_bij (fun p _ ↦ ⟨p.1, p.2⟩)
      (fun _ hp ↦ by
        obtain ⟨h1, h2⟩ := Finset.mem_inter.mp hp
        exact Finset.mem_sigma.mpr ⟨Finset.mem_univ _, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          (Finset.mem_filter.mp h1).2, (Finset.mem_filter.mp h2).2⟩⟩)
      (fun _ _ _ _ h ↦ h) (fun p hp ↦ by
        have hp' := (Finset.mem_filter.mp (Finset.mem_sigma.mp hp).2).2
        exact ⟨⟨p.1, p.2⟩, Finset.mem_inter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp'.1⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp'.2⟩⟩, rfl⟩)
  have hsum_add : ∑ i : Fin h, (if u.1 i = v.1 i then n i else n i - 1) + hammingDist u.1 v.1 =
      ∑ i, n i := by
    have hdc : diffCoords u.1 v.1 = Finset.univ.filter (fun i : Fin h ↦ u.1 i ≠ v.1 i) := by
      ext i; simp [mem_diffCoords]
    rw [hammingDist_def, hdc, Finset.card_eq_sum_ones, Finset.sum_filter, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by split_ifs <;> have := hn i <;> omega
  rw [polytopeSkeleton_adj, hact_u, hact_v, hinter_card, ← hammingDist_eq_one_iff_gridAdj]
  refine ⟨fun h1 ↦ ⟨fun hEq ↦ ?_, by omega⟩, fun ⟨hne, hcard⟩ ↦ ?_⟩
  · have : u = v := (prodSimplexVertexEquiv n hn).injective hEq
    rw [this, hammingDist_self] at h1; omega
  · have hne' : hammingDist u.1 v.1 ≠ 0 :=
      fun h0 ↦ hne (congrArg _ (Subtype.ext (hammingDist_eq_zero_iff.mp h0)))
    omega

lemma prodSimplexVertexEquiv_mem_faceSet_iff {h : ℕ} (n : Fin h → ℕ) (hn : ∀ i, 0 < n i)
    {σ : Finset (Σ i : Fin h, Fin (n i + 1))}
    (hσ : σ ∈ (GeomHPolytope.prodSimplex n).geomNerve) (u : (simplexGrid n).verts) :
    u.1 ∈ (faceSubgrid n σ hσ).verts ↔
      (prodSimplexVertexEquiv n hn u).1 ∈ (GeomHPolytope.prodSimplex n).faceSet σ := by
  set hP := GeomHPolytope.isCompactSimpleHPolytope_prodSimplex n hn
  have hact : (GeomHPolytope.prodSimplex n).activeFacets (prodSimplexVertexEquiv n hn u).1 =
      prodSimplexVertexFacets n u :=
    congrArg Subtype.val ((vertexActiveEquiv hP).apply_symm_apply _)
  have hu_carr := (GeomHPolytope.mem_vertices_iff.mp (prodSimplexVertexEquiv n hn u).2).1
  rw [← GeomHPolytope.subset_activeFacets_iff_mem_faceSet hu_carr, hact, Subgrid.mem_verts]
  refine ⟨fun hu ⟨i, r⟩ hp ↦ ?_, fun hsub i ↦ ?_⟩
  · simp only [prodSimplexVertexFacets, Finset.mem_filter, Finset.mem_univ, true_and]
    intro heq; rcases Finset.mem_image.mp (hu i) with ⟨r', hr', hval⟩
    exact (Finset.mem_filter.mp hr').2 ((Fin.ext (heq.trans hval.symm)) ▸ hp)
  · have hlt : u.1 i < n i + 1 :=
      Finset.mem_range.mp (simplexGrid_blocks n i ▸ Subgrid.mem_verts.mp u.2 i)
    refine Finset.mem_image.mpr
      ⟨⟨u.1 i, hlt⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun hm ↦ ?_⟩, rfl⟩
    exact (Finset.mem_filter.mp (hsub hm)).2 rfl

/-! ### 2. Deduction of Lemma 5 via Joswig–Kaibel–Körner Theorem 4 -/

private noncomputable def extendFinsetEquiv {A B : Finset ℕ} (hcard : #A = #B) : ℕ ≃ ℕ := by
  classical
  have hdiff : #(A \ B) = #(B \ A) := by
    have h1 := Finset.card_sdiff_add_card_inter A B
    have h2 := Finset.card_sdiff_add_card_inter B A
    rw [Finset.inter_comm] at h2; omega
  let f : A ≃ B := Finset.equivOfCardEq hcard
  let g : (A \ B : Finset ℕ) ≃ (B \ A : Finset ℕ) := Finset.equivOfCardEq hdiff
  refine
    { toFun := fun x ↦ if hx : x ∈ A then (f ⟨x, hx⟩).1
        else if hx' : x ∈ B \ A then (g.symm ⟨x, hx'⟩).1 else x
      invFun := fun y ↦ if hy : y ∈ B then (f.symm ⟨y, hy⟩).1
        else if hy' : y ∈ A \ B then (g ⟨y, hy'⟩).1 else y
      left_inv := fun x ↦ ?_
      right_inv := fun y ↦ ?_ }
  · by_cases hx : x ∈ A
    · have hfx : (f ⟨x, hx⟩).1 ∈ B := (f ⟨x, hx⟩).2
      simp [hx, hfx, f.symm_apply_apply]
    · by_cases hx' : x ∈ B \ A
      · have hgx : (g.symm ⟨x, hx'⟩).1 ∈ A \ B := (g.symm ⟨x, hx'⟩).2
        have hnotB : (g.symm ⟨x, hx'⟩).1 ∉ B := (Finset.mem_sdiff.mp hgx).2
        simp [hx, hx', hnotB, hgx, g.apply_symm_apply]
      · have hnotB : x ∉ B := fun hB ↦ hx' (Finset.mem_sdiff.mpr ⟨hB, hx⟩)
        have hnotAB : x ∉ A \ B := fun hAB ↦ hx (Finset.mem_sdiff.mp hAB).1
        simp [hx, hx', hnotB, hnotAB]
  · by_cases hy : y ∈ B
    · have hfy : (f.symm ⟨y, hy⟩).1 ∈ A := (f.symm ⟨y, hy⟩).2
      simp [hy, hfy, f.apply_symm_apply]
    · by_cases hy' : y ∈ A \ B
      · have hgy : (g ⟨y, hy'⟩).1 ∈ B \ A := (g ⟨y, hy'⟩).2
        have hnotA : (g ⟨y, hy'⟩).1 ∉ A := (Finset.mem_sdiff.mp hgy).2
        simp [hy, hy', hnotA, hgy, g.symm_apply_apply]
      · have hnotA : y ∉ A := fun hA ↦ hy' (Finset.mem_sdiff.mpr ⟨hA, hy⟩)
        have hnotBA : y ∉ B \ A := fun hBA ↦ hy (Finset.mem_sdiff.mp hBA).1
        simp [hy, hy', hnotA, hnotBA]

private lemma extendFinsetEquiv_mem_iff {A B : Finset ℕ} (hcard : #A = #B) (x : ℕ) :
    x ∈ A ↔ extendFinsetEquiv hcard x ∈ B := by
  classical
  dsimp [extendFinsetEquiv]
  split_ifs with hx hx'
  · exact ⟨fun _ ↦ (Finset.equivOfCardEq hcard ⟨x, hx⟩).2, fun _ ↦ hx⟩
  · have hmem := ((Finset.equivOfCardEq (by
        have h1 := Finset.card_sdiff_add_card_inter A B
        have h2 := Finset.card_sdiff_add_card_inter B A
        rw [Finset.inter_comm] at h2; omega : #(A \ B) = #(B \ A))).symm ⟨x, hx'⟩).2
    exact ⟨fun hA ↦ absurd hA hx, fun hB ↦ absurd hB (Finset.mem_sdiff.mp hmem).2⟩
  · exact ⟨fun hA ↦ absurd hA hx, fun hB ↦ absurd (Finset.mem_sdiff.mpr ⟨hB, hx⟩) hx'⟩

/-- **Deduction of Lemma 5 via Theorem 4** (Section 3, lines 293–294): for every block signotope
`B`, the induced orientation `B.inducedOrientation` on any subgrid `S ≤ B.toSubgrid` contains at
most one sink, deduced from Joswig–Kaibel–Körner Theorem 4 (`joswig_kaibel_koerner_multi_sink`)
and Lemma 3 (`BlockSignotope.unique_sink_of_gridDim_le_two`). -/
theorem BlockSignotope.unique_sink_inducedOrientation_via_joswig {r : ℕ} (B : BlockSignotope r)
    {S : Subgrid r} (hS : S ≤ B.toSubgrid) {c c' : Fin r → ℕ}
    (hc : IsSinkIn B.inducedOrientation S c)
    (hc' : IsSinkIn B.inducedOrientation S c') : c = c' := by
  by_cases hdim2 : S.polytopeDim ≤ 2
  · have hgdim : S.gridDim ≤ 2 := by
      have hle : S.gridDim ≤ S.polytopeDim := by
        rw [Subgrid.gridDim_def, Subgrid.polytopeDim_def, Finset.card_eq_sum_ones,
          Finset.sum_filter]
        exact Finset.sum_le_sum fun i _ ↦ by split_ifs with hi <;> omega
      omega
    exact B.unique_sink_of_gridDim_le_two hS hgdim hc hc'
  · push Not at hdim2
    by_contra hne
    let B' := B.contractToGridDim S hS
    let e₀ := B.gridIsoContractToGridDim S hS
    let h := S.gridDim
    let n : Fin h → ℕ := fun k ↦ #(B'.blocks k) - 1
    have hn : ∀ k : Fin h, 0 < n k := fun k ↦ by
      have hk := (S.activeOrderIso k).2; rw [Subgrid.mem_activeCoords] at hk
      change 1 < #(S.blocks (S.activeOrderIso k).1) at hk
      dsimp [n, B']; omega
    have hcard_eq : ∀ k : Fin h, #(B'.blocks k) = #((simplexGrid n).blocks k) := fun k ↦ by
      rw [card_simplexGrid_blocks]; have hnk : 0 < #(B'.blocks k) - 1 := hn k
      change #(B'.blocks k) = #(B'.blocks k) - 1 + 1; omega
    let ψ : Fin h → (ℕ ≃ ℕ) := fun k ↦ extendFinsetEquiv (hcard_eq k)
    let φ_all := GridIso.coordPermEquiv (Equiv.refl (Fin h)) ψ
    let O_grid : GridOrientation h :=
      { arc := fun u v ↦ B'.inducedOrientation.arc (φ_all.symm u) (φ_all.symm v)
        arc_gridAdj := fun {u v} hadj ↦ by
          rw [gridAdj_def]; rcases B'.inducedOrientation.arc_gridAdj hadj with ⟨k, hk⟩
          refine ⟨k, ?_⟩
          have h1 := (GridIso.adjInDim_coordPermEquiv (Equiv.refl (Fin h)) ψ k
            (φ_all.symm u) (φ_all.symm v)).mpr hk
          simpa [φ_all] using h1
        arc_asymm := fun h1 h2 ↦ B'.inducedOrientation.arc_asymm h1 h2
        arc_total := fun {u v} hadj ↦ by
          rw [gridAdj_def] at hadj; rcases hadj with ⟨k, hk⟩
          have hk' : AdjInDim k (φ_all.symm u) (φ_all.symm v) :=
            (GridIso.adjInDim_coordPermEquiv (Equiv.refl (Fin h)) ψ k
              (φ_all.symm u) (φ_all.symm v)).mp (by simpa [φ_all] using hk)
          exact B'.inducedOrientation.arc_total ⟨k, hk'⟩ }
    let e₁ : GridIso B'.inducedOrientation B'.toSubgrid O_grid (simplexGrid n) :=
      GridIso.ofCoordPerm (Equiv.refl (Fin h)) ψ
        (fun k x ↦ extendFinsetEquiv_mem_iff (hcard_eq k) x)
        (fun u _ v _ ↦ by simp [O_grid, φ_all])
    let e := e₀.trans e₁
    have hA_S : IsAcyclicIn B.inducedOrientation S := B.isAcyclicIn_inducedOrientation.mono hS
    have hA_grid : IsAcyclicIn O_grid (simplexGrid n) := fun v hv hcyc ↦ by
      have hback : Relation.TransGen (fun x y ↦ x ∈ S.verts ∧ y ∈ S.verts ∧
          B.inducedOrientation.arc x y) (e.toEquiv.symm ⟨v, hv⟩).1 (e.toEquiv.symm ⟨v, hv⟩).1 := by
        have hlift : ∀ {a b : (simplexGrid n).verts},
            Relation.TransGen (fun x y : (simplexGrid n).verts ↦ O_grid.arc x.1 y.1) a b →
            Relation.TransGen (fun x y ↦ x ∈ S.verts ∧ y ∈ S.verts ∧ B.inducedOrientation.arc x y)
              (e.toEquiv.symm a).1 (e.toEquiv.symm b).1 := fun hr ↦ by
          induction hr with
          | single h1 =>
            refine .single ⟨(e.toEquiv.symm _).2, (e.toEquiv.symm _).2, (e.arc_iff _ _).mpr ?_⟩
            simpa using h1
          | tail _ h2 ih =>
            refine ih.tail ⟨(e.toEquiv.symm _).2, (e.toEquiv.symm _).2, (e.arc_iff _ _).mpr ?_⟩
            simpa using h2
        have hsub : Relation.TransGen (fun x y : (simplexGrid n).verts ↦ O_grid.arc x.1 y.1)
            ⟨v, hv⟩ ⟨v, hv⟩ := by
          have : ∀ {a b : Fin h → ℕ}, Relation.TransGen (fun x y ↦
              x ∈ (simplexGrid n).verts ∧ y ∈ (simplexGrid n).verts ∧ O_grid.arc x y) a b →
              ∀ (ha : a ∈ (simplexGrid n).verts) (hb : b ∈ (simplexGrid n).verts),
              Relation.TransGen (fun x y : (simplexGrid n).verts ↦ O_grid.arc x.1 y.1)
                ⟨a, ha⟩ ⟨b, hb⟩ := fun hr ↦ by
            induction hr with
            | single h1 => intro _ _; exact .single h1.2.2
            | tail _ h23 ih => intro ha _; exact (ih ha h23.1).tail h23.2.2
          exact this hcyc hv hv
        exact hlift hsub
      exact hA_S _ (e.toEquiv.symm ⟨v, hv⟩).2 hback
    let ve := prodSimplexVertexEquiv n hn
    let O_poly : PolytopeOrientation (GeomHPolytope.prodSimplex n) :=
      { arc := fun u v ↦ O_grid.arc (ve.symm u).1 (ve.symm v).1
        arc_adj := fun {u v} hadj ↦ by
          simpa [ve] using (prodSimplexVertexEquiv_adj_iff n hn (ve.symm u) (ve.symm v)).mp
            (O_grid.arc_gridAdj hadj)
        arc_asymm := fun h1 h2 ↦ O_grid.arc_asymm h1 h2
        arc_total := fun {u v} hadj ↦ O_grid.arc_total
          ((prodSimplexVertexEquiv_adj_iff n hn (ve.symm u) (ve.symm v)).mpr
            (by simpa [ve] using hadj)) }
    have hA_poly : IsAcyclicPolytopeOrientation O_poly := fun u hcyc ↦ by
      have hlift : ∀ {a b}, Relation.TransGen O_poly.arc a b →
          Relation.TransGen (fun x y ↦ x ∈ (simplexGrid n).verts ∧ y ∈ (simplexGrid n).verts ∧
            O_grid.arc x y) (ve.symm a).1 (ve.symm b).1 := fun hr ↦ by
        induction hr with
        | single h1 => exact .single ⟨(ve.symm _).2, (ve.symm _).2, h1⟩
        | tail _ h2 ih => exact ih.tail ⟨(ve.symm _).2, (ve.symm _).2, h2⟩
      exact hA_grid (ve.symm u).1 (ve.symm u).2 (hlift hcyc)
    let v₁ := e.toEquiv ⟨c, hc.1⟩; let v₂ := e.toEquiv ⟨c', hc'.1⟩
    have hv₁_snk : IsSinkOnFace (GeomHPolytope.prodSimplex n) O_poly ∅ (ve v₁) :=
      ⟨GeomHPolytope.mem_faceSet_iff.mpr
        ⟨(GeomHPolytope.mem_vertices_iff.mp (ve v₁).2).1, by simp⟩,
      fun w _ hadj ↦ by
        have hadj' : GridAdj v₁.1 (ve.symm w).1 :=
          (prodSimplexVertexEquiv_adj_iff n hn v₁ (ve.symm w)).mpr (by simpa [ve] using hadj)
        have hsnk1 := (e.isSinkIn_iff ⟨c, hc.1⟩).mp hc
        simpa [O_poly, ve] using hsnk1.2 (ve.symm w).1 (ve.symm w).2 hadj'⟩
    have hv₂_snk : IsSinkOnFace (GeomHPolytope.prodSimplex n) O_poly ∅ (ve v₂) :=
      ⟨GeomHPolytope.mem_faceSet_iff.mpr
        ⟨(GeomHPolytope.mem_vertices_iff.mp (ve v₂).2).1, by simp⟩,
      fun w _ hadj ↦ by
        have hadj' : GridAdj v₂.1 (ve.symm w).1 :=
          (prodSimplexVertexEquiv_adj_iff n hn v₂ (ve.symm w)).mpr (by simpa [ve] using hadj)
        have hsnk2 := (e.isSinkIn_iff ⟨c', hc'.1⟩).mp hc'
        simpa [O_poly, ve] using hsnk2.2 (ve.symm w).1 (ve.symm w).2 hadj'⟩
    have hv₁₂ : ve v₁ ≠ ve v₂ := fun hEq ↦ hne
      (congrArg Subtype.val (e.toEquiv.injective (ve.injective hEq)))
    have hdim_sum : 3 ≤ ∑ k, n k := by
      have hdim_eq : S.polytopeDim = ∑ k, n k := e.polytopeDim_eq.trans (simplexGrid_polytopeDim n)
      omega
    obtain ⟨σ, hσ, hσ_card, u₁, u₂, hu₁, hu₂, hu₁₂⟩ := joswig_kaibel_koerner_multi_sink
      (GeomHPolytope.isCompactSimpleHPolytope_prodSimplex n hn) (k := 2) le_rfl (by omega)
      hA_poly hv₁_snk hv₂_snk hv₁₂
    let S₂ := faceSubgrid n σ hσ
    have hS₂_le : S₂ ≤ simplexGrid n := faceSubgrid_le n σ hσ
    have hS₂_dim : S₂.gridDim ≤ 2 := by
      have hle : S₂.gridDim ≤ S₂.polytopeDim := by
        rw [Subgrid.gridDim_def, Subgrid.polytopeDim_def, Finset.card_eq_sum_ones,
          Finset.sum_filter]
        exact Finset.sum_le_sum fun i _ ↦ by split_ifs with hi <;> omega
      have hpdim : S₂.polytopeDim = 2 := by rw [faceSubgrid_polytopeDim]; omega
      omega
    have hw₁_snk : IsSinkIn O_grid S₂ (ve.symm u₁).1 := by
      refine ⟨(prodSimplexVertexEquiv_mem_faceSet_iff n hn hσ (ve.symm u₁)).mpr
        (by simpa [ve] using hu₁.1), fun w hw hadj ↦ ?_⟩
      let wv : (simplexGrid n).verts := ⟨w, Subgrid.verts_mono hS₂_le hw⟩
      have hw_face : (ve wv).1 ∈ (GeomHPolytope.prodSimplex n).faceSet σ :=
        (prodSimplexVertexEquiv_mem_faceSet_iff n hn hσ wv).mp hw
      have hadj_p := (prodSimplexVertexEquiv_adj_iff n hn (ve.symm u₁) wv).mp hadj
      simpa [O_poly, ve, wv] using hu₁.2 (ve wv) hw_face (by simpa [ve] using hadj_p)
    have hw₂_snk : IsSinkIn O_grid S₂ (ve.symm u₂).1 := by
      refine ⟨(prodSimplexVertexEquiv_mem_faceSet_iff n hn hσ (ve.symm u₂)).mpr
        (by simpa [ve] using hu₂.1), fun w hw hadj ↦ ?_⟩
      let wv : (simplexGrid n).verts := ⟨w, Subgrid.verts_mono hS₂_le hw⟩
      have hw_face : (ve wv).1 ∈ (GeomHPolytope.prodSimplex n).faceSet σ :=
        (prodSimplexVertexEquiv_mem_faceSet_iff n hn hσ wv).mp hw
      have hadj_p := (prodSimplexVertexEquiv_adj_iff n hn (ve.symm u₂) wv).mp hadj
      simpa [O_poly, ve, wv] using hu₂.2 (ve wv) hw_face (by simpa [ve] using hadj_p)
    let er := e.symm.restrictSubgrid S₂ hS₂_le
    have hback_le : e.symm.mapSubgrid S₂ hS₂_le ≤ B.toSubgrid :=
      (e.symm.mapSubgrid_le S₂ hS₂_le).trans hS
    have hback_gdim : (e.symm.mapSubgrid S₂ hS₂_le).gridDim ≤ 2 :=
      er.gridDim_eq ▸ hS₂_dim
    have hback_eq := B.unique_sink_of_gridDim_le_two hback_le hback_gdim
      ((er.isSinkIn_iff ⟨(ve.symm u₁).1, hw₁_snk.1⟩).mp hw₁_snk)
      ((er.isSinkIn_iff ⟨(ve.symm u₂).1, hw₂_snk.1⟩).mp hw₂_snk)
    have hsub_eq : (⟨(ve.symm u₁).1, hw₁_snk.1⟩ : S₂.verts) = ⟨(ve.symm u₂).1, hw₂_snk.1⟩ :=
      er.toEquiv.injective (Subtype.ext hback_eq)
    have hval_eq : (ve.symm u₁).1 = (ve.symm u₂).1 :=
      congrArg (fun z : S₂.verts ↦ z.1) hsub_eq
    exact hu₁₂ (ve.symm.injective (Subtype.ext hval_eq))

end Papers.arxiv_2604_04097
