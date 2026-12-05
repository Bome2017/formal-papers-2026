module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sichen Wang, "A Bound Below 2.8 for Tuza's
   Conjecture", arXiv:2609.13831, https://arxiv.org/abs/2609.13831. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2609_13831.RandomBipartition

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The General Bound `τ(G) ≤ (165 / 59) ν(G)` (Section 3 and Main Theorem)

This module formalizes Section 3 and Theorem 1 of Sichen Wang, *A Bound Below 2.8 for Tuza's
Conjecture* (`arXiv:2609.13831`, `Tuza.tex:40-45`, `109-163`):
* `typeTriangles`: triangles of type `j` (containing exactly `j` old edges).
* `inequality_I1`: `τ(G) ≤ 3n - a` via Haxell's pairing books and Lemma 2.2.
* `inequality_I2`: `τ(G) ≤ (3/2)n + (5/2)a + (3/2)b - c + (3/8)h` from the
  random bipartition bound of `RandomBipartition.lean`.
* `inequality_I3`: `τ(G) ≤ 3n - c - d` via three-page books and Lemma 2.2.
* `inequality_I4`: `τ(G) ≤ 3n - b + (9/4)c + (3/2)d - (1/4)h` via Lemma 2.3.
* `tuza_bound_nat` and `theorem_main` (`\label{thm:main}`, Theorem 1):
  `59 * τ(G) ≤ 165 * ν(G)` and `(τ(G) : ℚ) ≤ (165 / 59) * (ν(G) : ℚ)`.
* `remark_weights_optimal_witness` and `remark_weights_optimal` (`Tuza.tex:161-163`):
  optimality of the weights `(20, 8, 19, 12)` for the linear system `(I1)`–`(I4)`.
* Concrete tight-constant witnesses `K₄` and `K₅` (`Tuza.tex:36`).
-/

public section

namespace Papers.arxiv_2609_13831

open Finset SimpleGraph

section TypeTriangles

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The family of triangles of `G` of type `j` with respect to old edge set `O`: those containing
exactly `j` edges of `O`. -/
def typeTriangles (G : SimpleGraph V) [DecidableRel G.Adj]
    (O : Finset (Sym2 V)) (j : ℕ) : Finset (Finset V) :=
  (G.cliqueFinset 3).filter (fun t => #(triEdges t ∩ O) = j)

/-- Membership characterization for `typeTriangles`. -/
@[simp]
theorem mem_typeTriangles_iff {G : SimpleGraph V} [DecidableRel G.Adj]
    {O : Finset (Sym2 V)} {j : ℕ} {t : Finset V} :
    t ∈ typeTriangles G O j ↔ G.IsNClique 3 t ∧ #(triEdges t ∩ O) = j := by
  simp [typeTriangles]

/-- A triangle of `G` has type 0 iff it is edge-disjoint from `O`. No type-0 triangles exist
when `O = packingEdges P` for a maximal packing `P` of `G`. -/
theorem no_type_zero_of_maximal {G : SimpleGraph V} [DecidableRel G.Adj]
    {P : Finset (Finset V)} (hP : IsMaximalFamilyPacking G (G.cliqueFinset 3) P)
    {t : Finset V} (ht : t ∈ G.cliqueFinset 3) :
    1 ≤ #(triEdges t ∩ packingEdges P) := by
  obtain ⟨e, het, heP⟩ := hP.exists_mem_packingEdges (fun s hs => mem_cliqueFinset_iff.mp hs) ht
  exact Finset.card_pos.mpr ⟨e, Finset.mem_inter.mpr ⟨het, heP⟩⟩

/-- Lifting a triangle transversal of `G - X` to `G` by adjoining `X`. -/
theorem minTriangleTransversal_le_card_add_deleteEdges {G : SimpleGraph V} [DecidableRel G.Adj]
    {X : Finset (Sym2 V)} (hX : ∀ e ∈ X, e ∈ G.edgeSet)
    [DecidableRel (G.deleteEdges (X : Set (Sym2 V))).Adj] :
    G.minTriangleTransversal ≤ #X + (G.deleteEdges (X : Set (Sym2 V))).minTriangleTransversal := by
  obtain ⟨E', hE', hE'_card⟩ :=
    (G.deleteEdges (X : Set (Sym2 V))).exists_isTriangleTransversal_card_eq_minTriangleTransversal
  have htrans : G.IsTriangleTransversal (X ∪ E') := by
    rw [← isFamilyTransversal_cliqueFinset_iff]
    apply IsFamilyTransversal.mk
    · intro e he
      rcases Finset.mem_union.mp he with heX | heE'
      · exact hX e heX
      · exact SimpleGraph.edgeSet_mono (G.deleteEdges_le _) (hE'.mem_edgeSet heE')
    · intro t ht
      by_cases hhit : ¬ Disjoint (triEdges t) X
      · rw [Finset.not_disjoint_iff] at hhit
        obtain ⟨e, het, heX⟩ := hhit
        exact ⟨e, Finset.mem_union_left _ heX, het⟩
      · push Not at hhit
        have ht' : (G.deleteEdges (X : Set (Sym2 V))).IsNClique 3 t :=
          isNClique_deleteEdges_iff.mpr ⟨mem_cliqueFinset_iff.mp ht, hhit⟩
        obtain ⟨e, heE', het⟩ :=
          (isFamilyTransversal_cliqueFinset_iff.mpr hE').hits (mem_cliqueFinset_iff.mpr ht')
        exact ⟨e, Finset.mem_union_right _ heE', het⟩
  calc
    G.minTriangleTransversal ≤ #(X ∪ E') := htrans.minTriangleTransversal_le
    _ ≤ #X + #E' := Finset.card_union_le _ _
    _ = #X + (G.deleteEdges (X : Set (Sym2 V))).minTriangleTransversal := by rw [hE'_card]

end TypeTriangles

section FourInequalities

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- **Inequality (I1)** (`\label{eq:I1}`, `Tuza.tex:114-117`):
Given a maximum triangle packing `P` of `G` and a packing `A` of type-1 triangles with respect to
`O = packingEdges P`, we have `τ(G) + |A| ≤ 3|P|`. -/
theorem inequality_I1 {G : SimpleGraph V} [DecidableRel G.Adj]
    {P A : Finset (Finset V)}
    (hP : IsMaxFamilyPacking G (G.cliqueFinset 3) P)
    (hA : IsFamilyPacking G (typeTriangles G (packingEdges P) 1) A) :
    G.minTriangleTransversal + #A ≤ 3 * #P := by
  classical
  set O := packingEdges P
  -- Every `t ∈ A` has a unique old edge in `O`, hence meets a unique `s ∈ P`.
  have hA_uniq_old : ∀ t ∈ A, ∃! e, e ∈ triEdges t ∧ e ∈ O := by
    intro t ht
    obtain ⟨e, he⟩ := Finset.card_eq_one.mp (mem_typeTriangles_iff.mp (hA.subset ht)).2
    refine ⟨e, ?_, fun e' he' => ?_⟩
    · exact Finset.mem_inter.mp (by rw [he]; exact mem_singleton_self e)
    · have : e' ∈ triEdges t ∩ O := Finset.mem_inter.mpr he'
      rw [he, mem_singleton] at this
      exact this
  have hA_not_P : Disjoint A P := by
    rw [Finset.disjoint_left]
    intro t htA htP
    have h1 := (mem_typeTriangles_iff.mp (hA.subset htA)).2
    have hsub : triEdges t ⊆ O := fun e he => mem_packingEdges_iff.mpr ⟨t, htP, he⟩
    have h3 : #(triEdges t ∩ O) = 3 := by
      rw [Finset.inter_eq_left.mpr hsub]
      exact card_triEdges_of_card_three (hP.packing.isEdgeDisjoint.isNClique htP).card_eq
    omega
  -- No two distinct members of `A` meet the same member of `P`.
  have hA_inj_P : ∀ s ∈ P, ∀ t₁ ∈ A, ∀ t₂ ∈ A,
      (∃ e₁ ∈ triEdges t₁, e₁ ∈ triEdges s) → (∃ e₂ ∈ triEdges t₂, e₂ ∈ triEdges s) →
      t₁ = t₂ := by
    intro s hsP t₁ ht₁ t₂ ht₂ ⟨e₁, he₁t₁, he₁s⟩ ⟨e₂, he₂t₂, he₂s⟩
    by_contra hne
    have hdisj_erase : ∀ t ∈ A, ∀ e ∈ triEdges t, e ∈ triEdges s →
        ∀ r ∈ P.erase s, Disjoint (triEdges t) (triEdges r) := by
      intro t htA e het hes r hr
      obtain ⟨hrs, hrP⟩ := Finset.mem_erase.mp hr
      rw [Finset.disjoint_left]
      intro f hft hfr
      obtain ⟨_, _, huniq⟩ := hA_uniq_old t htA
      have hfe : f = e :=
        (huniq f ⟨hft, mem_packingEdges_iff.mpr ⟨r, hrP, hfr⟩⟩).trans
          (huniq e ⟨het, mem_packingEdges_iff.mpr ⟨s, hsP, hes⟩⟩).symm
      exact hrs (eq_of_mem_triEdges_of_packing hP.packing.isEdgeDisjoint hrP hsP hfr (hfe ▸ hes))
    let P' : Finset (Finset V) := insert t₁ (insert t₂ (P.erase s))
    have ht₁_not_er : t₁ ∉ P.erase s :=
      fun h => Finset.disjoint_left.mp hA_not_P ht₁ (Finset.mem_of_mem_erase h)
    have ht₂_not_er : t₂ ∉ P.erase s :=
      fun h => Finset.disjoint_left.mp hA_not_P ht₂ (Finset.mem_of_mem_erase h)
    have hP'_pack : IsFamilyPacking G (G.cliqueFinset 3) P' := by
      apply IsFamilyPacking.mk
      · intro r hr
        simp only [P', mem_insert] at hr
        rcases hr with rfl | rfl | hr
        · exact mem_cliqueFinset_iff.mpr (hA.isEdgeDisjoint.isNClique ht₁)
        · exact mem_cliqueFinset_iff.mpr (hA.isEdgeDisjoint.isNClique ht₂)
        · exact hP.packing.subset (Finset.mem_of_mem_erase hr)
      · rw [isEdgeDisjointTriangleFamily_def]
        refine ⟨fun r hr => ?_, fun r₁ hr₁ r₂ hr₂ hrne => ?_⟩
        · simp only [P', mem_insert] at hr
          rcases hr with rfl | rfl | hr
          · exact hA.isEdgeDisjoint.isNClique ht₁
          · exact hA.isEdgeDisjoint.isNClique ht₂
          · exact hP.packing.isEdgeDisjoint.isNClique (Finset.mem_of_mem_erase hr)
        · simp only [P', mem_coe, mem_insert] at hr₁ hr₂
          rcases hr₁ with h1 | h1 | hr₁ <;> rcases hr₂ with h2 | h2 | hr₂
          · exact absurd (h1.trans h2.symm) hrne
          · rw [h1, h2]; exact hA.isEdgeDisjoint.card_inter_le_one ht₁ ht₂ hne
          · rw [h1]
            exact disjoint_triEdges_iff_card_inter_le_one.mp
              (hdisj_erase t₁ ht₁ e₁ he₁t₁ he₁s _ hr₂)
          · rw [h1, h2]; exact hA.isEdgeDisjoint.card_inter_le_one ht₂ ht₁ (Ne.symm hne)
          · exact absurd (h1.trans h2.symm) hrne
          · rw [h1]
            exact disjoint_triEdges_iff_card_inter_le_one.mp
              (hdisj_erase t₂ ht₂ e₂ he₂t₂ he₂s _ hr₂)
          · rw [h2]
            exact disjoint_triEdges_iff_card_inter_le_one.mp
              (hdisj_erase t₁ ht₁ e₁ he₁t₁ he₁s _ hr₁).symm
          · rw [h2]
            exact disjoint_triEdges_iff_card_inter_le_one.mp
              (hdisj_erase t₂ ht₂ e₂ he₂t₂ he₂s _ hr₁).symm
          · exact hP.packing.isEdgeDisjoint.card_inter_le_one
              (Finset.mem_of_mem_erase hr₁) (Finset.mem_of_mem_erase hr₂) hrne
    have hcard : #P' = #P + 1 := by
      have h1 : t₁ ∉ insert t₂ (P.erase s) := by simp [hne, ht₁_not_er]
      rw [show P' = insert t₁ (insert t₂ (P.erase s)) from rfl,
        Finset.card_insert_of_notMem h1, Finset.card_insert_of_notMem ht₂_not_er,
        Finset.card_erase_of_mem hsP]
      have hpos : 1 ≤ #P := Finset.card_pos.mpr ⟨s, hsP⟩
      omega
    have hle := hP.card_le hP'_pack
    omega
  -- Build one book per `s ∈ P`: 2-page `{s, t}` if paired with `t ∈ A`, else 1-page `{s}`.
  have htri_ne : ∀ s ∈ P, (triEdges s).Nonempty := fun s hs =>
    Finset.card_pos.mp
      (by rw [card_triEdges_of_card_three (hP.packing.isEdgeDisjoint.isNClique hs).card_eq]; omega)
  let mkBook : {s // s ∈ P} → Book V := fun s =>
    if h : ∃ t ∈ A, ∃ e ∈ triEdges t, e ∈ triEdges s.1 then
      ⟨h.choose_spec.2.choose, {s.1, h.choose}⟩
    else
      ⟨(htri_ne s.1 s.2).choose, {s.1}⟩
  let ℬ : Finset (Book V) := P.attach.image mkBook
  have hmk_inter_P : ∀ x : {s // s ∈ P}, (mkBook x).pages ∩ P = {x.1} := by
    intro x
    ext r
    simp only [mkBook, mem_inter, mem_singleton]
    split_ifs with h
    · simp only [mem_insert, mem_singleton]
      constructor
      · rintro ⟨rfl | rfl, hrP⟩
        · rfl
        · exact absurd h.choose_spec.1 (Finset.disjoint_right.mp hA_not_P hrP)
      · rintro rfl; exact ⟨Or.inl rfl, x.2⟩
    · simp only [mem_singleton]
      exact ⟨fun hr => hr.1, fun hr => ⟨hr, hr ▸ x.2⟩⟩
  have hmk_inj : Function.Injective mkBook := by
    intro x y hxy
    have h1 : ({x.1} : Finset (Finset V)) = {y.1} := by
      rw [← hmk_inter_P x, ← hmk_inter_P y, hxy]
    exact Subtype.ext (Finset.singleton_injective h1)
  have hcard_ℬ : #ℬ = #P := by
    rw [show ℬ = P.attach.image mkBook from rfl, Finset.card_image_of_injective _ hmk_inj,
      Finset.card_attach]
  have hvalid : ∀ B ∈ ℬ, B.IsValid G := by
    intro B hB
    obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hB
    simp only [mkBook]
    split_ifs with h
    · have htA : h.choose ∈ A := h.choose_spec.1
      have he_spec := h.choose_spec.2.choose_spec
      refine Book.IsValid.mk ⟨x.1, by simp⟩ ?_
      intro r hr
      simp only [mem_insert, mem_singleton] at hr
      rcases hr with rfl | rfl
      · exact ⟨hP.packing.isEdgeDisjoint.isNClique x.2, he_spec.2⟩
      · exact ⟨hA.isEdgeDisjoint.isNClique htA, he_spec.1⟩
    · refine Book.IsValid.mk ⟨x.1, by simp⟩ ?_
      intro r hr
      rw [mem_singleton.mp hr]
      exact ⟨hP.packing.isEdgeDisjoint.isNClique x.2, (htri_ne x.1 x.2).choose_spec⟩
  have hle2 : ∀ B ∈ ℬ, #B.pages ≤ 2 := by
    intro B hB
    obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hB
    simp only [mkBook]
    split_ifs
    · exact card_le_two
    · simp
  have hle3 : ∀ B ∈ ℬ, #B.pages ≤ 3 := fun B hB => (hle2 B hB).trans (by omega)
  have hdisj : (ℬ : Set (Book V)).Pairwise fun B₁ B₂ => Disjoint B₁.support B₂.support := by
    intro B₁ hB₁ B₂ hB₂ hne
    obtain ⟨x₁, _, rfl⟩ := Finset.mem_image.mp hB₁
    obtain ⟨x₂, _, rfl⟩ := Finset.mem_image.mp hB₂
    have hxne : x₁.1 ≠ x₂.1 := fun h => hne (congrArg mkBook (Subtype.ext h))
    rw [Finset.disjoint_left]
    intro f hf₁ hf₂
    obtain ⟨r₁, hr₁, hfr₁⟩ := Book.mem_support_iff.mp hf₁
    obtain ⟨r₂, hr₂, hfr₂⟩ := Book.mem_support_iff.mp hf₂
    have hpage : ∀ (x : {s // s ∈ P}) (r : Finset V), r ∈ (mkBook x).pages →
        r = x.1 ∨ (r ∈ A ∧ ∃ e ∈ triEdges r, e ∈ triEdges x.1) := by
      intro x r hr
      simp only [mkBook] at hr
      split_ifs at hr with h
      · simp only [mem_insert, mem_singleton] at hr
        rcases hr with rfl | rfl
        · exact Or.inl rfl
        · exact Or.inr ⟨h.choose_spec.1, h.choose_spec.2⟩
      · exact Or.inl (mem_singleton.mp hr)
    rcases hpage x₁ r₁ hr₁ with rfl | ⟨hr₁A, e₁, he₁r₁, he₁x₁⟩ <;>
      rcases hpage x₂ r₂ hr₂ with rfl | ⟨hr₂A, e₂, he₂r₂, he₂x₂⟩
    · exact hxne (eq_of_mem_triEdges_of_packing hP.packing.isEdgeDisjoint x₁.2 x₂.2 hfr₁ hfr₂)
    · obtain ⟨_, _, huniq⟩ := hA_uniq_old r₂ hr₂A
      have hfe : f = e₂ :=
        (huniq f ⟨hfr₂, mem_packingEdges_iff.mpr ⟨x₁.1, x₁.2, hfr₁⟩⟩).trans
          (huniq e₂ ⟨he₂r₂, mem_packingEdges_iff.mpr ⟨x₂.1, x₂.2, he₂x₂⟩⟩).symm
      exact hxne (eq_of_mem_triEdges_of_packing hP.packing.isEdgeDisjoint x₁.2 x₂.2
        hfr₁ (hfe ▸ he₂x₂))
    · obtain ⟨_, _, huniq⟩ := hA_uniq_old r₁ hr₁A
      have hfe : f = e₁ :=
        (huniq f ⟨hfr₁, mem_packingEdges_iff.mpr ⟨x₂.1, x₂.2, hfr₂⟩⟩).trans
          (huniq e₁ ⟨he₁r₁, mem_packingEdges_iff.mpr ⟨x₁.1, x₁.2, he₁x₁⟩⟩).symm
      exact hxne (eq_of_mem_triEdges_of_packing hP.packing.isEdgeDisjoint x₁.2 x₂.2
        (hfe ▸ he₁x₁) hfr₂)
    · have hr_eq : r₁ = r₂ := eq_of_mem_triEdges_of_packing hA.isEdgeDisjoint hr₁A hr₂A hfr₁ hfr₂
      subst hr_eq
      obtain ⟨_, _, huniq⟩ := hA_uniq_old r₁ hr₁A
      have he_eq : e₁ = e₂ :=
        (huniq e₁ ⟨he₁r₁, mem_packingEdges_iff.mpr ⟨x₁.1, x₁.2, he₁x₁⟩⟩).trans
          (huniq e₂ ⟨he₂r₂, mem_packingEdges_iff.mpr ⟨x₂.1, x₂.2, he₂x₂⟩⟩).symm
      exact hxne (eq_of_mem_triEdges_of_packing hP.packing.isEdgeDisjoint x₁.2 x₂.2
        he₁x₁ (he_eq ▸ he₂x₂))
  have hmax : ∀ f : Book V → Finset V, (∀ B ∈ ℬ, f B ∈ B.pages) →
      IsMaximalFamilyPacking G (G.cliqueFinset 3) (ℬ.image f) := by
    intro f hf
    have hpack : IsFamilyPacking G (G.cliqueFinset 3) (ℬ.image f) := by
      apply IsFamilyPacking.mk
      · intro r hr
        obtain ⟨B, hB, rfl⟩ := Finset.mem_image.mp hr
        exact mem_cliqueFinset_iff.mpr ((hvalid B hB).isNClique (hf B hB))
      · rw [isEdgeDisjointTriangleFamily_def]
        refine ⟨fun r hr => ?_, fun r₁ hr₁ r₂ hr₂ hne => ?_⟩
        · obtain ⟨B, hB, rfl⟩ := Finset.mem_image.mp hr
          exact (hvalid B hB).isNClique (hf B hB)
        · obtain ⟨B₁, hB₁, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hr₁)
          obtain ⟨B₂, hB₂, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hr₂)
          have hBne : B₁ ≠ B₂ := fun h => hne (by subst h; rfl)
          exact disjoint_triEdges_iff_card_inter_le_one.mp
            ((hdisj hB₁ hB₂ hBne).mono
              (fun e he => Book.mem_support_iff.mpr ⟨_, hf B₁ hB₁, he⟩)
              (fun e he => Book.mem_support_iff.mpr ⟨_, hf B₂ hB₂, he⟩))
    have hinj : Set.InjOn f (ℬ : Set (Book V)) := by
      intro B₁ hB₁ B₂ hB₂ heq
      by_contra hBne
      have hB₁' : B₁ ∈ ℬ := Finset.mem_coe.mp hB₁
      have hB₂' : B₂ ∈ ℬ := Finset.mem_coe.mp hB₂
      have hcl := (hvalid B₁ hB₁').isNClique (hf B₁ hB₁')
      obtain ⟨e, he⟩ := Finset.card_pos.mp
        (by rw [card_triEdges_of_card_three hcl.card_eq]; omega : 0 < #(triEdges (f B₁)))
      exact Finset.disjoint_left.mp (hdisj hB₁' hB₂' hBne)
        (Book.mem_support_iff.mpr ⟨_, hf B₁ hB₁', he⟩)
        (Book.mem_support_iff.mpr ⟨_, hf B₂ hB₂', heq ▸ he⟩)
    have hcard_im : #(ℬ.image f) = #P := by
      rw [Finset.card_image_of_injOn hinj, hcard_ℬ]
    exact (isMaxFamilyPacking_of_card_eq hP hpack hcard_im).isMaximal
  -- Count 2-page books = `#A`
  have hcard_2 : #(ℬ.filter (fun B => #B.pages = 2)) = #A := by
    have h2_iff : ∀ x : {s // s ∈ P},
        #(mkBook x).pages = 2 ↔ ∃ t ∈ A, ∃ e ∈ triEdges t, e ∈ triEdges x.1 := by
      intro x
      simp only [mkBook]
      split_ifs with h
      · have hne : x.1 ≠ h.choose :=
          fun heq => Finset.disjoint_right.mp hA_not_P x.2 (heq ▸ h.choose_spec.1)
        dsimp only
        rw [Finset.card_pair hne]
        exact ⟨fun _ => h, fun _ => rfl⟩
      · dsimp only
        rw [card_singleton]
        exact ⟨fun hc => by omega, fun h' => absurd h' h⟩
    refine Finset.card_bij
      (fun B hB =>
        let h := Finset.mem_image.mp (Finset.mem_filter.mp hB).1
        ((h2_iff h.choose).mp (h.choose_spec.2.symm ▸ (Finset.mem_filter.mp hB).2)).choose)
      ?_ ?_ ?_
    · intro B hB
      have h := Finset.mem_image.mp (Finset.mem_filter.mp hB).1
      exact ((h2_iff h.choose).mp
        (h.choose_spec.2.symm ▸ (Finset.mem_filter.mp hB).2)).choose_spec.1
    · intro B₁ hB₁ B₂ hB₂ heq
      have h₁ := Finset.mem_image.mp (Finset.mem_filter.mp hB₁).1
      have h₂ := Finset.mem_image.mp (Finset.mem_filter.mp hB₂).1
      have hs₁ :=
        ((h2_iff h₁.choose).mp (h₁.choose_spec.2.symm ▸ (Finset.mem_filter.mp hB₁).2)).choose_spec
      have hs₂ :=
        ((h2_iff h₂.choose).mp (h₂.choose_spec.2.symm ▸ (Finset.mem_filter.mp hB₂).2)).choose_spec
      obtain ⟨e₁, he₁t, he₁x₁⟩ := hs₁.2
      obtain ⟨e₂, he₂t, he₂x₂⟩ := hs₂.2
      dsimp only at heq
      rw [← heq] at he₂t
      obtain ⟨_, _, huniq⟩ := hA_uniq_old _ hs₁.1
      have he_eq : e₁ = e₂ :=
        (huniq e₁ ⟨he₁t, mem_packingEdges_iff.mpr ⟨h₁.choose.1, h₁.choose.2, he₁x₁⟩⟩).trans
          (huniq e₂ ⟨he₂t, mem_packingEdges_iff.mpr ⟨h₂.choose.1, h₂.choose.2, he₂x₂⟩⟩).symm
      have hx_eq : h₁.choose = h₂.choose :=
        Subtype.ext (eq_of_mem_triEdges_of_packing hP.packing.isEdgeDisjoint
          h₁.choose.2 h₂.choose.2 he₁x₁ (he_eq ▸ he₂x₂))
      rw [← h₁.choose_spec.2, ← h₂.choose_spec.2, hx_eq]
    · intro t htA
      obtain ⟨e, ⟨het, heO⟩, _⟩ := hA_uniq_old t htA
      obtain ⟨s, hsP, hes⟩ := mem_packingEdges_iff.mp heO
      let x : {s // s ∈ P} := ⟨s, hsP⟩
      have hB_mem : mkBook x ∈ ℬ.filter (fun B => #B.pages = 2) :=
        Finset.mem_filter.mpr
          ⟨Finset.mem_image.mpr ⟨x, Finset.mem_attach _ _, rfl⟩,
           (h2_iff x).mpr ⟨t, htA, e, het, hes⟩⟩
      refine ⟨mkBook x, hB_mem, ?_⟩
      have h := Finset.mem_image.mp (Finset.mem_filter.mp hB_mem).1
      have hs_eq : h.choose.1 = s := congrArg Subtype.val (hmk_inj h.choose_spec.2)
      have hspec :=
        ((h2_iff h.choose).mp (h.choose_spec.2.symm ▸ (Finset.mem_filter.mp hB_mem).2)).choose_spec
      obtain ⟨e', he't, he'x⟩ := hspec.2
      exact hA_inj_P s hsP _ hspec.1 t htA ⟨e', he't, hs_eq ▸ he'x⟩ ⟨e, het, hes⟩
  have htau := lemma_books hvalid hle3 hdisj (fun t ht => mem_cliqueFinset_iff.mp ht) hmax
  rw [familyTransversalNumber_cliqueFinset] at htau
  have hsum : (∑ B ∈ ℬ, (4 - #B.pages)) + #(ℬ.filter (fun B => #B.pages = 2)) = 3 * #ℬ := by
    have hpt : ∀ B ∈ ℬ, (4 - #B.pages) + (if #B.pages = 2 then 1 else 0) = 3 := by
      intro B hB
      have hpos : 1 ≤ #B.pages := Finset.card_pos.mpr (hvalid B hB).nonempty
      have hle := hle2 B hB
      split_ifs <;> omega
    have hadd : (∑ B ∈ ℬ, (4 - #B.pages)) + (∑ B ∈ ℬ, if #B.pages = 2 then 1 else 0) =
        ∑ _B ∈ ℬ, 3 := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl hpt
    rw [← Finset.card_filter, Finset.sum_const, smul_eq_mul, mul_comm] at hadd
    exact hadd
  rw [hcard_2, hcard_ℬ] at hsum
  omega

/-- **Inequality (I3)** (`\label{eq:I3}`, `Tuza.tex:145-148`) on `G'`:
For a lexicographically optimal packing `P'` in `G'` with type-2 part `B* = P'.filter (· ∈ ℱ₂)`,
maximum packing `Q` in `𝒮 = ℱ(G' - B(P'))`, and packing `Q₁` in `𝒮_Q`, we have
`τ(G') + |Q| + |Q₁| ≤ 3|P'|`. -/
theorem inequality_I3_sub {G' : SimpleGraph V} [DecidableRel G'.Adj]
    {O' : Finset (Sym2 V)}
    (h23 : ∀ t ∈ G'.cliqueFinset 3, #(triEdges t ∩ (G'.edgeFinset \ O')) ≤ 1)
    {P' : Finset (Finset V)}
    (hP'_pack : IsFamilyPacking G' (G'.cliqueFinset 3) P')
    (hP'_lex : ∀ T : Finset (Finset V), IsFamilyPacking G' (G'.cliqueFinset 3) T →
      #(T.filter (· ∈ coloredTriangles G' (G'.edgeFinset \ O'))) ≤
        #(P'.filter (· ∈ coloredTriangles G' (G'.edgeFinset \ O'))) ∧
      (#(T.filter (· ∈ coloredTriangles G' (G'.edgeFinset \ O'))) =
          #(P'.filter (· ∈ coloredTriangles G' (G'.edgeFinset \ O'))) →
        #T ≤ #P'))
    {Q Q₁ : Finset (Finset V)}
    (hQ : IsMaxFamilyPacking (G'.deleteEdges (blueEdges P' (G'.edgeFinset \ O') : Set (Sym2 V)))
      (coloredTriangles (G'.deleteEdges (blueEdges P' (G'.edgeFinset \ O') : Set (Sym2 V)))
        (G'.edgeFinset \ O')) Q)
    (hQ₁ : IsFamilyPacking (G'.deleteEdges (blueEdges P' (G'.edgeFinset \ O') : Set (Sym2 V)))
      (survivingTriangles (G'.deleteEdges (blueEdges P' (G'.edgeFinset \ O') : Set (Sym2 V)))
        (G'.edgeFinset \ O') Q) Q₁) :
    G'.minTriangleTransversal + #Q + #Q₁ ≤ 3 * #P' := by
  classical
  set R : Finset (Sym2 V) := G'.edgeFinset \ O'
  set ℱ₂ : Finset (Finset V) := coloredTriangles G' R
  set Bstar : Finset (Finset V) := P'.filter (· ∈ ℱ₂)
  set H₁ : SimpleGraph V := G'.deleteEdges (blueEdges P' R : Set (Sym2 V))
  set 𝒮 : Finset (Finset V) := coloredTriangles H₁ R
  have hBstar_max : IsMaxFamilyPacking G' ℱ₂ Bstar := by
    rw [isMaxFamilyPacking_def]
    refine ⟨IsFamilyPacking.mk (fun t ht => (Finset.mem_filter.mp ht).2)
      (hP'_pack.isEdgeDisjoint.subset (Finset.filter_subset _ _)), fun T hT => ?_⟩
    have hT_G' : IsFamilyPacking G' (G'.cliqueFinset 3) T :=
      IsFamilyPacking.mk (fun t ht => mem_cliqueFinset_iff.mpr (isNClique_of_mem_coloredTriangles
        (hT.subset ht))) hT.isEdgeDisjoint
    have hTf : T.filter (· ∈ ℱ₂) = T := Finset.filter_true_of_mem (fun t ht => hT.subset ht)
    rw [← hTf]
    exact (hP'_lex T hT_G').1
  have h𝒮_sub_surv : 𝒮 ⊆ survivingTriangles G' R Bstar := by
    intro t ht
    obtain ⟨htcl, h1⟩ := mem_coloredTriangles_iff.mp ht
    obtain ⟨htG', hdisjBP'⟩ := isNClique_deleteEdges_iff.mp htcl
    refine mem_survivingTriangles_iff.mpr ⟨mem_coloredTriangles_iff.mpr ⟨htG', h1⟩, ?_⟩
    exact hdisjBP'.mono_right (fun e he =>
      mem_blueEdges_iff.mpr
        ⟨let ⟨⟨s, hsB, hes⟩, _⟩ := mem_blueEdges_iff.mp he
         ⟨s, (Finset.mem_filter.mp hsB).1, hes⟩, (mem_blueEdges_iff.mp he).2⟩)
  have hQ_sub_𝒮 : Q ⊆ 𝒮 := hQ.packing.subset
  have hQ₁_sub_𝒮 : Q₁ ⊆ 𝒮 := hQ₁.subset.trans (survivingTriangles_subset R Q)
  have hQ_G' : IsFamilyPacking G' (survivingTriangles G' R Bstar) Q :=
    IsFamilyPacking.mk (hQ_sub_𝒮.trans h𝒮_sub_surv)
      (hQ.packing.isEdgeDisjoint.mono (G'.deleteEdges_le _))
  have hQ₁_G' : IsFamilyPacking G' (survivingTriangles G' R Bstar) Q₁ :=
    IsFamilyPacking.mk (hQ₁_sub_𝒮.trans h𝒮_sub_surv)
      (hQ₁.isEdgeDisjoint.mono (G'.deleteEdges_le _))
  have hQ_sub_F : Q ⊆ ℱ₂ := hQ_G'.subset.trans (survivingTriangles_subset R Bstar)
  have hQ₁_sub_F : Q₁ ⊆ ℱ₂ := hQ₁_G'.subset.trans (survivingTriangles_subset R Bstar)
  have hRQ_sub_RB : redEdges Q R ⊆ redEdges Bstar R := fun e he => by
    obtain ⟨⟨t, htQ, het⟩, heR⟩ := mem_redEdges_iff.mp he
    exact red_edge_mem_redEdges_of_mem_surviving hBstar_max (hQ_G'.subset htQ) het heR
  have hRQ₁_sub_RQ : redEdges Q₁ R ⊆ redEdges Q R := fun e he => by
    obtain ⟨⟨t, htQ₁, het⟩, heR⟩ := mem_redEdges_iff.mp he
    exact red_edge_mem_redEdges_of_mem_surviving hQ (hQ₁.subset htQ₁) het heR
  have hdisj_BQ : Disjoint Bstar Q := Finset.disjoint_left.mpr fun s hsB hsQ =>
    not_mem_survivingTriangles_of_mem hBstar_max.packing hsB (hQ_G'.subset hsQ)
  have hdisj_BQ₁ : Disjoint Bstar Q₁ := Finset.disjoint_left.mpr fun s hsB hsQ₁ =>
    not_mem_survivingTriangles_of_mem hBstar_max.packing hsB (hQ₁_G'.subset hsQ₁)
  have hdisj_QQ₁ : Disjoint Q Q₁ := Finset.disjoint_left.mpr fun s hsQ hsQ₁ =>
    not_mem_survivingTriangles_of_mem hQ.packing hsQ (hQ₁.subset hsQ₁)
  -- Build `#Bstar` books on spines `e ∈ redEdges Bstar R` and `#(P' \ Bstar)` 1-page books.
  let ℬred : Finset (Book V) :=
    (redEdges Bstar R).image fun e => ⟨e, (Bstar ∪ Q ∪ Q₁).filter (fun t => e ∈ triEdges t)⟩
  have htri_ne : ∀ s ∈ P' \ Bstar, (triEdges s).Nonempty := fun s hs =>
    Finset.card_pos.mp
      (by rw [card_triEdges_of_card_three
        (hP'_pack.isEdgeDisjoint.isNClique (Finset.mem_sdiff.mp hs).1).card_eq]; omega)
  let mkT3 : {s // s ∈ P' \ Bstar} → Book V := fun s => ⟨(htri_ne s.1 s.2).choose, {s.1}⟩
  let ℬt3 : Finset (Book V) := (P' \ Bstar).attach.image mkT3
  let ℬ : Finset (Book V) := ℬred ∪ ℬt3
  -- Every triangle in `P' \ Bstar` is type-3: all its edges lie outside `R`,
  -- hence in `blueEdges P' R`.
  have ht3_blue : ∀ s ∈ P' \ Bstar, ∀ e ∈ triEdges s, e ∉ R := by
    intro s hs e hes heR
    obtain ⟨hsP', hsNotB⟩ := Finset.mem_sdiff.mp hs
    have hcl := hP'_pack.isEdgeDisjoint.isNClique hsP'
    have hle1 := h23 s (mem_cliqueFinset_iff.mpr hcl)
    have hpos : 0 < #(triEdges s ∩ R) := Finset.card_pos.mpr ⟨e, Finset.mem_inter.mpr ⟨hes, heR⟩⟩
    have h1 : #(triEdges s ∩ R) = 1 := by omega
    exact hsNotB (Finset.mem_filter.mpr ⟨hsP', mem_coloredTriangles_iff.mpr ⟨hcl, h1⟩⟩)
  have ht3_sub_BP' : ∀ s ∈ P' \ Bstar, triEdges s ⊆ blueEdges P' R := by
    intro s hs e hes
    exact mem_blueEdges_iff.mpr
      ⟨⟨s, (Finset.mem_sdiff.mp hs).1, hes⟩, ht3_blue s hs e hes⟩
  have hℬ_disj_sets : Disjoint ℬred ℬt3 := by
    rw [Finset.disjoint_left]
    intro B hBr hBt
    obtain ⟨e, heRB, rfl⟩ := Finset.mem_image.mp hBr
    obtain ⟨x, _, hxeq⟩ := Finset.mem_image.mp hBt
    have hsp : (mkT3 x).spine = e := congrArg Book.spine hxeq
    exact ht3_blue x.1 x.2 e (hsp ▸ (htri_ne x.1 x.2).choose_spec) (mem_redEdges_iff.mp heRB).2
  have hℬred_card : #ℬred = #Bstar := by
    rw [Finset.card_image_of_injective _ (fun _ _ h => congrArg Book.spine h),
      card_redEdges hBstar_max.packing]
  have hℬt3_card : #ℬt3 = #(P' \ Bstar) := by
    rw [Finset.card_image_of_injective _ (fun x y h =>
      Subtype.ext (Finset.singleton_injective (congrArg Book.pages h))), Finset.card_attach]
  have hℬ_card : #ℬ = #P' := by
    rw [Finset.card_union_of_disjoint hℬ_disj_sets, hℬred_card, hℬt3_card, add_comm,
      Finset.card_sdiff_add_card_eq_card (Finset.filter_subset _ _)]
  -- Page count formula for `B ∈ ℬred`
  have hred_pages : ∀ e ∈ redEdges Bstar R,
      #((Bstar ∪ Q ∪ Q₁).filter (fun t => e ∈ triEdges t)) =
        1 + (if e ∈ redEdges Q R then 1 else 0) + (if e ∈ redEdges Q₁ R then 1 else 0) := by
    intro e heRB
    have heR : e ∈ R := (mem_redEdges_iff.mp heRB).2
    have hfilt : (Bstar ∪ Q ∪ Q₁).filter (fun t => e ∈ triEdges t) =
        Bstar.filter (fun t => e ∈ triEdges t) ∪ Q.filter (fun t => e ∈ triEdges t) ∪
          Q₁.filter (fun t => e ∈ triEdges t) := by
      ext t; simp only [Finset.mem_filter, Finset.mem_union]; tauto
    rw [hfilt]
    have hd1 : Disjoint (Bstar.filter (fun t => e ∈ triEdges t))
        (Q.filter (fun t => e ∈ triEdges t)) :=
      hdisj_BQ.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)
    have hd2 : Disjoint (Bstar.filter (fun t => e ∈ triEdges t) ∪
          Q.filter (fun t => e ∈ triEdges t))
        (Q₁.filter (fun t => e ∈ triEdges t)) :=
      Finset.disjoint_union_left.mpr
        ⟨hdisj_BQ₁.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _),
         hdisj_QQ₁.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)⟩
    rw [Finset.card_union_of_disjoint hd2, Finset.card_union_of_disjoint hd1]
    have hcB : #(Bstar.filter (fun t => e ∈ triEdges t)) = 1 := by
      obtain ⟨⟨s, hsB, hes⟩, _⟩ := mem_redEdges_iff.mp heRB
      refine Finset.card_eq_one.mpr ⟨s, ?_⟩
      ext r; simp only [Finset.mem_filter, mem_singleton]
      exact ⟨fun ⟨hrB, her⟩ =>
        eq_of_mem_triEdges_of_packing hBstar_max.packing.isEdgeDisjoint hrB hsB her hes,
        fun h => h ▸ ⟨hsB, hes⟩⟩
    have hcQ : #(Q.filter (fun t => e ∈ triEdges t)) = if e ∈ redEdges Q R then 1 else 0 := by
      split_ifs with heQ
      · obtain ⟨⟨t, htQ, het⟩, _⟩ := mem_redEdges_iff.mp heQ
        refine Finset.card_eq_one.mpr ⟨t, ?_⟩
        ext r; simp only [Finset.mem_filter, mem_singleton]
        exact ⟨fun ⟨hrQ, her⟩ =>
          eq_of_mem_triEdges_of_packing hQ_G'.isEdgeDisjoint hrQ htQ her het,
          fun h => h ▸ ⟨htQ, het⟩⟩
      · refine Finset.card_eq_zero.mpr (Finset.filter_eq_empty_iff.mpr fun r hrQ her => ?_)
        exact heQ (mem_redEdges_iff.mpr ⟨⟨r, hrQ, her⟩, heR⟩)
    have hcQ₁ : #(Q₁.filter (fun t => e ∈ triEdges t)) = if e ∈ redEdges Q₁ R then 1 else 0 := by
      split_ifs with heQ₁
      · obtain ⟨⟨t, htQ₁, het⟩, _⟩ := mem_redEdges_iff.mp heQ₁
        refine Finset.card_eq_one.mpr ⟨t, ?_⟩
        ext r; simp only [Finset.mem_filter, mem_singleton]
        exact ⟨fun ⟨hrQ₁, her⟩ =>
          eq_of_mem_triEdges_of_packing hQ₁_G'.isEdgeDisjoint hrQ₁ htQ₁ her het,
          fun h => h ▸ ⟨htQ₁, het⟩⟩
      · refine Finset.card_eq_zero.mpr (Finset.filter_eq_empty_iff.mpr fun r hrQ₁ her => ?_)
        exact heQ₁ (mem_redEdges_iff.mpr ⟨⟨r, hrQ₁, her⟩, heR⟩)
    rw [hcB, hcQ, hcQ₁]
  -- Validity and ≤ 3 pages
  have hvalid : ∀ B ∈ ℬ, B.IsValid G' := by
    intro B hB
    rcases Finset.mem_union.mp hB with hBr | hBt
    · obtain ⟨e, heRB, rfl⟩ := Finset.mem_image.mp hBr
      obtain ⟨⟨s, hsB, hes⟩, _⟩ := mem_redEdges_iff.mp heRB
      refine Book.IsValid.mk
        ⟨s, Finset.mem_filter.mpr ⟨Finset.mem_union_left _ (Finset.mem_union_left _ hsB), hes⟩⟩ ?_
      intro r hr
      obtain ⟨hrU, her⟩ := Finset.mem_filter.mp hr
      refine ⟨?_, her⟩
      rcases Finset.mem_union.mp hrU with hBQ | hQ₁mem
      · rcases Finset.mem_union.mp hBQ with hBmem | hQmem
        · exact hBstar_max.packing.isEdgeDisjoint.isNClique hBmem
        · exact hQ_G'.isEdgeDisjoint.isNClique hQmem
      · exact hQ₁_G'.isEdgeDisjoint.isNClique hQ₁mem
    · obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hBt
      refine Book.IsValid.mk ⟨x.1, by simp [mkT3]⟩ ?_
      intro r hr
      dsimp only [mkT3] at hr ⊢
      rw [mem_singleton.mp hr]
      exact ⟨hP'_pack.isEdgeDisjoint.isNClique (Finset.mem_sdiff.mp x.2).1,
        (htri_ne x.1 x.2).choose_spec⟩
  have hle3 : ∀ B ∈ ℬ, #B.pages ≤ 3 := by
    intro B hB
    rcases Finset.mem_union.mp hB with hBr | hBt
    · obtain ⟨e, heRB, rfl⟩ := Finset.mem_image.mp hBr
      dsimp only
      rw [hred_pages e heRB]
      split_ifs <;> omega
    · obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hBt
      dsimp only [mkT3]
      rw [card_singleton]
      omega
  -- Pairwise edge-disjoint supports
  have hdisj : (ℬ : Set (Book V)).Pairwise fun B₁ B₂ => Disjoint B₁.support B₂.support := by
    have hdisj_red_t3 : ∀ B₁ ∈ ℬred, ∀ B₂ ∈ ℬt3, Disjoint B₁.support B₂.support := by
      intro B₁ hB₁ B₂ hB₂
      obtain ⟨e, _, rfl⟩ := Finset.mem_image.mp hB₁
      obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hB₂
      rw [Finset.disjoint_left]
      intro f hf₁ hf₂
      obtain ⟨t₁, ht₁, hft₁⟩ := Book.mem_support_iff.mp hf₁
      obtain ⟨t₂, ht₂, hft₂⟩ := Book.mem_support_iff.mp hf₂
      rw [mem_singleton.mp ht₂] at hft₂
      have hfBP' : f ∈ blueEdges P' R := ht3_sub_BP' x.1 x.2 hft₂
      have ht₁U := (Finset.mem_filter.mp ht₁).1
      rcases Finset.mem_union.mp ht₁U with hBQ | hQ₁mem
      · rcases Finset.mem_union.mp hBQ with hBmem | hQmem
        · have heq : t₁ = x.1 :=
            eq_of_mem_triEdges_of_packing hP'_pack.isEdgeDisjoint
              (Finset.mem_filter.mp hBmem).1 (Finset.mem_sdiff.mp x.2).1 hft₁ hft₂
          exact (Finset.mem_sdiff.mp x.2).2 (heq ▸ hBmem)
        · have hdisj_f := (isNClique_deleteEdges_iff.mp
            (isNClique_of_mem_coloredTriangles (hQ_sub_𝒮 hQmem))).2
          exact Finset.disjoint_left.mp hdisj_f hft₁ hfBP'
      · have hdisj_f := (isNClique_deleteEdges_iff.mp
          (isNClique_of_mem_coloredTriangles (hQ₁_sub_𝒮 hQ₁mem))).2
        exact Finset.disjoint_left.mp hdisj_f hft₁ hfBP'
    intro B₁ hB₁ B₂ hB₂ hne
    rcases Finset.mem_union.mp hB₁ with h₁r | h₁t <;>
      rcases Finset.mem_union.mp hB₂ with h₂r | h₂t
    · obtain ⟨e₁, he₁RB, rfl⟩ := Finset.mem_image.mp h₁r
      obtain ⟨e₂, he₂RB, rfl⟩ := Finset.mem_image.mp h₂r
      have hene : e₁ ≠ e₂ := fun h => hne (by subst h; rfl)
      have he₁R : e₁ ∈ R := (mem_redEdges_iff.mp he₁RB).2
      have he₂R : e₂ ∈ R := (mem_redEdges_iff.mp he₂RB).2
      rw [Finset.disjoint_left]
      intro f hf₁ hf₂
      obtain ⟨t₁, ht₁, hft₁⟩ := Book.mem_support_iff.mp hf₁
      obtain ⟨t₂, ht₂, hft₂⟩ := Book.mem_support_iff.mp hf₂
      obtain ⟨ht₁U, he₁t₁⟩ := Finset.mem_filter.mp ht₁
      obtain ⟨ht₂U, he₂t₂⟩ := Finset.mem_filter.mp ht₂
      have hmemF : ∀ t ∈ Bstar ∪ Q ∪ Q₁, t ∈ ℱ₂ := fun t ht => by
        rcases Finset.mem_union.mp ht with h | h
        · rcases Finset.mem_union.mp h with h | h
          · exact hBstar_max.packing.subset h
          · exact hQ_sub_F h
        · exact hQ₁_sub_F h
      by_cases hfR : f ∈ R
      · obtain ⟨_, _, hu₁⟩ := exists_unique_red_edge (hmemF t₁ ht₁U)
        obtain ⟨_, _, hu₂⟩ := exists_unique_red_edge (hmemF t₂ ht₂U)
        have h1 : f = e₁ := (hu₁ f ⟨hft₁, hfR⟩).trans (hu₁ e₁ ⟨he₁t₁, he₁R⟩).symm
        have h2 : f = e₂ := (hu₂ f ⟨hft₂, hfR⟩).trans (hu₂ e₂ ⟨he₂t₂, he₂R⟩).symm
        exact hene (h1.symm.trans h2)
      · have hQ_disj_B : ∀ t ∈ Q, ∀ s ∈ Bstar, f ∈ triEdges t → f ∉ triEdges s := by
          intro t htQ s hsB hft hfs
          have hd := (mem_survivingTriangles_iff.mp (hQ_G'.subset htQ)).2
          exact Finset.disjoint_left.mp hd hft (mem_blueEdges_iff.mpr ⟨⟨s, hsB, hfs⟩, hfR⟩)
        have hQ₁_disj_B : ∀ t ∈ Q₁, ∀ s ∈ Bstar, f ∈ triEdges t → f ∉ triEdges s := by
          intro t htQ₁ s hsB hft hfs
          have hd := (mem_survivingTriangles_iff.mp (hQ₁_G'.subset htQ₁)).2
          exact Finset.disjoint_left.mp hd hft (mem_blueEdges_iff.mpr ⟨⟨s, hsB, hfs⟩, hfR⟩)
        have hQ₁_disj_Q : ∀ t ∈ Q₁, ∀ s ∈ Q, f ∈ triEdges t → f ∉ triEdges s := by
          intro t htQ₁ s hsQ hft hfs
          have hd := (mem_survivingTriangles_iff.mp (hQ₁.subset htQ₁)).2
          exact Finset.disjoint_left.mp hd hft (mem_blueEdges_iff.mpr ⟨⟨s, hsQ, hfs⟩, hfR⟩)
        have hsame : t₁ = t₂ → False := fun heq => by
          subst heq
          obtain ⟨_, _, hu⟩ := exists_unique_red_edge (hmemF t₁ ht₁U)
          exact hene ((hu e₁ ⟨he₁t₁, he₁R⟩).trans (hu e₂ ⟨he₂t₂, he₂R⟩).symm)
        rcases Finset.mem_union.mp ht₁U with h1BQ | h1Q₁ <;>
          rcases Finset.mem_union.mp ht₂U with h2BQ | h2Q₁
        · rcases Finset.mem_union.mp h1BQ with h1B | h1Q <;>
            rcases Finset.mem_union.mp h2BQ with h2B | h2Q
          · exact hsame (eq_of_mem_triEdges_of_packing hBstar_max.packing.isEdgeDisjoint
              h1B h2B hft₁ hft₂)
          · exact hQ_disj_B t₂ h2Q t₁ h1B hft₂ hft₁
          · exact hQ_disj_B t₁ h1Q t₂ h2B hft₁ hft₂
          · exact hsame (eq_of_mem_triEdges_of_packing hQ_G'.isEdgeDisjoint h1Q h2Q hft₁ hft₂)
        · rcases Finset.mem_union.mp h1BQ with h1B | h1Q
          · exact hQ₁_disj_B t₂ h2Q₁ t₁ h1B hft₂ hft₁
          · exact hQ₁_disj_Q t₂ h2Q₁ t₁ h1Q hft₂ hft₁
        · rcases Finset.mem_union.mp h2BQ with h2B | h2Q
          · exact hQ₁_disj_B t₁ h1Q₁ t₂ h2B hft₁ hft₂
          · exact hQ₁_disj_Q t₁ h1Q₁ t₂ h2Q hft₁ hft₂
        · exact hsame (eq_of_mem_triEdges_of_packing hQ₁_G'.isEdgeDisjoint h1Q₁ h2Q₁ hft₁ hft₂)
    · exact hdisj_red_t3 B₁ h₁r B₂ h₂t
    · exact (hdisj_red_t3 B₂ h₂r B₁ h₁t).symm
    · obtain ⟨x₁, _, rfl⟩ := Finset.mem_image.mp h₁t
      obtain ⟨x₂, _, rfl⟩ := Finset.mem_image.mp h₂t
      have hxne : x₁.1 ≠ x₂.1 := fun h => hne (congrArg mkT3 (Subtype.ext h))
      have hd := disjoint_triEdges_iff_card_inter_le_one.mpr
        (hP'_pack.isEdgeDisjoint.card_inter_le_one
          (Finset.mem_sdiff.mp x₁.2).1 (Finset.mem_sdiff.mp x₂.2).1 hxne)
      rw [Finset.disjoint_left] at hd ⊢
      intro f hf₁ hf₂
      obtain ⟨t₁, ht₁, hft₁⟩ := Book.mem_support_iff.mp hf₁
      obtain ⟨t₂, ht₂, hft₂⟩ := Book.mem_support_iff.mp hf₂
      exact hd (mem_singleton.mp ht₁ ▸ hft₁) (mem_singleton.mp ht₂ ▸ hft₂)
  -- Every selection of one page per book is a packing of size `#P'` with `#Bstar` type-2 members,
  -- hence maximal in `G'`.
  have hmax : ∀ f : Book V → Finset V, (∀ B ∈ ℬ, f B ∈ B.pages) →
      IsMaximalFamilyPacking G' (G'.cliqueFinset 3) (ℬ.image f) := by
    intro f hf
    have hpack : IsFamilyPacking G' (G'.cliqueFinset 3) (ℬ.image f) := by
      apply IsFamilyPacking.mk
      · intro r hr
        obtain ⟨B, hB, rfl⟩ := Finset.mem_image.mp hr
        exact mem_cliqueFinset_iff.mpr ((hvalid B hB).isNClique (hf B hB))
      · rw [isEdgeDisjointTriangleFamily_def]
        refine ⟨fun r hr => ?_, fun r₁ hr₁ r₂ hr₂ hne => ?_⟩
        · obtain ⟨B, hB, rfl⟩ := Finset.mem_image.mp hr
          exact (hvalid B hB).isNClique (hf B hB)
        · obtain ⟨B₁, hB₁, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hr₁)
          obtain ⟨B₂, hB₂, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hr₂)
          have hBne : B₁ ≠ B₂ := fun h => hne (by subst h; rfl)
          exact disjoint_triEdges_iff_card_inter_le_one.mp
            ((hdisj hB₁ hB₂ hBne).mono
              (fun e he => Book.mem_support_iff.mpr ⟨_, hf B₁ hB₁, he⟩)
              (fun e he => Book.mem_support_iff.mpr ⟨_, hf B₂ hB₂, he⟩))
    have hinj : Set.InjOn f (ℬ : Set (Book V)) := by
      intro B₁ hB₁ B₂ hB₂ heq
      by_contra hBne
      have hB₁' : B₁ ∈ ℬ := Finset.mem_coe.mp hB₁
      have hB₂' : B₂ ∈ ℬ := Finset.mem_coe.mp hB₂
      have hcl := (hvalid B₁ hB₁').isNClique (hf B₁ hB₁')
      obtain ⟨e, he⟩ := Finset.card_pos.mp
        (by rw [card_triEdges_of_card_three hcl.card_eq]; omega : 0 < #(triEdges (f B₁)))
      exact Finset.disjoint_left.mp (hdisj hB₁' hB₂' hBne)
        (Book.mem_support_iff.mpr ⟨_, hf B₁ hB₁', he⟩)
        (Book.mem_support_iff.mpr ⟨_, hf B₂ hB₂', heq ▸ he⟩)
    have hcard_im : #(ℬ.image f) = #P' := by
      rw [Finset.card_image_of_injOn hinj, hℬ_card]
    have hsub_F2 : ℬred.image f ⊆ (ℬ.image f).filter (· ∈ ℱ₂) := by
      intro t ht
      obtain ⟨B, hB, rfl⟩ := Finset.mem_image.mp ht
      refine Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨B, Finset.mem_union_left _ hB, rfl⟩, ?_⟩
      obtain ⟨e, _, rfl⟩ := Finset.mem_image.mp hB
      have htU := (Finset.mem_filter.mp (hf _ (Finset.mem_union_left _ hB))).1
      rcases Finset.mem_union.mp htU with h | h
      · rcases Finset.mem_union.mp h with h | h
        · exact hBstar_max.packing.subset h
        · exact hQ_sub_F h
      · exact hQ₁_sub_F h
    have hF2_ge : #Bstar ≤ #((ℬ.image f).filter (· ∈ ℱ₂)) := by
      calc #Bstar = #ℬred := hℬred_card.symm
        _ = #(ℬred.image f) :=
          (Finset.card_image_of_injOn (hinj.mono Finset.subset_union_left)).symm
        _ ≤ #((ℬ.image f).filter (· ∈ ℱ₂)) := Finset.card_le_card hsub_F2
    rw [isMaximalFamilyPacking_def]
    refine ⟨hpack, fun t _ htNot hadd => ?_⟩
    have hlex := hP'_lex (insert t (ℬ.image f)) hadd
    have hfilt_sub : (ℬ.image f).filter (· ∈ ℱ₂) ⊆ (insert t (ℬ.image f)).filter (· ∈ ℱ₂) :=
      Finset.filter_subset_filter _ (Finset.subset_insert t _)
    have hfilt_ge : #Bstar ≤ #((insert t (ℬ.image f)).filter (· ∈ ℱ₂)) :=
      hF2_ge.trans (Finset.card_le_card hfilt_sub)
    have hfilt_eq : #((insert t (ℬ.image f)).filter (· ∈ ℱ₂)) = #Bstar :=
      le_antisymm hlex.1 hfilt_ge
    have hcard_le := hlex.2 hfilt_eq
    rw [Finset.card_insert_of_notMem htNot, hcard_im] at hcard_le
    omega
  -- Apply Lemma 2.2 and compute `∑ B ∈ ℬ, (4 - #B.pages)`.
  have htau := lemma_books hvalid hle3 hdisj (fun t ht => mem_cliqueFinset_iff.mp ht) hmax
  rw [familyTransversalNumber_cliqueFinset] at htau
  have hsum_t3 : ∑ B ∈ ℬt3, (4 - #B.pages) = 3 * #(P' \ Bstar) := by
    calc
      ∑ B ∈ ℬt3, (4 - #B.pages) = ∑ _B ∈ ℬt3, 3 := by
        refine Finset.sum_congr rfl fun B hB => ?_
        obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hB
        simp [mkT3]
      _ = #ℬt3 * 3 := by simp
      _ = 3 * #(P' \ Bstar) := by rw [hℬt3_card, mul_comm]
  have hsum_red : (∑ B ∈ ℬred, (4 - #B.pages)) + #Q + #Q₁ = 3 * #Bstar := by
    rw [Finset.sum_image (fun _ _ _ _ h => congrArg Book.spine h)]
    have hpt : ∀ e ∈ redEdges Bstar R,
        (4 - #((Bstar ∪ Q ∪ Q₁).filter (fun t => e ∈ triEdges t))) +
          (if e ∈ redEdges Q R then 1 else 0) + (if e ∈ redEdges Q₁ R then 1 else 0) = 3 := by
      intro e he
      rw [hred_pages e he]
      split_ifs <;> omega
    have hadd : (∑ e ∈ redEdges Bstar R,
          (4 - #((Bstar ∪ Q ∪ Q₁).filter (fun t => e ∈ triEdges t)))) +
        (∑ e ∈ redEdges Bstar R, if e ∈ redEdges Q R then 1 else 0) +
        (∑ e ∈ redEdges Bstar R, if e ∈ redEdges Q₁ R then 1 else 0) =
        ∑ _e ∈ redEdges Bstar R, 3 := by
      rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl hpt
    have hQ_sum : (∑ e ∈ redEdges Bstar R, if e ∈ redEdges Q R then 1 else 0) = #Q := by
      have hf : (redEdges Bstar R).filter (· ∈ redEdges Q R) = redEdges Q R := by
        ext e; simp only [Finset.mem_filter]
        exact ⟨fun h => h.2, fun h => ⟨hRQ_sub_RB h, h⟩⟩
      rw [← Finset.card_filter, hf]
      exact card_redEdges (IsFamilyPacking.mk hQ_sub_F hQ_G'.isEdgeDisjoint)
    have hQ₁_sum : (∑ e ∈ redEdges Bstar R, if e ∈ redEdges Q₁ R then 1 else 0) = #Q₁ := by
      have hf : (redEdges Bstar R).filter (· ∈ redEdges Q₁ R) = redEdges Q₁ R := by
        ext e; simp only [Finset.mem_filter]
        exact ⟨fun h => h.2, fun h => ⟨hRQ_sub_RB (hRQ₁_sub_RQ h), h⟩⟩
      rw [← Finset.card_filter, hf]
      exact card_redEdges (IsFamilyPacking.mk hQ₁_sub_F hQ₁_G'.isEdgeDisjoint)
    rw [hQ_sum, hQ₁_sum, Finset.sum_const, smul_eq_mul, card_redEdges hBstar_max.packing,
      mul_comm] at hadd
    exact hadd
  have hsum_all : ∑ B ∈ ℬ, (4 - #B.pages) =
      (∑ B ∈ ℬred, (4 - #B.pages)) + (∑ B ∈ ℬt3, (4 - #B.pages)) :=
    Finset.sum_union hℬ_disj_sets
  have hcard_split : #(P' \ Bstar) + #Bstar = #P' :=
    Finset.card_sdiff_add_card_eq_card (Finset.filter_subset _ _)
  omega

/-- **Inequality (I4)** (`\label{eq:I4}`, `Tuza.tex:150-153`) on `G'`:
For a lexicographically optimal packing `P'` in `G'` with type-2 part `B* = P'.filter (· ∈ ℱ₂)`,
maximum packing `Q` in `𝒮 = ℱ(G' - B(P'))`, and maximum packing `Q₁` in `𝒮_Q`, we have
`4 * τ(G') + 4 * |B*| + h ≤ 12 * |P'| + 9 * |Q| + 6 * |Q₁|`. -/
theorem inequality_I4_sub {G' : SimpleGraph V} [DecidableRel G'.Adj]
    {O' : Finset (Sym2 V)}
    (h23 : ∀ t ∈ G'.cliqueFinset 3, #(triEdges t ∩ (G'.edgeFinset \ O')) ≤ 1)
    {P' : Finset (Finset V)}
    (hP'_pack : IsFamilyPacking G' (G'.cliqueFinset 3) P')
    (hP'_max : IsMaximalFamilyPacking G' (G'.cliqueFinset 3) P')
    {Q Q₁ : Finset (Finset V)}
    (hQ : IsMaxFamilyPacking (G'.deleteEdges (blueEdges P' (G'.edgeFinset \ O') : Set (Sym2 V)))
      (coloredTriangles (G'.deleteEdges (blueEdges P' (G'.edgeFinset \ O') : Set (Sym2 V)))
        (G'.edgeFinset \ O')) Q)
    (hQ₁ : IsMaxFamilyPacking (G'.deleteEdges (blueEdges P' (G'.edgeFinset \ O') : Set (Sym2 V)))
      (survivingTriangles (G'.deleteEdges (blueEdges P' (G'.edgeFinset \ O') : Set (Sym2 V)))
        (G'.edgeFinset \ O') Q) Q₁) :
    4 * G'.minTriangleTransversal +
        4 * #(P'.filter (· ∈ coloredTriangles G' (G'.edgeFinset \ O'))) +
        privateRedCount
          (coloredTriangles (G'.deleteEdges (blueEdges P' (G'.edgeFinset \ O') : Set (Sym2 V)))
            (G'.edgeFinset \ O')) Q (G'.edgeFinset \ O') ≤
      12 * #P' + 9 * #Q + 6 * #Q₁ := by
  classical
  set R : Finset (Sym2 V) := G'.edgeFinset \ O'
  set Bstar : Finset (Finset V) := P'.filter (· ∈ coloredTriangles G' R)
  set H₁ : SimpleGraph V := G'.deleteEdges (blueEdges P' R : Set (Sym2 V))
  set 𝒮 : Finset (Finset V) := coloredTriangles H₁ R
  have hrefined : 4 * familyTransversalNumber H₁ 𝒮 + privateRedCount 𝒮 Q R ≤ 9 * #Q + 6 * #Q₁ :=
    lemma_colored_refined_nat hQ hQ₁
  obtain ⟨X, hX_trans, hX_card⟩ := exists_isFamilyTransversal_card_eq
    (G := H₁) (𝒯 := 𝒮) (fun t ht => isNClique_of_mem_coloredTriangles ht)
  -- `blueEdges P' R ∪ X` is a triangle transversal of `G'`.
  have htrans : G'.IsTriangleTransversal (blueEdges P' R ∪ X) := by
    rw [← isFamilyTransversal_cliqueFinset_iff]
    apply IsFamilyTransversal.mk
    · intro e he
      rcases Finset.mem_union.mp he with heB | heX
      · exact mem_edgeSet_of_mem_packingEdges (fun s hs => hP'_pack.isEdgeDisjoint.isNClique hs)
          (blueEdges_subset_packingEdges P' R heB)
      · exact SimpleGraph.edgeSet_mono (G'.deleteEdges_le _) (hX_trans.edge_mem heX)
    · intro t ht
      by_cases hhitB : ¬ Disjoint (triEdges t) (blueEdges P' R)
      · rw [Finset.not_disjoint_iff] at hhitB
        obtain ⟨e, het, heB⟩ := hhitB
        exact ⟨e, Finset.mem_union_left _ heB, het⟩
      · push Not at hhitB
        have ht_cl : G'.IsNClique 3 t := mem_cliqueFinset_iff.mp ht
        have ht_H₁ : H₁.IsNClique 3 t := isNClique_deleteEdges_iff.mpr ⟨ht_cl, hhitB⟩
        have hle1 := h23 t ht
        have h1 : #(triEdges t ∩ R) = 1 := by
          by_contra hne1
          have h0 : #(triEdges t ∩ R) = 0 := by omega
          -- Type-3 triangle avoiding `blueEdges P' R` avoids `packingEdges P'`, contradicting
          -- maximality of `P'`.
          obtain ⟨e, het, heP'⟩ :=
            hP'_max.exists_mem_packingEdges (fun s hs => mem_cliqueFinset_iff.mp hs) ht
          have henotR : e ∉ R := fun heR => by
            have hpos : 0 < #(triEdges t ∩ R) :=
              Finset.card_pos.mpr ⟨e, Finset.mem_inter.mpr ⟨het, heR⟩⟩
            omega
          exact Finset.disjoint_left.mp hhitB het
            (mem_blueEdges_iff.mpr ⟨mem_packingEdges_iff.mp heP', henotR⟩)
        obtain ⟨e, heX, het⟩ := hX_trans.hits (mem_coloredTriangles_iff.mpr ⟨ht_H₁, h1⟩)
        exact ⟨e, Finset.mem_union_right _ heX, het⟩
  -- Compute `#(blueEdges P' R) + #Bstar = 3 * #P'`.
  have hred_eq : redEdges P' R = redEdges Bstar R := by
    ext e
    simp only [mem_redEdges_iff]
    refine and_congr_left fun heR =>
      ⟨?_, fun ⟨s, hsB, hes⟩ => ⟨s, (Finset.mem_filter.mp hsB).1, hes⟩⟩
    rintro ⟨s, hsP', hes⟩
    have hcl := hP'_pack.isEdgeDisjoint.isNClique hsP'
    have hle1 := h23 s (mem_cliqueFinset_iff.mpr hcl)
    have hpos : 0 < #(triEdges s ∩ R) := Finset.card_pos.mpr ⟨e, Finset.mem_inter.mpr ⟨hes, heR⟩⟩
    exact ⟨s, Finset.mem_filter.mpr ⟨hsP', mem_coloredTriangles_iff.mpr ⟨hcl, by omega⟩⟩, hes⟩
  have hcard_red : #(redEdges P' R) = #Bstar := by
    rw [hred_eq]
    exact card_redEdges (IsFamilyPacking.mk (fun s hs => (Finset.mem_filter.mp hs).2)
      (hP'_pack.isEdgeDisjoint.subset (Finset.filter_subset _ _)))
  have hcard_blue : #(blueEdges P' R) + #Bstar = 3 * #P' := by
    have h1 : #(redEdges P' R) + #(blueEdges P' R) = #(packingEdges P') := by
      rw [← Finset.card_union_of_disjoint (disjoint_redEdges_blueEdges P' R),
        redEdges_union_blueEdges]
    rw [hcard_red, card_packingEdges hP'_pack.isEdgeDisjoint] at h1
    omega
  have htau_le : G'.minTriangleTransversal ≤ #(blueEdges P' R) + #X :=
    htrans.minTriangleTransversal_le.trans (Finset.card_union_le _ _)
  rw [hX_card] at htau_le
  omega

end FourInequalities

section MainTheorem

variable {V : Type*} [Fintype V] [DecidableEq V]

private lemma tuza_bound_of_residual {G G' : SimpleGraph V} [DecidableRel G.Adj]
    [DecidableRel G'.Adj] {P A : Finset (Finset V)} {O' : Finset (Sym2 V)}
    (hG'_eq : G' = G.deleteEdges (packingEdges A : Set (Sym2 V)))
    (hP : IsMaxFamilyPacking G (G.cliqueFinset 3) P)
    (hA : IsFamilyPacking G (typeTriangles G (packingEdges P) 1) A)
    (hI1 : G.minTriangleTransversal + #A ≤ 3 * #P)
    (hO'_sub_G' : O' ⊆ G'.edgeFinset)
    (hcard_O' : #O' + #A = 3 * #P)
    (h23 : ∀ t ∈ G'.cliqueFinset 3, #(triEdges t ∩ (G'.edgeFinset \ O')) ≤ 1)
    (htau_lift : G.minTriangleTransversal ≤ 3 * #A + G'.minTriangleTransversal) :
    59 * G.minTriangleTransversal ≤ 165 * #P := by
  classical
  set R : Finset (Sym2 V) := G'.edgeFinset \ O'
  -- Choose lexicographically optimal packing `P'` in `G'`.
  let packingsG' : Finset (Finset (Finset V)) :=
    (G'.cliqueFinset 3).powerset.filter G'.IsEdgeDisjointTriangleFamily
  have hpackings_ne : packingsG'.Nonempty := ⟨∅, by simp [packingsG']⟩
  obtain ⟨P₀, hP₀_mem, hP₀_max⟩ :=
    Finset.exists_max_image packingsG' (fun T => #(T.filter (· ∈ coloredTriangles G' R)))
      hpackings_ne
  let maxB : ℕ := #(P₀.filter (· ∈ coloredTriangles G' R))
  let packingsG'_b : Finset (Finset (Finset V)) :=
    packingsG'.filter (fun T => #(T.filter (· ∈ coloredTriangles G' R)) = maxB)
  have hpackings_b_ne : packingsG'_b.Nonempty := ⟨P₀, Finset.mem_filter.mpr ⟨hP₀_mem, rfl⟩⟩
  obtain ⟨P', hP'_bmem, hP'_maxcard⟩ :=
    Finset.exists_max_image packingsG'_b Finset.card hpackings_b_ne
  obtain ⟨hP'_mem, hP'_eqB⟩ := Finset.mem_filter.mp hP'_bmem
  have hP'_pack : IsFamilyPacking G' (G'.cliqueFinset 3) P' := by
    simp only [packingsG', Finset.mem_filter, Finset.mem_powerset] at hP'_mem
    exact IsFamilyPacking.mk hP'_mem.1 hP'_mem.2
  have hP'_lex : ∀ T : Finset (Finset V), IsFamilyPacking G' (G'.cliqueFinset 3) T →
      #(T.filter (· ∈ coloredTriangles G' R)) ≤ #(P'.filter (· ∈ coloredTriangles G' R)) ∧
      (#(T.filter (· ∈ coloredTriangles G' R)) = #(P'.filter (· ∈ coloredTriangles G' R)) →
        #T ≤ #P') := by
    intro T hT
    have hT_mem : T ∈ packingsG' := by
      simp only [packingsG', Finset.mem_filter, Finset.mem_powerset]
      exact ⟨hT.subset, hT.isEdgeDisjoint⟩
    refine ⟨hP'_eqB ▸ hP₀_max T hT_mem, fun heq => ?_⟩
    exact hP'_maxcard T (Finset.mem_filter.mpr ⟨hT_mem, heq.trans hP'_eqB⟩)
  have hP'_maximal : IsMaximalFamilyPacking G' (G'.cliqueFinset 3) P' := by
    rw [isMaximalFamilyPacking_def]
    refine ⟨hP'_pack, fun t _ htNot hadd => ?_⟩
    have hlex := hP'_lex (insert t P') hadd
    have hge : #(P'.filter (· ∈ coloredTriangles G' R)) ≤
        #((insert t P').filter (· ∈ coloredTriangles G' R)) :=
      Finset.card_le_card (Finset.filter_subset_filter _ (Finset.subset_insert t P'))
    have heq := le_antisymm hlex.1 hge
    have hle := hlex.2 heq
    rw [Finset.card_insert_of_notMem htNot] at hle
    omega
  -- Show `#A + #P' ≤ #P` since `A ∪ P'` is a packing in `G`.
  have hG'_le : G' ≤ G := hG'_eq ▸ G.deleteEdges_le _
  have hAm_le_n : #A + #P' ≤ #P := by
    have hP'_disj_A : ∀ t ∈ P', Disjoint (triEdges t) (packingEdges A) := by
      intro t htP'
      have hcl := hP'_pack.isEdgeDisjoint.isNClique htP'
      rw [hG'_eq] at hcl
      exact (isNClique_deleteEdges_iff.mp hcl).2
    have hdisj_AP' : Disjoint A P' := by
      rw [Finset.disjoint_left]
      intro t htA htP'
      obtain ⟨e, he⟩ := Finset.card_pos.mp
        (by
          rw [card_triEdges_of_card_three (hA.isEdgeDisjoint.isNClique htA).card_eq]
          omega : 0 < #(triEdges t))
      exact Finset.disjoint_left.mp (hP'_disj_A t htP') he (mem_packingEdges_iff.mpr ⟨t, htA, he⟩)
    have hAP'_pack : IsFamilyPacking G (G.cliqueFinset 3) (A ∪ P') := by
      apply IsFamilyPacking.mk
      · intro t ht
        rcases Finset.mem_union.mp ht with htA | htP'
        · exact mem_cliqueFinset_iff.mpr (hA.isEdgeDisjoint.isNClique htA)
        · exact mem_cliqueFinset_iff.mpr ((hP'_pack.isEdgeDisjoint.isNClique htP').mono hG'_le)
      · rw [isEdgeDisjointTriangleFamily_def]
        refine ⟨fun t ht => ?_, fun t₁ ht₁ t₂ ht₂ hne => ?_⟩
        · rcases Finset.mem_union.mp ht with htA | htP'
          · exact hA.isEdgeDisjoint.isNClique htA
          · exact (hP'_pack.isEdgeDisjoint.isNClique htP').mono hG'_le
        · rcases Finset.mem_union.mp (Finset.mem_coe.mp ht₁) with h1A | h1P' <;>
            rcases Finset.mem_union.mp (Finset.mem_coe.mp ht₂) with h2A | h2P'
          · exact hA.isEdgeDisjoint.card_inter_le_one h1A h2A hne
          · exact disjoint_triEdges_iff_card_inter_le_one.mp
              ((hP'_disj_A t₂ h2P').symm.mono_left
                (fun e he => mem_packingEdges_iff.mpr ⟨t₁, h1A, he⟩))
          · exact disjoint_triEdges_iff_card_inter_le_one.mp
              ((hP'_disj_A t₁ h1P').mono_right
                (fun e he => mem_packingEdges_iff.mpr ⟨t₂, h2A, he⟩))
          · exact hP'_pack.isEdgeDisjoint.card_inter_le_one h1P' h2P' hne
    have hle := hP.card_le hAP'_pack
    rw [Finset.card_union_of_disjoint hdisj_AP'] at hle
    exact hle
  -- Set `B*`, `H₁ = G' - B(P')`, `𝒮 = ℱ(H₁)`, `Q` max in `𝒮`, `Q₁` max in `𝒮_Q`.
  set Bstar : Finset (Finset V) := P'.filter (· ∈ coloredTriangles G' R)
  set H₁ : SimpleGraph V := G'.deleteEdges (blueEdges P' R : Set (Sym2 V))
  set 𝒮 : Finset (Finset V) := coloredTriangles H₁ R
  obtain ⟨Q, hQ⟩ := exists_isMaxFamilyPacking H₁ 𝒮
  obtain ⟨Q₁, hQ₁⟩ := exists_isMaxFamilyPacking H₁ (survivingTriangles H₁ R Q)
  have hBstar_max : IsMaxFamilyPacking G' (coloredTriangles G' R) Bstar := by
    rw [isMaxFamilyPacking_def]
    refine ⟨IsFamilyPacking.mk (fun t ht => (Finset.mem_filter.mp ht).2)
      (hP'_pack.isEdgeDisjoint.subset (Finset.filter_subset _ _)), fun T hT => ?_⟩
    have hT_G' : IsFamilyPacking G' (G'.cliqueFinset 3) T :=
      IsFamilyPacking.mk
        (fun t ht => mem_cliqueFinset_iff.mpr (isNClique_of_mem_coloredTriangles (hT.subset ht)))
        hT.isEdgeDisjoint
    have hTf : T.filter (· ∈ coloredTriangles G' R) = T :=
      Finset.filter_true_of_mem (fun t ht => hT.subset ht)
    rw [← hTf]
    exact (hP'_lex T hT_G').1
  have h𝒮_sub_surv : 𝒮 ⊆ survivingTriangles G' R Bstar := by
    intro t ht
    obtain ⟨htcl, h1⟩ := mem_coloredTriangles_iff.mp ht
    obtain ⟨htG', hdisjBP'⟩ := isNClique_deleteEdges_iff.mp htcl
    refine mem_survivingTriangles_iff.mpr ⟨mem_coloredTriangles_iff.mpr ⟨htG', h1⟩, ?_⟩
    exact hdisjBP'.mono_right (fun e he =>
      mem_blueEdges_iff.mpr
        ⟨let ⟨⟨s, hsB, hes⟩, _⟩ := mem_blueEdges_iff.mp he
         ⟨s, (Finset.mem_filter.mp hsB).1, hes⟩, (mem_blueEdges_iff.mp he).2⟩)
  have hQ_G' : IsFamilyPacking G' 𝒮 Q :=
    IsFamilyPacking.mk hQ.packing.subset (hQ.packing.isEdgeDisjoint.mono (G'.deleteEdges_le _))
  -- Collect Inequalities (I2), (I3), (I4) on `G'` and combine with (I1):
  -- `20 * (I1) + 8 * (I2) + 19 * (I3) + 12 * (I4)` gives `59 * τ(G) + d ≤ 165 * n`.
  have hI2_sub : 8 * G'.minTriangleTransversal + 8 * #Q ≤
      4 * #O' + 12 * #Bstar + 3 * privateRedCount 𝒮 Q R :=
    bipartition_transversal_bound hO'_sub_G' h23 hBstar_max h𝒮_sub_surv hQ_G'
  have hI3_sub : G'.minTriangleTransversal + #Q + #Q₁ ≤ 3 * #P' :=
    inequality_I3_sub h23 hP'_pack hP'_lex hQ hQ₁.packing
  have hI4_sub : 4 * G'.minTriangleTransversal + 4 * #Bstar + privateRedCount 𝒮 Q R ≤
      12 * #P' + 9 * #Q + 6 * #Q₁ :=
    inequality_I4_sub h23 hP'_pack hP'_maximal hQ hQ₁
  omega

/-- **Theorem 1** (`\label{thm:main}`, `Tuza.tex:40-45`, integer form):
Every finite simple graph `G` satisfies `59 * τ(G) ≤ 165 * ν(G)`. -/
theorem tuza_bound_nat (G : SimpleGraph V) [DecidableRel G.Adj] :
    59 * G.minTriangleTransversal ≤ 165 * G.maxEdgeDisjointTriangles := by
  classical
  -- Step 1: Maximum triangle packing `P` of `G` with `|P| = ν(G)`, `O = packingEdges P`.
  obtain ⟨P, hP⟩ := exists_isMaxFamilyPacking G (G.cliqueFinset 3)
  have hn : #P = G.maxEdgeDisjointTriangles := hP.card_eq_maxEdgeDisjointTriangles
  set O : Finset (Sym2 V) := packingEdges P
  -- Step 2: Maximum packing `A` of type-1 triangles.
  obtain ⟨A, hA⟩ := exists_isMaxFamilyPacking G (typeTriangles G O 1)
  have hI1 : G.minTriangleTransversal + #A ≤ 3 * #P := inequality_I1 hP hA.packing
  -- Step 3: Form `G' = G - E(A)`, `O' = O \ E(A)`, `R = G'.edgeFinset \ O'`.
  let G' : SimpleGraph V := G.deleteEdges (packingEdges A : Set (Sym2 V))
  let O' : Finset (Sym2 V) := O \ packingEdges A
  have hEA_sub_G : ∀ e ∈ packingEdges A, e ∈ G.edgeSet :=
    fun _ he => mem_edgeSet_of_mem_packingEdges (fun s hs => hA.packing.isEdgeDisjoint.isNClique hs)
      he
  have hO'_sub_G' : O' ⊆ G'.edgeFinset := by
    intro e he
    obtain ⟨heO, henotA⟩ := Finset.mem_sdiff.mp he
    have heG : e ∈ G.edgeSet :=
      mem_edgeSet_of_mem_packingEdges (fun s hs => hP.packing.isEdgeDisjoint.isNClique hs) heO
    rw [mem_edgeFinset, SimpleGraph.edgeSet_deleteEdges]
    exact ⟨heG, henotA⟩
  have hcard_O' : #O' + #A = 3 * #P := by
    have hinter_eq : O ∩ packingEdges A = A.biUnion (fun t => triEdges t ∩ O) := by
      ext e
      simp only [Finset.mem_inter, mem_packingEdges_iff, Finset.mem_biUnion]
      constructor
      · rintro ⟨heO, t, htA, het⟩; exact ⟨t, htA, het, heO⟩
      · rintro ⟨t, htA, het, heO⟩; exact ⟨heO, t, htA, het⟩
    have hcard_inter : #(O ∩ packingEdges A) = #A := by
      rw [hinter_eq, Finset.card_biUnion]
      · calc
          ∑ t ∈ A, #(triEdges t ∩ O) = ∑ _t ∈ A, 1 :=
            Finset.sum_congr rfl fun t ht => (mem_typeTriangles_iff.mp (hA.packing.subset ht)).2
          _ = #A := by simp
      · intro s hs t ht hne
        exact (disjoint_triEdges_iff_card_inter_le_one.mpr
          (hA.packing.isEdgeDisjoint.card_inter_le_one hs ht hne)).mono
          Finset.inter_subset_left Finset.inter_subset_left
    have hsplit : #O' + #(O ∩ packingEdges A) = #O := Finset.card_sdiff_add_card_inter O _
    have hcard_O : #O = 3 * #P := card_packingEdges hP.packing.isEdgeDisjoint
    omega
  have h23 : ∀ t ∈ G'.cliqueFinset 3, #(triEdges t ∩ (G'.edgeFinset \ O')) ≤ 1 := by
    intro t ht
    obtain ⟨htG, hdisjA⟩ := isNClique_deleteEdges_iff.mp (mem_cliqueFinset_iff.mp ht)
    have hge1 : 1 ≤ #(triEdges t ∩ O) :=
      no_type_zero_of_maximal hP.isMaximal (mem_cliqueFinset_iff.mpr htG)
    have hne1 : #(triEdges t ∩ O) ≠ 1 := by
      intro h1
      have ht1 : t ∈ typeTriangles G O 1 := mem_typeTriangles_iff.mpr ⟨htG, h1⟩
      obtain ⟨e, het, heA⟩ := hA.isMaximal.exists_mem_packingEdges
        (fun s hs => (mem_typeTriangles_iff.mp hs).1) ht1
      exact Finset.disjoint_left.mp hdisjA het heA
    have hge2 : 2 ≤ #(triEdges t ∩ O) := by omega
    have hinter_O' : triEdges t ∩ O' = triEdges t ∩ O := by
      ext e
      simp only [O', Finset.mem_inter, Finset.mem_sdiff]
      exact ⟨fun ⟨het, heO, _⟩ => ⟨het, heO⟩,
        fun ⟨het, heO⟩ => ⟨het, heO, Finset.disjoint_left.mp hdisjA het⟩⟩
    have hdisj_O'R : Disjoint (triEdges t ∩ O') (triEdges t ∩ (G'.edgeFinset \ O')) := by
      rw [Finset.disjoint_left]
      intro e he1 he2
      exact (Finset.mem_sdiff.mp (Finset.mem_inter.mp he2).2).2 (Finset.mem_inter.mp he1).2
    have hsub_t : (triEdges t ∩ O') ∪ (triEdges t ∩ (G'.edgeFinset \ O')) ⊆ triEdges t :=
      Finset.union_subset Finset.inter_subset_left Finset.inter_subset_left
    have hcard_le : #(triEdges t ∩ O') + #(triEdges t ∩ (G'.edgeFinset \ O')) ≤ 3 := by
      rw [← Finset.card_union_of_disjoint hdisj_O'R]
      exact (Finset.card_le_card hsub_t).trans (by rw [card_triEdges_of_card_three htG.card_eq])
    rw [hinter_O'] at hcard_le
    omega
  have htau_lift : G.minTriangleTransversal ≤ 3 * #A + G'.minTriangleTransversal := by
    calc
      G.minTriangleTransversal
          ≤ #(packingEdges A) + G'.minTriangleTransversal :=
        minTriangleTransversal_le_card_add_deleteEdges hEA_sub_G
      _ = 3 * #A + G'.minTriangleTransversal := by
        rw [card_packingEdges hA.packing.isEdgeDisjoint]
  rw [← hn]
  exact tuza_bound_of_residual rfl hP hA.packing hI1 hO'_sub_G' hcard_O' h23 htau_lift

/-- **Theorem 1** (`\label{thm:main}`, `Tuza.tex:40-45`, rational form):
Every finite simple graph `G` satisfies `τ(G) ≤ (165 / 59) * ν(G)`. -/
theorem theorem_main (G : SimpleGraph V) [DecidableRel G.Adj] :
    (G.minTriangleTransversal : ℚ) ≤ (165 / 59 : ℚ) * (G.maxEdgeDisjointTriangles : ℚ) := by
  have hnat : (59 * G.minTriangleTransversal : ℚ) ≤ (165 * G.maxEdgeDisjointTriangles : ℚ) := by
    exact_mod_cast tuza_bound_nat G
  linarith

end MainTheorem

section OptimalityRemark

/-- **Remark** (`Tuza.tex:161-163`, tight point):
For `a = c = 12n/59`, `b = m = 39n/59`, `d = h = 0`, all proof constraints hold when `0 ≤ n` and
all four right-hand sides of `(I1)`–`(I4)` equal `165n/59`. -/
theorem remark_weights_optimal_witness {n : ℚ} (hn : 0 ≤ n) :
    let a : ℚ := 12 * n / 59
    let b : ℚ := 39 * n / 59
    let c : ℚ := 12 * n / 59
    let d : ℚ := 0
    let h : ℚ := 0
    let m : ℚ := 39 * n / 59
    (a + m ≤ n ∧ d ≤ c ∧ c ≤ b ∧ b ≤ m ∧ h ≤ c ∧ 0 ≤ a ∧ 0 ≤ d ∧ 0 ≤ h) ∧
    (3 * n - a = 165 * n / 59) ∧
    ((3 / 2 : ℚ) * n + (5 / 2 : ℚ) * a + (3 / 2 : ℚ) * b - c + (3 / 8 : ℚ) * h =
      165 * n / 59) ∧
    (3 * n - c - d = 165 * n / 59) ∧
    (3 * n - b + (9 / 4 : ℚ) * c + (3 / 2 : ℚ) * d - (1 / 4 : ℚ) * h = 165 * n / 59) := by
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_⟩ <;> linarith

/-- **Remark** (`Tuza.tex:161-163`, optimality of weights `(20, 8, 19, 12)`):
No nonzero nonnegative combination of `(I1)`–`(I4)` yields a constant smaller than `165 / 59`. -/
theorem remark_weights_optimal {w₁ w₂ w₃ w₄ C : ℚ}
    (hw₁ : 0 ≤ w₁) (hw₂ : 0 ≤ w₂) (hw₃ : 0 ≤ w₃) (hw₄ : 0 ≤ w₄)
    (hne : w₁ ≠ 0 ∨ w₂ ≠ 0 ∨ w₃ ≠ 0 ∨ w₄ ≠ 0)
    (hbound : ∀ n a b c d h m : ℚ,
      0 ≤ n → 0 ≤ a → 0 ≤ d → 0 ≤ h →
      a + m ≤ n → d ≤ c → c ≤ b → b ≤ m → h ≤ c →
      w₁ * (3 * n - a) +
        w₂ * ((3 / 2 : ℚ) * n + (5 / 2 : ℚ) * a + (3 / 2 : ℚ) * b - c + (3 / 8 : ℚ) * h) +
        w₃ * (3 * n - c - d) +
        w₄ * (3 * n - b + (9 / 4 : ℚ) * c + (3 / 2 : ℚ) * d - (1 / 4 : ℚ) * h) ≤
      (w₁ + w₂ + w₃ + w₄) * C * n) :
    (165 / 59 : ℚ) ≤ C := by
  have hw_pos : 0 < w₁ + w₂ + w₃ + w₄ := by
    rcases hne with h | h | h | h
    · have : 0 < w₁ := lt_of_le_of_ne hw₁ (Ne.symm h); linarith
    · have : 0 < w₂ := lt_of_le_of_ne hw₂ (Ne.symm h); linarith
    · have : 0 < w₃ := lt_of_le_of_ne hw₃ (Ne.symm h); linarith
    · have : 0 < w₄ := lt_of_le_of_ne hw₄ (Ne.symm h); linarith
  have hspec := hbound 1 (12 / 59) (39 / 59) (12 / 59) 0 0 (39 / 59)
    (by linarith) (by linarith) (by linarith) (by linarith)
    (by linarith) (by linarith) (by linarith) (by linarith) (by linarith)
  have h1 : (w₁ + w₂ + w₃ + w₄) * (165 / 59 : ℚ) ≤ (w₁ + w₂ + w₃ + w₄) * C := by linarith
  have h2 : 0 ≤ (w₁ + w₂ + w₃ + w₄) * (C - 165 / 59) := by linarith
  have h3 : 0 ≤ C - 165 / 59 := nonneg_of_mul_nonneg_right h2 hw_pos
  linarith

end OptimalityRemark

section ConcreteWitnesses

/-- Non-vacuity witness on `K₄` (`Tuza.tex:36`): `ν(K₄) = 1`, `τ(K₄) = 2`, and
`τ(K₄) ≤ (165/59)ν(K₄)`. -/
theorem witness_K4 :
    (⊤ : SimpleGraph (Fin 4)).maxEdgeDisjointTriangles = 1 ∧
    (⊤ : SimpleGraph (Fin 4)).minTriangleTransversal = 2 ∧
    ((⊤ : SimpleGraph (Fin 4)).minTriangleTransversal : ℚ) ≤
      (165 / 59 : ℚ) * ((⊤ : SimpleGraph (Fin 4)).maxEdgeDisjointTriangles : ℚ) := by
  exact ⟨maxEdgeDisjointTriangles_top_fin_four_eq_one,
    minTriangleTransversal_top_fin_four_eq_two.1,
    theorem_main (⊤ : SimpleGraph (Fin 4))⟩

/-- `K₅` satisfies `ν(K₅) = 2` (`Tuza.tex:36`). -/
theorem maxEdgeDisjointTriangles_top_fin_five :
    (⊤ : SimpleGraph (Fin 5)).maxEdgeDisjointTriangles = 2 := by
  apply le_antisymm
  · obtain ⟨P, hP, hP_card⟩ :=
      (⊤ : SimpleGraph (Fin 5)).exists_isEdgeDisjointTriangleFamily_card_eq_maxEdgeDisjointTriangles
    by_contra hgt
    push Not at hgt
    have h3 : 3 * #P ≤ 10 := by
      have hle := (⊤ : SimpleGraph (Fin 5)).three_mul_maxEdgeDisjointTriangles_le_card_edgeFinset
      have hedge : #((⊤ : SimpleGraph (Fin 5)).edgeFinset) = 10 := by decide
      omega
    have hP3 : #P = 3 := by omega
    have hPE_card : #(packingEdges P) = 9 := by rw [card_packingEdges hP, hP3]
    have hPE_sub : packingEdges P ⊆ (⊤ : SimpleGraph (Fin 5)).edgeFinset := fun e he =>
      mem_edgeFinset.mpr (mem_edgeSet_of_mem_packingEdges (fun s hs => hP.isNClique hs) he)
    have hrem1 : #((⊤ : SimpleGraph (Fin 5)).edgeFinset \ packingEdges P) = 1 := by
      have hsp := Finset.card_sdiff_add_card_eq_card hPE_sub
      have hedge : #((⊤ : SimpleGraph (Fin 5)).edgeFinset) = 10 := by decide
      omega
    obtain ⟨e, he_eq⟩ := Finset.card_eq_one.mp hrem1
    have he_mem : e ∈ (⊤ : SimpleGraph (Fin 5)).edgeFinset \ packingEdges P := by
      rw [he_eq]; exact mem_singleton_self e
    induction e using Sym2.ind with | _ u v =>
    obtain ⟨huv_top, huv_notP⟩ := Finset.mem_sdiff.mp he_mem
    -- Count edges of `packingEdges P` incident to `u`: it is 3 (from `K₅ \ {s(u, v)}`),
    -- yet also even (2 per triangle containing `u`).
    have hdeg_top : #(((⊤ : SimpleGraph (Fin 5)).edgeFinset).filter (fun f => u ∈ f)) = 4 := by
      fin_cases u <;> decide
    have hfilt_eq : (packingEdges P).filter (fun f => u ∈ f) =
        ((⊤ : SimpleGraph (Fin 5)).edgeFinset.filter (fun f => u ∈ f)).erase s(u, v) := by
      ext f
      simp only [Finset.mem_filter, Finset.mem_erase]
      constructor
      · rintro ⟨hfP, huf⟩
        refine ⟨fun heq => huv_notP (heq ▸ hfP), hPE_sub hfP, huf⟩
      · rintro ⟨hne, hfTop, huf⟩
        refine ⟨?_, huf⟩
        by_contra hfnotP
        have : f ∈ (⊤ : SimpleGraph (Fin 5)).edgeFinset \ packingEdges P :=
          Finset.mem_sdiff.mpr ⟨hfTop, hfnotP⟩
        rw [he_eq, mem_singleton] at this
        exact hne this
    have hcard3 : #((packingEdges P).filter (fun f => u ∈ f)) = 3 := by
      rw [hfilt_eq, Finset.card_erase_of_mem
        (Finset.mem_filter.mpr ⟨huv_top, Sym2.mem_mk_left u v⟩), hdeg_top]
    have hbiu : (packingEdges P).filter (fun f => u ∈ f) =
        P.biUnion (fun t => (triEdges t).filter (fun f => u ∈ f)) := by
      ext f
      simp only [Finset.mem_filter, mem_packingEdges_iff, Finset.mem_biUnion]
      constructor
      · rintro ⟨⟨t, ht, hft⟩, huf⟩; exact ⟨t, ht, hft, huf⟩
      · rintro ⟨t, ht, hft, huf⟩; exact ⟨⟨t, ht, hft⟩, huf⟩
    have heven_sum : ∀ (S : Finset (Finset (Fin 5))) (g : Finset (Fin 5) → ℕ),
        (∀ t ∈ S, Even (g t)) → Even (∑ t ∈ S, g t) := by
      intro S g hg
      induction S using Finset.induction_on with
      | empty => exact ⟨0, rfl⟩
      | @insert s S' hs ih =>
        rw [Finset.sum_insert hs]
        exact (hg s (mem_insert_self s S')).add (ih fun t ht => hg t (mem_insert_of_mem ht))
    have heven : Even (#((packingEdges P).filter (fun f => u ∈ f))) := by
      rw [hbiu, Finset.card_biUnion]
      · refine heven_sum P _ fun t ht => ?_
        obtain ⟨a, b, c, hab, hac, hbc, hteq⟩ := Finset.card_eq_three.mp (hP.isNClique ht).card_eq
        rw [hteq, triEdges_triple hab hac hbc]
        by_cases hu : u = a
        · subst hu
          have : ({s(u, b), s(u, c), s(b, c)} : Finset (Sym2 (Fin 5))).filter (fun f => u ∈ f) =
              {s(u, b), s(u, c)} := by
            ext f
            simp only [Finset.mem_filter, mem_insert, mem_singleton]
            constructor
            · rintro ⟨rfl | rfl | rfl, huf⟩
              · exact Or.inl rfl
              · exact Or.inr rfl
              · rcases Sym2.mem_iff.mp huf with rfl | rfl
                · exact absurd rfl hab
                · exact absurd rfl hac
            · rintro (rfl | rfl)
              · exact ⟨Or.inl rfl, Sym2.mem_mk_left _ _⟩
              · exact ⟨Or.inr (Or.inl rfl), Sym2.mem_mk_left _ _⟩
          rw [this, Finset.card_pair (by intro h; simp [hbc, hac] at h)]
          exact ⟨1, rfl⟩
        · by_cases hub : u = b
          · subst hub
            have : ({s(a, u), s(a, c), s(u, c)} : Finset (Sym2 (Fin 5))).filter (fun f => u ∈ f) =
                {s(a, u), s(u, c)} := by
              ext f
              simp only [Finset.mem_filter, mem_insert, mem_singleton]
              constructor
              · rintro ⟨rfl | rfl | rfl, huf⟩
                · exact Or.inl rfl
                · rcases Sym2.mem_iff.mp huf with rfl | rfl
                  · exact absurd rfl hab
                  · exact absurd rfl hbc
                · exact Or.inr rfl
              · rintro (rfl | rfl)
                · exact ⟨Or.inl rfl, Sym2.mem_mk_right _ _⟩
                · exact ⟨Or.inr (Or.inr rfl), Sym2.mem_mk_left _ _⟩
            rw [this, Finset.card_pair (by intro h; simp [hac, hbc, hab] at h)]
            exact ⟨1, rfl⟩
          · by_cases huc : u = c
            · subst huc
              have : ({s(a, b), s(a, u), s(b, u)} : Finset (Sym2 (Fin 5))).filter
                  (fun f => u ∈ f) = {s(a, u), s(b, u)} := by
                ext f
                simp only [Finset.mem_filter, mem_insert, mem_singleton]
                constructor
                · rintro ⟨rfl | rfl | rfl, huf⟩
                  · rcases Sym2.mem_iff.mp huf with rfl | rfl
                    · exact absurd rfl hac
                    · exact absurd rfl hbc
                  · exact Or.inl rfl
                  · exact Or.inr rfl
                · rintro (rfl | rfl)
                  · exact ⟨Or.inr (Or.inl rfl), Sym2.mem_mk_right _ _⟩
                  · exact ⟨Or.inr (Or.inr rfl), Sym2.mem_mk_right _ _⟩
              rw [this, Finset.card_pair (by intro h; simp [hab, hac] at h)]
              exact ⟨1, rfl⟩
            · have : ({s(a, b), s(a, c), s(b, c)} : Finset (Sym2 (Fin 5))).filter
                  (fun f => u ∈ f) = ∅ := by
                rw [Finset.filter_eq_empty_iff]
                intro f hf huf
                simp only [mem_insert, mem_singleton] at hf
                rcases hf with rfl | rfl | rfl
                · rcases Sym2.mem_iff.mp huf with h | h
                  · exact hu h
                  · exact hub h
                · rcases Sym2.mem_iff.mp huf with h | h
                  · exact hu h
                  · exact huc h
                · rcases Sym2.mem_iff.mp huf with h | h
                  · exact hub h
                  · exact huc h
              rw [this, Finset.card_empty]
              exact ⟨0, rfl⟩
      · intro s hs t ht hne
        exact (disjoint_triEdges_iff_card_inter_le_one.mpr
          (hP.card_inter_le_one hs ht hne)).mono
          (Finset.filter_subset _ _) (Finset.filter_subset _ _)
    rw [hcard3] at heven
    obtain ⟨k, hk⟩ := heven
    omega
  · let 𝒯 : Finset (Finset (Fin 5)) := {{0, 1, 2}, {0, 3, 4}}
    have h𝒯 : (⊤ : SimpleGraph (Fin 5)).IsEdgeDisjointTriangleFamily 𝒯 := by
      rw [isEdgeDisjointTriangleFamily_def]
      refine ⟨fun s hs => ?_, fun s hs t ht hne => ?_⟩
      · simp only [𝒯, mem_insert, mem_singleton] at hs
        rcases hs with rfl | rfl <;>
          exact ⟨fun a ha b hb hab => hab, by decide⟩
      · simp only [𝒯, mem_coe, mem_insert, mem_singleton] at hs ht
        rcases hs with rfl | rfl <;> rcases ht with rfl | rfl
        · exact absurd rfl hne
        · decide
        · decide
        · exact absurd rfl hne
    have hle := h𝒯.card_le_maxEdgeDisjointTriangles
    have hcard : #𝒯 = 2 := by decide
    omega

/-- `K₅` satisfies `τ(K₅) = 4`, matching Tuza's tight ratio `τ(K₅) = 2 ν(K₅)` (`Tuza.tex:36`). -/
theorem minTriangleTransversal_top_fin_five :
    (⊤ : SimpleGraph (Fin 5)).minTriangleTransversal = 4 := by
  apply le_antisymm
  · let E' : Finset (Sym2 (Fin 5)) := {s(0, 1), s(0, 2), s(1, 2), s(3, 4)}
    have hE' : (⊤ : SimpleGraph (Fin 5)).IsTriangleTransversal E' := by
      rw [isTriangleTransversal_iff_cliqueFinset]
      decide
    have hle := hE'.minTriangleTransversal_le
    have hcard : #E' = 4 := by decide
    omega
  · obtain ⟨E', hE', hcard⟩ :=
      (⊤ : SimpleGraph (Fin 5)).exists_isTriangleTransversal_card_eq_minTriangleTransversal
    -- By Mantel's bound on 5 vertices, a triangle-free graph on 5 vertices has at most 6 edges,
    -- so any transversal of `K₅` (which has 10 edges) must delete at least 4 edges.
    have hfree : ((⊤ : SimpleGraph (Fin 5)).deleteEdges (E' : Set (Sym2 (Fin 5)))).CliqueFree 3 :=
      (isTriangleTransversal_iff_cliqueFree_deleteEdges.mp hE').2
    set H := (⊤ : SimpleGraph (Fin 5)).deleteEdges (E' : Set (Sym2 (Fin 5)))
    classical
    have hH_edges : #H.edgeFinset ≤ 6 := by
      by_cases hne : H.edgeFinset.Nonempty
      · obtain ⟨e, he⟩ := hne
        induction e using Sym2.ind with | _ u v =>
        have huv : H.Adj u v := mem_edgeFinset.mp he
        have hstep :=
          H.card_edgeFinset_le_card_sub_one_add_induce_sdiff_of_cliqueFree_three hfree huv
        have hind_le : #(H.induce ({u, v}ᶜ : Set (Fin 5))).edgeFinset ≤ 2 := by
          -- Map edges of the 3-vertex induced subgraph into `triEdges {a, b, c}` and omit one
          -- non-edge (since `{a, b, c}` cannot be a triangle of `H`).
          let rem : Finset (Fin 5) := Finset.univ.filter (fun w => w ∉ ({u, v} : Finset (Fin 5)))
          have hrem_card : #rem = 3 := by
            have : #rem + #({u, v} : Finset (Fin 5)) = 5 := by
              have hsub : ({u, v} : Finset (Fin 5)) ⊆ Finset.univ := Finset.subset_univ _
              have heq : rem = Finset.univ \ ({u, v} : Finset (Fin 5)) := by
                ext w; simp [rem]
              rw [heq, Finset.card_sdiff_add_card_eq_card hsub, Finset.card_univ, Fintype.card_fin]
            rw [Finset.card_pair huv.ne] at this
            omega
          obtain ⟨a, b, c, hab, hac, hbc, hrem_eq⟩ := Finset.card_eq_three.mp hrem_card
          have hnot_all : ¬ (H.Adj a b ∧ H.Adj a c ∧ H.Adj b c) := fun ⟨h1, h2, h3⟩ =>
            hfree {a, b, c} (isNClique_triple h1 h2 h3)
          have hmap_sub :
              (H.induce ({u, v}ᶜ : Set (Fin 5))).edgeFinset.image (Sym2.map Subtype.val) ⊆
                (triEdges ({a, b, c} : Finset (Fin 5))).filter (· ∈ H.edgeSet) := by
            intro f hf
            obtain ⟨f', hf', rfl⟩ := Finset.mem_image.mp hf
            induction f' using Sym2.ind with | _ x y =>
            have hxy : H.Adj x.1 y.1 := mem_edgeFinset.mp hf'
            have hx : x.1 ∈ ({a, b, c} : Finset (Fin 5)) := by
              rw [← hrem_eq]
              refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun hmem => x.2 ?_⟩
              simpa using hmem
            have hy : y.1 ∈ ({a, b, c} : Finset (Fin 5)) := by
              rw [← hrem_eq]
              refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun hmem => y.2 ?_⟩
              simpa using hmem
            exact Finset.mem_filter.mpr
              ⟨mk_mem_triEdges_iff.mpr ⟨hx, hy, hxy.ne⟩, hxy⟩
          have hstrict :
              (triEdges ({a, b, c} : Finset (Fin 5))).filter (· ∈ H.edgeSet) ⊂
                triEdges ({a, b, c} : Finset (Fin 5)) := by
            refine Finset.ssubset_iff_subset_ne.mpr ⟨Finset.filter_subset _ _, fun heq => ?_⟩
            apply hnot_all
            refine ⟨?_, ?_, ?_⟩
            · have hmem : s(a, b) ∈ (triEdges ({a, b, c} : Finset (Fin 5))).filter
                  (· ∈ H.edgeSet) := heq.symm ▸ mk_mem_triEdges_iff.mpr ⟨by simp, by simp, hab⟩
              exact H.mem_edgeSet.mp (Finset.mem_filter.mp hmem).2
            · have hmem : s(a, c) ∈ (triEdges ({a, b, c} : Finset (Fin 5))).filter
                  (· ∈ H.edgeSet) := heq.symm ▸ mk_mem_triEdges_iff.mpr ⟨by simp, by simp, hac⟩
              exact H.mem_edgeSet.mp (Finset.mem_filter.mp hmem).2
            · have hmem : s(b, c) ∈ (triEdges ({a, b, c} : Finset (Fin 5))).filter
                  (· ∈ H.edgeSet) := heq.symm ▸ mk_mem_triEdges_iff.mpr ⟨by simp, by simp, hbc⟩
              exact H.mem_edgeSet.mp (Finset.mem_filter.mp hmem).2
          have hcard_lt : #((triEdges ({a, b, c} : Finset (Fin 5))).filter (· ∈ H.edgeSet)) < 3 :=
            (Finset.card_lt_card hstrict).trans_eq
              (card_triEdges_of_card_three (by rw [← hrem_eq]; exact hrem_card))
          have hinj : Function.Injective (Sym2.map (Subtype.val :
              {w : Fin 5 // w ∈ ({u, v}ᶜ : Set (Fin 5))} → Fin 5)) := by
            intro e₁ e₂ heq
            induction e₁ using Sym2.ind with | _ x₁ y₁ =>
            induction e₂ using Sym2.ind with | _ x₂ y₂ =>
            rcases Sym2.eq_iff.mp heq with ⟨h1, h2⟩ | ⟨h1, h2⟩
            · rw [Subtype.ext h1, Subtype.ext h2]
            · rw [Subtype.ext h1, Subtype.ext h2, Sym2.eq_swap]
          have hcard_im := Finset.card_image_of_injective
            (H.induce ({u, v}ᶜ : Set (Fin 5))).edgeFinset hinj
          have hle := Finset.card_le_card hmap_sub
          omega
        have hc5 : Fintype.card (Fin 5) = 5 := Fintype.card_fin 5
        omega
      · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty]
        omega
    have hE'_sub : E' ⊆ (⊤ : SimpleGraph (Fin 5)).edgeFinset :=
      fun e he => mem_edgeFinset.mpr (hE'.mem_edgeSet he)
    have hH_eq : H.edgeFinset = (⊤ : SimpleGraph (Fin 5)).edgeFinset \ E' := by
      ext e
      simp only [H, mem_edgeFinset, Finset.mem_sdiff, SimpleGraph.edgeSet_deleteEdges,
        Set.mem_sdiff, Finset.mem_coe]
    have hsplit := Finset.card_sdiff_add_card_eq_card hE'_sub
    have htop10 : #((⊤ : SimpleGraph (Fin 5)).edgeFinset) = 10 := by decide
    rw [← hH_eq] at hsplit
    omega

/-- Non-vacuity witness on `K₅` (`Tuza.tex:36`): `ν(K₅) = 2`, `τ(K₅) = 4`, and
`τ(K₅) ≤ (165/59)ν(K₅)`. -/
theorem witness_K5 :
    (⊤ : SimpleGraph (Fin 5)).maxEdgeDisjointTriangles = 2 ∧
    (⊤ : SimpleGraph (Fin 5)).minTriangleTransversal = 4 ∧
    ((⊤ : SimpleGraph (Fin 5)).minTriangleTransversal : ℚ) ≤
      (165 / 59 : ℚ) * ((⊤ : SimpleGraph (Fin 5)).maxEdgeDisjointTriangles : ℚ) := by
  exact ⟨maxEdgeDisjointTriangles_top_fin_five,
    minTriangleTransversal_top_fin_five,
    theorem_main (⊤ : SimpleGraph (Fin 5))⟩

end ConcreteWitnesses

end Papers.arxiv_2609_13831
