module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anton Dochtermann, Bennet Goeckner, Marta
   Pavelka, "Chordality, syzygies, and shellability for hypergraphic analogues of interval
   graphs", arXiv:2606.28610, https://arxiv.org/abs/2606.28610. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2606_28610.UnderclosedCointerval
public import Papers.arxiv_2606_28610.VertexDecomposability

/-!
# Vertex Decomposability and Shellability of Dual Complexes of Underclosed Clutters

Formalization of Corollary 4.5 and Section 5 (line 699) of
Dochtermann–Goeckner–Pavelka (`arXiv:2606.28610`):
- For any underclosed `k`-uniform hypergraph `H` on a finite vertex type `V` with
  `k < Fintype.card V`, the dual complex `dual H` is vertex decomposable and hence pure
  shellable of dimension `Fintype.card V - k - 1`.

## Main declarations

- `Papers.arxiv_2606_28610.dual_isVertexDecomposable_of_isUnderclosedWith`,
  `Papers.arxiv_2606_28610.dual_isVertexDecomposable_of_isUnderclosed`,
  `Papers.arxiv_2606_28610.dual_isShellable_of_isUnderclosed`.

## Source correspondence

- `Interval_ArXiv.tex` (`arXiv:2606.28610`):
  - Section 4 (`\label{cor:dualisVD}`, lines 685–692):
    `dual_isVertexDecomposable_of_isUnderclosedWith`,
    `dual_isVertexDecomposable_of_isUnderclosed`,
    `dual_isShellable_of_isUnderclosed`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2606_28610

section DualDecomposability

universe u_1

variable {V : Type u_1}
/-- **Vertex decomposability of the dual complex** (`\label{cor:dualisVD}`, fixed-order form):
if `H` is an underclosed `k`-uniform hypergraph on a finite linearly ordered vertex type `V`
with `k < Fintype.card V`, then `dual H` is vertex decomposable. -/
theorem dual_isVertexDecomposable_of_isUnderclosedWith [LinearOrder V] [Fintype V] [DecidableEq V]
    {k : ℕ} (H : TauCeti.UniformHypergraph k V) (hk : k < Fintype.card V)
    (hu : (toClutter H).IsUnderclosedWith) :
    IsVertexDecomposable (dual H) := by
  suffices h : ∀ (n : ℕ) {W : Type u_1} [LinearOrder W] [Fintype W] [DecidableEq W]
      {k : ℕ} (H : TauCeti.UniformHypergraph k W),
      Fintype.card W = n → k < n →
      (toClutter H).IsUnderclosedWith →
      IsVertexDecomposable (dual H) from h (Fintype.card V) H rfl hk hu
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro W instLin instFin instDec k H hn hkn hu
    rcases Nat.eq_zero_or_pos k with rfl | hkpos
    · by_cases hemp : (∅ : Finset W) ∈ H.edges
      · have hbot : dual H = ⊥ := by
          refine eq_bot_iff.mpr fun σ hσ ↦ ?_
          obtain ⟨_, e, hcard, hedge, _⟩ := mem_dual_iff.mp hσ
          exact hedge (Finset.card_eq_zero.mp hcard ▸ hemp)
        rw [hbot]
        exact IsVertexDecomposable.bot
      · have hsim : dual H = PreAbstractSimplicialComplex.simplex Finset.univ := by
          refine SetLike.ext fun σ ↦ ?_
          rw [mem_dual_iff, PreAbstractSimplicialComplex.mem_simplex]
          exact ⟨fun ⟨hσne, _⟩ ↦ ⟨hσne, Finset.subset_univ σ⟩,
            fun ⟨hσne, _⟩ ↦ ⟨hσne, ∅, Finset.card_empty, hemp, by simp⟩⟩
        rw [hsim]
        exact IsVertexDecomposable.simplex (Finset.card_pos.mp (by simp [hn]; omega))
    · by_cases hkn1 : k + 1 = n
      · refine isVertexDecomposable_of_card_le_one fun σ hσ ↦ ?_
        obtain ⟨_, e, hcard, _, hsub⟩ := mem_dual_iff.mp hσ
        have hcomp : (Finset.univ \ e).card = 1 := by
          rw [Finset.card_sdiff_of_subset (Finset.subset_univ e), Finset.card_univ, hn, hcard]
          omega
        exact hcomp ▸ Finset.card_le_card hsub
      · have hkn_lt : k + 1 < n := by omega
        have hWne : (Finset.univ : Finset W).Nonempty :=
          Finset.card_pos.mp (by simp [hn]; omega)
        let m : W := Finset.univ.max' hWne
        let W' := {x : W // x ≠ m}
        let valEmb : W' ↪ W := ⟨Subtype.val, Subtype.val_injective⟩
        have hW'card : Fintype.card W' = n - 1 := by
          have : Fintype.card W' = Fintype.card {x : W // x ∉ ({m} : Finset W)} :=
            Fintype.card_congr (Equiv.subtypeEquivRight fun x ↦ by simp)
          rw [this, Fintype.card_subtype_compl, Fintype.card_coe, Finset.card_singleton, hn]
        let H_del : TauCeti.UniformHypergraph k W' :=
          { edges := Finset.univ.filter fun e' : Finset W' ↦ e'.map valEmb ∈ H.edges
            edge_card := fun e' he' ↦ by
              have hmem := (Finset.mem_filter.mp he').2
              have := H.edge_card _ hmem
              simpa using this }
        have hu_del : (toClutter H_del).IsUnderclosedWith := by
          have hdel_sub := hu.delSubtype (v := m)
          intro e' f' he' hcard hne hmin hle
          have he'' : e' ∈ ((toClutter H).delSubtype m).circuits := by
            rw [Clutter.mem_delSubtype_circuits, mem_toClutter_circuits]
            exact (Finset.mem_filter.mp he').2
          have hf'' := hdel_sub he'' hcard hne hmin hle
          rw [Clutter.mem_delSubtype_circuits, mem_toClutter_circuits] at hf''
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ f', hf''⟩
        have hlink_eq : (dual H).link {m} = (dual H_del).map Subtype.val := by
          refine SetLike.ext fun σ ↦ ?_
          simp only [PreAbstractSimplicialComplex.mem_link_nonempty,
            Finset.disjoint_singleton_right, mem_dual_iff,
            PreAbstractSimplicialComplex.mem_map_iff, H_del, Finset.mem_filter,
            Finset.mem_univ, true_and]
          constructor
          · rintro ⟨hσne, hmσ, _, e, hcard, hedge, hsub⟩
            have hme : m ∉ e := fun hm_in ↦ by
              have : m ∈ Finset.univ \ e :=
                hsub (Finset.mem_union_right _ (Finset.mem_singleton_self m))
              exact (Finset.mem_sdiff.mp this).2 hm_in
            let σ' : Finset W' := Finset.univ.filter fun x : W' ↦ x.1 ∈ σ
            let e' : Finset W' := Finset.univ.filter fun x : W' ↦ x.1 ∈ e
            have hσ'_img : σ'.image Subtype.val = σ := by
              ext y
              simp only [σ', Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
              exact ⟨fun ⟨x, hxσ, hxy⟩ ↦ hxy ▸ hxσ,
                fun hyσ ↦ ⟨⟨y, fun h ↦ hmσ (h ▸ hyσ)⟩, hyσ, rfl⟩⟩
            have he'_map : e'.map valEmb = e := by
              ext y
              simp only [e', valEmb, Finset.mem_map, Finset.mem_filter, Finset.mem_univ,
                true_and, Function.Embedding.coeFn_mk]
              exact ⟨fun ⟨x, hxe, hxy⟩ ↦ hxy ▸ hxe,
                fun hye ↦ ⟨⟨y, fun h ↦ hme (h ▸ hye)⟩, hye, rfl⟩⟩
            refine ⟨σ', ⟨?_, e', ?_, ?_, ?_⟩, hσ'_img⟩
            · obtain ⟨y, hyσ⟩ := hσne
              exact ⟨⟨y, fun h ↦ hmσ (h ▸ hyσ)⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hyσ⟩⟩
            · rw [← Finset.card_map valEmb, he'_map]; exact hcard
            · rw [he'_map]; exact hedge
            · intro x hx
              have hxσ : x.1 ∈ σ := (Finset.mem_filter.mp hx).2
              have hxsdiff := hsub (Finset.mem_union_left _ hxσ)
              simp only [Finset.mem_sdiff, Finset.mem_univ, true_and] at hxsdiff ⊢
              simp [e', hxsdiff]
          · rintro ⟨σ', ⟨hσ'ne, e', hcard', hedge', hsub'⟩, rfl⟩
            refine ⟨hσ'ne.image (f := Subtype.val), ?_,
              (hσ'ne.image (f := Subtype.val)).mono Finset.subset_union_left, e'.map valEmb,
              by simpa using hcard', hedge', ?_⟩
            · intro hm
              obtain ⟨x, _, hxm⟩ := Finset.mem_image.mp hm
              exact x.2 hxm
            · intro y hy
              simp only [Finset.mem_union, Finset.mem_image, Finset.mem_singleton] at hy
              simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_map, valEmb,
                Function.Embedding.coeFn_mk]
              rcases hy with ⟨x, hxσ', rfl⟩ | rfl
              · rintro ⟨z, hz, hzx⟩
                have hxe' : x ∈ e' := Subtype.ext hzx ▸ hz
                have := hsub' hxσ'
                simp only [Finset.mem_sdiff, Finset.mem_univ, true_and] at this
                exact this hxe'
              · rintro ⟨z, _, hzm⟩
                exact z.2 hzm
        have hlink_vd : IsVertexDecomposable ((dual H).link {m}) := by
          rw [hlink_eq]
          exact (ih (n - 1) (by omega) H_del hW'card (by omega) hu_del).of_map Subtype.val_injective
        by_cases hk1 : k = 1
        · -- `k = 1`: either `{m} ∈ H.edges` (cone with apex `m`) or `{m} ∉ H.edges`
          subst hk1
          by_cases hmH : ({m} : Finset W) ∈ H.edges
          · by_cases hbot : dual H = ⊥
            · rw [hbot]; exact IsVertexDecomposable.bot
            · have hlink_ne : (dual H).link {m} ≠ ⊥ := by
                intro hlbot
                apply hbot
                refine eq_bot_iff.mpr fun σ hσ ↦ ?_
                obtain ⟨hσne, e, hcard, hedge, hsub⟩ := mem_dual_iff.mp hσ
                obtain ⟨a, rfl⟩ := Finset.card_eq_one.mp hcard
                have ham : a ≠ m := fun h ↦ hedge (h ▸ hmH)
                by_cases hσm : σ = {m}
                · have hW'_gt : 1 < Fintype.card W' := by omega
                  obtain ⟨x₁, x₂, hxne⟩ := Fintype.one_lt_card_iff.mp hW'_gt
                  have hex : ∃ x : W', x.1 ≠ a := by
                    by_cases h1 : x₁.1 = a
                    · exact ⟨x₂, fun h2 ↦ hxne (Subtype.ext (h1.trans h2.symm))⟩
                    · exact ⟨x₁, h1⟩
                  obtain ⟨x, hxa⟩ := hex
                  have hx_link : ({x.1} : Finset W) ∈ (dual H).link {m} := by
                    refine PreAbstractSimplicialComplex.mem_link_nonempty.mpr
                      ⟨Finset.singleton_nonempty _,
                       Finset.disjoint_singleton_right.mpr (by simp [x.2.symm]),
                       mem_dual_iff.mpr
                         ⟨Finset.union_nonempty.mpr (Or.inl (Finset.singleton_nonempty _)),
                          {a}, Finset.card_singleton a, hedge, ?_⟩⟩
                    intro z hz
                    simp only [Finset.mem_union, Finset.mem_singleton, Finset.mem_sdiff,
                      Finset.mem_univ, true_and] at hz ⊢
                    rcases hz with rfl | rfl
                    · exact hxa
                    · exact ham.symm
                  rw [hlbot] at hx_link
                  exact hx_link
                · obtain ⟨y, hyσ⟩ := hσne
                  have hym : y ≠ m := by
                    intro h; subst h
                    apply hσm
                    ext z; simp only [Finset.mem_singleton]
                    refine ⟨fun hzσ ↦ ?_, fun hz ↦ hz ▸ hyσ⟩
                    by_contra hzm
                    have hz_link : ({z} : Finset W) ∈ (dual H).link {m} :=
                      PreAbstractSimplicialComplex.mem_link_nonempty.mpr
                        ⟨Finset.singleton_nonempty z,
                         Finset.disjoint_singleton_right.mpr (by simp [Ne.symm hzm]),
                         ((dual H).isRelLowerSet_faces hσ).2
                           (Finset.union_subset (Finset.singleton_subset_iff.mpr hzσ)
                             (Finset.singleton_subset_iff.mpr hyσ))
                           (Finset.union_nonempty.mpr (Or.inl (Finset.singleton_nonempty z)))⟩
                    rw [hlbot] at hz_link; exact hz_link
                  have hy_link : ({y} : Finset W) ∈ (dual H).link {m} := by
                    refine PreAbstractSimplicialComplex.mem_link_nonempty.mpr
                      ⟨Finset.singleton_nonempty y,
                       Finset.disjoint_singleton_right.mpr (by simp [hym.symm]),
                       mem_dual_iff.mpr
                         ⟨Finset.union_nonempty.mpr (Or.inl (Finset.singleton_nonempty _)),
                          {a}, Finset.card_singleton a, hedge, ?_⟩⟩
                    intro z hz
                    simp only [Finset.mem_union, Finset.mem_singleton, Finset.mem_sdiff,
                      Finset.mem_univ, true_and] at hz ⊢
                    rcases hz with rfl | rfl
                    · have hysdiff := hsub hyσ
                      simp only [Finset.mem_sdiff, Finset.mem_univ, Finset.mem_singleton,
                        true_and] at hysdiff
                      exact hysdiff
                    · exact ham.symm
                  rw [hlbot] at hy_link; exact hy_link
              have hcone_eq : dual H = coneApex m (dual H_del) := by
                refine SetLike.ext fun σ ↦ ?_
                simp only [mem_dual_iff, mem_coneApex]
                constructor
                · rintro ⟨hσne, e, hcard, hedge, hsub⟩
                  refine ⟨hσne, ?_⟩
                  obtain ⟨a, rfl⟩ := Finset.card_eq_one.mp hcard
                  have ham : a ≠ m := fun h ↦ hedge (h ▸ hmH)
                  by_cases hσm : σ = {m}
                  · exact Or.inl hσm
                  · right
                    let τ : Finset W' := Finset.univ.filter fun x : W' ↦ x.1 ∈ σ
                    have hτne : τ.Nonempty := by
                      by_contra h0
                      rw [Finset.not_nonempty_iff_eq_empty] at h0
                      apply hσm
                      ext y; simp only [Finset.mem_singleton]
                      refine ⟨fun hyσ ↦ ?_, fun hy ↦ ?_⟩
                      · by_contra hym
                        have hx : (⟨y, hym⟩ : W') ∈ τ :=
                          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hyσ⟩
                        rw [h0] at hx; exact Finset.notMem_empty _ hx
                      · obtain ⟨z, hzσ⟩ := hσne
                        by_cases hzm : z = m
                        · exact hy ▸ hzm ▸ hzσ
                        · have hx : (⟨z, hzm⟩ : W') ∈ τ :=
                            Finset.mem_filter.mpr ⟨Finset.mem_univ _, hzσ⟩
                          rw [h0] at hx; exact False.elim (Finset.notMem_empty _ hx)
                    have hτ_dual : τ ∈ dual H_del := by
                      refine mem_dual_iff.mpr ⟨hτne, {⟨a, ham⟩}, Finset.card_singleton _, ?_, ?_⟩
                      · simpa [H_del, valEmb] using hedge
                      · intro x hx
                        have hxσ : x.1 ∈ σ := (Finset.mem_filter.mp hx).2
                        have hxsdiff := hsub hxσ
                        simp only [Finset.mem_sdiff, Finset.mem_univ, Finset.mem_singleton,
                          true_and] at hxsdiff ⊢
                        exact fun hxa ↦ hxsdiff (congrArg Subtype.val hxa)
                    have hτ_img : τ.map valEmb = σ.erase m := by
                      ext y
                      simp only [τ, valEmb, Finset.mem_map, Finset.mem_filter, Finset.mem_univ,
                        true_and, Function.Embedding.coeFn_mk, Finset.mem_erase]
                      exact ⟨fun ⟨x, hxσ, hxy⟩ ↦ ⟨hxy ▸ x.2, hxy ▸ hxσ⟩,
                        fun ⟨hym, hyσ⟩ ↦ ⟨⟨y, hym⟩, hyσ, rfl⟩⟩
                    refine ⟨τ, ?_, ?_⟩
                    · simpa [H_del] using hτ_dual
                    · by_cases hmσ : m ∈ σ
                      · right; rw [hτ_img, Finset.insert_erase hmσ]
                      · left; rw [hτ_img, Finset.erase_eq_of_notMem hmσ]
                · rintro ⟨hσne, rfl | ⟨τ, hτ_dual, rfl | rfl⟩⟩
                  · obtain ⟨ρ, hρlink, _⟩ :=
                      IsConcreteLE.exists_of_lt (bot_lt_iff_ne_bot.mpr hlink_ne)
                    obtain ⟨_, _, hρm⟩ := PreAbstractSimplicialComplex.mem_link_nonempty.mp hρlink
                    obtain ⟨_, e, hcard, hedge, hsub⟩ := mem_dual_iff.mp hρm
                    exact ⟨hσne, e, hcard, hedge, (Finset.subset_union_right).trans hsub⟩
                  · obtain ⟨_, e', hcard', hedge', hsub'⟩ := mem_dual_iff.mp hτ_dual
                    simp only [H_del, Finset.mem_filter, Finset.mem_univ, true_and] at hedge'
                    refine ⟨hσne, e'.map valEmb, by simpa using hcard', hedge', ?_⟩
                    intro y hy
                    obtain ⟨x, hxτ, rfl⟩ := Finset.mem_map.mp hy
                    have := hsub' hxτ
                    simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_map, valEmb,
                      Function.Embedding.coeFn_mk] at this ⊢
                    rintro ⟨z, hz, hzx⟩
                    exact this (Subtype.ext hzx ▸ hz)
                  · obtain ⟨_, e', hcard', hedge', hsub'⟩ := mem_dual_iff.mp hτ_dual
                    simp only [H_del, Finset.mem_filter, Finset.mem_univ, true_and] at hedge'
                    refine ⟨hσne, e'.map valEmb, by simpa using hcard', hedge', ?_⟩
                    intro y hy
                    simp only [Finset.mem_insert, Finset.mem_map, Function.Embedding.coeFn_mk] at hy
                    simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_map, valEmb,
                      Function.Embedding.coeFn_mk]
                    rcases hy with rfl | ⟨x, hxτ, rfl⟩
                    · rintro ⟨z, _, hzm⟩; exact z.2 hzm
                    · rintro ⟨z, hz, hzx⟩
                      have := hsub' hxτ
                      simp only [Finset.mem_sdiff, Finset.mem_univ, true_and] at this
                      exact this (Subtype.ext hzx ▸ hz)
              rw [hcone_eq]
              have hlink_del_ne : dual H_del ≠ ⊥ := by
                intro hdel_bot
                apply hlink_ne
                rw [hlink_eq, hdel_bot]
                refine SetLike.ext fun ω ↦ ?_
                rw [PreAbstractSimplicialComplex.mem_map_iff]
                constructor
                · rintro ⟨τ, hτ, _⟩
                  exact False.elim hτ
                · intro hω
                  exact False.elim hω
              exact isVertexDecomposable_coneApex m
                (ih (n - 1) (by omega) H_del hW'card (by omega) hu_del) hlink_del_ne
          · -- `{m} ∉ H.edges`: `(dual H).deletion {m} = simplex (Finset.univ.erase m)`
            have hdel_sim : (dual H).deletion {m} =
                PreAbstractSimplicialComplex.simplex (Finset.univ.erase m) := by
              refine SetLike.ext fun σ ↦ ?_
              simp only [PreAbstractSimplicialComplex.mem_deletion, mem_dual_iff,
                Finset.singleton_subset_iff, PreAbstractSimplicialComplex.mem_simplex]
              constructor
              · rintro ⟨⟨hσne, _⟩, hmσ⟩
                exact ⟨hσne, fun x hx ↦ Finset.mem_erase.mpr
                  ⟨fun h ↦ hmσ (h ▸ hx), Finset.mem_univ x⟩⟩
              · rintro ⟨hσne, hsub⟩
                refine ⟨⟨hσne, {m}, Finset.card_singleton m, hmH, ?_⟩, ?_⟩
                · intro x hx
                  have := Finset.mem_erase.mp (hsub hx)
                  simp [this.1]
                · intro hm
                  exact (Finset.mem_erase.mp (hsub hm)).1 rfl
            have hshed : IsSheddingVertex (dual H) m := by
              rw [isSheddingVertex_iff]
              intro F hF
              rw [isFacet_iff] at hF ⊢
              rw [hdel_sim] at hF
              have hF_eq : F = Finset.univ.erase m := by
                have hsub := (PreAbstractSimplicialComplex.mem_simplex.mp hF.1).2
                exact (hF.2 (PreAbstractSimplicialComplex.mem_simplex.mpr
                  ⟨Finset.card_pos.mp (by rw [Finset.card_erase_of_mem (Finset.mem_univ m),
                    Finset.card_univ, hn]; omega), Finset.Subset.rfl⟩) hsub).symm
              subst hF_eq
              refine ⟨?_, fun G hG hsub ↦ ?_⟩
              · rw [← hdel_sim] at hF
                exact PreAbstractSimplicialComplex.deletion_le hF.1
              · by_cases hmG : m ∈ G
                · exfalso
                  obtain ⟨_, e, hcard, hedge, hGsub⟩ := mem_dual_iff.mp hG
                  obtain ⟨a, rfl⟩ := Finset.card_eq_one.mp hcard
                  by_cases ham : a = m
                  · subst ham
                    have := hGsub hmG
                    simp at this
                  · have ha_in : a ∈ Finset.univ.erase m :=
                      Finset.mem_erase.mpr ⟨ham, Finset.mem_univ a⟩
                    have := hGsub (hsub ha_in)
                    simp at this
                · exact Finset.Subset.antisymm
                    (fun x hx ↦ Finset.mem_erase.mpr ⟨fun h ↦ hmG (h ▸ hx), Finset.mem_univ x⟩)
                    hsub
            by_cases hall : ∀ x : W, x ≠ m → ({x} : Finset W) ∈ H.edges
            · have hdual_sim : dual H =
                  PreAbstractSimplicialComplex.simplex (Finset.univ.erase m) := by
                refine SetLike.ext fun σ ↦ ?_
                simp only [mem_dual_iff, PreAbstractSimplicialComplex.mem_simplex]
                constructor
                · rintro ⟨hσne, e, hcard, hedge, hsub⟩
                  obtain ⟨a, rfl⟩ := Finset.card_eq_one.mp hcard
                  have ham : a = m := by
                    by_contra hne
                    exact hedge (hall a hne)
                  subst ham
                  refine ⟨hσne, fun x hx ↦ ?_⟩
                  have hxs := hsub hx
                  simp only [Finset.mem_sdiff, Finset.mem_univ, Finset.mem_singleton, true_and]
                    at hxs
                  exact Finset.mem_erase.mpr ⟨hxs, Finset.mem_univ x⟩
                · rintro ⟨hσne, hsub⟩
                  refine ⟨hσne, {m}, Finset.card_singleton m, hmH, fun x hx ↦ ?_⟩
                  have hxe := Finset.mem_erase.mp (hsub hx)
                  simp [hxe.1]
              rw [hdual_sim]
              exact IsVertexDecomposable.simplex (Finset.card_pos.mp
                (by rw [Finset.card_erase_of_mem (Finset.mem_univ m), Finset.card_univ, hn]; omega))
            · push Not at hall
              obtain ⟨x, hxne, hxnot⟩ := hall
              have hmv : ({m} : Finset W) ∈ dual H :=
                mem_dual_iff.mpr ⟨Finset.singleton_nonempty m, {x}, Finset.card_singleton x,
                  hxnot, by simp [hxne.symm]⟩
              exact IsVertexDecomposable.shedding m hmv hshed
                (hdel_sim ▸ IsVertexDecomposable.simplex (Finset.card_pos.mp
                  (by rw [Finset.card_erase_of_mem (Finset.mem_univ m),
                    Finset.card_univ, hn]; omega)))
                hlink_vd
        · -- `k ≥ 2`: `m = max' W` is ALWAYS a shedding vertex of `dual H`!
          let H_top : TauCeti.UniformHypergraph (k - 1) W' :=
            { edges := Finset.univ.filter fun e' : Finset W' ↦
                insert m (e'.map valEmb) ∈ H.edges
              edge_card := fun e' he' ↦ by
                have hmem := (Finset.mem_filter.mp he').2
                have hm_not : m ∉ e'.map valEmb := by
                  simp only [valEmb, Finset.mem_map, Function.Embedding.coeFn_mk]
                  rintro ⟨x, _, hxm⟩; exact x.2 hxm
                have hcard := H.edge_card _ hmem
                rw [Finset.card_insert_of_notMem hm_not, Finset.card_map] at hcard
                omega }
          have h_order_congr : ∀ {s₁ s₂ : Finset W} (hs : s₁ = s₂) {m_c : ℕ}
              (h₁ : s₁.card = m_c) (h₂ : s₂.card = m_c) (idx : Fin m_c),
              s₁.orderEmbOfFin h₁ idx = s₂.orderEmbOfFin h₂ idx := by
            intro s₁ s₂ hs m_c h₁ h₂ idx
            subst hs; rfl
          -- Helper: for any `e' : Finset W'` with `e'.card = k - 1`, the sorted elements of
          -- `insert m (e'.map valEmb)` at `i < k - 1` equal `(e'[i]).1`, and at `k - 1` equal `m`.
          have h_ins_order_lt : ∀ (e' : Finset W') (hcard : e'.card = k - 1) (i : Fin (k - 1)),
              have hcard_ins : (insert m (e'.map valEmb)).card = k := by
                have hm_not : m ∉ e'.map valEmb := by
                  simp only [valEmb, Finset.mem_map, Function.Embedding.coeFn_mk]
                  rintro ⟨x, _, hxm⟩; exact x.2 hxm
                rw [Finset.card_insert_of_notMem hm_not, Finset.card_map, hcard]; omega
              (insert m (e'.map valEmb)).orderEmbOfFin hcard_ins ⟨i.1, by omega⟩ =
                (e'.orderEmbOfFin hcard i).1 := by
            intro e' hcard i hcard_ins
            have hle1 : (insert m (e'.map valEmb)).orderEmbOfFin hcard_ins ⟨i.1, by omega⟩ ≤
                (e'.orderEmbOfFin hcard i).1 := by
              rw [@orderEmbOfFin_le_iff W instLin (insert m (e'.map valEmb)) k hcard_ins
                ⟨i.1, by omega⟩ (e'.orderEmbOfFin hcard i).1]
              have hi_card := (@orderEmbOfFin_le_iff W' inferInstance e' (k - 1) hcard i
                (e'.orderEmbOfFin hcard i)).mp le_rfl
              refine hi_card.trans (Finset.card_le_card_of_injOn (fun x ↦ x.1) ?_ ?_)
              · intro x hx
                simp only [Finset.coe_filter, Set.mem_ofPred_eq] at hx ⊢
                exact ⟨Finset.mem_insert_of_mem (Finset.mem_map.mpr ⟨x, hx.1, rfl⟩), hx.2⟩
              · intro x _ y _ hxy
                exact Subtype.ext hxy
            have hle2 : (e'.orderEmbOfFin hcard i).1 ≤
                (insert m (e'.map valEmb)).orderEmbOfFin hcard_ins ⟨i.1, by omega⟩ := by
              let z := (insert m (e'.map valEmb)).orderEmbOfFin hcard_ins ⟨i.1, by omega⟩
              have hz_lt_m : z < m := by
                have hm_eq : m = (insert m (e'.map valEmb)).orderEmbOfFin hcard_ins
                    ⟨k - 1, by omega⟩ := by
                  apply le_antisymm
                  · have hm_range :
                        m ∈ Set.range ((insert m (e'.map valEmb)).orderEmbOfFin hcard_ins) := by
                      rw [Finset.range_orderEmbOfFin]
                      exact Finset.mem_insert_self m _
                    obtain ⟨j₀, hj₀⟩ := hm_range
                    conv_lhs => rw [← hj₀]
                    exact ((insert m (e'.map valEmb)).orderEmbOfFin hcard_ins).monotone
                      (Nat.le_pred_of_lt j₀.2)
                  · exact Finset.le_max' Finset.univ _ (Finset.mem_univ _)
                rw [hm_eq]
                exact (insert m (e'.map valEmb)).orderEmbOfFin hcard_ins |>.strictMono
                  (by simp [Fin.lt_def])
              have hz_mem : z ∈ insert m (e'.map valEmb) :=
                Finset.orderEmbOfFin_mem _ hcard_ins _
              rcases Finset.mem_insert.mp hz_mem with hzm | hmap
              · exact absurd hzm (ne_of_lt hz_lt_m)
              · obtain ⟨x, hxe', hxz⟩ := Finset.mem_map.mp hmap
                have hxz' : x.1 = z := hxz
                dsimp only [z] at hxz'
                conv_rhs => rw [← hxz']
                change (e'.orderEmbOfFin hcard i) ≤ x
                rw [@orderEmbOfFin_le_iff W' inferInstance e' (k - 1) hcard i x]
                have hcnt := (@orderEmbOfFin_le_iff W instLin (insert m (e'.map valEmb)) k hcard_ins
                  ⟨i.1, by omega⟩ x.1).mp (by rw [hxz'])
                refine hcnt.trans (Finset.card_le_card_of_injOn
                  (fun y : W ↦ if hym : y = m then x else ⟨y, hym⟩) ?_ ?_)
                · intro y hy
                  simp only [Finset.mem_coe, Finset.mem_filter] at hy ⊢
                  rcases Finset.mem_insert.mp hy.1 with rfl | hmap'
                  · exfalso
                    exact x.2
                      (le_antisymm (Finset.le_max' Finset.univ x.1 (Finset.mem_univ _)) hy.2)
                  · obtain ⟨u, hue', rfl⟩ := Finset.mem_map.mp hmap'
                    simp only [valEmb, Function.Embedding.coeFn_mk] at hy ⊢
                    rw [dite_eq_right u.2]
                    exact ⟨hue', hy.2⟩
                · intro y₁ hy₁ y₂ hy₂ h
                  have hy₁_le : y₁ ≤ x.1 := (Finset.mem_filter.mp (Finset.mem_coe.mp hy₁)).2
                  have hy₂_le : y₂ ≤ x.1 := (Finset.mem_filter.mp (Finset.mem_coe.mp hy₂)).2
                  have hy₁m : y₁ ≠ m := by
                    rintro rfl
                    exact x.2
                      (le_antisymm (Finset.le_max' Finset.univ x.1 (Finset.mem_univ _)) hy₁_le)
                  have hy₂m : y₂ ≠ m := by
                    rintro rfl
                    exact x.2
                      (le_antisymm (Finset.le_max' Finset.univ x.1 (Finset.mem_univ _)) hy₂_le)
                  simp only [hy₁m, hy₂m, ↓reduceDIte] at h
                  exact congrArg Subtype.val h
            exact le_antisymm hle1 hle2
          have h_ins_order_last : ∀ (e' : Finset W') (hcard : e'.card = k - 1),
              have hcard_ins : (insert m (e'.map valEmb)).card = k := by
                have hm_not : m ∉ e'.map valEmb := by
                  simp only [valEmb, Finset.mem_map, Function.Embedding.coeFn_mk]
                  rintro ⟨x, _, hxm⟩; exact x.2 hxm
                rw [Finset.card_insert_of_notMem hm_not, Finset.card_map, hcard]; omega
              (insert m (e'.map valEmb)).orderEmbOfFin hcard_ins ⟨k - 1, by omega⟩ = m := by
            intro e' hcard hcard_ins
            apply le_antisymm (Finset.le_max' Finset.univ _ (Finset.mem_univ _))
            have hm_range :
                m ∈ Set.range ((insert m (e'.map valEmb)).orderEmbOfFin hcard_ins) := by
              rw [Finset.range_orderEmbOfFin]
              exact Finset.mem_insert_self m _
            obtain ⟨j₀, hj₀⟩ := hm_range
            exact hj₀.symm.le.trans (((insert m (e'.map valEmb)).orderEmbOfFin hcard_ins).monotone
              (Nat.le_pred_of_lt j₀.2))
          have hu_top : (toClutter H_top).IsUnderclosedWith := by
            intro e' f' he' hcard hne hmin hle
            have he_mem : insert m (e'.map valEmb) ∈ H.edges := (Finset.mem_filter.mp he').2
            have he'card : e'.card = k - 1 := H_top.edge_card e' he'
            have hf'card : f'.card = k - 1 := hcard.trans he'card
            have hcard_e : (insert m (e'.map valEmb)).card = k := by
              have hm_not : m ∉ e'.map valEmb := by
                simp only [valEmb, Finset.mem_map, Function.Embedding.coeFn_mk]
                rintro ⟨x, _, hxm⟩; exact x.2 hxm
              rw [Finset.card_insert_of_notMem hm_not, Finset.card_map, he'card]; omega
            have hcard_f : (insert m (f'.map valEmb)).card = k := by
              have hm_not : m ∉ f'.map valEmb := by
                simp only [valEmb, Finset.mem_map, Function.Embedding.coeFn_mk]
                rintro ⟨x, _, hxm⟩; exact x.2 hxm
              rw [Finset.card_insert_of_notMem hm_not, Finset.card_map, hf'card]; omega
            have hf_mem : insert m (f'.map valEmb) ∈ H.edges := by
              refine hu he_mem (hcard_f.trans hcard_e.symm) (Finset.insert_nonempty m _) ?_ ?_
              · have h0lt : 0 < k - 1 := by omega
                have h0f := h_ins_order_lt f' hf'card ⟨0, h0lt⟩
                have h0e := h_ins_order_lt e' he'card ⟨0, h0lt⟩
                have hmin_val : (f'.orderEmbOfFin hf'card ⟨0, h0lt⟩).1 =
                    (e'.orderEmbOfFin he'card ⟨0, h0lt⟩).1 := congrArg Subtype.val hmin
                exact h0f.trans (hmin_val.trans h0e.symm)
              · intro j
                by_cases hj : j.1 < k - 1
                · have hj_eq : j = ⟨(⟨j.1, hj⟩ : Fin (k - 1)).1, by omega⟩ := Fin.ext rfl
                  conv_lhs => rw [hj_eq]
                  conv_rhs => rw [hj_eq]
                  exact (le_of_eq (h_ins_order_lt f' hf'card ⟨j.1, hj⟩)).trans
                    ((Subtype.coe_le_coe.mpr (hle ⟨j.1, by omega⟩)).trans
                      (le_of_eq (h_ins_order_lt e' he'card ⟨j.1, hj⟩).symm))
                · have hjk : j.1 = k - 1 := by omega
                  have hj_eq : j = ⟨k - 1, by omega⟩ := Fin.ext hjk
                  conv_lhs => rw [hj_eq]
                  conv_rhs => rw [hj_eq]
                  exact le_of_eq ((h_ins_order_last f' hf'card).trans
                    (h_ins_order_last e' he'card).symm)
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ f', hf_mem⟩
          -- Key replacement property for `k ≥ 2`: if `e.card = k`, `e ∉ H.edges`, and `m ∉ e`,
          -- replacing `e.max'` with `m` yields a `k`-set `e₁ ∉ H.edges` with `m ∈ e₁`.
          have h_replace_max : ∀ (e : Finset W), e.card = k → e ∉ H.edges → m ∉ e →
              ∃ e' : Finset W', e'.card = k - 1 ∧ e' ∉ H_top.edges ∧
                e'.map valEmb ⊆ e := by
            intro e hecard hedge hme
            have hene : e.Nonempty := Finset.card_pos.mp (by omega)
            let w := e.max' hene
            have hw_mem : w ∈ e := Finset.max'_mem e hene
            let e' : Finset W' := Finset.univ.filter fun x : W' ↦ x.1 ∈ e.erase w
            have he'_map : e'.map valEmb = e.erase w := by
              ext y
              simp only [e', valEmb, Finset.mem_map, Finset.mem_filter, Finset.mem_univ,
                true_and, Function.Embedding.coeFn_mk, Finset.mem_erase]
              exact ⟨fun ⟨x, ⟨hyw, hye⟩, hxy⟩ ↦ hxy ▸ ⟨hyw, hye⟩,
                fun ⟨hyw, hye⟩ ↦ ⟨⟨y, fun h ↦ hme (h ▸ hye)⟩, ⟨hyw, hye⟩, rfl⟩⟩
            have he'_card : e'.card = k - 1 := by
              rw [← Finset.card_map valEmb, he'_map, Finset.card_erase_of_mem hw_mem, hecard]
            have he'_not_top : e' ∉ H_top.edges := by
              intro htop
              have hins_mem : insert m (e'.map valEmb) ∈ H.edges :=
                (Finset.mem_filter.mp htop).2
              rw [he'_map] at hins_mem
              have hcard_ins : (insert m (e.erase w)).card = k := by
                have hm_not : m ∉ e.erase w := fun h ↦ hme (Finset.mem_of_mem_erase h)
                rw [Finset.card_insert_of_notMem hm_not, Finset.card_erase_of_mem hw_mem, hecard]
                omega
              have hins_eq : insert m (e.erase w) = insert m (e'.map valEmb) := by
                rw [he'_map]
              apply hedge
              refine hu hins_mem (hecard.trans hcard_ins.symm) (Finset.insert_nonempty m _) ?_ ?_
              · -- `0`-th element of `e` equals `0`-th element of `insert m (e.erase w)`
                -- since `k ≥ 2`
                have h0lt : 0 < k - 1 := by omega
                have h0_ins := h_ins_order_lt e' he'_card ⟨0, h0lt⟩
                have h0_e : e.orderEmbOfFin hecard ⟨0, by omega⟩ =
                    (e'.orderEmbOfFin he'_card ⟨0, h0lt⟩).1 := by
                  have he0 := @orderEmbOfFin_zero_eq_min' W instLin e k hecard (by omega)
                  have he'0 := @orderEmbOfFin_zero_eq_min' W' inferInstance e' (k - 1)
                    he'_card h0lt
                  rw [he0]
                  apply le_antisymm
                  · refine Finset.min'_le e _ ?_
                    have hx_in : (e'.orderEmbOfFin he'_card ⟨0, h0lt⟩).1 ∈ e'.map valEmb :=
                      Finset.mem_map.mpr ⟨_, Finset.orderEmbOfFin_mem e' he'_card _, rfl⟩
                    rw [he'_map] at hx_in
                    exact Finset.mem_of_mem_erase hx_in
                  · refine Finset.le_min' e _ _ fun y hy ↦ ?_
                    by_cases hyw : y = w
                    · subst hyw
                      have hx_in : (e'.orderEmbOfFin he'_card ⟨0, h0lt⟩).1 ∈ e'.map valEmb :=
                        Finset.mem_map.mpr ⟨_, Finset.orderEmbOfFin_mem e' he'_card _, rfl⟩
                      rw [he'_map] at hx_in
                      exact Finset.le_max' e _ (Finset.mem_of_mem_erase hx_in)
                    · have hy_map : y ∈ e'.map valEmb := by
                        rw [he'_map]; exact Finset.mem_erase.mpr ⟨hyw, hy⟩
                      obtain ⟨u, hue', rfl⟩ := Finset.mem_map.mp hy_map
                      change e'.orderEmbOfFin he'_card ⟨0, h0lt⟩ ≤ u
                      rw [he'0]
                      exact Finset.min'_le e' u hue'
                have h0_ins' :=
                  h_order_congr hins_eq hcard_ins (hins_eq ▸ hcard_ins) ⟨0, by omega⟩
                exact h0_e.trans (h0_ins.symm.trans h0_ins'.symm)
              · intro j
                have h_ins_j :=
                  h_order_congr hins_eq (hcard_ins.trans hecard.symm)
                    (hins_eq ▸ (hcard_ins.trans hecard.symm)) ⟨j.1, by omega⟩
                refine le_trans ?_ (le_of_eq h_ins_j.symm)
                by_cases hj : j.1 < k - 1
                · refine le_trans ?_ (le_of_eq (h_ins_order_lt e' he'_card ⟨j.1, hj⟩).symm)
                  -- Since `e = insert w (e.erase w)` and `w = e.max'`, `e[j] = (e.erase w)[j]`!
                  have he_eq : e.orderEmbOfFin hecard ⟨j.1, by omega⟩ =
                      (e'.orderEmbOfFin he'_card ⟨j.1, hj⟩).1 := by
                    apply le_antisymm
                    · rw [@orderEmbOfFin_le_iff W instLin e k hecard ⟨j.1, by omega⟩
                        (e'.orderEmbOfFin he'_card ⟨j.1, hj⟩).1]
                      have hj_cnt := (@orderEmbOfFin_le_iff W' inferInstance e' (k - 1)
                        he'_card ⟨j.1, hj⟩ (e'.orderEmbOfFin he'_card ⟨j.1, hj⟩)).mp le_rfl
                      refine hj_cnt.trans (Finset.card_le_card_of_injOn (fun x ↦ x.1) ?_ ?_)
                      · intro x hx
                        simp only [Finset.coe_filter, Set.mem_ofPred_eq] at hx ⊢
                        have hx_in : x.1 ∈ e'.map valEmb :=
                          Finset.mem_map.mpr ⟨x, hx.1, rfl⟩
                        rw [he'_map] at hx_in
                        exact ⟨Finset.mem_of_mem_erase hx_in, hx.2⟩
                      · intro x _ y _ hxy; exact Subtype.ext hxy
                    · have h_mem_e := Finset.orderEmbOfFin_mem e hecard ⟨j.1, by omega⟩
                      by_cases h_is_w : e.orderEmbOfFin hecard ⟨j.1, by omega⟩ = w
                      · rw [h_is_w]
                        have hx_in : (e'.orderEmbOfFin he'_card ⟨j.1, hj⟩).1 ∈ e'.map valEmb :=
                          Finset.mem_map.mpr ⟨_, Finset.orderEmbOfFin_mem e' he'_card _, rfl⟩
                        rw [he'_map] at hx_in
                        exact Finset.le_max' e _ (Finset.mem_of_mem_erase hx_in)
                      · have h_in_map : e.orderEmbOfFin hecard ⟨j.1, by omega⟩ ∈ e'.map valEmb := by
                          rw [he'_map]; exact Finset.mem_erase.mpr ⟨h_is_w, h_mem_e⟩
                        obtain ⟨u, hue', hu_eq⟩ := Finset.mem_map.mp h_in_map
                        have hu_eq' : u.1 = e.orderEmbOfFin hecard ⟨j.1, by omega⟩ := hu_eq
                        rw [← hu_eq']
                        change e'.orderEmbOfFin he'_card ⟨j.1, hj⟩ ≤ u
                        rw [@orderEmbOfFin_le_iff W' inferInstance e' (k - 1) he'_card
                          ⟨j.1, hj⟩ u]
                        have hj_cnt := (@orderEmbOfFin_le_iff W instLin e k hecard ⟨j.1, by omega⟩
                          u.1).mp (by rw [hu_eq'])
                        refine hj_cnt.trans (Finset.card_le_card_of_injOn
                          (fun y : W ↦ if hym : y = m then u else ⟨y, hym⟩) ?_ ?_)
                        · intro y hy
                          simp only [Finset.coe_filter, Set.mem_ofPred_eq] at hy ⊢
                          have hym : y ≠ m := fun h ↦ hme (h ▸ hy.1)
                          simp only [hym, ↓reduceDIte]
                          have hyw : y ≠ w := by
                            intro hyw_eq
                            have uw : w ≤ u.1 := hyw_eq ▸ hy.2
                            have wu : u.1 ≤ w := Finset.le_max' e u.1 (Finset.mem_of_mem_erase
                              (he'_map ▸ Finset.mem_map.mpr ⟨u, hue', rfl⟩))
                            have huw : u.1 = w := le_antisymm wu uw
                            have hu_in := he'_map ▸ Finset.mem_map.mpr ⟨u, hue', rfl⟩
                            exact (Finset.mem_erase.mp hu_in).1 huw
                          have hy_map : y ∈ e'.map valEmb := by
                            rw [he'_map]; exact Finset.mem_erase.mpr ⟨hyw, hy.1⟩
                          obtain ⟨v, hve', hv_eq⟩ := Finset.mem_map.mp hy_map
                          have hv_eq' : v = ⟨y, hym⟩ := Subtype.ext hv_eq
                          subst hv_eq'
                          exact ⟨hve', hy.2⟩
                        · intro y₁ hy₁ y₂ hy₂ h
                          simp only [Finset.coe_filter, Set.mem_ofPred_eq] at hy₁ hy₂
                          have hy₁m : y₁ ≠ m := fun h ↦ hme (h ▸ hy₁.1)
                          have hy₂m : y₂ ≠ m := fun h ↦ hme (h ▸ hy₂.1)
                          simp only [hy₁m, hy₂m, ↓reduceDIte] at h
                          exact congrArg Subtype.val h
                  exact le_of_eq he_eq
                · have hjk : j.1 = k - 1 := by omega
                  have h_last_eq : ((insert m (e'.map valEmb)).orderEmbOfFin
                      (hins_eq ▸ (hcard_ins.trans hecard.symm))) ⟨j.1, by omega⟩ = m := by
                    have hj_eq : (⟨j.1, by omega⟩ : Fin e.card) = ⟨k - 1, by omega⟩ := Fin.ext hjk
                    rw [hj_eq]
                    exact h_ins_order_last e' he'_card
                  exact (Finset.le_max' Finset.univ _ (Finset.mem_univ _)).trans
                    (le_of_eq h_last_eq.symm)
            refine ⟨e', he'_card, he'_not_top, ?_⟩
            rw [he'_map]
            exact Finset.erase_subset w e
          have hdel_eq : (dual H).deletion {m} = (dual H_top).map Subtype.val := by
            refine SetLike.ext fun σ ↦ ?_
            simp only [PreAbstractSimplicialComplex.mem_deletion, Finset.singleton_subset_iff,
              mem_dual_iff, PreAbstractSimplicialComplex.mem_map_iff, H_top, Finset.mem_filter,
              Finset.mem_univ, true_and]
            constructor
            · rintro ⟨⟨hσne, e, hcard, hedge, hsub⟩, hmσ⟩
              let σ' : Finset W' := Finset.univ.filter fun x : W' ↦ x.1 ∈ σ
              have hσ'_img : σ'.image Subtype.val = σ := by
                ext y
                simp only [σ', Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
                exact ⟨fun ⟨x, hxσ, hxy⟩ ↦ hxy ▸ hxσ,
                  fun hyσ ↦ ⟨⟨y, fun h ↦ hmσ (h ▸ hyσ)⟩, hyσ, rfl⟩⟩
              have hσ'ne : σ'.Nonempty := by
                obtain ⟨y, hyσ⟩ := hσne
                exact ⟨⟨y, fun h ↦ hmσ (h ▸ hyσ)⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hyσ⟩⟩
              by_cases hme : m ∈ e
              · let e' : Finset W' := Finset.univ.filter fun x : W' ↦ x.1 ∈ e
                have he'_ins : insert m (e'.map valEmb) = e := by
                  ext y
                  simp only [e', valEmb, Finset.mem_insert, Finset.mem_map, Finset.mem_filter,
                    Finset.mem_univ, true_and, Function.Embedding.coeFn_mk]
                  constructor
                  · rintro (rfl | ⟨x, hxe, rfl⟩)
                    · exact hme
                    · exact hxe
                  · intro hye
                    by_cases hym : y = m
                    · exact Or.inl hym
                    · exact Or.inr ⟨⟨y, hym⟩, hye, rfl⟩
                have he'_card : e'.card = k - 1 := by
                  have hm_not : m ∉ e'.map valEmb := by
                    simp only [valEmb, Finset.mem_map, Function.Embedding.coeFn_mk]
                    rintro ⟨x, _, hxm⟩; exact x.2 hxm
                  have hc : (insert m (e'.map valEmb)).card = k := he'_ins ▸ hcard
                  rw [Finset.card_insert_of_notMem hm_not, Finset.card_map] at hc
                  omega
                refine ⟨σ', ⟨hσ'ne, e', he'_card, ?_, ?_⟩, hσ'_img⟩
                · rw [he'_ins]; exact hedge
                · intro x hx
                  have hxσ : x.1 ∈ σ := (Finset.mem_filter.mp hx).2
                  have hxs := hsub hxσ
                  simp only [Finset.mem_sdiff, Finset.mem_univ, true_and] at hxs ⊢
                  simp [e', hxs]
              · obtain ⟨e', he'_card, he'_not, he'_sub⟩ := h_replace_max e hcard hedge hme
                simp only [H_top, Finset.mem_filter, Finset.mem_univ, true_and] at he'_not
                refine ⟨σ', ⟨hσ'ne, e', he'_card, he'_not, ?_⟩, hσ'_img⟩
                intro x hx
                have hxσ : x.1 ∈ σ := (Finset.mem_filter.mp hx).2
                have hxs := hsub hxσ
                simp only [Finset.mem_sdiff, Finset.mem_univ, true_and] at hxs ⊢
                intro hxe'
                exact hxs (he'_sub (Finset.mem_map.mpr ⟨x, hxe', rfl⟩))
            · rintro ⟨σ', ⟨hσ'ne, e', he'_card, he'_not, hsub'⟩, rfl⟩
              refine ⟨⟨hσ'ne.image (f := Subtype.val),
                insert m (e'.map valEmb), ?_, he'_not, ?_⟩, ?_⟩
              · have hm_not : m ∉ e'.map valEmb := by
                  simp only [valEmb, Finset.mem_map, Function.Embedding.coeFn_mk]
                  rintro ⟨x, _, hxm⟩; exact x.2 hxm
                rw [Finset.card_insert_of_notMem hm_not, Finset.card_map, he'_card]; omega
              · intro y hy
                obtain ⟨x, hxσ', rfl⟩ := Finset.mem_image.mp hy
                simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_insert,
                  x.2, false_or, Finset.mem_map, valEmb, Function.Embedding.coeFn_mk]
                rintro ⟨z, hz, hzx⟩
                have := hsub' hxσ'
                simp only [Finset.mem_sdiff, Finset.mem_univ, true_and] at this
                exact this (Subtype.ext hzx ▸ hz)
              · intro hm
                obtain ⟨x, _, hxm⟩ := Finset.mem_image.mp hm
                exact x.2 hxm
          have hdel_vd : IsVertexDecomposable ((dual H).deletion {m}) := by
            rw [hdel_eq]
            exact (ih (n - 1) (by omega) H_top hW'card (by omega) hu_top).of_map
              Subtype.val_injective
          by_cases hmv : ({m} : Finset W) ∈ dual H
          · have hshed : IsSheddingVertex (dual H) m := by
              rw [isSheddingVertex_iff]
              intro F hF
              rw [isFacet_iff] at hF ⊢
              refine ⟨PreAbstractSimplicialComplex.deletion_le hF.1, fun G hG hFG ↦ ?_⟩
              by_cases hmG : m ∈ G
              · exfalso
                have hFne := ((dual H).isRelLowerSet_faces
                  (PreAbstractSimplicialComplex.deletion_le hF.1)).1
                have herase_del : G.erase m ∈ (dual H).deletion {m} :=
                  PreAbstractSimplicialComplex.mem_deletion.mpr
                    ⟨((dual H).isRelLowerSet_faces hG).2 (Finset.erase_subset m G)
                      (hFne.mono (Finset.subset_erase.mpr
                        ⟨hFG, Finset.singleton_subset_iff.not.mp
                          (PreAbstractSimplicialComplex.mem_deletion.mp hF.1).2⟩)),
                     by simp⟩
                have hFeq : G.erase m = F :=
                  hF.2 herase_del (Finset.subset_erase.mpr
                    ⟨hFG, Finset.singleton_subset_iff.not.mp
                      (PreAbstractSimplicialComplex.mem_deletion.mp hF.1).2⟩)
                have hGeq : G = insert m F := by
                  rw [← hFeq, Finset.insert_erase hmG]
                rw [hGeq] at hG
                obtain ⟨_, e_G, hcard_G, hedge_G, hsub_G⟩ := mem_dual_iff.mp hG
                have hme_G : m ∉ e_G := by
                  intro hm_in
                  have := hsub_G (Finset.mem_insert_self m F)
                  simp [hm_in] at this
                obtain ⟨e', he'_card, he'_not, he'_sub⟩ := h_replace_max e_G hcard_G hedge_G hme_G
                simp only [H_top, Finset.mem_filter, Finset.mem_univ, true_and] at he'_not
                -- `Finset.univ \ insert m (e'.map valEmb)` is in `(dual H).deletion {m}` and
                -- strictly contains `F`!
                let F' := Finset.univ \ insert m (e'.map valEmb)
                have hF'_card : F'.card = n - k := by
                  have hm_not : m ∉ e'.map valEmb := by
                    simp only [valEmb, Finset.mem_map, Function.Embedding.coeFn_mk]
                    rintro ⟨x, _, hxm⟩; exact x.2 hxm
                  have hcard_ins : (insert m (e'.map valEmb)).card = k := by
                    rw [Finset.card_insert_of_notMem hm_not, Finset.card_map, he'_card]; omega
                  rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, hn,
                    hcard_ins]
                have hF'_del : F' ∈ (dual H).deletion {m} := by
                  refine PreAbstractSimplicialComplex.mem_deletion.mpr
                    ⟨mem_dual_iff.mpr ⟨Finset.card_pos.mp (by omega), insert m (e'.map valEmb),
                      ?_, he'_not, Finset.Subset.rfl⟩, by simp [F']⟩
                  have hm_not : m ∉ e'.map valEmb := by
                    simp only [valEmb, Finset.mem_map, Function.Embedding.coeFn_mk]
                    rintro ⟨x, _, hxm⟩; exact x.2 hxm
                  rw [Finset.card_insert_of_notMem hm_not, Finset.card_map, he'_card]; omega
                have hFF' : F ⊆ F' := by
                  intro y hyF
                  have hys := hsub_G (Finset.mem_insert_of_mem hyF)
                  simp only [F', Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_insert]
                    at hys ⊢
                  rintro (rfl | hmap)
                  · exact (PreAbstractSimplicialComplex.mem_deletion.mp hF.1).2
                      (Finset.singleton_subset_iff.mpr hyF)
                  · exact hys (he'_sub hmap)
                have hFeq' : F' = F := hF.2 hF'_del hFF'
                have hGcard_le : (insert m F).card ≤ n - k := by
                  have hsub_u : insert m F ⊆ Finset.univ \ e_G := hsub_G
                  have hc := Finset.card_le_card hsub_u
                  rw [Finset.card_sdiff_of_subset (Finset.subset_univ e_G), Finset.card_univ, hn,
                    hcard_G] at hc
                  exact hc
                rw [Finset.card_insert_of_notMem (by simpa using
                  (PreAbstractSimplicialComplex.mem_deletion.mp hF.1).2), ← hFeq', hF'_card]
                  at hGcard_le
                omega
              · exact hF.2 (PreAbstractSimplicialComplex.mem_deletion.mpr
                  ⟨hG, Finset.singleton_subset_iff.not.mpr hmG⟩) hFG
            exact IsVertexDecomposable.shedding m hmv hshed hdel_vd hlink_vd
          · have hno_m : dual H = (dual H).deletion {m} :=
              (PreAbstractSimplicialComplex.deletion_singleton_eq_of_forall_notMem
                fun σ hσ ↦ PreAbstractSimplicialComplex.notMem_of_singleton_notMem hmv hσ).symm
            rw [hno_m]
            exact hdel_vd

/-- **Vertex decomposability of the dual complex**: if `H` is an
underclosed `k`-uniform hypergraph on a finite vertex type `V` with `k < Fintype.card V`, then
`dual H` is vertex decomposable. -/
theorem dual_isVertexDecomposable_of_isUnderclosed [Fintype V] [DecidableEq V]
    {k : ℕ} (H : TauCeti.UniformHypergraph k V) (hk : k < Fintype.card V)
    (hu : (toClutter H).IsUnderclosed) :
    IsVertexDecomposable (dual H) := by
  obtain ⟨inst, hinst⟩ := hu
  exact @dual_isVertexDecomposable_of_isUnderclosedWith V inst _ _ k H hk hinst

/-- **Shellability of the dual complex** (`\label{cor:dualisVD}` and Section 5, line 699): if `H`
is an underclosed `k`-uniform hypergraph on a finite vertex type `V` with `k < Fintype.card V`,
then `dual H` is shellable of dimension `Fintype.card V - k - 1`. -/
theorem dual_isShellable_of_isUnderclosed [Fintype V] [DecidableEq V]
    {k : ℕ} (H : TauCeti.UniformHypergraph k V) (hk : k < Fintype.card V)
    (hu : (toClutter H).IsUnderclosed) :
    (dual H).IsShellable (Fintype.card V - k - 1) :=
  (dual_isVertexDecomposable_of_isUnderclosed H hk hu).isShellable (dual_isPure H hk)

end DualDecomposability

end Papers.arxiv_2606_28610
