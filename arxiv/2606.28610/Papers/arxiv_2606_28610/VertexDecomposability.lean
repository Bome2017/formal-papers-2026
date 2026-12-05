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

public import PaperLib.AlgebraicTopology.SimplicialComplex.Shellability
public import TauCeti.AlgebraicTopology.SimplicialComplex.LinkStar

/-!
# Vertex Decomposability, Provan–Billera Shellability, and Cone Extensions

Formalization of Section 2.1 of Dochtermann–Goeckner–Pavelka
(`arXiv:2606.28610`):
- Facets `IsFacet`, shedding vertices `IsSheddingVertex`, and inductive vertex decomposability
  `IsVertexDecomposable`.
- The Provan–Billera theorem (`\cite[Corollary 2.9]{PB80}`): every pure vertex-decomposable
  simplicial precomplex on a finite vertex type is shellable (`IsVertexDecomposable.isShellable`).
- Preservation of vertex decomposability under injective relabeling (`IsVertexDecomposable.of_map`),
  0-dimensional complexes (`isVertexDecomposable_of_card_le_one`), and apex coning
  (`coneApex`, `isVertexDecomposable_coneApex`).

## Main declarations

- `Papers.arxiv_2606_28610.IsFacet`, `Papers.arxiv_2606_28610.IsSheddingVertex`,
  `Papers.arxiv_2606_28610.IsVertexDecomposable`.
- `Papers.arxiv_2606_28610.IsVertexDecomposable.isShellable`,
  `Papers.arxiv_2606_28610.IsVertexDecomposable.of_map`,
  `Papers.arxiv_2606_28610.isVertexDecomposable_of_card_le_one`,
  `Papers.arxiv_2606_28610.coneApex`,
  `Papers.arxiv_2606_28610.isVertexDecomposable_coneApex`.

## Source correspondence

- `Interval_ArXiv.tex` (`arXiv:2606.28610`):
  - Section 2.1 (`\label{sec:shell}`, lines 244–250): `IsFacet`, `IsSheddingVertex`,
    `IsVertexDecomposable`, `IsVertexDecomposable.isShellable`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2606_28610
section VertexDecomposability

variable {V : Type*}

/-- A finset `σ` is a **facet** (inclusion-maximal face) of a simplicial precomplex `K`. -/
def IsFacet (K : PreAbstractSimplicialComplex V) (σ : Finset V) : Prop :=
  σ ∈ K ∧ ∀ ⦃τ : Finset V⦄, τ ∈ K → σ ⊆ τ → τ = σ

@[simp]
theorem isFacet_iff {K : PreAbstractSimplicialComplex V} {σ : Finset V} :
    IsFacet K σ ↔ σ ∈ K ∧ ∀ ⦃τ : Finset V⦄, τ ∈ K → σ ⊆ τ → τ = σ := Iff.rfl

/-- A vertex `v` is a **shedding vertex** of `K` (Section 2.1, line 249) if every facet of the
deletion `K.deletion {v}` is also a facet of `K`. -/
def IsSheddingVertex (K : PreAbstractSimplicialComplex V) (v : V) : Prop :=
  ∀ ⦃F : Finset V⦄, IsFacet (K.deletion {v}) F → IsFacet K F

@[simp]
theorem isSheddingVertex_iff {K : PreAbstractSimplicialComplex V} {v : V} :
    IsSheddingVertex K v ↔ ∀ ⦃F : Finset V⦄, IsFacet (K.deletion {v}) F → IsFacet K F := Iff.rfl

/-- **Vertex decomposability** (Provan–Billera, Section 2.1, line 250): a simplicial precomplex `K`
is vertex decomposable if it is empty (`⊥`), a simplex `simplex V₀`, or admits a vertex `v` with
`{v} ∈ K` that is a shedding vertex such that both `K.deletion {v}` and `K.link {v}` are vertex
decomposable. -/
inductive IsVertexDecomposable [DecidableEq V] : PreAbstractSimplicialComplex V → Prop
  | bot : IsVertexDecomposable ⊥
  | simplex {V₀ : Finset V} (hV₀ : V₀.Nonempty) :
      IsVertexDecomposable (PreAbstractSimplicialComplex.simplex V₀)
  | shedding {K : PreAbstractSimplicialComplex V} (v : V) (hv : ({v} : Finset V) ∈ K)
      (hshed : IsSheddingVertex K v)
      (hdel : IsVertexDecomposable (K.deletion {v}))
      (hlink : IsVertexDecomposable (K.link {v})) :
      IsVertexDecomposable K

private theorem exists_facet_supset_of_finite
    {K : PreAbstractSimplicialComplex V} (hfin : K.faces.Finite) {σ : Finset V} (hσ : σ ∈ K) :
    ∃ F : Finset V, IsFacet K F ∧ σ ⊆ F := by
  obtain ⟨F, hF⟩ :=
    (Set.Finite.subset (s := K.faces) (t := {τ : Finset V | τ ∈ K ∧ σ ⊆ τ}) hfin
      fun _ h ↦ h.1).exists_maximal ⟨σ, ⟨hσ, Finset.Subset.rfl⟩⟩
  exact ⟨F, ⟨hF.1.1, fun τ hτ hFτ ↦ le_antisymm (hF.2 ⟨hτ, hF.1.2.trans hFτ⟩ hFτ) hFτ⟩, hF.1.2⟩

/-- **Provan–Billera theorem** (`\cite[Corollary 2.9]{PB80}`, Section 2.1, line 250): every pure
vertex-decomposable simplicial precomplex on a finite vertex type is shellable. -/
theorem IsVertexDecomposable.isShellable [Finite V] [DecidableEq V]
    {K : PreAbstractSimplicialComplex V} (hvd : IsVertexDecomposable K)
    {d : ℕ} (hpure : K.IsPure d) : K.IsShellable d := by
  induction hvd generalizing d with
  | bot =>
    rw [PreAbstractSimplicialComplex.isShellable_iff]
    refine ⟨0, Fin.elim0, ?_, (PreAbstractSimplicialComplex.ofFacets_zero Fin.elim0).symm⟩
    rw [PreAbstractSimplicialComplex.isShellingOrder_iff_finset]
    exact ⟨fun j ↦ Fin.elim0 j, fun i ↦ Fin.elim0 i⟩
  | @simplex V₀ hV₀ =>
    have hcard : V₀.card = d + 1 := by
      obtain ⟨F, hFV, hVF, hFd⟩ :=
        hpure.exists_coface (PreAbstractSimplicialComplex.mem_simplex.mpr ⟨hV₀, Finset.Subset.rfl⟩)
      have hFV_sub := (PreAbstractSimplicialComplex.mem_simplex.mp hFV).2
      have hle1 := Finset.card_le_card hVF
      have hle2 := Finset.card_le_card hFV_sub
      omega
    exact PreAbstractSimplicialComplex.isShellable_simplex hcard
  | @shedding K v hv hshed hdel hlink ih_del ih_link =>
    have hfinK : K.faces.Finite := (Set.toFinite (Set.univ : Set (Finset V))).subset
      fun _ _ ↦ Set.mem_univ _
    have hpure_del : (K.deletion {v}).IsPure d := by
      rw [PreAbstractSimplicialComplex.isPure_iff]
      intro σ hσ
      obtain ⟨F, hFdel, hσF⟩ := exists_facet_supset_of_finite
        (hfinK.subset fun _ h ↦ (PreAbstractSimplicialComplex.mem_deletion.mp h).1) hσ
      have hFK := hshed hFdel
      obtain ⟨G, hGK, hFG, hGcard⟩ := hpure.exists_coface hFK.1
      have hFeq : G = F := hFK.2 hGK hFG
      exact ⟨F, hFdel.1, hσF, hFeq ▸ hGcard⟩
    have hdel_shell := ih_del hpure_del
    rw [PreAbstractSimplicialComplex.isShellable_iff] at hdel_shell
    obtain ⟨m₁, F₁, hF₁_shell, hdel_eq⟩ := hdel_shell
    rw [PreAbstractSimplicialComplex.isShellingOrder_iff_finset] at hF₁_shell
    rcases Nat.eq_zero_or_pos d with rfl | hdpos
    · have hlink_bot : K.link {v} = ⊥ :=
        (hpure.link_eq_bot_iff hv).mpr (by simp)
      let F' : Fin (m₁ + 1) → Finset V := Fin.append F₁ (fun _ : Fin 1 ↦ {v})
      rw [PreAbstractSimplicialComplex.isShellable_iff]
      refine ⟨m₁ + 1, F', ?_, ?_⟩
      · rw [PreAbstractSimplicialComplex.isShellingOrder_iff_finset]
        refine ⟨fun idx ↦ ?_, fun a b hab ↦ ?_⟩
        · refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) idx
          · simpa [F'] using hF₁_shell.1 i
          · simp [F']
        · revert hab
          refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) a
          · refine Fin.addCases (fun i' hab ↦ ?_) (fun j' hab ↦ ?_) b
            · have hii' : i < i' := hab
              obtain ⟨k, x, hki', hxF, hsub, heq⟩ := hF₁_shell.2 i i' hii'
              exact ⟨Fin.castAdd 1 k, x, hki', by simpa [F'] using hxF,
                by simpa [F'] using hsub, by simpa [F'] using heq⟩
            · have hv_not : v ∉ F₁ i := by
                have hmem : F₁ i ∈ K.deletion {v} := by
                  rw [hdel_eq, PreAbstractSimplicialComplex.mem_ofFacets_iff]
                  exact ⟨Finset.card_pos.mp (by have := hF₁_shell.1 i; omega), i,
                    Finset.Subset.rfl⟩
                simpa using (PreAbstractSimplicialComplex.mem_deletion.mp hmem).2
              refine ⟨Fin.castAdd 1 i, v, hab, by simp [F'], ?_, ?_⟩
              · intro z hz
                simp only [F', Fin.append_left, Fin.append_right, Finset.mem_inter,
                  Finset.mem_singleton] at hz ⊢
                exact absurd hz.2 (fun hzv ↦ hv_not (hzv ▸ hz.1))
              · ext z
                simp only [F', Fin.append_left, Fin.append_right, Finset.mem_inter,
                  Finset.mem_singleton, Finset.mem_erase, ne_eq]
                exact ⟨fun ⟨hzF, hzv⟩ ↦ absurd hzv (fun h ↦ hv_not (h ▸ hzF)),
                  fun ⟨hnv, hzv⟩ ↦ absurd hzv hnv⟩
          · refine Fin.addCases (fun i' hab ↦ ?_) (fun j' hab ↦ ?_) b
            · have := i'.2
              have hlt : m₁ + j.1 < i'.1 := hab
              omega
            · have := j'.2
              have hlt : m₁ + j.1 < m₁ + j'.1 := hab
              omega
      · refine SetLike.ext fun σ ↦ ?_
        rw [← PreAbstractSimplicialComplex.closedStar_sup_deletion (K := K) (σ := {v}),
          PreAbstractSimplicialComplex.mem_sup, hdel_eq,
          PreAbstractSimplicialComplex.mem_ofFacets_iff,
          PreAbstractSimplicialComplex.mem_ofFacets_iff]
        constructor
        · rintro (hstar | ⟨hσne, i, hsub⟩)
          · obtain ⟨hσne, hσvK⟩ := PreAbstractSimplicialComplex.mem_closedStar_nonempty.mp hstar
            by_cases hvσ : v ∈ σ
            · have hσ_eq : σ = {v} := by
                obtain ⟨G, _, hsub, hGcard⟩ :=
                  (PreAbstractSimplicialComplex.isPure_iff.mp hpure) (σ ∪ {v}) hσvK
                have hG1 : G = {v} := (Finset.eq_of_subset_of_card_le
                  (Finset.singleton_subset_iff.mpr (hsub (Finset.mem_union_left _ hvσ)))
                  (by simp [hGcard])).symm
                exact (Finset.eq_of_subset_of_card_le (Finset.singleton_subset_iff.mpr hvσ)
                  (le_trans (Finset.card_le_card (Finset.subset_union_left.trans hsub))
                    (by simp [hG1]))).symm
              exact ⟨hσne, Fin.natAdd m₁ 0, by simp [F', hσ_eq]⟩
            · have hdel_mem : σ ∈ K.deletion {v} :=
                PreAbstractSimplicialComplex.mem_deletion.mpr
                  ⟨(K.isRelLowerSet_faces hσvK).2 Finset.subset_union_left hσne,
                   by simpa using hvσ⟩
              rw [hdel_eq, PreAbstractSimplicialComplex.mem_ofFacets_iff] at hdel_mem
              obtain ⟨_, i, hsub⟩ := hdel_mem
              exact ⟨hσne, Fin.castAdd 1 i, by simpa [F'] using hsub⟩
          · exact ⟨hσne, Fin.castAdd 1 i, by simpa [F'] using hsub⟩
        · rintro ⟨hσne, idx, hsub⟩
          revert hsub
          refine Fin.addCases (m := m₁) (n := 1)
            (motive := fun idx ↦ σ ⊆ F' idx →
              σ ∈ K.closedStar {v} ∨ σ.Nonempty ∧ ∃ j, σ ⊆ F₁ j)
            (fun i hsub ↦ Or.inr ⟨hσne, i, by simpa [F'] using hsub⟩)
            (fun j hsub ↦ Or.inl ?_) idx
          simp only [F', Fin.append_right] at hsub
          refine PreAbstractSimplicialComplex.mem_closedStar_nonempty.mpr ⟨hσne, ?_⟩
          have hunion : σ ∪ {v} = {v} :=
            Finset.union_eq_right.mpr hsub
          rw [hunion]
          exact hv
    · have hpure_link : (K.link {v}).IsPure (d - 1) := by
        simpa using hpure.link (σ := {v})
      have hlink_shell := ih_link hpure_link
      rw [PreAbstractSimplicialComplex.isShellable_iff] at hlink_shell
      obtain ⟨m₂, F₂, hF₂_shell, hlink_eq⟩ := hlink_shell
      rw [PreAbstractSimplicialComplex.isShellingOrder_iff_finset] at hF₂_shell
      have hlink_ne : K.link {v} ≠ ⊥ := by
        intro hbot
        have h1 := (hpure.link_eq_bot_iff hv).mp hbot
        simp at h1
        omega
      have hm₂_pos : 0 < m₂ := by
        by_contra hm₂0
        have hm₂z : m₂ = 0 := by omega
        subst hm₂z
        rw [PreAbstractSimplicialComplex.ofFacets_zero] at hlink_eq
        exact hlink_ne hlink_eq
      have hv_not_F₂ : ∀ j : Fin m₂, v ∉ F₂ j := by
        intro j
        have hj : F₂ j ∈ K.link {v} := by
          rw [hlink_eq, PreAbstractSimplicialComplex.mem_ofFacets_iff]
          exact ⟨Finset.card_pos.mp (by have := hF₂_shell.1 j; omega), j, Finset.Subset.rfl⟩
        exact Finset.disjoint_singleton_right.mp
          (PreAbstractSimplicialComplex.mem_link_nonempty.mp hj).2.1
      have hv_not_F₁ : ∀ i : Fin m₁, v ∉ F₁ i := by
        intro i
        have hi : F₁ i ∈ K.deletion {v} := by
          rw [hdel_eq, PreAbstractSimplicialComplex.mem_ofFacets_iff]
          exact ⟨Finset.card_pos.mp (by have := hF₁_shell.1 i; omega), i, Finset.Subset.rfl⟩
        simpa using (PreAbstractSimplicialComplex.mem_deletion.mp hi).2
      let F' : Fin (m₁ + m₂) → Finset V :=
        Fin.append F₁ (fun j : Fin m₂ ↦ insert v (F₂ j))
      rw [PreAbstractSimplicialComplex.isShellable_iff]
      refine ⟨m₁ + m₂, F', ?_, ?_⟩
      · rw [PreAbstractSimplicialComplex.isShellingOrder_iff_finset]
        refine ⟨fun idx ↦ ?_, fun a b hab ↦ ?_⟩
        · refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) idx
          · simpa [F'] using hF₁_shell.1 i
          · simp only [F', Fin.append_right, Finset.card_insert_of_notMem (hv_not_F₂ j)]
            have := hF₂_shell.1 j
            omega
        · revert hab
          refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) a
          · refine Fin.addCases (fun i' hab ↦ ?_) (fun j' hab ↦ ?_) b
            · have hii' : i < i' := hab
              obtain ⟨k, x, hki', hxF, hsub, heq⟩ := hF₁_shell.2 i i' hii'
              exact ⟨Fin.castAdd m₂ k, x, hki',
                by simpa [F'] using hxF, by simpa [F'] using hsub, by simpa [F'] using heq⟩
            · have hj_del : F₂ j' ∈ K.deletion {v} := by
                apply PreAbstractSimplicialComplex.link_le_deletion_of_nonempty
                  (Finset.singleton_nonempty v)
                rw [hlink_eq]
                change F₂ j' ∈ PreAbstractSimplicialComplex.ofFacets F₂
                rw [PreAbstractSimplicialComplex.mem_ofFacets_iff]
                exact ⟨Finset.card_pos.mp (by have := hF₂_shell.1 j'; omega), j',
                  Finset.Subset.rfl⟩
              rw [hdel_eq] at hj_del
              change F₂ j' ∈ PreAbstractSimplicialComplex.ofFacets F₁ at hj_del
              rw [PreAbstractSimplicialComplex.mem_ofFacets_iff] at hj_del
              obtain ⟨_, r, hr_sub⟩ := hj_del
              refine ⟨Fin.castAdd m₂ r, v, by simp [Fin.lt_def]; omega, by simp [F'], ?_, ?_⟩
              · intro z hz
                simp only [F', Fin.append_left, Fin.append_right, Finset.mem_inter,
                  Finset.mem_insert] at hz ⊢
                rcases hz.2 with rfl | hzF₂
                · exact absurd hz.1 (hv_not_F₁ i)
                · exact ⟨hr_sub hzF₂, Or.inr hzF₂⟩
              · ext z
                simp only [F', Fin.append_left, Fin.append_right, Finset.mem_inter,
                  Finset.mem_insert, Finset.mem_erase, ne_eq]
                constructor
                · rintro ⟨hzr, rfl | hzF₂⟩
                  · exact absurd hzr (hv_not_F₁ r)
                  · exact ⟨fun hzv ↦ hv_not_F₂ j' (hzv ▸ hzF₂), Or.inr hzF₂⟩
                · rintro ⟨hnv, rfl | hzF₂⟩
                  · exact absurd rfl hnv
                  · exact ⟨hr_sub hzF₂, Or.inr hzF₂⟩
          · refine Fin.addCases (fun i' hab ↦ ?_) (fun j' hab ↦ ?_) b
            · have := i'.2
              have hlt : m₁ + j.1 < i'.1 := hab
              omega
            · have hjj' : j < j' := Nat.lt_of_add_lt_add_left hab
              obtain ⟨k, x, hkj', hxF, hsub, heq⟩ := hF₂_shell.2 j j' hjj'
              have hxv : x ≠ v := fun h ↦ hv_not_F₂ j' (h ▸ hxF)
              refine ⟨Fin.natAdd m₁ k, x, Nat.add_lt_add_left hkj' m₁,
                by simp [F', hxF], ?_, ?_⟩
              · intro z hz
                simp only [F', Fin.append_right, Finset.mem_inter, Finset.mem_insert] at hz ⊢
                rcases hz.1 with rfl | hzj
                · exact ⟨Or.inl rfl, Or.inl rfl⟩
                · rcases hz.2 with rfl | hzj'
                  · exact ⟨Or.inl rfl, Or.inl rfl⟩
                  · have hzk := hsub (Finset.mem_inter.mpr ⟨hzj, hzj'⟩)
                    simp only [Finset.mem_inter] at hzk
                    exact ⟨Or.inr hzk.1, Or.inr hzk.2⟩
              · ext z
                simp only [F', Fin.append_right, Finset.mem_inter, Finset.mem_insert,
                  Finset.mem_erase, ne_eq]
                constructor
                · rintro ⟨hzv | hzk, hzv' | hzj'⟩
                  · exact ⟨hzv ▸ hxv.symm, Or.inl hzv⟩
                  · exact ⟨hzv ▸ hxv.symm, Or.inl hzv⟩
                  · exact ⟨hzv' ▸ hxv.symm, Or.inl hzv'⟩
                  · have hmem : z ∈ F₂ k ∩ F₂ j' := Finset.mem_inter.mpr ⟨hzk, hzj'⟩
                    rw [heq, Finset.mem_erase] at hmem
                    exact ⟨hmem.1, Or.inr hmem.2⟩
                · rintro ⟨hnx, rfl | hzj'⟩
                  · exact ⟨Or.inl rfl, Or.inl rfl⟩
                  · have hmem : z ∈ (F₂ j').erase x := Finset.mem_erase.mpr ⟨hnx, hzj'⟩
                    rw [← heq, Finset.mem_inter] at hmem
                    exact ⟨Or.inr hmem.1, Or.inr hmem.2⟩
      · refine SetLike.ext fun σ ↦ ?_
        rw [← PreAbstractSimplicialComplex.closedStar_sup_deletion (K := K) (σ := {v}),
          PreAbstractSimplicialComplex.mem_sup, hdel_eq,
          PreAbstractSimplicialComplex.mem_ofFacets_iff,
          PreAbstractSimplicialComplex.mem_ofFacets_iff]
        constructor
        · rintro (hstar | ⟨hσne, i, hsub⟩)
          · obtain ⟨hσne, hσvK⟩ := PreAbstractSimplicialComplex.mem_closedStar_nonempty.mp hstar
            by_cases hvσ : v ∈ σ
            · by_cases hσ_eq : σ = {v}
              · refine ⟨hσne, Fin.natAdd m₁ ⟨0, hm₂_pos⟩, ?_⟩
                simp only [F', Fin.append_right, hσ_eq]
                simp
              · have herase_ne : (σ.erase v).Nonempty := by
                  rw [Finset.nonempty_iff_ne_empty]
                  intro he
                  apply hσ_eq
                  ext z
                  simp only [Finset.mem_singleton]
                  constructor
                  · intro hz
                    by_contra hzv
                    have : z ∈ σ.erase v := Finset.mem_erase.mpr ⟨hzv, hz⟩
                    rw [he] at this
                    exact Finset.notMem_empty z this
                  · rintro rfl; exact hvσ
                have herase_link : σ.erase v ∈ K.link {v} := by
                  refine PreAbstractSimplicialComplex.mem_link_nonempty.mpr
                    ⟨herase_ne, Finset.disjoint_singleton_right.mpr (Finset.notMem_erase v σ), ?_⟩
                  have hunion : σ.erase v ∪ {v} = σ := by
                    ext z; simp only [Finset.mem_union, Finset.mem_erase, Finset.mem_singleton]
                    by_cases hzv : z = v <;> simp [hzv, hvσ]
                  rw [hunion]
                  exact (K.isRelLowerSet_faces hσvK).2 Finset.subset_union_left hσne
                rw [hlink_eq, PreAbstractSimplicialComplex.mem_ofFacets_iff] at herase_link
                obtain ⟨_, j, hj_sub⟩ := herase_link
                refine ⟨hσne, Fin.natAdd m₁ j, ?_⟩
                intro z hz
                simp only [F', Fin.append_right, Finset.mem_insert]
                by_cases hzv : z = v
                · exact Or.inl hzv
                · exact Or.inr (hj_sub (Finset.mem_erase.mpr ⟨hzv, hz⟩))
            · have hdel_mem : σ ∈ K.deletion {v} :=
                PreAbstractSimplicialComplex.mem_deletion.mpr
                  ⟨(K.isRelLowerSet_faces hσvK).2 Finset.subset_union_left hσne,
                   by simpa using hvσ⟩
              rw [hdel_eq, PreAbstractSimplicialComplex.mem_ofFacets_iff] at hdel_mem
              obtain ⟨_, i, hsub⟩ := hdel_mem
              exact ⟨hσne, Fin.castAdd m₂ i, by simpa [F'] using hsub⟩
          · exact ⟨hσne, Fin.castAdd m₂ i, by simpa [F'] using hsub⟩
        · rintro ⟨hσne, idx, hsub⟩
          revert hsub
          refine Fin.addCases (m := m₁) (n := m₂)
            (motive := fun idx ↦ σ ⊆ F' idx →
              σ ∈ K.closedStar {v} ∨ σ.Nonempty ∧ ∃ j, σ ⊆ F₁ j)
            (fun i hsub ↦ Or.inr ⟨hσne, i, by simpa [F'] using hsub⟩)
            (fun j hsub ↦ Or.inl ?_) idx
          simp only [F', Fin.append_right] at hsub
          have hj_link : F₂ j ∈ K.link {v} := by
            rw [hlink_eq, PreAbstractSimplicialComplex.mem_ofFacets_iff]
            exact ⟨Finset.card_pos.mp (by have := hF₂_shell.1 j; omega), j, Finset.Subset.rfl⟩
          have hjvK : F₂ j ∪ {v} ∈ K :=
            (PreAbstractSimplicialComplex.mem_link_nonempty.mp hj_link).2.2
          refine PreAbstractSimplicialComplex.mem_closedStar_nonempty.mpr ⟨hσne, ?_⟩
          refine (K.isRelLowerSet_faces hjvK).2 ?_ (hσne.mono Finset.subset_union_left)
          intro z hz
          simp only [Finset.mem_union, Finset.mem_singleton] at hz ⊢
          rcases hz with hzσ | rfl
          · rcases Finset.mem_insert.mp (hsub hzσ) with rfl | hzF₂
            · exact Or.inr rfl
            · exact Or.inl hzF₂
          · exact Or.inr rfl

private theorem isFacet_map_iff {ι κ : Type*} [DecidableEq κ]
    {K : PreAbstractSimplicialComplex ι} {f : ι → κ} (hf : Function.Injective f)
    {σ : Finset ι} :
    IsFacet (K.map f) (σ.image f) ↔ IsFacet K σ := by
  classical
  constructor
  · rintro ⟨hσf, hmax⟩
    refine ⟨(PreAbstractSimplicialComplex.mem_map_iff.mp hσf).elim
      fun τ ⟨hτ, hτf⟩ ↦ Finset.image_injective hf hτf ▸ hτ, fun τ hτ hστ ↦ ?_⟩
    have heq := hmax (PreAbstractSimplicialComplex.mem_map_iff.mpr ⟨τ, hτ, rfl⟩)
      (Finset.image_subset_image hστ)
    exact Finset.image_injective hf heq
  · rintro ⟨hσ, hmax⟩
    refine ⟨PreAbstractSimplicialComplex.mem_map_iff.mpr ⟨σ, hσ, rfl⟩, fun ω hω hσω ↦ ?_⟩
    obtain ⟨τ, hτ, rfl⟩ := PreAbstractSimplicialComplex.mem_map_iff.mp hω
    have hστ : σ ⊆ τ := (Finset.image_subset_image_iff hf).mp hσω
    rw [hmax hτ hστ]

/-- Injective relabeling preserves vertex decomposability. -/
theorem IsVertexDecomposable.of_map {ι κ : Type*} [DecidableEq ι] [DecidableEq κ]
    {K : PreAbstractSimplicialComplex ι} (hvd : IsVertexDecomposable K)
    {f : ι → κ} (hf : Function.Injective f) :
    IsVertexDecomposable (K.map f) := by
  induction hvd with
  | bot =>
    have hbot : (⊥ : PreAbstractSimplicialComplex ι).map f = ⊥ :=
      SetLike.ext fun ω ↦ by
        rw [PreAbstractSimplicialComplex.mem_map_iff]
        exact ⟨fun ⟨_, h, _⟩ ↦ h, False.elim⟩
    rw [hbot]
    exact IsVertexDecomposable.bot
  | @simplex V₀ hV₀ =>
    have hsim : (PreAbstractSimplicialComplex.simplex V₀).map f =
        PreAbstractSimplicialComplex.simplex (V₀.image f) := by
      refine SetLike.ext fun ω ↦ ?_
      rw [PreAbstractSimplicialComplex.mem_map_iff, PreAbstractSimplicialComplex.mem_simplex]
      constructor
      · rintro ⟨σ, hσ, rfl⟩
        obtain ⟨hσne, hσV₀⟩ := PreAbstractSimplicialComplex.mem_simplex.mp hσ
        exact ⟨hσne.image f, Finset.image_subset_image hσV₀⟩
      · rintro ⟨hωne, hωV₀⟩
        refine ⟨V₀.filter (fun x ↦ f x ∈ ω), PreAbstractSimplicialComplex.mem_simplex.mpr ⟨?_,
          Finset.filter_subset _ _⟩, ?_⟩
        · obtain ⟨y, hy⟩ := hωne
          obtain ⟨x, hxV₀, rfl⟩ := Finset.mem_image.mp (hωV₀ hy)
          exact ⟨x, Finset.mem_filter.mpr ⟨hxV₀, hy⟩⟩
        · ext y
          simp only [Finset.mem_image, Finset.mem_filter]
          exact ⟨fun ⟨x, ⟨_, hfx⟩, hxy⟩ ↦ hxy ▸ hfx, fun hy ↦
            let ⟨x, hxV₀, hxy⟩ := Finset.mem_image.mp (hωV₀ hy); ⟨x, ⟨hxV₀, hxy ▸ hy⟩, hxy⟩⟩
    rw [hsim]
    exact IsVertexDecomposable.simplex (hV₀.image (f := f))
  | @shedding K v hv hshed hdel hlink ih_del ih_link =>
    have hfv : ({f v} : Finset κ) ∈ K.map f :=
      PreAbstractSimplicialComplex.mem_map_iff.mpr
        ⟨{v}, hv, Finset.image_singleton (f := f) (a := v)⟩
    have hdel_map : (K.map f).deletion {f v} = (K.deletion {v}).map f := by
      refine SetLike.ext fun ω ↦ ?_
      simp only [PreAbstractSimplicialComplex.mem_deletion,
        PreAbstractSimplicialComplex.mem_map_iff, Finset.singleton_subset_iff]
      constructor
      · rintro ⟨⟨σ, hσ, rfl⟩, hnot⟩
        exact ⟨σ, ⟨hσ, fun hvσ ↦ hnot (Finset.mem_image_of_mem f hvσ)⟩, rfl⟩
      · rintro ⟨σ, ⟨hσ, hvσ⟩, rfl⟩
        exact ⟨⟨σ, hσ, rfl⟩, fun hfvσ ↦
          let ⟨x, hx, hxf⟩ := Finset.mem_image.mp hfvσ; hvσ (hf hxf ▸ hx)⟩
    have hlink_map : (K.map f).link {f v} = (K.link {v}).map f := by
      refine SetLike.ext fun ω ↦ ?_
      simp only [PreAbstractSimplicialComplex.mem_link_nonempty,
        PreAbstractSimplicialComplex.mem_map_iff, Finset.disjoint_singleton_right]
      constructor
      · rintro ⟨hωne, hnot, τ, hτ, hunion⟩
        have hsub : ω ⊆ τ.image f := hunion ▸ Finset.subset_union_left
        let σ := τ.filter (fun x ↦ f x ∈ ω)
        have hσ_img : σ.image f = ω := by
          ext y
          simp only [σ, Finset.mem_image, Finset.mem_filter]
          exact ⟨fun ⟨x, ⟨_, hfx⟩, hxy⟩ ↦ hxy ▸ hfx, fun hy ↦
            let ⟨x, hxτ, hxy⟩ := Finset.mem_image.mp (hsub hy); ⟨x, ⟨hxτ, hxy ▸ hy⟩, hxy⟩⟩
        refine ⟨σ, ⟨?_, ?_, ?_⟩, hσ_img⟩
        · obtain ⟨y, hy⟩ := hωne
          obtain ⟨x, hxτ, hxy⟩ := Finset.mem_image.mp (hsub hy)
          exact ⟨x, Finset.mem_filter.mpr ⟨hxτ, hxy ▸ hy⟩⟩
        · intro hvσ
          exact hnot (hσ_img ▸ Finset.mem_image_of_mem f hvσ)
        · have hσv_img : (σ ∪ {v}).image f = τ.image f := by
            rw [Finset.image_union, Finset.image_singleton, hσ_img, hunion]
          have hσv_eq : σ ∪ {v} = τ := Finset.image_injective hf hσv_img
          rwa [hσv_eq]
      · rintro ⟨σ, ⟨hσne, hvσ, hσvK⟩, rfl⟩
        refine ⟨hσne.image f, fun hfv ↦
          let ⟨x, hx, hxf⟩ := Finset.mem_image.mp hfv; hvσ (hf hxf ▸ hx),
          σ ∪ {v}, hσvK, ?_⟩
        rw [Finset.image_union, Finset.image_singleton]
    refine IsVertexDecomposable.shedding (f v) hfv ?_ (hdel_map ▸ ih_del) (hlink_map ▸ ih_link)
    intro F' hF'
    rw [hdel_map] at hF'
    obtain ⟨F, hFdel, rfl⟩ := PreAbstractSimplicialComplex.mem_map_iff.mp hF'.1
    rw [isFacet_map_iff hf] at hF' ⊢
    exact hshed hF'

theorem isVertexDecomposable_of_card_le_one [Finite V] [DecidableEq V]
    {K : PreAbstractSimplicialComplex V} (hcard : ∀ σ ∈ K, σ.card ≤ 1) :
    IsVertexDecomposable K := by
  classical
  let instF : Fintype V := Fintype.ofFinite V
  suffices h : ∀ (m : ℕ) (L : PreAbstractSimplicialComplex V),
      (∀ σ ∈ L, σ.card ≤ 1) →
      (Finset.univ.filter fun v : V ↦ ({v} : Finset V) ∈ L).card = m →
      IsVertexDecomposable L from h _ K hcard rfl
  intro m
  induction m with
  | zero =>
    intro L hL hm
    have hbot : L = ⊥ := by
      refine eq_bot_iff.mpr fun σ hσ ↦ ?_
      have hne := (L.isRelLowerSet_faces hσ).1
      obtain ⟨v, rfl⟩ := Finset.card_eq_one.mp (le_antisymm (hL σ hσ) (Finset.card_pos.mpr hne))
      have hv : v ∈ Finset.univ.filter fun w : V ↦ ({w} : Finset V) ∈ L :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ v, hσ⟩
      rw [Finset.card_eq_zero.mp hm] at hv
      exact Finset.notMem_empty v hv
    rw [hbot]
    exact IsVertexDecomposable.bot
  | succ m ih =>
    intro L hL hm
    have hSne : (Finset.univ.filter fun v : V ↦ ({v} : Finset V) ∈ L).Nonempty :=
      Finset.card_pos.mp (by omega)
    obtain ⟨v, hvS⟩ := hSne
    have hvL : ({v} : Finset V) ∈ L := (Finset.mem_filter.mp hvS).2
    have hlink_bot : L.link {v} = ⊥ := by
      refine eq_bot_iff.mpr fun ρ hρ ↦ ?_
      obtain ⟨hρne, hdis, hρv⟩ := PreAbstractSimplicialComplex.mem_link_nonempty.mp hρ
      have hle := hL (ρ ∪ {v}) hρv
      rw [Finset.card_union_of_disjoint hdis, Finset.card_singleton] at hle
      have := Finset.card_pos.mpr hρne
      omega
    have hshed : IsSheddingVertex L v := by
      intro F hF
      refine ⟨(PreAbstractSimplicialComplex.mem_deletion.mp hF.1).1, fun τ hτ hFτ ↦ ?_⟩
      have hFne := (L.isRelLowerSet_faces (PreAbstractSimplicialComplex.mem_deletion.mp hF.1).1).1
      have hτle := hL τ hτ
      have hFpos := Finset.card_pos.mpr hFne
      exact (Finset.eq_of_subset_of_card_le hFτ (by omega)).symm
    have hdel_card :
        (Finset.univ.filter fun w : V ↦ ({w} : Finset V) ∈ L.deletion {v}).card = m := by
      have heq : (Finset.univ.filter fun w : V ↦ ({w} : Finset V) ∈ L.deletion {v}) =
          (Finset.univ.filter fun w : V ↦ ({w} : Finset V) ∈ L).erase v := by
        ext w
        simp only [Finset.mem_filter, Finset.mem_univ, true_and,
          PreAbstractSimplicialComplex.mem_deletion, Finset.singleton_subset_iff,
          Finset.mem_singleton, Finset.mem_erase]
        tauto
      rw [heq, Finset.card_erase_of_mem hvS, hm]
      simp
    exact IsVertexDecomposable.shedding v hvL hshed
      (ih (L.deletion {v}) (fun σ hσ ↦ hL σ (PreAbstractSimplicialComplex.deletion_le hσ))
        hdel_card)
      (hlink_bot ▸ IsVertexDecomposable.bot)

/-- The **apex cone** `m * L` over a simplicial precomplex `L` on `{x : V // x ≠ m}`, consisting
of `{m}`, all faces of `L`, and `{m} ∪ τ` for all faces `τ ∈ L`. -/
def coneApex [DecidableEq V] (m : V) (L : PreAbstractSimplicialComplex {x : V // x ≠ m}) :
    PreAbstractSimplicialComplex V where
  faces := {σ : Finset V | σ.Nonempty ∧ (σ = {m} ∨ ∃ τ ∈ L,
    σ = τ.map ⟨Subtype.val, Subtype.val_injective⟩ ∨
    σ = insert m (τ.map ⟨Subtype.val, Subtype.val_injective⟩))}
  isRelLowerSet_faces := by
    let valEmb : {x : V // x ≠ m} ↪ V := ⟨Subtype.val, Subtype.val_injective⟩
    rintro a ⟨hane, ha⟩
    refine ⟨hane, fun b hba hbne ↦ ⟨hbne, ?_⟩⟩
    rcases ha with rfl | ⟨τ, hτL, rfl | rfl⟩
    · left
      exact Finset.eq_of_subset_of_card_le hba
        (by have := Finset.card_pos.mpr hbne; simp; omega)
    · right
      let τ' := τ.filter (fun x ↦ x.1 ∈ b)
      have hτ'_img : τ'.map valEmb = b := by
        ext y
        simp only [τ', valEmb, Finset.mem_map, Finset.mem_filter, Function.Embedding.coeFn_mk]
        exact ⟨fun ⟨x, ⟨_, hxb⟩, hxy⟩ ↦ hxy ▸ hxb, fun hyb ↦
          let ⟨x, hxτ, hxy⟩ := Finset.mem_map.mp (hba hyb)
          ⟨x, ⟨hxτ, (show x.1 = y from hxy) ▸ hyb⟩, hxy⟩⟩
      have hτ'ne : τ'.Nonempty := by
        obtain ⟨y, hyb⟩ := hbne
        obtain ⟨x, hxτ, hxy⟩ := Finset.mem_map.mp (hba hyb)
        exact ⟨x, Finset.mem_filter.mpr ⟨hxτ, (show x.1 = y from hxy) ▸ hyb⟩⟩
      exact ⟨τ', (L.isRelLowerSet_faces hτL).2 (Finset.filter_subset _ _) hτ'ne,
        Or.inl hτ'_img.symm⟩
    · by_cases hbm : b = {m}
      · exact Or.inl hbm
      · right
        let τ' := τ.filter (fun x ↦ x.1 ∈ b)
        have hτ'ne : τ'.Nonempty := by
          by_contra h0
          rw [Finset.not_nonempty_iff_eq_empty] at h0
          apply hbm
          ext y
          simp only [Finset.mem_singleton]
          refine ⟨fun hyb ↦ ?_, fun hy ↦ ?_⟩
          · rcases Finset.mem_insert.mp (hba hyb) with rfl | hymap
            · rfl
            · obtain ⟨x, hxτ, hxy⟩ := Finset.mem_map.mp hymap
              have hx : x ∈ τ' := Finset.mem_filter.mpr ⟨hxτ, (show x.1 = y from hxy) ▸ hyb⟩
              rw [h0] at hx; exact absurd hx (Finset.notMem_empty x)
          · obtain ⟨z, hzb⟩ := hbne
            rcases Finset.mem_insert.mp (hba hzb) with rfl | hzmap
            · exact hy ▸ hzb
            · obtain ⟨x, hxτ, hxz⟩ := Finset.mem_map.mp hzmap
              have hx : x ∈ τ' := Finset.mem_filter.mpr ⟨hxτ, (show x.1 = z from hxz) ▸ hzb⟩
              rw [h0] at hx; exact absurd hx (Finset.notMem_empty x)
        have hτ'_img : τ'.map valEmb = b.erase m := by
          ext y
          simp only [τ', valEmb, Finset.mem_map, Finset.mem_filter, Function.Embedding.coeFn_mk,
            Finset.mem_erase]
          constructor
          · rintro ⟨x, ⟨_, hxb⟩, rfl⟩
            exact ⟨x.2, hxb⟩
          · rintro ⟨hym, hyb⟩
            rcases Finset.mem_insert.mp (hba hyb) with rfl | hymap
            · exact absurd rfl hym
            · obtain ⟨x, hxτ, hxy⟩ := Finset.mem_map.mp hymap
              exact ⟨x, ⟨hxτ, (show x.1 = y from hxy) ▸ hyb⟩, hxy⟩
        refine ⟨τ', (L.isRelLowerSet_faces hτL).2 (Finset.filter_subset _ _) hτ'ne, ?_⟩
        by_cases hm_in_b : m ∈ b
        · right
          rw [hτ'_img, Finset.insert_erase hm_in_b]
        · left
          rw [hτ'_img, Finset.erase_eq_of_notMem hm_in_b]

@[simp]
theorem mem_coneApex [DecidableEq V] {m : V}
    {L : PreAbstractSimplicialComplex {x : V // x ≠ m}} {σ : Finset V} :
    σ ∈ coneApex m L ↔ σ.Nonempty ∧ (σ = {m} ∨ ∃ τ ∈ L,
      σ = τ.map ⟨Subtype.val, Subtype.val_injective⟩ ∨
      σ = insert m (τ.map ⟨Subtype.val, Subtype.val_injective⟩)) := Iff.rfl

theorem isVertexDecomposable_coneApex [DecidableEq V] (m : V)
    {L : PreAbstractSimplicialComplex {x : V // x ≠ m}}
    (hvd : IsVertexDecomposable L) (hL : L ≠ ⊥) :
    IsVertexDecomposable (coneApex m L) := by
  let valEmb : {x : V // x ≠ m} ↪ V := ⟨Subtype.val, Subtype.val_injective⟩
  induction hvd with
  | bot => exact absurd rfl hL
  | @simplex W₀ hW₀ =>
    have heq : coneApex m (PreAbstractSimplicialComplex.simplex W₀) =
        PreAbstractSimplicialComplex.simplex (insert m (W₀.map valEmb)) := by
      refine SetLike.ext fun σ ↦ ?_
      rw [mem_coneApex, PreAbstractSimplicialComplex.mem_simplex]
      constructor
      · rintro ⟨hσne, rfl | ⟨τ, hτ, rfl | rfl⟩⟩
        · exact ⟨hσne, Finset.singleton_subset_iff.mpr (Finset.mem_insert_self m _)⟩
        · obtain ⟨_, hτW₀⟩ := PreAbstractSimplicialComplex.mem_simplex.mp hτ
          exact ⟨hσne, (Finset.map_subset_map.mpr hτW₀).trans (Finset.subset_insert _ _)⟩
        · obtain ⟨_, hτW₀⟩ := PreAbstractSimplicialComplex.mem_simplex.mp hτ
          exact ⟨hσne, Finset.insert_subset_insert m (Finset.map_subset_map.mpr hτW₀)⟩
      · rintro ⟨hσne, hsub⟩
        refine ⟨hσne, ?_⟩
        by_cases hσm : σ = {m}
        · exact Or.inl hσm
        · right
          let τ := W₀.filter (fun x ↦ x.1 ∈ σ)
          have hτne : τ.Nonempty := by
            by_contra h0
            rw [Finset.not_nonempty_iff_eq_empty] at h0
            apply hσm
            ext y
            simp only [Finset.mem_singleton]
            refine ⟨fun hyσ ↦ ?_, fun hy ↦ ?_⟩
            · rcases Finset.mem_insert.mp (hsub hyσ) with rfl | hymap
              · rfl
              · obtain ⟨x, hxW₀, hxy⟩ := Finset.mem_map.mp hymap
                have hx : x ∈ τ := Finset.mem_filter.mpr ⟨hxW₀, (show x.1 = y from hxy) ▸ hyσ⟩
                rw [h0] at hx; exact absurd hx (Finset.notMem_empty x)
            · obtain ⟨z, hzσ⟩ := hσne
              rcases Finset.mem_insert.mp (hsub hzσ) with rfl | hzmap
              · exact hy ▸ hzσ
              · obtain ⟨x, hxW₀, hxz⟩ := Finset.mem_map.mp hzmap
                have hx : x ∈ τ := Finset.mem_filter.mpr ⟨hxW₀, (show x.1 = z from hxz) ▸ hzσ⟩
                rw [h0] at hx; exact absurd hx (Finset.notMem_empty x)
          have hτ_img : τ.map valEmb = σ.erase m := by
            ext y
            simp only [τ, valEmb, Finset.mem_map, Finset.mem_filter, Function.Embedding.coeFn_mk,
              Finset.mem_erase]
            constructor
            · rintro ⟨x, ⟨_, hxσ⟩, rfl⟩; exact ⟨x.2, hxσ⟩
            · rintro ⟨hym, hyσ⟩
              rcases Finset.mem_insert.mp (hsub hyσ) with rfl | hymap
              · exact absurd rfl hym
              · obtain ⟨x, hxW₀, hxy⟩ := Finset.mem_map.mp hymap
                exact ⟨x, ⟨hxW₀, (show x.1 = y from hxy) ▸ hyσ⟩, hxy⟩
          refine ⟨τ,
            PreAbstractSimplicialComplex.mem_simplex.mpr ⟨hτne, Finset.filter_subset _ _⟩, ?_⟩
          by_cases hmσ : m ∈ σ
          · right; rw [hτ_img, Finset.insert_erase hmσ]
          · left; rw [hτ_img, Finset.erase_eq_of_notMem hmσ]
    rw [heq]
    exact IsVertexDecomposable.simplex (Finset.insert_nonempty m _)
  | @shedding L w hw hshed hdel hlink ih_del ih_link =>
    have hw_cone : ({w.1} : Finset V) ∈ coneApex m L :=
      mem_coneApex.mpr ⟨Finset.singleton_nonempty w.1, Or.inr ⟨{w}, hw, Or.inl (by simp)⟩⟩
    have hdel_eq : (coneApex m L).deletion {w.1} = coneApex m (L.deletion {w}) := by
      refine SetLike.ext fun σ ↦ ?_
      simp only [PreAbstractSimplicialComplex.mem_deletion, mem_coneApex,
        Finset.singleton_subset_iff]
      constructor
      · rintro ⟨⟨hσne, rfl | ⟨τ, hτL, rfl | rfl⟩⟩, hw_not⟩
        · exact ⟨hσne, Or.inl rfl⟩
        · refine ⟨hσne, Or.inr ⟨τ, ⟨hτL, fun hwτ ↦
            hw_not (Finset.mem_map.mpr ⟨w, hwτ, rfl⟩)⟩, Or.inl rfl⟩⟩
        · refine ⟨hσne, Or.inr ⟨τ, ⟨hτL, fun hwτ ↦
            hw_not (Finset.mem_insert_of_mem (Finset.mem_map.mpr ⟨w, hwτ, rfl⟩))⟩, Or.inr rfl⟩⟩
      · rintro ⟨hσne, rfl | ⟨τ, ⟨hτL, hwτ⟩, rfl | rfl⟩⟩
        · exact ⟨⟨hσne, Or.inl rfl⟩, by simp [w.2]⟩
        · refine ⟨⟨hσne, Or.inr ⟨τ, hτL, Or.inl rfl⟩⟩, fun hwm ↦ ?_⟩
          obtain ⟨x, hxτ, hxw⟩ := Finset.mem_map.mp hwm
          exact hwτ (Subtype.ext hxw ▸ hxτ)
        · refine ⟨⟨hσne, Or.inr ⟨τ, hτL, Or.inr rfl⟩⟩, fun hwm ↦ ?_⟩
          rcases Finset.mem_insert.mp hwm with h | hmap
          · exact w.2 h
          · obtain ⟨x, hxτ, hxw⟩ := Finset.mem_map.mp hmap
            exact hwτ (Subtype.ext hxw ▸ hxτ)
    have hlink_eq : (coneApex m L).link {w.1} = coneApex m (L.link {w}) := by
      refine SetLike.ext fun σ ↦ ?_
      simp only [PreAbstractSimplicialComplex.mem_link_nonempty, Finset.disjoint_singleton_right,
        mem_coneApex]
      constructor
      · rintro ⟨hσne, hw_not, _, heqm | ⟨τ, hτL, hunion | hunion⟩⟩
        · exfalso
          have : w.1 ∈ σ ∪ {w.1} := Finset.mem_union_right _ (Finset.mem_singleton_self w.1)
          rw [heqm] at this
          exact w.2 (Finset.mem_singleton.mp this)
        · have hwτ : w ∈ τ := by
            have : w.1 ∈ σ ∪ {w.1} := Finset.mem_union_right _ (Finset.mem_singleton_self w.1)
            rw [hunion] at this
            obtain ⟨x, hxτ, hxw⟩ := Finset.mem_map.mp this
            exact Subtype.ext hxw ▸ hxτ
          by_cases hτ_eq : τ = {w}
          · exfalso
            have hsub : σ ⊆ {w.1} := by
              intro z hz
              have : z ∈ σ ∪ {w.1} := Finset.mem_union_left _ hz
              rw [hunion, hτ_eq] at this
              simpa [valEmb] using this
            obtain ⟨z, hz⟩ := hσne
            exact hw_not (Finset.mem_singleton.mp (hsub hz) ▸ hz)
          · have herase_ne : (τ.erase w).Nonempty := by
              rw [Finset.nonempty_iff_ne_empty]
              intro he
              apply hτ_eq
              ext x
              simp only [Finset.mem_singleton]
              refine ⟨fun hxτ ↦ ?_, fun hx ↦ hx ▸ hwτ⟩
              by_contra hxw
              have : x ∈ τ.erase w := Finset.mem_erase.mpr ⟨hxw, hxτ⟩
              rw [he] at this; exact Finset.notMem_empty x this
            have herase_union : τ.erase w ∪ {w} ∈ L := by
              have hu : τ.erase w ∪ {w} = τ := by
                ext x; simp only [Finset.mem_union, Finset.mem_erase, Finset.mem_singleton]
                by_cases hxw : x = w <;> simp [hxw, hwτ]
              rwa [hu]
            have hσ_img : σ = (τ.erase w).map valEmb := by
              ext z
              simp only [valEmb, Finset.mem_map, Finset.mem_erase, Function.Embedding.coeFn_mk]
              constructor
              · intro hzσ
                have hzw : z ≠ w.1 := fun h ↦ hw_not (h ▸ hzσ)
                have : z ∈ σ ∪ {w.1} := Finset.mem_union_left _ hzσ
                rw [hunion] at this
                obtain ⟨x, hxτ, rfl⟩ := Finset.mem_map.mp this
                exact ⟨x, ⟨fun hxw ↦ hzw (congrArg Subtype.val hxw), hxτ⟩, rfl⟩
              · rintro ⟨x, ⟨hxw, hxτ⟩, rfl⟩
                have : x.1 ∈ σ ∪ {w.1} := hunion ▸ Finset.mem_map.mpr ⟨x, hxτ, rfl⟩
                rcases Finset.mem_union.mp this with hxσ | hxw1
                · exact hxσ
                · exact absurd (Subtype.ext (Finset.mem_singleton.mp hxw1)) hxw
            exact ⟨hσne, Or.inr ⟨τ.erase w,
              ⟨herase_ne, Finset.notMem_erase w τ, herase_union⟩, Or.inl hσ_img⟩⟩
        · have hwτ : w ∈ τ := by
            have : w.1 ∈ σ ∪ {w.1} := Finset.mem_union_right _ (Finset.mem_singleton_self w.1)
            rw [hunion] at this
            rcases Finset.mem_insert.mp this with hwm | hmap
            · exact absurd hwm w.2
            · obtain ⟨x, hxτ, hxw⟩ := Finset.mem_map.mp hmap
              exact Subtype.ext hxw ▸ hxτ
          by_cases hτ_eq : τ = {w}
          · have hσm : σ = {m} := by
              ext z
              simp only [Finset.mem_singleton]
              refine ⟨fun hzσ ↦ ?_, fun hzm ↦ ?_⟩
              · have : z ∈ σ ∪ {w.1} := Finset.mem_union_left _ hzσ
                rw [hunion, hτ_eq] at this
                simp only [Finset.map_singleton, Function.Embedding.coeFn_mk,
                  Finset.mem_insert, Finset.mem_singleton] at this
                rcases this with hzm | hzw
                · exact hzm
                · exact absurd (hzw ▸ hzσ) hw_not
              · obtain ⟨y, hyσ⟩ := hσne
                have : y ∈ σ ∪ {w.1} := Finset.mem_union_left _ hyσ
                rw [hunion, hτ_eq] at this
                simp only [Finset.map_singleton, Function.Embedding.coeFn_mk,
                  Finset.mem_insert, Finset.mem_singleton] at this
                rcases this with hym | hyw
                · exact hzm ▸ hym ▸ hyσ
                · exact absurd (hyw ▸ hyσ) hw_not
            exact ⟨hσne, Or.inl hσm⟩
          · have herase_ne : (τ.erase w).Nonempty := by
              rw [Finset.nonempty_iff_ne_empty]
              intro he
              apply hτ_eq
              ext x
              simp only [Finset.mem_singleton]
              refine ⟨fun hxτ ↦ ?_, fun hx ↦ hx ▸ hwτ⟩
              by_contra hxw
              have : x ∈ τ.erase w := Finset.mem_erase.mpr ⟨hxw, hxτ⟩
              rw [he] at this; exact Finset.notMem_empty x this
            have herase_union : τ.erase w ∪ {w} ∈ L := by
              have hu : τ.erase w ∪ {w} = τ := by
                ext x; simp only [Finset.mem_union, Finset.mem_erase, Finset.mem_singleton]
                by_cases hxw : x = w <;> simp [hxw, hwτ]
              rwa [hu]
            have hσ_img : σ = insert m ((τ.erase w).map valEmb) := by
              ext z
              simp only [valEmb, Finset.mem_insert, Finset.mem_map, Finset.mem_erase,
                Function.Embedding.coeFn_mk]
              constructor
              · intro hzσ
                have hzw : z ≠ w.1 := fun h ↦ hw_not (h ▸ hzσ)
                have : z ∈ σ ∪ {w.1} := Finset.mem_union_left _ hzσ
                rw [hunion] at this
                rcases Finset.mem_insert.mp this with hzm | hmap
                · exact Or.inl hzm
                · obtain ⟨x, hxτ, rfl⟩ := Finset.mem_map.mp hmap
                  exact Or.inr ⟨x, ⟨fun hxw ↦ hzw (congrArg Subtype.val hxw), hxτ⟩, rfl⟩
              · rintro (hym | ⟨x, ⟨hxw, hxτ⟩, rfl⟩)
                · have : m ∈ σ ∪ {w.1} := by
                    rw [hunion]
                    exact Finset.mem_insert_self m _
                  rcases Finset.mem_union.mp this with hmσ | hmw
                  · exact hym ▸ hmσ
                  · exact absurd (Finset.mem_singleton.mp hmw) w.2.symm
                · have : x.1 ∈ σ ∪ {w.1} := by
                    rw [hunion]
                    exact Finset.mem_insert_of_mem (Finset.mem_map.mpr ⟨x, hxτ, rfl⟩)
                  rcases Finset.mem_union.mp this with hxσ | hxw1
                  · exact hxσ
                  · exact absurd (Subtype.ext (Finset.mem_singleton.mp hxw1)) hxw
            exact ⟨hσne, Or.inr ⟨τ.erase w,
              ⟨herase_ne, Finset.notMem_erase w τ, herase_union⟩, Or.inr hσ_img⟩⟩
      · rintro ⟨hσne, rfl | ⟨τ, ⟨_, hwτ, hτwL⟩, rfl | rfl⟩⟩
        · refine ⟨hσne, by simp [w.2], ⟨Finset.Nonempty.inl (Finset.singleton_nonempty m),
            Or.inr ⟨{w}, hw, Or.inr ?_⟩⟩⟩
          simp [Finset.pair_comm]
        · have hw_not : w.1 ∉ τ.map valEmb := by
            intro hmem
            obtain ⟨x, hxτ, hxw⟩ := Finset.mem_map.mp hmem
            exact hwτ (Subtype.ext hxw ▸ hxτ)
          refine ⟨hσne, hw_not, ⟨Finset.Nonempty.inl hσne,
            Or.inr ⟨τ ∪ {w}, hτwL, Or.inl ?_⟩⟩⟩
          rw [Finset.map_eq_image, Finset.map_eq_image, Finset.image_union, Finset.image_singleton]
          rfl
        · have hw_not : w.1 ∉ insert m (τ.map valEmb) := by
            simp only [Finset.mem_insert, Finset.mem_map, valEmb, Function.Embedding.coeFn_mk]
            rintro (hwm | ⟨x, hxτ, hxw⟩)
            · exact w.2 hwm
            · exact hwτ (Subtype.ext hxw ▸ hxτ)
          refine ⟨hσne, hw_not, ⟨Finset.Nonempty.inl hσne,
            Or.inr ⟨τ ∪ {w}, hτwL, Or.inr ?_⟩⟩⟩
          ext z
          constructor
          · simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton,
              Finset.mem_map, Function.Embedding.coeFn_mk]
            rintro ((rfl | ⟨x, hxτ, rfl⟩) | rfl)
            · exact Or.inl rfl
            · exact Or.inr ⟨x, Or.inl hxτ, rfl⟩
            · exact Or.inr ⟨w, Or.inr rfl, rfl⟩
          · simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton,
              Finset.mem_map, Function.Embedding.coeFn_mk]
            rintro (rfl | ⟨x, hx, rfl⟩)
            · exact Or.inl (Or.inl rfl)
            · rcases hx with hxτ | rfl
              · exact Or.inl (Or.inr ⟨x, hxτ, rfl⟩)
              · exact Or.inr rfl
    by_cases hdel_bot : L.deletion {w} = ⊥
    · have honly_w : ∀ τ ∈ L, τ = {w} := by
        intro τ hτL
        have hτne := (L.isRelLowerSet_faces hτL).1
        ext x
        simp only [Finset.mem_singleton]
        refine ⟨fun hxτ ↦ ?_, fun hx ↦ hx ▸ ?_⟩
        · by_contra hxw
          have hmem_del : ({x} : Finset _) ∈ L.deletion {w} :=
            PreAbstractSimplicialComplex.mem_deletion.mpr
              ⟨(L.isRelLowerSet_faces hτL).2 (Finset.singleton_subset_iff.mpr hxτ)
                (Finset.singleton_nonempty x), by simp [Ne.symm hxw]⟩
          rw [hdel_bot] at hmem_del
          exact hmem_del.elim
        · by_contra hwτ
          have hmem_del : τ ∈ L.deletion {w} :=
            PreAbstractSimplicialComplex.mem_deletion.mpr ⟨hτL, by simpa using hwτ⟩
          rw [hdel_bot] at hmem_del
          exact hmem_del.elim
      have hsim : coneApex m L = PreAbstractSimplicialComplex.simplex {m, w.1} := by
        refine SetLike.ext fun σ ↦ ?_
        rw [mem_coneApex, PreAbstractSimplicialComplex.mem_simplex]
        constructor
        · rintro ⟨hσne, rfl | ⟨τ, hτL, rfl | rfl⟩⟩
          · exact ⟨hσne, Finset.singleton_subset_iff.mpr (Finset.mem_insert_self m _)⟩
          · obtain rfl := honly_w τ hτL
            exact ⟨hσne, by simp⟩
          · obtain rfl := honly_w τ hτL
            exact ⟨hσne, by simp⟩
        · rintro ⟨hσne, hsub⟩
          refine ⟨hσne, ?_⟩
          by_cases hwm : w.1 ∈ σ
          · by_cases hmm : m ∈ σ
            · right; refine ⟨{w}, hw, Or.inr ?_⟩
              ext z; simp only [Finset.mem_insert, Finset.mem_map, Finset.mem_singleton,
                Function.Embedding.coeFn_mk]
              constructor
              · intro hz
                rcases Finset.mem_insert.mp (hsub hz) with rfl | h
                · exact Or.inl rfl
                · exact Or.inr ⟨w, rfl, (Finset.mem_singleton.mp h).symm⟩
              · rintro (rfl | ⟨_, rfl, rfl⟩)
                · exact hmm
                · exact hwm
            · right; refine ⟨{w}, hw, Or.inl ?_⟩
              ext z; simp only [Finset.mem_map, Finset.mem_singleton,
                Function.Embedding.coeFn_mk]
              constructor
              · intro hz
                rcases Finset.mem_insert.mp (hsub hz) with rfl | h
                · exact absurd hz hmm
                · exact ⟨w, rfl, (Finset.mem_singleton.mp h).symm⟩
              · rintro ⟨_, rfl, rfl⟩
                exact hwm
          · left
            ext z; simp only [Finset.mem_singleton]
            refine ⟨fun hz ↦ ?_, fun hzm ↦ ?_⟩
            · rcases Finset.mem_insert.mp (hsub hz) with rfl | h
              · rfl
              · exact absurd ((Finset.mem_singleton.mp h) ▸ hz) hwm
            · obtain ⟨y, hy⟩ := hσne
              rcases Finset.mem_insert.mp (hsub hy) with hym | h
              · exact hzm ▸ hym ▸ hy
              · exact absurd ((Finset.mem_singleton.mp h) ▸ hy) hwm
      rw [hsim]
      exact IsVertexDecomposable.simplex (Finset.insert_nonempty m _)
    · have hshed_cone : IsSheddingVertex (coneApex m L) w.1 := by
        intro F hF
        rw [hdel_eq] at hF
        refine ⟨PreAbstractSimplicialComplex.deletion_le (hdel_eq ▸ hF.1), fun G hG hFG ↦ ?_⟩
        by_cases hwG : w.1 ∈ G
        · exfalso
          obtain ⟨_, rfl | ⟨τ, hτdel, rfl | rfl⟩⟩ := mem_coneApex.mp hF.1
          · obtain ⟨τ₀, hτ₀⟩ : ∃ τ₀, τ₀ ∈ L.deletion {w} := by
              by_contra h_all
              exact hdel_bot (eq_bot_iff.mpr fun τ hτ ↦ False.elim (h_all ⟨τ, hτ⟩))
            have hins_mem : insert m (τ₀.map valEmb) ∈ coneApex m (L.deletion {w}) :=
              mem_coneApex.mpr ⟨Finset.insert_nonempty m _, Or.inr ⟨τ₀, hτ₀, Or.inr rfl⟩⟩
            have heq_ins := hF.2 hins_mem
              (Finset.singleton_subset_iff.mpr (Finset.mem_insert_self m _))
            obtain ⟨x, hx⟩ := ((L.deletion {w}).isRelLowerSet_faces hτ₀).1
            have hx_in : x.1 ∈ insert m (τ₀.map valEmb) :=
              Finset.mem_insert_of_mem (Finset.mem_map.mpr ⟨x, hx, rfl⟩)
            rw [heq_ins, Finset.mem_singleton] at hx_in
            exact x.2 hx_in
          · have hsub_ins : insert m (τ.map valEmb) ⊆ G := by
              refine Finset.insert_subset_iff.mpr ⟨?_, hFG⟩
              obtain ⟨_, heqm | ⟨τ', hτ'L, heq | heq⟩⟩ := mem_coneApex.mp hG
              · rw [heqm]; exact Finset.mem_singleton_self m
              · exfalso
                have : w.1 ∈ τ'.map valEmb := heq ▸ hwG
                obtain ⟨x, hxτ', hxw⟩ := Finset.mem_map.mp this
                have hwτ' : w ∈ τ' := Subtype.ext hxw ▸ hxτ'
                have hτ_facet : IsFacet (L.deletion {w}) τ := by
                  refine ⟨hτdel, fun τ₂ hτ₂ hτσ ↦ ?_⟩
                  have heq' := hF.2
                    (mem_coneApex.mpr
                      ⟨Finset.Nonempty.map (f := valEmb)
                        ((L.deletion {w}).isRelLowerSet_faces hτ₂).1,
                        Or.inr ⟨τ₂, hτ₂, Or.inl rfl⟩⟩) (Finset.map_subset_map.mpr hτσ)
                  exact Finset.map_injective valEmb heq'
                have hτ_L_facet := hshed hτ_facet
                have hττ' : τ ⊆ τ' := by
                  intro x hx
                  have : x.1 ∈ τ'.map valEmb := heq ▸ hFG (Finset.mem_map.mpr ⟨x, hx, rfl⟩)
                  obtain ⟨y, hyτ', hxy⟩ := Finset.mem_map.mp this
                  exact Subtype.ext hxy ▸ hyτ'
                have h_eq := hτ_L_facet.2 hτ'L hττ'
                exact (PreAbstractSimplicialComplex.mem_deletion.mp hτdel).2
                  (Finset.singleton_subset_iff.mpr (h_eq ▸ hwτ'))
              · rw [heq]; exact Finset.mem_insert_self m _
            have hins_mem : insert m (τ.map valEmb) ∈ coneApex m (L.deletion {w}) :=
              mem_coneApex.mpr ⟨Finset.insert_nonempty m _, Or.inr ⟨τ, hτdel, Or.inr rfl⟩⟩
            have heq_ins := hF.2 hins_mem (Finset.subset_insert m _)
            have hm_in : m ∈ τ.map valEmb := heq_ins ▸ Finset.mem_insert_self m _
            obtain ⟨x, _, hxm⟩ := Finset.mem_map.mp hm_in
            exact x.2 hxm
          · have hτ_facet : IsFacet (L.deletion {w}) τ := by
              refine ⟨hτdel, fun τ₂ hτ₂ hτσ ↦ ?_⟩
              have heq' := hF.2
                (mem_coneApex.mpr ⟨Finset.insert_nonempty m _, Or.inr ⟨τ₂, hτ₂, Or.inr rfl⟩⟩)
                (Finset.insert_subset_insert m (Finset.map_subset_map.mpr hτσ))
              have h_img : τ₂.map valEmb = τ.map valEmb := by
                ext y
                have hm_not : y ≠ m →
                    (y ∈ insert m (τ₂.map valEmb) ↔ y ∈ insert m (τ.map valEmb)) :=
                  fun _ ↦ by rw [heq']
                by_cases hym : y = m
                · subst hym
                  simp [valEmb]
                · simpa [hym] using hm_not hym
              exact Finset.map_injective valEmb h_img
            have hτ_L_facet := hshed hτ_facet
            obtain ⟨_, heqm | ⟨τ', hτ'L, heq | heq⟩⟩ := mem_coneApex.mp hG
            · have : w.1 ∈ ({m} : Finset V) := heqm ▸ hwG
              exact w.2 (Finset.mem_singleton.mp this)
            · have : m ∈ τ'.map valEmb := heq ▸ hFG (Finset.mem_insert_self m _)
              obtain ⟨x, _, hxm⟩ := Finset.mem_map.mp this
              exact x.2 hxm
            · have hwτ' : w ∈ τ' := by
                have : w.1 ∈ insert m (τ'.map valEmb) := heq ▸ hwG
                rcases Finset.mem_insert.mp this with hwm | hmap
                · exact absurd hwm w.2
                · obtain ⟨x, hxτ', hxw⟩ := Finset.mem_map.mp hmap
                  exact Subtype.ext hxw ▸ hxτ'
              have hττ' : τ ⊆ τ' := by
                intro x hx
                have : x.1 ∈ insert m (τ'.map valEmb) :=
                  heq ▸ hFG (Finset.mem_insert_of_mem (Finset.mem_map.mpr ⟨x, hx, rfl⟩))
                rcases Finset.mem_insert.mp this with hxm | hmap
                · exact absurd hxm x.2
                · obtain ⟨y, hyτ', hxy⟩ := Finset.mem_map.mp hmap
                  exact Subtype.ext hxy ▸ hyτ'
              have h_eq := hτ_L_facet.2 hτ'L hττ'
              exact (PreAbstractSimplicialComplex.mem_deletion.mp hτdel).2
                (Finset.singleton_subset_iff.mpr (h_eq ▸ hwτ'))
        · rw [← hdel_eq] at hF
          exact hF.2 (PreAbstractSimplicialComplex.mem_deletion.mpr
            ⟨hG, Finset.singleton_subset_iff.not.mpr hwG⟩) hFG
      have hdel_vd : IsVertexDecomposable ((coneApex m L).deletion {w.1}) := by
        rw [hdel_eq]
        exact ih_del hdel_bot
      have hlink_vd : IsVertexDecomposable ((coneApex m L).link {w.1}) := by
        rw [hlink_eq]
        by_cases hlink_bot : L.link {w} = ⊥
        · have hcone_bot : coneApex m (L.link {w}) = PreAbstractSimplicialComplex.simplex {m} := by
            refine SetLike.ext fun σ ↦ ?_
            rw [mem_coneApex, hlink_bot, PreAbstractSimplicialComplex.mem_simplex]
            constructor
            · rintro ⟨hσne, rfl | ⟨_, h, _⟩⟩
              · exact ⟨hσne, Finset.Subset.rfl⟩
              · exact h.elim
            · rintro ⟨hσne, hsub⟩
              exact ⟨hσne, Or.inl (Finset.eq_of_subset_of_card_le hsub
                (by have := Finset.card_pos.mpr hσne; simp; omega))⟩
          rw [hcone_bot]
          exact IsVertexDecomposable.simplex (Finset.singleton_nonempty m)
        · exact ih_link hlink_bot
      exact IsVertexDecomposable.shedding w.1 hw_cone hshed_cone hdel_vd hlink_vd


end VertexDecomposability

end Papers.arxiv_2606_28610
