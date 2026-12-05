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

public import Papers.arxiv_2606_28610.Chordality
public import Papers.arxiv_2606_28610.VertexDecomposability

/-!
# Shellability of Independence Complexes of Chordal and Underclosed Clutters

Formalization of general (non-pure) Björner–Wachs shellability (Section 2.1, line 242),
Woodroofe's chordal-clutter shellability theorem (`\cite{Russ09}`, Section 4, line 678), and
Corollary 4.12 (`Interval_ArXiv.tex:681-683`) of Dochtermann–Goeckner–Pavelka
(`arXiv:2606.28610`):
- General (not necessarily pure) shelling orders `IsNonPureShellingOrder` and non-pure
  shellability `IsNonPureShellable` on `PreAbstractSimplicialComplex V`.
- Contraction on a vertex-complement subtype `Clutter.contractSubtype` and preservation of
  chordality under subtype deletion and contraction (`Clutter.IsChordal.delSubtype`,
  `Clutter.IsChordal.contractSubtype`).
- Woodroofe's theorem (`Clutter.IsChordal.isNonPureShellable_ind`): if `C` is a chordal clutter on
  a finite vertex type, then its independence complex `C.ind` is shellable.
- Corollary 4.12 (`Clutter.IsUnderclosed.isNonPureShellable_ind`): if `C` is an underclosed
  clutter on a finite vertex type, then `C.ind` is shellable.

## Main declarations

- `Papers.arxiv_2606_28610.IsNonPureShellingOrder`,
  `Papers.arxiv_2606_28610.IsNonPureShellable`.
- `Papers.arxiv_2606_28610.Clutter.contractSubtype`,
  `Papers.arxiv_2606_28610.Clutter.IsChordal.delSubtype`,
  `Papers.arxiv_2606_28610.Clutter.IsChordal.contractSubtype`.
- `Papers.arxiv_2606_28610.Clutter.IsChordal.isNonPureShellable_ind`,
  `Papers.arxiv_2606_28610.Clutter.IsUnderclosed.isNonPureShellable_ind`.

## Source correspondence

- `Interval_ArXiv.tex` (`arXiv:2606.28610`):
  - Section 2.1 (`\label{sec:shell}`, line 242): `IsNonPureShellingOrder`, `IsNonPureShellable`.
  - Section 4 (lines 678–683, Corollary 4.12): `Clutter.IsChordal.isNonPureShellable_ind`,
    `Clutter.IsUnderclosed.isNonPureShellable_ind`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2606_28610

section NonPureShellability

variable {V : Type*}

/-- A tuple `F : Fin m → Finset V` is a **non-pure shelling order** (Björner–Wachs, Section 2.1,
line 242) if every `F j` is a facet of `ofFacets F` and for every `i < j` there exist `k < j` and
`x ∈ F j` such that `F i ∩ F j ⊆ F k ∩ F j = (F j).erase x`. -/
def IsNonPureShellingOrder [DecidableEq V] {m : ℕ} (F : Fin m → Finset V) : Prop :=
  (∀ j : Fin m, IsFacet (PreAbstractSimplicialComplex.ofFacets F) (F j)) ∧
    ∀ ⦃i j : Fin m⦄, i < j →
      ∃ (k : Fin m) (x : V), k < j ∧ x ∈ F j ∧
        F i ∩ F j ⊆ F k ∩ F j ∧ F k ∩ F j = (F j).erase x

/-- Definitional characterization of `IsNonPureShellingOrder F`. -/
theorem isNonPureShellingOrder_def [DecidableEq V] {m : ℕ} (F : Fin m → Finset V) :
    IsNonPureShellingOrder F ↔
      (∀ j : Fin m, IsFacet (PreAbstractSimplicialComplex.ofFacets F) (F j)) ∧
        ∀ ⦃i j : Fin m⦄, i < j →
          ∃ (k : Fin m) (x : V), k < j ∧ x ∈ F j ∧
            F i ∩ F j ⊆ F k ∩ F j ∧ F k ∩ F j = (F j).erase x := Iff.rfl

/-- A simplicial precomplex `K` is **shellable** (in the general Björner–Wachs non-pure sense,
Section 2.1, line 242) if `K = ofFacets F` for some non-pure shelling order `F`. -/
def IsNonPureShellable [DecidableEq V] (K : PreAbstractSimplicialComplex V) : Prop :=
  ∃ (m : ℕ) (F : Fin m → Finset V), IsNonPureShellingOrder F ∧
    K = PreAbstractSimplicialComplex.ofFacets F

/-- Definitional characterization of `IsNonPureShellable K`. -/
theorem isNonPureShellable_def [DecidableEq V] (K : PreAbstractSimplicialComplex V) :
    IsNonPureShellable K ↔
      ∃ (m : ℕ) (F : Fin m → Finset V), IsNonPureShellingOrder F ∧
        K = PreAbstractSimplicialComplex.ofFacets F := Iff.rfl

/-- The empty simplicial precomplex `⊥` is non-pure shellable via the empty facet list. -/
theorem isNonPureShellable_bot [DecidableEq V] :
    IsNonPureShellable (⊥ : PreAbstractSimplicialComplex V) := by
  refine ⟨0, Fin.elim0, ⟨fun j ↦ Fin.elim0 j, fun i ↦ Fin.elim0 i⟩, ?_⟩
  exact (PreAbstractSimplicialComplex.ofFacets_zero Fin.elim0).symm

/-- Every pure shellable simplicial precomplex is non-pure shellable. -/
theorem isNonPureShellable_of_isShellable [DecidableEq V]
    {K : PreAbstractSimplicialComplex V} {d : ℕ} (hshell : K.IsShellable d) :
    IsNonPureShellable K := by
  rw [PreAbstractSimplicialComplex.isShellable_iff] at hshell
  obtain ⟨m, F, hF, hK⟩ := hshell
  rw [PreAbstractSimplicialComplex.isShellingOrder_iff_finset] at hF
  refine ⟨m, F, ⟨fun j ↦ ?_, fun i j hij ↦ hF.2 i j hij⟩, hK⟩
  refine ⟨PreAbstractSimplicialComplex.mem_ofFacets_iff.mpr
    ⟨Finset.card_pos.mp (by have := hF.1 j; omega), j, Finset.Subset.rfl⟩, fun τ hτ hsub ↦ ?_⟩
  obtain ⟨_, k, hτk⟩ := PreAbstractSimplicialComplex.mem_ofFacets_iff.mp hτ
  have hcard : (F j).card = (F k).card := by rw [hF.1 j, hF.1 k]
  have heq : F j = F k := Finset.eq_of_subset_of_card_le (hsub.trans hτk) (by omega)
  exact le_antisymm (heq ▸ hτk) hsub

end NonPureShellability

section SubtypeContraction

variable {V : Type*}

namespace Clutter

/-- Contraction `C / v` restricted to the complement subtype `{x : V // x ≠ v}`. -/
noncomputable def contractSubtype [DecidableEq V] (C : Clutter V) (v : V) :
    Clutter {x : V // x ≠ v} where
  circuits := (C.contract v).circuits.preimage (Finset.map ⟨Subtype.val, Subtype.val_injective⟩)
    (Finset.map_injective ⟨Subtype.val, Subtype.val_injective⟩).injOn
  antichain := by
    intro e₁ he₁ e₂ he₂ hne hsub
    simp only [Finset.coe_preimage, Set.mem_preimage] at he₁ he₂
    exact hne ((Finset.map_injective ⟨Subtype.val, Subtype.val_injective⟩)
      ((C.contract v).eq_of_subset he₁ he₂ (Finset.map_subset_map.mpr hsub)))

/-- Membership characterization for `(C.contractSubtype v).circuits`. -/
@[simp, grind =]
theorem mem_contractSubtype_circuits [DecidableEq V] {C : Clutter V} {v : V}
    {e : Finset {x : V // x ≠ v}} :
    e ∈ (C.contractSubtype v).circuits ↔
      e.map ⟨Subtype.val, Subtype.val_injective⟩ ∈ (C.contract v).circuits := by
  simp only [contractSubtype, Finset.mem_preimage]

private def embedSubtype [DecidableEq V] {v : V} (C : Clutter {x : V // x ≠ v}) : Clutter V where
  circuits := C.circuits.image (Finset.map ⟨Subtype.val, Subtype.val_injective⟩)
  antichain := by
    intro c₁ hc₁ c₂ hc₂ hne hsub
    obtain ⟨e₁, he₁, rfl⟩ := Finset.mem_image.mp hc₁
    obtain ⟨e₂, he₂, rfl⟩ := Finset.mem_image.mp hc₂
    exact hne (congrArg (Finset.map ⟨Subtype.val, Subtype.val_injective⟩)
      (C.eq_of_subset he₁ he₂ (Finset.map_subset_map.mp hsub)))

private theorem mem_embedSubtype_circuits [DecidableEq V] {v : V}
    {C : Clutter {x : V // x ≠ v}} {c : Finset V} :
    c ∈ (embedSubtype C).circuits ↔
      ∃ e ∈ C.circuits, e.map ⟨Subtype.val, Subtype.val_injective⟩ = c :=
  Finset.mem_image

private theorem embedSubtype_delSubtype [DecidableEq V] (C : Clutter V) (v : V) :
    embedSubtype (C.delSubtype v) = C.del v := by
  let emb : {x : V // x ≠ v} ↪ V := ⟨Subtype.val, Subtype.val_injective⟩
  ext c
  rw [mem_embedSubtype_circuits, mem_del_circuits]
  constructor
  · rintro ⟨e, he, rfl⟩
    rw [mem_delSubtype_circuits] at he
    refine ⟨he, fun hv ↦ ?_⟩
    obtain ⟨x, _, hxv⟩ := Finset.mem_map.mp hv
    exact x.2 hxv
  · rintro ⟨hc, hvc⟩
    refine ⟨c.preimage emb emb.injective.injOn, ?_, ?_⟩
    · rw [mem_delSubtype_circuits]
      have hmap : (c.preimage emb emb.injective.injOn).map emb = c := by
        ext z
        simp only [Finset.mem_map, Finset.mem_preimage]
        exact ⟨fun ⟨x, hx, hxz⟩ ↦ hxz ▸ hx, fun hz ↦ ⟨⟨z, fun hzv ↦ hvc (hzv ▸ hz)⟩, hz, rfl⟩⟩
      dsimp only [emb] at hmap
      rwa [hmap]
    · ext z
      simp only [Finset.mem_map, Finset.mem_preimage]
      exact ⟨fun ⟨x, hx, hxz⟩ ↦ hxz ▸ hx, fun hz ↦ ⟨⟨z, fun hzv ↦ hvc (hzv ▸ hz)⟩, hz, rfl⟩⟩

private theorem embedSubtype_contractSubtype [DecidableEq V] (C : Clutter V) (v : V) :
    embedSubtype (C.contractSubtype v) = C.contract v := by
  let emb : {x : V // x ≠ v} ↪ V := ⟨Subtype.val, Subtype.val_injective⟩
  ext c
  rw [mem_embedSubtype_circuits]
  constructor
  · rintro ⟨e, he, rfl⟩
    exact mem_contractSubtype_circuits.mp he
  · intro hc
    have hvc : v ∉ c := C.notMem_of_mem_contract_circuits hc
    have hmap : (c.preimage emb emb.injective.injOn).map emb = c := by
      ext z
      simp only [Finset.mem_map, Finset.mem_preimage]
      exact ⟨fun ⟨x, hx, hxz⟩ ↦ hxz ▸ hx, fun hz ↦ ⟨⟨z, fun hzv ↦ hvc (hzv ▸ hz)⟩, hz, rfl⟩⟩
    refine ⟨c.preimage emb emb.injective.injOn, ?_, hmap⟩
    rw [mem_contractSubtype_circuits]
    dsimp only [emb] at hmap
    rwa [hmap]

private theorem embedSubtype_del [DecidableEq V] {v : V} (C : Clutter {x : V // x ≠ v})
    (w : {x : V // x ≠ v}) :
    embedSubtype (C.del w) = (embedSubtype C).del w.1 := by
  let emb : {x : V // x ≠ v} ↪ V := ⟨Subtype.val, Subtype.val_injective⟩
  ext c
  simp only [mem_embedSubtype_circuits, mem_del_circuits]
  constructor
  · rintro ⟨e, ⟨he, hwe⟩, rfl⟩
    refine ⟨⟨e, he, rfl⟩, fun hw ↦ ?_⟩
    obtain ⟨x, hx, hxw⟩ := Finset.mem_map.mp hw
    exact hwe (Subtype.ext hxw ▸ hx)
  · rintro ⟨⟨e, he, rfl⟩, hwc⟩
    exact ⟨e, ⟨he, fun hw ↦ hwc (Finset.mem_map_of_mem emb hw)⟩, rfl⟩

private theorem embedSubtype_contract [DecidableEq V] {v : V} (C : Clutter {x : V // x ≠ v})
    (w : {x : V // x ≠ v}) :
    embedSubtype (C.contract w) = (embedSubtype C).contract w.1 := by
  let emb : {x : V // x ≠ v} ↪ V := ⟨Subtype.val, Subtype.val_injective⟩
  ext c
  rw [mem_embedSubtype_circuits, mem_contract_circuits_iff]
  constructor
  · rintro ⟨e, he, rfl⟩
    obtain ⟨⟨f, hf, rfl⟩, hmin⟩ := mem_contract_circuits_iff.mp he
    refine ⟨⟨f.map emb, mem_embedSubtype_circuits.mpr ⟨f, hf, rfl⟩, ?_⟩, fun g hg hsub ↦ ?_⟩
    · ext z
      simp only [Finset.mem_erase, Finset.mem_map]
      constructor
      · rintro ⟨hzw, y, ⟨hyf, rfl⟩⟩
        exact ⟨y, ⟨fun hyw ↦ hzw (congrArg Subtype.val hyw), hyf⟩, rfl⟩
      · rintro ⟨y, ⟨⟨hyw, hyf⟩, rfl⟩⟩
        exact ⟨fun h ↦ hyw (Subtype.ext h), y, ⟨hyf, rfl⟩⟩
    · obtain ⟨g₀, hg₀, rfl⟩ := mem_embedSubtype_circuits.mp hg
      have hsub₀ : g₀.erase w ⊆ f.erase w := by
        intro a ha
        have hamap : emb a ∈ (g₀.map emb).erase w.1 := by
          rw [Finset.mem_erase] at ha ⊢
          exact ⟨fun h ↦ ha.1 (Subtype.ext h), Finset.mem_map_of_mem emb ha.2⟩
        have ha' := hsub hamap
        rw [Finset.mem_map] at ha'
        obtain ⟨y, hy, hya⟩ := ha'
        exact Subtype.ext hya ▸ hy
      have heq₀ := hmin g₀ hg₀ hsub₀
      rw [← heq₀]
      ext z
      simp only [Finset.mem_erase, Finset.mem_map]
      constructor
      · rintro ⟨hzw, y, ⟨hyg₀, rfl⟩⟩
        exact ⟨y, ⟨fun hyw ↦ hzw (congrArg Subtype.val hyw), hyg₀⟩, rfl⟩
      · rintro ⟨y, ⟨⟨hyw, hyg₀⟩, rfl⟩⟩
        exact ⟨fun h ↦ hyw (Subtype.ext h), y, ⟨hyg₀, rfl⟩⟩
  · rintro ⟨⟨g, hg, rfl⟩, hmin⟩
    obtain ⟨f, hf, rfl⟩ := mem_embedSubtype_circuits.mp hg
    have herase : (f.map emb).erase w.1 = (f.erase w).map emb := by
      ext z
      simp only [Finset.mem_erase, Finset.mem_map]
      constructor
      · rintro ⟨hzw, y, ⟨hyf, rfl⟩⟩
        exact ⟨y, ⟨fun hyw ↦ hzw (congrArg Subtype.val hyw), hyf⟩, rfl⟩
      · rintro ⟨y, ⟨⟨hyw, hyf⟩, rfl⟩⟩
        exact ⟨fun h ↦ hyw (Subtype.ext h), y, ⟨hyf, rfl⟩⟩
    refine ⟨f.erase w,
      mem_contract_circuits_iff.mpr ⟨⟨f, hf, rfl⟩, fun g₀ hg₀ hsub₀ ↦ ?_⟩, herase.symm⟩
    have hsub : (g₀.map emb).erase w.1 ⊆ (f.map emb).erase w.1 := by
      rw [herase]
      intro z hz
      rw [Finset.mem_erase] at hz
      obtain ⟨y, hyg₀, rfl⟩ := Finset.mem_map.mp hz.2
      exact Finset.mem_map_of_mem emb (hsub₀ (Finset.mem_erase.mpr
        ⟨fun h ↦ hz.1 (congrArg Subtype.val h), hyg₀⟩))
    have heq := hmin (g₀.map emb) (mem_embedSubtype_circuits.mpr ⟨g₀, hg₀, rfl⟩) hsub
    rw [herase] at heq
    apply Finset.map_injective emb
    rw [← heq]
    ext z
    simp only [Finset.mem_erase, Finset.mem_map]
    constructor
    · intro h
      exact Exists.elim h fun y hy ↦
        ⟨fun heq' ↦ hy.1.1 (Subtype.ext (hy.2.trans heq')), ⟨y, hy.1.2, hy.2⟩⟩
    · intro h
      exact Exists.elim h.2 fun y hy ↦
        ⟨y, ⟨fun hyw ↦ h.1 (hy.2.symm.trans (congrArg Subtype.val hyw)), hy.1⟩, hy.2⟩

private theorem isSimplicialVertex_of_embedSubtype [DecidableEq V] {v : V}
    {C : Clutter {x : V // x ≠ v}} {w : {x : V // x ≠ v}}
    (hw : (embedSubtype C).IsSimplicialVertex w.1) : C.IsSimplicialVertex w := by
  let emb : {x : V // x ≠ v} ↪ V := ⟨Subtype.val, Subtype.val_injective⟩
  intro e₁ e₂ he₁ he₂ hne _hw₁ _hw₂
  obtain ⟨e₃', he₃', hsub'⟩ := hw
    (mem_embedSubtype_circuits.mpr ⟨e₁, he₁, rfl⟩)
    (mem_embedSubtype_circuits.mpr ⟨e₂, he₂, rfl⟩)
    (fun h ↦ hne (Finset.map_injective emb h))
    (Finset.mem_map_of_mem emb _hw₁)
    (Finset.mem_map_of_mem emb _hw₂)
  obtain ⟨e₃, he₃, rfl⟩ := mem_embedSubtype_circuits.mp he₃'
  refine ⟨e₃, he₃, fun x hx ↦ ?_⟩
  have hxm := hsub' (Finset.mem_map_of_mem emb hx)
  rw [Finset.mem_erase, Finset.mem_union] at hxm ⊢
  refine ⟨fun h ↦ hxm.1 (congrArg Subtype.val h), ?_⟩
  rcases hxm.2 with h₁ | h₂
  · obtain ⟨y, hy, hyx⟩ := Finset.mem_map.mp h₁
    exact Or.inl (Subtype.ext hyx ▸ hy)
  · obtain ⟨y, hy, hyx⟩ := Finset.mem_map.mp h₂
    exact Or.inr (Subtype.ext hyx ▸ hy)

/-- Chordality is preserved by vertex deletion onto the complement subtype `{x : V // x ≠ v}`. -/
theorem IsChordal.delSubtype [Fintype V] [DecidableEq V] {C : Clutter V}
    (hC : C.IsChordal) (v : V) : (C.delSubtype v).IsChordal := by
  let emb : {x : V // x ≠ v} ↪ V := ⟨Subtype.val, Subtype.val_injective⟩
  intro W' U' C' hm hW'
  have hmV : IsMinorOn Finset.univ C (W'.map emb) (embedSubtype C') (U'.map emb) := by
    induction hm with
    | refl =>
      have huniv : (Finset.univ : Finset {x : V // x ≠ v}).map emb = Finset.univ.erase v := by
        ext z
        simp only [Finset.mem_map, Finset.mem_univ, true_and, Finset.mem_erase, emb]
        exact ⟨fun ⟨x, hx⟩ ↦ ⟨hx ▸ x.2, trivial⟩, fun ⟨hz, _⟩ ↦ ⟨⟨z, hz⟩, rfl⟩⟩
      rw [huniv, Finset.map_empty, embedSubtype_delSubtype]
      exact IsMinorOn.del v (Finset.mem_univ v) IsMinorOn.refl
    | @del W C₀ U w hw _ ih =>
      have herase : (W.erase w).map emb = (W.map emb).erase (emb w) := by
        ext z
        simp only [Finset.mem_map, Finset.mem_erase]
        constructor
        · rintro ⟨x, ⟨hxw, hxW⟩, rfl⟩
          exact ⟨fun h ↦ hxw (Subtype.ext h), x, hxW, rfl⟩
        · rintro ⟨hzw, x, hxW, rfl⟩
          exact ⟨x, ⟨fun h ↦ hzw (congrArg Subtype.val h), hxW⟩, rfl⟩
      rw [herase, embedSubtype_del]
      exact IsMinorOn.del (emb w) (Finset.mem_map_of_mem emb hw) (ih ⟨w, hw⟩)
    | @contract W C₀ U w hw _ ih =>
      have herase : (W.erase w).map emb = (W.map emb).erase (emb w) := by
        ext z
        simp only [Finset.mem_map, Finset.mem_erase]
        constructor
        · rintro ⟨x, ⟨hxw, hxW⟩, rfl⟩
          exact ⟨fun h ↦ hxw (Subtype.ext h), x, hxW, rfl⟩
        · rintro ⟨hzw, x, hxW, rfl⟩
          exact ⟨x, ⟨fun h ↦ hzw (congrArg Subtype.val h), hxW⟩, rfl⟩
      rw [herase, Finset.map_insert, embedSubtype_contract]
      exact IsMinorOn.contract (emb w) (Finset.mem_map_of_mem emb hw) (ih ⟨w, hw⟩)
  obtain ⟨z, hz, hsimp⟩ := hC hmV (Finset.map_nonempty.mpr hW')
  obtain ⟨w, hwW, rfl⟩ := Finset.mem_map.mp hz
  exact ⟨w, hwW, isSimplicialVertex_of_embedSubtype hsimp⟩

/-- Chordality is preserved by vertex contraction onto `{x : V // x ≠ v}`. -/
theorem IsChordal.contractSubtype [Fintype V] [DecidableEq V] {C : Clutter V}
    (hC : C.IsChordal) (v : V) : (C.contractSubtype v).IsChordal := by
  let emb : {x : V // x ≠ v} ↪ V := ⟨Subtype.val, Subtype.val_injective⟩
  intro W' U' C' hm hW'
  have hmV : IsMinorOn Finset.univ C (W'.map emb) (embedSubtype C') (insert v (U'.map emb)) := by
    induction hm with
    | refl =>
      have huniv : (Finset.univ : Finset {x : V // x ≠ v}).map emb = Finset.univ.erase v := by
        ext z
        simp only [Finset.mem_map, Finset.mem_univ, true_and, Finset.mem_erase, emb]
        exact ⟨fun ⟨x, hx⟩ ↦ ⟨hx ▸ x.2, trivial⟩, fun ⟨hz, _⟩ ↦ ⟨⟨z, hz⟩, rfl⟩⟩
      rw [huniv, Finset.map_empty, embedSubtype_contractSubtype]
      exact IsMinorOn.contract v (Finset.mem_univ v) IsMinorOn.refl
    | @del W C₀ U w hw _ ih =>
      have herase : (W.erase w).map emb = (W.map emb).erase (emb w) := by
        ext z
        simp only [Finset.mem_map, Finset.mem_erase]
        constructor
        · rintro ⟨x, ⟨hxw, hxW⟩, rfl⟩
          exact ⟨fun h ↦ hxw (Subtype.ext h), x, hxW, rfl⟩
        · rintro ⟨hzw, x, hxW, rfl⟩
          exact ⟨x, ⟨fun h ↦ hzw (congrArg Subtype.val h), hxW⟩, rfl⟩
      rw [herase, embedSubtype_del]
      exact IsMinorOn.del (emb w) (Finset.mem_map_of_mem emb hw) (ih ⟨w, hw⟩)
    | @contract W C₀ U w hw _ ih =>
      have herase : (W.erase w).map emb = (W.map emb).erase (emb w) := by
        ext z
        simp only [Finset.mem_map, Finset.mem_erase]
        constructor
        · rintro ⟨x, ⟨hxw, hxW⟩, rfl⟩
          exact ⟨fun h ↦ hxw (Subtype.ext h), x, hxW, rfl⟩
        · rintro ⟨hzw, x, hxW, rfl⟩
          exact ⟨x, ⟨fun h ↦ hzw (congrArg Subtype.val h), hxW⟩, rfl⟩
      rw [herase, Finset.map_insert, Finset.insert_comm, embedSubtype_contract]
      exact IsMinorOn.contract (emb w) (Finset.mem_map_of_mem emb hw) (ih ⟨w, hw⟩)
  obtain ⟨z, hz, hsimp⟩ := hC hmV (Finset.map_nonempty.mpr hW')
  obtain ⟨w, hwW, rfl⟩ := Finset.mem_map.mp hz
  exact ⟨w, hwW, isSimplicialVertex_of_embedSubtype hsimp⟩

end Clutter

end SubtypeContraction

section WoodroofeShellability

variable {V : Type*}

private theorem exists_indexMap_filter_aux {α : Type*} (p : α → Bool) :
    ∀ (M L : List α), M.filter p = L →
      ∃ f : Fin L.length → Fin M.length,
        StrictMono f ∧
        (∀ i : Fin L.length, L[i] = M[f i]) ∧
        (∀ (j : Fin L.length) (c : Fin M.length),
          c < f j → p M[c] = true → ∃ r : Fin L.length, r < j ∧ f r = c)
  | [], L, hflt => by
    subst hflt
    exact ⟨Fin.elim0, fun i ↦ Fin.elim0 i, fun i ↦ Fin.elim0 i, fun j ↦ Fin.elim0 j⟩
  | x :: xs, L, hflt => by
    obtain ⟨f, hf_mono, hf_get, hf_pred⟩ := exists_indexMap_filter_aux p xs (xs.filter p) rfl
    cases hx : p x
    · have hflt' : xs.filter p = L := by simpa [List.filter_cons_of_neg, hx] using hflt
      subst hflt'
      refine ⟨fun i ↦ ⟨(f i).1 + 1, Nat.succ_lt_succ (f i).2⟩,
        fun a b hab ↦ Fin.mk_lt_mk.mpr (Nat.succ_lt_succ (hf_mono hab)),
        fun i ↦ hf_get i,
        fun j c hc hpc ↦ ?_⟩
      cases c using Fin.cases with
      | zero => simp [hx] at hpc
      | succ c' =>
        obtain ⟨r', hr'lt, hr'eq⟩ :=
          hf_pred j c' (Fin.mk_lt_mk.mp (Nat.lt_of_succ_lt_succ hc)) hpc
        exact ⟨r', hr'lt, Fin.ext (by simp [hr'eq])⟩
    · have hflt' : x :: xs.filter p = L := by simpa [List.filter_cons_of_pos, hx] using hflt
      subst hflt'
      let lift : Fin (x :: xs.filter p).length → Fin (x :: xs).length := fun i ↦
        Fin.cases ⟨0, Nat.zero_lt_succ _⟩
          (fun i' ↦ ⟨(f i').1 + 1, Nat.succ_lt_succ (f i').2⟩) i
      refine ⟨lift, fun a b hab ↦ ?_, fun i ↦ ?_, fun j c hc hpc ↦ ?_⟩
      · cases a using Fin.cases with
        | zero =>
          cases b using Fin.cases with
          | zero => exact absurd hab (lt_irrefl _)
          | succ b' => exact Fin.mk_lt_mk.mpr (Nat.zero_lt_succ _)
        | succ a' =>
          cases b using Fin.cases with
          | zero => exact absurd hab (Nat.not_lt_zero _)
          | succ b' =>
            exact Fin.mk_lt_mk.mpr (Nat.succ_lt_succ (hf_mono (Nat.lt_of_succ_lt_succ hab)))
      · cases i using Fin.cases with
        | zero => rfl
        | succ i' => exact hf_get i'
      · cases c using Fin.cases with
        | zero =>
          cases j using Fin.cases with
          | zero => exact absurd hc (lt_irrefl _)
          | succ j' => exact ⟨⟨0, Nat.zero_lt_succ _⟩, Nat.zero_lt_succ _, rfl⟩
        | succ c' =>
          cases j using Fin.cases with
          | zero => exact absurd hc (Nat.not_lt_zero _)
          | succ j' =>
            obtain ⟨r', hr'lt, hr'eq⟩ :=
              hf_pred j' c' (Fin.mk_lt_mk.mp (Nat.lt_of_succ_lt_succ hc)) hpc
            exact ⟨r'.succ, Nat.succ_lt_succ hr'lt, Fin.ext (by simp [lift, hr'eq])⟩

private theorem exists_indexMap_filter {α : Type*} (p : α → Bool) (M : List α) :
    ∃ f : Fin (M.filter p).length → Fin M.length,
      StrictMono f ∧
      (∀ i : Fin (M.filter p).length, (M.filter p)[i] = M[f i]) ∧
      (∀ (j : Fin (M.filter p).length) (c : Fin M.length),
        c < f j → p M[c] = true → ∃ r : Fin (M.filter p).length, r < j ∧ f r = c) :=
  exists_indexMap_filter_aux p M (M.filter p) rfl

private theorem exists_facet_supset_ind [Finite V] {C : Clutter V}
    {σ : Finset V} (hσ : σ ∈ C.ind) :
    ∃ F : Finset V, IsFacet C.ind F ∧ σ ⊆ F := by
  have hfin : C.ind.faces.Finite := (Set.toFinite (Set.univ : Set (Finset V))).subset
    fun _ _ ↦ Set.mem_univ _
  obtain ⟨F, hF⟩ :=
    (Set.Finite.subset (s := C.ind.faces) (t := {τ : Finset V | τ ∈ C.ind ∧ σ ⊆ τ}) hfin
      fun _ h ↦ h.1).exists_maximal ⟨σ, ⟨hσ, Finset.Subset.rfl⟩⟩
  exact ⟨F, ⟨hF.1.1, fun τ hτ hFτ ↦ le_antisymm (hF.2 ⟨hτ, hF.1.2.trans hFτ⟩ hFτ) hFτ⟩, hF.1.2⟩

private theorem ofFacets_list_eq_ind_of_mem_iff [Finite V] {C : Clutter V}
    (L : List (Finset V)) (hL : ∀ σ : Finset V, σ ∈ L ↔ IsFacet C.ind σ) :
    PreAbstractSimplicialComplex.ofFacets (fun i : Fin L.length ↦ L[i]) = C.ind := by
  refine SetLike.ext fun σ ↦ ?_
  rw [PreAbstractSimplicialComplex.mem_ofFacets_iff]
  constructor
  · rintro ⟨hσne, i, hsub⟩
    have hi : IsFacet C.ind L[i] := (hL L[i]).mp (List.getElem_mem i.2)
    exact (C.ind.isRelLowerSet_faces hi.1).2 hsub hσne
  · intro hσ
    obtain ⟨F, hF, hσF⟩ := exists_facet_supset_ind hσ
    obtain ⟨idx, hidx, rfl⟩ := List.mem_iff_getElem.mp ((hL F).mpr hF)
    exact ⟨(C.ind.isRelLowerSet_faces hσ).1, ⟨idx, hidx⟩, hσF⟩

private theorem mem_delSubtype_ind_iff [DecidableEq V] {C : Clutter V} {v : V}
    {τ : Finset {x : V // x ≠ v}} :
    τ ∈ (C.delSubtype v).ind ↔ τ.map ⟨Subtype.val, Subtype.val_injective⟩ ∈ C.ind := by
  let emb : {x : V // x ≠ v} ↪ V := ⟨Subtype.val, Subtype.val_injective⟩
  simp only [Clutter.mem_ind_iff, Finset.map_nonempty, Clutter.mem_delSubtype_circuits]
  refine and_congr_right fun _ ↦ ⟨fun h e he hsub ↦ ?_, fun h e he hsub ↦ ?_⟩
  · have hve : v ∉ e := fun hv ↦ by
      obtain ⟨x, _, hxv⟩ := Finset.mem_map.mp (hsub hv)
      exact x.2 hxv
    have hmap : (e.preimage emb emb.injective.injOn).map emb = e := by
      ext z
      simp only [Finset.mem_map, Finset.mem_preimage]
      exact ⟨fun ⟨x, hx, hxz⟩ ↦ hxz ▸ hx, fun hz ↦ ⟨⟨z, fun hzv ↦ hve (hzv ▸ hz)⟩, hz, rfl⟩⟩
    have he' : (e.preimage emb emb.injective.injOn).map ⟨Subtype.val, Subtype.val_injective⟩ ∈
        C.circuits := by
      dsimp only [emb] at hmap
      rwa [hmap]
    refine h (e.preimage emb emb.injective.injOn) he' fun x hx ↦ ?_
    have hxm : emb x ∈ τ.map emb := hsub (Finset.mem_preimage.mp hx)
    obtain ⟨y, hy, hyx⟩ := Finset.mem_map.mp hxm
    exact Subtype.ext hyx ▸ hy
  · exact h (e.map emb) he (Finset.map_subset_map.mpr hsub)

private theorem insert_mem_ind_iff_contractSubtype [DecidableEq V] {C : Clutter V} {v : V}
    {τ : Finset {x : V // x ≠ v}} :
    insert v (τ.map ⟨Subtype.val, Subtype.val_injective⟩) ∈ C.ind ↔
      ∀ c ∈ (C.contractSubtype v).circuits, ¬(c ⊆ τ) := by
  let emb : {x : V // x ≠ v} ↪ V := ⟨Subtype.val, Subtype.val_injective⟩
  rw [Clutter.mem_ind_iff]
  refine ⟨fun ⟨_, h⟩ c hc hsub ↦ ?_, fun h ↦ ⟨Finset.insert_nonempty v _, fun e he hsub ↦ ?_⟩⟩
  · obtain ⟨⟨e, he, herase⟩, _⟩ :=
      Clutter.mem_contract_circuits_iff.mp (Clutter.mem_contractSubtype_circuits.mp hc)
    refine h e he fun z hz ↦ ?_
    by_cases hzv : z = v
    · rw [hzv]
      exact Finset.mem_insert_self v _
    · have hzmem : z ∈ c.map emb := by
        rw [← herase]
        exact Finset.mem_erase.mpr ⟨hzv, hz⟩
      exact Finset.mem_insert_of_mem (Finset.map_subset_map.mpr hsub hzmem)
  · obtain ⟨c, hc, hcsub⟩ := C.exists_subset_erase_of_mem_circuits (v := v) he
    have hvc : v ∉ c := C.notMem_of_mem_contract_circuits hc
    have hmap : (c.preimage emb emb.injective.injOn).map emb = c := by
      ext z
      simp only [Finset.mem_map, Finset.mem_preimage]
      exact ⟨fun ⟨x, hx, hxz⟩ ↦ hxz ▸ hx, fun hz ↦ ⟨⟨z, fun hzv ↦ hvc (hzv ▸ hz)⟩, hz, rfl⟩⟩
    have hc' : c.preimage emb emb.injective.injOn ∈ (C.contractSubtype v).circuits := by
      rw [Clutter.mem_contractSubtype_circuits]
      dsimp only [emb] at hmap
      rwa [hmap]
    refine h (c.preimage emb emb.injective.injOn) hc' fun x hx ↦ ?_
    have hxm : emb x ∈ e.erase v := hcsub (Finset.mem_preimage.mp hx)
    obtain ⟨hvne, hxe⟩ := Finset.mem_erase.mp hxm
    rcases Finset.mem_insert.mp (hsub hxe) with hxv | hxmap
    · exact absurd hxv hvne
    · obtain ⟨y, hy, hyx⟩ := Finset.mem_map.mp hxmap
      exact Subtype.ext hyx ▸ hy

private theorem mem_contractSubtype_ind_iff [DecidableEq V] {C : Clutter V} {v : V}
    {τ : Finset {x : V // x ≠ v}} :
    τ ∈ (C.contractSubtype v).ind ↔
      τ.Nonempty ∧ insert v (τ.map ⟨Subtype.val, Subtype.val_injective⟩) ∈ C.ind := by
  rw [Clutter.mem_ind_iff, insert_mem_ind_iff_contractSubtype]

private theorem isFacet_delSubtype_ind_iff [DecidableEq V] {C : Clutter V} {v : V}
    {τ : Finset {x : V // x ≠ v}} :
    IsFacet (C.delSubtype v).ind τ ↔
      τ.map ⟨Subtype.val, Subtype.val_injective⟩ ∈ C.ind ∧
        ∀ ⦃σ : Finset V⦄, σ ∈ C.ind → v ∉ σ →
          τ.map ⟨Subtype.val, Subtype.val_injective⟩ ⊆ σ →
          σ = τ.map ⟨Subtype.val, Subtype.val_injective⟩ := by
  let emb : {x : V // x ≠ v} ↪ V := ⟨Subtype.val, Subtype.val_injective⟩
  rw [isFacet_iff, mem_delSubtype_ind_iff]
  refine and_congr_right fun _ ↦ ⟨fun h σ hσ hvσ hsub ↦ ?_, fun h τ' hτ' hsub ↦ ?_⟩
  · have hmap : (σ.preimage emb emb.injective.injOn).map emb = σ := by
      ext z
      simp only [Finset.mem_map, Finset.mem_preimage]
      exact ⟨fun ⟨x, hx, hxz⟩ ↦ hxz ▸ hx, fun hz ↦ ⟨⟨z, fun hzv ↦ hvσ (hzv ▸ hz)⟩, hz, rfl⟩⟩
    have hτ'mem : σ.preimage emb emb.injective.injOn ∈ (C.delSubtype v).ind :=
      mem_delSubtype_ind_iff.mpr (by dsimp only [emb] at hmap; rwa [hmap])
    have hτ'sub : τ ⊆ σ.preimage emb emb.injective.injOn :=
      Finset.map_subset_map.mp (hmap.symm ▸ hsub)
    rw [← hmap, h hτ'mem hτ'sub]
  · have hvτ' : v ∉ τ'.map emb := by
      intro hv
      obtain ⟨x, _, hxv⟩ := Finset.mem_map.mp hv
      exact x.2 hxv
    exact Finset.map_injective emb (h (mem_delSubtype_ind_iff.mp hτ') hvτ'
      (Finset.map_subset_map.mpr hsub))

private theorem isFacet_ind_of_notMem_iff [DecidableEq V] {C : Clutter V} {v : V}
    {σ : Finset V} (hvσ : v ∉ σ) :
    IsFacet C.ind σ ↔
      (∃ τ : Finset {x : V // x ≠ v}, IsFacet (C.delSubtype v).ind τ ∧
        τ.map ⟨Subtype.val, Subtype.val_injective⟩ = σ) ∧
      insert v σ ∉ C.ind := by
  let emb : {x : V // x ≠ v} ↪ V := ⟨Subtype.val, Subtype.val_injective⟩
  have hmap : (σ.preimage emb emb.injective.injOn).map emb = σ := by
    ext z
    simp only [Finset.mem_map, Finset.mem_preimage]
    exact ⟨fun ⟨x, hx, hxz⟩ ↦ hxz ▸ hx, fun hz ↦ ⟨⟨z, fun hzv ↦ hvσ (hzv ▸ hz)⟩, hz, rfl⟩⟩
  constructor
  · intro hF
    refine ⟨⟨σ.preimage emb emb.injective.injOn, ?_, hmap⟩, fun hins ↦ ?_⟩
    · rw [isFacet_delSubtype_ind_iff, hmap]
      exact ⟨hF.1, fun ρ hρ _ hsub ↦ hF.2 hρ hsub⟩
    · have heq := hF.2 hins (Finset.subset_insert v σ)
      exact hvσ (heq ▸ Finset.mem_insert_self v σ)
  · rintro ⟨⟨τ, hτ, rfl⟩, hins⟩
    rw [isFacet_delSubtype_ind_iff] at hτ
    refine ⟨hτ.1, fun ρ hρ hsub ↦ ?_⟩
    by_cases hvρ : v ∈ ρ
    · exfalso
      apply hins
      exact (C.ind.isRelLowerSet_faces hρ).2 (Finset.insert_subset hvρ hsub)
        (Finset.insert_nonempty v _)
    · exact hτ.2 hρ hvρ hsub

private theorem isFacet_ind_of_mem_iff [DecidableEq V] {C : Clutter V}
    (hempty : ∅ ∉ C.circuits) {v : V} (hvcirc : ({v} : Finset V) ∉ C.circuits)
    {σ : Finset V} (hvσ : v ∈ σ) :
    IsFacet C.ind σ ↔
      ((C.contractSubtype v).ind = ⊥ ∧ σ = {v}) ∨
      (∃ τ : Finset {x : V // x ≠ v}, IsFacet (C.contractSubtype v).ind τ ∧
        insert v (τ.map ⟨Subtype.val, Subtype.val_injective⟩) = σ) := by
  let emb : {x : V // x ≠ v} ↪ V := ⟨Subtype.val, Subtype.val_injective⟩
  have hv_ind : ({v} : Finset V) ∈ C.ind := by
    rw [Clutter.mem_ind_iff]
    refine ⟨Finset.singleton_nonempty v, fun e he hsub ↦ ?_⟩
    rcases Finset.subset_singleton_iff.mp hsub with he0 | hev
    · exact hempty (he0 ▸ he)
    · exact hvcirc (hev ▸ he)
  constructor
  · intro hF
    by_cases hbot : (C.contractSubtype v).ind = ⊥
    · left
      refine ⟨hbot, ?_⟩
      by_contra hne
      have hsub : ({v} : Finset V) ⊂ σ :=
        _root_.ssubset_iff_subset_ne.mpr ⟨Finset.singleton_subset_iff.mpr hvσ, Ne.symm hne⟩
      obtain ⟨w, hwσ, hwv⟩ := Finset.exists_of_ssubset hsub
      rw [Finset.mem_singleton] at hwv
      let τ₀ : Finset {x : V // x ≠ v} := {⟨w, hwv⟩}
      have hτ₀_ins : insert v (τ₀.map emb) ⊆ σ :=
        Finset.insert_subset hvσ (by simpa [τ₀, emb] using Finset.singleton_subset_iff.mpr hwσ)
      have hτ₀_ind : τ₀ ∈ (C.contractSubtype v).ind :=
        mem_contractSubtype_ind_iff.mpr
          ⟨Finset.singleton_nonempty _,
           (C.ind.isRelLowerSet_faces hF.1).2 hτ₀_ins (Finset.insert_nonempty v _)⟩
      rw [hbot] at hτ₀_ind
      exact hτ₀_ind
    · right
      let τ := (σ.erase v).preimage emb emb.injective.injOn
      have hτ_map : τ.map emb = σ.erase v := by
        ext z
        simp only [τ, Finset.mem_map, Finset.mem_preimage, Finset.mem_erase]
        exact ⟨fun ⟨x, hx, hxz⟩ ↦ hxz ▸ hx, fun ⟨hzv, hzσ⟩ ↦ ⟨⟨z, hzv⟩, ⟨hzv, hzσ⟩, rfl⟩⟩
      have hτ_ins : insert v (τ.map emb) = σ := by
        rw [hτ_map, Finset.insert_erase hvσ]
      have hτ_ne : τ.Nonempty := by
        by_contra hτ0
        rw [Finset.not_nonempty_iff_eq_empty] at hτ0
        have hσv : σ = {v} := by
          rw [← hτ_ins, hτ0]
          simp
        obtain ⟨ρ, hρ, _⟩ := IsConcreteLE.exists_of_lt (bot_lt_iff_ne_bot.mpr hbot)
        obtain ⟨hρne, hρind⟩ := mem_contractSubtype_ind_iff.mp hρ
        have heq := hF.2 hρind (hσv ▸ Finset.singleton_subset_iff.mpr (Finset.mem_insert_self v _))
        rw [hσv] at heq
        obtain ⟨x, hx⟩ := hρne
        have hxmem : emb x ∈ ({v} : Finset V) := by
          rw [← heq]
          exact Finset.mem_insert_of_mem (Finset.mem_map_of_mem emb hx)
        exact x.2 (Finset.mem_singleton.mp hxmem)
      refine ⟨τ, ⟨mem_contractSubtype_ind_iff.mpr ⟨hτ_ne, hτ_ins ▸ hF.1⟩,
        fun τ' hτ' hsub ↦ ?_⟩, hτ_ins⟩
      obtain ⟨_, hτ'ind⟩ := mem_contractSubtype_ind_iff.mp hτ'
      have hins_sub : σ ⊆ insert v (τ'.map emb) := by
        rw [← hτ_ins]
        exact Finset.insert_subset_insert v (Finset.map_subset_map.mpr hsub)
      have heq := hF.2 hτ'ind hins_sub
      apply Finset.map_injective emb
      have hv_not_τ : v ∉ τ.map emb := by
        intro hv
        obtain ⟨x, _, hxv⟩ := Finset.mem_map.mp hv
        exact x.2 hxv
      have hv_not_τ' : v ∉ τ'.map emb := by
        intro hv
        obtain ⟨x, _, hxv⟩ := Finset.mem_map.mp hv
        exact x.2 hxv
      calc
        τ'.map emb = (insert v (τ'.map emb)).erase v := (Finset.erase_insert hv_not_τ').symm
        _ = σ.erase v := by rw [heq]
        _ = (insert v (τ.map emb)).erase v := by rw [hτ_ins]
        _ = τ.map emb := Finset.erase_insert hv_not_τ
  · rintro (⟨hbot, rfl⟩ | ⟨τ, hτ, rfl⟩)
    · refine ⟨hv_ind, fun ρ hρ hsub ↦ ?_⟩
      by_contra hne
      obtain ⟨w, hwρ, hwv⟩ := Finset.exists_of_ssubset
        (_root_.ssubset_iff_subset_ne.mpr ⟨hsub, Ne.symm hne⟩)
      rw [Finset.mem_singleton] at hwv
      let τ₀ : Finset {x : V // x ≠ v} := {⟨w, hwv⟩}
      have hτ₀_ins : insert v (τ₀.map emb) ⊆ ρ :=
        Finset.insert_subset (Finset.singleton_subset_iff.mp hsub)
          (by simpa [τ₀, emb] using Finset.singleton_subset_iff.mpr hwρ)
      have hτ₀_ind : τ₀ ∈ (C.contractSubtype v).ind :=
        mem_contractSubtype_ind_iff.mpr
          ⟨Finset.singleton_nonempty _,
           (C.ind.isRelLowerSet_faces hρ).2 hτ₀_ins (Finset.insert_nonempty v _)⟩
      rw [hbot] at hτ₀_ind
      exact hτ₀_ind
    · obtain ⟨_, hτind⟩ := mem_contractSubtype_ind_iff.mp hτ.1
      refine ⟨hτind, fun ρ hρ hsub ↦ ?_⟩
      let τ' := (ρ.erase v).preimage emb emb.injective.injOn
      have hτ'_map : τ'.map emb = ρ.erase v := by
        ext z
        simp only [τ', Finset.mem_map, Finset.mem_preimage, Finset.mem_erase]
        exact ⟨fun ⟨x, hx, hxz⟩ ↦ hxz ▸ hx, fun ⟨hzv, hzρ⟩ ↦ ⟨⟨z, hzv⟩, ⟨hzv, hzρ⟩, rfl⟩⟩
      have hvρ : v ∈ ρ := hsub (Finset.mem_insert_self v _)
      have hτ'_ins : insert v (τ'.map emb) = ρ := by
        rw [hτ'_map, Finset.insert_erase hvρ]
      have hτ'_ne : τ'.Nonempty := by
        obtain ⟨hτne, _⟩ := mem_contractSubtype_ind_iff.mp hτ.1
        obtain ⟨w, hw⟩ := hτne
        refine ⟨w, Finset.mem_preimage.mpr (Finset.mem_erase.mpr ⟨w.2, ?_⟩)⟩
        exact hsub (Finset.mem_insert_of_mem (Finset.mem_map_of_mem emb hw))
      have hτ'_ind : τ' ∈ (C.contractSubtype v).ind :=
        mem_contractSubtype_ind_iff.mpr ⟨hτ'_ne, hτ'_ins ▸ hρ⟩
      have hsub' : τ ⊆ τ' := by
        intro x hx
        refine Finset.mem_preimage.mpr (Finset.mem_erase.mpr ⟨x.2, ?_⟩)
        exact hsub (Finset.mem_insert_of_mem (Finset.mem_map_of_mem emb hx))
      have heq := hτ.2 hτ'_ind hsub'
      rw [← hτ'_ins, heq]

/-- **Woodroofe's chordal-clutter shellability theorem** (`\cite{Russ09}`, Section 4, line 678):
if `C` is a chordal clutter on a finite vertex type, then its independence complex `C.ind` is
shellable (in the general non-pure sense). -/
theorem Clutter.IsChordal.isNonPureShellable_ind [Fintype V] [DecidableEq V] {C : Clutter V}
    (hC : C.IsChordal) : IsNonPureShellable C.ind := by
  classical
  induction hn : Fintype.card V using Nat.strong_induction_on generalizing V with
  | ind n ih =>
    by_cases hempty : ∅ ∈ C.circuits
    · have hind_bot : C.ind = ⊥ := by
        refine SetLike.ext fun σ ↦ ⟨fun hσ ↦ ?_, False.elim⟩
        exact absurd (Finset.empty_subset σ) ((Clutter.mem_ind_iff.mp hσ).2 ∅ hempty)
      rw [hind_bot]
      exact isNonPureShellable_bot
    · rcases Nat.eq_zero_or_pos n with rfl | hnpos
      · have hVempty : IsEmpty V := Fintype.card_eq_zero_iff.mp hn
        have hind_bot : C.ind = ⊥ := by
          refine SetLike.ext fun σ ↦ ⟨fun hσ ↦ ?_, False.elim⟩
          obtain ⟨x, _⟩ := (Clutter.mem_ind_iff.mp hσ).1
          exact IsEmpty.false x
        rw [hind_bot]
        exact isNonPureShellable_bot
      · have hVne : Nonempty V := Fintype.card_pos_iff.mp (hn ▸ hnpos)
        obtain ⟨v, _, hsimpv⟩ := hC Clutter.IsMinorOn.refl Finset.univ_nonempty
        let V' := {x : V // x ≠ v}
        let emb : V' ↪ V := ⟨Subtype.val, Subtype.val_injective⟩
        have hcardV' : Fintype.card V' < n := by
          rw [← hn]
          exact Fintype.card_subtype_lt (fun hv : v ≠ v ↦ hv rfl)
        obtain ⟨m₁, H, hH_shell, hdel_eq⟩ := ih (Fintype.card V') hcardV' (hC.delSubtype v) rfl
        let M : List (Finset V) := (List.ofFn H).map (fun τ ↦ τ.map emb)
        let pred : Finset V → Bool := fun σ ↦ decide (insert v σ ∉ C.ind)
        let L₂ : List (Finset V) := M.filter pred
        have hM_len : M.length = m₁ := by simp [M]
        have hM_get : ∀ a : Fin m₁, M[a.1]'(by omega) = (H a).map emb := by
          intro a
          simp [M]
        have hL₂_mem_iff : ∀ σ : Finset V, σ ∈ L₂ ↔ v ∉ σ ∧ IsFacet C.ind σ := by
          intro σ
          simp only [L₂, List.mem_filter, M, List.mem_map, List.mem_ofFn, pred]
          rw [decide_eq_true_eq]
          constructor
          · rintro ⟨⟨τ, ⟨a, rfl⟩, rfl⟩, hins⟩
            have hvτ : v ∉ (H a).map emb := by
              intro hv
              obtain ⟨x, _, hxv⟩ := Finset.mem_map.mp hv
              exact x.2 hxv
            refine ⟨hvτ, (isFacet_ind_of_notMem_iff hvτ).mpr ⟨⟨H a, ?_, rfl⟩, hins⟩⟩
            have hHa := hH_shell.1 a
            rwa [← hdel_eq] at hHa
          · rintro ⟨hvσ, hF⟩
            obtain ⟨⟨τ, hτ, rfl⟩, hins⟩ := (isFacet_ind_of_notMem_iff hvσ).mp hF
            rw [hdel_eq, isFacet_iff, PreAbstractSimplicialComplex.mem_ofFacets_iff] at hτ
            obtain ⟨⟨_, a, hsub⟩, hmax⟩ := hτ
            have hHa_mem : H a ∈ PreAbstractSimplicialComplex.ofFacets H := (hH_shell.1 a).1
            have heq : H a = τ := hmax hHa_mem hsub
            exact ⟨⟨τ, ⟨a, heq⟩, rfl⟩, hins⟩
        have hL₁_exists : ∃ L₁ : List (Finset V),
            (∀ σ ∈ L₁, v ∈ σ ∧ σ ∈ C.ind) ∧
            (∀ σ : Finset V, σ ∈ L₁ ↔ v ∈ σ ∧ IsFacet C.ind σ) ∧
            (∀ ⦃i j : Fin L₁.length⦄, i < j →
              ∃ (k : Fin L₁.length) (x : V), k < j ∧ x ∈ L₁[j] ∧
                L₁[i] ∩ L₁[j] ⊆ L₁[k] ∩ L₁[j] ∧ L₁[k] ∩ L₁[j] = (L₁[j]).erase x) := by
          by_cases hvcirc : ({v} : Finset V) ∈ C.circuits
          · refine ⟨[], fun _ h ↦ by simp at h, fun σ ↦ ?_, fun i ↦ Fin.elim0 i⟩
            simp only [List.not_mem_nil, false_iff, not_and]
            intro hvσ hF
            exact (Clutter.mem_ind_iff.mp hF.1).2 {v} hvcirc (Finset.singleton_subset_iff.mpr hvσ)
          · by_cases hbot : (C.contractSubtype v).ind = ⊥
            · refine ⟨[{v}], fun σ h ↦ ?_, fun σ ↦ ?_, fun i j hij ↦ ?_⟩
              · rw [List.mem_singleton] at h
                subst h
                refine ⟨Finset.mem_singleton_self v, Clutter.mem_ind_iff.mpr
                  ⟨Finset.singleton_nonempty v, fun e he hsub ↦ ?_⟩⟩
                rcases Finset.subset_singleton_iff.mp hsub with rfl | rfl
                · exact hempty he
                · exact hvcirc he
              · rw [List.mem_singleton]
                constructor
                · rintro rfl
                  exact ⟨Finset.mem_singleton_self v,
                    (isFacet_ind_of_mem_iff hempty hvcirc (Finset.mem_singleton_self v)).mpr
                      (Or.inl ⟨hbot, rfl⟩)⟩
                · rintro ⟨hvσ, hF⟩
                  rcases (isFacet_ind_of_mem_iff hempty hvcirc hvσ).mp hF with ⟨_, hσ⟩ | ⟨τ, hτ, _⟩
                  · exact hσ
                  · have hτmem := hτ.1
                    rw [hbot] at hτmem
                    exact False.elim hτmem
              · have hi0 : i.1 = 0 := Nat.lt_one_iff.mp i.2
                have hj0 : j.1 = 0 := Nat.lt_one_iff.mp j.2
                have hlt : i.1 < j.1 := hij
                omega
            · obtain ⟨m₂, G, hG_shell, hcon_eq⟩ :=
                ih (Fintype.card V') hcardV' (hC.contractSubtype v) rfl
              let L₁ : List (Finset V) := (List.ofFn G).map (fun τ ↦ insert v (τ.map emb))
              have hL₁_len : L₁.length = m₂ := by simp [L₁]
              have hL₁_get : ∀ a : Fin m₂, L₁[a.1]'(by omega) = insert v ((G a).map emb) := by
                intro a
                simp [L₁]
              refine ⟨L₁, fun σ hσ ↦ ?_, fun σ ↦ ?_, fun i j hij ↦ ?_⟩
              · simp only [L₁, List.mem_map, List.mem_ofFn] at hσ
                obtain ⟨τ, ⟨a, rfl⟩, rfl⟩ := hσ
                have hGa : G a ∈ (C.contractSubtype v).ind := by
                  rw [hcon_eq]
                  exact (hG_shell.1 a).1
                exact ⟨Finset.mem_insert_self v _,
                  (mem_contractSubtype_ind_iff.mp hGa).2⟩
              · simp only [L₁, List.mem_map, List.mem_ofFn]
                constructor
                · rintro ⟨τ, ⟨a, rfl⟩, rfl⟩
                  have hGa : IsFacet (C.contractSubtype v).ind (G a) := by
                    rw [hcon_eq]
                    exact hG_shell.1 a
                  exact ⟨Finset.mem_insert_self v _,
                    (isFacet_ind_of_mem_iff hempty hvcirc (Finset.mem_insert_self v _)).mpr
                      (Or.inr ⟨G a, hGa, rfl⟩)⟩
                · rintro ⟨hvσ, hF⟩
                  rcases (isFacet_ind_of_mem_iff hempty hvcirc hvσ).mp hF with
                    ⟨hbot', _⟩ | ⟨τ, hτ, rfl⟩
                  · exact absurd hbot' hbot
                  · rw [hcon_eq, isFacet_iff, PreAbstractSimplicialComplex.mem_ofFacets_iff] at hτ
                    obtain ⟨⟨_, a, hsub⟩, hmax⟩ := hτ
                    have heq : G a = τ := hmax (hG_shell.1 a).1 hsub
                    exact ⟨τ, ⟨a, heq⟩, rfl⟩
              · let i' : Fin m₂ := ⟨i.1, by omega⟩
                let j' : Fin m₂ := ⟨j.1, by omega⟩
                have hi'j' : i' < j' := hij
                obtain ⟨k', y, hk'j', hyGj', hsub_G, heq_G⟩ := hG_shell.2 hi'j'
                let k : Fin L₁.length := ⟨k'.1, by omega⟩
                have hLi : L₁[i] = insert v ((G i').map emb) := hL₁_get i'
                have hLj : L₁[j] = insert v ((G j').map emb) := hL₁_get j'
                have hLk : L₁[k] = insert v ((G k').map emb) := hL₁_get k'
                refine ⟨k, emb y, hk'j', ?_, ?_, ?_⟩
                · rw [hLj]
                  exact Finset.mem_insert_of_mem (Finset.mem_map_of_mem emb hyGj')
                · rw [hLi, hLj, hLk]
                  intro z hz
                  rw [Finset.mem_inter, Finset.mem_insert, Finset.mem_insert] at hz ⊢
                  rcases hz with ⟨rfl | hzi, hzj⟩
                  · exact ⟨Or.inl rfl, Or.inl rfl⟩
                  · rcases hzj with hzv | hzj'
                    · exact ⟨Or.inl hzv, Or.inl hzv⟩
                    · obtain ⟨w, hwi, rfl⟩ := Finset.mem_map.mp hzi
                      obtain ⟨w', hwj, hw'w⟩ := Finset.mem_map.mp hzj'
                      have hw'eq : w' = w := Subtype.ext hw'w
                      have hwin : w ∈ G i' ∩ G j' :=
                        Finset.mem_inter.mpr ⟨hwi, hw'eq ▸ hwj⟩
                      have hwk : w ∈ G k' ∩ G j' := hsub_G hwin
                      exact ⟨Or.inr (Finset.mem_map_of_mem emb (Finset.mem_inter.mp hwk).1),
                        Or.inr hzj'⟩
                · rw [hLk, hLj]
                  ext z
                  simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_erase, Finset.mem_map]
                  constructor
                  · rintro ⟨rfl | ⟨w, hwk, rfl⟩, hzj⟩
                    · exact ⟨fun h ↦ y.2 h.symm, Or.inl rfl⟩
                    · rcases hzj with hzv | ⟨w', hwj, hw'w⟩
                      · exact absurd hzv w.2
                      · have hwin : w ∈ G k' ∩ G j' :=
                          Finset.mem_inter.mpr ⟨hwk, Subtype.ext hw'w ▸ hwj⟩
                        rw [heq_G, Finset.mem_erase] at hwin
                        exact ⟨fun h ↦ hwin.1 (Subtype.ext h), Or.inr ⟨w, hwin.2, rfl⟩⟩
                  · rintro ⟨hzy, rfl | ⟨w, hwj, rfl⟩⟩
                    · exact ⟨Or.inl rfl, Or.inl rfl⟩
                    · have hwin : w ∈ (G j').erase y :=
                        Finset.mem_erase.mpr ⟨fun h ↦ hzy (congrArg Subtype.val h), hwj⟩
                      rw [← heq_G, Finset.mem_inter] at hwin
                      exact ⟨Or.inr ⟨w, hwin.1, rfl⟩, Or.inr ⟨w, hwin.2, rfl⟩⟩
        obtain ⟨L₁, hL₁_v_ind, hL₁_mem_iff, hL₁_shell⟩ := hL₁_exists
        obtain ⟨f_flt, hf_mono, hf_get, hf_pred⟩ := exists_indexMap_filter pred M
        let L := L₁ ++ L₂
        let F : Fin L.length → Finset V := fun i ↦ L[i]
        have hL_mem_iff : ∀ σ : Finset V, σ ∈ L ↔ IsFacet C.ind σ := by
          intro σ
          rw [List.mem_append, hL₁_mem_iff, hL₂_mem_iff]
          by_cases hvσ : v ∈ σ
          · exact ⟨fun h ↦ h.elim And.right (fun h₂ ↦ absurd hvσ h₂.1),
              fun hF ↦ Or.inl ⟨hvσ, hF⟩⟩
          · exact ⟨fun h ↦ h.elim (fun h₁ ↦ absurd h₁.1 hvσ) And.right,
              fun hF ↦ Or.inr ⟨hvσ, hF⟩⟩
        have hofFacets : PreAbstractSimplicialComplex.ofFacets F = C.ind :=
          ofFacets_list_eq_ind_of_mem_iff L hL_mem_iff
        refine ⟨L.length, F, ⟨fun j ↦ ?_, fun i j hij ↦ ?_⟩, hofFacets.symm⟩
        · rw [hofFacets]
          exact (hL_mem_iff (F j)).mp (List.getElem_mem j.2)
        · by_cases hj1 : j.1 < L₁.length
          · have hi1 : i.1 < L₁.length := lt_trans hij hj1
            obtain ⟨k₁, x, hk₁j, hxL, hsub_L, heq_L⟩ :=
              hL₁_shell (i := ⟨i.1, hi1⟩) (j := ⟨j.1, hj1⟩) hij
            let k : Fin L.length := ⟨k₁.1, Nat.lt_of_lt_of_le k₁.2 (by simp [L])⟩
            have hFi : F i = L₁[i.1]'hi1 := List.getElem_append_left hi1
            have hFj : F j = L₁[j.1]'hj1 := List.getElem_append_left hj1
            have hFk : F k = L₁[k₁.1]'k₁.2 := List.getElem_append_left k₁.2
            refine ⟨k, x, hk₁j, ?_, ?_, ?_⟩
            · rw [hFj]; exact hxL
            · rw [hFi, hFj, hFk]; exact hsub_L
            · rw [hFk, hFj]; exact heq_L
          · have hj2 : L₁.length ≤ j.1 := Nat.le_of_not_gt hj1
            have hj2_lt : j.1 - L₁.length < L₂.length := by
              have := j.2
              simp only [L, List.length_append] at this
              omega
            have hFj : F j = L₂[j.1 - L₁.length]'hj2_lt := List.getElem_append_right hj2
            have hFj_mem : F j ∈ L₂ := by
              rw [hFj]
              exact List.getElem_mem hj2_lt
            obtain ⟨hvFj, hFj_facet⟩ := (hL₂_mem_iff (F j)).mp hFj_mem
            have hFj_ins_not : insert v (F j) ∉ C.ind := by
              intro hins
              have heq := hFj_facet.2 hins (Finset.subset_insert v (F j))
              exact hvFj (heq ▸ Finset.mem_insert_self v (F j))
            have extend_to_L₁ : ∀ {τ : Finset V}, τ ⊆ F j → insert v τ ∈ C.ind →
                ∃ k : Fin L.length, k < j ∧ τ ⊆ F k ∧ v ∈ F k := by
              intro τ hτFj hins_τ
              obtain ⟨G₀, hG₀_facet, hG₀_sup⟩ := exists_facet_supset_ind hins_τ
              have hvG₀ : v ∈ G₀ := hG₀_sup (Finset.mem_insert_self v τ)
              have hG₀_L₁ : G₀ ∈ L₁ := (hL₁_mem_iff G₀).mpr ⟨hvG₀, hG₀_facet⟩
              obtain ⟨idx, hidx, rfl⟩ := List.mem_iff_getElem.mp hG₀_L₁
              let k : Fin L.length := ⟨idx, Nat.lt_of_lt_of_le hidx (by simp [L])⟩
              have hFk : F k = L₁[idx]'hidx := List.getElem_append_left hidx
              refine ⟨k, Fin.mk_lt_mk.mpr (lt_of_lt_of_le hidx hj2), ?_, ?_⟩
              · rw [hFk]
                exact (Finset.subset_insert v τ).trans hG₀_sup
              · rw [hFk]
                exact hvG₀
            have step_from_erase : ∀ {x : V}, x ∈ F j → F i ∩ F j ⊆ (F j).erase x →
                insert v ((F j).erase x) ∈ C.ind →
                ∃ (k : Fin L.length) (x' : V), k < j ∧ x' ∈ F j ∧
                  F i ∩ F j ⊆ F k ∩ F j ∧ F k ∩ F j = (F j).erase x' := by
              intro x hxFj hsub_erase hins_erase
              obtain ⟨k, hkj, hsub_Fk, hvFk⟩ :=
                extend_to_L₁ (Finset.erase_subset x (F j)) hins_erase
              have hx_not_Fk : x ∉ F k := by
                intro hxFk
                have hFj_sub_Fk : F j ⊆ F k := by
                  rw [← Finset.insert_erase hxFj]
                  exact Finset.insert_subset hxFk hsub_Fk
                have hFk_ind : F k ∈ C.ind :=
                  ((hL_mem_iff (F k)).mp (List.getElem_mem k.2)).1
                have heq := hFj_facet.2 hFk_ind hFj_sub_Fk
                exact hvFj (heq ▸ hvFk)
              have hinter_eq : F k ∩ F j = (F j).erase x := by
                ext z
                simp only [Finset.mem_inter, Finset.mem_erase]
                exact ⟨fun ⟨hzFk, hzFj⟩ ↦ ⟨fun hzx ↦ hx_not_Fk (hzx ▸ hzFk), hzFj⟩,
                  fun ⟨hzx, hzFj⟩ ↦ ⟨hsub_Fk (Finset.mem_erase.mpr ⟨hzx, hzFj⟩), hzFj⟩⟩
              refine ⟨k, x, hkj, hxFj, ?_, hinter_eq⟩
              rwa [hinter_eq]
            by_cases hi1 : i.1 < L₁.length
            · have hFi : F i = L₁[i.1]'hi1 := List.getElem_append_left hi1
              obtain ⟨hvFi, hFi_ind⟩ := hL₁_v_ind (F i) (by rw [hFi]; exact List.getElem_mem hi1)
              have hex_e₀ : ∃ e₀ ∈ C.circuits, e₀ ⊆ insert v (F j) := by
                rw [Clutter.mem_ind_iff] at hFj_ins_not
                push Not at hFj_ins_not
                exact hFj_ins_not (Finset.insert_nonempty v _)
              obtain ⟨e₀, he₀C, he₀_sub⟩ := hex_e₀
              have hve₀ : v ∈ e₀ := by
                by_contra hve₀
                apply (Clutter.mem_ind_iff.mp hFj_facet.1).2 e₀ he₀C
                intro z hz
                rcases Finset.mem_insert.mp (he₀_sub hz) with rfl | hzFj
                · exact absurd hz hve₀
                · exact hzFj
              have hnot_sub_Fi : ¬(e₀.erase v ⊆ F i) := by
                intro hsub
                apply (Clutter.mem_ind_iff.mp hFi_ind).2 e₀ he₀C
                intro z hz
                by_cases hzv : z = v
                · exact hzv ▸ hvFi
                · exact hsub (Finset.mem_erase.mpr ⟨hzv, hz⟩)
              obtain ⟨x, hxe₀_erase, hxFi⟩ := Finset.not_subset.mp hnot_sub_Fi
              obtain ⟨hxv, hxe₀⟩ := Finset.mem_erase.mp hxe₀_erase
              have hxFj : x ∈ F j := by
                rcases Finset.mem_insert.mp (he₀_sub hxe₀) with h | h
                · exact absurd h hxv
                · exact h
              have hins_erase : insert v ((F j).erase x) ∈ C.ind := by
                rw [Clutter.mem_ind_iff]
                refine ⟨Finset.insert_nonempty v _, fun e heC hesub ↦ ?_⟩
                have he_sub_Fj : e ⊆ insert v (F j) :=
                  hesub.trans (Finset.insert_subset_insert v (Finset.erase_subset x (F j)))
                have hve : v ∈ e := by
                  by_contra hve
                  apply (Clutter.mem_ind_iff.mp hFj_facet.1).2 e heC
                  intro z hz
                  rcases Finset.mem_insert.mp (he_sub_Fj hz) with rfl | hzFj
                  · exact absurd hz hve
                  · exact hzFj
                have he_eq : e = e₀ := by
                  by_contra he_ne
                  obtain ⟨e₃, he₃C, he₃_sub⟩ := hsimpv heC he₀C he_ne hve hve₀
                  apply (Clutter.mem_ind_iff.mp hFj_facet.1).2 e₃ he₃C
                  intro z hz
                  obtain ⟨hzv, hzun⟩ := Finset.mem_erase.mp (he₃_sub hz)
                  rcases Finset.mem_union.mp hzun with hze | hze₀
                  · rcases Finset.mem_insert.mp (he_sub_Fj hze) with rfl | hzFj
                    · exact absurd rfl hzv
                    · exact hzFj
                  · rcases Finset.mem_insert.mp (he₀_sub hze₀) with rfl | hzFj
                    · exact absurd rfl hzv
                    · exact hzFj
                rw [he_eq] at hesub
                rcases Finset.mem_insert.mp (hesub hxe₀) with h | h
                · exact hxv h
                · exact Finset.notMem_erase x (F j) h
              have hsub_erase : F i ∩ F j ⊆ (F j).erase x := by
                intro z hz
                obtain ⟨hzFi, hzFj⟩ := Finset.mem_inter.mp hz
                exact Finset.mem_erase.mpr ⟨fun hzx ↦ hxFi (hzx ▸ hzFi), hzFj⟩
              exact step_from_erase hxFj hsub_erase hins_erase
            · have hi2 : L₁.length ≤ i.1 := Nat.le_of_not_gt hi1
              have hi2_lt : i.1 - L₁.length < L₂.length := by
                have := i.2
                simp only [L, List.length_append] at this
                omega
              let i' : Fin L₂.length := ⟨i.1 - L₁.length, hi2_lt⟩
              let j' : Fin L₂.length := ⟨j.1 - L₁.length, hj2_lt⟩
              have hi'j' : i' < j' := Fin.mk_lt_mk.mpr (by omega)
              have hab : f_flt i' < f_flt j' := hf_mono hi'j'
              let a : Fin m₁ := ⟨(f_flt i').1, hM_len ▸ (f_flt i').2⟩
              let b : Fin m₁ := ⟨(f_flt j').1, hM_len ▸ (f_flt j').2⟩
              have hab' : a < b := hab
              have hFi_eq : F i = (H a).map emb := by
                have h1 : F i = L₂[i'] := List.getElem_append_right hi2
                rw [h1, hf_get i']
                exact hM_get a
              have hFj_eq : F j = (H b).map emb := by
                have h1 : F j = L₂[j'] := List.getElem_append_right hj2
                rw [h1, hf_get j']
                exact hM_get b
              obtain ⟨c, y, hcb, hyHb, hsub_H, heq_H⟩ := hH_shell.2 hab'
              let cM : Fin M.length := ⟨c.1, by omega⟩
              have hcM_lt : cM < f_flt j' := hcb
              have hMc_eq : M[cM] = (H c).map emb := hM_get c
              have hsub_M : F i ∩ F j ⊆ M[cM] ∩ F j := by
                rw [hFi_eq, hFj_eq, hMc_eq]
                intro z hz
                obtain ⟨hzi, hzj⟩ := Finset.mem_inter.mp hz
                obtain ⟨w, hwa, hzw⟩ := Finset.mem_map.mp hzi
                obtain ⟨w', hwb, hzw'⟩ := Finset.mem_map.mp hzj
                have hw'eq : w' = w := Subtype.ext (hzw'.trans hzw.symm)
                have hwin : w ∈ H a ∩ H b := Finset.mem_inter.mpr ⟨hwa, hw'eq ▸ hwb⟩
                have hwc : w ∈ H c ∩ H b := hsub_H hwin
                exact Finset.mem_inter.mpr
                  ⟨hzw ▸ Finset.mem_map_of_mem emb (Finset.mem_inter.mp hwc).1, hzj⟩
              have heq_M : M[cM] ∩ F j = (F j).erase (emb y) := by
                rw [hMc_eq, hFj_eq]
                ext z
                simp only [Finset.mem_inter, Finset.mem_erase, Finset.mem_map]
                constructor
                · rintro ⟨⟨w, hwc, rfl⟩, ⟨w', hwb, hw'w⟩⟩
                  have hw'eq : w' = w := Subtype.ext hw'w
                  have hwin : w ∈ H c ∩ H b := Finset.mem_inter.mpr ⟨hwc, hw'eq ▸ hwb⟩
                  rw [heq_H, Finset.mem_erase] at hwin
                  exact ⟨fun h ↦ hwin.1 (Subtype.ext h), ⟨w, hwin.2, rfl⟩⟩
                · rintro ⟨hzy, ⟨w, hwb, rfl⟩⟩
                  have hwin : w ∈ (H b).erase y :=
                    Finset.mem_erase.mpr ⟨fun h ↦ hzy (congrArg Subtype.val h), hwb⟩
                  rw [← heq_H, Finset.mem_inter] at hwin
                  exact ⟨⟨w, hwin.1, rfl⟩, ⟨w, hwin.2, rfl⟩⟩
              have hxFj : emb y ∈ F j := by
                rw [hFj_eq]
                exact Finset.mem_map_of_mem emb hyHb
              by_cases hpred : pred M[cM] = true
              · obtain ⟨r, hrj', hfr⟩ := hf_pred j' cM hcM_lt hpred
                let k : Fin L.length :=
                  ⟨L₁.length + r.1, by simp only [L, List.length_append]; omega⟩
                have hFk_eq : F k = M[cM] := by
                  have h1 : F k = L₂[r] := by
                    simpa [F, k] using (List.getElem_append_right (Nat.le_add_right L₁.length r.1))
                  rw [h1, hf_get r]
                  exact congrArg (fun idx : Fin M.length ↦ M[idx]) hfr
                have hrj_nat : r.1 < j'.1 := Fin.lt_def.mp hrj'
                dsimp only [j'] at hrj_nat
                refine ⟨k, emb y, Fin.mk_lt_mk.mpr (by omega), hxFj, ?_, ?_⟩
                · rwa [hFk_eq]
                · rwa [hFk_eq]
              · have hins_Mc : insert v M[cM] ∈ C.ind := by
                  by_contra hnot
                  have htrue : pred M[cM] = true := decide_eq_true hnot
                  exact hpred htrue
                have hins_erase : insert v ((F j).erase (emb y)) ∈ C.ind := by
                  have hsub : insert v ((F j).erase (emb y)) ⊆ insert v M[cM] := by
                    rw [← heq_M]
                    exact Finset.insert_subset_insert v Finset.inter_subset_left
                  exact (C.ind.isRelLowerSet_faces hins_Mc).2 hsub (Finset.insert_nonempty v _)
                exact step_from_erase hxFj (heq_M ▸ hsub_M) hins_erase

/-- **Corollary 4.12** (`Interval_ArXiv.tex:681-683`): if `C` is an underclosed clutter on a finite
vertex type, then its independence complex `C.ind` is shellable. -/
theorem Clutter.IsUnderclosed.isNonPureShellable_ind [Finite V] [DecidableEq V] {C : Clutter V}
    (hC : C.IsUnderclosed) : IsNonPureShellable C.ind :=
  @Clutter.IsChordal.isNonPureShellable_ind V (Fintype.ofFinite V) _ C
    (@Clutter.IsUnderclosed.isChordal V (Fintype.ofFinite V) _ C hC)

end WoodroofeShellability

end Papers.arxiv_2606_28610
