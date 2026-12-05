module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matías Azócar Carvajal, Ayush Basu,
   Christian Reiher, Vojtěch Rödl, Giovanne Santos, Mathias Schacht, "Canonical Ramsey theorem
   for graphs with clean intersections", arXiv:2606.16955, https://arxiv.org/abs/2606.16955.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_16955.PicturesBasic

/-!
# Amalgamation of Pictures, Clean Partite Lemmas, Clique Number, and Monochromatic Step

Formalization of picture amalgamation (`Picture.amalg`, `canonical-clean.tex` L3510–3575),
`\label{clm:1503}` (L3638–3656), `\label{lem:pict-cl}` (L3605–3798), `\label{lem:1738}`
(L4022–4171), `amalg_cliqueNum_eq` (L4259–4288), and `amalg_mono_step` (L3893–3915) from
`arXiv:2606.16955`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2606_16955

open SimpleGraph

/-! ### 1. Picture Amalgamation (`Picture.amalg`) -/

section Amalgamation

variable {W V₁ V₂ VP VH : Type*} {F : SimpleGraph W} {B : SimpleGraph V₁} {G : SimpleGraph V₂}
  {ℬ_F : Set (F ↪g B)} {cg : WeakConglomerate F B G ℬ_F}

/-- Vertex type of the amalgamation of `P` with `(H, cong)` over `g`. -/
abbrev AmalgVert (P : Picture cg VP) (g : F ↪g G) (H : PartiteGraph F VH)
    (cong : PartiteConglomerate (P.constituentSys g) H) : Type _ :=
  VH ⊕ Σ (_ : cong.copiesL), { v : VP // P.graph.part v ∉ Set.range g }

/-- Vertex map embedding `P` as the `ι`-th standard copy in `AmalgVert P g H cong`. -/
noncomputable def stdEmbed (P : Picture cg VP) (g : F ↪g G) (H : PartiteGraph F VH)
    (cong : PartiteConglomerate (P.constituentSys g) H) (ι : cong.copiesL) (v : VP) :
    AmalgVert P g H cong := by
  classical
  exact if hv : P.graph.part v ∈ Set.range g then Sum.inl (ι.1 ⟨v, hv⟩) else Sum.inr ⟨ι, ⟨v, hv⟩⟩

section StdEmbedImplicit

variable {P : Picture cg VP} {g : F ↪g G} {H : PartiteGraph F VH}
  {cong : PartiteConglomerate (P.constituentSys g) H}

theorem stdEmbed_of_mem (ι : cong.copiesL) {v : VP} (hv : P.graph.part v ∈ Set.range g) :
    stdEmbed P g H cong ι v = Sum.inl (ι.1 ⟨v, hv⟩) := by
  classical
  dsimp only [stdEmbed]; split_ifs; rfl

theorem stdEmbed_of_notMem (ι : cong.copiesL) {v : VP} (hv : P.graph.part v ∉ Set.range g) :
    stdEmbed P g H cong ι v = Sum.inr ⟨ι, ⟨v, hv⟩⟩ := by
  classical
  dsimp only [stdEmbed]; split_ifs; rfl

private lemma stdEmbed_eq_inl {ι : cong.copiesL} {v : VP} {h : VH}
    (heq : stdEmbed P g H cong ι v = Sum.inl h) :
    ∃ hv : P.graph.part v ∈ Set.range g, ι.1 ⟨v, hv⟩ = h := by
  classical
  by_cases hv : P.graph.part v ∈ Set.range g
  · exact ⟨hv, Sum.inl.inj ((stdEmbed_of_mem ι hv).symm.trans heq)⟩
  · rw [stdEmbed_of_notMem ι hv] at heq; cases heq

private lemma stdEmbed_eq_stdEmbed {ι₁ ι₂ : cong.copiesL} {u v : VP}
    (h : stdEmbed P g H cong ι₁ u = stdEmbed P g H cong ι₂ v) :
    (∃ (hu : P.graph.part u ∈ Set.range g) (hv : P.graph.part v ∈ Set.range g),
      ι₁.1 ⟨u, hu⟩ = ι₂.1 ⟨v, hv⟩) ∨ (ι₁ = ι₂ ∧ u = v) := by
  classical
  by_cases hu : P.graph.part u ∈ Set.range g <;> by_cases hv : P.graph.part v ∈ Set.range g
  · rw [stdEmbed_of_mem ι₁ hu, stdEmbed_of_mem ι₂ hv] at h; exact Or.inl ⟨hu, hv, Sum.inl.inj h⟩
  · rw [stdEmbed_of_mem ι₁ hu, stdEmbed_of_notMem ι₂ hv] at h; cases h
  · rw [stdEmbed_of_notMem ι₁ hu, stdEmbed_of_mem ι₂ hv] at h; cases h
  · rw [stdEmbed_of_notMem ι₁ hu, stdEmbed_of_notMem ι₂ hv] at h
    exact Or.inr (by cases Sum.inr.inj h; exact ⟨rfl, rfl⟩)

/-- Distinct standard copies intersect inside `Sum.inl` on the intersection of `ι₁, ι₂`. -/
theorem stdEmbed_range_inter_ne {ι₁ ι₂ : cong.copiesL} (hne : ι₁ ≠ ι₂) :
    Set.range (stdEmbed P g H cong ι₁) ∩ Set.range (stdEmbed P g H cong ι₂) =
      Sum.inl '' (Set.range ι₁.1 ∩ Set.range ι₂.1) := by
  ext w; constructor
  · rintro ⟨⟨u, rfl⟩, ⟨v, hv⟩⟩
    obtain ⟨hu, hv', heq⟩ := (stdEmbed_eq_stdEmbed hv.symm).resolve_right fun h => hne h.1
    exact ⟨ι₁.1 ⟨u, hu⟩, ⟨⟨⟨u, hu⟩, rfl⟩, ⟨⟨v, hv'⟩, heq.symm⟩⟩, (stdEmbed_of_mem ι₁ hu).symm⟩
  · rintro ⟨h, ⟨⟨u, rfl⟩, ⟨v, hv⟩⟩, rfl⟩
    exact ⟨⟨u.1, stdEmbed_of_mem ι₁ u.2⟩, ⟨v.1, by rw [stdEmbed_of_mem ι₂ v.2, hv]⟩⟩

private lemma stdEmbed_part_eq (ι : cong.copiesL) (v : VP) :
    (match stdEmbed P g H cong ι v with
      | Sum.inl h => g (H.part h) | Sum.inr w => P.graph.part w.2.1) = P.graph.part v := by
  classical
  by_cases hv : P.graph.part v ∈ Set.range g
  · rw [stdEmbed_of_mem ι hv]; dsimp only
    rw [ι.1.part_coe ⟨v, hv⟩, P.constituentGraph_part_spec g ⟨v, hv⟩]
  · rw [stdEmbed_of_notMem ι hv]

end StdEmbedImplicit

theorem stdEmbed_injective (P : Picture cg VP) (g : F ↪g G) (H : PartiteGraph F VH)
    (cong : PartiteConglomerate (P.constituentSys g) H) (ι : cong.copiesL) :
    Function.Injective (stdEmbed P g H cong ι) := fun _ _ huv => by
  rcases stdEmbed_eq_stdEmbed huv with ⟨_, _, heq⟩ | ⟨_, rfl⟩
  · exact congrArg Subtype.val (ι.1.injective heq)
  · rfl

/-- The intersection of a standard copy with `Set.range Sum.inl` is `Sum.inl '' Set.range ι.1`. -/
theorem stdEmbed_range_inter_inl (P : Picture cg VP) (g : F ↪g G) (H : PartiteGraph F VH)
    (cong : PartiteConglomerate (P.constituentSys g) H) (ι : cong.copiesL) :
    Set.range (stdEmbed P g H cong ι) ∩ Set.range Sum.inl = Sum.inl '' Set.range ι.1 := by
  ext w; constructor
  · rintro ⟨⟨v, rfl⟩, ⟨h, hh⟩⟩; obtain ⟨hv, rfl⟩ := stdEmbed_eq_inl hh.symm
    exact ⟨ι.1 ⟨v, hv⟩, ⟨⟨v, hv⟩, rfl⟩, (stdEmbed_of_mem ι hv).symm⟩
  · rintro ⟨h, ⟨⟨v, hv⟩, rfl⟩, rfl⟩; exact ⟨⟨v, stdEmbed_of_mem ι hv⟩, ⟨ι.1 ⟨v, hv⟩, rfl⟩⟩

/-- Underlying `G`-partite graph of the amalgamation of `P` and `(H, cong)` over `g`. -/
noncomputable def amalgGraph (P : Picture cg VP) (g : F ↪g G) (H : PartiteGraph F VH)
    (cong : PartiteConglomerate (P.constituentSys g) H) :
    PartiteGraph G (AmalgVert P g H cong) where
  graph :=
    { Adj := fun u v =>
        (∃ h₁ h₂, u = Sum.inl h₁ ∧ v = Sum.inl h₂ ∧ H.graph.Adj h₁ h₂) ∨
        (∃ ι a b, u = stdEmbed P g H cong ι a ∧ v = stdEmbed P g H cong ι b ∧
          P.graph.graph.Adj a b)
      symm := ⟨fun _ _ => by
        rintro (⟨h₁, h₂, rfl, rfl, hadj⟩ | ⟨ι, a, b, rfl, rfl, hadj⟩)
        · exact Or.inl ⟨h₂, h₁, rfl, rfl, hadj.symm⟩
        · exact Or.inr ⟨ι, b, a, rfl, rfl, hadj.symm⟩⟩
      loopless := ⟨fun _ => by
        rintro (⟨h₁, h₂, hu, hv, hadj⟩ | ⟨ι, a, b, hu, hv, hadj⟩)
        · exact H.graph.irrefl ((Sum.inl.inj (hu.symm.trans hv)) ▸ hadj)
        · exact P.graph.graph.irrefl
            (stdEmbed_injective P g H cong ι (hu.symm.trans hv) ▸ hadj)⟩ }
  part := fun | Sum.inl h => g (H.part h) | Sum.inr w => P.graph.part w.2.1
  map_adj := by
    rintro u v (⟨h₁, h₂, rfl, rfl, hadj⟩ | ⟨ι, a, b, rfl, rfl, hadj⟩)
    · exact g.map_adj_iff.mpr (H.map_adj hadj)
    · change G.Adj
        (match stdEmbed P g H cong ι a with
          | Sum.inl h => g (H.part h) | Sum.inr w => P.graph.part w.2.1)
        (match stdEmbed P g H cong ι b with
          | Sum.inl h => g (H.part h) | Sum.inr w => P.graph.part w.2.1)
      rw [stdEmbed_part_eq ι a, stdEmbed_part_eq ι b]; exact P.graph.map_adj hadj

@[simp] theorem amalgGraph_adj_stdEmbed_iff {P : Picture cg VP} {g : F ↪g G}
    {H : PartiteGraph F VH} {cong : PartiteConglomerate (P.constituentSys g) H}
    (ι : cong.copiesL) (a b : VP) :
    (amalgGraph P g H cong).graph.Adj (stdEmbed P g H cong ι a) (stdEmbed P g H cong ι b) ↔
      P.graph.graph.Adj a b := by
  refine ⟨?_, fun hadj => Or.inr ⟨ι, a, b, rfl, rfl, hadj⟩⟩
  rintro (⟨h₁, h₂, hu, hv, hadj⟩ | ⟨ι', a', b', hu, hv, hadj⟩)
  · obtain ⟨_, rfl⟩ := stdEmbed_eq_inl hu; obtain ⟨_, rfl⟩ := stdEmbed_eq_inl hv
    exact ι.1.map_adj_iff.mp hadj
  · by_cases hι : ι = ι'
    · subst hι
      exact stdEmbed_injective P g H cong ι hu ▸ stdEmbed_injective P g H cong ι hv ▸ hadj
    · obtain ⟨ha, _, heqa⟩ := (stdEmbed_eq_stdEmbed hu).resolve_right fun h => hι h.1
      obtain ⟨hb, _, heqb⟩ := (stdEmbed_eq_stdEmbed hv).resolve_right fun h => hι h.1
      have hadjH : H.graph.Adj (ι.1 ⟨a, ha⟩) (ι.1 ⟨b, hb⟩) := by
        rw [heqa, heqb]; exact ι'.1.map_adj_iff.mpr hadj
      exact ι.1.map_adj_iff.mp hadjH

@[simp] theorem amalgGraph_adj_inl_iff {P : Picture cg VP} {g : F ↪g G} {H : PartiteGraph F VH}
    {cong : PartiteConglomerate (P.constituentSys g) H} (h₁ h₂ : VH) :
    (amalgGraph P g H cong).graph.Adj (Sum.inl h₁) (Sum.inl h₂) ↔ H.graph.Adj h₁ h₂ := by
  refine ⟨?_, fun hadj => Or.inl ⟨h₁, h₂, rfl, rfl, hadj⟩⟩
  rintro (⟨h₁', h₂', hu, hv, hadj⟩ | ⟨ι, a, b, hu, hv, hadj⟩)
  · exact Sum.inl.inj hu ▸ Sum.inl.inj hv ▸ hadj
  · obtain ⟨_, rfl⟩ := stdEmbed_eq_inl hu.symm; obtain ⟨_, rfl⟩ := stdEmbed_eq_inl hv.symm
    exact ι.1.map_adj_iff.mpr hadj

section BasicAmalgAPI

variable (P : Picture cg VP) (g : F ↪g G) (H : PartiteGraph F VH)
  (cong : PartiteConglomerate (P.constituentSys g) H)

theorem amalgGraph_adj (u v : AmalgVert P g H cong) :
    (amalgGraph P g H cong).graph.Adj u v ↔
      (∃ h₁ h₂, u = Sum.inl h₁ ∧ v = Sum.inl h₂ ∧ H.graph.Adj h₁ h₂) ∨
      (∃ ι a b, u = stdEmbed P g H cong ι a ∧ v = stdEmbed P g H cong ι b ∧
        P.graph.graph.Adj a b) := Iff.rfl

@[simp] theorem amalgGraph_part_inl (h : VH) :
    (amalgGraph P g H cong).part (Sum.inl h) = g (H.part h) := rfl

@[simp] theorem amalgGraph_part_inr
    (w : Σ (_ : cong.copiesL), { v : VP // P.graph.part v ∉ Set.range g }) :
    (amalgGraph P g H cong).part (Sum.inr w) = P.graph.part w.2.1 := rfl

@[simp] theorem amalgGraph_part_stdEmbed (ι : cong.copiesL) (v : VP) :
    (amalgGraph P g H cong).part (stdEmbed P g H cong ι v) = P.graph.part v :=
  stdEmbed_part_eq ι v

/-- Induced graph embedding of the `ι`-th standard copy of `P` into `amalgGraph`. -/
noncomputable def stdEmb (ι : cong.copiesL) : P.graph.graph ↪g (amalgGraph P g H cong).graph where
  toFun := stdEmbed P g H cong ι; inj' := stdEmbed_injective P g H cong ι
  map_rel_iff' := amalgGraph_adj_stdEmbed_iff ι _ _

@[simp] theorem stdEmb_apply (ι : cong.copiesL) (v : VP) :
    stdEmb P g H cong ι v = stdEmbed P g H cong ι v := rfl

/-- Induced graph embedding of `H.graph` into `amalgGraph` via `Sum.inl`. -/
noncomputable def inlEmb : H.graph ↪g (amalgGraph P g H cong).graph where
  toFun := Sum.inl; inj' := Sum.inl_injective; map_rel_iff' := amalgGraph_adj_inl_iff _ _

@[simp] theorem inlEmb_apply (h : VH) : inlEmb P g H cong h = Sum.inl h := rfl

/-- Push `k : PartiteFCopy F H` into `(P.amalg g hg hru H cong).graph.graph` via `Sum.inl`. -/
noncomputable def inlCopyF (k : PartiteFCopy F H) : F ↪g (amalgGraph P g H cong).graph :=
  (inlEmb P g H cong).comp k.toEmbedding

@[simp] theorem inlCopyF_apply (k : PartiteFCopy F H) (x : W) :
    inlCopyF P g H cong k x = Sum.inl (k x) := rfl

end BasicAmalgAPI

private lemma range_eq_of_subset_of_injective {α β : Type*} [Finite α] {f₁ f₂ : α → β}
    (hf₁ : Function.Injective f₁) (hf₂ : Function.Injective f₂)
    (hsub : Set.range f₁ ⊆ Set.range f₂) : Set.range f₁ = Set.range f₂ := by
  classical
  have : Fintype α := .ofFinite α
  have hfin : Finset.univ.image f₁ = Finset.univ.image f₂ :=
    Finset.eq_of_subset_of_card_le (Finset.image_subset_iff.mpr fun x _ =>
      let ⟨z, hz⟩ := hsub ⟨x, rfl⟩; Finset.mem_image.mpr ⟨z, Finset.mem_univ z, hz⟩)
      (by rw [Finset.card_image_of_injective _ hf₁, Finset.card_image_of_injective _ hf₂])
  simpa [Finset.coe_image, Finset.coe_univ] using congrArg (SetLike.coe : Finset β → Set β) hfin

private lemma amalg_proj_eq_of_std_eq {P : Picture cg VP} {g : F ↪g G} {H : PartiteGraph F VH}
    {cong : PartiteConglomerate (P.constituentSys g) H} [Finite W]
    (hg : g ∈ cg.copiesF) (hru : Set.InjOn (fun h : F ↪g G => Set.range h) cg.copiesF)
    {ι₁ ι₂ : cong.copiesL} (hne : ι₁ ≠ ι₂) {f₁ f₂ : F ↪g P.graph.graph} (hf₂ : f₂ ∈ P.copiesF)
    (heq : (stdEmb P g H cong ι₁).comp f₁ = (stdEmb P g H cong ι₂).comp f₂) :
    (∀ x : W, P.graph.part (f₁ x) = g x) ∧ (∀ x : W, P.graph.part (f₂ x) = g x) := by
  have hmem : ∀ x : W,
      ∃ (h1 : P.graph.part (f₁ x) ∈ Set.range g) (h2 : P.graph.part (f₂ x) ∈ Set.range g),
        ι₁.1 ⟨f₁ x, h1⟩ = ι₂.1 ⟨f₂ x, h2⟩ := fun x =>
    (stdEmbed_eq_stdEmbed (DFunLike.congr_fun heq x)).resolve_right fun h => hne h.1
  have hproj_eq : P.projF f₂ hf₂ = g := hru (P.projF_mem_copies f₂ hf₂) hg
    (range_eq_of_subset_of_injective (P.projF f₂ hf₂).injective g.injective
      fun _ ⟨x, hx⟩ => hx ▸ by rw [P.projF_apply]; exact (hmem x).2.1)
  refine ⟨fun x => ?_, fun x => ?_⟩
  · obtain ⟨h1, h2, heqx⟩ := hmem x
    have hgpart := congrArg (fun h => g (H.part h)) heqx
    rwa [ι₁.1.part_coe, ι₂.1.part_coe, P.constituentGraph_part_spec g ⟨f₁ x, h1⟩,
      P.constituentGraph_part_spec g ⟨f₂ x, h2⟩, ← P.projF_apply f₂ hf₂ x, hproj_eq] at hgpart
  · rw [← P.projF_apply f₂ hf₂ x, hproj_eq]

/-- The amalgamation `P ∘ (H, cong)` of a picture `P` over `cg` with a partite
`(P.constituentSys g)`-conglomerate `(H, cong)` over `g ∈ cg.copiesF`. -/
noncomputable def Picture.amalg (P : Picture cg VP) (g : F ↪g G) (hg : g ∈ cg.copiesF)
    [Finite W] (hru : Set.InjOn (fun h : F ↪g G => Set.range h) cg.copiesF)
    (H : PartiteGraph F VH) (cong : PartiteConglomerate (P.constituentSys g) H) :
    Picture cg (AmalgVert P g H cong) where
  graph := amalgGraph P g H cong
  copiesF :=
    { k : F ↪g (amalgGraph P g H cong).graph |
      (∃ (ι : cong.copiesL) (f : F ↪g P.graph.graph),
        f ∈ P.copiesF ∧ (stdEmb P g H cong ι).comp f = k) ∨
      (∃ k₀ ∈ cong.copiesF, (inlEmb P g H cong).comp k₀.toEmbedding = k) }
  copiesB :=
    { j : B ↪g (amalgGraph P g H cong).graph |
      ∃ (ι : cong.copiesL) (j₀ : B ↪g P.graph.graph),
        j₀ ∈ P.copiesB ∧ (stdEmb P g H cong ι).comp j₀ = j }
  isInducedSubsystem := by
    rintro _ ⟨ι, j₀, hj₀, rfl⟩ f
    refine ⟨?_, fun hf => Or.inl ⟨ι, j₀.comp f, (P.isInducedSubsystem j₀ hj₀ f).mpr hf, rfl⟩⟩
    rintro (⟨ι', f', hf', heq⟩ | ⟨k₀, hk₀, heq⟩)
    · have heq' : (stdEmb P g H cong ι).comp (j₀.comp f) = (stdEmb P g H cong ι').comp f' :=
        DFunLike.ext _ _ fun x => (DFunLike.congr_fun heq x).symm
      by_cases hι : ι = ι'
      · subst hι
        have hfeq : j₀.comp f = f' :=
          DFunLike.ext _ _ fun x => (stdEmb P g H cong ι).injective (DFunLike.congr_fun heq' x)
        exact (P.isInducedSubsystem j₀ hj₀ f).mp (hfeq ▸ hf')
      · obtain ⟨hp1, hp2⟩ := amalg_proj_eq_of_std_eq hg hru hι hf' heq'
        let c₁ := P.toConstituentFCopy g (j₀.comp f) hp1
        let c₂ := P.toConstituentFCopy g f' hp2
        have hce : ι.1.compFCopy c₁ = ι'.1.compFCopy c₂ := PartiteFCopy.ext fun x =>
          ((stdEmbed_eq_stdEmbed (DFunLike.congr_fun heq' x)).resolve_right fun h => hι h.1).2.2
        exact (P.isInducedSubsystem j₀ hj₀ f).mp ((P.toConstituentFCopy_mem_iff g _ hp1).mp
          ((cong.isInducedSubsystem ι.1 ι.2 c₁).mp
            (hce ▸ (cong.isInducedSubsystem ι'.1 ι'.2 c₂).mpr
              ((P.toConstituentFCopy_mem_iff g f' hp2).mpr hf'))))
    · have hinl : ∀ x : W, ∃ hv : P.graph.part (j₀ (f x)) ∈ Set.range g,
          ι.1 ⟨j₀ (f x), hv⟩ = k₀ x := fun x => stdEmbed_eq_inl (DFunLike.congr_fun heq x).symm
      have hp : ∀ x : W, P.graph.part (j₀ (f x)) = g x := fun x => by
        have h' := congrArg (fun h => g (H.part h)) (hinl x).2
        rwa [ι.1.part_coe, k₀.part_coe, P.constituentGraph_part_spec g ⟨j₀ (f x), (hinl x).1⟩]
          at h'
      let c := P.toConstituentFCopy g (j₀.comp f) hp
      have hce : ι.1.compFCopy c = k₀ := PartiteFCopy.ext fun x => (hinl x).2
      exact (P.isInducedSubsystem j₀ hj₀ f).mp ((P.toConstituentFCopy_mem_iff g _ hp).mp
        ((cong.isInducedSubsystem ι.1 ι.2 c).mp (hce.symm ▸ hk₀)))
  projF_mem := by
    rintro k (⟨ι, f, hf, rfl⟩ | ⟨k₀, hk₀, rfl⟩)
    · obtain ⟨g', hg', hfg'⟩ := P.projF_mem f hf
      exact ⟨g', hg', fun x => (amalgGraph_part_stdEmbed P g H cong ι (f x)).trans (hfg' x)⟩
    · exact ⟨g, hg, fun x => by simp⟩
  projB_mem := by
    rintro j ⟨ι, j₀, hj₀, rfl⟩; obtain ⟨j', hj', hjj'⟩ := P.projB_mem j₀ hj₀
    exact ⟨j', hj', fun v => (amalgGraph_part_stdEmbed P g H cong ι (j₀ v)).trans (hjj' v)⟩

section AmalgPictureAPI

variable (P : Picture cg VP) (g : F ↪g G) (hg : g ∈ cg.copiesF) [Finite W]
  (hru : Set.InjOn (fun h : F ↪g G => Set.range h) cg.copiesF)
  (H : PartiteGraph F VH) (cong : PartiteConglomerate (P.constituentSys g) H)

@[simp] theorem amalg_graph : (P.amalg g hg hru H cong).graph = amalgGraph P g H cong := rfl

@[simp] theorem amalg_copiesF :
    (P.amalg g hg hru H cong).copiesF =
      { k : F ↪g (amalgGraph P g H cong).graph |
        (∃ (ι : cong.copiesL) (f : F ↪g P.graph.graph),
          f ∈ P.copiesF ∧ (stdEmb P g H cong ι).comp f = k) ∨
        (∃ k₀ ∈ cong.copiesF, (inlEmb P g H cong).comp k₀.toEmbedding = k) } := rfl

@[simp] theorem amalg_copiesB :
    (P.amalg g hg hru H cong).copiesB =
      { j : B ↪g (amalgGraph P g H cong).graph |
        ∃ (ι : cong.copiesL) (j₀ : B ↪g P.graph.graph),
          j₀ ∈ P.copiesB ∧ (stdEmb P g H cong ι).comp j₀ = j } := rfl

/-- The `ι`-th standard copy of `P` inside `P.amalg g hg hru H cong`. -/
noncomputable def stdCopy (ι : cong.copiesL) : PictureCopy P (P.amalg g hg hru H cong) where
  toPartiteEmbedding :=
    { toEmbedding := stdEmb P g H cong ι, part_comp := amalgGraph_part_stdEmbed P g H cong ι }
  mapF := fun f hf => Or.inl ⟨ι, f, hf, rfl⟩
  mapB := fun j hj => ⟨ι, j, hj, rfl⟩

@[simp] theorem stdCopy_apply (ι : cong.copiesL) (v : VP) :
    stdCopy P g hg hru H cong ι v = stdEmbed P g H cong ι v := rfl

@[simp] theorem stdCopy_toEmbedding (ι : cong.copiesL) :
    (stdCopy P g hg hru H cong ι).toEmbedding = stdEmb P g H cong ι := rfl

/-- Every copy `k ∈ cong.copiesF` embeds into `(P.amalg g hg hru H cong).copiesF`. -/
theorem inlCopyF_mem (k : PartiteFCopy F H) (hk : k ∈ cong.copiesF) :
    inlCopyF P g H cong k ∈ (P.amalg g hg hru H cong).copiesF := Or.inr ⟨k, hk, rfl⟩

/-- Every copy pushed via `inlCopyF` projects onto `g` in `P.amalg`. -/
theorem amalg_projF_inl_eq (k : PartiteFCopy F H) (hk : k ∈ cong.copiesF) :
    (P.amalg g hg hru H cong).projF (inlCopyF P g H cong k)
      (inlCopyF_mem P g hg hru H cong k hk) = g :=
  (P.amalg g hg hru H cong).projF_eq_of_part _ fun x => by
    change (amalgGraph P g H cong).part (Sum.inl (k x)) = g x; simp

/-- A copy `k ∈ (P.amalg g hg hru H cong).copiesF` projects onto `g` iff it arises from `inlCopyF`
for some `k₀ ∈ cong.copiesF`. -/
theorem amalg_projF_eq_iff (k : F ↪g (P.amalg g hg hru H cong).graph.graph)
    (hk : k ∈ (P.amalg g hg hru H cong).copiesF) :
    (P.amalg g hg hru H cong).projF k hk = g ↔
      ∃ k₀ ∈ cong.copiesF, inlCopyF P g H cong k₀ = k := by
  refine ⟨fun hproj => ?_, fun ⟨k₀, hk₀, h⟩ => h ▸ amalg_projF_inl_eq P g hg hru H cong k₀ hk₀⟩
  have hkpart : ∀ x : W, (P.amalg g hg hru H cong).graph.part (k x) = g x := fun x => by
    have hx := DFunLike.congr_fun hproj x; rwa [Picture.projF_apply] at hx
  rcases hk with ⟨ι, f, hf, rfl⟩ | ⟨k₀, hk₀, rfl⟩
  · have hfg : ∀ x : W, P.graph.part (f x) = g x := fun x => by
      have hx := hkpart x
      change (amalgGraph P g H cong).part (stdEmbed P g H cong ι (f x)) = g x at hx
      rwa [amalgGraph_part_stdEmbed] at hx
    let c := P.toConstituentFCopy g f hfg
    refine ⟨ι.1.compFCopy c, (cong.isInducedSubsystem ι.1 ι.2 c).mpr
      ((P.toConstituentFCopy_mem_iff g f hfg).mpr hf), DFunLike.ext _ _ fun x => ?_⟩
    have hx : P.graph.part (f x) ∈ Set.range g := ⟨x, (hfg x).symm⟩
    exact (stdEmbed_of_mem ι hx).symm
  · exact ⟨k₀, hk₀, rfl⟩

/-- A copy `k ∈ (P.amalg g hg hru H cong).copiesF` has its projection range contained in
`Set.range g` iff it arises from `inlCopyF` for some `k₀ ∈ cong.copiesF`. -/
theorem amalg_projF_range_subset_iff (k : F ↪g (P.amalg g hg hru H cong).graph.graph)
    (hk : k ∈ (P.amalg g hg hru H cong).copiesF) :
    Set.range ((P.amalg g hg hru H cong).projF k hk) ⊆ Set.range g ↔
      ∃ k₀ ∈ cong.copiesF, inlCopyF P g H cong k₀ = k :=
  ⟨fun hsub => (amalg_projF_eq_iff P g hg hru H cong k hk).mp <|
    hru ((P.amalg g hg hru H cong).projF_mem_copies k hk) hg
      (range_eq_of_subset_of_injective
        ((P.amalg g hg hru H cong).projF k hk).injective g.injective hsub),
   fun ⟨k₀, hk₀, h⟩ => h ▸ by rw [amalg_projF_inl_eq P g hg hru H cong k₀ hk₀]⟩

end AmalgPictureAPI

end Amalgamation

/-! ### 2. Projection Clean-Intersection Helper -/

section ProjectionClean

private lemma hasCleanIntersection_of_inter_subset {V : Type*} {H : SimpleGraph V}
    {S₁ S₂ T₁ T₂ : Set V} (hsub : S₁ ∩ S₂ ⊆ T₁ ∩ T₂) (h : HasCleanIntersection H T₁ T₂) :
    HasCleanIntersection H S₁ S₂ := by
  have h1 := (h.mono_left (hsub.trans Set.inter_subset_left)).mono_right
    (hsub.trans Set.inter_subset_right)
  rw [hasCleanIntersection_iff, Set.inter_self] at h1; exact hasCleanIntersection_iff.mpr h1

/-- Projection clean-intersection claim. -/
theorem hasCleanIntersection_of_part_clean {VZ V₂ VS : Type*} {GZ : SimpleGraph VZ}
    {G : SimpleGraph V₂} (PS : PartiteGraph G VS) (Z : GZ ↪g PS.graph)
    {S_G : Set V₂} {S₂ : Set VS} (hinj : Set.InjOn PS.part (Set.range Z))
    (hadj : ∀ a b : VZ, G.Adj (PS.part (Z a)) (PS.part (Z b)) → PS.graph.Adj (Z a) (Z b))
    (hclean : HasCleanIntersection G (PS.part '' Set.range Z) S_G)
    (hsub : S₂ ⊆ { v : VS | PS.part v ∈ S_G }) :
    HasCleanIntersection PS.graph (Set.range Z) S₂ := by
  classical
  have him_sub : PS.part '' (Set.range Z ∩ S₂) ⊆ (PS.part '' Set.range Z) ∩ S_G :=
    fun _ ⟨v, ⟨hvZ, hvS⟩, hv⟩ => hv ▸ ⟨⟨v, hvZ, rfl⟩, hsub hvS⟩
  rcases hclean with hs | ⟨u', v', huv', heq⟩
  · exact Or.inl fun x hx y hy =>
      hinj hx.1 hy.1 (hs (him_sub ⟨x, hx, rfl⟩) (him_sub ⟨y, hy, rfl⟩))
  · have hsub_pair : PS.part '' (Set.range Z ∩ S₂) ⊆ ({u', v'} : Set V₂) := heq ▸ him_sub
    by_cases hu : ∃ a ∈ Set.range Z ∩ S₂, PS.part a = u'
    · by_cases hv : ∃ b ∈ Set.range Z ∩ S₂, PS.part b = v'
      · obtain ⟨_, ⟨⟨xa, rfl⟩, hxa⟩, rfl⟩ := hu; obtain ⟨_, ⟨⟨xb, rfl⟩, hxb⟩, rfl⟩ := hv
        refine Or.inr ⟨Z xa, Z xb, hadj xa xb huv', Set.Subset.antisymm (fun z hz => ?_) ?_⟩
        · rcases hsub_pair ⟨z, hz, rfl⟩ with hza | hzb
          · exact Or.inl (hinj hz.1 ⟨xa, rfl⟩ hza)
          · exact Or.inr (hinj hz.1 ⟨xb, rfl⟩ hzb)
        · rintro z (rfl | rfl) <;> exact ⟨⟨_, rfl⟩, by assumption⟩
      · exact Or.inl fun x hx y hy => hinj hx.1 hy.1
          (((hsub_pair ⟨x, hx, rfl⟩).resolve_right fun h => hv ⟨x, hx, h⟩).trans
            ((hsub_pair ⟨y, hy, rfl⟩).resolve_right fun h => hv ⟨y, hy, h⟩).symm)
    · exact Or.inl fun x hx y hy => hinj hx.1 hy.1
        (((hsub_pair ⟨x, hx, rfl⟩).resolve_left fun h => hu ⟨x, hx, h⟩).trans
          ((hsub_pair ⟨y, hy, rfl⟩).resolve_left fun h => hu ⟨y, hy, h⟩).symm)

private lemma amalg_constituent_clean_inter_aux {V₂ VZ VS : Type*} {GZ : SimpleGraph VZ}
    {G : SimpleGraph V₂} (PS : PartiteGraph G VS) (Z : GZ ↪g PS.graph) (pZ : GZ ↪g G)
    (hp : ∀ x : VZ, PS.part (Z x) = pZ x) {S' : Set V₂} {S₂ : Set VS}
    (hclean : HasCleanIntersection G (Set.range pZ) S')
    (hsub : S₂ ⊆ { v : VS | PS.part v ∈ S' }) :
    HasCleanIntersection PS.graph (Set.range Z) S₂ := by
  refine hasCleanIntersection_of_part_clean PS Z ?_ ?_ ?_ hsub
  · rintro _ ⟨x, rfl⟩ _ ⟨y, rfl⟩ hxy; rw [hp x, hp y] at hxy; exact congrArg Z (pZ.injective hxy)
  · intro a b hab; rw [hp a, hp b] at hab; exact Z.map_adj_iff.mpr (pZ.map_adj_iff.mp hab)
  · have him : PS.part '' Set.range Z = Set.range pZ := by ext z; simp [hp]
    simpa [him] using hclean

section ConstituentClean

variable {W V₁ V₂ VP VH : Type*} {F : SimpleGraph W} {B : SimpleGraph V₁} {G : SimpleGraph V₂}
  {ℬ_F : Set (F ↪g B)} {cg : WeakConglomerate F B G ℬ_F}
  (P : Picture cg VP) (g : F ↪g G) (hg : g ∈ cg.copiesF) [Finite W]
  (hru : Set.InjOn (fun h : F ↪g G => Set.range h) cg.copiesF)
  (H : PartiteGraph F VH) (cong : PartiteConglomerate (P.constituentSys g) H)

/-- Specialization of `\label{clm:1503}` for `k ∈ (P.amalg g hg hru H cong).copiesF`. -/
theorem amalg_constituent_clean_inter_F {k : F ↪g (P.amalg g hg hru H cong).graph.graph}
    (hk : k ∈ (P.amalg g hg hru H cong).copiesF) {f' : F ↪g G}
    {S₂ : Set (AmalgVert P g H cong)}
    (hclean : HasCleanIntersection G (Set.range ((P.amalg g hg hru H cong).projF k hk))
      (Set.range f'))
    (hsub : S₂ ⊆ { v | (P.amalg g hg hru H cong).graph.part v ∈ Set.range f' }) :
    HasCleanIntersection (P.amalg g hg hru H cong).graph.graph (Set.range k) S₂ :=
  amalg_constituent_clean_inter_aux _ k _
    (fun x => ((P.amalg g hg hru H cong).projF_apply k hk x).symm) hclean hsub

/-- Specialization of `\label{clm:1503}` for `j ∈ (P.amalg g hg hru H cong).copiesB`. -/
theorem amalg_constituent_clean_inter_B {j : B ↪g (P.amalg g hg hru H cong).graph.graph}
    (hj : j ∈ (P.amalg g hg hru H cong).copiesB) {f' : F ↪g G}
    {S₂ : Set (AmalgVert P g H cong)}
    (hclean : HasCleanIntersection G (Set.range ((P.amalg g hg hru H cong).projB j hj))
      (Set.range f'))
    (hsub : S₂ ⊆ { v | (P.amalg g hg hru H cong).graph.part v ∈ Set.range f' }) :
    HasCleanIntersection (P.amalg g hg hru H cong).graph.graph (Set.range j) S₂ :=
  amalg_constituent_clean_inter_aux _ j _
    (fun v => ((P.amalg g hg hru H cong).projB_apply j hj v).symm) hclean hsub

end ConstituentClean

end ProjectionClean

/-! ### 3. Clean Partite & Conglomerate Lemmas -/

section CleanLemmas

variable {W V₁ V₂ VP VH : Type*} {F : SimpleGraph W} {B : SimpleGraph V₁} {G : SimpleGraph V₂}
  {ℬ_F : Set (F ↪g B)} {cg : WeakConglomerate F B G ℬ_F}

section CleanHelpers

variable {P : Picture cg VP} {g : F ↪g G} {H : PartiteGraph F VH}
  {cong : PartiteConglomerate (P.constituentSys g) H}

private lemma range_comp_emb {U₁ U₂ U₃ : Type*} {G₁ : SimpleGraph U₁} {G₂ : SimpleGraph U₂}
    {G₃ : SimpleGraph U₃} (e : G₂ ↪g G₃) (f : G₁ ↪g G₂) :
    Set.range (e.comp f) = e '' Set.range f := by ext v; simp

private lemma stdEmb_inter_sub_inl {U₁ U₂ : Type*} {G₁ : SimpleGraph U₁} {G₂ : SimpleGraph U₂}
    {ι₁ ι₂ : cong.copiesL} (hne : ι₁ ≠ ι₂) (e₁ : G₁ ↪g P.graph.graph)
    (e₂ : G₂ ↪g P.graph.graph) :
    Set.range ((stdEmb P g H cong ι₁).comp e₁) ∩ Set.range ((stdEmb P g H cong ι₂).comp e₂) ⊆
      Sum.inl '' (Set.range ι₁.1 ∩ Set.range ι₂.1) := fun _ ⟨⟨a, ha⟩, ⟨b, hb⟩⟩ => by
  rw [← stdEmbed_range_inter_ne hne]; exact ⟨⟨e₁ a, ha⟩, ⟨e₂ b, hb⟩⟩

private lemma inlCopyF_compFCopy_eq (ι : cong.copiesL)
    (c : PartiteFCopy F (P.constituentGraph g)) :
    inlCopyF P g H cong (ι.1.compFCopy c) =
      (stdEmb P g H cong ι).comp (P.fromConstituentFCopy g c) :=
  DFunLike.ext _ _ fun x => (stdEmbed_of_mem ι (c x).2).symm

private lemma clean_comp_inl {k₁ k₂ : PartiteFCopy F H}
    (h : HasCleanIntersection H.graph (Set.range k₁) (Set.range k₂)) :
    HasCleanIntersection (amalgGraph P g H cong).graph
      (Set.range (inlCopyF P g H cong k₁)) (Set.range (inlCopyF P g H cong k₂)) := by
  simp only [inlCopyF, range_comp_emb, PartiteFCopy.coe_toEmbedding]
  exact (hasCleanIntersection_image_iff (inlEmb P g H cong)).mpr h

private lemma clean_comp_std (ι : cong.copiesL) {U₁ U₂ : Type*} {G₁ : SimpleGraph U₁}
    {G₂ : SimpleGraph U₂} {e₁ : G₁ ↪g P.graph.graph} {e₂ : G₂ ↪g P.graph.graph}
    (h : HasCleanIntersection P.graph.graph (Set.range e₁) (Set.range e₂)) :
    HasCleanIntersection (amalgGraph P g H cong).graph
      (Set.range ((stdEmb P g H cong ι).comp e₁))
      (Set.range ((stdEmb P g H cong ι).comp e₂)) := by
  rw [range_comp_emb, range_comp_emb]
  exact (hasCleanIntersection_image_iff (stdEmb P g H cong ι)).mpr h

private lemma not_comp_of_stdEmb {ι : cong.copiesL} {j₀ : B ↪g P.graph.graph}
    {f₀ : F ↪g P.graph.graph} {rhs : F ↪g (amalgGraph P g H cong).graph}
    (hnot : ¬ ∃ f ∈ ℬ_F, ((stdEmb P g H cong ι).comp j₀).comp f = rhs)
    (hrhs : (stdEmb P g H cong ι).comp f₀ = rhs) : ¬ ∃ f ∈ ℬ_F, j₀.comp f = f₀ :=
  fun ⟨f, hf, heq⟩ => hnot ⟨f, hf, hrhs ▸ (congrArg (stdEmb P g H cong ι).comp heq :
    ((stdEmb P g H cong ι).comp j₀).comp f = (stdEmb P g H cong ι).comp f₀)⟩

private lemma stdEmb_projB_mem_cong (ι : cong.copiesL) {j₀ : B ↪g P.graph.graph}
    (hj₀ : j₀ ∈ P.copiesB) {f : F ↪g B} (hf : f ∈ ℬ_F) (hpf : (P.projB j₀ hj₀).comp f = g) :
    ∃ k ∈ cong.copiesF, inlCopyF P g H cong k = ((stdEmb P g H cong ι).comp j₀).comp f := by
  have hp : ∀ x : W, P.graph.part (j₀ (f x)) = g x := fun x => by
    have hx := DFunLike.congr_fun hpf x; change P.projB j₀ hj₀ (f x) = g x at hx
    rwa [P.projB_apply] at hx
  let c := P.toConstituentFCopy g (j₀.comp f) hp
  refine ⟨ι.1.compFCopy c, (cong.isInducedSubsystem ι.1 ι.2 c).mpr
    ((P.toConstituentFCopy_mem_iff g _ hp).mpr ((P.isInducedSubsystem j₀ hj₀ f).mpr hf)),
    by rw [inlCopyF_compFCopy_eq]; rfl⟩

private lemma stdEmb_projB_mem_range_comp (ι : cong.copiesL) {j₀ : B ↪g P.graph.graph}
    (hj₀ : j₀ ∈ P.copiesB) {f : F ↪g B} (hpf : (P.projB j₀ hj₀).comp f = g)
    {v : AmalgVert P g H cong} {x : W} (hv : v ∈ Set.range ((stdEmb P g H cong ι).comp j₀))
    (hpart : (amalgGraph P g H cong).part v = g x) :
    v ∈ Set.range (((stdEmb P g H cong ι).comp j₀).comp f) := by
  obtain ⟨u, rfl⟩ := hv
  have hpu : P.projB j₀ hj₀ u = P.projB j₀ hj₀ (f x) := by
    have hx := DFunLike.congr_fun hpf x; change P.projB j₀ hj₀ (f x) = g x at hx
    rw [P.projB_apply, ← amalgGraph_part_stdEmbed P g H cong ι (j₀ u)]; exact hpart.trans hx.symm
  exact ⟨x, by
    change (stdEmb P g H cong ι) (j₀ (f x)) = _; rw [← (P.projB j₀ hj₀).injective hpu]; rfl⟩

private lemma amalg_cleanBB_same_iota (hP : P.IsClean) (ι : cong.copiesL)
    {j₀₁ j₀₂ : B ↪g P.graph.graph} (hj₀₁ : j₀₁ ∈ P.copiesB) (hj₀₂ : j₀₂ ∈ P.copiesB)
    (hne : (stdEmb P g H cong ι).comp j₀₁ ≠ (stdEmb P g H cong ι).comp j₀₂) :
    HasCleanIntersection (amalgGraph P g H cong).graph
        (Set.range ((stdEmb P g H cong ι).comp j₀₁))
        (Set.range ((stdEmb P g H cong ι).comp j₀₂)) ∨
      ∃ f₁ ∈ ℬ_F, ∃ f₂ ∈ ℬ_F,
        ((stdEmb P g H cong ι).comp j₀₁).comp f₁ = ((stdEmb P g H cong ι).comp j₀₂).comp f₂ ∧
        Set.range ((stdEmb P g H cong ι).comp j₀₁) ∩
          Set.range ((stdEmb P g H cong ι).comp j₀₂) =
          Set.range (((stdEmb P g H cong ι).comp j₀₁).comp f₁) := by
  rcases hP.cleanBB hj₀₁ hj₀₂ (fun h => hne (congrArg (stdEmb P g H cong ι).comp h)) with
    hcl | ⟨f₁, hf₁, f₂, hf₂, heq, hr⟩
  · exact Or.inl (clean_comp_std ι hcl)
  · refine Or.inr ⟨f₁, hf₁, f₂, hf₂, congrArg (stdEmb P g H cong ι).comp heq, ?_⟩
    have hassoc : ((stdEmb P g H cong ι).comp j₀₁).comp f₁ =
        (stdEmb P g H cong ι).comp (j₀₁.comp f₁) := rfl
    rw [hassoc, range_comp_emb, range_comp_emb, range_comp_emb,
      ← Set.image_inter (stdEmb P g H cong ι).injective, hr]

private lemma cong_cleanBB_cases (hH : cong.toWeakConglomerate.IsClean) {ι₁ ι₂ : cong.copiesL}
    (hne : ι₁ ≠ ι₂) :
    HasCleanIntersection H.graph (Set.range ι₁.1) (Set.range ι₂.1) ∨
      ∃ c₁ ∈ (P.constituentSys g).copies, ∃ c₂ ∈ (P.constituentSys g).copies,
        ι₁.1.compFCopy c₁ = ι₂.1.compFCopy c₂ ∧
        Set.range ι₁.1 ∩ Set.range ι₂.1 = Set.range (ι₁.1.compFCopy c₁) := by
  rcases hH.cleanBB ⟨ι₁.1, ι₁.2, rfl⟩ ⟨ι₂.1, ι₂.2, rfl⟩
      (fun h => hne (Subtype.ext (PartiteEmbedding.toEmbedding_injective h))) with
    hcl | ⟨_, ⟨c₁, hc₁, rfl⟩, _, ⟨c₂, hc₂, rfl⟩, heq, hr⟩
  · exact Or.inl hcl
  · exact Or.inr ⟨c₁, hc₁, c₂, hc₂, PartiteFCopy.toEmbedding_injective heq, hr⟩

private lemma stdEmb_inter_clean_of_clean {U₁ U₂ : Type*} {G₁ : SimpleGraph U₁}
    {G₂ : SimpleGraph U₂} {ι₁ ι₂ : cong.copiesL} (hne : ι₁ ≠ ι₂) (e₁ : G₁ ↪g P.graph.graph)
    (e₂ : G₂ ↪g P.graph.graph)
    (hcl : HasCleanIntersection H.graph (Set.range ι₁.1) (Set.range ι₂.1)) :
    HasCleanIntersection (amalgGraph P g H cong).graph
      (Set.range ((stdEmb P g H cong ι₁).comp e₁))
      (Set.range ((stdEmb P g H cong ι₂).comp e₂)) :=
  hasCleanIntersection_of_inter_subset (fun _ hv => by
      obtain ⟨h, hh, rfl⟩ := stdEmb_inter_sub_inl hne e₁ e₂ hv
      exact ⟨⟨h, hh.1, rfl⟩, ⟨h, hh.2, rfl⟩⟩)
    ((hasCleanIntersection_image_iff (inlEmb P g H cong)).mpr hcl)

private lemma cong_cleanBB_bridge {U₁ U₂ : Type*} {G₁ : SimpleGraph U₁} {G₂ : SimpleGraph U₂}
    {ι₁ ι₂ : cong.copiesL} (hne : ι₁ ≠ ι₂) {c₁ c₂ : PartiteFCopy F (P.constituentGraph g)}
    (heq : ι₁.1.compFCopy c₁ = ι₂.1.compFCopy c₂)
    (hr : Set.range ι₁.1 ∩ Set.range ι₂.1 = Set.range (ι₁.1.compFCopy c₁))
    (e₁ : G₁ ↪g P.graph.graph) (e₂ : G₂ ↪g P.graph.graph) :
    (stdEmb P g H cong ι₁).comp (P.fromConstituentFCopy g c₁) =
        (stdEmb P g H cong ι₂).comp (P.fromConstituentFCopy g c₂) ∧
      Set.range ((stdEmb P g H cong ι₁).comp e₁) ∩
        Set.range ((stdEmb P g H cong ι₂).comp e₂) ⊆
        Set.range ((stdEmb P g H cong ι₁).comp (P.fromConstituentFCopy g c₁)) := by
  refine ⟨by rw [← inlCopyF_compFCopy_eq, heq, inlCopyF_compFCopy_eq], fun v hv => ?_⟩
  have hv' := stdEmb_inter_sub_inl hne e₁ e₂ hv; rw [hr] at hv'
  obtain ⟨h, ⟨x, rfl⟩, rfl⟩ := hv'
  exact ⟨x, (DFunLike.congr_fun (inlCopyF_compFCopy_eq ι₁ c₁) x).symm⟩

private lemma stdEmb_inl_inter_clean {U : Type*} {GU : SimpleGraph U} (ι : cong.copiesL)
    (e : GU ↪g P.graph.graph) {k₀ : PartiteFCopy F H}
    (hcl : HasCleanIntersection H.graph (Set.range ι.1) (Set.range k₀)) :
    HasCleanIntersection (amalgGraph P g H cong).graph
      (Set.range ((stdEmb P g H cong ι).comp e)) (Set.range (inlCopyF P g H cong k₀)) := by
  have hsub : Set.range ((stdEmb P g H cong ι).comp e) ∩ Set.range (inlCopyF P g H cong k₀) ⊆
      (inlEmb P g H cong '' Set.range ι.1) ∩ (inlEmb P g H cong '' Set.range k₀) := by
    rintro v ⟨⟨a, rfl⟩, x, hx⟩
    have hin : (stdEmb P g H cong ι) (e a) ∈
        Set.range (stdEmbed P g H cong ι) ∩ Set.range Sum.inl := ⟨⟨e a, rfl⟩, ⟨k₀ x, hx⟩⟩
    rw [stdEmbed_range_inter_inl] at hin
    exact ⟨by simpa [inlEmb_apply] using hin, ⟨k₀ x, ⟨x, rfl⟩, hx⟩⟩
  exact hasCleanIntersection_of_inter_subset hsub
    ((hasCleanIntersection_image_iff (inlEmb P g H cong)).mpr hcl)

private lemma amalg_clean_std_inl (hP : P.IsClean)
    (hHBF : ∀ ι ∈ cong.copiesL, ∀ k ∈ cong.copiesF,
      (¬ ∃ c ∈ (P.constituentSys g).copies, ι.compFCopy c = k) →
      HasCleanIntersection H.graph (Set.range ι) (Set.range k))
    (ι₁ : cong.copiesL) {f₁ : F ↪g P.graph.graph} (hf₁ : f₁ ∈ P.copiesF)
    {k₀ : PartiteFCopy F H} (hk₀ : k₀ ∈ cong.copiesF)
    (hne : (stdEmb P g H cong ι₁).comp f₁ ≠ inlCopyF P g H cong k₀) :
    HasCleanIntersection (amalgGraph P g H cong).graph
      (Set.range ((stdEmb P g H cong ι₁).comp f₁)) (Set.range (inlCopyF P g H cong k₀)) := by
  by_cases hex : ∃ c ∈ (P.constituentSys g).copies, ι₁.1.compFCopy c = k₀
  · obtain ⟨c, hc, rfl⟩ := hex; rw [inlCopyF_compFCopy_eq]
    exact clean_comp_std ι₁ (hP.cleanF hf₁ ((P.fromConstituentFCopy_mem_iff g c).mpr hc) fun h =>
      hne ((inlCopyF_compFCopy_eq ι₁ c).symm ▸ congrArg (stdEmb P g H cong ι₁).comp h))
  · exact stdEmb_inl_inter_clean ι₁ f₁ (hHBF ι₁.1 ι₁.2 k₀ hk₀ hex)

end CleanHelpers

private lemma amalg_clean_diff_iota_ne_g {P : Picture cg VP} {g : F ↪g G} (hg : g ∈ cg.copiesF)
    [Finite W] (hru : Set.InjOn (fun h : F ↪g G => Set.range h) cg.copiesF)
    {H : PartiteGraph F VH} {cong : PartiteConglomerate (P.constituentSys g) H}
    (hcgF : cg.copiesF.Pairwise fun f₁ f₂ => HasCleanIntersection G (Set.range f₁) (Set.range f₂))
    {U : Type*} {GU : SimpleGraph U} {ι₁ ι₂ : cong.copiesL} (hι : ι₁ ≠ ι₂)
    (e₁ : GU ↪g P.graph.graph) {f₂ : F ↪g P.graph.graph} (hf₂ : f₂ ∈ P.copiesF)
    (hfg : (P.amalg g hg hru H cong).projF ((stdEmb P g H cong ι₂).comp f₂)
      (Or.inl ⟨ι₂, f₂, hf₂, rfl⟩) ≠ g) :
    HasCleanIntersection (amalgGraph P g H cong).graph
      (Set.range ((stdEmb P g H cong ι₁).comp e₁))
      (Set.range ((stdEmb P g H cong ι₂).comp f₂)) :=
  hasCleanIntersection_of_inter_subset (fun _ hv => ⟨hv.2, hv⟩)
    (amalg_constituent_clean_inter_F P g hg hru H cong (Or.inl ⟨ι₂, f₂, hf₂, rfl⟩)
      (hcgF ((P.amalg g hg hru H cong).projF_mem_copies _ _) hg hfg)
      ((stdEmb_inter_sub_inl hι e₁ f₂).trans (by rintro _ ⟨h, _, rfl⟩; simp)))

private lemma amalg_cleanBB_weak_ext {P : Picture cg VP} {g : F ↪g G} (hg : g ∈ cg.copiesF)
    [Finite W] (hru : Set.InjOn (fun h : F ↪g G => Set.range h) cg.copiesF)
    {H : PartiteGraph F VH} {cong : PartiteConglomerate (P.constituentSys g) H}
    (hcgBF : ∀ j ∈ cg.copiesB, ∀ fs ∈ cg.copiesF,
      (¬ ∃ f ∈ ℬ_F, j.comp f = fs) → HasCleanIntersection G (Set.range j) (Set.range fs))
    {ι₁ ι₂ : cong.copiesL} (hι : ι₁ ≠ ι₂) {j₀₁ j₀₂ : B ↪g P.graph.graph} (hj₀₁ : j₀₁ ∈ P.copiesB)
    (hex : ¬ ∃ f ∈ ℬ_F,
      ((P.amalg g hg hru H cong).projB ((stdEmb P g H cong ι₁).comp j₀₁)
        ⟨ι₁, j₀₁, hj₀₁, rfl⟩).comp f = g) :
    HasCleanIntersection (amalgGraph P g H cong).graph
      (Set.range ((stdEmb P g H cong ι₁).comp j₀₁))
      (Set.range ((stdEmb P g H cong ι₂).comp j₀₂)) :=
  hasCleanIntersection_of_inter_subset (fun _ hv => ⟨hv.1, hv⟩)
    (amalg_constituent_clean_inter_B P g hg hru H cong ⟨ι₁, j₀₁, hj₀₁, rfl⟩
      (hcgBF _ (Picture.projB_mem_copies _ _ _) g hg hex)
      ((stdEmb_inter_sub_inl hι j₀₁ j₀₂).trans (by rintro _ ⟨h, _, rfl⟩; simp)))

section CleanAmalgTheorems

variable (P : Picture cg VP) (g : F ↪g G) (hg : g ∈ cg.copiesF) [Finite W]
  (hru : Set.InjOn (fun h : F ↪g G => Set.range h) cg.copiesF)
  (H : PartiteGraph F VH) (cong : PartiteConglomerate (P.constituentSys g) H)

/-- Clean partite amalgamation lemma. -/
theorem amalg_isClean_of_clean_weak (hP : P.IsClean)
    (hH : cong.copiesF.Pairwise fun k₁ k₂ =>
      HasCleanIntersection H.graph (Set.range k₁) (Set.range k₂))
    (hcgF : cg.copiesF.Pairwise fun f₁ f₂ =>
      HasCleanIntersection G (Set.range f₁) (Set.range f₂))
    (hcgBF : ∀ j ∈ cg.copiesB, ∀ fs ∈ cg.copiesF,
      (¬ ∃ f ∈ ℬ_F, j.comp f = fs) → HasCleanIntersection G (Set.range j) (Set.range fs)) :
    (P.amalg g hg hru H cong).IsClean := by
  let A := P.amalg g hg hru H cong
  refine ⟨?_, ?_, ?_⟩
  · intro k₁ hk₁ k₂ hk₂ hne
    by_cases hproj : A.projF k₁ hk₁ = A.projF k₂ hk₂
    · by_cases hfg : A.projF k₁ hk₁ = g
      · obtain ⟨k₀₁, hk₀₁, rfl⟩ := (amalg_projF_eq_iff P g hg hru H cong k₁ hk₁).mp hfg
        obtain ⟨k₀₂, hk₀₂, rfl⟩ :=
          (amalg_projF_eq_iff P g hg hru H cong k₂ hk₂).mp (hproj.symm.trans hfg)
        exact clean_comp_inl (hH hk₀₁ hk₀₂ fun h => hne (congrArg (inlCopyF P g H cong) h))
      · rcases hk₁ with ⟨ι₁, f₁, hf₁, rfl⟩ | ⟨k₀, hk₀, rfl⟩
        · rcases hk₂ with ⟨ι₂, f₂, hf₂, rfl⟩ | ⟨k₀, hk₀, rfl⟩
          · by_cases hι : ι₁ = ι₂
            · subst hι; exact clean_comp_std ι₁
                (hP.cleanF hf₁ hf₂ fun h => hne (congrArg (stdEmb P g H cong ι₁).comp h))
            · exact amalg_clean_diff_iota_ne_g hg hru hcgF hι f₁ hf₂ (hproj ▸ hfg)
          · exact (hfg (hproj.trans (amalg_projF_inl_eq P g hg hru H cong k₀ hk₀))).elim
        · exact (hfg (amalg_projF_inl_eq P g hg hru H cong k₀ hk₀)).elim
    · refine amalg_constituent_clean_inter_F P g hg hru H cong hk₁
        (hcgF (A.projF_mem_copies k₁ hk₁) (A.projF_mem_copies k₂ hk₂) hproj) ?_
      rintro _ ⟨x, rfl⟩; change A.graph.part (k₂ x) ∈ Set.range (A.projF k₂ hk₂)
      rw [← A.projF_apply k₂ hk₂ x]; exact Set.mem_range_self x
  · intro j hj ks hks hnot
    by_cases hex : ∃ f ∈ ℬ_F, (A.projB j hj).comp f = A.projF ks hks
    · obtain ⟨f, hfℬ, hjf⟩ := hex; rcases hj with ⟨ι₁, j₀, hj₀, rfl⟩
      by_cases hfg : A.projF ks hks = g
      · obtain ⟨k₀, hk₀, rfl⟩ := (amalg_projF_eq_iff P g hg hru H cong ks hks).mp hfg
        have hpf : (P.projB j₀ hj₀).comp f = g :=
          (congrArg (·.comp f) ((stdCopy P g hg hru H cong ι₁).projB_comp hj₀)).symm.trans
            (hjf.trans hfg)
        obtain ⟨k₁, hk₁, hk₁_eq⟩ := stdEmb_projB_mem_cong ι₁ hj₀ hfℬ hpf
        have hk_ne : k₁ ≠ k₀ := fun heq =>
          hnot ⟨f, hfℬ, hk₁_eq.symm.trans (congrArg (inlCopyF P g H cong) heq)⟩
        refine hasCleanIntersection_of_inter_subset ?_
          (clean_comp_inl (P := P) (g := g) (H := H) (cong := cong) (hH hk₁ hk₀ hk_ne))
        rintro v ⟨hv, y, rfl⟩
        exact ⟨hk₁_eq ▸ stdEmb_projB_mem_range_comp ι₁ hj₀ hpf hv
          (x := y) (by change (amalgGraph P g H cong).part (Sum.inl (k₀ y)) = g y; simp),
          ⟨y, rfl⟩⟩
      · rcases hks with ⟨ι₂, f₂, hf₂, rfl⟩ | ⟨k₀, hk₀, rfl⟩
        · by_cases hι : ι₁ = ι₂
          · subst hι
            exact clean_comp_std ι₁ (hP.cleanBF j₀ hj₀ f₂ hf₂ (not_comp_of_stdEmb hnot rfl))
          · exact amalg_clean_diff_iota_ne_g hg hru hcgF hι j₀ hf₂ hfg
        · exact (hfg (amalg_projF_inl_eq P g hg hru H cong k₀ hk₀)).elim
    · refine amalg_constituent_clean_inter_B P g hg hru H cong hj
        (hcgBF (A.projB j hj) (A.projB_mem_copies j hj) (A.projF ks hks)
          (A.projF_mem_copies ks hks) hex) ?_
      rintro _ ⟨x, rfl⟩; change A.graph.part (ks x) ∈ Set.range (A.projF ks hks)
      rw [← A.projF_apply ks hks x]; exact Set.mem_range_self x
  · rintro j₁ ⟨ι₁, j₀₁, hj₀₁, rfl⟩ j₂ ⟨ι₂, j₀₂, hj₀₂, rfl⟩ hne
    by_cases hι : ι₁ = ι₂
    · subst hι; exact amalg_cleanBB_same_iota hP ι₁ hj₀₁ hj₀₂ hne
    · by_cases hex1 : ∃ f₁ ∈ ℬ_F,
          (A.projB ((stdEmb P g H cong ι₁).comp j₀₁) ⟨ι₁, j₀₁, hj₀₁, rfl⟩).comp f₁ = g
      · by_cases hex2 : ∃ f₂ ∈ ℬ_F,
            (A.projB ((stdEmb P g H cong ι₂).comp j₀₂) ⟨ι₂, j₀₂, hj₀₂, rfl⟩).comp f₂ = g
        · obtain ⟨f₁, hf₁, hj1f1⟩ := hex1; obtain ⟨f₂, hf₂, hj2f2⟩ := hex2
          have hpf1 : (P.projB j₀₁ hj₀₁).comp f₁ = g :=
            (congrArg (·.comp f₁) ((stdCopy P g hg hru H cong ι₁).projB_comp hj₀₁)).symm.trans
              hj1f1
          have hpf2 : (P.projB j₀₂ hj₀₂).comp f₂ = g :=
            (congrArg (·.comp f₂) ((stdCopy P g hg hru H cong ι₂).projB_comp hj₀₂)).symm.trans
              hj2f2
          obtain ⟨k₁, hk₁, hk₁_eq⟩ := stdEmb_projB_mem_cong ι₁ hj₀₁ hf₁ hpf1
          obtain ⟨k₂, hk₂, hk₂_eq⟩ := stdEmb_projB_mem_cong ι₂ hj₀₂ hf₂ hpf2
          have hinter_eq : Set.range ((stdEmb P g H cong ι₁).comp j₀₁) ∩
              Set.range ((stdEmb P g H cong ι₂).comp j₀₂) =
              Set.range (((stdEmb P g H cong ι₁).comp j₀₁).comp f₁) ∩
                Set.range (((stdEmb P g H cong ι₂).comp j₀₂).comp f₂) := by
            refine Set.Subset.antisymm (fun v hv => ?_)
              (by rintro _ ⟨⟨x₁, rfl⟩, ⟨x₂, hx2⟩⟩; exact ⟨⟨f₁ x₁, rfl⟩, ⟨f₂ x₂, hx2⟩⟩)
            obtain ⟨h, _, rfl⟩ := stdEmb_inter_sub_inl hι j₀₁ j₀₂ hv
            exact ⟨stdEmb_projB_mem_range_comp ι₁ hj₀₁ hpf1 hv.1 rfl,
              stdEmb_projB_mem_range_comp ι₂ hj₀₂ hpf2 hv.2 rfl⟩
          by_cases hk : k₁ = k₂
          · have hfeq : ((stdEmb P g H cong ι₁).comp j₀₁).comp f₁ =
                ((stdEmb P g H cong ι₂).comp j₀₂).comp f₂ := by rw [← hk₁_eq, ← hk₂_eq, hk]
            exact Or.inr ⟨f₁, hf₁, f₂, hf₂, hfeq, by
              change Set.range ((stdEmb P g H cong ι₁).comp j₀₁) ∩
                Set.range ((stdEmb P g H cong ι₂).comp j₀₂) = _
              rw [hinter_eq, ← hfeq, Set.inter_self]; rfl⟩
          · exact Or.inl (hasCleanIntersection_of_inter_subset hinter_eq.subset
              (hk₁_eq ▸ hk₂_eq ▸ clean_comp_inl (P := P) (g := g) (H := H) (cong := cong)
                (hH hk₁ hk₂ hk)))
        · exact Or.inl (amalg_cleanBB_weak_ext hg hru hcgBF (Ne.symm hι) hj₀₂ hex2).symm
      · exact Or.inl (amalg_cleanBB_weak_ext hg hru hcgBF hι hj₀₁ hex1)

/-- Clean conglomerate amalgamation lemma. -/
theorem amalg_isClean_of_clean_cong (hP : P.IsClean) (hH : cong.toWeakConglomerate.IsClean) :
    (P.amalg g hg hru H cong).IsClean := by
  have hHF := cong.toWeakConglomerate_cleanF_iff.mp hH.cleanF
  have hHBF := cong.toWeakConglomerate_cleanBF_iff.mp hH.cleanBF
  refine ⟨?_, ?_, ?_⟩
  · rintro k₁ (⟨ι₁, f₁, hf₁, rfl⟩ | ⟨k₀₁, hk₀₁, rfl⟩)
        k₂ (⟨ι₂, f₂, hf₂, rfl⟩ | ⟨k₀₂, hk₀₂, rfl⟩) hne
    · by_cases hι : ι₁ = ι₂
      · subst hι; exact clean_comp_std ι₁
          (hP.cleanF hf₁ hf₂ fun h => hne (congrArg (stdEmb P g H cong ι₁).comp h))
      · rcases cong_cleanBB_cases hH hι with hcl | ⟨c₁, hc₁, c₂, hc₂, heq, hr⟩
        · exact stdEmb_inter_clean_of_clean hι f₁ f₂ hcl
        · obtain ⟨hkt, hinter⟩ := cong_cleanBB_bridge hι heq hr f₁ f₂
          by_cases h1 : f₁ = P.fromConstituentFCopy g c₁
          · subst h1
            exact hkt ▸ clean_comp_std ι₂ (hP.cleanF ((P.fromConstituentFCopy_mem_iff g c₂).mpr
              hc₂) hf₂ fun h => hne (hkt.trans (congrArg (stdEmb P g H cong ι₂).comp h)))
          · exact hasCleanIntersection_of_inter_subset (fun _ hv => ⟨hv.1, hinter hv⟩)
              (clean_comp_std ι₁
                (hP.cleanF hf₁ ((P.fromConstituentFCopy_mem_iff g c₁).mpr hc₁) h1))
    · exact amalg_clean_std_inl hP hHBF ι₁ hf₁ hk₀₂ hne
    · exact (amalg_clean_std_inl hP hHBF ι₂ hf₂ hk₀₁ hne.symm).symm
    · exact clean_comp_inl (hHF hk₀₁ hk₀₂ fun h => hne (congrArg (inlCopyF P g H cong) h))
  · rintro j ⟨ι₁, j₀, hj₀, rfl⟩ ks (⟨ι₂, f₂, hf₂, rfl⟩ | ⟨k₀, hk₀, rfl⟩) hnot
    · by_cases hι : ι₁ = ι₂
      · subst hι; exact clean_comp_std ι₁ (hP.cleanBF j₀ hj₀ f₂ hf₂ (not_comp_of_stdEmb hnot rfl))
      · rcases cong_cleanBB_cases hH hι with hcl | ⟨c₁, hc₁, c₂, hc₂, heq, hr⟩
        · exact stdEmb_inter_clean_of_clean hι j₀ f₂ hcl
        · obtain ⟨hkt, hinter⟩ := cong_cleanBB_bridge hι heq hr j₀ f₂
          by_cases h2 : f₂ = P.fromConstituentFCopy g c₂
          · subst h2
            exact hkt ▸ clean_comp_std ι₁ (hP.cleanBF j₀ hj₀ _
              ((P.fromConstituentFCopy_mem_iff g c₁).mpr hc₁) (not_comp_of_stdEmb hnot hkt))
          · have hcl := clean_comp_std ι₂
              (hP.cleanF ((P.fromConstituentFCopy_mem_iff g c₂).mpr hc₂) hf₂ (Ne.symm h2))
            rw [← hkt] at hcl
            exact hasCleanIntersection_of_inter_subset (fun _ hv => ⟨hinter hv, hv.2⟩) hcl
    · by_cases hex : ∃ c ∈ (P.constituentSys g).copies, ι₁.1.compFCopy c = k₀
      · obtain ⟨c, hc, rfl⟩ := hex
        have hkeq : (stdEmb P g H cong ι₁).comp (P.fromConstituentFCopy g c) =
            (inlEmb P g H cong).comp (ι₁.1.compFCopy c).toEmbedding :=
          (inlCopyF_compFCopy_eq ι₁ c).symm
        rw [← hkeq]
        exact clean_comp_std ι₁ (hP.cleanBF j₀ hj₀ _
          ((P.fromConstituentFCopy_mem_iff g c).mpr hc) (not_comp_of_stdEmb hnot hkeq))
      · exact stdEmb_inl_inter_clean ι₁ j₀ (hHBF ι₁.1 ι₁.2 k₀ hk₀ hex)
  · rintro j₁ ⟨ι₁, j₀₁, hj₀₁, rfl⟩ j₂ ⟨ι₂, j₀₂, hj₀₂, rfl⟩ hne
    by_cases hι : ι₁ = ι₂
    · subst hι; exact amalg_cleanBB_same_iota hP ι₁ hj₀₁ hj₀₂ hne
    · rcases cong_cleanBB_cases hH hι with hcl | ⟨c₁, hc₁, c₂, hc₂, heq, hr⟩
      · exact Or.inl (stdEmb_inter_clean_of_clean hι j₀₁ j₀₂ hcl)
      · obtain ⟨hkt, hinter⟩ := cong_cleanBB_bridge hι heq hr j₀₁ j₀₂
        by_cases hex1 : ∃ f₁ ∈ ℬ_F, j₀₁.comp f₁ = P.fromConstituentFCopy g c₁
        · obtain ⟨f₁, hf₁, hjf1⟩ := hex1
          by_cases hex2 : ∃ f₂ ∈ ℬ_F, j₀₂.comp f₂ = P.fromConstituentFCopy g c₂
          · obtain ⟨f₂, hf₂, hjf2⟩ := hex2
            have h1eq : ((stdEmb P g H cong ι₁).comp j₀₁).comp f₁ =
                (stdEmb P g H cong ι₁).comp (P.fromConstituentFCopy g c₁) :=
              congrArg (stdEmb P g H cong ι₁).comp hjf1
            have h2eq : ((stdEmb P g H cong ι₂).comp j₀₂).comp f₂ =
                (stdEmb P g H cong ι₁).comp (P.fromConstituentFCopy g c₁) :=
              (congrArg (stdEmb P g H cong ι₂).comp hjf2).trans hkt.symm
            refine Or.inr ⟨f₁, hf₁, f₂, hf₂, h1eq.trans h2eq.symm,
              Set.Subset.antisymm (h1eq ▸ hinter) ?_⟩
            rintro _ ⟨x, rfl⟩
            exact ⟨⟨f₁ x, rfl⟩, ⟨f₂ x, (DFunLike.congr_fun (h1eq.trans h2eq.symm) x).symm⟩⟩
          · have hcl := clean_comp_std ι₂
              (hP.cleanBF j₀₂ hj₀₂ _ ((P.fromConstituentFCopy_mem_iff g c₂).mpr hc₂) hex2)
            rw [← hkt] at hcl
            exact Or.inl
              (hasCleanIntersection_of_inter_subset (fun _ hv => ⟨hv.2, hinter hv⟩) hcl)
        · exact Or.inl (hasCleanIntersection_of_inter_subset (fun _ hv => ⟨hv.1, hinter hv⟩)
            (clean_comp_std ι₁
              (hP.cleanBF j₀₁ hj₀₁ _ ((P.fromConstituentFCopy_mem_iff g c₁).mpr hc₁) hex1)))

end CleanAmalgTheorems

end CleanLemmas

/-! ### 4. Clique Number and Monochromaticity Induction Step -/

section InvariantsAndMono

variable {W V₁ V₂ VP VH : Type*} {F : SimpleGraph W} {B : SimpleGraph V₁} {G : SimpleGraph V₂}
  {ℬ_F : Set (F ↪g B)} {cg : WeakConglomerate F B G ℬ_F}

private lemma card_eq_of_mem_iff_map {α β : Type*} (f : α → β)
    (hf : Function.Injective f) (t : Finset α) (s : Finset β) (ht : ∀ a, a ∈ t ↔ f a ∈ s)
    (hs : ∀ u ∈ s, u ∈ Set.range f) : t.card = s.card := by
  classical
  rw [← Finset.card_image_of_injective t hf]
  congr 1; ext u; simp only [Finset.mem_image, ht]
  exact ⟨fun ⟨a, ha, e⟩ => e ▸ ha, fun hu => let ⟨a, ha⟩ := hs u hu; ⟨a, ha ▸ hu, ha⟩⟩

/-- Amalgamating over a nonempty partite conglomerate preserving the constituent's clique number
preserves the clique number of the ambient picture (`L4259–4288`). -/
theorem amalg_cliqueNum_eq (P : Picture cg VP) (g : F ↪g G) (hg : g ∈ cg.copiesF)
    [Finite W] [Finite VP] [Finite VH]
    (hru : Set.InjOn (fun h : F ↪g G => Set.range h) cg.copiesF)
    (H : PartiteGraph F VH) (cong : PartiteConglomerate (P.constituentSys g) H)
    (hne : cong.copiesL.Nonempty)
    (hclqH : H.graph.cliqueNum = (P.constituentGraph g).graph.cliqueNum) :
    (P.amalg g hg hru H cong).graph.graph.cliqueNum = P.graph.graph.cliqueNum := by
  classical
  have : Fintype VP := .ofFinite _; have : Fintype VH := .ofFinite _
  have : Finite (PartiteEmbedding (P.constituentGraph g) H) := DFunLike.finite _
  have : Fintype cong.copiesL := .ofFinite _; have : Fintype (AmalgVert P g H cong) := inferInstance
  obtain ⟨ι₀, hι₀⟩ := hne
  refine le_antisymm ?_ (cliqueNum_le_of_hom (stdEmb P g H cong ⟨ι₀, hι₀⟩).toHom)
  obtain ⟨s, hs⟩ := (P.amalg g hg hru H cong).graph.graph.exists_isNClique_cliqueNum
  by_cases hsub : ∃ (ι₁ : cong.copiesL) (w : { v : VP // P.graph.part v ∉ Set.range g }),
      Sum.inr ⟨ι₁, w⟩ ∈ s
  · obtain ⟨ι₁, w, hv⟩ := hsub
    have hs_sub : ∀ u ∈ s, u ∈ Set.range (stdEmb P g H cong ι₁) := fun u hu => by
      by_cases huv : Sum.inr ⟨ι₁, w⟩ = u
      · exact huv ▸ ⟨w.1, stdEmbed_of_notMem ι₁ w.2⟩
      · rcases (amalgGraph_adj P g H cong _ _).mp (hs.isClique hv hu huv) with
          ⟨_, _, hcontra, _, _⟩ | ⟨ι', a, b, hva, hub, _⟩
        · cases hcontra
        · have ha_not : P.graph.part a ∉ Set.range g := fun ha => by
            rw [stdEmbed_of_mem ι' ha] at hva; cases hva
          have hι : ι' = ι₁ := by
            rw [stdEmbed_of_notMem ι' ha_not] at hva; cases Sum.inr.inj hva; rfl
          exact hι ▸ ⟨b, hub.symm⟩
    let t : Finset VP := Finset.univ.filter fun a => stdEmb P g H cong ι₁ a ∈ s
    have hclq : P.graph.graph.IsClique (t : Set VP) := fun a ha b hb hne' => by
      simp only [t, Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at ha hb
      exact (stdEmb P g H cong ι₁).map_adj_iff.mp
        (hs.isClique ha hb fun h => hne' ((stdEmb P g H cong ι₁).injective h))
    rw [← hs.card_eq, ← card_eq_of_mem_iff_map _ (stdEmb P g H cong ι₁).injective t s
      (fun _ => Finset.mem_filter.trans (and_iff_right (Finset.mem_univ _))) hs_sub]
    exact hclq.card_le_cliqueNum
  · let inl : VH → AmalgVert P g H cong := Sum.inl
    have hs_sub : ∀ v ∈ s, v ∈ Set.range inl := fun v hv =>
      match v with | Sum.inl h => ⟨h, rfl⟩ | Sum.inr ⟨ι₁, w⟩ => (hsub ⟨ι₁, w, hv⟩).elim
    let t : Finset VH := Finset.univ.filter fun h => inl h ∈ s
    have hclq : H.graph.IsClique (t : Set VH) := fun a ha b hb hne' => by
      simp only [t, Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at ha hb
      exact (amalgGraph_adj_inl_iff a b).mp (hs.isClique ha hb fun h => hne' (Sum.inl.inj h))
    refine le_trans ?_ (hclqH.symm ▸ cliqueNum_le_of_hom (P.constituentEmb g).toHom)
    rw [← hs.card_eq, ← card_eq_of_mem_iff_map inl Sum.inl_injective t s
      (fun _ => Finset.mem_filter.trans (and_iff_right (Finset.mem_univ _))) hs_sub]
    exact hclq.card_le_cliqueNum

/-- Using `PartiteMonoArrow cong r`, every `r`-coloring of `(P.amalg g hg hru H cong).copiesF`
yields a standard copy `stdCopy ... ι` monochromatic on the `g`-constituent of `P`. -/
theorem amalg_exists_stdCopy_mono_constituent (P : Picture cg VP) (g : F ↪g G)
    (hg : g ∈ cg.copiesF) [Finite W]
    (hru : Set.InjOn (fun h : F ↪g G => Set.range h) cg.copiesF) (H : PartiteGraph F VH)
    (cong : PartiteConglomerate (P.constituentSys g) H) {r : ℕ}
    (hmono : PartiteMonoArrow cong r) (φ : (P.amalg g hg hru H cong).copiesF → Fin r) :
    ∃ ι : cong.copiesL, ∀ (f₁ : F ↪g P.graph.graph) (hf₁ : f₁ ∈ P.copiesF)
      (f₂ : F ↪g P.graph.graph) (hf₂ : f₂ ∈ P.copiesF), P.projF f₁ hf₁ = g → P.projF f₂ hf₂ = g →
      φ ⟨(stdCopy P g hg hru H cong ι).toEmbedding.comp f₁,
          (stdCopy P g hg hru H cong ι).mapF f₁ hf₁⟩ =
        φ ⟨(stdCopy P g hg hru H cong ι).toEmbedding.comp f₂,
          (stdCopy P g hg hru H cong ι).mapF f₂ hf₂⟩ := by
  let ψ : cong.copiesF → Fin r := fun ⟨k, hk⟩ =>
    φ ⟨inlCopyF P g H cong k, inlCopyF_mem P g hg hru H cong k hk⟩
  obtain ⟨ι, hι, hιmono⟩ := hmono ψ
  refine ⟨⟨ι, hι⟩, fun f₁ hf₁ f₂ hf₂ hproj₁ hproj₂ => ?_⟩
  have hmk : ∀ (f : F ↪g P.graph.graph) (hf : f ∈ P.copiesF), P.projF f hf = g →
      ∃ (c : PartiteFCopy F (P.constituentGraph g)) (hc : c ∈ (P.constituentSys g).copies),
        φ ⟨(stdCopy P g hg hru H cong ⟨ι, hι⟩).toEmbedding.comp f,
            (stdCopy P g hg hru H cong ⟨ι, hι⟩).mapF f hf⟩ =
          ψ ⟨ι.compFCopy c, (cong.isInducedSubsystem ι hι c).mpr hc⟩ := fun f hf hp => by
    have hpart : ∀ x : W, P.graph.part (f x) = g x := fun x => by rw [← P.projF_apply f hf x, hp]
    let c := P.toConstituentFCopy g f hpart
    refine ⟨c, (P.toConstituentFCopy_mem_iff g f hpart).mpr hf,
      congrArg φ (Subtype.ext (DFunLike.ext _ _ fun x => ?_))⟩
    exact stdEmbed_of_mem ⟨ι, hι⟩ ⟨x, (hpart x).symm⟩
  obtain ⟨c₁, hc₁, h1⟩ := hmk f₁ hf₁ hproj₁; obtain ⟨c₂, hc₂, h2⟩ := hmk f₂ hf₂ hproj₂
  exact h1.trans ((hιmono c₁ hc₁ c₂ hc₂).trans h2.symm)

/-- Inductive monochromaticity step (`L3893–3915`): if every `r`-coloring of `P.copiesF` admits a
copy of `Q` in `P` monochromatic on all constituents in `S`, and `PartiteMonoArrow cong r`, then
every `r`-coloring of `(P.amalg g hg hru H cong).copiesF` admits a copy of `Q` in `P.amalg`
monochromatic on all constituents in `insert g S`. -/
theorem amalg_mono_step {V₀ : Type*} (Q : Picture cg V₀) (P : Picture cg VP) (g : F ↪g G)
    (hg : g ∈ cg.copiesF) [Finite W]
    (hru : Set.InjOn (fun h : F ↪g G => Set.range h) cg.copiesF) (H : PartiteGraph F VH)
    (cong : PartiteConglomerate (P.constituentSys g) H) {r : ℕ} (S : Set (F ↪g G))
    (hmono : PartiteMonoArrow cong r)
    (hIH : ∀ ψ : P.copiesF → Fin r, ∃ em : PictureCopy Q P,
      ∀ β ∈ S, ∀ (f₁ : F ↪g Q.graph.graph) (hf₁ : f₁ ∈ Q.copiesF)
        (f₂ : F ↪g Q.graph.graph) (hf₂ : f₂ ∈ Q.copiesF),
        Q.projF f₁ hf₁ = β → Q.projF f₂ hf₂ = β →
        ψ ⟨em.toEmbedding.comp f₁, em.mapF f₁ hf₁⟩ =
          ψ ⟨em.toEmbedding.comp f₂, em.mapF f₂ hf₂⟩)
    (φ : (P.amalg g hg hru H cong).copiesF → Fin r) :
    ∃ em' : PictureCopy Q (P.amalg g hg hru H cong),
      ∀ β ∈ insert g S, ∀ (f₁ : F ↪g Q.graph.graph) (hf₁ : f₁ ∈ Q.copiesF)
        (f₂ : F ↪g Q.graph.graph) (hf₂ : f₂ ∈ Q.copiesF),
        Q.projF f₁ hf₁ = β → Q.projF f₂ hf₂ = β →
        φ ⟨em'.toEmbedding.comp f₁, em'.mapF f₁ hf₁⟩ =
          φ ⟨em'.toEmbedding.comp f₂, em'.mapF f₂ hf₂⟩ := by
  obtain ⟨ι, hstd⟩ := amalg_exists_stdCopy_mono_constituent P g hg hru H cong hmono φ
  let std := stdCopy P g hg hru H cong ι
  let ψ : P.copiesF → Fin r := fun ⟨f, hf⟩ => φ ⟨std.toEmbedding.comp f, std.mapF f hf⟩
  obtain ⟨em, hem⟩ := hIH ψ
  let em' : PictureCopy Q (P.amalg g hg hru H cong) := std.comp em
  refine ⟨em', fun β hβ f₁ hf₁ f₂ hf₂ hp₁ hp₂ => ?_⟩
  have h1 : φ ⟨em'.toEmbedding.comp f₁, em'.mapF f₁ hf₁⟩ =
      ψ ⟨em.toEmbedding.comp f₁, em.mapF f₁ hf₁⟩ := congrArg φ (Subtype.ext (by ext x; rfl))
  have h2 : φ ⟨em'.toEmbedding.comp f₂, em'.mapF f₂ hf₂⟩ =
      ψ ⟨em.toEmbedding.comp f₂, em.mapF f₂ hf₂⟩ := congrArg φ (Subtype.ext (by ext x; rfl))
  rcases hβ with rfl | hβ'
  · exact h1.trans ((hstd _ (em.mapF f₁ hf₁) _ (em.mapF f₂ hf₂)
      ((em.projF_comp hf₁).trans hp₁) ((em.projF_comp hf₂).trans hp₂)).trans h2.symm)
  · exact h1.trans ((hem β hβ' f₁ hf₁ f₂ hf₂ hp₁ hp₂).trans h2.symm)

end InvariantsAndMono

end Papers.arxiv_2606_16955
