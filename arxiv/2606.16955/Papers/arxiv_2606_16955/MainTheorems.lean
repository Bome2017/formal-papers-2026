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

public import Papers.arxiv_2606_16955.PatternsMatching
public import Papers.arxiv_2606_16955.PatternsCrossing
public import Papers.arxiv_2606_16955.PatternsPathTwo
public import Papers.arxiv_2606_16955.PatternsCherries
public import Papers.arxiv_2606_16955.PatternsRightCherries
public import Papers.arxiv_2606_16955.PatternsTwoMonoCherries
public import Papers.arxiv_2606_16955.ConformConglomerate
public import Mathlib.Combinatorics.SimpleGraph.Hasse
import Mathlib.Data.Finset.Sort

/-!
# Main Theorems (`thm:main`, `thm:main-simple`, `prop:hom2canon`)

Final assembly of the clean canonical Ramsey theorem for ordered graphs from
Sections 1, 2, 3.3, and 7 of Azócar Carvajal–Basu–Reiher–Rödl–Santos–Schacht,
*Canonical Ramsey theorem for graphs with clean intersections* (`arXiv:2606.16955`):

* `exists_conform_hom_canonical` (`prop:hom2canon`): every finite ordered graph `F` and `n ≥ 1`
  admit a nonempty `n`-conform ordered `F`-system `(B, ℬ_F)` in which every `ℬ_F`-homogeneous
  edge coloring renders every copy in `ℬ_F` canonical.
* `exists_conform_canRamsey` (`thm:main`): every finite ordered graph `F` and `n ≥ 1` admit an
  `n`-conform ordered `F`-system `(H, ℋ_F)` satisfying `ℋ_F ⟶^* (F)`.
* `exists_clean_canRamsey` (`thm:main-simple`): clean-intersection canonical Ramsey graphs
  preserving clique number, odd girth (when non-bipartite), and distances (when connected).
* `bipartite_not_canRamsey_path4` (Section 1.2): no bipartite ordered host graph has the
  canonical Ramsey property for the monotone 4-vertex path `P₄`.
* `OrdEdgeRamseyArrow` (`eq:Ramsey`), `ordEdgeRamseyArrow_implies_canRamsey_of_card_edgeSet_le_two`,
  and `exists_noncanonical_coloring_of_three_le_edges` (Section 7.2): triviality for `≤ 2` edges
  and existence of a non-canonical 2-coloring for `≥ 3` edges.
* `joint_nonvacuity_witness`: explicit instantiation on `K₃` verifying joint non-vacuity.
-/

public section

namespace Papers.arxiv_2606_16955

open SimpleGraph

/-! ### 1. Equivalence-Preserving Colorings and Order-Isomorphism Transfers -/

section Helpers

private lemma pullbackColoring_comp_emb {W V X C : Type*} {F : SimpleGraph W}
    {G : SimpleGraph V} {H : SimpleGraph X} (g : G ↪g H) (f : F ↪g G) (ψ : H.edgeSet → C) :
    pullbackColoring (g.comp f) ψ = pullbackColoring f (pullbackColoring g ψ) := by
  ext e
  simp [pullbackColoring_apply, Sym2.map_map]

private lemma isCanonical_of_color_equiv {W C₁ C₂ : Type*} [LinearOrder W]
    {F : SimpleGraph W} {φ₁ : F.edgeSet → C₁} {φ₂ : F.edgeSet → C₂}
    (heq : ∀ e₁ e₂ : F.edgeSet, φ₁ e₁ = φ₁ e₂ ↔ φ₂ e₁ = φ₂ e₂)
    (hcan : IsCanonical F φ₁) : IsCanonical F φ₂ := by
  rcases hcan with hm | hmin | hmax | hr
  · exact Or.inl fun e₁ e₂ => (heq e₁ e₂).mp (hm e₁ e₂)
  · exact Or.inr (Or.inl fun e₁ e₂ => (heq e₁ e₂).symm.trans (hmin e₁ e₂))
  · exact Or.inr (Or.inr (Or.inl fun e₁ e₂ => (heq e₁ e₂).symm.trans (hmax e₁ e₂)))
  · exact Or.inr (Or.inr (Or.inr fun e₁ e₂ h => hr ((heq e₁ e₂).mpr h)))

private lemma isCanonical_pullback_of_isHomogeneous {W V C : Type*} [LinearOrder W] [Preorder V]
    {F : SimpleGraph W} {B : SimpleGraph V} {ℬ : Set (OrderedIndCopy F B)} {φ : B.edgeSet → C}
    (hhom : IsHomogeneous ℬ φ) {f₀ : OrderedIndCopy F B} (hf₀ : f₀ ∈ ℬ)
    (hcan₀ : IsCanonical F (pullbackColoring f₀.toGraphEmbedding φ))
    {f : OrderedIndCopy F B} (hf : f ∈ ℬ) :
    IsCanonical F (pullbackColoring f.toGraphEmbedding φ) :=
  isCanonical_of_color_equiv (fun e₁ e₂ => hhom f₀ hf₀ f hf e₁ e₂) hcan₀

private noncomputable def natColoringOf {α C : Type*} [Finite α] (φ : α → C) :
    { ψ : α → ℕ // ∀ a₁ a₂ : α, ψ a₁ = ψ a₂ ↔ φ a₁ = φ a₂ } := by
  classical
  have : Fintype α := Fintype.ofFinite α
  let enc : Finset α ≃ Fin (Fintype.card (Finset α)) := Fintype.equivFin (Finset α)
  refine ⟨fun a => (enc (Finset.univ.filter fun x => φ x = φ a)).1, fun a₁ a₂ => ?_⟩
  rw [Fin.val_inj, enc.apply_eq_iff_eq]
  refine ⟨fun h => ?_, fun h => by rw [h]⟩
  have hmem : a₁ ∈ Finset.univ.filter fun x => φ x = φ a₂ := by
    rw [← h]
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ a₁, rfl⟩
  exact (Finset.mem_filter.mp hmem).2

private noncomputable def finOrderIso {A : Type*} [Fintype A] [LinearOrder A] :
    Fin (Fintype.card A) ≃o A :=
  let e := (Finset.univ : Finset A).orderIsoOfFin Finset.card_univ
  { toFun := fun i => (e i).1
    invFun := fun a => e.symm ⟨a, Finset.mem_univ a⟩
    left_inv := fun i => by simp
    right_inv := fun a => by simp
    map_rel_iff' := fun {i j} => by
      change (e i).1 ≤ (e j).1 ↔ i ≤ j
      exact Subtype.coe_le_coe.trans e.map_rel_iff }

private noncomputable def liftCopyComap {W A B : Type*} [LinearOrder W] [LinearOrder A]
    [LinearOrder B] {F : SimpleGraph W} {H : SimpleGraph A} (e : B ≃o A)
    (f : OrderedIndCopy F H) : OrderedIndCopy F (H.comap e) :=
  OrderedIndCopy.ofStrictMono (fun w => e.symm (f w))
    (fun _ _ h => e.symm.strictMono (f.strictMono h))
    (fun {u v} => by simp [SimpleGraph.comap_adj])

private lemma liftCopyComap_apply {W A B : Type*} [LinearOrder W] [LinearOrder A]
    [LinearOrder B] {F : SimpleGraph W} {H : SimpleGraph A} (e : B ≃o A)
    (f : OrderedIndCopy F H) (w : W) :
    liftCopyComap e f w = e.symm (f w) := rfl

private lemma comap_orderIso_transfer {W A B : Type*} [LinearOrder W]
    [Finite A] [LinearOrder A] [LinearOrder B] {F : SimpleGraph W} {H : SimpleGraph A}
    (e : B ≃o A) (ℬ : Set (OrderedIndCopy F H)) (n : ℕ)
    (hne : ℬ.Nonempty) (hconf : IsConform F H ℬ n)
    (hcan : ∀ (φ : H.edgeSet → ℕ), IsHomogeneous ℬ φ →
      ∀ f ∈ ℬ, IsCanonical F (pullbackColoring f.toGraphEmbedding φ)) :
    let H' : SimpleGraph B := H.comap e
    let ℬ' : Set (OrderedIndCopy F H') := liftCopyComap e '' ℬ
    ℬ'.Nonempty ∧ IsConform F H' ℬ' n ∧
      ∀ {C : Type*} (φ : H'.edgeSet → C), IsHomogeneous ℬ' φ →
        ∀ g ∈ ℬ', IsCanonical F (pullbackColoring g.toGraphEmbedding φ) := by
  intro H' ℬ'
  let gIso : H' ≃g H :=
    { toEquiv := e.toEquiv
      map_rel_iff' := Iff.rfl }
  have hcomp_emb : ∀ f : OrderedIndCopy F H,
      gIso.toEmbedding.comp (liftCopyComap e f).toGraphEmbedding = f.toGraphEmbedding := by
    intro f; ext w; exact e.apply_symm_apply (f w)
  have hrange_eq : ∀ f : OrderedIndCopy F H,
      Set.range (liftCopyComap e f) = e.symm '' Set.range f := by
    intro f; ext x
    refine ⟨fun ⟨w, hw⟩ => ⟨f w, ⟨w, rfl⟩, hw⟩,
      fun ⟨y, ⟨w, hw⟩, hx⟩ => ⟨w, by change e.symm (f w) = x; rw [hw, hx]⟩⟩
  refine ⟨⟨_, ⟨hne.some, hne.some_mem, rfl⟩⟩, ⟨?_, ?_, ?_, ?_⟩, ?_⟩
  · rintro _ ⟨f₁, hf₁, rfl⟩ _ ⟨f₂, hf₂, rfl⟩ hne'
    have hfne : f₁ ≠ f₂ := fun h => hne' (congrArg (liftCopyComap e) h)
    have hcl := hconf.clean hf₁ hf₂ hfne
    rw [hrange_eq f₁, hrange_eq f₂]
    rcases hcl with hs | ⟨u, v, huv, hinter⟩
    · refine Or.inl fun x hx y hy => e.injective (hs ?_ ?_)
      · obtain ⟨u, hu₁, hu⟩ := hx.1; obtain ⟨v, hv₂, hv⟩ := hx.2
        exact ⟨by rw [← hu, e.apply_symm_apply]; exact hu₁,
          by rw [← hv, e.apply_symm_apply]; exact hv₂⟩
      · obtain ⟨u, hu₁, hu⟩ := hy.1; obtain ⟨v, hv₂, hv⟩ := hy.2
        exact ⟨by rw [← hu, e.apply_symm_apply]; exact hu₁,
          by rw [← hv, e.apply_symm_apply]; exact hv₂⟩
    · refine Or.inr ⟨e.symm u, e.symm v, by simpa [H'] using huv, ?_⟩
      rw [← Set.image_inter e.symm.injective, hinter, Set.image_pair]
  · have : Finite B := Finite.of_equiv A e.symm
    exact (cliqueNum_eq_of_copy_of_hom gIso.symm.toCopy gIso.toHom).trans hconf.cliqueNum_eq
  · rw [gIso.eoddGirth_eq]
    exact hconf.eoddGirth_ge
  · rintro _ ⟨f, hf, rfl⟩ x y hxy p hp ⟨v, hv_supp, hv_range⟩ hplen
    let p' := p.map gIso.toHom
    have hp'_path : p'.IsPath := hp.map gIso.injective
    have hv_supp' : gIso v ∈ p'.support :=
      Walk.support_map gIso.toHom p ▸ List.mem_map_of_mem hv_supp
    have hv_not' : gIso v ∉ Set.range f := by
      rintro ⟨w, hw⟩; apply hv_range; refine ⟨w, e.injective ?_⟩
      change e (liftCopyComap e f w) = e v
      rw [liftCopyComap_apply, e.apply_symm_apply]; exact hw
    have hx_eq : gIso (liftCopyComap e f x) = f x := e.apply_symm_apply (f x)
    have hy_eq : gIso (liftCopyComap e f y) = f y := e.apply_symm_apply (f y)
    let p'' := p'.copy hx_eq hy_eq
    have hp''_path : p''.IsPath :=
      { support_nodup := by rw [Walk.support_copy]; exact hp'_path.support_nodup
        edges_nodup := by rw [Walk.edges_copy]; exact hp'_path.edges_nodup }
    have hv_supp'' : gIso v ∈ p''.support := (Walk.support_copy p' hx_eq hy_eq).symm ▸ hv_supp'
    have hp''_len : p''.length = p.length :=
      (Walk.length_copy p' hx_eq hy_eq).trans (Walk.length_map gIso.toHom p)
    have hres := hconf.nInduced f hf hxy p'' hp''_path ⟨gIso v, hv_supp'', hv_not'⟩
      (hp''_len.symm ▸ hplen)
    exact hp''_len ▸ hres
  · rintro C φ hhom _ ⟨f, hf, rfl⟩
    have _ : Finite B := Finite.of_equiv A e.symm
    have _ : Finite H'.edgeSet := Subtype.finite
    obtain ⟨φₙ, hφₙ⟩ := natColoringOf φ
    let ψ : H.edgeSet → ℕ := pullbackColoring gIso.symm.toEmbedding φₙ
    have hψ_edge : ∀ (f' : OrderedIndCopy F H) (a : F.edgeSet),
        ψ (f'.mapEdge a) = φₙ ((liftCopyComap e f').mapEdge a) := by
      intro f' a
      dsimp only [ψ]
      rw [pullbackColoring_apply]
      congr 1; apply Subtype.ext
      rcases a with ⟨ep, _⟩
      induction ep using Sym2.ind with | _ u v =>
      change s(e.symm (f' u), e.symm (f' v)) = s(e.symm (f' u), e.symm (f' v))
      rfl
    have hhom_ψ : IsHomogeneous ℬ ψ := by
      intro f₁ hf₁ f₂ hf₂ a b
      rw [hψ_edge f₁ a, hψ_edge f₁ b, hψ_edge f₂ a, hψ_edge f₂ b, hφₙ, hφₙ]
      exact hhom _ ⟨f₁, hf₁, rfl⟩ _ ⟨f₂, hf₂, rfl⟩ a b
    have hcan_f := hcan ψ hhom_ψ f hf
    refine isCanonical_of_color_equiv (fun a b => ?_) hcan_f
    change ψ (f.mapEdge a) = ψ (f.mapEdge b) ↔
      φ ((liftCopyComap e f).mapEdge a) = φ ((liftCopyComap e f).mapEdge b)
    rw [hψ_edge f a, hψ_edge f b, hφₙ]

end Helpers

/-! ### 2. Index and Branch Packing for `prop:hom2canon` -/

section Hom2Canon

private inductive HomCanonIdx {W : Type*} [LinearOrder W] (F : SimpleGraph W) : Type _
  | sep (e₁ e₂ : OrderedEdge F) (h : IsSeparatedEdges e₁.toEdgeSet e₂.toEdgeSet)
  | ov (e₁ e₂ : OrderedEdge F) (h : IsOvertopEdges e₁.toEdgeSet e₂.toEdgeSet)
  | cr (e₁ e₂ : OrderedEdge F) (h : IsCrossingEdges e₁.toEdgeSet e₂.toEdgeSet)
  | pt (e₁ e₂ : OrderedEdge F) (h : IsPTwoEdges e₁.toEdgeSet e₂.toEdgeSet)
  | lc (e₁ e₂ : OrderedEdge F) (h : IsLCherryEdges e₁.toEdgeSet e₂.toEdgeSet)
  | rc (e₁ e₂ : OrderedEdge F) (h : IsRCherryEdges e₁.toEdgeSet e₂.toEdgeSet)
  | two (e₀ e₁ e₀' e₁' : OrderedEdge F)
      (hl : IsLCherryEdges e₀.toEdgeSet e₁.toEdgeSet)
      (hr : IsRCherryEdges e₀'.toEdgeSet e₁'.toEdgeSet)

private def homCanonIdxKey {W : Type*} [LinearOrder W] {F : SimpleGraph W} :
    HomCanonIdx F → Fin 7 ×ₗ (OrderedEdge F ×ₗ OrderedEdge F) ×ₗ (OrderedEdge F ×ₗ OrderedEdge F)
  | .sep e₁ e₂ _ => toLex (0, toLex (toLex (e₁, e₂), toLex (e₁, e₂)))
  | .ov e₁ e₂ _  => toLex (1, toLex (toLex (e₁, e₂), toLex (e₁, e₂)))
  | .cr e₁ e₂ _  => toLex (2, toLex (toLex (e₁, e₂), toLex (e₁, e₂)))
  | .pt e₁ e₂ _  => toLex (3, toLex (toLex (e₁, e₂), toLex (e₁, e₂)))
  | .lc e₁ e₂ _  => toLex (4, toLex (toLex (e₁, e₂), toLex (e₁, e₂)))
  | .rc e₁ e₂ _  => toLex (5, toLex (toLex (e₁, e₂), toLex (e₁, e₂)))
  | .two e₀ e₁ e₀' e₁' _ _ => toLex (6, toLex (toLex (e₀, e₁), toLex (e₀', e₁')))

private lemma homCanonIdxKey_injective {W : Type*} [LinearOrder W] {F : SimpleGraph W} :
    Function.Injective (homCanonIdxKey (F := F)) := by
  intro a b hab
  cases a <;> cases b <;> simp only [homCanonIdxKey] at hab
  all_goals replace hab := toLex.injective hab
  all_goals have hfst := congrArg Prod.fst hab; dsimp only at hfst
  all_goals first
    | exact absurd hfst (by decide)
    | (have hs := toLex.injective (congrArg Prod.snd hab)
       have h1 := toLex.injective (congrArg Prod.fst hs)
       obtain ⟨rfl, rfl⟩ := Prod.mk.inj h1; rfl)
    | (have hs := toLex.injective (congrArg Prod.snd hab)
       have h1 := toLex.injective (congrArg Prod.fst hs)
       have h2 := toLex.injective (congrArg Prod.snd hs)
       obtain ⟨rfl, rfl⟩ := Prod.mk.inj h1
       obtain ⟨rfl, rfl⟩ := Prod.mk.inj h2; rfl)

private def branchCond {W : Type*} [LinearOrder W] {F : SimpleGraph W}
    (i : HomCanonIdx F) (c : F.edgeSet → ℕ) : Prop :=
  match i with
  | .sep e₁ e₂ _ => c e₁.toEdgeSet = c e₂.toEdgeSet
  | .ov e₁ e₂ _  => c e₁.toEdgeSet = c e₂.toEdgeSet
  | .cr e₁ e₂ _  => c e₁.toEdgeSet = c e₂.toEdgeSet
  | .pt e₁ e₂ _  => c e₁.toEdgeSet = c e₂.toEdgeSet
  | .lc e₁ e₂ _  => c e₁.toEdgeSet = c e₂.toEdgeSet
  | .rc e₁ e₂ _  => c e₁.toEdgeSet = c e₂.toEdgeSet
  | .two e₀ e₁ e₀' e₁' _ _ =>
      c e₀.toEdgeSet = c e₁.toEdgeSet ∧ c e₀'.toEdgeSet = c e₁'.toEdgeSet ∧
        IsNonStrictMinColored F c ∧ IsNonStrictMaxColored F c

private def branchTarget {W : Type*} [LinearOrder W] {F : SimpleGraph W}
    (i : HomCanonIdx F) (c : F.edgeSet → ℕ) : Prop :=
  match i with
  | .sep _ _ _ => IsMonochromatic F c
  | .ov _ _ _  => IsMonochromatic F c
  | .cr _ _ _  => IsMonochromatic F c
  | .pt _ _ _  => IsMonochromatic F c
  | .lc _ _ _  => IsNonStrictMinColored F c
  | .rc _ _ _  => IsNonStrictMaxColored F c
  | .two _ _ _ _ _ _ => IsMonochromatic F c

private structure FinBranch {W : Type*} [LinearOrder W] (F : SimpleGraph W) (n : ℕ)
    (i : HomCanonIdx F) where
  card : ℕ
  graph : Subgraph (⊤ : SimpleGraph (Fin card))
  copies : Set (W ↪o Fin card)
  base : W ↪o Fin card
  base_mem : base ∈ copies
  isInd : ∀ φ ∈ copies, IsIndCopyIn graph F φ
  conform : IsConform F graph.coe (copySet graph F copies) n
  force : ∀ χ : graph.coe.edgeSet → ℕ,
    IsHomogeneous (copySet graph F copies) χ →
    branchCond i (pullbackColoring (isInd base base_mem).toOrderedIndCopy.toGraphEmbedding χ) →
    ∀ g ∈ copySet graph F copies, branchTarget i (pullbackColoring g.toGraphEmbedding χ)

private noncomputable def pushFinBranch {W A B : Type*} [LinearOrder W] [LinearOrder A]
    [LinearOrder B] {F : SimpleGraph W} {n : ℕ} {i : HomCanonIdx F} (η : A ↪o B)
    (G : Subgraph (⊤ : SimpleGraph A)) (C : Set (W ↪o A)) (ψ₀ : W ↪o A)
    [Finite G.verts] (hψ₀ : ψ₀ ∈ C) (hG : ∀ φ ∈ C, IsIndCopyIn G F φ)
    (hconf : IsConform F G.coe (copySet G F C) n)
    (hforce : ∀ χ₀ : G.coe.edgeSet → ℕ,
      IsHomogeneous (copySet G F C) χ₀ →
      branchCond i (pullbackColoring (hG ψ₀ hψ₀).toOrderedIndCopy.toGraphEmbedding χ₀) →
      ∀ g ∈ copySet G F C, branchTarget i (pullbackColoring g.toGraphEmbedding χ₀))
    {M : ℕ} (eB : B ≃o Fin M) : FinBranch F n i :=
  let η' : A ↪o Fin M := η.trans eB.toOrderEmbedding
  let G' : Subgraph (⊤ : SimpleGraph (Fin M)) := pushSubgraph η' G
  let C' : Set (W ↪o Fin M) := (fun φ : W ↪o A => φ.trans η') '' C
  let ψ₀' : W ↪o Fin M := ψ₀.trans η'
  let hψ₀' : ψ₀' ∈ C' := ⟨ψ₀, hψ₀, rfl⟩
  let hG' : ∀ φ ∈ C', IsIndCopyIn G' F φ := by
    rintro _ ⟨φ, hφ, rfl⟩; exact pushSubgraph_isIndCopyIn (hG φ hφ)
  let hconf' : IsConform F G'.coe (copySet G' F C') n := pushSubgraph_isConform hG hconf
  { card := M
    graph := G'
    copies := C'
    base := ψ₀'
    base_mem := hψ₀'
    isInd := hG'
    conform := hconf'
    force := by
      intro χ hhom hcond g hg
      let isoEmb : G.coe ↪g G'.coe :=
        { toFun := fun a => ⟨η' a.1, (pushSubgraph_verts η' G).symm ▸ ⟨a.1, a.2, rfl⟩⟩
          inj' := fun _ _ h => Subtype.ext (η'.injective (congrArg Subtype.val h))
          map_rel_iff' := fun {a b} => pushSubgraph_adj_apply η' G a.1 b.1 }
      let χ₀ : G.coe.edgeSet → ℕ := pullbackColoring isoEmb χ
      have hcomp : ∀ (φ : W ↪o A) (hφ : φ ∈ C) (hφ' : φ.trans η' ∈ C'),
          (hG' (φ.trans η') hφ').toOrderedIndCopy.toGraphEmbedding =
            isoEmb.comp (hG φ hφ).toOrderedIndCopy.toGraphEmbedding := by
        intro φ hφ hφ'
        refine DFunLike.ext _ _ fun w => Subtype.ext ?_
        rw [SimpleGraph.Embedding.coe_comp, Function.comp_apply,
          OrderedIndCopy.toGraphEmbedding_apply, OrderedIndCopy.toGraphEmbedding_apply,
          IsIndCopyIn.toOrderedIndCopy_apply]
        change η' (φ w) = η' ↑((hG φ hφ).toOrderedIndCopy w)
        rw [IsIndCopyIn.toOrderedIndCopy_apply]
      have hhom₀ : IsHomogeneous (copySet G F C) χ₀ := by
        intro f₁ hf₁ f₂ hf₂ a b
        rw [mem_copySet_iff] at hf₁ hf₂
        have hf₁_eq : f₁ = (hG f₁.valOrderEmbedding hf₁).toOrderedIndCopy :=
          OrderedIndCopy.valOrderEmbedding_injective rfl
        have hf₂_eq : f₂ = (hG f₂.valOrderEmbedding hf₂).toOrderedIndCopy :=
          OrderedIndCopy.valOrderEmbedding_injective rfl
        rw [hf₁_eq, hf₂_eq]
        have heq_m : ∀ (φ : W ↪o A) (hφ : φ ∈ C) (hφ' : φ.trans η' ∈ C') (e : F.edgeSet),
            χ₀ ((hG φ hφ).toOrderedIndCopy.mapEdge e) =
              χ ((hG' (φ.trans η') hφ').toOrderedIndCopy.mapEdge e) := fun φ hφ hφ' e => by
          change pullbackColoring (hG φ hφ).toOrderedIndCopy.toGraphEmbedding χ₀ e =
            pullbackColoring (hG' (φ.trans η') hφ').toOrderedIndCopy.toGraphEmbedding χ e
          rw [← pullbackColoring_comp_emb isoEmb, ← hcomp φ hφ hφ']
        rw [heq_m _ hf₁ ⟨_, hf₁, rfl⟩ a, heq_m _ hf₁ ⟨_, hf₁, rfl⟩ b,
          heq_m _ hf₂ ⟨_, hf₂, rfl⟩ a, heq_m _ hf₂ ⟨_, hf₂, rfl⟩ b]
        exact hhom _ ⟨_, hf₁, rfl⟩ _ ⟨_, hf₂, rfl⟩ a b
      have hpb₀ : pullbackColoring (hG ψ₀ hψ₀).toOrderedIndCopy.toGraphEmbedding χ₀ =
          pullbackColoring (hG' ψ₀' hψ₀').toOrderedIndCopy.toGraphEmbedding χ := by
        rw [← pullbackColoring_comp_emb isoEmb, ← hcomp ψ₀ hψ₀ hψ₀']
      have hcond₀ :
          branchCond i (pullbackColoring (hG ψ₀ hψ₀).toOrderedIndCopy.toGraphEmbedding χ₀) := by
        rwa [hpb₀]
      have hres := hforce χ₀ hhom₀ hcond₀
      obtain ⟨φ, hφ, hφ_eq⟩ := (mem_copySet_iff).mp hg
      have hg_eq : g = (hG' (φ.trans η') ⟨φ, hφ, rfl⟩).toOrderedIndCopy :=
        OrderedIndCopy.valOrderEmbedding_injective hφ_eq.symm
      rw [hg_eq, hcomp φ hφ ⟨φ, hφ, rfl⟩, pullbackColoring_comp_emb isoEmb]
      exact hres (hG φ hφ).toOrderedIndCopy hφ }

private noncomputable def makeFinBranch {W A : Type*} [LinearOrder W] [Finite A] [LinearOrder A]
    {F : SimpleGraph W} {n : ℕ} {i : HomCanonIdx F}
    (G : Subgraph (⊤ : SimpleGraph A)) (C : Set (W ↪o A)) (ψ₀ : W ↪o A)
    (hψ₀ : ψ₀ ∈ C) (hG : ∀ φ ∈ C, IsIndCopyIn G F φ)
    (hconf : IsConform F G.coe (copySet G F C) n)
    (hforce : ∀ χ₀ : G.coe.edgeSet → ℕ,
      IsHomogeneous (copySet G F C) χ₀ →
      branchCond i (pullbackColoring (hG ψ₀ hψ₀).toOrderedIndCopy.toGraphEmbedding χ₀) →
      ∀ g ∈ copySet G F C, branchTarget i (pullbackColoring g.toGraphEmbedding χ₀)) :
    FinBranch F n i := by
  let _ : Fintype A := Fintype.ofFinite A
  have : Finite G.verts := Subtype.finite
  exact pushFinBranch (RelEmbedding.refl _) G C ψ₀ hψ₀ hG hconf hforce finOrderIso.symm

private lemma finBranch_bound_le {W : Type*} (F : SimpleGraph W) (n : ℕ) :
    let k := max 9 (max (4 * n + 3) (2 * n + 5))
    max (8 : ℕ∞) (max (min (2 * F.eoddGirth) ((4 * n + 2 : ℕ) : ℕ∞)) ((2 * n + 4 : ℕ) : ℕ∞)) ≤ k ∧
    max (9 : ℕ∞) (max (min (2 * F.eoddGirth + 1) ((4 * n + 3 : ℕ) : ℕ∞))
      ((2 * n + 5 : ℕ) : ℕ∞)) ≤ k ∧
    max 3 (n + 1) ≤ k ∧
    max (5 : ℕ∞) (max (min (F.eoddGirth + 1) ((2 * n + 2 : ℕ) : ℕ∞)) ((n + 3 : ℕ) : ℕ∞)) ≤ k := by
  intro k
  have hk9 : 9 ≤ k := le_max_left _ _
  have hk4 : 4 * n + 3 ≤ k := (le_max_left _ _).trans (le_max_right _ _)
  have hk2 : 2 * n + 5 ≤ k := (le_max_right _ _).trans (le_max_right _ _)
  refine ⟨?_, ?_, ?_, ?_⟩
  · refine max_le (ENat.natCast_le_natCast.mpr (le_trans (by decide) hk9)) (max_le ?_ ?_)
    · exact (min_le_right _ _).trans
        (ENat.natCast_le_natCast.mpr (le_trans (by omega : 4 * n + 2 ≤ 4 * n + 3) hk4))
    · exact ENat.natCast_le_natCast.mpr (le_trans (by omega : 2 * n + 4 ≤ 2 * n + 5) hk2)
  · refine max_le (ENat.natCast_le_natCast.mpr hk9) (max_le ?_ ?_)
    · exact (min_le_right _ _).trans (ENat.natCast_le_natCast.mpr hk4)
    · exact ENat.natCast_le_natCast.mpr hk2
  · exact max_le (le_trans (by decide) hk9) (le_trans (by omega : n + 1 ≤ 2 * n + 5) hk2)
  · refine max_le (ENat.natCast_le_natCast.mpr (le_trans (by decide) hk9)) (max_le ?_ ?_)
    · exact (min_le_right _ _).trans
        (ENat.natCast_le_natCast.mpr (le_trans (by omega : 2 * n + 2 ≤ 2 * n + 5) hk2))
    · exact ENat.natCast_le_natCast.mpr (le_trans (by omega : n + 3 ≤ 2 * n + 5) hk2)

private lemma finite_extVert_local {A I W : Type*} [Finite A] [Finite I] [Finite W] :
    Finite (ExtVert A I W) := by
  have : Finite (I ×ₗ W) := Finite.of_equiv (I × W) toLex
  have : Finite (WithBot A × WithBot (I ×ₗ W)) := inferInstance
  exact Finite.of_equiv _ toLex

private noncomputable def buildFinBranch {W : Type*} [Fintype W] [LinearOrder W]
    (F : SimpleGraph W) (n : ℕ) (i : HomCanonIdx F) : FinBranch F n i := by
  let k := max 9 (max (4 * n + 3) (2 * n + 5))
  have hk2 : 2 ≤ k := by omega
  have hk4 : 4 ≤ k := by omega
  have hk1 : 1 ≤ k := by omega
  obtain ⟨hb8, hb9, hb3, hb5⟩ := finBranch_bound_le F n
  cases i with
  | sep e₁ e₂ hsep =>
    have : Finite (MatchingBranchIdx F e₁.toEdgeSet e₂.toEdgeSet) := Subtype.finite
    have : Finite (SeparatedBase W k) := Finite.of_equiv (W ⊕ (Fin k × Bool)) toLex
    have : Finite (ExtVert (SeparatedBase W k) (Fin (k + 2)) W) := finite_extVert_local
    have : Finite (ExtVert W (MatchingBranchIdx F e₁.toEdgeSet e₂.toEdgeSet)
        (ExtVert (SeparatedBase W k) (Fin (k + 2)) W)) := finite_extVert_local
    refine makeFinBranch
      (separatedSystemGraph F e₁.toEdgeSet e₂.toEdgeSet hsep k hk2)
      (separatedSystemCopies F e₁.toEdgeSet e₂.toEdgeSet hsep k hk2) extInl
      (extInl_mem_separatedSystemCopies F e₁.toEdgeSet e₂.toEdgeSet hsep k hk2)
      (separatedSystem_isIndCopyIn F e₁.toEdgeSet e₂.toEdgeSet hsep k hk2)
      (separatedSystem_isConform F e₁.toEdgeSet e₂.toEdgeSet hsep k hk2 n hb8)
      (fun χ₀ hhom hcond => separatedSystem_forcing F e₁.toEdgeSet e₂.toEdgeSet hsep k hk2 hhom
        ⟨_, extInl_mem_separatedSystemCopies F e₁.toEdgeSet e₂.toEdgeSet hsep k hk2, hcond⟩)
  | ov e₁ e₂ hov =>
    have : Finite (MatchingBranchIdx F e₁.toEdgeSet e₂.toEdgeSet) := Subtype.finite
    have : Finite (OvertopBase W k) := Finite.of_equiv (Fin k ⊕ (W ⊕ Fin k)) toLex
    have : Finite (ExtVert (OvertopBase W k) (Fin (k + 2)) W) := finite_extVert_local
    have : Finite (ExtVert W (MatchingBranchIdx F e₁.toEdgeSet e₂.toEdgeSet)
        (ExtVert (OvertopBase W k) (Fin (k + 2)) W)) := finite_extVert_local
    refine makeFinBranch
      (overtopSystemGraph F e₁.toEdgeSet e₂.toEdgeSet hov k hk2)
      (overtopSystemCopies F e₁.toEdgeSet e₂.toEdgeSet hov k hk2) extInl
      (extInl_mem_overtopSystemCopies F e₁.toEdgeSet e₂.toEdgeSet hov k hk2)
      (overtopSystem_isIndCopyIn F e₁.toEdgeSet e₂.toEdgeSet hov k hk2)
      (overtopSystem_isConform F e₁.toEdgeSet e₂.toEdgeSet hov k hk2 n hb8)
      (fun χ₀ hhom hcond => overtopSystem_forcing F e₁.toEdgeSet e₂.toEdgeSet hov k hk2 hhom
        ⟨_, extInl_mem_overtopSystemCopies F e₁.toEdgeSet e₂.toEdgeSet hov k hk2, hcond⟩)
  | cr e₁ e₂ hcr =>
    have : Finite (MatchingBranchIdx F e₁.toEdgeSet e₂.toEdgeSet) := Subtype.finite
    have : Finite (W ×ₗ Fin 3) := Finite.of_equiv (W × Fin 3) toLex
    have : Finite (CrossingBase W k) := Finite.of_equiv _ toLex
    have : Finite (ExtVert (CrossingBase W k) (Fin (k + 3)) W) := finite_extVert_local
    have : Finite (ExtVert W (MatchingBranchIdx F e₁.toEdgeSet e₂.toEdgeSet)
        (ExtVert (CrossingBase W k) (Fin (k + 3)) W)) := finite_extVert_local
    refine makeFinBranch
      (crossingSystemGraph F e₁.toEdgeSet e₂.toEdgeSet hcr k hk2)
      (crossingSystemCopies F e₁.toEdgeSet e₂.toEdgeSet hcr k hk2) extInl
      (extInl_mem_crossingSystemCopies F e₁.toEdgeSet e₂.toEdgeSet hcr k hk2)
      (crossingSystem_isIndCopyIn F e₁.toEdgeSet e₂.toEdgeSet hcr k hk2)
      (crossingSystem_isConform F e₁.toEdgeSet e₂.toEdgeSet hcr k hk2 n hb8)
      (fun χ₀ hhom hcond => crossingSystem_forcing F e₁.toEdgeSet e₂.toEdgeSet hcr k hk2 hhom
        ⟨_, extInl_mem_crossingSystemCopies F e₁.toEdgeSet e₂.toEdgeSet hcr k hk2, hcond⟩)
  | pt e₁ e₂ hp2 =>
    have : Finite (PTwoBranchIdx F e₁.toEdgeSet e₂.toEdgeSet) := Subtype.finite
    have : Finite (PTwoBase W k) := Finite.of_equiv (W ⊕ Fin k) toLex
    have : Finite (ExtVert (PTwoBase W k) (Fin (k + 3)) W) := finite_extVert_local
    have : Finite (ExtVert W (PTwoBranchIdx F e₁.toEdgeSet e₂.toEdgeSet)
        (ExtVert (PTwoBase W k) (Fin (k + 3)) W)) := finite_extVert_local
    refine makeFinBranch
      (ptwoSystemGraph F e₁.toEdgeSet e₂.toEdgeSet hp2 k hk4)
      (ptwoSystemCopies F e₁.toEdgeSet e₂.toEdgeSet hp2 k hk4) extInl
      (extInl_mem_ptwoSystemCopies F e₁.toEdgeSet e₂.toEdgeSet hp2 k hk4)
      (ptwoSystem_isIndCopyIn F e₁.toEdgeSet e₂.toEdgeSet hp2 k hk4)
      (ptwoSystem_isConform F e₁.toEdgeSet e₂.toEdgeSet hp2 k hk4 n hb9)
      (fun χ₀ hhom hcond => ptwoSystem_forcing F e₁.toEdgeSet e₂.toEdgeSet hp2 k hk4 hhom
        ⟨_, extInl_mem_ptwoSystemCopies F e₁.toEdgeSet e₂.toEdgeSet hp2 k hk4, hcond⟩)
  | lc e₁ e₂ hlch =>
    have : Finite (OrderedEdge F ×ₗ OrderedEdge F) := Finite.of_equiv _ toLex
    have : Finite (LCherryBranchIdx F) := Subtype.finite
    have : Finite (LCherryBase W k) := Finite.of_equiv (W ⊕ Fin k) toLex
    have : Finite (ExtVert (LCherryBase W k) (Fin (k + 2)) W) := finite_extVert_local
    have : Finite (ExtVert W (LCherryBranchIdx F)
        (ExtVert (LCherryBase W k) (Fin (k + 2)) W)) := finite_extVert_local
    refine makeFinBranch
      (lcherrySystemGraph F e₁.toEdgeSet e₂.toEdgeSet hlch k hk1)
      (lcherrySystemCopies F e₁.toEdgeSet e₂.toEdgeSet hlch k hk1) extInl
      (lcherryBaseCopy_mem F e₁.toEdgeSet e₂.toEdgeSet hlch k hk1)
      (lcherrySystem_isIndCopyIn F e₁.toEdgeSet e₂.toEdgeSet hlch k hk1)
      (lcherrySystem_isConform F e₁.toEdgeSet e₂.toEdgeSet hlch k n hb3)
      (fun χ₀ hhom hcond => lcherrySystem_forcing F e₁.toEdgeSet e₂.toEdgeSet hlch k hk1 hhom
        ⟨_, lcherryBaseCopy_mem F e₁.toEdgeSet e₂.toEdgeSet hlch k hk1, hcond⟩)
  | rc e₁ e₂ hrch =>
    have : Finite Wᵒᵈ := Finite.of_equiv W OrderDual.toDual
    have : Finite (OrderedEdge (F.comap OrderDual.ofDual) ×ₗ
        OrderedEdge (F.comap OrderDual.ofDual)) := Finite.of_equiv _ toLex
    have : Finite (LCherryBranchIdx (F.comap OrderDual.ofDual)) := Subtype.finite
    have : Finite (LCherryBase Wᵒᵈ k) := Finite.of_equiv (Wᵒᵈ ⊕ Fin k) toLex
    have : Finite (ExtVert (LCherryBase Wᵒᵈ k) (Fin (k + 2)) Wᵒᵈ) := finite_extVert_local
    have : Finite (ExtVert Wᵒᵈ (LCherryBranchIdx (F.comap OrderDual.ofDual))
        (ExtVert (LCherryBase Wᵒᵈ k) (Fin (k + 2)) Wᵒᵈ)) := finite_extVert_local
    have : Finite (RCherryVert W F k) := Finite.of_equiv _ OrderDual.toDual
    refine makeFinBranch
      (rcherrySystemGraph F e₁.toEdgeSet e₂.toEdgeSet hrch k hk1)
      (rcherrySystemCopies F e₁.toEdgeSet e₂.toEdgeSet hrch k hk1)
      (rcherryBaseCopy F k)
      (rcherryBaseCopy_mem F e₁.toEdgeSet e₂.toEdgeSet hrch k hk1)
      (rcherrySystem_isIndCopyIn F e₁.toEdgeSet e₂.toEdgeSet hrch k hk1)
      (rcherrySystem_isConform F e₁.toEdgeSet e₂.toEdgeSet hrch k n hb3)
      (fun χ₀ hhom hcond => rcherrySystem_forcing F e₁.toEdgeSet e₂.toEdgeSet hrch k hk1 hhom
        ⟨_, rcherryBaseCopy_mem F e₁.toEdgeSet e₂.toEdgeSet hrch k hk1, hcond⟩)
  | two e₀ e₁ e₀' e₁' hlch hrch =>
    have : Finite (TwoCherryBranchIdx F e₀.toEdgeSet e₁.toEdgeSet) := Subtype.finite
    have : Finite (TwoCherryBase W k) :=
      Finite.of_equiv (Fin (k - 1) ⊕ (W ⊕ Fin (k - 1))) toLex
    have : Finite (ExtVert (TwoCherryBase W k) (Fin (2 * k + 1)) W) := finite_extVert_local
    have : Finite (ExtVert W (TwoCherryBranchIdx F e₀.toEdgeSet e₁.toEdgeSet)
        (ExtVert (TwoCherryBase W k) (Fin (2 * k + 1)) W)) := finite_extVert_local
    refine makeFinBranch
      (twoMonoCherriesSystemGraph F e₀.toEdgeSet e₁.toEdgeSet hlch
        e₀'.toEdgeSet e₁'.toEdgeSet hrch k hk2)
      (twoMonoCherriesSystemCopies F e₀.toEdgeSet e₁.toEdgeSet hlch
        e₀'.toEdgeSet e₁'.toEdgeSet hrch k hk2) extInl
      (extInl_mem_twoMonoCherriesSystemCopies F e₀.toEdgeSet e₁.toEdgeSet hlch
        e₀'.toEdgeSet e₁'.toEdgeSet hrch k hk2)
      (twoMonoCherriesSystem_isIndCopyIn F e₀.toEdgeSet e₁.toEdgeSet hlch
        e₀'.toEdgeSet e₁'.toEdgeSet hrch k hk2)
      (twoMonoCherriesSystem_isConform F e₀.toEdgeSet e₁.toEdgeSet hlch
        e₀'.toEdgeSet e₁'.toEdgeSet hrch k hk2 n hb5)
      (fun χ₀ hhom hcond => twoMonoCherriesSystem_forcing F e₀.toEdgeSet e₁.toEdgeSet hlch
        e₀'.toEdgeSet e₁'.toEdgeSet hrch k hk2 hhom
        ⟨_, extInl_mem_twoMonoCherriesSystemCopies F e₀.toEdgeSet e₁.toEdgeSet hlch
          e₀'.toEdgeSet e₁'.toEdgeSet hrch k hk2, hcond.1⟩
        ⟨_, extInl_mem_twoMonoCherriesSystemCopies F e₀.toEdgeSet e₁.toEdgeSet hlch
          e₀'.toEdgeSet e₁'.toEdgeSet hrch k hk2, hcond.2.1⟩
        hcond.2.2.1 hcond.2.2.2)

private lemma exists_conform_hom_canonical_nat {W : Type*} [Finite W] [LinearOrder W]
    (F : SimpleGraph W) (n : ℕ) :
    ∃ (V : Type) (_ : Fintype V) (_ : LinearOrder V) (B : SimpleGraph V)
      (ℬ_F : Set (OrderedIndCopy F B)),
      ℬ_F.Nonempty ∧ IsConform F B ℬ_F n ∧
      ∀ (φ : B.edgeSet → ℕ), IsHomogeneous ℬ_F φ →
        ∀ f ∈ ℬ_F, IsCanonical F (pullbackColoring f.toGraphEmbedding φ) := by
  let _ : Fintype W := Fintype.ofFinite W
  let _ : Finite (OrderedEdge F ×ₗ OrderedEdge F) := Finite.of_equiv _ toLex
  let _ : Finite ((OrderedEdge F ×ₗ OrderedEdge F) ×ₗ (OrderedEdge F ×ₗ OrderedEdge F)) :=
    Finite.of_equiv _ toLex
  let _ : Finite (Fin 7 ×ₗ (OrderedEdge F ×ₗ OrderedEdge F) ×ₗ (OrderedEdge F ×ₗ OrderedEdge F)) :=
    Finite.of_equiv _ toLex
  let _ : Finite (HomCanonIdx F) := Finite.of_injective homCanonIdxKey homCanonIdxKey_injective
  let _ : Fintype (HomCanonIdx F) := Fintype.ofFinite (HomCanonIdx F)
  let _ : LinearOrder (HomCanonIdx F) :=
    LinearOrder.lift' homCanonIdxKey homCanonIdxKey_injective
  let raw : ∀ i : HomCanonIdx F, FinBranch F n i := buildFinBranch F n
  let N : ℕ := Finset.univ.sup fun i : HomCanonIdx F => (raw i).card
  let pad : ∀ i : HomCanonIdx F, FinBranch F n i := fun i =>
    let emb : Fin (raw i).card ↪o Fin N :=
      Fin.castLEOrderEmb (Finset.le_sup (f := fun j => (raw j).card) (Finset.mem_univ i))
    have : Finite (raw i).graph.verts := Subtype.finite
    pushFinBranch emb (raw i).graph (raw i).copies (raw i).base (raw i).base_mem
      (raw i).isInd (raw i).conform (raw i).force (OrderIso.refl (Fin N))
  let Bf : HomCanonIdx F → Subgraph (⊤ : SimpleGraph (Fin N)) := fun i => (pad i).graph
  let ℬf : HomCanonIdx F → Set (W ↪o Fin N) := fun i => (pad i).copies
  let ψ₀ : HomCanonIdx F → (W ↪o Fin N) := fun i => (pad i).base
  let hψ₀ : ∀ i, ψ₀ i ∈ ℬf i := fun i => (pad i).base_mem
  let hBf : ∀ i, ∀ φ ∈ ℬf i, IsIndCopyIn (Bf i) F φ := fun i => (pad i).isInd
  let U : Subgraph (⊤ : SimpleGraph (ExtVert W (HomCanonIdx F) (Fin N))) :=
    branchUnionGraph F Bf ψ₀
  let ℬU : Set (W ↪o ExtVert W (HomCanonIdx F) (Fin N)) := branchUnionCopies ℬf ψ₀
  have hU_ind : ∀ φ ∈ ℬU, IsIndCopyIn U F φ := branchUnion_isIndCopyIn hψ₀ hBf
  have hU_conf : IsConform F U.coe (copySet U F ℬU) n :=
    branchUnion_isConform hψ₀ hBf fun i => (pad i).conform
  let f₀ : OrderedIndCopy F U.coe :=
    (hU_ind extInl (extInl_mem_branchUnionCopies ℬf ψ₀)).toOrderedIndCopy
  have hf₀_mem : f₀ ∈ copySet U F ℬU := extInl_mem_branchUnionCopies ℬf ψ₀
  have hU_can : ∀ (φ : U.coe.edgeSet → ℕ), IsHomogeneous (copySet U F ℬU) φ →
      ∀ f ∈ copySet U F ℬU, IsCanonical F (pullbackColoring f.toGraphEmbedding φ) := by
    intro φ hhom f hf
    refine isCanonical_pullback_of_isHomogeneous hhom hf₀_mem ?_ hf
    let c₀ : F.edgeSet → ℕ := pullbackColoring f₀.toGraphEmbedding φ
    have htrigger : ∀ i : HomCanonIdx F, branchCond i c₀ → branchTarget i c₀ := by
      intro i hcond
      let χ := pullbackColoring (branchUnionEmb hψ₀ hBf i) φ
      have hχ_hom := branchUnion_pullback_isHomogeneous hψ₀ hBf hhom i
      have hmap₀ : ∀ e : F.edgeSet,
          pullbackColoring (hBf i (ψ₀ i) (hψ₀ i)).toOrderedIndCopy.toGraphEmbedding χ e =
            c₀ e := fun e => by
        change χ ((hBf i (ψ₀ i) (hψ₀ i)).toOrderedIndCopy.mapEdge e) = φ (f₀.mapEdge e)
        exact branchUnion_pullback_mapEdge_extInl hψ₀ hBf φ i e
      have hpb₀ :
          pullbackColoring (hBf i (ψ₀ i) (hψ₀ i)).toOrderedIndCopy.toGraphEmbedding χ = c₀ :=
        funext hmap₀
      have hcond' : branchCond i (pullbackColoring
          ((pad i).isInd (pad i).base (pad i).base_mem).toOrderedIndCopy.toGraphEmbedding
          χ) := by
        change branchCond i
          (pullbackColoring (hBf i (ψ₀ i) (hψ₀ i)).toOrderedIndCopy.toGraphEmbedding χ)
        rwa [hpb₀]
      have hres := (pad i).force χ hχ_hom hcond'
        (hBf i (ψ₀ i) (hψ₀ i)).toOrderedIndCopy
        ((hBf i (ψ₀ i) (hψ₀ i)).toOrderedIndCopy_mem_copySet (hψ₀ i))
      change branchTarget i
        (pullbackColoring (hBf i (ψ₀ i) (hψ₀ i)).toOrderedIndCopy.toGraphEmbedding χ) at hres
      rwa [hpb₀] at hres
    by_cases hrain : IsRainbow F c₀
    · exact Or.inr (Or.inr (Or.inr hrain))
    · rw [isRainbow_def] at hrain; simp only [Function.Injective, not_forall] at hrain
      obtain ⟨e₁, e₂, heq, hne⟩ := hrain
      have hmono_of_noncherry : ∀ a b : F.edgeSet, c₀ a = c₀ b →
          (IsSeparatedEdges a b ∨ IsOvertopEdges a b ∨ IsCrossingEdges a b ∨ IsPTwoEdges a b) →
          IsMonochromatic F c₀ := by
        intro a b hab hcases
        rcases hcases with hs | ho | hc | hp
        · exact htrigger (.sep (OrderedEdge.ofEdgeSet a) (OrderedEdge.ofEdgeSet b)
            (by simpa [OrderedEdge.toEdgeSet_ofEdgeSet] using hs))
            (by simpa [branchCond, OrderedEdge.toEdgeSet_ofEdgeSet] using hab)
        · exact htrigger (.ov (OrderedEdge.ofEdgeSet a) (OrderedEdge.ofEdgeSet b)
            (by simpa [OrderedEdge.toEdgeSet_ofEdgeSet] using ho))
            (by simpa [branchCond, OrderedEdge.toEdgeSet_ofEdgeSet] using hab)
        · exact htrigger (.cr (OrderedEdge.ofEdgeSet a) (OrderedEdge.ofEdgeSet b)
            (by simpa [OrderedEdge.toEdgeSet_ofEdgeSet] using hc))
            (by simpa [branchCond, OrderedEdge.toEdgeSet_ofEdgeSet] using hab)
        · exact htrigger (.pt (OrderedEdge.ofEdgeSet a) (OrderedEdge.ofEdgeSet b)
            (by simpa [OrderedEdge.toEdgeSet_ofEdgeSet] using hp))
            (by simpa [branchCond, OrderedEdge.toEdgeSet_ofEdgeSet] using hab)
      have htrig_lc : ∀ u₀ u₁ : F.edgeSet, IsLCherryEdges u₀ u₁ → c₀ u₀ = c₀ u₁ →
          IsNonStrictMinColored F c₀ := fun u₀ u₁ hu huv =>
        htrigger (.lc (OrderedEdge.ofEdgeSet u₀) (OrderedEdge.ofEdgeSet u₁)
          (by simpa [OrderedEdge.toEdgeSet_ofEdgeSet] using hu))
          (by simpa [branchCond, OrderedEdge.toEdgeSet_ofEdgeSet] using huv)
      have htrig_rc : ∀ u₀ u₁ : F.edgeSet, IsRCherryEdges u₀ u₁ → c₀ u₀ = c₀ u₁ →
          IsNonStrictMaxColored F c₀ := fun u₀ u₁ hu huv =>
        htrigger (.rc (OrderedEdge.ofEdgeSet u₀) (OrderedEdge.ofEdgeSet u₁)
          (by simpa [OrderedEdge.toEdgeSet_ofEdgeSet] using hu))
          (by simpa [branchCond, OrderedEdge.toEdgeSet_ofEdgeSet] using huv)
      have htrig_two : ∀ u₀ u₁ v₀ v₁ : F.edgeSet, IsLCherryEdges u₀ u₁ → IsRCherryEdges v₀ v₁ →
          c₀ u₀ = c₀ u₁ → c₀ v₀ = c₀ v₁ → IsNonStrictMinColored F c₀ →
          IsNonStrictMaxColored F c₀ → IsMonochromatic F c₀ :=
        fun u₀ u₁ v₀ v₁ hl hr hul hvr hm hx =>
          htrigger (.two (OrderedEdge.ofEdgeSet u₀) (OrderedEdge.ofEdgeSet u₁)
            (OrderedEdge.ofEdgeSet v₀) (OrderedEdge.ofEdgeSet v₁)
            (by simpa [OrderedEdge.toEdgeSet_ofEdgeSet] using hl)
            (by simpa [OrderedEdge.toEdgeSet_ofEdgeSet] using hr))
            (by simpa [branchCond, OrderedEdge.toEdgeSet_ofEdgeSet] using ⟨hul, hvr, hm, hx⟩)
      have hlch : ∀ u₀ u₁ : F.edgeSet, IsLCherryEdges u₀ u₁ → c₀ u₀ = c₀ u₁ →
          IsCanonical F c₀ := by
        intro u₀ u₁ hu huv
        have hnsm := htrig_lc u₀ u₁ hu huv
        by_cases hmin : IsMinColored F c₀
        · exact Or.inr (Or.inl hmin)
        · rw [isMinColored_def] at hmin; simp only [not_forall] at hmin
          obtain ⟨a, b, hiff⟩ := hmin
          have hne_ab : a ≠ b := fun h => hiff (by simp [h])
          have hab_eq : c₀ a = c₀ b := by
            by_contra hnc
            exact hiff ⟨fun h => (hnc h).elim, fun h => (hnc (hnsm a b h)).elim⟩
          have hmin_ne : edgeMin a.1 ≠ edgeMin b.1 := by
            intro hmeq; exact hiff ⟨fun _ => hmeq, fun _ => hab_eq⟩
          rcases distinct_edges_pattern_cases hne_ab with
            (hp | hp) | (hp | hp) | (hp | hp) | (hp | hp) | (hp | hp) | (hp | hp)
          · exact Or.inl (hmono_of_noncherry a b hab_eq (Or.inl hp))
          · exact Or.inl (hmono_of_noncherry b a hab_eq.symm (Or.inl hp))
          · exact Or.inl (hmono_of_noncherry a b hab_eq (Or.inr (Or.inl hp)))
          · exact Or.inl (hmono_of_noncherry b a hab_eq.symm (Or.inr (Or.inl hp)))
          · exact Or.inl (hmono_of_noncherry a b hab_eq (Or.inr (Or.inr (Or.inl hp))))
          · exact Or.inl (hmono_of_noncherry b a hab_eq.symm (Or.inr (Or.inr (Or.inl hp))))
          · exact Or.inl (hmono_of_noncherry a b hab_eq (Or.inr (Or.inr (Or.inr hp))))
          · exact Or.inl (hmono_of_noncherry b a hab_eq.symm (Or.inr (Or.inr (Or.inr hp))))
          · exact (hmin_ne (isLCherryEdges_iff.mp hp).1).elim
          · exact (hmin_ne (isLCherryEdges_iff.mp hp).1.symm).elim
          · exact Or.inl (htrig_two u₀ u₁ a b hu hp huv hab_eq hnsm (htrig_rc a b hp hab_eq))
          · exact Or.inl (htrig_two u₀ u₁ b a hu hp huv hab_eq.symm hnsm
              (htrig_rc b a hp hab_eq.symm))
      have hrch : ∀ u₀' u₁' : F.edgeSet, IsRCherryEdges u₀' u₁' → c₀ u₀' = c₀ u₁' →
          IsCanonical F c₀ := by
        intro u₀' u₁' hu huv
        have hnsx := htrig_rc u₀' u₁' hu huv
        by_cases hmax : IsMaxColored F c₀
        · exact Or.inr (Or.inr (Or.inl hmax))
        · rw [isMaxColored_def] at hmax; simp only [not_forall] at hmax
          obtain ⟨a, b, hiff⟩ := hmax
          have hne_ab : a ≠ b := fun h => hiff (by simp [h])
          have hab_eq : c₀ a = c₀ b := by
            by_contra hnc
            exact hiff ⟨fun h => (hnc h).elim, fun h => (hnc (hnsx a b h)).elim⟩
          have hmax_ne : edgeMax a.1 ≠ edgeMax b.1 := by
            intro hmeq; exact hiff ⟨fun _ => hmeq, fun _ => hab_eq⟩
          rcases distinct_edges_pattern_cases hne_ab with
            (hp | hp) | (hp | hp) | (hp | hp) | (hp | hp) | (hp | hp) | (hp | hp)
          · exact Or.inl (hmono_of_noncherry a b hab_eq (Or.inl hp))
          · exact Or.inl (hmono_of_noncherry b a hab_eq.symm (Or.inl hp))
          · exact Or.inl (hmono_of_noncherry a b hab_eq (Or.inr (Or.inl hp)))
          · exact Or.inl (hmono_of_noncherry b a hab_eq.symm (Or.inr (Or.inl hp)))
          · exact Or.inl (hmono_of_noncherry a b hab_eq (Or.inr (Or.inr (Or.inl hp))))
          · exact Or.inl (hmono_of_noncherry b a hab_eq.symm (Or.inr (Or.inr (Or.inl hp))))
          · exact Or.inl (hmono_of_noncherry a b hab_eq (Or.inr (Or.inr (Or.inr hp))))
          · exact Or.inl (hmono_of_noncherry b a hab_eq.symm (Or.inr (Or.inr (Or.inr hp))))
          · exact Or.inl (htrig_two a b u₀' u₁' hp hu hab_eq huv (htrig_lc a b hp hab_eq) hnsx)
          · exact Or.inl (htrig_two b a u₀' u₁' hp hu hab_eq.symm huv
              (htrig_lc b a hp hab_eq.symm) hnsx)
          · exact (hmax_ne (isRCherryEdges_iff.mp hp).1).elim
          · exact (hmax_ne (isRCherryEdges_iff.mp hp).1.symm).elim
      rcases distinct_edges_pattern_cases hne with
        (h | h) | (h | h) | (h | h) | (h | h) | (h | h) | (h | h)
      · exact Or.inl (hmono_of_noncherry e₁ e₂ heq (Or.inl h))
      · exact Or.inl (hmono_of_noncherry e₂ e₁ heq.symm (Or.inl h))
      · exact Or.inl (hmono_of_noncherry e₁ e₂ heq (Or.inr (Or.inl h)))
      · exact Or.inl (hmono_of_noncherry e₂ e₁ heq.symm (Or.inr (Or.inl h)))
      · exact Or.inl (hmono_of_noncherry e₁ e₂ heq (Or.inr (Or.inr (Or.inl h))))
      · exact Or.inl (hmono_of_noncherry e₂ e₁ heq.symm (Or.inr (Or.inr (Or.inl h))))
      · exact Or.inl (hmono_of_noncherry e₁ e₂ heq (Or.inr (Or.inr (Or.inr h))))
      · exact Or.inl (hmono_of_noncherry e₂ e₁ heq.symm (Or.inr (Or.inr (Or.inr h))))
      · exact hlch e₁ e₂ h heq
      · exact hlch e₂ e₁ h heq.symm
      · exact hrch e₁ e₂ h heq
      · exact hrch e₂ e₁ h heq.symm
  have _ : Finite (ExtVert W (HomCanonIdx F) (Fin N)) := finite_extVert_local
  have _ : Finite U.verts := Subtype.finite
  let _ : Fintype U.verts := Fintype.ofFinite U.verts
  obtain ⟨hne, hconf', hcan'⟩ := comap_orderIso_transfer finOrderIso (copySet U F ℬU) n
    ⟨f₀, hf₀_mem⟩ hU_conf hU_can
  exact ⟨Fin (Fintype.card U.verts), inferInstance, inferInstance, U.coe.comap finOrderIso,
    liftCopyComap finOrderIso '' copySet U F ℬU, hne, hconf', fun φ hhom f hf =>
      hcan' φ hhom f hf⟩

end Hom2Canon

/-! ### 3. Main Results (`prop:hom2canon`, `thm:main`, `thm:main-simple`) -/

section MainResults

/-- Proposition 2.5 (`prop:hom2canon`): for every finite ordered graph `F` and every `n ≥ 1`,
there exists a finite ordered `n`-conform `F`-system `(B, ℬ_F)` with `ℬ_F ≠ ∅` such that every
`ℬ_F`-homogeneous edge coloring of `B` colors all copies in `ℬ_F` canonically. -/
theorem exists_conform_hom_canonical {W : Type*} [Finite W] [LinearOrder W]
    (F : SimpleGraph W) (n : ℕ) (hn : 1 ≤ n) :
    ∃ (V : Type) (_ : Fintype V) (_ : LinearOrder V) (B : SimpleGraph V)
      (ℬ_F : Set (OrderedIndCopy F B)),
      ℬ_F.Nonempty ∧ IsConform F B ℬ_F n ∧
      ∀ {C : Type*} (φ : B.edgeSet → C), IsHomogeneous ℬ_F φ →
        ∀ f ∈ ℬ_F, IsCanonical F (pullbackColoring f.toGraphEmbedding φ) := by
  let _ := hn
  classical
  obtain ⟨V, hVfin, hVord, B, ℬ_F, hne, hconf, hcan⟩ := exists_conform_hom_canonical_nat F n
  refine ⟨V, hVfin, hVord, B, ℬ_F, hne, hconf, fun {C} φ hhom f hf => ?_⟩
  have _ : Finite B.edgeSet := Subtype.finite
  obtain ⟨ψ, hψ⟩ := natColoringOf φ
  have hhom_ψ : IsHomogeneous ℬ_F ψ := fun f₁ hf₁ f₂ hf₂ a b => by
    rw [hψ, hψ]
    exact hhom f₁ hf₁ f₂ hf₂ a b
  refine isCanonical_of_color_equiv (fun e₁ e₂ => ?_) (hcan ψ hhom_ψ f hf)
  rw [pullbackColoring_apply, pullbackColoring_apply, pullbackColoring_apply,
    pullbackColoring_apply]
  exact hψ _ _

/-- Theorem 2.4 (`thm:main`): for every finite ordered graph `F` and every `n ≥ 1`, there exists
a finite `n`-conform ordered `F`-system `(H, ℋ_F)` satisfying `ℋ_F ⟶^* (F)`. -/
theorem exists_conform_canRamsey {W : Type*} [Finite W] [LinearOrder W]
    (F : SimpleGraph W) (n : ℕ) (hn : 1 ≤ n) :
    ∃ (V : Type) (_ : Fintype V) (_ : LinearOrder V) (H : SimpleGraph V)
      (ℋ_F : Set (OrderedIndCopy F H)),
      IsConform F H ℋ_F n ∧ CanRamsey ℋ_F := by
  classical
  have : Fintype W := Fintype.ofFinite W
  have : Fintype F.edgeSet := Fintype.ofFinite F.edgeSet
  obtain ⟨V₁, hV₁fin, hV₁ord, B, ℬ_F, hBne, hBconf, hBcan⟩ := exists_conform_hom_canonical F n hn
  let RelSet := { S : Finset (F.edgeSet × F.edgeSet) // Equivalence fun a b => (a, b) ∈ S }
  let r : ℕ := Fintype.card RelSet
  let eRel : RelSet ≃ Fin r := Fintype.equivFin RelSet
  let sys : OrderedFSystem F B := ⟨ℬ_F⟩
  obtain ⟨V₂, hV₂fin, hV₂ord, H, cong, _, hmono, hHconf, _⟩ :=
    exists_conform_ordered_conglomerate sys n r hn hBconf
  refine ⟨V₂, hV₂fin, hV₂ord, H, cong.copiesF, hHconf, fun φ => ?_⟩
  let pat : cong.copiesF → Fin r := fun g =>
    eRel ⟨Finset.univ.filter fun p => φ (g.1.mapEdge p.1) = φ (g.1.mapEdge p.2),
      ⟨fun a => Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩,
       fun hab => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hab).2.symm⟩,
       fun hab hbc => Finset.mem_filter.mpr ⟨Finset.mem_univ _,
         (Finset.mem_filter.mp hab).2.trans (Finset.mem_filter.mp hbc).2⟩⟩⟩
  obtain ⟨ι, hι, hι_mono⟩ := hmono pat
  let φ_B : B.edgeSet → ℕ := pullbackColoring ι.toGraphEmbedding φ
  have hhom : IsHomogeneous ℬ_F φ_B := by
    intro f₁ hf₁ f₂ hf₂ a b
    have hpat_eq := hι_mono f₁ hf₁ f₂ hf₂
    have hset_eq : Finset.univ.filter (fun p : F.edgeSet × F.edgeSet =>
          φ ((ι.comp f₁).mapEdge p.1) = φ ((ι.comp f₁).mapEdge p.2)) =
        Finset.univ.filter (fun p : F.edgeSet × F.edgeSet =>
          φ ((ι.comp f₂).mapEdge p.1) = φ ((ι.comp f₂).mapEdge p.2)) :=
      congrArg Subtype.val (eRel.injective hpat_eq)
    have hiff : φ ((ι.comp f₁).mapEdge a) = φ ((ι.comp f₁).mapEdge b) ↔
        φ ((ι.comp f₂).mapEdge a) = φ ((ι.comp f₂).mapEdge b) := by
      have hm1 : (a, b) ∈ Finset.univ.filter (fun p : F.edgeSet × F.edgeSet =>
            φ ((ι.comp f₁).mapEdge p.1) = φ ((ι.comp f₁).mapEdge p.2)) ↔
          (a, b) ∈ Finset.univ.filter (fun p : F.edgeSet × F.edgeSet =>
            φ ((ι.comp f₂).mapEdge p.1) = φ ((ι.comp f₂).mapEdge p.2)) := by rw [hset_eq]
      simpa using hm1
    have hpb : ∀ (g : OrderedIndCopy F B) (e : F.edgeSet),
        φ_B (g.mapEdge e) = φ ((ι.comp g).mapEdge e) := fun g e => by
      change φ (ι.mapEdge (g.mapEdge e)) = φ ((ι.comp g).mapEdge e)
      rw [OrderedIndCopy.mapEdge_comp]
    rw [hpb f₁ a, hpb f₁ b, hpb f₂ a, hpb f₂ b]
    exact hiff
  obtain ⟨f₀, hf₀⟩ := hBne
  have hcan_B := hBcan φ_B hhom f₀ hf₀
  refine ⟨ι.comp f₀, (cong.isInducedSubsystem ι hι f₀).mpr hf₀, ?_⟩
  simpa [φ_B, pullbackColoring_comp] using hcan_B

/-- Theorem 1.1 (`thm:main-simple`): for every finite ordered graph `F`, there exist a finite
ordered graph `H` and a clean-intersection system `ℋ_F` of ordered induced copies of `F` in `H`
such that `ℋ_F ⟶^* (F)`, `H.cliqueNum = F.cliqueNum`, `H.oddGirth = F.oddGirth` when `F` is
not bipartite, and every `f ∈ ℋ_F` is distance preserving when `F` is connected. -/
theorem exists_clean_canRamsey {W : Type*} [Finite W] [LinearOrder W] (F : SimpleGraph W) :
    ∃ (V : Type) (_ : Fintype V) (_ : LinearOrder V)
      (H : SimpleGraph V) (ℋ_F : Set (OrderedIndCopy F H)),
      ℋ_F.Pairwise (fun f₁ f₂ => HasCleanIntersection H (Set.range f₁) (Set.range f₂)) ∧
      CanRamsey ℋ_F ∧
      H.cliqueNum = F.cliqueNum ∧
      (¬ F.IsBipartite → H.oddGirth = F.oddGirth) ∧
      (F.Connected → ∀ f ∈ ℋ_F, IsDistancePreserving f.toGraphEmbedding) :=
  main_implies_simple (exists_conform_canRamsey F)

end MainResults

/-! ### 4. Bipartite `P₄` Sharpness (Section 1.2) and Section 7.2 Remarks -/

section RemarksAndSharpness

/-- Section 1.2 sharpness remark: no ordered bipartite graph `H` (on a countable vertex set)
admits a canonical Ramsey system `ℋ` of copies of the monotone 4-vertex path `P₄`. -/
theorem bipartite_not_canRamsey_path4 {V : Type*} [Countable V] [LinearOrder V]
    {H : SimpleGraph V} (hbip : H.IsBipartite)
    (ℋ : Set (OrderedIndCopy (SimpleGraph.pathGraph 4) H)) : ¬ CanRamsey ℋ := by
  classical
  intro hcan
  obtain ⟨c⟩ := hbip
  let _ : Encodable V := Encodable.ofCountable V
  let enc : V → ℕ := Encodable.encode
  have henc : Function.Injective enc := Encodable.encode_injective
  let symCol (u v : V) : ℕ := if c u = c v then 0 else if c u = 0 then enc u else enc v
  have hsym : ∀ u v : V, symCol u v = symCol v u := by
    intro u v
    dsimp only [symCol]
    by_cases heq : c u = c v
    · simp only [heq, ↓reduceIte]
    · have hne : c v ≠ c u := fun h => heq h.symm
      rw [ite_eq_right (fun h => (heq h).elim), ite_eq_right (fun h => (hne h).elim)]
      have hfin : ∀ a b : Fin 2, a ≠ b → (a = 0 ∧ b = 1) ∨ (a = 1 ∧ b = 0) := by decide
      rcases hfin (c u) (c v) heq with ⟨hu0, hv1⟩ | ⟨hu1, hv0⟩
      · simp [hu0, hv1]
      · simp [hu1, hv0]
  let φ : H.edgeSet → ℕ := fun e => Sym2.lift ⟨symCol, hsym⟩ e.1
  obtain ⟨f, _, hcan_f⟩ := hcan φ
  let e₀₁ : (SimpleGraph.pathGraph 4).edgeSet := ⟨s(0, 1), by simp [SimpleGraph.pathGraph_adj]⟩
  let e₁₂ : (SimpleGraph.pathGraph 4).edgeSet := ⟨s(1, 2), by simp [SimpleGraph.pathGraph_adj]⟩
  let e₂₃ : (SimpleGraph.pathGraph 4).edgeSet := ⟨s(2, 3), by simp [SimpleGraph.pathGraph_adj]⟩
  let ψ := pullbackColoring f.toGraphEmbedding φ
  have h01 : c (f 0) ≠ c (f 1) := c.valid (f.map_adj_iff.mpr (by simp [SimpleGraph.pathGraph_adj]))
  have h12 : c (f 1) ≠ c (f 2) := c.valid (f.map_adj_iff.mpr (by simp [SimpleGraph.pathGraph_adj]))
  have h23 : c (f 2) ≠ c (f 3) := c.valid (f.map_adj_iff.mpr (by simp [SimpleGraph.pathGraph_adj]))
  have hc_eval : ∀ a b : Fin 4, ∀ h : (SimpleGraph.pathGraph 4).Adj a b,
      ψ ⟨s(a, b), h⟩ = if c (f a) = 0 then enc (f a) else enc (f b) := by
    intro a b h
    have hne : c (f a) ≠ c (f b) := c.valid (f.map_adj_iff.mpr h)
    change symCol (f a) (f b) = _
    dsimp only [symCol]
    exact ite_eq_right fun hc => (hne hc).elim
  have hn02 : enc (f 0) ≠ enc (f 2) := fun h =>
    (f.strictMono (by decide : (0 : Fin 4) < 2)).ne (henc h)
  have hn13 : enc (f 1) ≠ enc (f 3) := fun h =>
    (f.strictMono (by decide : (1 : Fin 4) < 3)).ne (henc h)
  by_cases h0 : c (f 0) = 0
  · have hc2 : c (f 2) = 0 := by omega
    have hc1 : c (f 1) ≠ 0 := by omega
    have hv01 : ψ e₀₁ = enc (f 0) :=
      (hc_eval 0 1 e₀₁.2).trans (ite_eq_left h0)
    have hv12 : ψ e₁₂ = enc (f 2) :=
      (hc_eval 1 2 e₁₂.2).trans (ite_eq_right fun he => (hc1 he).elim)
    have hv23 : ψ e₂₃ = enc (f 2) :=
      (hc_eval 2 3 e₂₃.2).trans (ite_eq_left hc2)
    rcases hcan_f with hm | hmin | hmax | hrain
    · exact hn02 (hv01.symm.trans ((hm e₀₁ e₁₂).trans hv12))
    · have := (hmin e₁₂ e₂₃).mp (hv12.trans hv23.symm)
      simp [e₁₂, e₂₃] at this
    · have := (hmax e₁₂ e₂₃).mp (hv12.trans hv23.symm)
      simp [e₁₂, e₂₃] at this
    · have := hrain (hv12.trans hv23.symm)
      have := congrArg Subtype.val this
      simp [e₁₂, e₂₃] at this
  · have hc1 : c (f 1) = 0 := by omega
    have hc2 : c (f 2) ≠ 0 := by omega
    have hv01 : ψ e₀₁ = enc (f 1) :=
      (hc_eval 0 1 e₀₁.2).trans (ite_eq_right fun he => (h0 he).elim)
    have hv12 : ψ e₁₂ = enc (f 1) :=
      (hc_eval 1 2 e₁₂.2).trans (ite_eq_left hc1)
    have hv23 : ψ e₂₃ = enc (f 3) :=
      (hc_eval 2 3 e₂₃.2).trans (ite_eq_right fun he => (hc2 he).elim)
    rcases hcan_f with hm | hmin | hmax | hrain
    · exact hn13 (hv12.symm.trans ((hm e₁₂ e₂₃).trans hv23))
    · have := (hmin e₀₁ e₁₂).mp (hv01.trans hv12.symm)
      simp [e₀₁, e₁₂] at this
    · have := (hmax e₀₁ e₁₂).mp (hv01.trans hv12.symm)
      simp [e₀₁, e₁₂] at this
    · have := hrain (hv01.trans hv12.symm)
      have := congrArg Subtype.val this
      simp [e₀₁, e₁₂] at this

/-- Ordered induced-copy Ramsey arrow `H ⟶ (F)_r` (`eq:Ramsey`, Section 1.1): every `r`-coloring
of `E(H)` contains a monochromatic ordered induced copy of `F`. -/
@[expose] def OrdEdgeRamseyArrow {W V : Type*} [LinearOrder W] [Preorder V]
    (F : SimpleGraph W) (H : SimpleGraph V) (r : ℕ) : Prop :=
  ∀ φ : H.edgeSet → Fin r, ∃ f : OrderedIndCopy F H,
    IsMonochromatic F (pullbackColoring f.toGraphEmbedding φ)

theorem ordEdgeRamseyArrow_def {W V : Type*} [LinearOrder W] [Preorder V]
    (F : SimpleGraph W) (H : SimpleGraph V) (r : ℕ) :
    OrdEdgeRamseyArrow F H r =
      (∀ φ : H.edgeSet → Fin r, ∃ f : OrderedIndCopy F H,
        IsMonochromatic F (pullbackColoring f.toGraphEmbedding φ)) := rfl

@[simp]
theorem ordEdgeRamseyArrow_iff {W V : Type*} [LinearOrder W] [Preorder V]
    {F : SimpleGraph W} {H : SimpleGraph V} {r : ℕ} :
    OrdEdgeRamseyArrow F H r ↔
      ∀ φ : H.edgeSet → Fin r, ∃ f : OrderedIndCopy F H,
        IsMonochromatic F (pullbackColoring f.toGraphEmbedding φ) := Iff.rfl

/-- Section 7.2 triviality remark: for `1 ≤ r` and `F` with at most two edges, any `H`
satisfying `H ⟶ (F)_r` trivially satisfies the canonical Ramsey property `H ⟶^* (F)`. -/
theorem ordEdgeRamseyArrow_implies_canRamsey_of_card_edgeSet_le_two
    {W V : Type*} [LinearOrder W] [Preorder V]
    {F : SimpleGraph W} {H : SimpleGraph V} {r : ℕ} [Fintype F.edgeSet]
    (hr : 1 ≤ r) (hcard : Fintype.card F.edgeSet ≤ 2)
    (hram : OrdEdgeRamseyArrow F H r) :
    CanRamsey (Set.univ : Set (OrderedIndCopy F H)) := by
  intro φ
  obtain ⟨f, _⟩ := hram (fun _ => ⟨0, hr⟩)
  exact ⟨f, Set.mem_univ f, isCanonical_of_card_edgeSet_le_two hcard _⟩

/-- Section 7.2 remark: every ordered graph `F` with at least three edges admits a non-canonical
2-edge-coloring (corresponding to a non-canonical equivalence relation on `E(F)`). -/
theorem exists_noncanonical_coloring_of_three_le_edges {W : Type*} [LinearOrder W]
    (F : SimpleGraph W) [Fintype F.edgeSet] (hcard : 3 ≤ Fintype.card F.edgeSet) :
    ∃ φ : F.edgeSet → Fin 2, ¬ IsCanonical F φ := by
  classical
  have h0 : (Finset.univ : Finset F.edgeSet).Nonempty :=
    Finset.card_pos.mp (by rw [Finset.card_univ]; omega)
  obtain ⟨e₁, _⟩ := h0
  have h1 : ((Finset.univ : Finset F.edgeSet).erase e₁).Nonempty :=
    Finset.card_pos.mp (by
      rw [Finset.card_erase_of_mem (Finset.mem_univ e₁), Finset.card_univ]; omega)
  obtain ⟨e₂, he₂⟩ := h1
  have h12 : e₂ ≠ e₁ := (Finset.mem_erase.mp he₂).1
  have h2 : (((Finset.univ : Finset F.edgeSet).erase e₁).erase e₂).Nonempty :=
    Finset.card_pos.mp (by
      rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨h12, Finset.mem_univ e₂⟩),
        Finset.card_erase_of_mem (Finset.mem_univ e₁), Finset.card_univ]
      omega)
  obtain ⟨e₃, he₃⟩ := h2
  have h23 : e₃ ≠ e₂ := (Finset.mem_erase.mp he₃).1
  have h13 : e₃ ≠ e₁ := (Finset.mem_erase.mp (Finset.mem_erase.mp he₃).2).1
  let pairCol (a b : F.edgeSet) : F.edgeSet → Fin 2 := fun e => if e = a ∨ e = b then 0 else 1
  have hnot_mono : ∀ a b c : F.edgeSet, a ≠ c → b ≠ c → ¬ IsMonochromatic F (pairCol a b) := by
    intro a b c hac hbc hm
    have he := hm a c
    simp [pairCol, hac.symm, hbc.symm] at he
  have hnot_rain : ∀ a b : F.edgeSet, a ≠ b → ¬ IsRainbow F (pairCol a b) := by
    intro a b hab hr
    exact hab (hr (by simp [pairCol] : pairCol a b a = pairCol a b b))
  have hmin_imp : ∀ a b c : F.edgeSet, b ≠ c → a ≠ c → IsMinColored F (pairCol a b) →
      edgeMin a.1 = edgeMin b.1 ∧ edgeMin c.1 ≠ edgeMin a.1 := by
    intro a b c hbc hac hmin
    refine ⟨(hmin a b).mp (by simp [pairCol]), fun h => ?_⟩
    have := (hmin c a).mpr h
    simp [pairCol, hac.symm, hbc.symm] at this
  have hmax_imp : ∀ a b c : F.edgeSet, b ≠ c → a ≠ c → IsMaxColored F (pairCol a b) →
      edgeMax a.1 = edgeMax b.1 ∧ edgeMax c.1 ≠ edgeMax a.1 := by
    intro a b c hbc hac hmax
    refine ⟨(hmax a b).mp (by simp [pairCol]), fun h => ?_⟩
    have := (hmax c a).mpr h
    simp [pairCol, hac.symm, hbc.symm] at this
  by_cases hc12 : IsCanonical F (pairCol e₁ e₂)
  · by_cases hc13 : IsCanonical F (pairCol e₁ e₃)
    · refine ⟨pairCol e₂ e₃, fun hc23 => ?_⟩
      rcases hc12 with hm | hmin12 | hmax12 | hr
      · exact hnot_mono e₁ e₂ e₃ h13.symm h23.symm hm
      · rcases hc13 with hm | hmin13 | hmax13 | hr
        · exact hnot_mono e₁ e₃ e₂ h12.symm h23 hm
        · have ⟨_, h2⟩ := hmin_imp e₁ e₂ e₃ h23.symm h13.symm hmin12
          have ⟨h3, _⟩ := hmin_imp e₁ e₃ e₂ h23 h12.symm hmin13
          exact h2 h3.symm
        · rcases hc23 with hm | hmin23 | hmax23 | hr
          · exact hnot_mono e₂ e₃ e₁ h12 h13 hm
          · have ⟨h1, h2⟩ := hmin_imp e₁ e₂ e₃ h23.symm h13.symm hmin12
            have ⟨h3, _⟩ := hmin_imp e₂ e₃ e₁ h13 h12 hmin23
            exact h2 (h1.trans h3).symm
          · have ⟨h1, _⟩ := hmax_imp e₁ e₃ e₂ h23 h12.symm hmax13
            have ⟨h3, h4⟩ := hmax_imp e₂ e₃ e₁ h13 h12 hmax23
            exact h4 (h1.trans h3.symm)
          · exact hnot_rain e₂ e₃ h23.symm hr
        · exact hnot_rain e₁ e₃ h13.symm hr
      · rcases hc13 with hm | hmin13 | hmax13 | hr
        · exact hnot_mono e₁ e₃ e₂ h12.symm h23 hm
        · rcases hc23 with hm | hmin23 | hmax23 | hr
          · exact hnot_mono e₂ e₃ e₁ h12 h13 hm
          · have ⟨h1, _⟩ := hmin_imp e₁ e₃ e₂ h23 h12.symm hmin13
            have ⟨h3, h4⟩ := hmin_imp e₂ e₃ e₁ h13 h12 hmin23
            exact h4 (h1.trans h3.symm)
          · have ⟨h1, h2⟩ := hmax_imp e₁ e₂ e₃ h23.symm h13.symm hmax12
            have ⟨h3, _⟩ := hmax_imp e₂ e₃ e₁ h13 h12 hmax23
            exact h2 (h1.trans h3).symm
          · exact hnot_rain e₂ e₃ h23.symm hr
        · have ⟨_, h2⟩ := hmax_imp e₁ e₂ e₃ h23.symm h13.symm hmax12
          have ⟨h3, _⟩ := hmax_imp e₁ e₃ e₂ h23 h12.symm hmax13
          exact h2 h3.symm
        · exact hnot_rain e₁ e₃ h13.symm hr
      · exact hnot_rain e₁ e₂ h12.symm hr
    · exact ⟨pairCol e₁ e₃, hc13⟩
  · exact ⟨pairCol e₁ e₂, hc12⟩

/-- Joint non-vacuity witness: applying `exists_conform_canRamsey` and `exists_clean_canRamsey`
to the complete triangle `K₃` produces a genuine non-degenerate 2-conform clean canonical Ramsey
system with clique number 3 and odd girth 3. -/
theorem joint_nonvacuity_witness :
    ∃ (V : Type) (_ : Fintype V) (_ : LinearOrder V)
      (H : SimpleGraph V) (ℋ_F : Set (OrderedIndCopy (⊤ : SimpleGraph (Fin 3)) H)),
      IsConform (⊤ : SimpleGraph (Fin 3)) H ℋ_F 2 ∧
      ℋ_F.Nonempty ∧
      CanRamsey ℋ_F ∧
      H.cliqueNum = 3 ∧
      H.oddGirth = 3 := by
  let K3 : SimpleGraph (Fin 3) := ⊤
  have hK3_nb : ¬ K3.IsBipartite := by
    intro h
    obtain ⟨c⟩ := h
    have h01 : c 0 ≠ c 1 := c.valid (by decide : K3.Adj 0 1)
    have h02 : c 0 ≠ c 2 := c.valid (by decide : K3.Adj 0 2)
    have h12 : c 1 ≠ c 2 := c.valid (by decide : K3.Adj 1 2)
    omega
  have hK3_clq : K3.cliqueNum = 3 := by simp [K3]
  have hK3_og : K3.oddGirth = 3 := by
    have hle : K3.eoddGirth ≤ (3 : ℕ∞) := by
      let w : K3.Walk 0 0 := Walk.cons (by decide : K3.Adj 0 1)
        (Walk.cons (by decide : K3.Adj 1 2) (Walk.cons (by decide : K3.Adj 2 0) .nil))
      exact Walk.eoddGirth_le_length_of_odd (w := w) (by decide : Odd w.length)
    have hge : (3 : ℕ∞) ≤ K3.eoddGirth := K3.three_le_eoddGirth
    have heq : K3.eoddGirth = 3 := le_antisymm hle hge
    rw [SimpleGraph.oddGirth_def, heq]
    rfl
  obtain ⟨V, hfin, hord, H, ℋ_F, hconf, hcan⟩ := exists_conform_canRamsey K3 2 (by omega)
  obtain ⟨f₀, _⟩ := hcan.nonempty
  have hH_clq : H.cliqueNum = 3 := hconf.cliqueNum_eq.trans hK3_clq
  have hH_og_le : H.eoddGirth ≤ 3 :=
    f₀.toGraphEmbedding.isContained.eoddGirth_le.trans
      (by rw [← K3.natCast_oddGirth_eq_eoddGirth hK3_nb, hK3_og]; rfl)
  have hH_og_ge : (3 : ℕ∞) ≤ H.eoddGirth := H.three_le_eoddGirth
  have hH_og : H.oddGirth = 3 := by
    rw [SimpleGraph.oddGirth_def, le_antisymm hH_og_le hH_og_ge]
    rfl
  exact ⟨V, hfin, hord, H, ℋ_F, hconf, hcan.nonempty, hcan, hH_clq, hH_og⟩

end RemarksAndSharpness

end Papers.arxiv_2606_16955
