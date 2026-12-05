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

public import Papers.arxiv_2606_16955.PatternsCherries
import Mathlib.Basic.Finite.Sum

/-!
# Right-Cherry Forcing System (`rcherry`)

Explicit constructive forcing `F`-system and conformity proof for the right-cherry pattern
`rcherry` (`lemma:cherries`) of `arXiv:2606.16955`, obtained by order duality (`Wᵒᵈ`,
`F.comap OrderDual.ofDual`, and `OrderDual` on the ambient vertex carrier) from
`lcherrySystemGraph` and `lcherrySystemCopies`:

* `RCherryVert`, `rcherryBaseCopy`, `rcherrySystemGraph`, `rcherrySystemCopies`,
  `rcherryBaseCopy_mem`, `rcherrySystem_isIndCopyIn`, `rcherrySystem_forcing`,
  `rcherrySystem_isConform`.
-/

public section

namespace Papers.arxiv_2606_16955

open SimpleGraph

/-! ### 1. Order-Duality Bridges for Graphs, Edges, Cherries, and Embeddings -/

section OrderDualityBridges

private def dualGraphIso {W : Type*} (F : SimpleGraph W) :
    F ≃g F.comap OrderDual.ofDual where
  toEquiv := OrderDual.toDual
  map_rel_iff' := Iff.rfl

private def dualEdge {W : Type*} {F : SimpleGraph W} (e : F.edgeSet) :
    (F.comap OrderDual.ofDual).edgeSet :=
  ⟨Sym2.map OrderDual.toDual e.1, by
    rcases e with ⟨p, hp⟩
    induction p using Sym2.ind with | _ a b => exact hp⟩

private def undualEdge {W : Type*} {F : SimpleGraph W}
    (e : (F.comap OrderDual.ofDual).edgeSet) : F.edgeSet :=
  ⟨Sym2.map OrderDual.ofDual e.1, by
    rcases e with ⟨p, hp⟩
    induction p using Sym2.ind with | _ a b => exact hp⟩

private lemma edgeMin_dualEdge {W : Type*} [LinearOrder W] {F : SimpleGraph W}
    (e : F.edgeSet) :
    edgeMin (dualEdge e).1 = OrderDual.toDual (edgeMax e.1) := by
  rcases e with ⟨p, _⟩
  induction p using Sym2.ind with
  | _ a b =>
    change edgeMin s(OrderDual.toDual a, OrderDual.toDual b) = OrderDual.toDual (edgeMax s(a, b))
    rw [edgeMin_mk, edgeMax_mk]
    exact (toDual_max a b).symm

private lemma edgeMax_dualEdge {W : Type*} [LinearOrder W] {F : SimpleGraph W}
    (e : F.edgeSet) :
    edgeMax (dualEdge e).1 = OrderDual.toDual (edgeMin e.1) := by
  rcases e with ⟨p, _⟩
  induction p using Sym2.ind with
  | _ a b =>
    change edgeMax s(OrderDual.toDual a, OrderDual.toDual b) = OrderDual.toDual (edgeMin s(a, b))
    rw [edgeMin_mk, edgeMax_mk]
    exact (toDual_min a b).symm

private lemma isLCherryEdges_dualEdge {W : Type*} [LinearOrder W] {F : SimpleGraph W}
    {e₀ e₁ : F.edgeSet} :
    IsLCherryEdges (dualEdge e₀) (dualEdge e₁) ↔ IsRCherryEdges e₀ e₁ := by
  rw [isLCherryEdges_iff, isRCherryEdges_iff, edgeMin_dualEdge, edgeMin_dualEdge,
    edgeMax_dualEdge, edgeMax_dualEdge, OrderDual.toDual.injective.eq_iff,
    OrderDual.toDual_lt_toDual]

private def dualOrderEmb {W V : Type*} [Preorder W] [Preorder V] (φ : Wᵒᵈ ↪o V) :
    W ↪o Vᵒᵈ where
  toFun w := OrderDual.toDual (φ (OrderDual.toDual w))
  inj' _ _ h := OrderDual.toDual.injective (φ.injective (OrderDual.toDual.injective h))
  map_rel_iff' {a b} := by
    change OrderDual.toDual (φ (OrderDual.toDual a)) ≤
        OrderDual.toDual (φ (OrderDual.toDual b)) ↔ a ≤ b
    rw [OrderDual.toDual_le_toDual, φ.le_iff_le, OrderDual.toDual_le_toDual]

private def undualOrderEmb {W V : Type*} [Preorder W] [Preorder V] (φ : W ↪o Vᵒᵈ) :
    Wᵒᵈ ↪o V where
  toFun w := OrderDual.ofDual (φ (OrderDual.ofDual w))
  inj' _ _ h := OrderDual.ofDual.injective (φ.injective (OrderDual.ofDual.injective h))
  map_rel_iff' {a b} := by
    change OrderDual.ofDual (φ (OrderDual.ofDual a)) ≤
        OrderDual.ofDual (φ (OrderDual.ofDual b)) ↔ a ≤ b
    rw [OrderDual.ofDual_le_ofDual, φ.le_iff_le, OrderDual.ofDual_le_ofDual]

private lemma undualOrderEmb_dualOrderEmb {W V : Type*} [Preorder W] [Preorder V]
    (φ : Wᵒᵈ ↪o V) : undualOrderEmb (dualOrderEmb φ) = φ := by ext w; rfl

private lemma dualOrderEmb_undualOrderEmb {W V : Type*} [Preorder W] [Preorder V]
    (φ : W ↪o Vᵒᵈ) : dualOrderEmb (undualOrderEmb φ) = φ := by ext w; rfl

end OrderDualityBridges

/-! ### 2. Order-Duality Transfer for Subgraphs, Homogeneity, and Conformity -/

section SubgraphDuality

private def dualSubgraph {V : Type*} (B : Subgraph (⊤ : SimpleGraph V)) :
    Subgraph (⊤ : SimpleGraph Vᵒᵈ) where
  verts := OrderDual.ofDual ⁻¹' B.verts
  Adj u v := B.Adj (OrderDual.ofDual u) (OrderDual.ofDual v)
  adj_sub h heq :=
    B.loopless.irrefl (OrderDual.ofDual _) (congrArg OrderDual.ofDual heq ▸ h)
  edge_vert h := h.fst_mem
  symm := ⟨fun _ _ h => h.symm⟩

private def dualSubgraphIso {V : Type*} (B : Subgraph (⊤ : SimpleGraph V)) :
    (dualSubgraph B).coe ≃g B.coe where
  toFun u := ⟨OrderDual.ofDual u.1, u.2⟩
  invFun v := ⟨OrderDual.toDual v.1, v.2⟩
  left_inv _ := Subtype.ext rfl
  right_inv _ := Subtype.ext rfl
  map_rel_iff' := Iff.rfl

private lemma dualSubgraph_isIndCopyIn {W V : Type*} [Preorder W] [Preorder V]
    {B : Subgraph (⊤ : SimpleGraph V)} {F : SimpleGraph W} {φ : Wᵒᵈ ↪o V} :
    IsIndCopyIn (dualSubgraph B) F (dualOrderEmb φ) ↔
      IsIndCopyIn B (F.comap OrderDual.ofDual) φ := by
  refine ⟨fun h => ⟨fun w => ?_, fun u v => ?_⟩, fun h => ⟨fun w => ?_, fun u v => ?_⟩⟩
  · exact h.mem_verts (OrderDual.ofDual w)
  · exact h.map_adj_iff (OrderDual.ofDual u) (OrderDual.ofDual v)
  · exact h.mem_verts (OrderDual.toDual w)
  · exact h.map_adj_iff (OrderDual.toDual u) (OrderDual.toDual v)

private def undualOrderedIndCopy {W V : Type*} [LinearOrder W] [Preorder V]
    {F : SimpleGraph W} {B : Subgraph (⊤ : SimpleGraph V)}
    (g : OrderedIndCopy F (dualSubgraph B).coe) :
    OrderedIndCopy (F.comap OrderDual.ofDual) B.coe where
  toGraphEmbedding :=
    { toFun := fun w => dualSubgraphIso B (g (OrderDual.ofDual w))
      inj' := fun _ _ h =>
        OrderDual.ofDual.injective (g.injective ((dualSubgraphIso B).injective h))
      map_rel_iff' := fun {_ _} => (dualSubgraphIso B).map_rel_iff.trans g.map_adj_iff }
  strictMono' := fun _ _ hab =>
    OrderDual.ofDual_lt_ofDual.mpr (g.strictMono (OrderDual.ofDual_lt_ofDual.mpr hab))

private def dualOrderedIndCopy {W V : Type*} [LinearOrder W] [Preorder V]
    {F : SimpleGraph W} {B : Subgraph (⊤ : SimpleGraph V)}
    (g : OrderedIndCopy (F.comap OrderDual.ofDual) B.coe) :
    OrderedIndCopy F (dualSubgraph B).coe where
  toGraphEmbedding :=
    { toFun := fun w => (dualSubgraphIso B).symm (g (OrderDual.toDual w))
      inj' := fun _ _ h =>
        OrderDual.toDual.injective (g.injective ((dualSubgraphIso B).symm.injective h))
      map_rel_iff' := fun {_ _} =>
        (dualSubgraphIso B).symm.map_rel_iff.trans g.map_adj_iff }
  strictMono' := fun _ _ hab =>
    OrderDual.toDual_lt_toDual.mpr (g.strictMono (OrderDual.toDual_lt_toDual.mpr hab))

private lemma dualOrderedIndCopy_undualOrderedIndCopy {W V : Type*} [LinearOrder W] [Preorder V]
    {F : SimpleGraph W} {B : Subgraph (⊤ : SimpleGraph V)}
    (g : OrderedIndCopy F (dualSubgraph B).coe) :
    dualOrderedIndCopy (undualOrderedIndCopy g) = g := by ext w; rfl

private lemma undualOrderedIndCopy_dualOrderedIndCopy {W V : Type*} [LinearOrder W] [Preorder V]
    {F : SimpleGraph W} {B : Subgraph (⊤ : SimpleGraph V)}
    (g : OrderedIndCopy (F.comap OrderDual.ofDual) B.coe) :
    undualOrderedIndCopy (dualOrderedIndCopy g) = g := by ext w; rfl

private lemma valOrderEmbedding_undualOrderedIndCopy {W V : Type*} [LinearOrder W] [Preorder V]
    {F : SimpleGraph W} {B : Subgraph (⊤ : SimpleGraph V)}
    (g : OrderedIndCopy F (dualSubgraph B).coe) :
    (undualOrderedIndCopy g).valOrderEmbedding = undualOrderEmb g.valOrderEmbedding := by
  ext w; rfl

private lemma mem_copySet_dualSubgraph_iff {W V : Type*} [LinearOrder W] [Preorder V]
    {F : SimpleGraph W} {B : Subgraph (⊤ : SimpleGraph V)} {ℬ : Set (Wᵒᵈ ↪o V)}
    (g : OrderedIndCopy F (dualSubgraph B).coe) :
    g ∈ copySet (dualSubgraph B) F (dualOrderEmb '' ℬ) ↔
      undualOrderedIndCopy g ∈ copySet B (F.comap OrderDual.ofDual) ℬ := by
  simp only [mem_copySet_iff, valOrderEmbedding_undualOrderedIndCopy]
  refine ⟨?_, fun h => ⟨undualOrderEmb g.valOrderEmbedding, h, dualOrderEmb_undualOrderEmb _⟩⟩
  rintro ⟨φ, hφ, hφeq⟩
  rw [← hφeq, undualOrderEmb_dualOrderEmb]
  exact hφ

private lemma mem_copySet_of_dualOrderedIndCopy {W V : Type*} [LinearOrder W] [Preorder V]
    {F : SimpleGraph W} {B : Subgraph (⊤ : SimpleGraph V)} {ℬ : Set (Wᵒᵈ ↪o V)}
    {f : OrderedIndCopy (F.comap OrderDual.ofDual) B.coe}
    (hf : f ∈ copySet B (F.comap OrderDual.ofDual) ℬ) :
    dualOrderedIndCopy f ∈ copySet (dualSubgraph B) F (dualOrderEmb '' ℬ) := by
  rw [mem_copySet_dualSubgraph_iff, undualOrderedIndCopy_dualOrderedIndCopy]
  exact hf

private lemma pullback_symm_mapEdge_undual {W V C : Type*} [LinearOrder W] [Preorder V]
    {F : SimpleGraph W} {B : Subgraph (⊤ : SimpleGraph V)}
    (ψ : (dualSubgraph B).coe.edgeSet → C)
    (g : OrderedIndCopy F (dualSubgraph B).coe) (e : F.edgeSet) :
    pullbackColoring (dualSubgraphIso B).symm.toEmbedding ψ
        ((undualOrderedIndCopy g).mapEdge (dualEdge e)) =
      ψ (g.mapEdge e) := by
  rw [pullbackColoring_apply]; congr 1; apply Subtype.ext
  rcases e with ⟨p, _⟩; induction p using Sym2.ind with | _ a b => rfl

private lemma pullback_symm_mapEdge_dual {W V C : Type*} [LinearOrder W] [Preorder V]
    {F : SimpleGraph W} {B : Subgraph (⊤ : SimpleGraph V)}
    (ψ : (dualSubgraph B).coe.edgeSet → C)
    (f : OrderedIndCopy (F.comap OrderDual.ofDual) B.coe)
    (e : (F.comap OrderDual.ofDual).edgeSet) :
    pullbackColoring (dualSubgraphIso B).symm.toEmbedding ψ (f.mapEdge e) =
      ψ ((dualOrderedIndCopy f).mapEdge (undualEdge e)) := by
  rw [pullbackColoring_apply]; congr 1; apply Subtype.ext
  rcases e with ⟨p, _⟩; induction p using Sym2.ind with | _ a b => rfl

private lemma dualSubgraph_pullback_isHomogeneous {W V C : Type*} [LinearOrder W] [Preorder V]
    {F : SimpleGraph W} {B : Subgraph (⊤ : SimpleGraph V)} {ℬ : Set (Wᵒᵈ ↪o V)}
    {ψ : (dualSubgraph B).coe.edgeSet → C}
    (hhom : IsHomogeneous (copySet (dualSubgraph B) F (dualOrderEmb '' ℬ)) ψ) :
    IsHomogeneous (copySet B (F.comap OrderDual.ofDual) ℬ)
      (pullbackColoring (dualSubgraphIso B).symm.toEmbedding ψ) := by
  intro f₁ hf₁ f₂ hf₂ e₁ e₂
  rw [pullback_symm_mapEdge_dual, pullback_symm_mapEdge_dual,
    pullback_symm_mapEdge_dual, pullback_symm_mapEdge_dual]
  exact hhom (dualOrderedIndCopy f₁) (mem_copySet_of_dualOrderedIndCopy hf₁)
    (dualOrderedIndCopy f₂) (mem_copySet_of_dualOrderedIndCopy hf₂)
    (undualEdge e₁) (undualEdge e₂)

private lemma dualSubgraph_forcing {W V C : Type*} [LinearOrder W] [Preorder V]
    {F : SimpleGraph W} {B : Subgraph (⊤ : SimpleGraph V)} {ℬ : Set (Wᵒᵈ ↪o V)}
    {e₀ e₁ : F.edgeSet}
    (hL : ∀ {χ : B.coe.edgeSet → C},
      IsHomogeneous (copySet B (F.comap OrderDual.ofDual) ℬ) χ →
      (∃ f₀ ∈ copySet B (F.comap OrderDual.ofDual) ℬ,
        χ (f₀.mapEdge (dualEdge e₀)) = χ (f₀.mapEdge (dualEdge e₁))) →
      ∀ f ∈ copySet B (F.comap OrderDual.ofDual) ℬ,
        IsNonStrictMinColored (F.comap OrderDual.ofDual) (pullbackColoring f.toGraphEmbedding χ))
    {ψ : (dualSubgraph B).coe.edgeSet → C}
    (hhom : IsHomogeneous (copySet (dualSubgraph B) F (dualOrderEmb '' ℬ)) ψ)
    (heq : ∃ g₀ ∈ copySet (dualSubgraph B) F (dualOrderEmb '' ℬ),
      ψ (g₀.mapEdge e₀) = ψ (g₀.mapEdge e₁)) :
    ∀ g ∈ copySet (dualSubgraph B) F (dualOrderEmb '' ℬ),
      IsNonStrictMaxColored F (pullbackColoring g.toGraphEmbedding ψ) := by
  let χ : B.coe.edgeSet → C := pullbackColoring (dualSubgraphIso B).symm.toEmbedding ψ
  have hχ_hom : IsHomogeneous (copySet B (F.comap OrderDual.ofDual) ℬ) χ :=
    dualSubgraph_pullback_isHomogeneous hhom
  obtain ⟨g₀, hg₀, hge⟩ := heq
  have hχ_eq : χ ((undualOrderedIndCopy g₀).mapEdge (dualEdge e₀)) =
      χ ((undualOrderedIndCopy g₀).mapEdge (dualEdge e₁)) := by
    dsimp only [χ]
    rw [pullback_symm_mapEdge_undual, pullback_symm_mapEdge_undual]
    exact hge
  have hforce := hL hχ_hom ⟨undualOrderedIndCopy g₀, (mem_copySet_dualSubgraph_iff g₀).mp hg₀,
    hχ_eq⟩
  intro g hg a b hmax
  have hmin : edgeMin (dualEdge a).1 = edgeMin (dualEdge b).1 := by
    rw [edgeMin_dualEdge, edgeMin_dualEdge, hmax]
  have hcol := hforce (undualOrderedIndCopy g) ((mem_copySet_dualSubgraph_iff g).mp hg)
    (dualEdge a) (dualEdge b) hmin
  change χ ((undualOrderedIndCopy g).mapEdge (dualEdge a)) =
      χ ((undualOrderedIndCopy g).mapEdge (dualEdge b)) at hcol
  dsimp only [χ] at hcol
  rw [pullback_symm_mapEdge_undual, pullback_symm_mapEdge_undual] at hcol
  exact hcol

private lemma range_undualOrderedIndCopy {W V : Type*} [LinearOrder W] [Preorder V]
    {F : SimpleGraph W} {B : Subgraph (⊤ : SimpleGraph V)}
    (f : OrderedIndCopy F (dualSubgraph B).coe) :
    Set.range (undualOrderedIndCopy f) = dualSubgraphIso B '' Set.range f := by
  ext v
  refine ⟨?_, ?_⟩
  · rintro ⟨w, rfl⟩
    exact ⟨f (OrderDual.ofDual w), ⟨OrderDual.ofDual w, rfl⟩, rfl⟩
  · rintro ⟨u, ⟨w, rfl⟩, rfl⟩
    exact ⟨OrderDual.toDual w, rfl⟩

private lemma dualSubgraph_isConform {W V : Type*} [Finite W] [LinearOrder W]
    [Finite V] [LinearOrder V]
    {F : SimpleGraph W} {B : Subgraph (⊤ : SimpleGraph V)}
    {ℬ : Set (Wᵒᵈ ↪o V)} {n : ℕ}
    (hconf : IsConform (F.comap OrderDual.ofDual) B.coe
      (copySet B (F.comap OrderDual.ofDual) ℬ) n) :
    IsConform F (dualSubgraph B).coe (copySet (dualSubgraph B) F (dualOrderEmb '' ℬ)) n := by
  let gIso := dualSubgraphIso B
  have : Finite Wᵒᵈ := Finite.of_equiv W OrderDual.toDual
  have : Finite Vᵒᵈ := Finite.of_equiv V OrderDual.toDual
  have : Finite B.verts := Subtype.finite
  have : Finite (dualSubgraph B).verts := Subtype.finite
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro f₁ hf₁ f₂ hf₂ hne
    have hf₁' := (mem_copySet_dualSubgraph_iff f₁).mp hf₁
    have hf₂' := (mem_copySet_dualSubgraph_iff f₂).mp hf₂
    have hne' : undualOrderedIndCopy f₁ ≠ undualOrderedIndCopy f₂ := by
      intro heq
      apply hne
      rw [← dualOrderedIndCopy_undualOrderedIndCopy f₁,
        ← dualOrderedIndCopy_undualOrderedIndCopy f₂, heq]
    have hcl := hconf.clean hf₁' hf₂' hne'
    dsimp only at hcl
    rw [range_undualOrderedIndCopy f₁, range_undualOrderedIndCopy f₂] at hcl
    rcases hcl with hs | ⟨a, b, hab, heq⟩
    · refine Or.inl fun x hx y hy => gIso.injective ?_
      exact hs ⟨⟨x, hx.1, rfl⟩, ⟨x, hx.2, rfl⟩⟩ ⟨⟨y, hy.1, rfl⟩, ⟨y, hy.2, rfl⟩⟩
    · refine Or.inr ⟨gIso.symm a, gIso.symm b, gIso.symm.map_rel_iff.mpr hab, ?_⟩
      ext z
      have hmem : z ∈ Set.range f₁ ∩ Set.range f₂ ↔
          gIso z ∈ (gIso '' Set.range f₁) ∩ (gIso '' Set.range f₂) := by
        simp [gIso.injective.mem_set_image]
      rw [hmem, heq]
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
      constructor
      · rintro (h | h)
        · left; exact gIso.symm_apply_eq.mpr h
        · right; exact gIso.symm_apply_eq.mpr h
      · rintro (rfl | rfl)
        · left; exact gIso.apply_symm_apply a
        · right; exact gIso.apply_symm_apply b
  · have hB : (dualSubgraph B).coe.cliqueNum = B.coe.cliqueNum :=
      cliqueNum_eq_of_copy_of_hom gIso.symm.toCopy gIso.toHom
    have hF : (F.comap OrderDual.ofDual).cliqueNum = F.cliqueNum :=
      cliqueNum_eq_of_copy_of_hom (dualGraphIso F).toCopy (dualGraphIso F).symm.toHom
    exact hB.trans (hconf.cliqueNum_eq.trans hF)
  · rw [(dualGraphIso F).eoddGirth_eq, gIso.eoddGirth_eq]
    exact hconf.eoddGirth_ge
  · intro f hf x y hne p hp ⟨v, hv_supp, hv_range⟩ hlen
    have hf' := (mem_copySet_dualSubgraph_iff f).mp hf
    let f' := undualOrderedIndCopy f
    let p' := p.map gIso.toHom
    have hp'_path : p'.IsPath := hp.map gIso.injective
    have hv_supp' : gIso v ∈ p'.support :=
      Walk.support_map gIso.toHom p ▸ List.mem_map_of_mem hv_supp
    have hv_range' : gIso v ∉ Set.range f' := by
      rintro ⟨w, hw⟩
      apply hv_range
      exact ⟨OrderDual.ofDual w, gIso.injective hw⟩
    have hp'_len_eq : p'.length = p.length := Walk.length_map gIso.toHom p
    have hp'_len : p'.length ≤ n := hp'_len_eq.symm ▸ hlen
    have hlt := hconf.nInduced f' hf' (OrderDual.toDual.injective.ne hne)
      p' hp'_path ⟨gIso v, hv_supp', hv_range'⟩ hp'_len
    have heq_edist : (F.comap OrderDual.ofDual).edist (OrderDual.toDual x) (OrderDual.toDual y) =
        F.edist x y := (dualGraphIso F).edist_eq x y
    exact lt_of_eq_of_lt heq_edist.symm (lt_of_lt_of_eq hlt (congrArg Nat.cast hp'_len_eq))

end SubgraphDuality

/-! ### 3. Right Cherries (`lemma:cherries`) -/

section RightCherries

private lemma finite_lcherryVert {W : Type*} [Finite W] [LinearOrder W]
    (F : SimpleGraph W) (k : ℕ) :
    Finite (ExtVert Wᵒᵈ (LCherryBranchIdx (F.comap OrderDual.ofDual))
      (ExtVert (LCherryBase Wᵒᵈ k) (Fin (k + 2)) Wᵒᵈ)) := by
  have : Finite Wᵒᵈ := Finite.of_equiv W OrderDual.toDual
  have : Finite (LCherryBase Wᵒᵈ k) := Finite.of_equiv (Wᵒᵈ ⊕ Fin k) toLex
  have : Finite (Fin (k + 2) ×ₗ Wᵒᵈ) := Finite.of_equiv (Fin (k + 2) × Wᵒᵈ) toLex
  have : Finite (ExtVert (LCherryBase Wᵒᵈ k) (Fin (k + 2)) Wᵒᵈ) :=
    Finite.of_equiv (WithBot (LCherryBase Wᵒᵈ k) × WithBot (Fin (k + 2) ×ₗ Wᵒᵈ)) toLex
  have : Finite (OrderedEdge (F.comap OrderDual.ofDual) ×ₗ
      OrderedEdge (F.comap OrderDual.ofDual)) :=
    Finite.of_equiv (OrderedEdge (F.comap OrderDual.ofDual) ×
      OrderedEdge (F.comap OrderDual.ofDual)) toLex
  have : Finite (LCherryBranchIdx (F.comap OrderDual.ofDual)) := Subtype.finite
  have : Finite (LCherryBranchIdx (F.comap OrderDual.ofDual) ×ₗ
      ExtVert (LCherryBase Wᵒᵈ k) (Fin (k + 2)) Wᵒᵈ) :=
    Finite.of_equiv (LCherryBranchIdx (F.comap OrderDual.ofDual) ×
      ExtVert (LCherryBase Wᵒᵈ k) (Fin (k + 2)) Wᵒᵈ) toLex
  exact Finite.of_equiv _ toLex

/-- Vertex carrier of the constructive right-cherry forcing system (`lemma:cherries`), obtained by
dualizing the ambient `ExtVert` carrier of `lcherrySystemGraph`. -/
abbrev RCherryVert (W : Type*) [LinearOrder W] (F : SimpleGraph W) (k : ℕ) : Type _ :=
  (ExtVert Wᵒᵈ (LCherryBranchIdx (F.comap OrderDual.ofDual))
    (ExtVert (LCherryBase Wᵒᵈ k) (Fin (k + 2)) Wᵒᵈ))ᵒᵈ

/-- Canonical base copy `W ↪o RCherryVert W F k` inside `rcherrySystemCopies`. -/
@[expose] def rcherryBaseCopy {W : Type*} [LinearOrder W] (F : SimpleGraph W) (k : ℕ) :
    W ↪o RCherryVert W F k where
  toFun w := OrderDual.toDual (extInl (OrderDual.toDual w))
  inj' _ _ h :=
    OrderDual.toDual.injective (extInl.injective (OrderDual.toDual.injective h))
  map_rel_iff' {a b} := by
    change OrderDual.toDual (extInl (OrderDual.toDual a)) ≤
        OrderDual.toDual (extInl (OrderDual.toDual b)) ↔ a ≤ b
    rw [OrderDual.toDual_le_toDual, OrderEmbedding.le_iff_le, OrderDual.toDual_le_toDual]

theorem rcherryBaseCopy_def {W : Type*} [LinearOrder W] (F : SimpleGraph W) (k : ℕ) :
    ⇑(rcherryBaseCopy F k) =
      fun w : W => OrderDual.toDual (extInl (OrderDual.toDual w)) := rfl

@[simp]
theorem rcherryBaseCopy_apply {W : Type*} [LinearOrder W] (F : SimpleGraph W) (k : ℕ)
    (w : W) :
    rcherryBaseCopy F k w = OrderDual.toDual (extInl (OrderDual.toDual w)) := rfl

/-- Ambient subgraph of the right-cherry forcing system (`lemma:cherries`). -/
noncomputable def rcherrySystemGraph {W : Type*} [Fintype W] [LinearOrder W]
    (F : SimpleGraph W) (e₀ e₁ : F.edgeSet) (hrch : IsRCherryEdges e₀ e₁)
    (k : ℕ) (hk : 1 ≤ k) :
    Subgraph (⊤ : SimpleGraph (RCherryVert W F k)) :=
  dualSubgraph (lcherrySystemGraph (F.comap OrderDual.ofDual)
    (dualEdge e₀) (dualEdge e₁) (isLCherryEdges_dualEdge.mpr hrch) k hk)

/-- Copy family of the right-cherry forcing system (`lemma:cherries`). -/
noncomputable def rcherrySystemCopies {W : Type*} [Fintype W] [LinearOrder W]
    (F : SimpleGraph W) (e₀ e₁ : F.edgeSet) (hrch : IsRCherryEdges e₀ e₁)
    (k : ℕ) (hk : 1 ≤ k) :
    Set (W ↪o RCherryVert W F k) :=
  dualOrderEmb '' lcherrySystemCopies (F.comap OrderDual.ofDual)
    (dualEdge e₀) (dualEdge e₁) (isLCherryEdges_dualEdge.mpr hrch) k hk

/-- Base copy `rcherryBaseCopy F k` belongs to `rcherrySystemCopies`. -/
theorem rcherryBaseCopy_mem {W : Type*} [Fintype W] [LinearOrder W]
    (F : SimpleGraph W) (e₀ e₁ : F.edgeSet) (hrch : IsRCherryEdges e₀ e₁)
    (k : ℕ) (hk : 1 ≤ k) :
    rcherryBaseCopy F k ∈ rcherrySystemCopies F e₀ e₁ hrch k hk :=
  ⟨extInl, lcherryBaseCopy_mem (F.comap OrderDual.ofDual)
    (dualEdge e₀) (dualEdge e₁) (isLCherryEdges_dualEdge.mpr hrch) k hk, by ext w; rfl⟩

/-- Every copy in `rcherrySystemCopies` is an ordered induced copy of `F` in
`rcherrySystemGraph`. -/
theorem rcherrySystem_isIndCopyIn {W : Type*} [Fintype W] [LinearOrder W]
    (F : SimpleGraph W) (e₀ e₁ : F.edgeSet) (hrch : IsRCherryEdges e₀ e₁)
    (k : ℕ) (hk : 1 ≤ k) :
    ∀ φ ∈ rcherrySystemCopies F e₀ e₁ hrch k hk,
      IsIndCopyIn (rcherrySystemGraph F e₀ e₁ hrch k hk) F φ := by
  rintro _ ⟨ψ, hψ, rfl⟩
  exact dualSubgraph_isIndCopyIn.mpr
    (lcherrySystem_isIndCopyIn (F.comap OrderDual.ofDual)
      (dualEdge e₀) (dualEdge e₁) (isLCherryEdges_dualEdge.mpr hrch) k hk ψ hψ)

/-- Symmetric `rcherry` forcing lemma (`lemma:cherries`): if `e₀, e₁` form a monochromatic copy
of `rcherry` in an `rcherrySystemCopies`-homogeneous coloring `ψ`, then every copy in
`rcherrySystemCopies` is non-strictly max-colored under `ψ`. -/
theorem rcherrySystem_forcing {W C : Type*} [Fintype W] [LinearOrder W]
    (F : SimpleGraph W) (e₀ e₁ : F.edgeSet) (hrch : IsRCherryEdges e₀ e₁)
    (k : ℕ) (hk : 1 ≤ k)
    {ψ : (rcherrySystemGraph F e₀ e₁ hrch k hk).coe.edgeSet → C}
    (hhom : IsHomogeneous
      (copySet (rcherrySystemGraph F e₀ e₁ hrch k hk) F
        (rcherrySystemCopies F e₀ e₁ hrch k hk)) ψ)
    (heq : ∃ g₀ ∈ copySet (rcherrySystemGraph F e₀ e₁ hrch k hk) F
        (rcherrySystemCopies F e₀ e₁ hrch k hk),
      ψ (g₀.mapEdge e₀) = ψ (g₀.mapEdge e₁)) :
    ∀ g ∈ copySet (rcherrySystemGraph F e₀ e₁ hrch k hk) F
        (rcherrySystemCopies F e₀ e₁ hrch k hk),
      IsNonStrictMaxColored F (pullbackColoring g.toGraphEmbedding ψ) :=
  dualSubgraph_forcing (fun h1 h2 => lcherrySystem_forcing (F.comap OrderDual.ofDual)
      (dualEdge e₀) (dualEdge e₁) (isLCherryEdges_dualEdge.mpr hrch) k hk h1 h2)
    hhom heq

/-- Symmetric `rcherry` conformity lemma (`lemma:cherries`): `rcherrySystemGraph` is `n`-conform
whenever `max 3 (n + 1) ≤ k`. -/
theorem rcherrySystem_isConform {W : Type*} [Fintype W] [LinearOrder W]
    (F : SimpleGraph W) (e₀ e₁ : F.edgeSet) (hrch : IsRCherryEdges e₀ e₁)
    (k n : ℕ) (hkn : max 3 (n + 1) ≤ k) :
    IsConform F (rcherrySystemGraph F e₀ e₁ hrch k (by omega)).coe
      (copySet (rcherrySystemGraph F e₀ e₁ hrch k (by omega)) F
        (rcherrySystemCopies F e₀ e₁ hrch k (by omega))) n := by
  have : Finite (ExtVert Wᵒᵈ (LCherryBranchIdx (F.comap OrderDual.ofDual))
      (ExtVert (LCherryBase Wᵒᵈ k) (Fin (k + 2)) Wᵒᵈ)) :=
    finite_lcherryVert F k
  exact dualSubgraph_isConform
    (lcherrySystem_isConform (F.comap OrderDual.ofDual)
      (dualEdge e₀) (dualEdge e₁) (isLCherryEdges_dualEdge.mpr hrch) k n hkn)

end RightCherries

end Papers.arxiv_2606_16955
